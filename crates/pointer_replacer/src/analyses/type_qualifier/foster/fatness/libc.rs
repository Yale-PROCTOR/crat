use rustc_hash::FxHashMap;
use rustc_middle::mir::{HasLocalDecls, Local, Operand, Place};
use rustc_span::{Symbol, source_map::Spanned};
use utils::file::{fprintf, fscanf};

use super::{Fatness, place_vars};
use crate::analyses::type_qualifier::foster::{
    StructFields, Var,
    constraint_system::{BooleanSystem, ConstraintSystem},
};

#[allow(clippy::too_many_arguments)]
pub fn libc_call<'tcx>(
    destination: &Place<'tcx>,
    args: &[Spanned<Operand<'tcx>>],
    callee: Symbol,
    local_decls: &impl HasLocalDecls<'tcx>,
    locals: &[Var],
    struct_fields: &StructFields,
    string_literals: &FxHashMap<Local, &[u8]>,
    database: &mut BooleanSystem<Fatness>,
) {
    match callee.as_str() {
        // dest is fat, all ptr args are fat
        "strstr" | "strtok" => {
            mark_dest_and_args_bottom(
                destination,
                args,
                local_decls,
                locals,
                struct_fields,
                database,
            );
        }
        // dest is fat, first 2 ptr args are fat
        "memcpy" | "memmove" | "strcat" | "strncat" | "strcpy" | "strncpy" => {
            mark_dest_and_args_bottom(
                destination,
                &args[..2.min(args.len())],
                local_decls,
                locals,
                struct_fields,
                database,
            );
        }
        // dest is fat, first ptr arg is fat
        "memset" | "realloc" | "strchr" | "strrchr" | "memchr" | "memrchr" | "rawmemchr" => {
            mark_dest_and_args_bottom(
                destination,
                &args[..1.min(args.len())],
                local_decls,
                locals,
                struct_fields,
                database,
            );
        }
        // all ptr args are fat, no dest effect
        "strcmp" | "strcasecmp" | "strcspn" | "fopen" => {
            mark_args_bottom(args, local_decls, locals, struct_fields, database);
        }
        // Descriptor I/O and multibyte decoding count bytes in the second argument.
        "read" | "write" | "recv" | "send" | "mbrtoc32" if args.len() >= 3 => {
            mark_args_bottom(&args[1..2], local_decls, locals, struct_fields, database);
        }
        // The va_list is opaque. Only the buffer and format need string extents.
        "vsnprintf" if args.len() == 4 => {
            mark_args_bottom(&args[..1], local_decls, locals, struct_fields, database);
            mark_args_bottom(&args[2..3], local_decls, locals, struct_fields, database);
        }
        "vfprintf" if args.len() == 3 => {
            mark_args_bottom(&args[1..2], local_decls, locals, struct_fields, database);
        }
        // first 2 ptr args are fat, no dest effect
        "strncmp" | "strncasecmp" | "memcmp" | "setenv" | "rename" | "getaddrinfo" => {
            mark_args_bottom(
                &args[..2.min(args.len())],
                local_decls,
                locals,
                struct_fields,
                database,
            );
        }
        // first ptr arg is fat, no dest effect
        "strlen" | "strdup" | "atoi" | "atol" | "atoll" | "atof" | "fgets" | "fputs"
        | "fputs_unlocked" | "puts" | "fread" | "fwrite" | "fread_unlocked" | "fwrite_unlocked"
        | "getenv" | "remove" | "chmod" | "mkdir" | "rmdir" | "unlink" | "perror" | "stat"
        | "vprintf" => {
            mark_args_bottom(
                &args[..1.min(args.len())],
                local_decls,
                locals,
                struct_fields,
                database,
            );
        }
        "strtod" | "strtof" | "strtold" | "strtol" | "strtoll" | "strtoul" | "strtoull"
        | "strtoimax" | "strtoumax" => {
            call_strto(args, local_decls, locals, struct_fields, database);
        }
        // TODO generate constraints when the first argument is not 1
        "calloc" => {
            let dest_vars = place_vars(destination, local_decls, locals, struct_fields);
            assert!(!dest_vars.is_empty());
        }
        // The first asprintf argument points to a single output slot.
        "sprintf" | "asprintf" if args.len() >= 2 => {
            let first_buffer = usize::from(callee.as_str() == "asprintf");
            mark_args_bottom(
                &args[first_buffer..2],
                local_decls,
                locals,
                struct_fields,
                database,
            );
            call_printf(
                &args[1..],
                local_decls,
                locals,
                struct_fields,
                string_literals,
                database,
            );
        }
        "snprintf" if args.len() >= 3 => {
            mark_args_bottom(&args[..1], local_decls, locals, struct_fields, database);
            mark_args_bottom(&args[2..3], local_decls, locals, struct_fields, database);
            call_printf(
                &args[2..],
                local_decls,
                locals,
                struct_fields,
                string_literals,
                database,
            );
        }
        "printf" => call_printf(
            args,
            local_decls,
            locals,
            struct_fields,
            string_literals,
            database,
        ),
        "error" if args.len() >= 3 => call_printf(
            &args[2..],
            local_decls,
            locals,
            struct_fields,
            string_literals,
            database,
        ),
        "fprintf" => call_printf(
            &args[1..],
            local_decls,
            locals,
            struct_fields,
            string_literals,
            database,
        ),
        "scanf" => call_scanf(
            args,
            local_decls,
            locals,
            struct_fields,
            string_literals,
            database,
        ),
        "fscanf" => call_scanf(
            &args[1..],
            local_decls,
            locals,
            struct_fields,
            string_literals,
            database,
        ),
        "sscanf" => {
            mark_args_bottom(
                &args[..2.min(args.len())],
                local_decls,
                locals,
                struct_fields,
                database,
            );
            call_scanf(
                &args[1..],
                local_decls,
                locals,
                struct_fields,
                string_literals,
                database,
            );
        }
        _ => {}
    }
}

fn mark_dest_and_args_bottom<'tcx>(
    destination: &Place<'tcx>,
    args: &[Spanned<Operand<'tcx>>],
    local_decls: &impl HasLocalDecls<'tcx>,
    locals: &[Var],
    struct_fields: &StructFields,
    database: &mut BooleanSystem<Fatness>,
) {
    let dest_vars = place_vars(destination, local_decls, locals, struct_fields);
    assert!(!dest_vars.is_empty());
    database.bottom(dest_vars.start);

    mark_args_bottom(args, local_decls, locals, struct_fields, database);
}

fn mark_args_bottom<'tcx>(
    args: &[Spanned<Operand<'tcx>>],
    local_decls: &impl HasLocalDecls<'tcx>,
    locals: &[Var],
    struct_fields: &StructFields,
    database: &mut BooleanSystem<Fatness>,
) {
    for ptr in args.iter().filter_map(|arg| arg.node.place()) {
        let ptr_vars = place_vars(&ptr, local_decls, locals, struct_fields);
        assert!(!ptr_vars.is_empty());
        database.bottom(ptr_vars.start);
    }
}

pub(super) fn call_printf<'tcx>(
    args: &[Spanned<Operand<'tcx>>],
    local_decls: &impl HasLocalDecls<'tcx>,
    locals: &[Var],
    struct_fields: &StructFields,
    string_literals: &FxHashMap<Local, &[u8]>,
    database: &mut BooleanSystem<Fatness>,
) {
    let [fmt, args @ ..] = args else { panic!() };
    if let Some(place) = fmt.node.place()
        && let Some(lit) = string_literals.get(&place.local)
    {
        // A forwarded format still reads the caller's entire string at runtime.
        if let Some(var) = place_vars(&place, local_decls, locals, struct_fields).next() {
            database.bottom(var);
        }
        let lit = lit.split(|&b| b == 0).next().unwrap();
        let Some(specs) = fprintf::try_parse_specs(lit) else { return };
        let mut args = args.iter();
        for spec in specs {
            for width in [spec.width, spec.precision] {
                if width == Some(fprintf::Width::Asterisk) {
                    args.next();
                }
            }
            if spec.conversion == fprintf::Conversion::Percent {
                continue;
            }
            let Some(arg) = args.next() else { break };
            if spec.conversion != fprintf::Conversion::Str || spec.length.is_some() {
                continue;
            }
            let Some(ptr) = arg.node.place() else { continue };
            if !local_decls.local_decls()[ptr.local].ty.is_raw_ptr() {
                continue;
            }
            let ptr_vars = place_vars(&ptr, local_decls, locals, struct_fields);
            assert!(!ptr_vars.is_empty());
            database.bottom(ptr_vars.start);
        }
    }
}

fn call_scanf<'tcx>(
    args: &[Spanned<Operand<'tcx>>],
    local_decls: &impl HasLocalDecls<'tcx>,
    locals: &[Var],
    struct_fields: &StructFields,
    string_literals: &FxHashMap<Local, &[u8]>,
    database: &mut BooleanSystem<Fatness>,
) {
    let [fmt, args @ ..] = args else { panic!() };
    if let Some(lit) = string_literals.get(&fmt.node.place().unwrap().local) {
        let specs = fscanf::parse_specs(lit);
        for (arg, spec) in args.iter().zip(specs) {
            if !matches!(
                spec.conversion,
                fscanf::Conversion::Str | fscanf::Conversion::ScanSet(_)
            ) {
                continue;
            }
            let Some(ptr) = arg.node.place() else { continue };
            if !local_decls.local_decls()[ptr.local].ty.is_raw_ptr() {
                continue;
            }
            let ptr_vars = place_vars(&ptr, local_decls, locals, struct_fields);
            assert!(!ptr_vars.is_empty());
            database.bottom(ptr_vars.start);
        }
    }
}

fn call_strto<'tcx>(
    args: &[Spanned<Operand<'tcx>>],
    local_decls: &impl HasLocalDecls<'tcx>,
    locals: &[Var],
    struct_fields: &StructFields,
    database: &mut BooleanSystem<Fatness>,
) {
    let nptr_vars = place_vars(
        &args[0].node.place().unwrap(),
        local_decls,
        locals,
        struct_fields,
    );
    database.bottom(nptr_vars.start);

    let endptr_vars = place_vars(
        &args[1].node.place().unwrap(),
        local_decls,
        locals,
        struct_fields,
    );
    if endptr_vars.end.index() - endptr_vars.start.index() >= 2 {
        database.bottom(endptr_vars.start + 1);
    }
}
