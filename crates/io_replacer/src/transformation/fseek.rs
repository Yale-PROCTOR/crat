use rustc_ast::Expr;
use rustc_ast_pretty::pprust;
use utils::expr;

use super::{stream_ty::*, visitor::TransformVisitor};

impl TransformVisitor<'_, '_, '_> {
    pub(super) fn transform_fseek<S: StreamExpr>(
        &self,
        stream: &S,
        off: &Expr,
        whence: &Expr,
    ) -> Expr {
        let stream = stream.borrow_for(StreamTrait::Seek);
        let off = pprust::expr_to_string(off);
        let whence = pprust::expr_to_string(whence);
        self.dependencies.proctor_libc.set(true);
        expr!("{{
            let ___offset = ({off}) as i64;
            match {whence} {{
                0 if ___offset >= 0 => ::proctor_libc::fseek({stream}, std::io::SeekFrom::Start(___offset as u64)).0,
                1 => ::proctor_libc::fseek({stream}, std::io::SeekFrom::Current(___offset)).0,
                2 => ::proctor_libc::fseek({stream}, std::io::SeekFrom::End(___offset)).0,
                _ => -1,
            }}
        }}")
    }

    pub(super) fn transform_ftell<S: StreamExpr>(&self, stream: &S) -> Expr {
        let stream = stream.borrow_for(StreamTrait::Seek);
        self.dependencies.proctor_libc.set(true);
        expr!("::proctor_libc::ftell({stream}).0")
    }

    pub(super) fn transform_rewind<S: StreamExpr>(&self, stream: &S) -> Expr {
        let stream = stream.borrow_for(StreamTrait::Seek);
        self.dependencies.proctor_libc.set(true);
        expr!("{{ let _ = ::proctor_libc::rewind({stream}); }}")
    }
}
