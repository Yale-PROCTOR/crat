pub(crate) struct Buffer<T> {
    storage: Box<[T]>,
    view: std::ops::Range<usize>,
}

pub(crate) fn allocate<T: Default>(align: usize, size: usize) -> Option<Buffer<T>> {
    if !align.is_power_of_two() || std::mem::size_of::<T>() != 1 {
        return None;
    }
    let total = size.checked_add(align - 1)?;
    let mut data = Vec::new();
    data.try_reserve_exact(total).ok()?;
    data.resize_with(total, T::default);
    // Boxing can move the allocation. Align the final storage.
    let storage = data.into_boxed_slice();
    let start = storage.as_ptr().align_offset(align);
    let view = start..start.checked_add(size)?;
    storage.get(view.clone())?;
    Some(Buffer { storage, view })
}

impl<T> std::ops::Deref for Buffer<T> {
    type Target = [T];

    fn deref(&self) -> &[T] {
        &self.storage[self.view.clone()]
    }
}

impl<T> std::ops::DerefMut for Buffer<T> {
    fn deref_mut(&mut self) -> &mut [T] {
        &mut self.storage[self.view.clone()]
    }
}
