use crate::Idx;
use std::fmt;
use std::marker::PhantomData;
use std::ops::{Bound, RangeBounds};

type Word = u64;
const WORD_BITS: usize = Word::BITS as usize;

#[inline]
fn num_words(domain_size: usize) -> usize {
    domain_size.div_ceil(WORD_BITS)
}

#[inline]
fn word_index_and_mask(index: usize) -> (usize, Word) {
    (index / WORD_BITS, 1 << (index % WORD_BITS))
}

fn clear_excess_bits(domain_size: usize, words: &mut [Word]) {
    let excess = domain_size % WORD_BITS;
    if excess > 0
        && let Some(last) = words.last_mut()
    {
        *last &= (1 << excess) - 1;
    }
}

#[cold]
#[inline(never)]
#[track_caller]
fn outside_domain(index: usize, domain_size: usize) -> ! {
    panic!("bit {index} outside domain {domain_size}")
}

fn inclusive_start_end<T: Idx>(range: impl RangeBounds<T>, domain_size: usize) -> Option<(usize, usize)> {
    let start = match range.start_bound().cloned() {
        Bound::Included(start) => start.index(),
        Bound::Excluded(start) => start.index() + 1,
        Bound::Unbounded => 0,
    };
    let end = match range.end_bound().cloned() {
        Bound::Included(end) => end.index(),
        Bound::Excluded(end) => end.index().checked_sub(1)?,
        Bound::Unbounded => domain_size.checked_sub(1)?,
    };
    assert!(end < domain_size, "range end {end} outside domain {domain_size}");
    (start <= end).then_some((start, end))
}

#[inline]
fn bitwise(out: &mut [Word], other: &[Word], op: impl Fn(Word, Word) -> Word) -> bool {
    assert_eq!(out.len(), other.len());
    let mut changed = 0;
    for (word, &with) in out.iter_mut().zip(other) {
        let old = *word;
        let new = op(old, with);
        *word = new;
        changed |= old ^ new;
    }
    changed != 0
}

#[derive(Eq, PartialEq, Hash)]
pub struct DenseBitSet<T> {
    domain_size: usize,
    words: Vec<Word>,
    marker: PhantomData<T>,
}

impl<T: Idx> DenseBitSet<T> {
    #[inline]
    pub fn new_empty(domain_size: usize) -> Self {
        DenseBitSet {
            domain_size,
            words: vec![0; num_words(domain_size)],
            marker: PhantomData,
        }
    }

    #[inline]
    pub fn new_filled(domain_size: usize) -> Self {
        let mut set = DenseBitSet {
            domain_size,
            words: vec![!0; num_words(domain_size)],
            marker: PhantomData,
        };
        clear_excess_bits(domain_size, &mut set.words);
        set
    }

    #[inline]
    pub fn domain_size(&self) -> usize {
        self.domain_size
    }

    #[inline]
    pub fn clear(&mut self) {
        self.words.fill(0);
    }

    #[inline]
    pub fn clear_to(&mut self, domain_size: usize) {
        self.domain_size = domain_size;
        self.words.clear();
        self.words.resize(num_words(domain_size), 0);
    }

    #[inline]
    pub fn count(&self) -> usize {
        self.words.iter().map(|word| word.count_ones() as usize).sum()
    }

    #[inline]
    pub fn contains(&self, elem: T) -> bool {
        let index = elem.index();
        if index >= self.domain_size {
            outside_domain(index, self.domain_size);
        }
        let (word, mask) = word_index_and_mask(index);
        unsafe { *self.words.get_unchecked(word) & mask != 0 }
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.words.iter().all(|&word| word == 0)
    }

    #[inline]
    pub fn insert(&mut self, elem: T) -> bool {
        let index = elem.index();
        if index >= self.domain_size {
            outside_domain(index, self.domain_size);
        }
        let (word, mask) = word_index_and_mask(index);
        let slot = unsafe { self.words.get_unchecked_mut(word) };
        let old = *slot;
        *slot = old | mask;
        old & mask == 0
    }

    #[inline]
    pub fn remove(&mut self, elem: T) -> bool {
        let index = elem.index();
        if index >= self.domain_size {
            outside_domain(index, self.domain_size);
        }
        let (word, mask) = word_index_and_mask(index);
        let slot = unsafe { self.words.get_unchecked_mut(word) };
        let old = *slot;
        *slot = old & !mask;
        old & mask != 0
    }

    #[inline]
    pub fn set(&mut self, elem: T, value: bool) -> bool {
        if value { self.insert(elem) } else { self.remove(elem) }
    }

    pub fn insert_range(&mut self, range: impl RangeBounds<T>) {
        let Some((start, end)) = inclusive_start_end(range, self.domain_size) else {
            return;
        };
        let (start_word, start_mask) = word_index_and_mask(start);
        let (end_word, end_mask) = word_index_and_mask(end);
        if start_word == end_word {
            self.words[start_word] |= end_mask | (end_mask - start_mask);
            return;
        }
        self.words[start_word] |= !(start_mask - 1);
        for word in &mut self.words[start_word + 1..end_word] {
            *word = !0;
        }
        self.words[end_word] |= end_mask | (end_mask - 1);
    }

    pub fn insert_all(&mut self) {
        self.words.fill(!0);
        clear_excess_bits(self.domain_size, &mut self.words);
    }

    #[inline]
    pub fn iter(&self) -> BitIter<'_, T> {
        BitIter::new(&self.words)
    }

    #[inline]
    pub fn first(&self) -> Option<T> {
        self.iter().next()
    }

    #[inline]
    pub fn superset(&self, other: &DenseBitSet<T>) -> bool {
        assert_eq!(self.domain_size, other.domain_size);
        self.words.iter().zip(&other.words).all(|(&a, &b)| a & b == b)
    }

    #[inline]
    pub fn intersects(&self, other: &DenseBitSet<T>) -> bool {
        assert_eq!(self.domain_size, other.domain_size);
        self.words.iter().zip(&other.words).any(|(&a, &b)| a & b != 0)
    }

    #[inline]
    pub fn union(&mut self, other: &DenseBitSet<T>) -> bool {
        assert_eq!(self.domain_size, other.domain_size);
        bitwise(&mut self.words, &other.words, |a, b| a | b)
    }

    #[inline]
    pub fn subtract(&mut self, other: &DenseBitSet<T>) -> bool {
        assert_eq!(self.domain_size, other.domain_size);
        bitwise(&mut self.words, &other.words, |a, b| a & !b)
    }

    #[inline]
    pub fn intersect(&mut self, other: &DenseBitSet<T>) -> bool {
        assert_eq!(self.domain_size, other.domain_size);
        bitwise(&mut self.words, &other.words, |a, b| a & b)
    }

    #[inline]
    pub fn words(&self) -> &[Word] {
        &self.words
    }

    #[inline]
    pub fn resize(&mut self, domain_size: usize) {
        self.words.resize(num_words(domain_size), 0);
        if domain_size < self.domain_size {
            clear_excess_bits(domain_size, &mut self.words);
        }
        self.domain_size = domain_size;
    }

    #[inline]
    pub const fn new() -> Self {
        DenseBitSet {
            domain_size: 0,
            words: Vec::new(),
            marker: PhantomData,
        }
    }
}

impl<T> Clone for DenseBitSet<T> {
    #[inline]
    fn clone(&self) -> Self {
        DenseBitSet {
            domain_size: self.domain_size,
            words: self.words.clone(),
            marker: PhantomData,
        }
    }

    #[inline]
    fn clone_from(&mut self, source: &Self) {
        self.domain_size = source.domain_size;
        self.words.clone_from(&source.words);
    }
}

impl<T: Idx> fmt::Debug for DenseBitSet<T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_list().entries(self.iter()).finish()
    }
}

impl<T> Default for DenseBitSet<T> {
    #[inline]
    fn default() -> Self {
        DenseBitSet {
            domain_size: 0,
            words: Vec::new(),
            marker: PhantomData,
        }
    }
}

pub struct BitIter<'a, T> {
    word: Word,
    offset: usize,
    words: std::slice::Iter<'a, Word>,
    marker: PhantomData<T>,
}

impl<'a, T: Idx> BitIter<'a, T> {
    #[inline]
    fn new(words: &'a [Word]) -> Self {
        BitIter {
            word: 0,
            offset: usize::MAX - (WORD_BITS - 1),
            words: words.iter(),
            marker: PhantomData,
        }
    }
}

impl<T: Idx> Iterator for BitIter<'_, T> {
    type Item = T;

    #[inline]
    fn next(&mut self) -> Option<T> {
        loop {
            if self.word != 0 {
                let bit = self.word.trailing_zeros() as usize;
                self.word &= self.word - 1;
                return Some(T::new(bit + self.offset));
            }
            self.word = *self.words.next()?;
            self.offset = self.offset.wrapping_add(WORD_BITS);
        }
    }
}

#[derive(Clone, PartialEq, Eq)]
pub struct GrowableBitSet<T: Idx> {
    set: DenseBitSet<T>,
}

impl<T: Idx> Default for GrowableBitSet<T> {
    #[inline]
    fn default() -> Self {
        GrowableBitSet::new_empty()
    }
}

impl<T: Idx> GrowableBitSet<T> {
    #[inline]
    pub fn new_empty() -> Self {
        GrowableBitSet {
            set: DenseBitSet::new_empty(0),
        }
    }

    #[inline]
    pub fn with_capacity(capacity: usize) -> Self {
        GrowableBitSet {
            set: DenseBitSet::new_empty(capacity),
        }
    }

    #[inline]
    pub fn ensure(&mut self, min_domain_size: usize) {
        if self.set.domain_size < min_domain_size {
            self.set.domain_size = min_domain_size;
        }
        let words = num_words(min_domain_size);
        if self.set.words.len() < words {
            self.set.words.resize(words, 0);
        }
    }

    #[inline]
    pub fn insert(&mut self, elem: T) -> bool {
        self.ensure(elem.index() + 1);
        self.set.insert(elem)
    }

    #[inline]
    pub fn remove(&mut self, elem: T) -> bool {
        self.ensure(elem.index() + 1);
        self.set.remove(elem)
    }

    #[inline]
    pub fn contains(&self, elem: T) -> bool {
        let (word, mask) = word_index_and_mask(elem.index());
        self.set.words.get(word).is_some_and(|&bits| bits & mask != 0)
    }

    #[inline]
    pub fn clear(&mut self) {
        self.set.clear();
    }

    #[inline]
    pub fn count(&self) -> usize {
        self.set.count()
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.set.is_empty()
    }

    #[inline]
    pub fn iter(&self) -> BitIter<'_, T> {
        self.set.iter()
    }
}

impl<T: Idx> fmt::Debug for GrowableBitSet<T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.set.fmt(f)
    }
}

#[derive(Clone, Eq, PartialEq, Hash)]
pub struct BitMatrix<R: Idx, C: Idx> {
    rows: usize,
    columns: usize,
    words: Vec<Word>,
    marker: PhantomData<(R, C)>,
}

impl<R: Idx, C: Idx> BitMatrix<R, C> {
    #[inline]
    pub fn new(rows: usize, columns: usize) -> Self {
        BitMatrix {
            rows,
            columns,
            words: vec![0; rows * num_words(columns)],
            marker: PhantomData,
        }
    }

    #[inline]
    pub fn rows(&self) -> usize {
        self.rows
    }

    #[inline]
    pub fn columns(&self) -> usize {
        self.columns
    }

    #[inline]
    fn range(&self, row: R) -> std::ops::Range<usize> {
        let row = row.index();
        assert!(row < self.rows, "row {row} outside {}", self.rows);
        let per_row = num_words(self.columns);
        row * per_row..(row + 1) * per_row
    }

    #[inline]
    fn locate(&self, row: R, column: C) -> (usize, Word) {
        let column = column.index();
        assert!(column < self.columns, "column {column} outside {}", self.columns);
        let (word, mask) = word_index_and_mask(column);
        (self.range(row).start + word, mask)
    }

    #[inline]
    pub fn insert(&mut self, row: R, column: C) -> bool {
        let (word, mask) = self.locate(row, column);
        let old = self.words[word];
        self.words[word] = old | mask;
        old & mask == 0
    }

    #[inline]
    pub fn remove(&mut self, row: R, column: C) -> bool {
        let (word, mask) = self.locate(row, column);
        let old = self.words[word];
        self.words[word] = old & !mask;
        old & mask != 0
    }

    #[inline]
    pub fn contains(&self, row: R, column: C) -> bool {
        let (word, mask) = self.locate(row, column);
        self.words[word] & mask != 0
    }

    #[inline]
    pub fn clear(&mut self) {
        self.words.fill(0);
    }

    #[inline]
    pub fn clear_row(&mut self, row: R) {
        let range = self.range(row);
        self.words[range].fill(0);
    }

    #[inline]
    pub fn iter(&self, row: R) -> BitIter<'_, C> {
        BitIter::new(&self.words[self.range(row)])
    }

    #[inline]
    pub fn count(&self, row: R) -> usize {
        self.words[self.range(row)].iter().map(|word| word.count_ones() as usize).sum()
    }

    #[inline]
    pub fn row_words(&self, row: R) -> &[Word] {
        &self.words[self.range(row)]
    }

    pub fn union_rows(&mut self, read: R, write: R) -> bool {
        let (read, write) = (self.range(read), self.range(write));
        let mut changed = 0;
        for (from, to) in read.zip(write) {
            let old = self.words[to];
            let new = old | self.words[from];
            self.words[to] = new;
            changed |= old ^ new;
        }
        changed != 0
    }

    pub fn union_row_with(&mut self, with: &DenseBitSet<C>, write: R) -> bool {
        assert_eq!(with.domain_size(), self.columns);
        let range = self.range(write);
        bitwise(&mut self.words[range], with.words(), |a, b| a | b)
    }

    pub fn subtract_row_with(&mut self, with: &DenseBitSet<C>, write: R) -> bool {
        assert_eq!(with.domain_size(), self.columns);
        let range = self.range(write);
        bitwise(&mut self.words[range], with.words(), |a, b| a & !b)
    }
}

impl<R: Idx, C: Idx> fmt::Debug for BitMatrix<R, C> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_list()
            .entries((0..self.rows).map(R::new).map(|row| (row, self.iter(row).collect::<Vec<C>>())))
            .finish()
    }
}
