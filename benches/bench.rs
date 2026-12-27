//! Benchmarks, run by `just bench`. Criterion does the measuring and the
//! statistics; a timing loop written by hand is not a benchmark here.

use std::hint::black_box;

use criterion::{Criterion, criterion_group, criterion_main};

fn placeholder(c: &mut Criterion) {
    c.bench_function("placeholder", |b| {
        b.iter(|| black_box(1_u64) + black_box(1_u64));
    });
}

criterion_group!(benches, placeholder);
criterion_main!(benches);
