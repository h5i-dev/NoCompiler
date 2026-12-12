//! Loop summaries in the explorer (Lean `NoCompiler.Rel.Summary`): [`sum`] jumps (a summarized
//! inner loop's effect and update facts, `Summary.Sum`/`SumJump`) and [`map`] jumps (the reads a
//! map summary checks and the zone it may write, `Summary.Map`/`MapJump`). They are methods of
//! the explorer's context, so they live under `reorder`.

pub(in crate::reorder) mod map;
pub(in crate::reorder) mod sum;
