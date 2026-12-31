//! Rust port of the TropicalMorphisms workers. Indices are 0-based throughout;
//! encodings and digests are bit-compatible with the Julia package.

pub mod blowup;
pub mod canon;
pub mod canonical_datum;
pub mod cases;
pub mod engine;
pub mod fd;
pub mod gluing;
pub mod graph;
pub mod linalg;
pub mod partitions;
pub mod worker;

pub use canon::{Canon, Canonizer, Digest, LabelledGraph};
pub use gluing::{GluingDatum, Tree, TreeLike};
pub use graph::{GGraph, HEdge};
pub use partitions::PartTable;
