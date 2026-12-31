"""
    TropicalMorphisms

Spaces of tropical morphisms to trees: gluing data (DT-morphisms), their graphs G and H, edge-length
matrices and multiplicities, canonical forms, walls and fibres over M_g^trop.

References: Draisma–Vargas, Part I (arXiv:1909.12924); Vargas, Part II (arXiv:2609.09109);
Robayo (arXiv:2410.23474).
"""
module TropicalMorphisms

import SHA
import nauty_jll
using SQLite, DBInterface
using Random: AbstractRNG
import Random
import Mmap

include("partitions.jl")
include("gluing.jl")
include("graph.jl")
include("linalg.jl")
include("canonical.jl")
include("fd.jl")
include("blowup.jl")
include("engine_a.jl")
include("seeds.jl")
include("enumerate.jl")
include("shards.jl")
include("fibre.jl")
include("derive.jl")

function __init__()
    _init_nauty()
    _init_digest_version()
end

export PartTable, parttable, partition_index, partition_from_blocks, blocks, block_string, blockcounts,
    rgs, block_masks, block_sizes, nblocks, refines, pjoin, pmeet
export Tree, GluingDatum, incidence, valencies, nleaves, genus, validity_errors, encode, decode, relabel
export GGraph, HEdge, build_graph, compute_core!, compute_H!, analyze_graph, is_trivalent_H,
    H_edge_list, H_bridges, r_values
export lcm_upto, row_numerators, scale_rows, exact_det, exact_rank, edge_length_matrix
export LabelledGraph, CanonResult, canonize, isomorphism_from, is_isomorphism, morphism_graph,
    morphism_digest, tree_graph, indexed_graph, multigraph, H_digest, canonize_v2, morphism_graph_v2, morphism_digest_v2,
    DIGEST_VERSION, dir_digest_version
export FDInfo, fd_analyze, row_scaling, fd_property_violations, tripod_blocks, cycle_dilation,
    has_cycle_dilation
export Theta, thetas, LocalOpt, local_options, local_options_paths, dtm_to_gluing, graph_from_lists
export EngineA, limit, Wall, splits, Chamber, EdgeResult, deform_edge, wall_balance
export ballot_sequences, caterpillar_H, caterpillar_seed
export FDNode, Enumeration, enumerate_fd, enumeration_summary
export WallCache, seen_before!, random_type_walk, create_shard, work_on_shard, open_catalog, open_db,
    digest_bytes, bytes_digest, SHARD_SCHEMA
export QQ, catalan, rsolve, metric_digest, FibrePoint, fibre_point, fibre_sum, fibre_summary,
    edge_automorphisms, edge_isomorphisms, Flip, flips, apply_flip, flip_path, caterpillar_fibre,
    lift_segment!, lift_to_type, NonGeneric
export finish_shard, pending_certification, MAX_CERTIFY_DEGREE, seed_with_fibre!
export path_to_caterpillar, reverse_flips, lift_along, lift_to_graph
export maybe_gc!
export open_typegraph, build_typegraph!, plan_exports!, plan_incremental!, seed_explored_neighbours!, certify_targets!, claim_job!, release_dead_jobs!,
    run_export_job, run_export_job_rust, finish_target_rust, aut_edge_order, chamber_weight, boundary_wall_count, shard_volume, is_bridge, contract_edge, DERIVED_SCHEMA,
    VOLUME_PRECISION, VOLUME_TOLERANCE, finish_target!, claim_finish!, end_finish!, release_dead_finishers!, reprioritize_exports!, remote_claimed,
    type_neighbours, caterpillar_type, caterpillar_distances, claim_radial!, fibre_seed_points, transfer_into!, new_transfer_sources
export limit_point, FibreAtPoint, fibre_over, fibre_predicates, graph_cycle_dilated, copy_point, all_types

end # module
