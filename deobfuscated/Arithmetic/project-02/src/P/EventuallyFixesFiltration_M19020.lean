module

public import P.Core_M84332
public import P.ExistsResidueSpecialization_M85227
import P.CompletionLimitOfLieRelations_M92440

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
open MetricCone Had_100 FiniteSets
set_option warn.classDefReducibility false
universe u

variable {X : Type} [MetricSpace X] [Had_100 X] [MulAction (configuration_permutation_subgroup prime_measure_index) X] [IsIsometricSMul (configuration_permutation_subgroup prime_measure_index) X]

abbrev eventually_fixes_filtration (X : Type) [MulAction (configuration_permutation_subgroup prime_measure_index) X] (Z : RelationTerm prime_measure_index) : Set X := MulAction.fixedPoints (trace_span_of_paired_scalars Z) X

omit [MetricSpace X] [Had_100 X] [IsIsometricSMul (configuration_permutation_subgroup prime_measure_index) X] in
private theorem mem_stabilizer_of_le {H : Subgroup (configuration_permutation_subgroup prime_measure_index)} {p : X} :
    p ∈ MulAction.fixedPoints H X ↔ ∀ g ∈ H, g • p = p := ⟨fun h g hg => h ⟨g, hg⟩, fun h g => h g.1 g.2⟩

omit [MetricSpace X] [Had_100 X] [IsIsometricSMul (configuration_permutation_subgroup prime_measure_index) X] in
private theorem orbit_mono {H H' : Subgroup (configuration_permutation_subgroup prime_measure_index)} (h : H ≤ H') :
    MulAction.fixedPoints H' X ⊆ MulAction.fixedPoints H X :=
  fun _ hp => mem_stabilizer_of_le.2 fun g hg => mem_stabilizer_of_le.1 hp g (h hg)

private theorem fixed_points_subgroup_nonempty_closed_convex (h : (MulAction.fixedPoints (configuration_permutation_subgroup prime_measure_index) X).Nonempty) (H : Subgroup (configuration_permutation_subgroup prime_measure_index)) :
    NonemptyClosedConvexSet (MulAction.fixedPoints H X) :=
  have : IsIsometricSMul H X := ⟨fun g => isometry_smul X g.1⟩
  fixed_points_closed_convex (h.imp fun _ hp g => hp g.1)

private theorem proj_smul_1 {K K' : Set X} (hK : NonemptyClosedConvexSet K) (g : configuration_permutation_subgroup prime_measure_index) (e : ∀ y, g • y ∈ K' ↔ y ∈ K)
    (p : X) : proj K' (g • p) = g • proj K p := by
  have image : (g • ·) '' K = K' := by
    ext y
    exact ⟨fun ⟨z, hz, hy⟩ => hy ▸ (e z).2 hz, fun hy => ⟨g⁻¹ • y, (e _).1 (by simpa using hy), by simp⟩⟩
  rw [← image]
  exact (isometry_proj (isometry_smul X g) hK p).symm

private theorem smul_proj_fixed_points (h : (MulAction.fixedPoints (configuration_permutation_subgroup prime_measure_index) X).Nonempty) {H : Subgroup (configuration_permutation_subgroup prime_measure_index)}
    {s : configuration_permutation_subgroup prime_measure_index} (comm : ∀ g ∈ H, s * g = g * s) {p : X} (hp : s • p = p) :
    s • proj (MulAction.fixedPoints H X) p = proj (MulAction.fixedPoints H X) p := by
  rw [← proj_smul_1 (K' := MulAction.fixedPoints H X) (fixed_points_subgroup_nonempty_closed_convex h H) s, hp]
  intro y
  refine mem_stabilizer_of_le.trans (.trans (forall₂_congr fun g hg => ?_) mem_stabilizer_of_le.symm)
  rw [← mul_smul, ← comm g hg, mul_smul, smul_left_cancel_iff]

omit [Had_100 X] in
private theorem uniformization_distance_bound {g s : configuration_permutation_subgroup prime_measure_index} {q q'' : X} (hq : (s * g * s⁻¹) • q = q) (hs : s • q'' = q'') :
    dist (g • q) q ≤ 4 * dist q'' q := by
  have mab_100 : dist (s • q) q ≤ 2 * dist q'' q := by
    have exi_200 := dist_triangle (s • q) (s • q'') q
    rw [_root_.dist_smul, dist_comm q q'', hs] at exi_200
    linarith
  have first : dist (s • g • q) q = dist (s • q) q :=
    calc dist (s • g • q) q = dist ((s * g * s⁻¹) • s • q) ((s * g * s⁻¹) • q) := by
          rw [hq]; simp [mul_smul]
      _ = dist (s • q) q := _root_.dist_smul _ _ _
  have exi_200 := dist_triangle (s • g • q) q (s • q)
  rw [_root_.dist_smul, first, dist_comm q] at exi_200
  linarith

private theorem proj_mem_inter_fixed (h : (MulAction.fixedPoints (configuration_permutation_subgroup prime_measure_index) X).Nonempty) {I I' : Finset prime_measure_index} {p : X}
    (hp : p ∈ eventually_fixes_filtration X (exists_integral_tuple_of_valuation_bound I')) :
    proj (⋂ S, MulAction.fixedPoints (completion_limit_of_lie_relations I I' S) X) p ∈ eventually_fixes_filtration X (exists_integral_tuple_of_valuation_bound (I ∩ I')) := by
  have ne : (⋂ S, MulAction.fixedPoints (completion_limit_of_lie_relations I I' S) X).Nonempty :=
    h.imp fun _ hy => Set.mem_iInter.2 fun _ g => hy g.1
  have cc := fun S => fixed_points_subgroup_nonempty_closed_convex h (completion_limit_of_lie_relations I I' S)
  have lim := tendsto_proj_antitone cc (fun _ _ le => orbit_mono (relation_family_monotone le)) ne p
  have mem := Set.mem_iInter.1 (proj_mem (NonemptyClosedConvexSet.nonempty_closed_convex_intersection cc ne) p)
  refine mem_stabilizer_of_le.2 fun g hg => dist_le_zero.1 ?_
  have zero := (tendsto_iff_dist_tendsto_zero.1 lim).const_mul 4
  rw [mul_zero] at zero
  refine ge_of_tendsto' zero fun S => ?_
  obtain ⟨s, the_104, comm, S', conj⟩ := exists_commuting_conjugator S hg
  exact uniformization_distance_bound (mem_stabilizer_of_le.1 (mem S') _ conj) (smul_proj_fixed_points h comm (mem_stabilizer_of_le.1 hp s the_104))

theorem fixed_point_projection (h : (MulAction.fixedPoints (configuration_permutation_subgroup prime_measure_index) X).Nonempty)
    (I I' : Finset prime_measure_index) (p : X) (hp : p ∈ MulAction.fixedPoints (trace_span_of_paired_scalars (exists_integral_tuple_of_valuation_bound I')) X) :
    proj (MulAction.fixedPoints (trace_span_of_paired_scalars (exists_integral_tuple_of_valuation_bound I)) X) p =
      proj (MulAction.fixedPoints (trace_span_of_paired_scalars (exists_integral_tuple_of_valuation_bound (I ∩ I'))) X) p := by
  have small : eventually_fixes_filtration X (exists_integral_tuple_of_valuation_bound (I ∩ I')) ⊆ eventually_fixes_filtration X (exists_integral_tuple_of_valuation_bound I) :=
    orbit_mono (trace_span_mono (finite_index_bound_antitone Finset.inter_subset_left))
  have fil_101 : eventually_fixes_filtration X (exists_integral_tuple_of_valuation_bound I) ⊆ ⋂ S, MulAction.fixedPoints (completion_limit_of_lie_relations I I' S) X :=
    Set.subset_iInter fun S => orbit_mono (relation_family_le_trace_span S)
  have cc := NonemptyClosedConvexSet.nonempty_closed_convex_intersection (fun S => fixed_points_subgroup_nonempty_closed_convex h (completion_limit_of_lie_relations I I' S)) ((fixed_points_subgroup_nonempty_closed_convex h _).ne.mono fil_101)
  have mem := proj_mem_inter_fixed (I := I) h hp
  rw [projection_eq_of_subset (fixed_points_subgroup_nonempty_closed_convex h _) cc fil_101 (small mem),
    projection_eq_of_subset (fixed_points_subgroup_nonempty_closed_convex h _) cc (small.trans fil_101) mem]
theorem fixed_filtration_closed_convex (h : (MulAction.fixedPoints (configuration_permutation_subgroup prime_measure_index) X).Nonempty) (Z : RelationTerm prime_measure_index) : NonemptyClosedConvexSet (eventually_fixes_filtration X Z) :=
  fixed_points_subgroup_nonempty_closed_convex h _
omit [MetricSpace X] [Had_100 X] [IsIsometricSMul (configuration_permutation_subgroup prime_measure_index) X] in
theorem eventually_fixes_antitone {Z Z' : RelationTerm prime_measure_index} (h : Z ≤ Z') : eventually_fixes_filtration X Z' ⊆ eventually_fixes_filtration X Z := orbit_mono (trace_span_mono h)
omit [MetricSpace X] [Had_100 X] [IsIsometricSMul (configuration_permutation_subgroup prime_measure_index) X] in
theorem fixed_locus_empty : eventually_fixes_filtration X (exists_integral_tuple_of_valuation_bound ∅) = MulAction.fixedPoints (configuration_permutation_subgroup prime_measure_index) X :=
  Set.ext fun _ => ⟨fun H g => H ⟨g, fun _ => funext fun n => absurd n.2 (Finset.notMem_empty _)⟩, fun H g => H g.1⟩
theorem filtration_inter (h : (MulAction.fixedPoints (configuration_permutation_subgroup prime_measure_index) X).Nonempty) (I I' : Finset prime_measure_index) :
    eventually_fixes_filtration X (exists_integral_tuple_of_valuation_bound I) ∩ eventually_fixes_filtration X (exists_integral_tuple_of_valuation_bound I') = eventually_fixes_filtration X (exists_integral_tuple_of_valuation_bound (I ∩ I')) := by
  refine Set.Subset.antisymm (fun p hp => ?_) (Set.subset_inter
    (eventually_fixes_antitone (finite_index_bound_antitone Finset.inter_subset_left)) (eventually_fixes_antitone (finite_index_bound_antitone Finset.inter_subset_right)))
  rw [← pro_108 (fixed_filtration_closed_convex h _) hp.1, fixed_point_projection h I I' p hp.2]
  exact proj_mem (fixed_filtration_closed_convex h _) p
theorem dist_proj_sq_bound (h : (MulAction.fixedPoints (configuration_permutation_subgroup prime_measure_index) X).Nonempty) (I I' : Finset prime_measure_index) (p : X) :
    dist p (proj (eventually_fixes_filtration X (exists_integral_tuple_of_valuation_bound (I ∩ I'))) p) ^ 2 ≤
      dist p (proj (eventually_fixes_filtration X (exists_integral_tuple_of_valuation_bound I)) p) ^ 2 + dist p (proj (eventually_fixes_filtration X (exists_integral_tuple_of_valuation_bound I')) p) ^ 2 :=
  dist_proj_inter_sq_le (K := fun I => eventually_fixes_filtration X (exists_integral_tuple_of_valuation_bound I))
    ⟨fun _ => fixed_filtration_closed_convex h _, filtration_inter h,
      fun S T y hy => (fixed_point_projection h S T y hy).symm ▸ proj_mem (fixed_filtration_closed_convex h _) y⟩ p I I'
theorem dist_proj_le_of_displacement (h : (MulAction.fixedPoints (configuration_permutation_subgroup prime_measure_index) X).Nonempty) (Z : RelationTerm prime_measure_index) (p : X) (r : ℝ)
    (hr : ∀ g ∈ trace_span_of_paired_scalars Z, dist (g • p) p ≤ r) : dist p (proj (eventually_fixes_filtration X Z) p) ≤ r := by
  have : IsIsometricSMul (trace_span_of_paired_scalars Z) X := ⟨fun g => isometry_smul X g.1⟩
  obtain ⟨y, hy, hd⟩ := exists_invariant_representative (G := trace_span_of_paired_scalars Z) p r fun g => hr g.1 g.2
  exact (dist_proj_le (fixed_filtration_closed_convex h Z) p hy).trans (dist_comm y p ▸ hd)

end Ari_102
