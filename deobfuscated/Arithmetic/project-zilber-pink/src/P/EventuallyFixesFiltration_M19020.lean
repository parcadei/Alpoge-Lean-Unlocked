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
    p ∈ MulAction.fixedPoints H X ↔ ∀ g ∈ H, g • p = p :=
  ⟨fun hp g hg => hp ⟨g, hg⟩, fun hp g => hp g g.2⟩
omit [MetricSpace X] [Had_100 X] [IsIsometricSMul (configuration_permutation_subgroup prime_measure_index) X] in
private theorem orbit_mono {H H' : Subgroup (configuration_permutation_subgroup prime_measure_index)} (h : H ≤ H') :
    MulAction.fixedPoints H' X ⊆ MulAction.fixedPoints H X :=
  fun _ hp => mem_stabilizer_of_le.2 fun g hg => mem_stabilizer_of_le.1 hp g (h hg)
private theorem fixed_points_subgroup_nonempty_closed_convex (h : (MulAction.fixedPoints (configuration_permutation_subgroup prime_measure_index) X).Nonempty) (H : Subgroup (configuration_permutation_subgroup prime_measure_index)) :
    NonemptyClosedConvexSet (MulAction.fixedPoints H X) := by
  have : IsIsometricSMul H X := ⟨fun g => isometry_smul X (g : configuration_permutation_subgroup prime_measure_index)⟩
  exact fixed_points_closed_convex (let ⟨x, hx⟩ := h; ⟨x, mem_stabilizer_of_le.2 fun g _ => hx g⟩)
private theorem proj_smul_1 {K K' : Set X} (hK : NonemptyClosedConvexSet K) (g : configuration_permutation_subgroup prime_measure_index) (e : ∀ y, g • y ∈ K' ↔ y ∈ K)
    (p : X) : proj K' (g • p) = g • proj K p := by
  rw [isometry_proj (isometry_smul X g) hK p]
  congr 1
  ext y
  rw [Set.image_smul, Set.mem_smul_set_iff_inv_smul_mem, ← e, smul_inv_smul]
private theorem smul_proj_fixed_points (h : (MulAction.fixedPoints (configuration_permutation_subgroup prime_measure_index) X).Nonempty) {H : Subgroup (configuration_permutation_subgroup prime_measure_index)}
    {s : configuration_permutation_subgroup prime_measure_index} (comm : ∀ g ∈ H, s * g = g * s) {p : X} (hp : s • p = p) :
    s • proj (MulAction.fixedPoints H X) p = proj (MulAction.fixedPoints H X) p := by
  have e : ∀ y, s • y ∈ MulAction.fixedPoints H X ↔ y ∈ MulAction.fixedPoints H X := fun y => by
    simp only [mem_stabilizer_of_le]
    exact ⟨fun hy g hg => smul_left_cancel s (by rw [← mul_smul, comm g hg, mul_smul, hy g hg]),
      fun hy g hg => by rw [← mul_smul, ← comm g hg, mul_smul, hy g hg]⟩
  rw [← proj_smul_1 (fixed_points_subgroup_nonempty_closed_convex h H) s e p, hp]
omit [Had_100 X] in
private theorem uniformization_distance_bound {g s : configuration_permutation_subgroup prime_measure_index} {q q'' : X} (hq : (s * g * s⁻¹) • q = q) (hs : s • q'' = q'') :
    dist (g • q) q ≤ 4 * dist q'' q := by
  have h1 := dist_triangle (s • q) (s • q'') q
  have h2 := dist_triangle ((s * g * s⁻¹) • s • q) ((s * g * s⁻¹) • q) (s • q)
  rw [_root_.dist_smul, hs, dist_comm q] at h1
  rw [_root_.dist_smul, hq, ← mul_smul, inv_mul_cancel_right, mul_smul, _root_.dist_smul, dist_comm q] at h2
  linarith
private theorem proj_mem_inter_fixed (h : (MulAction.fixedPoints (configuration_permutation_subgroup prime_measure_index) X).Nonempty) {I I' : Finset prime_measure_index} {p : X}
    (hp : p ∈ eventually_fixes_filtration X (exists_integral_tuple_of_valuation_bound I')) :
    proj (⋂ S, MulAction.fixedPoints (completion_limit_of_lie_relations I I' S) X) p ∈ eventually_fixes_filtration X (exists_integral_tuple_of_valuation_bound (I ∩ I')) := by
  have ne : (⋂ S, MulAction.fixedPoints (completion_limit_of_lie_relations I I' S) X).Nonempty :=
    let ⟨x, hx⟩ := h; ⟨x, Set.mem_iInter.2 fun S => mem_stabilizer_of_le.2 fun g _ => hx g⟩
  have hq := proj_mem (NonemptyClosedConvexSet.nonempty_closed_convex_intersection (fun S => fixed_points_subgroup_nonempty_closed_convex h _) ne) p
  have lim := (tendsto_iff_dist_tendsto_zero.1
    (tendsto_proj_antitone (fun S => fixed_points_subgroup_nonempty_closed_convex h _) (fun _ _ hST => orbit_mono (relation_family_monotone hST)) ne p)).const_mul (4 : ℝ)
  rw [mul_zero] at lim
  refine mem_stabilizer_of_le.2 fun g hg => dist_le_zero.1 (ge_of_tendsto' lim fun S => ?_)
  obtain ⟨s, hs, comm, S', hS'⟩ := exists_commuting_conjugator S hg
  exact uniformization_distance_bound (mem_stabilizer_of_le.1 (Set.mem_iInter.1 hq S') _ hS')
    (smul_proj_fixed_points h comm (mem_stabilizer_of_le.1 hp s hs))
theorem fixed_point_projection (h : (MulAction.fixedPoints (configuration_permutation_subgroup prime_measure_index) X).Nonempty)
    (I I' : Finset prime_measure_index) (p : X) (hp : p ∈ MulAction.fixedPoints (trace_span_of_paired_scalars (exists_integral_tuple_of_valuation_bound I')) X) :
    proj (MulAction.fixedPoints (trace_span_of_paired_scalars (exists_integral_tuple_of_valuation_bound I)) X) p =
      proj (MulAction.fixedPoints (trace_span_of_paired_scalars (exists_integral_tuple_of_valuation_bound (I ∩ I'))) X) p := by
  have combine_arithmetic_bounds := proj_mem_inter_fixed (I := I) h hp
  have h_subset_61 : eventually_fixes_filtration X (exists_integral_tuple_of_valuation_bound (I ∩ I')) ⊆ ⋂ S, MulAction.fixedPoints (completion_limit_of_lie_relations I I' S) X :=
    Set.subset_iInter fun S => orbit_mono inf_le_left
  have hK := NonemptyClosedConvexSet.nonempty_closed_convex_intersection (fun S => fixed_points_subgroup_nonempty_closed_convex h _) ⟨_, h_subset_61 combine_arithmetic_bounds⟩
  exact (projection_eq_of_subset (fixed_points_subgroup_nonempty_closed_convex h _) hK (Set.subset_iInter fun S => orbit_mono (relation_family_le_trace_span S))
    (orbit_mono (trace_span_mono (finite_index_bound_antitone Finset.inter_subset_left)) combine_arithmetic_bounds)).trans
    (projection_eq_of_subset (fixed_points_subgroup_nonempty_closed_convex h _) hK h_subset_61 combine_arithmetic_bounds).symm
theorem fixed_filtration_closed_convex (h : (MulAction.fixedPoints (configuration_permutation_subgroup prime_measure_index) X).Nonempty) (Z : RelationTerm prime_measure_index) : NonemptyClosedConvexSet (eventually_fixes_filtration X Z) :=
  fixed_points_subgroup_nonempty_closed_convex h (trace_span_of_paired_scalars Z)
omit [MetricSpace X] [Had_100 X] [IsIsometricSMul (configuration_permutation_subgroup prime_measure_index) X] in
theorem eventually_fixes_antitone {Z Z' : RelationTerm prime_measure_index} (h : Z ≤ Z') : eventually_fixes_filtration X Z' ⊆ eventually_fixes_filtration X Z := orbit_mono (trace_span_mono h)
omit [MetricSpace X] [Had_100 X] [IsIsometricSMul (configuration_permutation_subgroup prime_measure_index) X] in
theorem fixed_locus_empty : eventually_fixes_filtration X (exists_integral_tuple_of_valuation_bound ∅) = MulAction.fixedPoints (configuration_permutation_subgroup prime_measure_index) X :=
  Set.ext fun _ => ⟨fun hp g => hp ⟨g, fun _ => funext fun n => (Finset.notMem_empty _ n.2).elim⟩,
    fun hp => mem_stabilizer_of_le.2 fun g _ => hp g⟩
theorem filtration_inter (h : (MulAction.fixedPoints (configuration_permutation_subgroup prime_measure_index) X).Nonempty) (I I' : Finset prime_measure_index) :
    eventually_fixes_filtration X (exists_integral_tuple_of_valuation_bound I) ∩ eventually_fixes_filtration X (exists_integral_tuple_of_valuation_bound I') = eventually_fixes_filtration X (exists_integral_tuple_of_valuation_bound (I ∩ I')) := by
  refine Set.Subset.antisymm (fun p ⟨h1, h2⟩ => ?_) (Set.subset_inter
    (eventually_fixes_antitone (finite_index_bound_antitone Finset.inter_subset_left)) (eventually_fixes_antitone (finite_index_bound_antitone Finset.inter_subset_right)))
  rw [← pro_108 (fixed_filtration_closed_convex h (exists_integral_tuple_of_valuation_bound I)) h1, fixed_point_projection h I I' p h2]
  exact proj_mem (fixed_filtration_closed_convex h _) p
theorem dist_proj_sq_bound (h : (MulAction.fixedPoints (configuration_permutation_subgroup prime_measure_index) X).Nonempty) (I I' : Finset prime_measure_index) (p : X) :
    dist p (proj (eventually_fixes_filtration X (exists_integral_tuple_of_valuation_bound (I ∩ I'))) p) ^ 2 ≤
      dist p (proj (eventually_fixes_filtration X (exists_integral_tuple_of_valuation_bound I)) p) ^ 2 + dist p (proj (eventually_fixes_filtration X (exists_integral_tuple_of_valuation_bound I')) p) ^ 2 := by
  have hb := proj_mem (fixed_filtration_closed_convex h (exists_integral_tuple_of_valuation_bound (I ∩ I'))) (proj (eventually_fixes_filtration X (exists_integral_tuple_of_valuation_bound I')) p)
  rw [← fixed_point_projection h I I' _ (proj_mem (fixed_filtration_closed_convex h _) p)] at hb
  exact (pow_le_pow_left₀ dist_nonneg (dist_proj_le (fixed_filtration_closed_convex h _) p hb) 2).trans
    (dist_proj_sq_le_1 (fixed_filtration_closed_convex h (exists_integral_tuple_of_valuation_bound I)) p _)
theorem dist_proj_le_of_displacement (h : (MulAction.fixedPoints (configuration_permutation_subgroup prime_measure_index) X).Nonempty) (Z : RelationTerm prime_measure_index) (p : X) (r : ℝ)
    (hr : ∀ g ∈ trace_span_of_paired_scalars Z, dist (g • p) p ≤ r) : dist p (proj (eventually_fixes_filtration X Z) p) ≤ r := by
  have : IsIsometricSMul (trace_span_of_paired_scalars Z) X := ⟨fun g => isometry_smul X (g : configuration_permutation_subgroup prime_measure_index)⟩
  obtain ⟨q, hq, hd⟩ := exists_invariant_representative (G := trace_span_of_paired_scalars Z) p r fun g => hr g g.2
  exact (dist_proj_le (fixed_filtration_closed_convex h Z) p hq).trans ((dist_comm p q).trans_le hd)

end Ari_102
