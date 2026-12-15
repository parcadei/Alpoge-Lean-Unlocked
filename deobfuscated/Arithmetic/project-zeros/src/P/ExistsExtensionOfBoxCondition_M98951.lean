module

public import P.ExistsResidueSpecialization_M99512
import P.DifferenceEqSumSelfPairings_M43184
import P.ExistsDualCoordinateExpansion_M56694

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.EquivariantPrimeFamilies
open MetricCone Had_100 weighted_atlas_transform EquivariantVectorCovectorFamily
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M : Fin_101.{0} K} {a : AdmissibleSubobjectAction (residue_linear_subgroup p) M} {X P L : EquivariantVectorCovectorFamily a}
private abbrev filtration_data_of_injective_cast (K : Type) [Field K] (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K] :
    Finset (OnePoint K) :=
  Finset.univ.map (exists_intermediate_field_with_indep_generators p)
private abbrev scaled_pair_sum (X : EquivariantVectorCovectorFamily a) (v : OnePoint K) : M.F := X.change_box_modulus (Function.invFun (exists_intermediate_field_with_indep_generators p) v)
section
omit [Infinite K] [CharP K p] [PerfectRing K p]
private theorem map_rat_mem_of_inv_nat_mem (s : OnePoint (ZMod p)) : exists_intermediate_field_with_indep_generators p s ∈ filtration_data_of_injective_cast K p :=
  Finset.mem_map_of_mem _ (Finset.mem_univ s)
private theorem marked_fiber_card : ((filtration_data_of_injective_cast K p).card : ℝ) = p + 1 := by
  simp only [filtration_data_of_injective_cast, map_representatives_univ, Nat.cast_add, Nat.cast_one]
private theorem integral_test_change_modulus (X : EquivariantVectorCovectorFamily a) :
    ∀ v ∈ filtration_data_of_injective_cast K p, isi_100 (scaled_pair_sum X v) = isi_100 (X.change_box_modulus OnePoint.infty) :=
  Finset.forall_mem_map.2 fun s _ => by simp only [scaled_pair_sum, inv_fun_apply_projective_lift]; exact EquivariantVectorCovectorFamily.equivariant_modulus_invariant X s _
private theorem pairing_scaled_pair_sum (h : theta_transformation_law L X) :
    ∀ v ∈ filtration_data_of_injective_cast K p, matrix_family_bilinear_form (scaled_pair_sum L v) (scaled_pair_sum X v) = has_line_deriv_at_pairing L X / 2 :=
  Finset.forall_mem_map.2 fun s _ => by simp only [scaled_pair_sum, inv_fun_apply_projective_lift]; exact h.change_modulus_pairing_eq_half s
end
private theorem pair_invariant_eq_linear_relation_index (X : EquivariantVectorCovectorFamily a) : X.S = isi_100 (linear_relation_space p (filtration_data_of_injective_cast K p) (scaled_pair_sum X)) := by
  rw [EquivariantVectorCovectorFamily.size_eq_prime_power_product, projective_weight_reindex]
private theorem exists_extension_of_box_condition (h : L.equivariant_pair_condition) :
    ∃ w : scalar_extension_condition_1 p M, FiberDegreeCompatibility (filtration_data_of_injective_cast K p) (scaled_pair_sum L) (isi_100 (L.change_box_modulus OnePoint.infty)) w := by
  refine FiniteFiltrationConfiguration.exists_extension_of_box_condition ⟨Finset.forall_mem_map.2 fun s _ =>
    Finset.forall_mem_map.2 fun t _ hst => ?_, integral_test_change_modulus L⟩
    (by simp only [filtration_data_of_injective_cast, map_representatives_univ]; exact Nat.succ_le_succ (Fact.out : p.Prime).two_le) ?_
  · simp only [scaled_pair_sum, inv_fun_apply_projective_lift]
    exact L.compatible_pair_of_ne_1 (ne_of_apply_ne _ hst)
  · rw [marked_fiber_card, ← pair_invariant_eq_linear_relation_index, (local_tests_at_infinity L).1 h]
    linarith

variable [IsAlgClosed K] (hM : M.paired_integrals_eq_diagonal = 1)
include hM
private theorem scaled_pair_sum_embedding (h : CompatibleThetaPair X P) : ∃ (d : ℝ) (φ : scalar_extension_condition_1 p M),
    PeriodicAffineRelations (filtration_data_of_injective_cast K p) (fun v => (2 / ((p : ℝ≥0) + 1)) • scaled_pair_sum P v) (scaled_pair_sum X) d φ := by
  have e : ((p : ℝ≥0) + 1) • (2 / ((p : ℝ≥0) + 1)) • P.change_box_modulus OnePoint.infty =
      (2 : ℝ≥0) • P.change_box_modulus OnePoint.infty := by
    rw [← mul_smul, mul_div_cancel₀ _ (by positivity)]
  refine ⟨_, exists_small_top_component_ne_zero (Finset.card_pos.2 ⟨_, map_rat_mem_of_inv_nat_mem OnePoint.infty⟩) ?_
    (Finset.forall_mem_map.2 fun s _ => ?_)
    (d := dist ((2 / ((p : ℝ≥0) + 1)) • P.change_box_modulus OnePoint.infty) (X.change_box_modulus OnePoint.infty)) ?_⟩
  · simp only [scaled_pair_sum, ← change_box_modulus_smul_weight]
    exact (pair_invariant_eq_linear_relation_index _).symm.trans (h.place_outside.scaled_equivariant_component_eq_zero hM)
  · simp only [scaled_pair_sum, inv_fun_apply_projective_lift, ← change_box_modulus_smul_weight]
    exact EquivariantVectorCovectorFamily.box_distance_independence _ _ _ _
  · rw [← pair_invariant_eq_linear_relation_index, h.eq, field_tower_derivation_property_of_uniformity, ← e, MetricCone.dist_smul_smul, marked_fiber_card, dist_comm]
    push_cast
    ring
theorem theta_pair_bilinear_bound (h : CompatibleThetaPair X P) {s t : OnePoint (ZMod p)} (hst : s ≠ t) (u) :
    -matrix_family_bilinear_form (X.change_box_modulus u) (P.change_box_modulus s ⊞₂ X.change_box_modulus t) ≤ (has_line_deriv_at_pairing P X - has_line_deriv_at_pairing X X) / 2 := by
  obtain ⟨d, φ, hφ⟩ := scaled_pair_sum_embedding hM h
  obtain ⟨w, hw⟩ := exists_extension_of_box_condition h.place_outside
  have key := hφ.compare_local_measure_profiles hw (integral_test_change_modulus P)
    (fun v wed_100 => by rw [integral_test_change_modulus X v wed_100]) (pairing_scaled_pair_sum h.compat.symm)
    (by rw [marked_fiber_card]; push_cast; field_simp)
    (by rw [div_lt_one (by positivity)]
        exact_mod_cast (Fact.out : p.Prime).two_le.trans_lt (lt_add_one p))
    (map_rat_mem_of_inv_nat_mem s) (map_rat_mem_of_inv_nat_mem t) (map_rat_mem_of_inv_nat_mem u) ((exists_intermediate_field_with_indep_generators p).injective.ne hst)
  simp only [scaled_pair_sum, inv_fun_apply_projective_lift] at key
  linarith [EquivariantVectorCovectorFamily.norm_sq_eq_add_of_orthogonal X OnePoint.infty, pairing_self_eq_norm_sq (X.f 0)]
theorem scaled_theta_pair_bound (h : CompatibleThetaPair X ((p : ℝ≥0) • L)) (hc : theta_transformation_law L X) {s t : OnePoint (ZMod p)}
    (hst : s ≠ t) (u) : -matrix_family_bilinear_form (L.change_box_modulus u) (X.change_box_modulus s ⊞₂ L.change_box_modulus t) ≤ (has_line_deriv_at_pairing X L - has_line_deriv_at_pairing L L) / 2 := by
  obtain ⟨d, φ, hφ⟩ := scaled_pair_sum_embedding hM h
  obtain ⟨w, hw⟩ := exists_extension_of_box_condition ((equivariant_pair_smul_iff hM).1 h.place_outside)
  simp only [scaled_pair_sum, change_box_modulus_smul_weight, ← mul_smul] at hφ
  have hp : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have key := hφ.eventually_plane_integral_estimate hw (integral_test_change_modulus L) (fun v wed_100 => by rw [integral_test_change_modulus X v wed_100]) (pairing_scaled_pair_sum hc)
    (by rw [marked_fiber_card]; push_cast; field_simp; ring)
    (by rw [← NNReal.coe_lt_coe]; push_cast; rw [div_mul_eq_mul_div, one_lt_div (by positivity)]
        linarith)
    (map_rat_mem_of_inv_nat_mem s) (map_rat_mem_of_inv_nat_mem t) (map_rat_mem_of_inv_nat_mem u) ((exists_intermediate_field_with_indep_generators p).injective.ne hst)
  simp only [scaled_pair_sum, inv_fun_apply_projective_lift] at key
  linarith [EquivariantVectorCovectorFamily.norm_sq_eq_add_of_orthogonal L OnePoint.infty, pairing_self_eq_norm_sq (L.f 0), matrix_family_pairing_comm (X.f 0) (L.f 0)]

end Ari_102.PrimeLocalAnalysis.EquivariantPrimeFamilies
