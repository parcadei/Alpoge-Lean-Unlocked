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
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M : Fin_101.{0} K} {a : AdmissibleSubobjectAction (residue_linear_subgroup p) M} {X P L : EquivariantVectorCovectorFamily a}

private abbrev filtration_data_of_injective_cast (K : Type) [Field K] (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K] : Finset (OnePoint K) :=
  Finset.univ.map (exists_intermediate_field_with_indep_generators p)
private abbrev scaled_pair_sum (X : EquivariantVectorCovectorFamily a) (v : OnePoint K) : M.F := X.change_box_modulus (Function.invFun (exists_intermediate_field_with_indep_generators p) v)
omit [Infinite K] [CharP K p] [PerfectRing K p] in
private theorem map_rat_mem_of_inv_nat_mem (s : OnePoint (ZMod p)) : exists_intermediate_field_with_indep_generators p s ∈ filtration_data_of_injective_cast K p := Finset.mem_map_of_mem _ (Finset.mem_univ s)
omit [Infinite K] [CharP K p] [PerfectRing K p] in
private theorem marked_fiber_card : ((filtration_data_of_injective_cast K p).card : ℝ) = p + 1 := by rw [map_representatives_univ, Nat.cast_succ]
private theorem pair_invariant_eq_linear_relation_index (X : EquivariantVectorCovectorFamily a) : X.S = isi_100 (linear_relation_space p (filtration_data_of_injective_cast K p) (scaled_pair_sum X)) := by rw [size_eq_prime_power_product, projective_weight_reindex]

private theorem exists_extension_of_box_condition (h : L.equivariant_pair_condition) :
    ∃ w : scalar_extension_condition_1 p M, FiberDegreeCompatibility (filtration_data_of_injective_cast K p) (scaled_pair_sum L) (isi_100 (L.change_box_modulus OnePoint.infty)) w := by
  have star : FiniteFiltrationConfiguration (filtration_data_of_injective_cast K p) (scaled_pair_sum L) (isi_100 (L.change_box_modulus OnePoint.infty)) := by
    refine ⟨fun u hu v wed_100 ne => L.compatible_pair_of_ne_1 ?_, fun _ _ => L.equivariant_modulus_invariant _ _⟩
    obtain ⟨s, -, rfl⟩ := Finset.mem_map.1 hu
    obtain ⟨t, -, rfl⟩ := Finset.mem_map.1 wed_100
    rw [inv_fun_apply_projective_lift, inv_fun_apply_projective_lift]
    exact fun e => ne (congrArg _ e)
  refine star.exists_extension_of_box_condition ?_ ?_
  · have := (Fact.out : p.Prime).two_le
    rw [map_representatives_univ]
    omega
  · rw [← pair_invariant_eq_linear_relation_index, (local_tests_at_infinity L).1 h, marked_fiber_card]
    exact le_of_eq (by ring)

variable [IsAlgClosed K] (hM : M.paired_integrals_eq_diagonal = 1)
include hM
private theorem scaled_pair_sum_embedding (h : CompatibleThetaPair X P) : ∃ (d : ℝ) (φ : scalar_extension_condition_1 p M),
    PeriodicAffineRelations (filtration_data_of_injective_cast K p) (fun v => (2 / ((p : ℝ≥0) + 1)) • scaled_pair_sum P v) (scaled_pair_sum X) d φ := by
  have map_aeval_eq_aeval_map_of_compatible := h.place_outside.scaled_equivariant_component_eq_zero hM
  rw [pair_invariant_eq_linear_relation_index] at map_aeval_eq_aeval_map_of_compatible
  simp only [← change_box_modulus_smul_weight]
  refine ⟨_, exists_small_top_component_ne_zero (by simp [card_one_point_triple]) map_aeval_eq_aeval_map_of_compatible (fun _ _ => box_distance_independence _ _ _ OnePoint.infty) ?_⟩
  have h₂ := MetricCone.dist_smul_smul ((p : ℝ≥0) + 1) (X.change_box_modulus OnePoint.infty) ((2 / ((p : ℝ≥0) + 1)) • P.change_box_modulus OnePoint.infty)
  rw [← mul_smul, mul_div_cancel₀ _ (by positivity), NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one] at h₂
  rw [← pair_invariant_eq_linear_relation_index, h.eq, field_tower_derivation_property_of_uniformity, h₂, marked_fiber_card, change_box_modulus_smul_weight, dist_comm]

theorem theta_pair_bilinear_bound (h : CompatibleThetaPair X P) {s t : OnePoint (ZMod p)} (hst : s ≠ t) (u) :
    -matrix_family_bilinear_form (X.change_box_modulus u) (P.change_box_modulus s ⊞₂ X.change_box_modulus t) ≤ (has_line_deriv_at_pairing P X - has_line_deriv_at_pairing X X) / 2 := by
  obtain ⟨d, φ, hφ⟩ := scaled_pair_sum_embedding hM h
  obtain ⟨w, hw⟩ := exists_extension_of_box_condition h.place_outside
  have hp : (1 : ℝ≥0) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have key := hφ.compare_local_measure_profiles hw (fun _ _ => P.equivariant_modulus_invariant _ _) (fun _ _ => X.norm_sq_eq_add_of_orthogonal _)
    (fun _ _ => h.compat.symm.change_modulus_pairing_eq_half _) (by rw [marked_fiber_card]; push_cast; field_simp)
    ((div_lt_one (by positivity)).2 (by rw [← one_add_one_eq_two]; gcongr)) (map_rat_mem_of_inv_nat_mem s) (map_rat_mem_of_inv_nat_mem t) (map_rat_mem_of_inv_nat_mem u)
    ((exists_intermediate_field_with_indep_generators p).injective.ne hst)
  simp only [scaled_pair_sum, inv_fun_apply_projective_lift] at key
  rw [has_line_deriv_at_pairing, has_line_deriv_at_pairing, pairing_self_eq_norm_sq]
  linarith

theorem scaled_theta_pair_bound (h : CompatibleThetaPair X ((p : ℝ≥0) • L)) (hc : theta_transformation_law L X) {s t : OnePoint (ZMod p)} (hst : s ≠ t) (u) :
    -matrix_family_bilinear_form (L.change_box_modulus u) (X.change_box_modulus s ⊞₂ L.change_box_modulus t) ≤ (has_line_deriv_at_pairing X L - has_line_deriv_at_pairing L L) / 2 := by
  obtain ⟨d, φ, hφ⟩ := scaled_pair_sum_embedding hM h
  obtain ⟨w, hw⟩ := exists_extension_of_box_condition ((equivariant_pair_smul_iff hM).1 h.place_outside)
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  simp only [change_box_modulus_smul_weight, ← mul_smul] at hφ
  have key := hφ.eventually_plane_integral_estimate hw (fun _ _ => L.equivariant_modulus_invariant _ _) (fun _ _ => X.norm_sq_eq_add_of_orthogonal _)
    (fun _ _ => hc.change_modulus_pairing_eq_half _) (by rw [marked_fiber_card]; push_cast; field_simp; ring)
    (by rw [← NNReal.coe_lt_coe]; push_cast; field_simp; linarith) (map_rat_mem_of_inv_nat_mem s) (map_rat_mem_of_inv_nat_mem t) (map_rat_mem_of_inv_nat_mem u)
    ((exists_intermediate_field_with_indep_generators p).injective.ne hst)
  simp only [scaled_pair_sum, inv_fun_apply_projective_lift] at key
  rw [norm_sq_eq_add_of_orthogonal] at key
  rw [has_line_deriv_at_pairing, has_line_deriv_at_pairing, pairing_self_eq_norm_sq, matrix_family_pairing_comm (X.f 0)]
  linarith

end Ari_102.PrimeLocalAnalysis.EquivariantPrimeFamilies
