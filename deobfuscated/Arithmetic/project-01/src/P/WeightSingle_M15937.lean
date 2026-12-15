import P.PrimeBlockHypotheses_M94776

noncomputable section
namespace w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart.NaturalScalarFamilyCondition
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.translated_modular_norm w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart
open w_arith.ridout_form_condition (lifting_degree_bound theta_table_size recursive_weight_bound_1)

namespace block_weight_filtration_membership

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}

private abbrev single_variable_term (r m : ℕ) (y : SevenIndexConstraint r) : RelationTerm (block_index r m) := ⟨(y, 0), Nat.succ_pos m⟩

omit [Fact p.Prime] in
private theorem map_variable_pow_eq_monomial (y : SevenIndexConstraint r) (N : ℕ) :
    disjoint_average_norm_dist_bounds p (block_index r m) K (X y ^ N) = monomial (Finsupp.single (single_variable_term r m y) (p ^ m * N)) 1 := by
  rw [map_pow, ← X_pow_eq_monomial]
  simp [disjoint_average_norm_dist_bounds, exists_universal_support_polynomial, block_index, single_variable_term, ← pow_mul]

private theorem weight_single_1 (y : SevenIndexConstraint r) (N : ℕ) (ω : SevenIndexConstraint r → ℝ) :
    finrank_adjoin_le_card_of_galois_labels p ω (Finsupp.single (single_variable_term r m y) (p ^ m * N)) = N * ω y := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  rw [finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_single, nsmul_eq_mul]
  simp only [exists_monic_division_degree_bound, block_index]
  push_cast
  field_simp
  ring

private theorem variable_pow_mem_weight_filtration (y : SevenIndexConstraint r) (N : ℕ) {ω : SevenIndexConstraint r → ℝ} {γ : ℝ} (h : N * ω y ≤ γ) :
    disjoint_average_norm_dist_bounds p (block_index r m) K (X y ^ N) ∈ weight_filtration_1 p (block_index r m) K ω γ := by
  rw [map_variable_pow_eq_monomial]
  refine mem_iff_support_weight_le.2 fun a ha => ?_
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), weight_single_1]
  exact h

private theorem lifting_degree_add_le_theta_table_size {q s l m κ r : ℕ} (hq : 1 ≤ q) (hr : 2 ≤ r) :
    lifting_degree_bound q s l m + κ ≤ theta_table_size 1 q r s l m κ := by
  unfold theta_table_size
  have h_loc_20398 : 0 < r ^ 4 := by positivity
  have hst : lifting_degree_bound q s l m + κ ≤ w_arith.ridout_form_condition.geometric_stage_bound 1 q s l m κ (1 + 1) := by
    simp only [w_arith.ridout_form_condition.geometric_stage_bound, w_arith.ridout_form_condition.arithmetic_growth_bound_1]
    exact (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (by positivity))
  have hc : 0 < 100 * 1 * q * r ^ 4 := Nat.mul_pos (Nat.mul_pos (by norm_num) hq) h_loc_20398
  exact le_trans (by omega) (Nat.le_mul_of_pos_left _ hc)

end block_weight_filtration_membership

open block_weight_filtration_membership in
theorem variable_power_mem_weight_filtrations : block_weight_filtration_membership := by
  intro q s l m κ r hq hr p _ K _ δ hδ τ hτ
  have hN : lifting_degree_bound q s l m + δ ≤ lifting_degree_bound q s l m + κ := by omega
  have hS := lifting_degree_add_le_theta_table_size (s := s) (l := l) (m := m) (κ := κ) hq hr
  refine ⟨variable_pow_mem_weight_filtration _ _ ?_, variable_pow_mem_weight_filtration _ _ ?_⟩
  · simp only [Pi.one_apply, mul_one]
    exact_mod_cast hN.trans hS
  · have hw : τ SevenIndexConstraint.auxiliary_variable_polynomial_transform ≤ w_arith.ridout_form_condition.family_evaluation q r (τ ∘ seven_constraint_index r) := le_max_left _ _
    have h0 : 0 ≤ τ SevenIndexConstraint.auxiliary_variable_polynomial_transform := hτ _
    have hN' : ((lifting_degree_bound q s l m + δ : ℕ) : ℝ) ≤ (lifting_degree_bound q s l m : ℝ) + κ := by exact_mod_cast hN
    simp only [recursive_weight_bound_1, Nat.cast_one, one_mul, sub_self, zero_mul, add_zero]
    exact (mul_le_mul_of_nonneg_right hN' h0).trans (mul_le_mul_of_nonneg_left hw (by positivity))

end w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart.NaturalScalarFamilyCondition
