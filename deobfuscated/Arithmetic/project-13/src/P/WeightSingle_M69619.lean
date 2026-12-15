import P.ComapTrivialOrDiscrete_M85428
import P.MemBinaryPadicWeightFiltrationOfLe_M68218
import P.WittCoefficientConditionOfVariables_M14092
import P.WeightEqHeadAddSum_M93338
import P.ConstantMemWeightFiltration_M78305
import P.IdempotentBlockMemFiltration_M15284

noncomputable section
namespace w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart.NaturalScalarFamilyCondition
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.translated_modular_norm w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart
open w_arith.ridout_form_condition (witt_polynomial_submodule lifting_degree_bound scaled_arithmetic_degree_difference polynomial_index_count number_field_size_bound_1 arithmetic_growth_bound theta_table_size recursive_weight_bound_1)
open w_arith.ridout_form_condition.NaturalScalarFamilyCondition (polynomial_complexity_bound_1)
open w_arith.ridout_form_condition.NaturalScalarFamilyCondition.place_polynomial_vanishing_condition (mem_binary_padic_weight_filtration_of_le mem_mul_of_le_of_le mem_weight_filtration_mono_2 lifted_variable_mem_weight_filtration_one
  weight_filtration_estimate_1 degree_bound_lower_estimates)

private theorem recursive_weight_expansion (q r s l m κ : ℕ) (τ : SevenIndexConstraint r → ℝ) :
    recursive_weight_bound_1 1 q r s l m κ (τ ∘ seven_constraint_index r) 0 =
      (lifting_degree_bound q s l m + polynomial_index_count s l m) * family_evaluation q r τ - scaled_arithmetic_degree_difference r s l m * τ SevenIndexConstraint.beta := by
  simp only [recursive_weight_bound_1, w_arith.ridout_form_condition.family_evaluation, family_evaluation, Function.comp_apply, Nat.cast_one,
      one_mul]
  rfl

theorem polynomial_support_condition_holds_2 : polynomial_weight_filtration_estimate := by
  intro h_loc_16911 h_arg_10534 h_loc_15041 h_arg_5862 h_ne_79 q s l m κ r k hq hr hl hk p _ _ g₀ θ s₀ n₀ M hg₀ hθ hs₀ hn₀ hM h δ
      hh hδ h_loc_16210 τ hτ
  obtain ⟨-, hS2, -⟩ := degree_bound_lower_estimates (d := 1) (s := s) (l := l) (m := m) (κ := κ) le_rfl hq hr
  obtain ⟨n, WittCoordinateLift, A, h1, h2⟩ := h_ne_79 h_loc_16911 h_arg_10534 h_loc_15041 h_arg_5862 q s l m κ r k hq hr hl hk p
      (PrimeLocalAnalysis.padic_matrix_set_transform p) g₀ θ s₀ n₀ M
    hg₀ hθ hs₀ hn₀ hM h δ hh hδ h_loc_16210
  have hc : 16 * polynomial_complexity_bound_1 q r s l m κ ≤ theta_table_size 1 q r s l m κ := by unfold polynomial_complexity_bound_1; omega
  have h_loc_24255 : (4 * polynomial_complexity_bound_1 q r s l m κ : ℝ) ≤ k := by
    exact_mod_cast (show 4 * polynomial_complexity_bound_1 q r s l m κ ≤ k by omega)
  have hN : (2 * polynomial_complexity_bound_1 q r s l m κ : ℝ) + scaled_arithmetic_degree_difference r s l m + κ ≤
      ((theta_table_size 1 q r s l m κ / 2 : ℕ) : ℝ) := by
    exact_mod_cast (show 2 * polynomial_complexity_bound_1 q r s l m κ + scaled_arithmetic_degree_difference r s l m + κ ≤
        theta_table_size 1 q r s l m κ / 2 by omega)
  have h_loc_11712 : ∀ j, WittCoordinateLift j ∈ prime_block_hypotheses p q s l m κ r k g₀ θ s₀ n₀ M τ 1 := fun j => by
    obtain ⟨-, hd, h_diff_5, hlead⟩ := h2 j
    refine weight_filtration_estimate_1 (j := 0) (γ := recursive_weight_bound_1 1 q r s l m κ (τ ∘ seven_constraint_index r))
      (mem_binary_padic_weight_filtration_of_le hd (by linarith)) ?_ fun _ => mem_mul_of_le_of_le le_sup_left (mem_weight_filtration_mono_2 h_loc_24255) hlead
    rw [recursive_weight_expansion]
    exact h_diff_5 τ hτ
  have hy : disjoint_average_norm_dist_bounds p (block_index r m) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X SevenIndexConstraint.auxiliary_variable_polynomial_transform ^ lifting_degree_bound q s l m *
        aeval ![X SevenIndexConstraint.auxiliary_variable_polynomial_transform, X SevenIndexConstraint.exists_common_polynomial_denominator] h) =
      idempotent_block_polynomial p (PrimeLocalAnalysis.padic_matrix_set_transform p) r m SevenIndexConstraint.auxiliary_variable_polynomial_transform ^ lifting_degree_bound q s l m *
        disjoint_average_norm_dist_bounds p (block_index r m) (PrimeLocalAnalysis.padic_matrix_set_transform p) (aeval ![X SevenIndexConstraint.auxiliary_variable_polynomial_transform, X SevenIndexConstraint.exists_common_polynomial_denominator] h) := by
    rw [map_mul, map_pow]; rfl
  rw [hy, ← sub_add_cancel (_ * _)
    (∑ j, idempotent_block_polynomial p (PrimeLocalAnalysis.padic_matrix_set_transform p) r m SevenIndexConstraint.beta ^ scaled_arithmetic_degree_difference r s l m * WittCoordinateLift j * A j)]
  refine add_mem (mem_mul_of_le_of_le le_sup_right (mem_weight_filtration_mono_2 (by linarith)) h1)
      (Submodule.sum_mem _ fun j _ => ?_)
  rw [show idempotent_block_polynomial p (PrimeLocalAnalysis.padic_matrix_set_transform p) r m SevenIndexConstraint.beta ^ scaled_arithmetic_degree_difference r s l m * WittCoordinateLift j * A j =
    WittCoordinateLift j * (idempotent_block_polynomial p (PrimeLocalAnalysis.padic_matrix_set_transform p) r m SevenIndexConstraint.beta ^ scaled_arithmetic_degree_difference r s l m * A j) by ring]
  refine Submodule.mul_mem_mul (Submodule.mem_sup_left (h_loc_11712 j))
    (mem_binary_padic_weight_filtration_of_le (mul_mem_weight_filtration_add_2 (pow_mem_weight_filtration_4 (lifted_variable_mem_weight_filtration_one m SevenIndexConstraint.beta) _) (h2 j).1) ?_)
  simp only [mul_one]
  linarith

end w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart.NaturalScalarFamilyCondition

end

noncomputable section
namespace w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart.NaturalScalarFamilyCondition
open MvPolynomial w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart

namespace bounded_degree_certificate

theorem rename_eval_1 {σ τ ι K : Type} [Field K] (f : σ → τ) (g : ι → MvPolynomial σ K)
    (h : MvPolynomial ι K) : rename f (aeval g h) = aeval (fun i => rename f (g i)) h := by
  induction h using MvPolynomial.induction_on with
  | C a => rw [aeval_C, aeval_C, algebraMap_eq, rename_C, algebraMap_eq]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | mul_X p i hp => rw [map_mul, map_mul, hp, aeval_X, map_mul, aeval_X]

theorem auxiliary_transform_eq (r : ℕ) : seven_constraint_index r ridout_form_condition.SevenIndexConstraint.auxiliary_variable_polynomial_transform = SevenIndexConstraint.auxiliary_variable_polynomial_transform := rfl

theorem common_denominator_eq (r : ℕ) : seven_constraint_index r ridout_form_condition.SevenIndexConstraint.exists_common_polynomial_denominator = SevenIndexConstraint.exists_common_polynomial_denominator := rfl

theorem left_index_constraint_preserved (r : ℕ) : seven_constraint_index r ridout_form_condition.SevenIndexConstraint.left_index_constraint = SevenIndexConstraint.left_index_constraint := rfl

theorem right_index_constraint_preserved (r : ℕ) : seven_constraint_index r ridout_form_condition.SevenIndexConstraint.right_index_constraint = SevenIndexConstraint.right_index_constraint := rfl

end bounded_degree_certificate

open bounded_degree_certificate in
theorem bounded_degree_certificate_1 : bounded_degree_certificate := by
  intro K _ r h δ G c h0 hh hc
  obtain ⟨Q₁, Q₂, Q₃, h₁, h₂, h₃, hQ⟩ :=
    w_arith.ridout_form_condition.NaturalScalarFamilyCondition.polynomial_factorization K 1 r (fun _ => h) (fun _ => δ) G c 0 h0 hh hc
  refine ⟨rename (fun y => seven_constraint_index r y.1) Q₁, rename (fun y => seven_constraint_index r y.1) Q₂,
    rename (fun y => seven_constraint_index r y.1) Q₃, (totalDegree_rename_le _ _).trans h₁,
    (totalDegree_rename_le _ _).trans h₂, (totalDegree_rename_le _ _).trans h₃, ?_⟩
  have hR := congrArg (rename (fun y : ridout_form_condition.SevenIndexConstraint r × Fin 1 => seven_constraint_index r y.1)) hQ
  simp only [w_arith.ridout_form_condition.NaturalScalarFamilyCondition.enlarged_index_coordinate_polynomial, w_arith.ridout_form_condition.NaturalScalarFamilyCondition.scalar_coordinate_polynomial, map_add, map_mul, map_sub,
      map_pow,
    rename_X, rename_C, rename_eval_1, auxiliary_transform_eq, common_denominator_eq, left_index_constraint_preserved,
    right_index_constraint_preserved] at hR
  have wed_100 : (fun i => rename (fun y : ridout_form_condition.SevenIndexConstraint r × Fin 1 => seven_constraint_index r y.1)
      (![X (ridout_form_condition.SevenIndexConstraint.auxiliary_variable_polynomial_transform, 0), X (ridout_form_condition.SevenIndexConstraint.exists_common_polynomial_denominator, 0)] i)) =
      ![(X SevenIndexConstraint.auxiliary_variable_polynomial_transform : MvPolynomial (SevenIndexConstraint r) K), X SevenIndexConstraint.exists_common_polynomial_denominator] := by
    funext i
    fin_cases i <;> simp [auxiliary_transform_eq, common_denominator_eq]
  rw [wed_100] at hR
  exact hR

end w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart.NaturalScalarFamilyCondition

end

noncomputable section
namespace w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart.NaturalScalarFamilyCondition
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.translated_modular_norm w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart
open w_arith.ridout_form_condition (lifting_degree_bound theta_table_size geometric_stage_bound arithmetic_growth_bound_1 arithmetic_growth_bound)
open w_arith.ridout_form_condition.NaturalScalarFamilyCondition (semilinear_degree_transfer)

namespace weighted_ideal_estimate_1

theorem mem_weight_filtration_of_degree_le {p : ℕ} [Fact p.Prime] {r m : ℕ} {K : Type} [Field K]
    (f : MvPolynomial (SevenIndexConstraint r) K) {n : ℕ}
    (hf : f.totalDegree ≤ n) : disjoint_average_norm_dist_bounds p (block_index r m) K f ∈ weight_filtration_1 p (block_index r m) K 1 (n : ℝ) := by
  rw [f.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  refine mem_iff_support_weight_le.2 fun b hb => ?_
  rw [mem_weighted_polynomial_subspace_iff.1 (homogeneous_transform_mem (p := p) (fun _ => Nat.succ_pos m)
      (isHomogeneous_monomial _ rfl)) b hb]
  exact Nat.cast_le.2 ((le_totalDegree ha).trans hf)

theorem polynomial_average_bound {p : ℕ} [Fact p.Prime] {r m : ℕ} {K : Type} [Field K]
    {S : Submodule K (Pol_101 K (block_index r m))}
    {x f : MvPolynomial (SevenIndexConstraint r) K} {n : ℕ} (hx : disjoint_average_norm_dist_bounds p (block_index r m) K x ∈ S)
    (hf : f.totalDegree ≤ n) :
    disjoint_average_norm_dist_bounds p (block_index r m) K (x * f) ∈ S * weight_filtration_1 p (block_index r m) K 1 (n : ℝ) := by
  rw [map_mul]
  exact Submodule.mul_mem_mul hx (mem_weight_filtration_of_degree_le f hf)

theorem total_degree_mul_le_add_1 {σ K : Type} [Field K] {x y : MvPolynomial σ K} {m n : ℕ}
    (hx : x.totalDegree ≤ m)
    (hy : y.totalDegree ≤ n) : (x * y).totalDegree ≤ m + n :=
  (totalDegree_mul x y).trans (add_le_add hx hy)

theorem degree_bound_lower_estimates (q s l m κ r : ℕ) (hq : 1 ≤ q) (hr : 2 ≤ r) :
    polynomial_stage_bound_1 q s l m κ 1 = 8 * arithmetic_growth_bound_1 q s l m κ ∧ 24 * arithmetic_growth_bound_1 q s l m κ ≤
        theta_table_size 1 q r s l m κ / 2 := by
  refine ⟨by simp [polynomial_stage_bound_1, geometric_stage_bound], ?_⟩
  rw [Nat.le_div_iff_mul_le (by norm_num)]
  have h4 : 1 ≤ r ^ 4 := Nat.one_le_pow _ _ (by omega)
  have hqr : 1 ≤ q * r ^ 4 := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
  unfold theta_table_size
  simp only [geometric_stage_bound]
  set T := arithmetic_growth_bound q m + ridout_form_condition.arithmetic_degree_bound_4 s l m + lifting_degree_bound q s l m
  set S := arithmetic_growth_bound_1 q s l m κ
  calc 24 * S * 2 ≤ 1 * (100 * (T + 64 * S)) := by omega
    _ ≤ q * r ^ 4 * (100 * (T + 64 * S)) := Nat.mul_le_mul_right _ hqr
    _ = _ := by ring

end weighted_ideal_estimate_1

open weighted_ideal_estimate_1 in
theorem weighted_ideal_estimate : weighted_ideal_estimate_1 := by
  intro lattice_period_condition_holds h_lt_325 q s l m κ r k hq hr hk p _ _ g₀ θ s₀ n₀ M hM h δ h0 hh hδ
  obtain ⟨hG, hN⟩ := degree_bound_lower_estimates q s l m κ r hq hr
  set padic_matrix_set_transform := PrimeLocalAnalysis.padic_matrix_set_transform p
  set relation_witness_weight := lifting_degree_bound q s l m with h_loc_18871
  set B := arithmetic_growth_bound_1 q s l m κ with hB
  set G := polynomial_stage_bound_1 q s l m κ 1
  set N := theta_table_size 1 q r s l m κ / 2
  set c := semilinear_degree_transfer p padic_matrix_set_transform m M
  have hc : c ≠ 0 := (hM.map (semilinear_degree_transfer p padic_matrix_set_transform m)).ne_zero
  obtain ⟨Q₁, Q₂, Q₃, h1, h2, h3, hE⟩ := h_lt_325 padic_matrix_set_transform r h δ G c h0 hh hc
  set a := (X SevenIndexConstraint.auxiliary_variable_polynomial_transform : MvPolynomial (SevenIndexConstraint r) padic_matrix_set_transform)
  set u := (C c⁻¹ ^ G : MvPolynomial (SevenIndexConstraint r) padic_matrix_set_transform) with hu
  have hu1 : u * C c ^ G = 1 := by
    rw [hu, ← mul_pow, ← C_mul, inv_mul_cancel₀ hc, C_1, one_pow]
  have key : a ^ (relation_witness_weight + δ) = a ^ relation_witness_weight * aeval ![a, X SevenIndexConstraint.exists_common_polynomial_denominator] h * (u * Q₁) + a ^ G *
      (u * a ^ relation_witness_weight * Q₂) +
      (X SevenIndexConstraint.left_index_constraint * a + X SevenIndexConstraint.right_index_constraint * X SevenIndexConstraint.exists_common_polynomial_denominator - C c) * (u * a ^ relation_witness_weight * Q₃) := by
    rw [pow_add]
    linear_combination (u * a ^ relation_witness_weight) * hE - (a ^ δ * a ^ relation_witness_weight) * hu1
  have hB1 : relation_witness_weight + κ + 1 ≤ B := by rw [h_loc_18871, hB, arithmetic_growth_bound_1]
  have val_151 : 1 ≤ k := by omega
  have h_loc_9115 : disjoint_average_norm_dist_bounds p (block_index r m) padic_matrix_set_transform (X SevenIndexConstraint.left_index_constraint * a + X SevenIndexConstraint.right_index_constraint * X
      SevenIndexConstraint.exists_common_polynomial_denominator - C c) ∈
      witt_relation_span p padic_matrix_set_transform r m k (witt_constraint_polynomials_1 p padic_matrix_set_transform r (arithmetic_growth_bound q m) g₀ θ s₀ n₀ M) := by
    have e : (X SevenIndexConstraint.left_index_constraint * a + X SevenIndexConstraint.right_index_constraint * X SevenIndexConstraint.exists_common_polynomial_denominator - C c :
        MvPolynomial (SevenIndexConstraint r) padic_matrix_set_transform) =
        map (semilinear_degree_transfer p padic_matrix_set_transform m) (witt_constraint_polynomials_1 p padic_matrix_set_transform r (arithmetic_growth_bound q m) g₀ θ s₀ n₀ M 4) := by
      simp [a, c, witt_constraint_polynomials_1, witt_lift_of_bivariate_polynomial]
    rw [e]
    exact lattice_period_condition_holds p padic_matrix_set_transform r m k _ 4 val_151
  have hu0 : u.totalDegree ≤ 0 := by rw [hu, ← map_pow, totalDegree_C]
  have haK : (a ^ relation_witness_weight).totalDegree ≤ relation_witness_weight := (totalDegree_X_pow _ _).le
  rw [key, map_add, map_add]
  refine add_mem (add_mem (polynomial_average_bound ?_ ?_) (polynomial_average_bound ?_ ?_)) (polynomial_average_bound ?_ ?_)
  · exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  · have := total_degree_mul_le_add_1 hu0 h1
    omega
  · refine Submodule.mem_sup_left (Submodule.mem_sup_left ?_)
    rw [map_pow]
    exact Submodule.mem_span_singleton_self _
  · have := total_degree_mul_le_add_1 (total_degree_mul_le_add_1 hu0 haK) h2
    omega
  · exact Submodule.mem_sup_left (Submodule.mem_sup_right h_loc_9115)
  · have := total_degree_mul_le_add_1 (total_degree_mul_le_add_1 hu0 haK) h3
    omega

end w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart.NaturalScalarFamilyCondition

end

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

end

namespace w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart.NaturalScalarFamilyCondition

theorem number_field_polynomial_prime_estimate : exists_power_mem_weighted_poly_filtration :=
  prime_bound_of_polynomial_vanishing w_arith.ridout_form_condition.NaturalScalarFamilyCondition.polynomial_vanishing_condition_holds_1 polynomial_relation_condition_holds multivariate_degree_bound_holds_1 polynomial_coordinate_theorem witt_lift_mem_weighted_relation_span polynomial_support_condition_holds_2
      bounded_degree_certificate_1
    weighted_ideal_estimate variable_power_mem_weight_filtrations

end w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart.NaturalScalarFamilyCondition
