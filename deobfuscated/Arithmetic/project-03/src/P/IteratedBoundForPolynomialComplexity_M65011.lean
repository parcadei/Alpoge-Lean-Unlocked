import P.RelationCountingBound_M57774
import P.LatticePairComparisonLeIterate_M01878
import P.NumberFieldCountingEstimate_M73395
import P.IntegralConditionOfDvd_M96529
import P.ExtendAlgebraicallyIndependentCoordina_M80863
import P.ThetaValueFactorization_M02744

noncomputable section
namespace w_arith.AbelianHeights_1.GradedOperatorExpansion
open MvPolynomial w_arith.V.EffectiveForm_1 NumberField Height Module Fintype NumberFieldEmbeddings_1 ArithmeticAnalysis ComplexArithmetic.K
open scoped Nat

namespace growth_of_period_relation_degree

variable {H : ℕ → ℕ} {b n x : ℕ} (h : Num_100 H)
include h

theorem polynomial_height_le_iterate (hx : x ≤ H^[n] b) : cone_polynomial_height_bound x ≤ H^[n + 30] b := by
  unfold cone_polynomial_height_bound
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact w_arith.NatBounds.CommonModulusApproximation_1.parameter_expression_le_pow h (by decide) (by omega)
    | apply w_arith.NatBounds.CommonModulusApproximation_1.polynomial_size_le_iterate h | apply w_arith.NatBounds.CommonModulusApproximation_1.iterated_bound_for_arithmetic_complexity h
    | apply h.lev_100 | apply h.mat_101 | apply h.pow_le_span_bounded_monomials

theorem iterated_bound_for_polynomial_complexity (hx : x ≤ H^[n] b) : cone_polynomial_complexity_bound x ≤ H^[n + 32] b := by
  unfold cone_polynomial_complexity_bound
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | apply polynomial_height_le_iterate h | apply w_arith.NatBounds.CommonModulusApproximation_1.iterated_bound_for_arithmetic_complexity h
    | apply h.lev_100 | apply h.mat_101

end growth_of_period_relation_degree

theorem polynomial_point_condition_holds : growth_of_period_relation_degree := by
  intro G G' hG hF g M k n A δ _ Φ hM h₄ hk hcov hsize e r hr h_loc_16958 τ hτ
  obtain ⟨S, _, X, hA, decay, fil_101, fibre, -, s, hX⟩ := hF g M k n A δ Φ hM h₄ hk hcov hsize
  have h_loc_3537 : M ≠ 0 := by
    have : 0 < matrix_dimension_bound_1 g := by
      unfold matrix_dimension_bound_1
      positivity
    omega
  obtain ⟨ξ, hξ, h₀, h₁⟩ := hX τ hτ
  obtain ⟨c, hc, hl⟩ := fil_101 r hr
  obtain ⟨s', coordinate_values, h_loc_11991, c', d', c₀, -, -, -, hf⟩ := X.reduce s ξ hξ
  obtain ⟨j, hj⟩ := hl s' coordinate_values h_loc_11991
  have eva_108 : X.form s' coordinate_values j ≠ 0 := norm_pos_iff.1 ((mul_pos hc (Real.exp_pos _)).trans_le hj)
  have hΦ : Φ τ j ≠ 0 := by
    intro z
    have := congrFun hf j
    rw [h₁] at this
    simp only [z, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Pi.smul_apply,
      smul_eq_mul, pow_zero, mul_one] at this
    exact mul_ne_zero (pow_ne_zero _ c₀) eva_108 this.symm
  refine ⟨fun z => hΦ (congrFun z j), ?_⟩
  rintro L _ _ i y w ⟨κ, hy⟩ ⟨κ', hw⟩
  obtain ⟨χ, hχ, ne⟩ := holomorphic_norm_ne_zero finite_matrix_principle_2 exists_congruent_automorphic_nonzero h_loc_3537 h₄ hτ
  have hle : 4 ^ g ≤ 4 * k * (4 ^ g * (e + 1)) := by
    have : 1 ≤ 4 * k * (e + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
    calc 4 ^ g = 1 * 4 ^ g := (one_mul _).symm
      _ ≤ 4 * k * (e + 1) * 4 ^ g := Nat.mul_le_mul_right _ this
      _ = _ := by ring
  have card : Fintype.card (FiniteRelationWitnesses (Fin g) 2) + (4 * k * (4 ^ g * (e + 1)) - 4 ^ g) = 4 * k * (4 ^ g * (e + 1)) := by
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ← mul_pow, Nat.reduceMul]
    omega
  have comparison_value : ((4 ^ g * (e + 1) : ℕ) : ℝ) * (4 * r) < Real.pi / (32 * ((g + 1)! : ℝ)) := by
    push_cast
    linarith
  have key := X.num_100 hA (decay χ hχ) (fil_101 r hr) comparison_value card L i y 1 (w ^ 4) s ξ hξ κ 1
    ((n : ℂ) ^ 4 * κ' ^ 4) (h₀.trans hy) ((fibre s ξ).trans (funext fun _ => by simp))
    (h₁.trans (funext fun f => by simp [hw, mul_pow, mul_assoc])) fun c => by
      rw [h₀, theta_value_factorization hτ.1]
      exact mul_ne_zero (Complex.exp_ne_zero _) (ne c)
  have hC : (cone_polynomial_complexity_bound (exponent_bound_1 (G (g + M + A)) (4 * k) 0 (4 ^ g * (e + 1))) : ℝ) ≤
      G' (g + M + k + A + e) := by
    have g₀ := hG.1
    have a₁ : G (g + M + A) ≤ G^[4] (g + M + k + A + e) :=
      g₀.up (i := 1) (g₀.1 (by omega : g + M + A ≤ g + M + k + A + e)) (by norm_num)
    have a₂ : 4 * k ≤ G^[4] (g + M + k + A + e) :=
      g₀.mat_101 (w_arith.NatBounds.CommonModulusApproximation_1.parameter_expression_le_pow g₀ (by norm_num) (by norm_num))
        ((by omega : k ≤ g + M + k + A + e).trans (g₀.le_iterate_of_growth 3 _))
    have a₃ : 4 ^ g * (e + 1) ≤ G^[4] (g + M + k + A + e) :=
      g₀.mat_101 (g₀.pow_le_span_bounded_monomials (w_arith.NatBounds.CommonModulusApproximation_1.parameter_expression_le_pow g₀ (by norm_num) (by norm_num))
          ((by omega : g ≤ g + M + k + A + e).trans (g₀.le_iterate_of_growth 2 _)))
        (g₀.lev_100 ((by omega : e ≤ g + M + k + A + e).trans (g₀.le_iterate_of_growth 2 _))
          (w_arith.NatBounds.CommonModulusApproximation_1.parameter_expression_le_pow g₀ (by norm_num) (by norm_num)))
    have a₄ := w_arith.NatBounds.CommonModulusApproximation_1.exponent_bound_le_iterate g₀ a₁ a₂ (Nat.zero_le _) a₃
    exact_mod_cast hG.le (growth_of_period_relation_degree.iterated_bound_for_polynomial_complexity g₀ a₄) (by norm_num)
  rw [logHeight_pow, Nat.cast_sub hle] at key
  simp only [CharP.cast_eq_zero, zero_mul, add_zero] at key
  push_cast at key
  have d : (0 : ℝ) ≤ finrank ℚ L := Nat.cast_nonneg _
  have Y := logHeight_nonneg y
  have P : (1 : ℝ) ≤ 4 ^ g := one_le_pow₀ (by norm_num)
  have u : (1 : ℝ) ≤ e + 1 := by linarith [(Nat.cast_nonneg e : (0 : ℝ) ≤ e)]
  generalize (4 : ℝ) ^ g = E at key P
  generalize (e : ℝ) + 1 = U at key u ⊢
  generalize (cone_polynomial_complexity_bound (exponent_bound_1 (G (g + M + A)) (4 * k) 0 (4 ^ g * (e + 1))) : ℝ) = C at key hC
  have q : (0 : ℝ) < 4 * E * U := mul_pos (by linarith) (by linarith)
  have v : ((k : ℝ) - 1 / U) * logHeight y * (4 * E * U) = 4 * k * (E * U) * logHeight y - 4 * E * logHeight y := by
    field_simp
  refine le_of_mul_le_mul_right ?_ q
  rw [v]
  have r₁ : C * finrank ℚ L ≤ 4 * E * U * (G' (g + M + k + A + e) * finrank ℚ L) := by
    have : (1 : ℝ) ≤ 4 * E * U := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hC d, mul_nonneg (Nat.cast_nonneg (α := ℝ) (G' (g + M + k + A + e))) d]
  nlinarith

end w_arith.AbelianHeights_1.GradedOperatorExpansion
