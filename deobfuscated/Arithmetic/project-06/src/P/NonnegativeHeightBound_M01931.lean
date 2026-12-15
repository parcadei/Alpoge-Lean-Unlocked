import P.ModelLiftingPrinciples_M89658
import P.PrimePowPos_M40766

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
open Ari_102 Ari_102.number_field_zeta_condition MetricCone NumberField translated_modular_norm

theorem nonnegative_height_bound_1 : disjoint_blocks_core_boundedness_condition := by
  intro h_loc_21951 h_loc_12706 h_le_3460 h_arg_11436 h_arg_7523 A n K hK 𝒜 σ _ _ _ _ Z w a b y y' e e' i i' c c' hF hy hy'
    hi hi' hc
  have hμ := hK.first_scale_nonneg
  have h_le_2407 := hK.prime_density_constant_le
  have h_le_5602 : 0 ≤ K.S.trdeg_of_independent_coordinate_polynomials := Real.sqrt_nonneg _
  have h_loc_4509 := hK.valuation_bound_le_one
  have hcc : (c : ℝ) + c' + 1 ≤ (K.Q : ℝ) ^ 60 := by
    have h₁ : ((c + c' : ℕ) : ℝ) ≤ (K.Q : ℝ) ^ 59 := by exact_mod_cast hc
    have h₂ := hK.mul_pow_le_of_mul_le (i := 59) (j := 60) (by norm_num)
    have h₃ := hK.one_le_relation_prime_pow 59
    push_cast at h₁
    linarith
  have h_loc_2028 : (c : ℝ) * K.μ + c' * K.μ + K.S.prime_density_constant < K.S.card := by
    refine hK.lt_card_of_cons_linear_independent ?_
    calc (c : ℝ) * K.μ + c' * K.μ + K.S.prime_density_constant ≤ ((c : ℝ) + c' + 1) * K.μ := by nlinarith
      _ ≤ (K.Q : ℝ) ^ 60 * K.μ := mul_le_mul_of_nonneg_right hcc hμ
  have h_le_6697 : c + c' ≤ K.Q ^ 200 :=
    hc.trans (Nat.pow_le_pow_right (by linarith [hK.hundred_le_Q]) (by norm_num))
  have hei_109 := (h_arg_7523 K hK).low c y hy.1 (le_trans (Nat.le_add_right c c') h_le_6697)
  have h_loc_3292 := (h_arg_7523 K hK).low c' y' hy'.1 (le_trans (Nat.le_add_left c' c) h_le_6697)
  have hπ := hK.analytic_component_size.1
  have lower : ∀ (d : σ × Fin n → ℝ≥0) (x : A.M.F) (f : ℝ) (j m : ℕ), 10 ≤ j → K.LieRepresentationData Z w d x f j m →
      K.S.PeriodicSubmodule Z w d x f ((10 : ℕ) * K.π) (m * K.μ) := by
    intro d x f j m hj hx
    refine (h_loc_21951 K.S).mono hx.2 le_rfl fun P hP hR => (h_le_3460 K.S P Z w d x f _ hP hR).mab_100 x f _
      (by simp) ?_
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hπ.le
  have hM := h_arg_11436 K.S Z w a b y y' e e' _ _ _ hF hei_109 h_loc_3292 (lower a y e i c hi hy)
    (lower b y' e' i' c' hi' hy') h_loc_2028
  refine ⟨hM.1.trans (by linarith), hM.2.1.trans (by nlinarith), hM.2.2.1, hM.2.2.2.2,
    (h_loc_12706 K.S a b).2.2⟩

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
