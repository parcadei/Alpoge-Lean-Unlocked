import P.ModelLiftingPrinciples_M74246
import P.PrimePowPos_M66878

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.E.RationalUltrascale
open Ari_102 Ari_102.number_field_zeta_condition MetricCone w_arith.E.SubmoduleLimitModel w_arith.E.BlockNormalForm

theorem nonnegative_height_bound_1 : disjoint_blocks_core_boundedness_condition := by
  intro logarithmic_bound_data h_arg_7523 A d n K hK σ _ _ Z a b y y' e e' i i' c c' hF hy hy' hi hi' hc
  obtain ⟨-, -, -, -, -, -, -, -, -, -, h_le_1485, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h_loc_13804, hNM, -, -, h_le_1228, -, -⟩ :=
    logarithmic_bound_data.rep
  have hL := h_arg_7523 K hK
  have hπ := hK.analytic_component_size.1
  have hμ := hK.first_scale_nonneg
  have h_le_2407 := hK.prime_density_constant.2.1
  have h_loc_4316 := hK.prime_density_constant.1
  have h_le_1868 : 0 ≤ (c : ℝ) * K.μ := mul_nonneg (Nat.cast_nonneg c) hμ
  have h_le_1362 : 0 ≤ (c' : ℝ) * K.μ := mul_nonneg (Nat.cast_nonneg c') hμ
  have h_le_5602 : 0 ≤ K.S.trdeg_of_independent_coordinate_polynomials := Real.sqrt_nonneg _
  have h_loc_4509 := hK.valuation_bound_le_one
  have hcc : (c : ℝ) + c' + 1 ≤ (K.Q : ℝ) ^ 60 := by
    have h₁ : ((c + c' : ℕ) : ℝ) ≤ (K.Q : ℝ) ^ 59 := by exact_mod_cast hc
    have h₂ := hK.mul_pow_le_of_mul_le (i := 59) (j := 60) (by norm_num)
    have h₃ := hK.one_le_relation_prime_pow 59
    push_cast at h₁
    linarith
  have h_loc_2028 : (c : ℝ) * K.μ + c' * K.μ + 0 + K.S.prime_density_constant < K.S.W.card := by
    refine hK.lt_card_of_cons_linear_independent ?_
    calc (c : ℝ) * K.μ + c' * K.μ + 0 + K.S.prime_density_constant ≤ ((c : ℝ) + c' + 1) * K.μ := by nlinarith
      _ ≤ (K.Q : ℝ) ^ 60 * K.μ := mul_le_mul_of_nonneg_right hcc hμ
  have h_loc_15417 : (c : ℝ) * K.μ + 0 < K.S.W.card := by
    refine lt_of_le_of_lt ?_ h_loc_2028
    linarith
  have h_loc_10975 : (c' : ℝ) * K.μ + 0 < K.S.W.card := by
    refine lt_of_le_of_lt ?_ h_loc_2028
    linarith
  have h_loc_3705 : 1 ≤ K.Q := le_trans (by norm_num) hK.hundred_le_Q
  have h_le_6738 : c ≤ K.Q ^ 60 := le_trans (Nat.le_add_right c c') (hc.trans (pow_le_pow_right₀ h_loc_3705 (by norm_num)))
  have h_le_6228 : c' ≤ K.Q ^ 60 := le_trans (Nat.le_add_left c' c) (hc.trans (pow_le_pow_right₀ h_loc_3705 (by norm_num)))
  have hei_109 := hL.low c y hy.1 h_le_6738
  have h_loc_3292 := hL.low c' y' hy'.1 h_le_6228
  have hp : ∀ j : ℕ, 10 ≤ j → 10 * K.π ≤ (j : ℝ) * K.π := fun j hj =>
    mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hπ.le
  have r : PeriodicSubmodule K.S Z a y e (10 * K.π) (c * K.μ) :=
    h_le_1485 K.S Z (fun P E => K.S.ζ P E a) y e _ _ e _ _ hy.2 le_rfl (hp i hi) le_rfl
  have r' : PeriodicSubmodule K.S Z b y' e' (10 * K.π) (c' * K.μ) :=
    h_le_1485 K.S Z (fun P E => K.S.ζ P E b) y' e' _ _ e' _ _ hy'.2 le_rfl (hp i' hi') le_rfl
  have hD := h_loc_13804 K.S Z a b y y' e e' _ _ _ _ r r' hei_109 h_loc_3292 hF h_loc_2028
  have hN := hNM K.S Z a y e _ _ _ r hF h_loc_15417
  have hN' := hNM K.S Z b y' e' _ _ _ r' hF h_loc_10975
  have hI := h_le_1228 K.S Z a b y y' e e' _ _ _ _ r r' hei_109 h_loc_3292 hF h_loc_2028
  have lie_bracket_eq_zero_of_ne : 0 ≤ e' := (abs_nonneg _).trans hN'.2.2
  have hny : isi_100 y ≤ g_of_lefschetz_and_symmetric_operators K.S a 0 + e := by linarith [(abs_le.1 hN.1).2]
  refine ⟨hD.1.trans (by linarith), ?_, hN.2.1, hN.2.2, ?_⟩
  · refine hI.trans ?_
    have h₁ : e' * isi_100 y ≤ e' * (g_of_lefschetz_and_symmetric_operators K.S a 0 + e) := mul_le_mul_of_nonneg_left hny lie_bracket_eq_zero_of_ne
    have h₂ : K.S.trdeg_of_independent_coordinate_polynomials ^ 2 / 2 ≤ 1 := by nlinarith
    nlinarith
  · simp [g_of_lefschetz_and_symmetric_operators, map_111]

end w_arith.E.RationalUltrascale
