import P.Jump_M35996
import P.BombieriLangHeightConjectureHolds_M88644
import P.ScaledAevalMemAdjoin_M65572
import P.ValuationCriterionOfAdjoin_M91745
import P.AlgebraicIndependentUpdateInv_M86228
import P.InvariantSiegelFamily_M53115

noncomputable section

namespace w_arith.PolynomialLinearAlgebra_1.Cone

open MvPolynomial Module w_arith.V w_arith.V.EffectiveForm_1 residue_model_polynomial_vector_condition
open MvPolynomial Module w_arith.V w_arith.V.EffectiveForm_1 residue_model_polynomial_vector_condition

namespace valuation_tower_comparison_holds

theorem powered_product_le_pow {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {a b Y V D : Γ} {m e L : ℕ}
    (hY : 1 ≤ Y) (hA : a * (Y * b) ≤ V ^ m) (hD : D ≤ Y ^ e) (hme_113 : e ≤ L) :
    a ^ L * (b ^ L * D) ≤ V ^ (m * L) :=
  calc a ^ L * (b ^ L * D) ≤ a ^ L * (b ^ L * Y ^ L) :=
        mul_le_mul' le_rfl (mul_le_mul' le_rfl (hD.trans (pow_le_pow_right' hY hme_113)))
    _ = (a * (Y * b)) ^ L := by rw [mul_pow, mul_pow]; ac_rfl
    _ ≤ (V ^ m) ^ L := pow_le_pow_left' hA L
    _ = V ^ (m * L) := (pow_mul _ _ _).symm

theorem ordered_group_power_comparison {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {a b Y D p W W' W₀ : Γ}
    {m e n k : ℕ} (hk : k = e + 2 * n * m) (hA : a * (Y * b) ≤ W' ^ m)
    (hD : a * (D * b) ≤ Y ^ e) (h3 : p * W' ≤ W₀) (hx : p ^ (k + 1) * W ≠ 0)
    (h4 : (p ^ (k + 1) * W)⁻¹ ≤ Y ^ (2 * n)) (h5 : p * W ≤ W₀) :
    a ^ (k + 1) * (b ^ (k + 1) * D) ≤ W₀ ^ (m * (k + 1)) := by
  have h1 : 1 ≤ Y ^ (2 * n) * (p ^ (k + 1) * W) := by
    calc (1 : Γ) = (p ^ (k + 1) * W)⁻¹ * (p ^ (k + 1) * W) := (inv_mul_cancel₀ hx).symm
      _ ≤ Y ^ (2 * n) * (p ^ (k + 1) * W) := mul_le_mul' h4 le_rfl
  have hX : 1 ≤ (Y ^ (2 * n) * p ^ k * W₀) ^ m := by
    apply one_le_pow_of_one_le'
    calc (1 : Γ) ≤ Y ^ (2 * n) * (p ^ (k + 1) * W) := h1
      _ = Y ^ (2 * n) * p ^ k * (p * W) := by rw [pow_succ]; ac_rfl
      _ ≤ Y ^ (2 * n) * p ^ k * W₀ := mul_le_mul' le_rfl h5
  have h_loc_6230 : Y ^ k = Y ^ e * Y ^ (2 * n * m) := by rw [hk, pow_add]
  have e1 : (Y ^ (2 * n) * p ^ k * W₀) ^ m = Y ^ (2 * n * m) * p ^ (m * k) * W₀ ^ m := by
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm k m]
  have e2 : (a * (Y * b)) ^ k = a ^ k * Y ^ e * Y ^ (2 * n * m) * b ^ k := by
    rw [mul_pow, mul_pow, h_loc_6230]; ac_rfl
  calc a ^ (k + 1) * (b ^ (k + 1) * D) = (a * b) ^ k * (a * (D * b)) := by
        rw [pow_succ, pow_succ, mul_pow]; ac_rfl
    _ ≤ (a * b) ^ k * Y ^ e := mul_le_mul' le_rfl hD
    _ = (a * b) ^ k * Y ^ e * 1 := (mul_one _).symm
    _ ≤ (a * b) ^ k * Y ^ e * (Y ^ (2 * n) * p ^ k * W₀) ^ m := mul_le_mul' le_rfl hX
    _ = (a * (Y * b)) ^ k * ((p ^ m) ^ k * W₀ ^ m) := by
        rw [e1, e2, ← pow_mul p m k, mul_pow a b]; ac_rfl
    _ ≤ (W' ^ m) ^ k * ((p ^ m) ^ k * W₀ ^ m) := mul_le_mul' (pow_le_pow_left' hA k) le_rfl
    _ = (p * W') ^ (m * k) * W₀ ^ m := by
        rw [← mul_assoc, ← mul_pow, ← mul_pow, ← pow_mul, mul_comm W' p]
    _ ≤ W₀ ^ (m * k) * W₀ ^ m := mul_le_mul' (pow_le_pow_left' h3 _) le_rfl
    _ = W₀ ^ (m * (k + 1)) := by rw [← pow_add, mul_add, mul_one]

theorem lie_word_coordinate_valuation_le {n : ℕ} (P : LieWordEvaluationData n) (C : AnalyticLocalSection P.B) (O : ValuationSubring C.Y.K) :
    ∃ i, 1 ≤ O.valuation (C.ι (P.y i)) ∧
      ∀ l, O.valuation (C.Y.τ l) ≤ O.valuation (C.ι (P.y i)) := by
  have : Nonempty (Fin P.N) := by
    obtain ⟨i, _⟩ := P.one
    exact ⟨i⟩
  obtain ⟨i, hi⟩ := Finite.exists_max (fun j => O.valuation (C.ι (P.y j)))
  refine ⟨i, ?_, fun l => ?_⟩
  · obtain ⟨j, hj⟩ := P.one
    have := hi j
    rwa [hj, map_one, map_one] at this
  · obtain ⟨j, hj⟩ := P.basis l
    have := hi j
    rw [hj] at this
    rw [← C.map]
    exact this

end valuation_tower_comparison_holds

theorem valuation_tower_comparison_holds : valuation_tower_comparison := by
  intro hDL n e P b Δ hb hΔ
  refine ⟨fun C hC O h_arg_12968 h_loc_20009 => ?_, fun C hC O h_arg_12968 h_loc_20009 => ?_⟩
  · obtain ⟨i, hi1, h_arg_12477⟩ := valuation_tower_comparison_holds.lie_word_coordinate_valuation_le P C O
    obtain ⟨u, hu⟩ := (hb i).1 C hC O h_arg_12968 h_loc_20009
    have hD := (hΔ C hC O h_loc_20009).1 _ hi1 h_arg_12477
    refine ⟨u, ?_⟩
    unfold Mie_100.Le at hu ⊢
    simp only [map_mul, map_pow] at hu hD ⊢
    exact valuation_tower_comparison_holds.powered_product_le_pow hi1 hu hD (by omega)
  · obtain ⟨i, hi1, h_arg_12477⟩ := valuation_tower_comparison_holds.lie_word_coordinate_valuation_le P C O
    have h_le_1259 := P.sub hC
    have hD1 := (hΔ C h_le_1259 O h_loc_20009).1 _ hi1 h_arg_12477
    have analytic_norm_bound_eq := (hΔ C h_le_1259 O h_loc_20009).2 _ hi1 h_arg_12477
    obtain ⟨u, hu, hle | ⟨π, h_loc_6046, uniformizer_ne_zero_1, hle_126⟩⟩ := (hb i).2 C hC O h_loc_20009
    · refine ⟨u, hu, ?_⟩
      unfold Mie_100.Le at hle ⊢
      simp only [map_mul, map_pow] at hle hD1 ⊢
      exact valuation_tower_comparison_holds.powered_product_le_pow hi1 hle hD1 (by omega)
    · have h_ne_zero_516 : π ≠ 0 := by
        rintro rfl
        simp at uniformizer_ne_zero_1
      obtain ⟨u₀, h_mem_1062, h0⟩ := (hDL n C.Y O).2.2 π h_ne_zero_516 h_arg_12968 h_loc_6046
      obtain ⟨u', hu'⟩ := (hb i).1 C h_le_1259 O h_arg_12968 h_loc_20009
      refine ⟨u₀, h_mem_1062, ?_⟩
      have h3 := h0 u'
      have h5 := h0 u
      have h4 := hle_126 _ hi1 h_arg_12477
      have hx : O.valuation (π ^ (e + 2 * n * P.m + 1) * derivation_height C.Y.D u) ≠ 0 :=
        (Valuation.ne_zero_iff _).2 uniformizer_ne_zero_1
      unfold Mie_100.Le at hu' h3 h5 ⊢
      simp only [map_mul, map_pow, map_inv₀, pow_one] at hu' h3 h5 h4 hx analytic_norm_bound_eq ⊢
      exact valuation_tower_comparison_holds.ordered_group_power_comparison rfl hu' analytic_norm_bound_eq h3 hx h4 h5

end w_arith.PolynomialLinearAlgebra_1.Cone
