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

namespace valuation_property_of_mv_polynomial

theorem alg_111 {g g' : ℕ} (h : g ≤ g') {ι L : Type} [CommRing L] {y : ι → L} {x : L}
    (hx : Alg_102 g y x) : Alg_102 g' y x := by
  obtain ⟨H, hH, hb, he⟩ := hx
  exact ⟨H, hH, (bombieri_lang_height_conjecture_holds_1 _ Unit g g' H H).1 h hb, he⟩

theorem arithmetic_chart_size_mono {L : Type} [Field L] [CharZero L] {n s s' : ℕ} {τ : Fin n → L}
    {O : ValuationSubring L} (h : s ≤ s') (hs : ArithmeticChartSizeBound s τ O) : ArithmeticChartSizeBound s' τ O := by
  obtain ⟨z, hz, log_height_le_of_size_bound, hp⟩ := hs
  exact ⟨z, hz, fun i => alg_111 h (log_height_le_of_size_bound i), hp⟩

theorem div_pow_double_add {L : Type} [Field L] (x a : L) (s : ℕ) :
    x / a ^ (2 * s + 2) = x / a ^ s * a⁻¹ ^ (s + 2) := by
  simp only [div_eq_mul_inv, inv_pow]
  rw [mul_assoc, ← mul_inv, ← pow_add]
  congr 3
  ring

theorem combine_iterate_bounds {G G' : ℕ → ℕ} (hL : Lift G G') (s : ℕ) : G (2 * s + 2) ≤ G' s := by
  have h1 : s + 1 ≤ G^[1] s := hL.1.add_le_iterate_succ_of_le_iterate_2 1 s
  have h2 : (s + 1) + (s + 1) ≤ G^[1 + 1] s := hL.1.lev_100 h1 h1
  have h3 : 2 * s + 2 ≤ G^[1 + 1] s := by
    have : 2 * s + 2 = (s + 1) + (s + 1) := by ring
    rw [this]; exact h2
  exact hL.le (hL.1.apply_le_iterate_succ h3) (by norm_num)

end valuation_property_of_mv_polynomial

theorem valuation_property_of_mv_polynomial : valuation_tower_descent := by
  intro h_loc_22160 G G' hL h_loc_21316 h_loc_14536 h_loc_19122 h_loc_2340 s n X hs
  obtain ⟨-, hP⟩ := h_loc_22160 n X
  obtain ⟨d, y, T, hinj, h0, h1, htop, hyT, extended_function_family⟩ := hP s hs
  let C : residue_model_polynomial_vector_condition.CharZeroCoordinateData d :=
    { K := X.K, n := n, y := y, T := T, D := X.D, injective := hinj, zero := h0, one := h1,
      top := htop, basis := hyT ▸ X.basis, dual := hyT ▸ X.dual }
  have hG : G (2 * s + 2) ≤ G' s := valuation_property_of_mv_polynomial.combine_iterate_bounds hL s
  have h_lt_369 : C.Inv_100 (2 * s + 2) C.y := ⟨extended_function_family.1, fun i => by
    show Alg_102 _ (y ∘ T) _
    rw [hyT]; exact extended_function_family.2 i⟩
  have hτ : C.τ = X.τ := hyT
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨H, hH, hB, hO⟩ := h_loc_21316 (2 * s + 2) d C h_lt_369
    rw [hτ] at hO
    exact ⟨H, hH, (bombieri_lang_height_conjecture_holds_1 _ Unit _ _ H H).1 hG hB,
      fun O hc wed_100 x hx j => (hO O hc wed_100).2 x hx j⟩
  · obtain ⟨N, e, he, commuting_matrix_polynomial_relation⟩ := h_loc_14536 (2 * s + 2) d C h_lt_369
    rw [hτ] at commuting_matrix_polynomial_relation
    refine ⟨N, e, ⟨he.1.trans hG, fun i => ?_⟩, fun x hx hinf => commuting_matrix_polynomial_relation x hx fun l O hO => ?_⟩
    · have h := valuation_property_of_mv_polynomial.alg_111 hG (he.2 i)
      rw [hτ] at h
      exact h
    · have hinv : (X.τ l)⁻¹ ∈ O := by
        have h := (hO 0).1.2 l
        simpa using h
      rw [valuation_property_of_mv_polynomial.div_pow_double_add]
      exact mul_mem (hinf l O hO) (pow_mem hinv _)
  · intro N w O hw
    have hw' : C.Inv_100 (2 * s + 2) w := ⟨hw.1.trans (by omega), fun i => by
      have h := valuation_property_of_mv_polynomial.alg_111 (by omega : s ≤ 2 * s + 2) (hw.2 i)
      rw [← hτ] at h
      exact h⟩
    refine ⟨fun hgen hc φ hφ => ?_, fun eval2_smul_of_is_homogeneous hl => ?_⟩
    · rw [← hτ] at hgen
      obtain ⟨O', h_loc_21736, h2', h_loc_24669⟩ := h_loc_19122 (2 * s + 2) d N C w φ O h_lt_369 hw' hgen hc hφ
      rw [hτ] at h_loc_21736
      exact ⟨O', valuation_property_of_mv_polynomial.arithmetic_chart_size_mono hG h_loc_21736, h2', h_loc_24669⟩
    · have h_loc_12147 := valuation_property_of_mv_polynomial.arithmetic_chart_size_mono (by omega : s ≤ 2 * s + 2) eval2_smul_of_is_homogeneous
      rw [← hτ] at h_loc_12147
      obtain ⟨a, ha, hab, hc⟩ := h_loc_2340 (2 * s + 2) d N C w O h_lt_369 hw' h_loc_12147 hl
      exact ⟨a, ha, fun i => (hab i).trans (Nat.pow_le_pow_right (by norm_num) hG), hc⟩

end w_arith.PolynomialLinearAlgebra_1.Cone
