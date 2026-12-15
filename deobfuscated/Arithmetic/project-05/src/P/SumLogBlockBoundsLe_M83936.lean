module

public import P.DiagonalBound_M89310
import P.FiniteValuationLtOne_M67524
import P.ValuationAevalMapLeOne_M76560
import P.TwiceLogNormLePosLogInv_M76292
import P.ProdAbsNormDvdPow_M72564
import P.DedekindPolynomialEstimate_M98660
import P.DedekindHeightConditionHolds_M68142
import P.NumberFieldLogEstimate_M48045

@[expose] public section

namespace Corollaries_1.NumberFieldPolynomials_4

open NumberField Module Polynomial AbcStatement_1 w_arith.V.EffectiveForm_1

private theorem aeval_ne_zero_of_no_small_roots {F : Type} [Field F] [NumberField F] {p : ℤ[X]}
    {x : F} {J : ℕ} (hx : aeval x p = 0) (hp : ∀ i : ℕ, i < J → p.eval (i : ℤ) ≠ 0) :
    aeval x (rational_auxiliary_polynomial_1 J) ≠ 0 := by
  simp only [rational_auxiliary_polynomial_1, map_prod, map_sub, aeval_X, map_natCast]
  refine Finset.prod_ne_zero_iff.mpr fun i hi h => hp i (Finset.mem_range.mp hi) ?_
  rw [sub_eq_zero] at h
  rw [h, aeval_def, eval₂_at_natCast, eq_intCast, Int.cast_eq_zero] at hx
  exact_mod_cast hx

private theorem sum_log_block_bounds_le {g J : ℕ} (blo_104 : J ≤ g) :
    ∑ i ∈ Finset.range J, (Real.log (i + 1) + Real.log 2) / 2 ≤ (g : ℝ) * (g + 1) := by
  have hJ' : (J : ℝ) ≤ g := by exact_mod_cast blo_104
  have h_loc_5629 : ∀ i ∈ Finset.range J, (Real.log (i + 1) + Real.log 2) / 2 ≤ (g : ℝ) + 1 := by
    intro i hi
    have hi' : (i : ℝ) + 1 ≤ g := by exact_mod_cast (Finset.mem_range.mp hi).trans_le blo_104
    have h₁ := Real.log_le_sub_one_of_pos (x := (i : ℝ) + 1) (by positivity)
    have h₂ := Real.log_le_sub_one_of_pos (x := (2 : ℝ)) two_pos
    linarith
  refine (Finset.sum_le_sum h_loc_5629).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  gcongr

private theorem add_quadratic_le_lift {G G' : ℕ → ℕ} (hG : Lift G G') (g : ℕ) :
    G g + g * (g + 1) ≤ G' g := by
  have h₀ : g ≤ G^[0] g := le_rfl
  have h₁ : G g ≤ G^[1] g := hG.1.apply_le_iterate_succ h₀
  have h₂ : g * G g ≤ G^[2] g := hG.1.mat_101 (hG.1.up h₀ (Nat.zero_le 1)) h₁
  have h₃ : G g + g * G g ≤ G^[3] g := hG.1.lev_100 (hG.1.up h₁ (by norm_num)) h₂
  have h₄ : g * (g + 1) ≤ g * G g := Nat.mul_le_mul_left _ (hG.1.weight_lt_of_boundary_bound g)
  exact hG.le (i := 3) (by omega) (by norm_num)

theorem number_field_polynomial_property_41 : number_field_degree_condition_2 := by
  intro G G' hG h_loc_22129 g J F _ _ hd blo_104 p x D hD hdvd hx hp
  have h_loc_17868 := h_loc_22129 g (finrank ℚ F) J hd blo_104 F rfl x
    (aeval_ne_zero_of_no_small_roots hx fun i hi => (hp i hi).1)
  rw [(dedekind_polynomial_estimate J).2] at h_loc_17868
  have h_loc_18314 := intermediate_field_valuation_extension_condition.dedekind_field_condition_25 number_field_height_condition_25
    number_field_log_estimate_15 intermediate_field_valuation_extension_condition.height_one_root_condition F p x J D hD hdvd hx hp
  have hsum : ∑ i ∈ Finset.range J, ht (x - (i : F)) / 2 ≤
      ∑ i ∈ Finset.range J, (ht x / 2 + (Real.log (i + 1) + Real.log 2) / 2) :=
    Finset.sum_le_sum fun i _ => by
      linarith [dedekind_height_condition_holds F x i, number_field_log_estimate_14 F i]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  have hC : ((G g : ℕ) : ℝ) + g * (g + 1) ≤ G' g := by exact_mod_cast add_quadratic_le_lift hG g
  have exh_100 := sum_log_block_bounds_le (g := g) blo_104
  linarith

end Corollaries_1.NumberFieldPolynomials_4
