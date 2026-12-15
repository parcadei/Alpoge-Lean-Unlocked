import P.TranslatedThresholdFamily_M97857
import P.ExistsSimultaneousValuationWitness_M89388

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.Data_1

open Module IntermediateFieldIndependence_2 IntermediateField RingExpr IntegralZeroSetBounds Filter DynamicalSetting_1 Val NumberField
open scoped Classical NNReal

theorem frame_bound_of_absolute_value_extension (hp : valued_extension_condition.AbsoluteValueExtensionLaws) {K : Type} [Field K] [Algebra base_field K] {g n₀ n₁ N₀ m s r : ℕ}
    {X : Frame base_field K} {b : Fin s → base_field} {e : ∀ w, Fin (dim g w) → K} {u : Fin r → Fin s → base_field}
    {ε ε' A A' : ℝ} (h : approximation_condition g n₀ n₁ N₀ m X b e u ε A) (hε : ε ≤ ε') (hA : A ≤ A') :
    approximation_condition g n₀ n₁ N₀ m X b e u ε' A' := by
  intro f hf
  obtain ⟨Z, int_109⟩ := h f hf
  refine ⟨Z, fun E _ _ _ T c q hh y l h_loc_11651 hc hq hu hy hl hpd hinf hfin => ?_⟩
  have h0 : 0 ≤ hh := (ht_nonneg_of_number_field hp _).trans hq
  have hE : (0 : ℝ) ≤ finrank ℚ E := Nat.cast_nonneg _
  exact (int_109 E T c q hh y l h_loc_11651 hc hq hu hy hl hpd hinf hfin).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add hA (mul_le_mul_of_nonneg_right hε h0)) hE))

theorem absolute_value_frame_estimate : absolute_value_bound_24 := by
  intro hp h_loc_16502 h2 g n hg
  obtain ⟨n₀, n₁, N₀, A₀, h0, h1, h_loc_4324, A, hA⟩ := h2 g n hg
  obtain ⟨MultiplicativeBifiltration, h_loc_24874, h_loc_13737⟩ := h_loc_16502 g ((N₀ + 1) ^ 2)
  refine ⟨n₀, n₁, N₀, max A₀ 0 + MultiplicativeBifiltration * max A₀ 0 + 1, h0, h1, h_loc_4324,
    fun m s n' p ε => MultiplicativeBifiltration + A m s n' p (min ε 1), ?_⟩
  intro F K _ _ _ _ _ _ C h_loc_8429
  obtain ⟨X, s, b, e, V, hS, hH, hM⟩ := hA F K C h_loc_8429
  have h_ne_zero_173 : 0 ≤ C.H + 1 := by have := ht_nonneg_of_number_field hp (fun m : C.G.support => C.G.coeff m); unfold GaloisEquivariantPlaneData.H; linarith
  have hB : 0 ≤ max A₀ 0 := le_max_right _ _
  have hBA : A₀ ≤ max A₀ 0 + MultiplicativeBifiltration * max A₀ 0 + 1 := by
    have := le_max_left A₀ 0; have := mul_nonneg h_loc_24874 hB; linarith
  have hV : V ≤ MultiplicativeBifiltration * (ht b + 1) := h_loc_13737 K X s b V hS.branch ((eventual_invariant_pair_approximation hS.card 1).2 _ le_rfl) hH
  have hb : ht b ≤ max A₀ 0 * (C.H + 1) :=
    hS.height.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) h_ne_zero_173)
  have hF : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  obtain ⟨M, first_period_eq, h_loc_3483, h_loc_12930⟩ := hS.mab_100
  refine ⟨X, s, b, e, ⟨hS.branch, hS.card, hS.ne, hS.der_100, hS.rat,
    hS.height.trans (mul_le_mul_of_nonneg_right hBA h_ne_zero_173),
    ⟨M, first_period_eq, h_loc_3483.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hBA h_ne_zero_173) hF), h_loc_12930⟩⟩,
    fun m hm r n' p u hu ε hε => ?_⟩
  have key : V + min ε 1 * (C.H + 1) + A m s n' p (min ε 1) ≤
      (max A₀ 0 + MultiplicativeBifiltration * max A₀ 0 + 1) * (C.H + 1) + (MultiplicativeBifiltration + A m s n' p (min ε 1)) := by
    have e1 := mul_le_mul_of_nonneg_left hb h_loc_24874
    have e2 := mul_le_mul_of_nonneg_right (min_le_right ε 1) h_ne_zero_173
    have spe_100 := mul_nonneg hB h_ne_zero_173
    nlinarith
  exact frame_bound_of_absolute_value_extension hp (hM m hm r n' p u hu (min ε 1) (lt_min hε one_pos)) (min_le_left _ _) key

end w_arith.ValuedFieldExtensions_5.Data_1
