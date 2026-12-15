import P.IterateAckLeSucc_M12325
import P.IterateUpperBound_M49271
import P.VojtaConjectureHolds_M69347

namespace w_arith.AllDegreesForm_1
open E E.finite_set_log_bound V.EffectiveForm_1 NumberField Module
open AbcStatement_1 (tower_1)

section
variable {B : ℕ → ℕ} (hB : ∀ j, B j ≤ tower_1 8 (j + 180))
include hB

theorem filtered_model_lift_base_bound (k : ℕ) : rooted_direction_relation 6 (k + 20) 170 (height_bound_with_error.ExplicitInequalities_1.baseBound_1 B k) := by
  have small : ∀ {h j : ℕ}, j ≤ k + 2 → rooted_direction_relation h (k + 20) 0 j := fun hj =>
    filtered_model_lift_of_le_pow (le_trans (by omega) (Nat.lt_two_pow_self (n := k + 20 + 0)).le)
  have term : ∀ j ∈ Finset.range (k + 1), B j ≤ 2 ^ 2 ^ tower_1 6 (k + 20 + 160) := fun j hj =>
    (hB j).trans (tower_monotone 8 (by have := Finset.mem_range.1 hj; omega))
  have hsum := Finset.sum_le_card_nsmul _ _ _ term
  rw [Finset.card_range, smul_eq_mul] at hsum
  have height_bound_prod : rooted_direction_relation 6 (k + 20) _ _ := ((small (by omega : k + 1 ≤ k + 2)).mul
    (show rooted_direction_relation 6 (k + 20) 160 (2 ^ 2 ^ tower_1 6 (k + 20 + 160)) from le_rfl)).hei_100 hsum
  exact ((((small le_rfl).compare_scaled_points (small (h := 5) le_rfl))).add height_bound_prod).mono (by decide)

theorem vojta_bound_le_ackermann (g : ℕ) : height_bound_with_error.ExplicitInequalities_1.vojtaBound_1 B g ≤ ack 12 (g + 5) := by
  rw [Nat.add_comm]
  refine (iterate_jump_le_ack (fun k => ?_) 7 g).trans (iterate_ack_le_succ 11 5 g)
  refine le_trans (filtered_model_lift_base_bound hB k) (le_trans (tower_le_ack 8 (k + 20 + 170)) ?_)
  rw [Function.iterate_succ_apply']
  refine ack_mono_right 4 ?_
  have h₁ : k + 5 ≤ ack 4 k := by have := add_add_one_le_ack 4 k; omega
  have h₂ := eight_mul_pow_le_ack_add (m := 4) (by omega) (k + 5)
  have h₃ : k < 2 ^ k := Nat.lt_two_pow_self
  have h₄ := ack_mono_right 4 h₁
  have h₅ := lt_ack_right 4 (ack 4 (ack 4 k))
  have h₆ := lt_ack_right 4 (ack 4 (ack 4 (ack 4 k)))
  rw [pow_add] at h₂
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  omega
end

theorem height_bound_with_error.ExplicitInequalities_1.coset_bound_condition.mono {G G' : ℕ → ℕ} (h : height_bound_with_error.ExplicitInequalities_1.coset_bound_condition G) (le : ∀ g, G g ≤ G' g) :
    height_bound_with_error.ExplicitInequalities_1.coset_bound_condition G' := by
  have bounded : ∀ {σ : Type} {g : ℕ} {H : MvPolynomial σ ℤ}, Bounded_1 (G g) H → Bounded_1 (G' g) H := fun hH =>
    ⟨hH.1.trans (le _), hH.2.trans (Nat.pow_le_pow_right two_pos (le _))⟩
  have eventually_common_zero_condition : ∀ {σ F : Type} [CommRing F] {g : ℕ} {t : σ → F}, Exceptional_1 (G g) t → Exceptional_1 (G' g) t :=
    fun ⟨H, h₀, hH, h₁⟩ => ⟨H, h₀, bounded hH, h₁⟩
  have intertwining_operator_comparison : ∀ (g : ℕ) (F : Type) [Field F] [NumberField F], recursive_complexity_bound (G g) F ≤ recursive_complexity_bound (G' g) F :=
    fun g F _ _ => (vojta_conjecture_holds_2 F).2.1 _ _ (le g)
  have rel : ∀ (g : ℕ) (F : Type) [Field F] [NumberField F],
      (finrank ℚ F : ℝ) * recursive_complexity_bound (G g) F ≤ finrank ℚ F * recursive_complexity_bound (G' g) F :=
    fun g F _ _ => mul_le_mul_of_nonneg_left (intertwining_operator_comparison g F) (Nat.cast_nonneg _)
  obtain ⟨frames, pow_dvd_of_mem_sup_span, valuation_monomial_lt_comparison, exists_quotient_derivation_det, height_bound_of_error_estimate⟩ := h
  refine ⟨fun g σ ν _ _ _ _ ρ h₁ h₂ F _ _ x v h₃ => ?_, fun g σ ν B _ _ _ _ _ _ β ρ h₁ h₂ F _ _ x v h₃ => ?_,
    fun g n h₁ F _ _ x => ?_, fun g n N Φ h₁ h₂ h₃ h₄ F _ _ x h₅ h₆ => ?_,
    fun g P T m k N f 𝒞 p q h₁ h₂ h₃ h₄ F _ _ y h₅ => ?_⟩
  · exact (frames g σ ν ρ h₁ h₂ F x v h₃).imp eventually_common_zero_condition fun h a b ha hb => (h a b ha hb).trans (add_le_add le_rfl (rel g F))
  · exact (pow_dvd_of_mem_sup_span g σ ν B β ρ h₁ h₂ F x v h₃).imp
      (fun ⟨H, h₀, hH, h₁⟩ => ⟨H, h₀, ⟨hH.1, hH.2.1.trans (le g), fun α => (hH.2.2 α).trans (le g)⟩, h₁⟩)
      fun h => h.trans (add_le_add le_rfl (rel g F))
  · exact (valuation_monomial_lt_comparison g n h₁ F x).imp eventually_common_zero_condition fun h => h.trans (add_le_add le_rfl (rel g F))
  · exact (exists_quotient_derivation_det g n N Φ h₁ h₂ h₃ h₄ F x h₅ h₆).imp
      (fun ⟨H, k, h₀, hk, hH, h₁⟩ => ⟨H, k, h₀, hk, bounded hH, h₁⟩) fun h => h.trans (rel g F)
  · exact (height_bound_of_error_estimate g P T m k N f 𝒞 p q h₁ h₂ h₃ h₄ F y h₅).imp eventually_common_zero_condition fun h => h.trans (add_le_add le_rfl (intertwining_operator_comparison g F))

end w_arith.AllDegreesForm_1
