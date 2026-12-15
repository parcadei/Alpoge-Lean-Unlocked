module
public import P.IntegralHeightCondition_M15122

@[expose] public section

noncomputable section
namespace Corollaries_1.Integral
open NumberField Height Module Polynomial AbcStatement_1 w_arith.V.EffectiveForm_1 Corollaries_1.DifferentialMatrixModel Corollaries_1.Curves_1

private lemma point_set_condition_mono {σ ν F : Type} [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Field F]
    {N N' : ℕ} {T : Set ((σ ⊕ ν → F) × (σ → σ ⊕ ν → F))} (h : point_set_condition N' T) (hN : N ≤ N') : point_set_condition N T :=
  fun H hH hd => h H hH (hd.trans hN)

private lemma valuation_estimate_mono {Z σ ν F : Type} [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Field F]
    [NumberField F] {z : Z → F} {x : σ ⊕ ν → F} {v : σ → σ ⊕ ν → F} {E E' : ℝ} (h : projective_integrality_at z x v E)
    (hE : E ≤ E') : projective_integrality_at z x v E' :=
  fun a b ha hb => (h a b ha hb).trans hE

private lemma log_abs_number_field_discr_nonneg_1 (F : Type) [Field F] [NumberField F] : 0 ≤ Real.log |(discr F : ℝ)| := by
  apply Real.log_nonneg
  have h := Int.one_le_abs (NumberField.discr_ne_zero F)
  rw [← Int.cast_abs]
  exact_mod_cast h

private lemma error_bound_mono_3 {N N' : ℕ → ℕ} {Q : ℕ → ℕ → Prop} {err err' : ℕ → ℕ → ℝ → ℝ}
    (h : rational_fiber_card_bound N Q err) (hN : ∀ g, N g ≤ N' g)
    (he : ∀ g (F : Type) [Field F] [NumberField F], Q g (finrank ℚ F) →
      err g (finrank ℚ F) (Real.log |(discr F : ℝ)|) ≤ err' g (finrank ℚ F) (Real.log |(discr F : ℝ)|)) :
    rational_fiber_card_bound N' Q err' := by
  intro g Z σ ν _ _ _ _ _ ρ hc hρ F _ _ hQ z T hT hD
  obtain ⟨p, hp, hs⟩ := h g Z σ ν ρ hc hρ F hQ z T hT (point_set_condition_mono hD (hN g))
  exact ⟨p, hp, valuation_estimate_mono hs (by linarith [he g F hQ])⟩

theorem growth_condition_mono_2 {G G' : ℕ → ℕ} (h : linear_ideal_degree_growth_condition G) (hG : ∀ b, G b ≤ G' b) : linear_ideal_degree_growth_condition G' := by
  refine error_bound_mono_3 h hG fun g F _ _ _ => ?_
  have hL := log_abs_number_field_discr_nonneg_1 F
  have hc : (G (g + finrank ℚ F) : ℝ) ≤ G' (g + finrank ℚ F) := by exact_mod_cast hG _
  exact mul_le_mul_of_nonneg_right hc (by linarith)

theorem degree_bound_mono_1 {G G' : ℕ → ℕ} (h : degree_bound_condition_1 G) (hG : ∀ b, G b ≤ G' b) :
    degree_bound_condition_1 G' := by
  refine error_bound_mono_3 h hG fun g F _ _ _ => ?_
  have hc : (G g : ℝ) ≤ G' g := by exact_mod_cast hG g
  linarith

end Corollaries_1.Integral
