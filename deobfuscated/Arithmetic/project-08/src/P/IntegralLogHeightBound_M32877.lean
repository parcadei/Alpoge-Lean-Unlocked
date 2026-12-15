module
public import P.PolynomialExtensionConclusion_M80690
import P.NumberFieldLogEstimate_M88774

@[expose] public section

noncomputable section
namespace Corollaries_1.Curves_1
open NumberField w_arith.quadratic_field_conjugate_height_bound.Frame.Local_1

private lemma finite_place_nat_cast_le_one_4 {F : Type} [Field F] [NumberField F] (w : FinitePlace F)
    (n : ℕ) : w (n : F) ≤ 1 := by
  have h : IsIntegral ℤ (n : F) := by
    simpa using (isIntegral_algebraMap (R := ℤ) (A := F) (x := (n : ℤ)))
  rw [← FinitePlace.norm_embedding_eq]
  exact FinitePlace.norm_le_one F (FinitePlace.maximalIdeal w) (⟨(n : F), h⟩ : 𝓞 F)

theorem integral_log_height_bound : finite_place_log_sum_nat_inv := by
  intro F _ _ n hn
  have form_nonneg_of_mem : (n : F) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  obtain ⟨hfin, hsum⟩ := number_field_log_estimate F (n : F) form_nonneg_of_mem
  have heq : (fun w : FinitePlace F => Real.log (max 1 (w (n : F)⁻¹))) =
      fun w => -Real.log (w (n : F)) := by
    funext w
    have hpos : 0 < w (n : F) := w.pos_iff.2 form_nonneg_of_mem
    rw [map_inv₀, max_eq_right ((one_le_inv₀ hpos).2 (finite_place_nat_cast_le_one_4 w n)),
      Real.log_inv]
  have hsub : (Function.support fun w : FinitePlace F => -Real.log (w (n : F))) ⊆
      Function.support fun w : FinitePlace F => Real.log (w (n : F)) := by
    intro w hw h
    exact hw (by simp only at h ⊢; rw [h, neg_zero])
  rw [heq]
  refine ⟨hfin.subset hsub, ?_⟩
  rw [finsum_eq_sum_of_support_subset _ (s := hfin.toFinset) (by simp),
    Finset.sum_neg_distrib]
  rw [finsum_eq_sum_of_support_subset _ (s := hfin.toFinset) (by simp)] at hsum
  have hinf : ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (n : F)) =
      Module.finrank ℚ F * Real.log n := by
    simp only [InfinitePlace.map_natCast]
    rw [← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq]
  linarith

end Corollaries_1.Curves_1
