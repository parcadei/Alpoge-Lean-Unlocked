module
public import P.LogAbsNormPos_M13264
public import P.FiniteOrderSupport_M34248

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 IsDedekindDomain NumberField Real Module

theorem weighted_local_bound_sum {L : Type} [Field L] [NumberField L] {ρ j₁ j₂ : L}
    {p N A : ℕ} {g : HeightOneSpectrum (𝓞 L) → ℝ} (hN : 0 < N)
    (hg : ∀ w, 0 ≤ g w) (h_loc_4271 : ∀ w, local_weierstrass_bound_1 p A N ρ j₁ j₂ w (g w)) :
    (N : ℝ) * ∑ᶠ w, g w * log (Ideal.absNorm w.asIdeal : ℝ) ≤
      ∑ᶠ w, (finite_place_order w ρ : ℝ) * log (Ideal.absNorm w.asIdeal : ℝ) +
        (A / p : ℝ) * (∑ᶠ w, max 0 (-(finite_place_order w j₁ : ℝ)) * log (Ideal.absNorm w.asIdeal : ℝ) +
          ∑ᶠ w, max 0 (-(finite_place_order w j₂ : ℝ)) * log (Ideal.absNorm w.asIdeal : ℝ)) := by
  classical
  set S : Finset (HeightOneSpectrum (𝓞 L)) :=
    ((finite_order_support ρ).union ((finite_order_support j₁).union
      (finite_order_support j₂))).toFinset with hS
  have hoff : ∀ w, w ∉ S → finite_place_order w ρ = 0 ∧ finite_place_order w j₁ = 0 ∧ finite_place_order w j₂ = 0 := by
    intro w hw
    simp only [hS, Set.Finite.mem_toFinset, Set.mem_union, Set.mem_ofPred_eq, not_or,
      not_not] at hw
    exact hw
  have hg0 : ∀ w, w ∉ S → g w = 0 := by
    intro w hw
    obtain ⟨h1, h2, h3⟩ := hoff w hw
    have h := h_loc_4271 w
    simp only [local_weierstrass_bound_1, local_invariant_bound_1, h1, h2, h3, Int.cast_zero, min_self, add_zero,
      mul_zero, zero_add] at h
    have h_le_1119 : (0 : ℝ) < N := by exact_mod_cast hN
    have : g w ≤ 0 := by nlinarith [hg w]
    exact le_antisymm this (hg w)
  have hsupp : ∀ f : HeightOneSpectrum (𝓞 L) → ℝ, (∀ w, w ∉ S → f w = 0) →
      Function.support f ⊆ (S : Set _) := by
    intro f hf w hw
    by_contra h
    exact hw (hf w h)
  rw [finsum_eq_sum_of_support_subset _ (hsupp _ fun w hw => by simp [hg0 w hw]),
    finsum_eq_sum_of_support_subset _ (hsupp _ fun w hw => by simp [(hoff w hw).1]),
    finsum_eq_sum_of_support_subset _ (hsupp _ fun w hw => by simp [(hoff w hw).2.1]),
    finsum_eq_sum_of_support_subset _ (hsupp _ fun w hw => by simp [(hoff w hw).2.2]),
    Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun w _ => ?_
  have hl := (log_abs_norm_pos w).le
  have h := h_loc_4271 w
  simp only [local_weierstrass_bound_1, local_invariant_bound_1] at h
  have hm : ∀ a : ℝ, min 0 a = -max 0 (-a) := fun a => by
    rcases le_total 0 a with ha | ha
    · rw [min_eq_left ha, max_eq_left (neg_nonpos.mpr ha), neg_zero]
    · rw [min_eq_right ha, max_eq_right (neg_nonneg.mpr ha), neg_neg]
  rw [hm, hm] at h
  have hc : (0 : ℝ) ≤ (A / p : ℝ) := by positivity
  nlinarith [mul_le_mul_of_nonneg_right h hl]

end Corollaries_1
