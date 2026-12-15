module
public import P.UltrafilterBoxFamily_M11172
public import P.SpecializationComparison_M44924

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1
namespace valuation_tuple_compatibility
open MvPolynomial w_arith.V.EffectiveForm_1

theorem algebraic_over_adjoin_range {γ μ k L n : Type} [Field k] [CharZero k] [Field L] [CharZero L] [Algebra k L] [Fintype n]
    [DecidableEq n] {c : γ → k} (hc : gen c = ⊤) (Z : μ → L)
    (int_109 : ∀ j, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range Z)) (algebraMap k L (c j)))
    {X : n → L} {B : Finset n} (hB : AlgebraicIndependent ℚ (Sum.elim Z fun t : B => X t))
    (R : n → MvPolynomial n k) (h_loc_13445 : ∀ l ∉ B, ∀ j ∉ insert l B, pderiv j (R l) = 0)
    (hR₀ : ∀ l ∉ B, aeval X (R l) = 0) (hR₁ : ∀ l ∉ B, aeval X (pderiv l (R l)) ≠ 0) (V : n → L)
    (hV : ∀ l ∉ B, ∑ j, aeval X (pderiv j (R l)) * V j = 0) (p : MvPolynomial n k) (hp : aeval X p = 0) :
    ∑ j, aeval X (pderiv j p) * V j = 0 := by
  classical
  obtain ⟨D, hD⟩ := IntegralExtensions_2.exists_derivation_of_algebraic_independent (E := ℚ) (C := L) (K := L) hB
    (Sum.elim (fun _ => (0 : L)) fun t : B => V t)
  have analytic_continuity_21 : ∀ i, D (Z i) = 0 := fun i => by simpa using hD (Sum.inl i)
  have hDX : ∀ t ∈ B, D (X t) = V t := fun t ht => by simpa using hD (Sum.inr ⟨t, ht⟩)
  have h_loc_1476 : ∀ j, D (algebraMap k L (c j)) = 0 := fun j =>
    IntegralExtensions_2.derivation_eq_zero_of_is_algebraic_over_adjoin D (S := Set.range Z) (by rintro _ ⟨i, rfl⟩; exact analytic_continuity_21 i) (int_109 j)
  have h_loc_18474 : ∀ f : k, D (algebraMap k L f) = 0 := by
    intro f
    have hf : f ∈ gen c := hc ▸ IntermediateField.mem_top
    exact IntegralExtensions_2.derivation_eq_zero_of_is_algebraic_over_adjoin (D.compAlgebraMap k) (S := Set.range c)
      (by rintro _ ⟨j, rfl⟩; exact h_loc_1476 j) (x := f) (isAlgebraic_algebraMap (⟨f, hf⟩ : gen c))
  obtain ⟨v, wed_100⟩ := IntegralExtensions_2.specialization_comparison (E := ℚ) (C := k) (K := L) D h_loc_18474
  have h_le_8802 : ∀ j, v (X j) = V j := by
    intro l
    by_cases hl : l ∈ B
    · rw [wed_100, hDX l hl]
    have h1 := IntegralExtensions_2.derivation_aeval_eq_sum v X (R l)
    rw [hR₀ l hl, map_zero] at h1
    have h0 : ∑ j, aeval X (pderiv j (R l)) * (v (X j) - V j) = 0 := by
      simp only [smul_eq_mul] at h1
      simp only [mul_sub, Finset.sum_sub_distrib]
      rw [← h1, hV l hl, sub_zero]
    rw [Finset.sum_eq_single l] at h0
    · exact sub_eq_zero.1 ((mul_eq_zero.1 h0).resolve_left (hR₁ l hl))
    · intro j _ hjl
      by_cases hj : j ∈ B
      · rw [wed_100, hDX j hj, sub_self, mul_zero]
      · rw [h_loc_13445 l hl j (by simp [hjl, hj]), map_zero, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ l) h
  have h := IntegralExtensions_2.derivation_aeval_eq_sum v X p
  rw [hp, map_zero] at h
  simpa [h_le_8802, smul_eq_mul] using h.symm

end valuation_tuple_compatibility
end Corollaries_1.LogCotangent_1
