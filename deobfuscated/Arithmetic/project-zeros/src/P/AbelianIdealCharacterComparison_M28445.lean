import Mathlib
import P.CubicSplittingHeightData_M33870
import P.FrobeniusPrimeSet_M20871
import P.SumExEqIteDvd_M71685
import P.IdealCharacterEqOfRestriction_M27498
import P.IdealCharacterPow_M43478
import P.DvdOfNatMemPrimeIdeal_M42917

namespace Deduction_1.IdealSeries

open NumberField NumberField.InfinitePlace Complex

noncomputable section

variable {K K' : Type} [Field K] [NumberField K] [Field K'] [NumberField K'] [Algebra K K']
  [IsGalois K K']

omit [NumberField K] in
private lemma is_coprime_of_not_le_maximal (p m : Ideal (𝓞 K)) (hp : p.IsMaximal) (hm : ¬ m ≤ p) :
    IsCoprime p m := by
  refine Ideal.isCoprime_iff_sup_eq.mpr ?_
  by_contra eva_108
  exact hm (le_sup_right.trans_eq (hp.eq_of_le eva_108 le_sup_left).symm)

private lemma character_product_eq_one (c e f : IdealCharacterData K)
    (he : ∀ I, e.toFun I = c.toFun I * f.toFun I) (hp : e.ideal_character_condition) (p : Ideal (𝓞 K))
    (projection_intertwines_matrix : p.IsMaximal) (hle : ¬ c.modulus * f.modulus ≤ p) :
    c.toFun p * f.toFun p = 1 ∧ c.toFun p ≠ 0 := by
  have hp0 : p ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField projection_intertwines_matrix (RingOfIntegers.not_isField K)
  have h1 : ¬ c.modulus ≤ p := fun h ↦ hle (Ideal.mul_le_left.trans h)
  have h2 : ¬ f.modulus ≤ p := fun h ↦ hle (Ideal.mul_le_right.trans h)
  have hc : c.toFun p ≠ 0 := fun h ↦ ((c.eq_zero_iff p hp0).mp h) (is_coprime_of_not_le_maximal p c.modulus projection_intertwines_matrix h1)
  have hf : f.toFun p ≠ 0 := fun h ↦ ((f.eq_zero_iff p hp0).mp h) (is_coprime_of_not_le_maximal p f.modulus projection_intertwines_matrix h2)
  have eva_108 : e.toFun p ≠ 0 := by rw [he]; exact mul_ne_zero hc hf
  have hcop : IsCoprime p e.modulus := by
    by_contra h
    exact eva_108 ((e.eq_zero_iff p hp0).mpr h)
  refine ⟨?_, hc⟩
  rw [← he]
  exact hp p hp0 hcop

open scoped Classical in
theorem abelian_ideal_character_comparison (hr : dirichlet_series_condition_1) (hhk : ideal_character_series_continuation)
    (hab : ∀ a b : Gal(K'/K), a * b = b * a) (c : IdealCharacterData K) (c' : IdealCharacterData K')
    (hc' : ∀ I : Ideal (𝓞 K'), c'.toFun I = c.toFun (Ideal.relNorm (𝓞 K) I))
    (d : (Gal(K'/K) →* ℂˣ) → IdealCharacterData K)
    (hd : ∀ χ I, (d χ).toFun I = c.toFun I * (is_admissible_shift.ideal_character_of_galois_character hr χ).toFun I) :
    ((is_admissible_shift.sum_ex_eq_ite_dvd_1 K K').filter fun χ ↦ (d χ).ideal_character_condition).card = if c'.ideal_character_condition then 1 else 0 := by
  have key : ∀ χ, (d χ).ideal_character_condition → ∃ a : Ideal (𝓞 K), a ≠ ⊥ ∧ ∀ p : Ideal (𝓞 K),
      p.IsMaximal → ¬ a ≤ p →
        c.toFun p * (is_admissible_shift.ideal_character_of_galois_character hr χ).toFun p = 1 ∧ c.toFun p ≠ 0 := by
    intro χ hχ
    refine ⟨c.modulus * (is_admissible_shift.ideal_character_of_galois_character hr χ).modulus, ?_, fun p hp hle ↦
      character_product_eq_one c (d χ) _ (hd χ) hχ p hp hle⟩
    rw [Ne, Ideal.mul_eq_bot, not_or]
    exact ⟨c.modulus_ne_bot, (is_admissible_shift.ideal_character_of_galois_character hr χ).modulus_ne_bot⟩
  split_ifs with h
  · obtain ⟨χ, hχ⟩ := relative_norm_character_family hr hhk hab c c' hc' d hd h
    rw [Finset.card_eq_one]
    refine ⟨χ, ?_⟩
    ext ψ
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨-, hψ⟩
      obtain ⟨a, ha, ha'⟩ := key χ hχ
      obtain ⟨b, hb, hb'⟩ := key ψ hψ
      refine ideal_character_eq_of_restriction hr hab ψ χ (a * b) ?_ fun p hp hle ↦ ?_
      · rw [Ne, Ideal.mul_eq_bot, not_or]
        exact ⟨ha, hb⟩
      · have h1 : ¬ a ≤ p := fun h ↦ hle (Ideal.mul_le_left.trans h)
        have h2 : ¬ b ≤ p := fun h ↦ hle (Ideal.mul_le_right.trans h)
        obtain ⟨e1, n1⟩ := ha' p hp h1
        obtain ⟨e2, -⟩ := hb' p hp h2
        exact mul_left_cancel₀ n1 (e2.trans e1.symm)
    · rintro rfl
      exact ⟨by simp [is_admissible_shift.sum_ex_eq_ite_dvd_1], hχ⟩
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro χ _ hχ
    obtain ⟨a, ha, ha'⟩ := key χ hχ
    exact h (relative_norm_character_eval hr hhk hab c c' hc' χ a ha
      fun p hp hap ↦ (ha' p hp hap).1)

end

end Deduction_1.IdealSeries
