import Mathlib
import P.CubicSplittingHeightData_M33870
import P.FrobeniusScalingOfPowMemSubring_M96595
import P.GaloisCharacterOnIdealMul_M43736

namespace Deduction_1

namespace two_operator_vanishing_principle

namespace integer_polynomial_pair_condition

open NumberField NumberField.InfinitePlace

noncomputable section

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

open scoped Classical in
theorem exists_ideal_character (χ : Gal(M/K) →* ℂˣ) {m : Ideal (𝓞 K)} (hm : m ≠ ⊥)
    (hlo_136 : ∀ a : 𝓞 K, a ≠ 0 → a - 1 ∈ m →
      galois_character_on_ideal K M χ (Ideal.span {a}) =
        ∏ v ∈ real_places_1 K M, complex_phase_2 (embedding_of_isReal v.2 (a : K))) :
    ∃ c : IdealCharacterData K, c.modulus = m ∧ c.real_places = real_places_1 K M ∧
      ∀ I : Ideal (𝓞 K), c.toFun I = if I ≠ ⊥ ∧ IsCoprime I m then galois_character_on_ideal K M χ I else 0 := by
  classical
  have com_102 : ∀ I : Ideal (𝓞 K), I ≠ ⊥ → IsCoprime I m → galois_character_on_ideal K M χ I ≠ 0 := by
    intro I _ _ h
    have := norm_galois_character_ideal (K := K) (M := M) χ I
    rw [h, norm_zero] at this
    exact zero_ne_one this
  refine ⟨{
    toFun := fun I => if I ≠ ⊥ ∧ IsCoprime I m then galois_character_on_ideal K M χ I else 0
    modulus := m
    real_places := real_places_1 K M
    modulus_ne_bot := hm
    map_top := ?_
    map_mul := ?_
    norm_le_one := ?_
    eq_zero_iff := ?_
    map_span := ?_ }, rfl, rfl, fun I => rfl⟩
  · have h1 : (⊤ : Ideal (𝓞 K)) ≠ ⊥ := top_ne_bot
    have h2 : IsCoprime (⊤ : Ideal (𝓞 K)) m := by
      rw [← Ideal.one_eq_top]; exact isCoprime_one_left
    simp only [ne_eq, h1, not_false_eq_true, h2, and_self, ite_true]
    exact galois_character_top χ
  · intro I J
    by_cases hI : I = ⊥
    · subst hI; simp
    by_cases blo_104 : J = ⊥
    · subst blo_104; simp
    have hIJ : I * J ≠ ⊥ := by
      intro h
      rcases Ideal.mul_eq_bot.mp h with h | h
      · exact hI h
      · exact blo_104 h
    by_cases h_mem_2316 : IsCoprime I m
    · by_cases h_loc_7048 : IsCoprime J m
      · have hc : IsCoprime (I * J) m := IsCoprime.mul_left h_mem_2316 h_loc_7048
        simp only [ne_eq, hI, blo_104, hIJ, not_false_eq_true, h_mem_2316, h_loc_7048, hc, and_self, ite_true]
        exact galois_character_on_ideal_mul χ hI blo_104
      · have hc : ¬ IsCoprime (I * J) m := fun h => h_loc_7048 (IsCoprime.of_mul_left_right h)
        simp [blo_104, h_loc_7048, hc]
    · have hc : ¬ IsCoprime (I * J) m := fun h => h_mem_2316 (IsCoprime.of_mul_left_left h)
      simp [hI, h_mem_2316, hc]
  · intro I
    split_ifs
    · exact (norm_galois_character_ideal χ I).le
    · simp
  · intro I hI
    by_cases hc : IsCoprime I m
    · simp only [ne_eq, hI, not_false_eq_true, hc, and_self, ite_true, not_true_eq_false,
        iff_false]
      exact com_102 I hI hc
    · simp [hI, hc]
  · intro a ha ham
    have hI : Ideal.span {a} ≠ ⊥ := by
      rw [ne_eq, Ideal.span_singleton_eq_bot]; exact ha
    have hc : IsCoprime (Ideal.span {a}) m := by
      rw [Ideal.isCoprime_iff_sup_eq]
      rw [Ideal.eq_top_iff_one]
      have h1 : a ∈ Ideal.span {a} ⊔ m := Ideal.mem_sup_left (Ideal.mem_span_singleton_self a)
      have h2 : a - 1 ∈ Ideal.span {a} ⊔ m := Ideal.mem_sup_right ham
      have := Submodule.sub_mem _ h1 h2
      simpa using this
    simp only [ne_eq, hI, not_false_eq_true, hc, and_self, ite_true]
    exact hlo_136 a ha ham

end

end integer_polynomial_pair_condition

end two_operator_vanishing_principle

end Deduction_1
