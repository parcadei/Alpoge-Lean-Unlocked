import Mathlib
import P.CubicSplittingHeightData_M33870
import P.SumMulMapSubSum_M36118
import P.ExistsRightInverseOfIndependentRows_M62525

namespace Deduction_1

namespace two_operator_vanishing_principle

namespace valuation_matches_extension

open NumberField NumberField.InfinitePlace Filter Topology

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M] {m : Ideal (𝓞 K)}

open scoped Classical in
noncomputable def ideal_character_value (χ : galois_index_type K M m →* ℂˣ) (I : Ideal (𝓞 K)) : ℂ :=
  if h : I ≠ ⊥ ∧ IsCoprime I m then (χ (coprime_ideal_class h) : ℂ) else 0

noncomputable def real_character_support (χ : galois_index_type K M m →* ℂˣ) : Finset {v : InfinitePlace K // v.IsReal} :=
  (exists_real_places_character_formula χ).choose

theorem ideal_character_value_top (χ : galois_index_type K M m →* ℂˣ) : ideal_character_value χ ⊤ = 1 := by
  unfold ideal_character_value
  rw [dite_eq_left (top_ne_bot_and_coprime m), coprime_ideal_class_of_extension, map_one, Units.val_one]

theorem ideal_character_value_mul (χ : galois_index_type K M m →* ℂˣ) (I J : Ideal (𝓞 K)) :
    ideal_character_value χ (I * J) = ideal_character_value χ I * ideal_character_value χ J := by
  unfold ideal_character_value
  by_cases hI : I ≠ ⊥ ∧ IsCoprime I m
  · by_cases blo_104 : J ≠ ⊥ ∧ IsCoprime J m
    · rw [dite_eq_left (mul_ne_bot_and_coprime hI blo_104), dite_eq_left hI, dite_eq_left blo_104, coprime_ideal_class_mul hI blo_104, map_mul,
        Units.val_mul]
    · rw [dite_eq_left hI, dite_eq_right blo_104, mul_zero, dite_eq_right]
      rintro ⟨h0, hc⟩
      apply blo_104
      refine ⟨?_, (IsCoprime.mul_left_iff.mp hc).2⟩
      rintro rfl
      exact h0 (by rw [Ideal.mul_bot])
  · rw [dite_eq_right hI, zero_mul, dite_eq_right]
    rintro ⟨h0, hc⟩
    apply hI
    refine ⟨?_, (IsCoprime.mul_left_iff.mp hc).1⟩
    rintro rfl
    exact h0 (by rw [Ideal.bot_mul])

theorem norm_ideal_character_le_one [Finite (galois_index_type K M m)] (χ : galois_index_type K M m →* ℂˣ) (I : Ideal (𝓞 K)) :
    ‖ideal_character_value χ I‖ ≤ 1 := by
  have := galois_index_is_cancel_mul K M m
  unfold ideal_character_value
  split_ifs with h
  · exact (norm_finite_character_eq_one_1 _ _).le
  · rw [norm_zero]
    exact zero_le_one

theorem ideal_character_value_eq_zero_iff (χ : galois_index_type K M m →* ℂˣ) (I : Ideal (𝓞 K)) (hI : I ≠ ⊥) :
    ideal_character_value χ I = 0 ↔ ¬ IsCoprime I m := by
  unfold ideal_character_value
  constructor
  · intro h hc
    rw [dite_eq_left ⟨hI, hc⟩] at h
    exact Units.ne_zero _ h
  · intro hc
    rw [dite_eq_right]
    rintro ⟨_, h⟩
    exact hc h

theorem real_place_character_phase (χ : galois_index_type K M m →* ℂˣ) (a : 𝓞 K) (ha : a ≠ 0) (h1 : a - 1 ∈ m) :
    ideal_character_value χ (Ideal.span {a}) = ∏ v ∈ real_character_support χ, complex_phase_2 (embedding_of_isReal v.2 (a : K)) := by
  unfold ideal_character_value real_character_support
  rw [dite_eq_left (span_ne_bot_and_coprime ha h1)]
  exact (exists_real_places_character_formula χ).choose_spec a ha h1

end valuation_matches_extension

end two_operator_vanishing_principle

end Deduction_1
