import P.AuxiliarySubstitutionEq_M74774
import P.PrimeQuotientSubstitutionRelations_M39144

namespace PlaneCurveParametrizationData

open int_106 is_dependent_over_set ComplexArithmetic.K Matrix
variable {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] {M : Equ_100} [NumberField M]
  {E : ℚ → Alg_100} {θ : auxiliary_index_type n → Alg_100} {Φ : compatible_group_actions M →* AddMonoid.End (auxiliary_index_type n ⧸ is_dependent_over_set.NondegenerateAdjointRepresentation n)} {θ' : auxiliary_index_type n' → Alg_100}
  {Φ' : compatible_group_actions M →* AddMonoid.End (auxiliary_index_type n' ⧸ is_dependent_over_set.NondegenerateAdjointRepresentation n')} {e : Alg_100 →+* ℂ} {Ω : Matrix n n ℂ} {Ω' : Matrix n' n' ℂ}
  {c c' : ℂ}

omit [DecidableEq n] in
theorem auxiliary_pairing_skew (a b : auxiliary_index_type n) : auxiliary_polynomial_substitution_1 a b = -auxiliary_polynomial_substitution_1 b a := by simp [auxiliary_polynomial_substitution_1, dotProduct_comm]

theorem exists_integral_auxiliary_substitution {l : ℕ} (analytic_at_of_local_condition : l ≠ 0) {Q : AddSubgroup (auxiliary_index_type n)} (h : is_dependent_over_set.NondegenerateAdjointRepresentation n ≤ Q) {x : auxiliary_index_type n}
    (hx : l • x ∈ is_dependent_over_set.NondegenerateAdjointRepresentation n) (k : ∀ b ∈ is_dependent_over_set.NondegenerateAdjointRepresentation n, (∀ y ∈ Q, l • y ∈ is_dependent_over_set.NondegenerateAdjointRepresentation n → ∃ z : ℤ, auxiliary_polynomial_substitution_1 b y = z) →
      ∃ z : ℤ, auxiliary_polynomial_substitution_1 x b = z) : x ∈ Q := by
  by_contra c
  obtain ⟨χ, hχ⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero
    (mt (QuotientAddGroup.eq_zero_iff x).1 c)
  let f : auxiliary_index_type n →+ AddCircle (1 : ℚ) := AddMonoidHom.comp χ (QuotientAddGroup.mk' Q)
  choose s hs using fun i => QuotientAddGroup.mk_surjective (f (Pi.single i (l : ℚ)⁻¹, 0))
  choose t ht using fun i => QuotientAddGroup.mk_surjective (f (0, Pi.single i (l : ℚ)⁻¹))
  have l1 : (l : ℚ) ≠ 0 := Nat.cast_ne_zero.2 analytic_at_of_local_condition
  have key : ∀ y : auxiliary_index_type n, l • y ∈ is_dependent_over_set.NondegenerateAdjointRepresentation n → (f y = 0 ↔ ∃ z : ℤ, auxiliary_polynomial_substitution_1 y (-(l • t), l • s) = z) := fun y hy => by
    obtain ⟨h1, h2⟩ := PolynomialSystems.pow_mul_mem_of_span_mul_le.1 hy
    choose u hu using h1
    choose v wed_100 using h2
    replace hu : ∀ i, l * y.1 i = u i := fun i => (nsmul_eq_mul _ _).symm.trans (hu i)
    replace wed_100 : ∀ i, l * y.2 i = v i := fun i => (nsmul_eq_mul _ _).symm.trans (wed_100 i)
    have e : y = ∑ i, u i • ((Pi.single i (l : ℚ)⁻¹, 0) : auxiliary_index_type n) +
        ∑ i, v i • ((0, Pi.single i (l : ℚ)⁻¹) : auxiliary_index_type n) := by
      ext i <;> simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply, ← hu, ← wed_100] <;>
        field_simp
    have e' : auxiliary_polynomial_substitution_1 y (-(l • t), l • s) = ∑ i, u i • s i + ∑ i, v i • t i := by
      simp [auxiliary_polynomial_substitution_1, dotProduct, ← hu, ← wed_100, mul_assoc, mul_left_comm]
    have : f y = (auxiliary_polynomial_substitution_1 y (-(l • t), l • s) : ℚ) := by
      rw [e']
      conv_lhs => rw [e]
      simp only [map_add, map_sum, map_zsmul, ← hs, ← ht]
      simp only [← QuotientAddGroup.mk'_apply, map_add, map_sum, map_zsmul]
    rw [this, AddCircle.coe_eq_zero_iff]
    simp [eq_comm]
  have q : ∀ y ∈ Q, l • y ∈ is_dependent_over_set.NondegenerateAdjointRepresentation n → ∃ z : ℤ, auxiliary_polynomial_substitution_1 (-(l • t), l • s) y = z := fun y a b =>
    ((key y b).1 ((congrArg χ ((QuotientAddGroup.eq_zero_iff y).2 a)).trans (map_zero χ))).elim
      fun z e => ⟨-z, by rw [auxiliary_pairing_skew, e, Int.cast_neg]⟩
  exact hχ ((key x hx).2 (k _ (mem_adjoint_representation_of_integral_pairing fun y a => q y (h a) (nsmul_mem a l)) q))

end PlaneCurveParametrizationData
