import P.PowMulMemOfSpanMulLe_M15561
import P.ExistsResidueSpecialization_M93374
import P.ExistsUniformTraceBound_M06476

namespace PlaneCurveParametrizationData

open int_106 is_dependent_over_set ComplexArithmetic.K Matrix
variable {n : Type} [Fintype n] [DecidableEq n] {M : Equ_100} [NumberField M] {E : ℚ → Alg_100} {θ : auxiliary_index_type n → Alg_100}
  {Φ : compatible_group_actions M →* AddMonoid.End (auxiliary_index_type n ⧸ NondegenerateAdjointRepresentation n)} {e : Alg_100 →+* ℂ} {Ω : Matrix n n ℂ} {c : ℂ} {l : ℕ}
  {L : AddSubgroup (auxiliary_index_type n)} {R : Finset (auxiliary_index_type n)} {F : V n → ℂ}

theorem ex_double_eq_one_iff_integer (t : ℚ) : ex (2 * t : ℚ) = 1 ↔ ∃ z : ℤ, t = z := by
  rw [ex, Complex.exp_eq_one_iff]
  refine exists_congr fun z => ?_
  have : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
  rw [← Rat.cast_inj (α := ℂ)]
  push_cast
  exact ⟨fun h => mul_right_cancel₀ this (by linear_combination h),
    fun h => by linear_combination (2 * Real.pi * Complex.I : ℂ) * h⟩

noncomputable def polynomial_index_pairing (n : Type) [Fintype n] : auxiliary_index_type n →ₗ[ℚ] auxiliary_index_type n →ₗ[ℚ] ℚ :=
  LinearMap.mk₂ ℚ auxiliary_polynomial_substitution_1 (fun _ _ _ => by simp [auxiliary_polynomial_substitution_1]; ring) (fun _ _ _ => by simp [auxiliary_polynomial_substitution_1]; ring)
    (fun _ _ _ => by simp [auxiliary_polynomial_substitution_1]; ring) (fun _ _ _ => by simp [auxiliary_polynomial_substitution_1]; ring)

omit [DecidableEq n] in
theorem auxiliary_substitution_eq_1 (a b : auxiliary_index_type n) : auxiliary_polynomial_substitution_1 a b = polynomial_index_pairing n a b := rfl

theorem mem_adjoint_representation_of_integral_pairing {a : auxiliary_index_type n} (h : ∀ b ∈ NondegenerateAdjointRepresentation n, ∃ z : ℤ, auxiliary_polynomial_substitution_1 a b = z) : a ∈ NondegenerateAdjointRepresentation n := by
  have o : ∀ i j : n, ∃ z : ℤ, (Pi.single i 1 : n → ℚ) j = z := fun i j =>
    ⟨if j = i then 1 else 0, by simp [Pi.single_apply]⟩
  refine PolynomialSystems.pow_mul_mem_of_span_mul_le.2 ⟨fun i => ?_, fun i => ?_⟩
  · simpa [auxiliary_polynomial_substitution_1] using h (0, Pi.single i 1) (PolynomialSystems.pow_mul_mem_of_span_mul_le.2 ⟨fun _ => ⟨0, by simp⟩, o i⟩)
  · obtain ⟨z, hz⟩ := h (Pi.single i 1, 0) (PolynomialSystems.pow_mul_mem_of_span_mul_le.2 ⟨o i, fun _ => ⟨0, by simp⟩⟩)
    exact ⟨-z, by simpa [auxiliary_polynomial_substitution_1, neg_eq_iff_eq_neg] using hz⟩

end PlaneCurveParametrizationData
