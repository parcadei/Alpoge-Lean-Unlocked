import Mathlib
import P.IntegralDifferentialTensorLattice_M98769
import P.AddHomExactSequenceBound_M74996
import P.LevelAndCoeffOfPowEqOne_M49573
import P.BlockMatrixModel_M18300
import P.FiniteMiddleOfExact_M68975

namespace Deduction_1

namespace two_operator_vanishing_principle

namespace FiniteGroupCounting_1

variable {A : Type*} [AddCommGroup A]

private lemma card_eq_zero_iff_not_finite (G : Type*) [AddCommGroup G] :
    Nat.card G = 0 ↔ ¬ Finite G := by
  constructor
  · intro h hG
    have := Nat.card_pos (α := G)
    omega
  · intro h
    have := not_finite_iff_infinite.mp h
    exact Nat.card_eq_zero_of_infinite

theorem level_condition_and_coefficient_eq (σ : AddMonoid.End A) (n : ℕ) (hσ : σ ^ n = 1) (H : AddSubgroup A)
    [H.FiniteIndex] (h_loc_10600 : AddMonoid.End H) (h_mem_644 : ∀ h : H, (h_loc_10600 h : A) = σ h) :
    (endomorphism_level_condition h_loc_10600 n ↔ endomorphism_level_condition σ n) ∧ endomorphism_coefficient h_loc_10600 n = endomorphism_coefficient σ n := by
  have hle : H ≤ H.comap σ := by
    intro x hx
    have := (h_loc_10600 ⟨x, hx⟩).2
    rw [h_mem_644] at this
    exact this
  let h_loc_12895 : AddMonoid.End (A ⧸ H) := QuotientAddGroup.map H H σ hle
  have h_loc_8399 : ∀ a : A, h_loc_12895 (QuotientAddGroup.mk a) = QuotientAddGroup.mk (σ a) := fun a => rfl
  have h_loc_18497 : Function.Semiconj (QuotientAddGroup.mk : A → A ⧸ H) σ h_loc_12895 :=
    fun a => (h_loc_8399 a).symm
  have h_loc_7595 : Function.Semiconj (Subtype.val : H → A) h_loc_10600 σ := fun h => h_mem_644 h
  have hQ : h_loc_12895 ^ n = 1 := by
    ext x
    induction x using QuotientAddGroup.induction_on with
    | H a =>
      show (⇑(h_loc_12895 ^ n)) (QuotientAddGroup.mk a) = QuotientAddGroup.mk a
      rw [AddMonoid.End.coe_pow, ← (h_loc_18497.iterate_right n) a, ← AddMonoid.End.coe_pow, hσ]
      rfl
  have h_le_6175 : h_loc_10600 ^ n = 1 := by
    ext h
    show ((⇑(h_loc_10600 ^ n)) h : A) = h
    rw [AddMonoid.End.coe_pow, (h_loc_7595.iterate_right n) h, ← AddMonoid.End.coe_pow, hσ]
    rfl
  have h_loc_22401 : Function.Exact H.subtype (QuotientAddGroup.mk' H) := by
    intro y
    simp [QuotientAddGroup.eq_zero_iff]
  have hinj : Function.Injective H.subtype := Subtype.val_injective
  have hsurj : Function.Surjective (QuotientAddGroup.mk' H) := QuotientAddGroup.mk'_surjective H
  have hfσ : ∀ a : H, H.subtype (h_loc_10600 a) = σ (H.subtype a) := fun a => h_mem_644 a
  have h_loc_12568 : ∀ b : A, QuotientAddGroup.mk' H (σ b) = h_loc_12895 (QuotientAddGroup.mk' H b) := fun b => rfl
  obtain ⟨h_finite_9, hQq⟩ := level_and_coeff_of_pow_eq_one h_loc_12895 n hQ
  obtain ⟨h_ne_zero_368, h_loc_3705⟩ := h_finite_9
  obtain ⟨f₀, f₁, f₂, f₃, f₄, f₅, e₀, e₁, e₂, e₃, e₄, e₅⟩ :=
    exact_sequence_endomorphism_pow h_loc_10600 σ h_loc_12895 n H.subtype (QuotientAddGroup.mk' H) hinj hsurj h_loc_22401 hfσ h_loc_12568 h_le_6175 hσ hQ
  have ex := add_hom_exact_sequence_bound h_loc_10600 σ h_loc_12895 n H.subtype (QuotientAddGroup.mk' H) hinj hsurj h_loc_22401 hfσ h_loc_12568
    h_le_6175 hσ hQ
  have i0 : Finite (integral_differential_tensor_lattice h_loc_10600 n) ↔ Finite (integral_differential_tensor_lattice σ n) := by
    constructor
    · intro h
      exact finite_middle_of_exact f₀ f₁ e₀
    · intro h
      exact finite_middle_of_exact f₅ f₀ e₅
  have ist_101 : Finite (iterate_fixed_points h_loc_10600 n) ↔ Finite (iterate_fixed_points σ n) := by
    constructor
    · intro h
      exact finite_middle_of_exact f₃ f₄ e₃
    · intro h
      exact finite_middle_of_exact f₂ f₃ e₂
  have iff : endomorphism_level_condition h_loc_10600 n ↔ endomorphism_level_condition σ n := by
    unfold endomorphism_level_condition
    rw [i0, ist_101]
  refine ⟨iff, ?_⟩
  by_cases hfin : endomorphism_level_condition h_loc_10600 n
  · obtain ⟨_, heq⟩ := ex.1 hfin ⟨h_ne_zero_368, h_loc_3705⟩
    rw [heq, hQq, mul_one]
  · have h_loc_13710 : ¬ endomorphism_level_condition σ n := fun h => hfin (iff.mpr h)
    unfold endomorphism_level_condition at hfin h_loc_13710
    unfold endomorphism_coefficient
    by_cases h0 : Finite (integral_differential_tensor_lattice h_loc_10600 n)
    · have h1 : ¬ Finite (iterate_fixed_points h_loc_10600 n) := fun h => hfin ⟨h0, h⟩
      have h_loc_21736 : ¬ Finite (iterate_fixed_points σ n) := fun h => h1 (ist_101.mpr h)
      rw [(card_eq_zero_iff_not_finite _).mpr h1, (card_eq_zero_iff_not_finite _).mpr h_loc_21736]
      simp
    · have h_loc_23187 : ¬ Finite (integral_differential_tensor_lattice σ n) := fun h => h0 (i0.mpr h)
      rw [(card_eq_zero_iff_not_finite _).mpr h0, (card_eq_zero_iff_not_finite _).mpr h_loc_23187]
      simp

end FiniteGroupCounting_1

end two_operator_vanishing_principle

end Deduction_1
