import P.PrimeStabilizerCondition_M41859
import Mathlib.Data.Set.Card.Arithmetic

section

noncomputable section
namespace ExplicitBounds_1.NumberFieldIdeals_1.ArithmeticModel.adic_valuation_condition_2
open CountingFields_1 NumberField Module

def subfields_of_discriminant (d D : ℕ) : Set Subfields_1 := {K | finrank ℚ K.1 = d ∧ (discr K.1).natAbs = D}

def unramified_outside_of_discriminant (d m : ℕ) : Set Subfields_1 :=
  {K | finrank ℚ K.1 = d ∧ ∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr K.1 → p ∣ m}

theorem discr_set_subset (d D : ℕ) : subfields_of_discriminant d D ⊆ unramified_outside_of_discriminant d D := by
  rintro K ⟨hd, hD⟩
  exact ⟨hd, fun p _ hp => hD ▸ Int.natCast_dvd.1 hp⟩

theorem bounded_discr_subset_union (d : ℕ) (X : ℝ) :
    {K : Subfields_1 | finrank ℚ K.1 = d ∧ |(discr K.1 : ℝ)| ≤ X} ⊆ ⋃ D ∈ Finset.Icc 1 ⌊X⌋₊,
        subfields_of_discriminant d D := by
  rintro K ⟨hd, hX⟩
  have h0 : (discr K.1).natAbs ≠ 0 := Int.natAbs_ne_zero.2 (discr_ne_zero K.1)
  have hcast : ((discr K.1).natAbs : ℝ) = |(discr K.1 : ℝ)| := by
    rw [Nat.cast_natAbs, Int.cast_abs]
  simp only [Set.mem_iUnion, Finset.mem_Icc]
  exact ⟨_, ⟨Nat.one_le_iff_ne_zero.2 h0, Nat.le_floor (hcast ▸ hX)⟩, hd, rfl⟩

end ExplicitBounds_1.NumberFieldIdeals_1.ArithmeticModel.adic_valuation_condition_2
