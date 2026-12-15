import Mathlib
import P.CubicSplittingHeightData_M33870
import P.FrobeniusScalingOfPowMemSubring_M96595

namespace Deduction_1

namespace two_operator_vanishing_principle

open NumberField NumberField.InfinitePlace

noncomputable section

theorem is_cyclic_of_injective_character {G : Type*} [Group G] [Finite G] (ψ : G →* ℂˣ)
    (hψ : Function.Injective ψ) : IsCyclic G := by
  exact isCyclic_of_injective_ringHom ((Units.coeHom ℂ).comp ψ)
    (Units.val_injective.comp hψ)

theorem exists_injective_complex_character {G : Type*} [Group G] [Finite G] [IsCyclic G] :
    ∃ ψ : G →* ℂˣ, Function.Injective ψ := by
  have hpos : 0 < Nat.card G := Nat.card_pos
  have : NeZero (Nat.card G) := ⟨hpos.ne'⟩
  let e : G ≃* rootsOfUnity (Nat.card G) ℂ :=
    mulEquivOfCyclicCardEq (Complex.card_rootsOfUnity (Nat.card G)).symm
  exact ⟨(rootsOfUnity (Nat.card G) ℂ).subtype.comp e.toMonoidHom,
    Subtype.val_injective.comp e.injective⟩

theorem faithful_character_involution {G : Type*} [Group G] (ψ : G →* ℂˣ)
    (hψ : Function.Injective ψ) {g : G} (hg : orderOf g = 2) : (ψ g : ℂ) = -1 := by
  have h1 : (ψ g : ℂ) ^ 2 = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← map_pow, ← hg, pow_orderOf_eq_one, map_one, Units.val_one]
  have h2 : (ψ g : ℂ) ≠ 1 := by
    intro h
    have hu : ψ g = 1 := Units.val_eq_one.mp h
    have : g = 1 := hψ (by rw [hu, map_one])
    rw [this, orderOf_one] at hg
    exact absurd hg (by norm_num)
  exact (mul_self_eq_one_iff.mp (by rw [← sq]; exact h1)).resolve_left h2

end

end two_operator_vanishing_principle

end Deduction_1
