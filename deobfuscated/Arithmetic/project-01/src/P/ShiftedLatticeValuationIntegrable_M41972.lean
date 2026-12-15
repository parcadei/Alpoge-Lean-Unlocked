module

public import P.IntegrableOnPositiveRay_M56139

@[expose] public section

open Filter Topology MeasureTheory Set
noncomputable section
namespace Ari_102
namespace ProjectiveKobayashiChain
open ShiftedValuedLattice
variable {L : Type*} [Lattice L] [ShiftedValuedLattice L]

private theorem shifted_lattice_valuation_integrable (F H : ProjectiveKobayashiChain L) :
    IntegrableOn (fun β => val (ShiftedValuedLattice.shift β F.pt) - val (H.pt ⊓ ShiftedValuedLattice.shift β F.pt)) (Iic 0) := by
  have h : IntegrableOn (exists_monic_annihilator_of_commute F H) (Ioi (-0)) := by rw [neg_zero]; exact integrable_on_positive_ray F H
  refine (integrableOn_Iic_iff_integrableOn_Iio).2 (h.comp_neg_Iio.congr_fun (fun β _ => ?_) measurableSet_Iio)
  have back : ShiftedValuedLattice.shift β (ShiftedValuedLattice.shift (-β) H.pt) = H.pt := by
    rw [← shift_add, add_neg_cancel, shift_zero_eq_value]
  dsimp only
  rw [exists_monic_annihilator_of_commute, ← relation_shift β, back, Con_101.rel, inf_comm]

theorem shifted_lattice_valuation_difference (F H H' : ProjectiveKobayashiChain L) : (dist F H' ^ 2 - dist F H ^ 2) / 2 =
    ∫ β, (val (H.pt ⊓ ShiftedValuedLattice.shift β F.pt) - val (H'.pt ⊓ ShiftedValuedLattice.shift β F.pt) -
      if 0 < β then val H.pt - val H'.pt else 0) := by
  have high : ∀ H : ProjectiveKobayashiChain L, IntegrableOn (fun β => val H.pt - val (H.pt ⊓ ShiftedValuedLattice.shift β F.pt)) (Ioi 0) :=
    fun H => integrable_on_positive_ray H F
  have e₁ : EqOn (fun β => (val (ShiftedValuedLattice.shift β F.pt) - val (H'.pt ⊓ ShiftedValuedLattice.shift β F.pt)) -
      (val (ShiftedValuedLattice.shift β F.pt) - val (H.pt ⊓ ShiftedValuedLattice.shift β F.pt)))
      (fun β => val (H.pt ⊓ ShiftedValuedLattice.shift β F.pt) - val (H'.pt ⊓ ShiftedValuedLattice.shift β F.pt) -
        if 0 < β then val H.pt - val H'.pt else 0) (Iic 0) := fun β hβ => by
    simp only [ite_eq_right (not_lt.2 (mem_Iic.1 hβ))]
    ring
  have e₂ : EqOn (fun β => (val H'.pt - val (H'.pt ⊓ ShiftedValuedLattice.shift β F.pt)) -
      (val H.pt - val (H.pt ⊓ ShiftedValuedLattice.shift β F.pt)))
      (fun β => val (H.pt ⊓ ShiftedValuedLattice.shift β F.pt) - val (H'.pt ⊓ ShiftedValuedLattice.shift β F.pt) -
        if 0 < β then val H.pt - val H'.pt else 0) (Ioi 0) := fun β hβ => by
    simp only [ite_eq_left (mem_Ioi.1 hβ)]
    ring
  rw [← intervalIntegral.integral_Iic_add_Ioi
      (((shifted_lattice_valuation_integrable F H').sub (shifted_lattice_valuation_integrable F H)).congr_fun e₁ measurableSet_Iic)
      (((high H').sub (high H)).congr_fun e₂ measurableSet_Ioi),
    ← setIntegral_congr_fun measurableSet_Iic e₁, ← setIntegral_congr_fun measurableSet_Ioi e₂,
    integral_sub (shifted_lattice_valuation_integrable F H') (shifted_lattice_valuation_integrable F H), integral_sub (high H') (high H), sub_div,
    shifted_meet_valuation_identity, shifted_meet_valuation_identity]
  ring

end ProjectiveKobayashiChain
end Ari_102
