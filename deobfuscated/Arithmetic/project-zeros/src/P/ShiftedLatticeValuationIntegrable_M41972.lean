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
    IntegrableOn (fun β => val (ShiftedValuedLattice.shift β F.pt) - val (H.pt ⊓ ShiftedValuedLattice.shift β F.pt))
      (Iic 0) := by
  have h0 : IntegrableOn (exists_monic_annihilator_of_commute F H) (Ici 0) :=
    (integrableOn_Ici_iff_integrableOn_Ioi).2 (integrable_on_positive_ray F H)
  have h1 := h0.comp_neg
  rw [Set.neg_Ici, neg_zero] at h1
  refine h1.congr_fun (fun β _ => ?_) measurableSet_Iic
  have e : ShiftedValuedLattice.shift β (ShiftedValuedLattice.shift (-β) H.pt) = H.pt := by
    simpa using shift_neg_shift_1 (-β) H.pt
  simp only [exists_monic_annihilator_of_commute]
  rw [← relation_shift β F.pt, e, Con_101.rel, inf_comm]

private theorem integrable_shifted_meet_defect (F H : ProjectiveKobayashiChain L) :
    IntegrableOn (fun β => val H.pt - val (H.pt ⊓ ShiftedValuedLattice.shift β F.pt)) (Ioi 0) :=
  integrable_on_positive_ray H F

theorem shifted_lattice_valuation_difference (F H H' : ProjectiveKobayashiChain L) : (dist F H' ^ 2 - dist F H ^ 2) / 2 =
    ∫ β, (val (H.pt ⊓ ShiftedValuedLattice.shift β F.pt) - val (H'.pt ⊓ ShiftedValuedLattice.shift β F.pt) -
      if 0 < β then val H.pt - val H'.pt else 0) := by
  set k : ℝ → ℝ := fun β =>
      val (H.pt ⊓ ShiftedValuedLattice.shift β F.pt) - val (H'.pt ⊓ ShiftedValuedLattice.shift β F.pt) -
      if 0 < β then val H.pt - val H'.pt else 0 with hk
  have lo : EqOn k (fun β => (val (ShiftedValuedLattice.shift β F.pt) - val (H'.pt ⊓ ShiftedValuedLattice.shift β F.pt)) -
      (val (ShiftedValuedLattice.shift β F.pt) - val (H.pt ⊓ ShiftedValuedLattice.shift β F.pt))) (Iic 0) := by
    intro β hβ
    simp only [hk, ite_eq_right (not_lt.2 (mem_Iic.1 hβ))]
    ring
  have hi : EqOn k (fun β => (val H'.pt - val (H'.pt ⊓ ShiftedValuedLattice.shift β F.pt)) -
      (val H.pt - val (H.pt ⊓ ShiftedValuedLattice.shift β F.pt))) (Ioi 0) := by
    intro β hβ
    simp only [hk, ite_eq_left (mem_Ioi.1 hβ)]
    ring
  have iL := ((shifted_lattice_valuation_integrable F H').sub (shifted_lattice_valuation_integrable F H)).congr_fun lo.symm
    measurableSet_Iic
  have h_loc_12339 := ((integrable_shifted_meet_defect F H').sub (integrable_shifted_meet_defect F H)).congr_fun hi.symm
    measurableSet_Ioi
  rw [← intervalIntegral.integral_Iic_add_Ioi iL h_loc_12339, setIntegral_congr_fun measurableSet_Iic lo,
    setIntegral_congr_fun measurableSet_Ioi hi,
    integral_sub (shifted_lattice_valuation_integrable F H') (shifted_lattice_valuation_integrable F H),
    integral_sub (integrable_shifted_meet_defect F H') (integrable_shifted_meet_defect F H)]
  have e := shifted_meet_valuation_identity F H
  have e' := shifted_meet_valuation_identity F H'
  linarith

end ProjectiveKobayashiChain
end Ari_102
