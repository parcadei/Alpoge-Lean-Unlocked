module
public import P.AugmentedCoordinateVector_M43861
public import P.RelativeHeightEqMulHeight_M82843

@[expose] public section

noncomputable section
namespace w_arith.Roth_1.Subspace_1
open NumberField

theorem finite_field_family_conclusion_holds : finite_field_family_conclusion := by
  refine ⟨fun a h0 hg i => ?_, log_abs_discr_rat⟩
  have h1 : a 1 = -a 0 := by omega
  have szp_100 : ∀ j : Fin 2, (a j).natAbs = (a 0).natAbs :=
    Fin.forall_fin_two.2 ⟨rfl, by rw [h1, Int.natAbs_neg]⟩
  have hd : a i ∣ Finset.univ.gcd a :=
    Finset.dvd_gcd fun j _ => Int.natAbs_dvd_natAbs.1 (by rw [szp_100 i, szp_100 j])
  rw [hg] at hd
  exact Int.isUnit_iff_abs_eq.1 (isUnit_of_dvd_one hd)

end w_arith.Roth_1.Subspace_1
