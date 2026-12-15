import Mathlib
import R.IsNoetherianOfAffineSections_M62918
import R.FiniteTypeIdealProperty_M25903
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry

namespace SchemeGeometry_7

private theorem radical_ker_le_of_reduced {R S : Type*} [CommRing R] [CommRing S] [IsReduced S]
    (f : R →+* S) : (RingHom.ker f).radical ≤ RingHom.ker f := by
  intro x hx
  obtain ⟨n, hn⟩ := hx
  rw [RingHom.mem_ker, map_pow] at hn
  rw [RingHom.mem_ker]
  exact IsNilpotent.eq_zero ⟨n, hn⟩

theorem blowup_sequence_property : blowup_sequence_condition_1.{u} := by
  intro k integrable_fderiv_smul X p Z ism J hsub
  have h_loc_4605 : ∀ x : ↥Z.subscheme, _root_.IsReduced ↑(Z.subscheme.presheaf.stalk x) := by
    intro x
    have := stalk_is_domain_of_smooth (Z.subschemeι ≫ p) x
    infer_instance
  have h_loc_10644 : AlgebraicGeometry.IsReduced Z.subscheme :=
    isReduced_of_isReduced_stalk Z.subscheme
  have hcomp : ∀ U : Z.subscheme.Opens,
      _root_.IsReduced ↑(Z.subscheme.presheaf.obj (Opposite.op U)) :=
    fun U => AlgebraicGeometry.IsReduced.component_reduced U
  have h_loc_16080 : ∀ U : X.affineOpens, (Z.ideal U).radical ≤ Z.ideal U := by
    intro U
    rw [← Z.ker_subschemeι_app U]
    exact radical_ker_le_of_reduced _
  have hle : Z.support ≤ J.support := SetLike.coe_subset_coe.mp hsub
  have h_lt_451 : J ≤ Scheme.IdealSheafData.vanishingIdeal Z.support := by
    apply (Scheme.IdealSheafData.gc J Z.support).mp
    exact hle
  rw [Scheme.IdealSheafData.vanishingIdeal_support] at h_lt_451
  have h_loc_1568 : Z.radical ≤ Z := by
    rw [Scheme.IdealSheafData.le_def]
    intro U
    rw [Scheme.IdealSheafData.radical_ideal]
    exact h_loc_16080 U
  exact le_trans h_lt_451 h_loc_1568

end SchemeGeometry_7
