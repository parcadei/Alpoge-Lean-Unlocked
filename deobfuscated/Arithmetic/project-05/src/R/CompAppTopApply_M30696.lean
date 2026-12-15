import Mathlib
import R.ReesConstantLocalization_M20593
import R.AffineBlowupCondition_M21950
import R.LiftUnique_M92452
import R.AppLeTopEqAppTop_M41228
import R.ExistsCommonNumberField_M94334
import R.ReesDegreeOneMem_M25636
import R.CoordinateHyperplaneIdeal_M00076
import R.BlowupChartCoordinateApply_M68617
import R.EtaleCoordinateChart_M97060
import R.MemSupportComapOfMemSupport_M17658
import R.StableUnderBaseChangedEndomorphism_M27649

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry_7

universe u

def lifted_coordinate_subset (m : ℕ) (S : Finset (Fin m)) : Finset (ULift.{u} (Fin m)) :=
  S.map ⟨fun j => (ULift.up j : ULift.{u} (Fin m)), fun _ _ h => congrArg ULift.down h⟩

@[simp] theorem mem_lift_finset_iff {m : ℕ} (S : Finset (Fin m)) (x : ULift.{u} (Fin m)) :
    x ∈ lifted_coordinate_subset.{u} m S ↔ x.down ∈ S := by
  constructor
  · intro h
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp h
    exact ha
  · intro h
    exact Finset.mem_map.mpr ⟨x.down, h, rfl⟩

theorem mem_lifted_finset {m : ℕ} (S : Finset (Fin m)) (j : Fin m) :
    (ULift.up j : ULift.{u} (Fin m)) ∈ lifted_coordinate_subset.{u} m S ↔ j ∈ S :=
  mem_lift_finset_iff S _

theorem up_mem_lifted_finset {m : ℕ} {S : Finset (Fin m)} {j : Fin m} (hj : j ∈ S) :
    (ULift.up j : ULift.{u} (Fin m)) ∈ lifted_coordinate_subset.{u} m S :=
  (mem_lift_finset_iff S _).mpr hj

theorem down_mem_of_mem_lift {m : ℕ} {S : Finset (Fin m)} {x : ULift.{u} (Fin m)}
    (hx : x ∈ lifted_coordinate_subset.{u} m S) : x.down ∈ S :=
  (mem_lift_finset_iff S x).mp hx

abbrev coordinate_stratum_ideal (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) :
    Ideal (MvPolynomial (ULift.{u} (Fin m)) k) :=
  coordinate_stratum_ideal_1 k (lifted_coordinate_subset.{u} m S)

def affine_coordinate_space (k : Type u) [Field k] (m : ℕ) :
    coordinate_space k m ≅ Spec (CommRingCat.of (MvPolynomial (ULift.{u} (Fin m)) k)) :=
  AffineSpace.SpecIso (ULift.{u} (Fin m)) (CommRingCat.of k)

private theorem comp_app_top_apply {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (x : Γ(Z, ⊤)) : (f ≫ g).appTop.hom x = f.appTop.hom (g.appTop.hom x) := rfl

private theorem spec_map_app_top_apply {R S : CommRingCat.{u}} (f : R ⟶ S) (x : R) :
    (Spec.map f).appTop.hom ((Scheme.ΓSpecIso R).inv.hom x)
      = (Scheme.ΓSpecIso S).inv.hom (f.hom x) := by
  have h : (Scheme.ΓSpecIso R).inv ≫ (Spec.map f).appTop = f ≫ (Scheme.ΓSpecIso S).inv := by
    rw [← cancel_mono (Scheme.ΓSpecIso S).hom]
    simp [Scheme.ΓSpecIso_naturality]
  have h2 : ((Scheme.ΓSpecIso R).inv ≫ (Spec.map f).appTop).hom x
      = (f ≫ (Scheme.ΓSpecIso S).inv).hom x := by rw [h]
  exact h2

private theorem affine_coordinate_eq_spec_variable (k : Type u) [Field k] (m : ℕ)
    (j : ULift.{u} (Fin m)) :
    (affine_coordinate_space k m).inv.appTop.hom (AffineSpace.coord (Spec (CommRingCat.of k)) j)
      = (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (ULift.{u} (Fin m)) k))).inv.hom
          (MvPolynomial.X j) := by
  apply AlgebraicGeometry.AffineSpace.SpecIso_inv_appTop_coord

private theorem coordinate_section_eq_variable (k : Type u) [Field k] (m : ℕ)
    (j : ULift.{u} (Fin m)) :
    (affine_coordinate_space k m).hom.appTop.hom
        ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (ULift.{u} (Fin m)) k))).inv.hom
          (MvPolynomial.X j))
      = AffineSpace.coord (Spec (CommRingCat.of k)) j := by
  rw [← affine_coordinate_eq_spec_variable k m j, ← comp_app_top_apply, Iso.hom_inv_id]
  simp

private theorem coordinate_structure_eq_spec_map (k : Type u) [Field k] (m : ℕ) :
    (affine_coordinate_space k m).inv ≫ structure_morphism k m
      = Spec.map (CommRingCat.ofHom
          (MvPolynomial.C : k →+* MvPolynomial (ULift.{u} (Fin m)) k)) := by
  simp [affine_coordinate_space, structure_morphism]

abbrev coordinate_blowup (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) : Scheme.{u} :=
  ideal_scheme (coordinate_stratum_ideal k m S)

def coordinate_chart_morphism (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) :
    coordinate_blowup k m S ⟶ coordinate_space k m :=
  SchemeBlowup.ideal_scheme_morphism (coordinate_stratum_ideal k m S) ≫ (affine_coordinate_space k m).inv

private theorem coordinate_ideal_comap_iso (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) :
    (ideal_sheaf_of_ideal (coordinate_stratum_ideal k m S)).comap (affine_coordinate_space k m).hom
      = coordinate_ideal_sheaf k m S := by
  have : IsAffine (coordinate_space k m) := inferInstance
  have h_loc_4613 : ((affine_coordinate_space k m).hom.appTop.hom) ''
      (((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (ULift.{u} (Fin m)) k))).inv.hom) ''
        ((MvPolynomial.X : ULift.{u} (Fin m) → MvPolynomial (ULift.{u} (Fin m)) k) ''
          (↑(lifted_coordinate_subset.{u} m S) : Set (ULift.{u} (Fin m)))))
      = (fun i => AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up i)) ''
          (↑S : Set (Fin m)) := by
    ext x
    constructor
    · rintro ⟨y, ⟨z, ⟨j, hj, rfl⟩, rfl⟩, rfl⟩
      exact ⟨j.down, Finset.mem_coe.mpr (down_mem_of_mem_lift (Finset.mem_coe.mp hj)),
        (coordinate_section_eq_variable k m j).symm⟩
    · rintro ⟨i, hi, rfl⟩
      refine ⟨(Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (ULift.{u} (Fin m)) k))).inv.hom
          (MvPolynomial.X (ULift.up i)),
        ⟨MvPolynomial.X (ULift.up i),
          ⟨ULift.up i, Finset.mem_coe.mpr (up_mem_lifted_finset (Finset.mem_coe.mp hi)), rfl⟩, rfl⟩,
        ?_⟩
      exact coordinate_section_eq_variable k m (ULift.up i)
  have hI : (coordinate_stratum_ideal k m S : Ideal (MvPolynomial (ULift.{u} (Fin m)) k))
      = Ideal.span ((MvPolynomial.X : ULift.{u} (Fin m) → MvPolynomial (ULift.{u} (Fin m)) k) ''
          (↑(lifted_coordinate_subset.{u} m S) : Set (ULift.{u} (Fin m)))) :=
    coordinate_stratum_ideal_eq_span k (lifted_coordinate_subset.{u} m S)
  rw [spec_ideal_global_sections, Scheme.IdealSheafData.comap_of_ideal_top, affine_coordinate_span, hI,
    Ideal.map_span, Ideal.map_span, h_loc_4613]

theorem coordinate_blowup_ideal_condition (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) :
    ideal_morphism_condition (coordinate_chart_morphism k m S) (coordinate_ideal_sheaf k m S) := by
  rw [← coordinate_ideal_comap_iso k m S]
  exact (affine_blowup_condition (coordinate_stratum_ideal k m S)).ideal_morphism_comp_iso
    (affine_coordinate_space k m).symm

abbrev coordinate_ideal_generator (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) (s : Fin m) (hs : s ∈ S) :
    ↥(coordinate_stratum_ideal k m S) :=
  restricted_variable k (lifted_coordinate_subset.{u} m S) (ULift.up s) (up_mem_lifted_finset hs)

abbrev affine_chart_to_sections (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) (s : Fin m) (hs : s ∈ S) :=
  HomogeneousLocalization.Away (rees_graded_piece (coordinate_stratum_ideal k m S))
    (rees_degree_one (coordinate_stratum_ideal k m S) (coordinate_ideal_generator k m S s hs))

def chart_sections_ring_equiv (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) (s : Fin m) (hs : s ∈ S) :
    affine_chart_to_sections k m S s hs ≃+* MvPolynomial (ULift.{u} (Fin m)) k :=
  @homogeneous_chart_equiv_mv_polynomial k _ (ULift.{u} (Fin m)) (Classical.decEq _) (lifted_coordinate_subset.{u} m S) (ULift.up s)
    (up_mem_lifted_finset hs)

def affine_chart_ring_iso (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) (s : Fin m) (hs : s ∈ S) :
    CommRingCat.of (affine_chart_to_sections k m S s hs) ≅
      CommRingCat.of (MvPolynomial (ULift.{u} (Fin m)) k) :=
  (chart_sections_ring_equiv k m S s hs).toCommRingCatIso

def coordinate_subscheme_iso_affine_space (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) (s : Fin m) (hs : s ∈ S) :
    Spec (CommRingCat.of (affine_chart_to_sections k m S s hs)) ≅
      Spec (CommRingCat.of (MvPolynomial (ULift.{u} (Fin m)) k)) where
  hom := Spec.map (affine_chart_ring_iso k m S s hs).inv
  inv := Spec.map (affine_chart_ring_iso k m S s hs).hom
  hom_inv_id := by rw [← Spec.map_comp, Iso.hom_inv_id, Spec.map_id]
  inv_hom_id := by rw [← Spec.map_comp, Iso.inv_hom_id, Spec.map_id]

def local_stage_eq_pullback (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) (s : Fin m) (hs : s ∈ S) :
    Spec (CommRingCat.of (affine_chart_to_sections k m S s hs)) ≅ coordinate_space k m :=
  coordinate_subscheme_iso_affine_space k m S s hs ≪≫ (affine_coordinate_space k m).symm

def affine_chart_inclusion (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) (s : Fin m)
    (hs : s ∈ S) :
    Spec (CommRingCat.of (affine_chart_to_sections k m S s hs)) ⟶ coordinate_blowup k m S :=
  blowup_chart_morphism (coordinate_stratum_ideal k m S) (coordinate_ideal_generator k m S s hs)

instance open_immersion_coordinate_chart (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m))
    (s : Fin m) (hs : s ∈ S) : IsOpenImmersion (affine_chart_inclusion k m S s hs) :=
  is_open_immersion_blowup_chart (coordinate_stratum_ideal k m S) (coordinate_ideal_generator k m S s hs)

private def affine_chart_endomorphism (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) (s : Fin m) :
    MvPolynomial (ULift.{u} (Fin m)) k →ₐ[k] MvPolynomial (ULift.{u} (Fin m)) k :=
  @variable_substitution k _ (ULift.{u} (Fin m)) (Classical.decEq _) (lifted_coordinate_subset.{u} m S) (ULift.up s)

private theorem chart_endomorphism_comp_iso_inv (k : Type u) [Field k] (m : ℕ)
    (S : Finset (Fin m)) (s : Fin m) :
    Spec.map (CommRingCat.ofHom (affine_chart_endomorphism k m S s).toRingHom)
        ≫ (affine_coordinate_space k m).inv
      = (affine_coordinate_space k m).inv ≫ affine_chart_endomorphism_1 k m S s := by
  refine AffineSpace.hom_ext ?_ ?_
  · show (Spec.map (CommRingCat.ofHom (affine_chart_endomorphism k m S s).toRingHom)
          ≫ (affine_coordinate_space k m).inv) ≫ structure_morphism k m
      = ((affine_coordinate_space k m).inv ≫ affine_chart_endomorphism_1 k m S s) ≫ structure_morphism k m
    rw [Category.assoc, Category.assoc, chart_endomorphism_over_base, coordinate_structure_eq_spec_map,
      ← Spec.map_comp]
    congr 1
    ext r
    simp [affine_chart_endomorphism]
  · intro i
    show (Spec.map (CommRingCat.ofHom (affine_chart_endomorphism k m S s).toRingHom)
          ≫ (affine_coordinate_space k m).inv).appTop.hom
            (AffineSpace.coord (Spec (CommRingCat.of k)) i)
      = ((affine_coordinate_space k m).inv ≫ affine_chart_endomorphism_1 k m S s).appTop.hom
            (AffineSpace.coord (Spec (CommRingCat.of k)) i)
    rw [comp_app_top_apply, comp_app_top_apply, affine_coordinate_eq_spec_variable,
      spec_map_app_top_apply, chart_pullback_coord]
    by_cases hc : i.down ∈ S ∧ i.down ≠ s
    · rw [if_pos hc, map_mul, affine_coordinate_eq_spec_variable, affine_coordinate_eq_spec_variable]
      simp [affine_chart_endomorphism, ULift.ext_iff, hc.1, hc.2]
    · rw [if_neg hc, affine_coordinate_eq_spec_variable]
      simp [affine_chart_endomorphism, ULift.ext_iff, hc]

theorem coordinate_blowup_chart_factor (k : Type u) [Field k] (m : ℕ)
    (S : Finset (Fin m)) (s : Fin m) (hs : s ∈ S) :
    affine_chart_inclusion k m S s hs ≫ coordinate_chart_morphism k m S =
      (local_stage_eq_pullback k m S s hs).hom ≫ affine_chart_endomorphism_1 k m S s := by
  have hcomp : (chart_sections_ring_equiv k m S s hs).symm.toRingHom.comp
      (affine_chart_endomorphism k m S s).toRingHom
      = blowup_chart_map (coordinate_stratum_ideal k m S) (coordinate_ideal_generator k m S s hs) :=
    @chart_ring_hom_eq k _ (ULift.{u} (Fin m)) (Classical.decEq _)
      (lifted_coordinate_subset.{u} m S) (ULift.up s) (up_mem_lifted_finset hs)
  have h_loc_16034 : CommRingCat.ofHom (blowup_chart_map (coordinate_stratum_ideal k m S) (coordinate_ideal_generator k m S s hs))
      = CommRingCat.ofHom (affine_chart_endomorphism k m S s).toRingHom ≫
        CommRingCat.ofHom (chart_sections_ring_equiv k m S s hs).symm.toRingHom := by
    rw [← hcomp]
    rfl
  show blowup_chart_morphism (coordinate_stratum_ideal k m S) (coordinate_ideal_generator k m S s hs) ≫
      (SchemeBlowup.ideal_scheme_morphism (coordinate_stratum_ideal k m S) ≫ (affine_coordinate_space k m).inv)
    = (local_stage_eq_pullback k m S s hs).hom ≫ affine_chart_endomorphism_1 k m S s
  rw [← Category.assoc, rees_chart_localization, blowup_chart_algebra_map, h_loc_16034,
    Spec.map_comp, Category.assoc, chart_endomorphism_comp_iso_inv k m S s, ← Category.assoc]
  rfl

theorem coordinate_charts_cover (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) :
    (⨆ i : ↥S, Scheme.Hom.opensRange (affine_chart_inclusion k m S i.1 i.2))
      = (⊤ : (coordinate_blowup k m S).Opens) := by
  refine le_antisymm le_top ?_
  rw [← stratum_basic_opens_cover k (lifted_coordinate_subset.{u} m S)]
  refine iSup_le fun j => ?_
  refine le_iSup_of_le ⟨j.1.down, down_mem_of_mem_lift j.2⟩ ?_
  exact le_rfl

end SchemeGeometry_7

end
