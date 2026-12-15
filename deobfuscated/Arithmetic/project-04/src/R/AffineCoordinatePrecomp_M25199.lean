import Mathlib
import R.LiftUnique_M92452
import R.ExistsCommonNumberField_M94334
import R.IdealSheafImageEqKernel_M61719
import R.CoordinateEqAppTop_M08729
import R.RelativeDimensionIffLocalCharts_M59985
import R.SmoothRestriction_M20984
import R.EtaleCoordinateChart_M97060
import R.SchemeHypothesis_M88821
import R.InclusionCompProjectionLeft_M08767
import R.ProjectionCompStructure_M24582
import R.ReindexCompStructureMorphism_M43004
import R.AnalyticAtMatrixOf_M30912
import R.KernelFlatBaseChange_M04974
import R.IsClosedOfSchemeSubset_M76036
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemeGeometry_7

private theorem exists_iso_subscheme_of_ker_1 {Z X : Scheme.{u}} (i : Z ⟶ X)
    [IsClosedImmersion i] (I : X.IdealSheafData) (hI : Scheme.Hom.ker i = I) :
    ∃ e : Z ≅ I.subscheme, e.hom ≫ I.subschemeι = i := by
  subst hI
  exact ⟨asIso i.toImage, i.toImage_imageι⟩

theorem exists_pullback_of_ker_comap {Z X Z' X' : Scheme.{u}} (i : Z ⟶ X)
    [IsClosedImmersion i] (i' : Z' ⟶ X') [IsClosedImmersion i'] (g : X' ⟶ X)
    (h : Scheme.Hom.ker i' = (Scheme.Hom.ker i).comap g) :
    ∃ c : Z' ⟶ Z, IsPullback c i' i g := by
  obtain ⟨e, he⟩ := exists_iso_subscheme_of_ker_1 i (Scheme.Hom.ker i) rfl
  obtain ⟨e', lie_bracket_eq_zero_of_ne⟩ := exists_iso_subscheme_of_ker_1 i' ((Scheme.Hom.ker i).comap g) h
  have h1 : IsPullback e'.hom i' ((Scheme.Hom.ker i).comap g).subschemeι (𝟙 X') :=
    IsPullback.of_horiz_isIso ⟨by rw [lie_bracket_eq_zero_of_ne, Category.comp_id]⟩
  have h2 := subscheme_comap_pullback (Scheme.Hom.ker i) g
  have h3 : IsPullback e.inv (Scheme.Hom.ker i).subschemeι i (𝟙 X) :=
    IsPullback.of_horiz_isIso ⟨by rw [Category.comp_id, Iso.inv_comp_eq]; exact he.symm⟩
  refine ⟨(e'.hom ≫ comap_subscheme_morphism_1 (Scheme.Hom.ker i) g) ≫ e.inv, ?_⟩
  have h4 := (h1.paste_horiz h2).paste_horiz h3
  rwa [Category.id_comp, Category.comp_id] at h4

abbrev affine_cylinder_open (k : Type u) [Field k] (M p : ℕ)
    (U : (affine_space k (ULift.{u, 0} (Fin M))).Opens) :
    (affine_space k (ULift.{u, 0} (Fin M ⊕ Fin p))).Opens :=
  (Opens.map (affine_projection_left k M p).base).obj U

theorem left_inclusion_range_subset (k : Type u) [Field k] (M p : ℕ)
    (U : (affine_space k (ULift.{u, 0} (Fin M))).Opens) :
    Set.range ⇑(U.ι ≫ sum_left_inclusion k M p) ⊆ Set.range ⇑(affine_cylinder_open k M p U).ι := by
  have hcomp : (U.ι ≫ sum_left_inclusion k M p) ≫ affine_projection_left k M p = U.ι := by
    rw [Category.assoc, inclusion_comp_projection_left, Category.comp_id]
  rw [Set.range_subset_iff]
  intro x
  have hx : (affine_projection_left k M p) ((U.ι ≫ sum_left_inclusion k M p) x) = U.ι x :=
    congrArg (fun f : (U : Scheme.{u}) ⟶ affine_space k (ULift.{u, 0} (Fin M)) => ⇑f x) hcomp
  have hmem : (U.ι ≫ sum_left_inclusion k M p) x ∈ affine_cylinder_open k M p U := by
    show (affine_projection_left k M p) ((U.ι ≫ sum_left_inclusion k M p) x) ∈ U
    rw [hx]
    exact x.2
  exact ⟨⟨(U.ι ≫ sum_left_inclusion k M p) x, hmem⟩, rfl⟩

private theorem exists_restricted_projection_section (k : Type u) [Field k] (M p : ℕ)
    (U : (affine_space k (ULift.{u, 0} (Fin M))).Opens) :
    ∃ z, z ≫ (affine_cylinder_open k M p U).ι = U.ι ≫ sum_left_inclusion k M p ∧
      z ≫ (affine_projection_left k M p ∣_ U) = 𝟙 _ := by
  have hfac : IsOpenImmersion.lift (affine_cylinder_open k M p U).ι (U.ι ≫ sum_left_inclusion k M p)
        (left_inclusion_range_subset k M p U) ≫ (affine_projection_left k M p ⁻¹ᵁ U).ι =
      U.ι ≫ sum_left_inclusion k M p :=
    IsOpenImmersion.lift_fac (affine_cylinder_open k M p U).ι (U.ι ≫ sum_left_inclusion k M p)
      (left_inclusion_range_subset k M p U)
  refine ⟨IsOpenImmersion.lift (affine_cylinder_open k M p U).ι (U.ι ≫ sum_left_inclusion k M p)
      (left_inclusion_range_subset k M p U), hfac, ?_⟩
  rw [← cancel_mono (U.ι), Category.assoc, Category.id_comp, morphismRestrict_ι,
    ← Category.assoc, hfac, Category.assoc, inclusion_comp_projection_left, Category.comp_id]

def affine_open_coordinate_data (k : Type u) [Field k] (M p : ℕ)
    (U : (affine_space k (ULift.{u, 0} (Fin M))).Opens) :=
  (exists_restricted_projection_section k M p U).choose

@[simp]
theorem sum_left_open_comp_inclusion (k : Type u) [Field k] (M p : ℕ)
    (U : (affine_space k (ULift.{u, 0} (Fin M))).Opens) :
    affine_open_coordinate_data k M p U ≫ (affine_cylinder_open k M p U).ι = U.ι ≫ sum_left_inclusion k M p :=
  (exists_restricted_projection_section k M p U).choose_spec.1

@[simp]
theorem sum_left_open_comp (k : Type u) [Field k] (M p : ℕ)
    (U : (affine_space k (ULift.{u, 0} (Fin M))).Opens) {Z : Scheme.{u}}
    (g : affine_space k (ULift.{u, 0} (Fin M ⊕ Fin p)) ⟶ Z) :
    affine_open_coordinate_data k M p U ≫ (affine_cylinder_open k M p U).ι ≫ g = U.ι ≫ sum_left_inclusion k M p ≫ g := by
  rw [← Category.assoc, sum_left_open_comp_inclusion, Category.assoc]

@[simp]
theorem restricted_projection_section_comp (k : Type u) [Field k] (M p : ℕ)
    (U : (affine_space k (ULift.{u, 0} (Fin M))).Opens) :
    affine_open_coordinate_data k M p U ≫ (affine_projection_left k M p ∣_ U) = 𝟙 _ :=
  (exists_restricted_projection_section k M p U).choose_spec.2

@[simp]
theorem restricted_section_projection_assoc (k : Type u) [Field k] (M p : ℕ)
    (U : (affine_space k (ULift.{u, 0} (Fin M))).Opens) {Z : Scheme.{u}}
    (g : (U : Scheme.{u}) ⟶ Z) :
    affine_open_coordinate_data k M p U ≫ (affine_projection_left k M p ∣_ U) ≫ g = g := by
  rw [← Category.assoc, restricted_projection_section_comp, Category.id_comp]

theorem affine_sum_structure_comp (k : Type u) [Field k] (M p c : ℕ)
    (U : (affine_space k (ULift.{u, 0} (Fin M))).Opens)
    (q : ↑U ⟶ affine_space k (ULift.{u, 0} (Fin c)))
    (hq : q ≫ structure_morphism_2 k (ULift.{u, 0} (Fin c)) =
      U.ι ≫ structure_morphism_2 k (ULift.{u, 0} (Fin M))) :
    IsPullback (affine_open_coordinate_data k M p U) q (affine_chart_morphism_2 k M p c U q) (sum_left_inclusion k c p) := by
  have hcomm : affine_open_coordinate_data k M p U ≫ affine_chart_morphism_2 k M p c U q = q ≫ sum_left_inclusion k c p := by
    refine (affine_space_product_is_pullback k c p).hom_ext ?_ ?_
    · rw [Category.assoc, ← affine_morphism_over_base k M p c U q hq]
      simp
    · rw [Category.assoc, affine_extension_snd, sum_left_open_comp,
        zero_section_snd, Category.assoc, zero_section_snd,
        ← Category.assoc, ← Category.assoc, hq]
  have hs : IsPullback (affine_open_coordinate_data k M p U ≫ (affine_projection_left k M p ∣_ U)) q q
      (sum_left_inclusion k c p ≫ affine_projection_left k c p) := by
    rw [restricted_projection_section_comp, inclusion_comp_projection_left]
    exact IsPullback.of_horiz_isIso ⟨by simp⟩
  exact IsPullback.of_right hs hcomm (affine_space_open_projection k M p c U q hq).flip

private theorem affine_coordinate_precomp {k : Type u} [Field k] {T Y : Scheme.{u}}
    {n : Type u} (a : T ⟶ Y) (g : Y ⟶ affine_space k n) (i : n) :
    affine_coordinate_section (a ≫ g) i = a.appTop (affine_coordinate_section g i) := rfl

theorem projection_inclusion_of_right_zero (k : Type u) [Field k] (M p : ℕ) {T : Scheme.{u}}
    (a : T ⟶ affine_space k (ULift.{u, 0} (Fin M ⊕ Fin p)))
    (ha : ∀ j : Fin p, affine_coordinate_section a ⟨Sum.inr j⟩ = 0) :
    a ≫ affine_projection_left k M p ≫ sum_left_inclusion k M p = a := by
  have over_object : (a ≫ affine_projection_left k M p ≫ sum_left_inclusion k M p) ≫
      structure_morphism_2 k (ULift.{u, 0} (Fin M ⊕ Fin p)) =
      a ≫ structure_morphism_2 k (ULift.{u, 0} (Fin M ⊕ Fin p)) := by
    simp only [Category.assoc, comp_structure_morphism, projection_comp_structure]
  have h_loc_18213 : ∀ i : ULift.{u, 0} (Fin M ⊕ Fin p),
      affine_coordinate_section (a ≫ affine_projection_left k M p ≫ sum_left_inclusion k M p) i = affine_coordinate_section a i := by
    rintro ⟨i | j⟩
    · rw [affine_coordinate_precomp, affine_coordinate_precomp,
        left_inclusion_coordinate_1, affine_coord_inl, coordinate_eq_app_top]
    · rw [affine_coordinate_precomp, affine_coordinate_precomp,
        left_inclusion_right_coord, ha j]
      simp
  exact AffineSpace.hom_ext over_object h_loc_18213

def ulift_fin_sum_equiv (c p : ℕ) : ULift.{u, 0} (Fin c ⊕ Fin p) ≃ ULift.{u, 0} (Fin (c + p)) :=
  Equiv.ulift.trans (finSumFinEquiv.trans Equiv.ulift.symm)

theorem ulift_fin_sum_inl (c p : ℕ) (i : Fin c) :
    ulift_fin_sum_equiv.{u} c p ⟨Sum.inl i⟩ = ⟨Fin.castAdd p i⟩ :=
  rfl

theorem ulift_fin_sum_inr (c p : ℕ) (j : Fin p) :
    ulift_fin_sum_equiv.{u} c p ⟨Sum.inr j⟩ = ⟨Fin.natAdd c j⟩ :=
  rfl

private theorem reindex_iso_coord (k : Type u) [Field k] {n m : Type u}
    (e : n ≃ m) (i : m) :
    affine_coordinate_section (affine_space_reindex_iso e (Spec (CommRingCat.of k))).hom i =
      AffineSpace.coord (Spec (CommRingCat.of k)) (e.symm i) := by
  simp [affine_coordinate_section]

theorem reindex_sum_origin (k : Type u) [Field k] (c p : ℕ) :
    affine_space_origin k c ≫ sum_left_inclusion k c p ≫
        (affine_space_reindex_iso (ulift_fin_sum_equiv.{u} c p) (Spec (CommRingCat.of k))).hom =
      affine_space_origin k (c + p) := by
  refine eq_origin_of_coordinates_zero k (c + p) _ ?_ ?_
  · simp
  · intro i
    obtain ⟨j, rfl⟩ : ∃ j, i = ulift_fin_sum_equiv.{u} c p j :=
      ⟨(ulift_fin_sum_equiv.{u} c p).symm i, ((ulift_fin_sum_equiv.{u} c p).apply_symm_apply i).symm⟩
    have h1 : affine_coordinate_section (sum_left_inclusion k c p ≫
        (affine_space_reindex_iso (ulift_fin_sum_equiv.{u} c p) (Spec (CommRingCat.of k))).hom)
          (ulift_fin_sum_equiv.{u} c p j) = affine_coordinate_section (sum_left_inclusion k c p) j := by
      rw [affine_coordinate_precomp, reindex_iso_coord,
        Equiv.symm_apply_apply, coordinate_eq_app_top]
    rw [affine_coordinate_precomp, h1]
    obtain ⟨a | b⟩ := j
    · rw [left_inclusion_coordinate_1]
      exact origin_app_top_coord k c (ULift.up a)
    · rw [left_inclusion_right_coord]
      simp

theorem affine_sum_reindex_eq (k : Type u) [Field k] (c p : ℕ) :
    Scheme.Hom.ker (affine_space_origin k c ≫ sum_left_inclusion k c p) =
      (coordinate_ideal_sheaf k (c + p) Finset.univ).comap
        (affine_space_reindex_iso (ulift_fin_sum_equiv.{u} c p) (Spec (CommRingCat.of k))).hom := by
  have hsq : IsPullback (𝟙 (Spec (CommRingCat.of k)))
      (affine_space_origin k c ≫ sum_left_inclusion k c p) (affine_space_origin k (c + p))
      (affine_space_reindex_iso (ulift_fin_sum_equiv.{u} c p) (Spec (CommRingCat.of k))).hom :=
    IsPullback.of_horiz_isIso
      ⟨by
        rw [Category.id_comp, Category.assoc,
          reindex_sum_origin k c p]⟩
  have h1 := kernel_flat_base_change hsq
  rw [ker_affine_origin] at h1
  exact h1

namespace relative_dimension_condition

private theorem ker_pullback_eq_comap {Z X X' W : Scheme.{u}}
    (i : Z ⟶ X) [IsClosedImmersion i] (g : X' ⟶ X) (j : W ⟶ X') (a : W ⟶ Z)
    (H : IsPullback a j i g) :
    Scheme.Hom.ker j = (Scheme.Hom.ker i).comap g := by
  rw [← H.flip.isoPullback_hom_fst, Scheme.Hom.ker_comp_of_isIso,
    Scheme.IdealSheafData.ker_fst_of_isClosedImmersion]

theorem affine_relative_dimension (eval2_smul_of_is_homogeneous : scheme_hypothesis.{u}) (k : Type u) [Field k] {M c : ℕ} {A : Scheme.{u}}
    (ρ : A ⟶ affine_space k (ULift.{u, 0} (Fin M))) [IsClosedImmersion ρ] (p : ℕ)
    (h : relative_dimension_condition (structure_morphism_2 k (ULift.{u, 0} (Fin M))) ρ c) :
    relative_dimension_condition (structure_morphism_2 k (ULift.{u, 0} (Fin M ⊕ Fin p)))
      (ρ ≫ sum_left_inclusion k M p) (c + p) := by
  intro x
  obtain ⟨U, hxU, q, h_arg_9740, h_arg_11516, exists_det_difference_representation⟩ := h x
  have : AlgebraicGeometry.Smooth q := h_arg_9740
  have h_loc_19213 : (Scheme.Hom.ker ρ).comap U.ι = (coordinate_ideal_sheaf k c Finset.univ).comap q := exists_det_difference_representation
  have hs : IsPullback (affine_open_coordinate_data k M p U ≫ (affine_projection_left k M p ∣_ U)) U.ι U.ι
      (sum_left_inclusion k M p ≫ affine_projection_left k M p) := by
    rw [restricted_projection_section_comp, inclusion_comp_projection_left]
    exact IsPullback.of_horiz_isIso ⟨by rw [Category.id_comp, Category.comp_id]⟩
  have hA : IsPullback (affine_open_coordinate_data k M p U) U.ι (affine_cylinder_open k M p U).ι (sum_left_inclusion k M p) :=
    IsPullback.of_right hs (sum_left_open_comp_inclusion k M p U)
      (isPullback_morphismRestrict (affine_projection_left k M p) U)
  obtain ⟨a₀, hB⟩ := exists_pullback_of_ker_comap ρ
    ((Scheme.Hom.ker ρ).comap U.ι).subschemeι U.ι (Scheme.IdealSheafData.ker_subschemeι ..)
  have polynomial_condition_6 := hB.flip.paste_horiz hA
  have submodule_independence : Scheme.Hom.ker ((Scheme.Hom.ker ρ).comap U.ι).subschemeι =
      (Scheme.Hom.ker (affine_space_origin k c)).comap q := by
    rw [Scheme.IdealSheafData.ker_subschemeι, ker_affine_origin]
    exact h_loc_19213
  obtain ⟨c₁, hC⟩ := exists_pullback_of_ker_comap (affine_space_origin k c)
    ((Scheme.Hom.ker ρ).comap U.ι).subschemeι q submodule_independence
  have polynomial_compatibility_6 := hC.flip.paste_horiz (affine_sum_structure_comp k M p c U q h_arg_11516)
  have h_loc_9633 : IsPullback (𝟙 (affine_cylinder_open k M p U).toScheme) (affine_chart_morphism_2 k M p c U q)
      (affine_chart_morphism_2 k M p c U q ≫
        (affine_space_reindex_iso (ulift_fin_sum_equiv.{u} c p) (Spec (CommRingCat.of k))).hom)
      (affine_space_reindex_iso (ulift_fin_sum_equiv.{u} c p) (Spec (CommRingCat.of k))).hom :=
    IsPullback.of_horiz_isIso ⟨by rw [Category.id_comp]⟩
  have h_loc_7330 : (affine_space_origin k c ≫ sum_left_inclusion k c p) ≫
      (affine_space_reindex_iso (ulift_fin_sum_equiv.{u} c p) (Spec (CommRingCat.of k))).hom =
      affine_space_origin k (c + p) := by
    rw [Category.assoc, reindex_sum_origin]
  have h_le_7011 := polynomial_compatibility_6.paste_horiz h_loc_9633
  rw [Category.comp_id, h_loc_7330] at h_le_7011
  refine ⟨affine_cylinder_open k M p U, ?_, affine_chart_morphism_2 k M p c U q ≫
      (affine_space_reindex_iso (ulift_fin_sum_equiv.{u} c p) (Spec (CommRingCat.of k))).hom, ?_, ?_, ?_⟩
  · show (affine_projection_left k M p) ((ρ ≫ sum_left_inclusion k M p) x) ∈ U
    have hx1 : (affine_projection_left k M p) ((ρ ≫ sum_left_inclusion k M p) x) = ρ x :=
      congrArg (fun f : A ⟶ affine_space k (ULift.{u, 0} (Fin M)) => ⇑f x)
        (show (ρ ≫ sum_left_inclusion k M p) ≫ affine_projection_left k M p = ρ by
          rw [Category.assoc, inclusion_comp_projection_left, Category.comp_id])
    rw [hx1]
    exact hxU
  · have : AlgebraicGeometry.Smooth (affine_chart_morphism_2 k M p c U q) :=
      smooth_affine_chart_over_base eval2_smul_of_is_homogeneous k M p c U q h_arg_11516
    infer_instance
  · rw [Category.assoc, reindex_comp_structure_morphism, affine_projection_over_base]
  · show (Scheme.Hom.ker (ρ ≫ sum_left_inclusion k M p)).comap (affine_cylinder_open k M p U).ι =
      (coordinate_ideal_sheaf k (c + p) Finset.univ).comap (affine_chart_morphism_2 k M p c U q ≫
        (affine_space_reindex_iso (ulift_fin_sum_equiv.{u} c p) (Spec (CommRingCat.of k))).hom)
    rw [← ker_pullback_eq_comap (ρ ≫ sum_left_inclusion k M p)
        (affine_cylinder_open k M p U).ι _ _ polynomial_condition_6.flip,
      ker_pullback_eq_comap (affine_space_origin k (c + p))
        (affine_chart_morphism_2 k M p c U q ≫
          (affine_space_reindex_iso (ulift_fin_sum_equiv.{u} c p) (Spec (CommRingCat.of k))).hom) _ _ h_le_7011.flip,
      ker_affine_origin]

theorem relative_dimension_reindex (eval2_smul_of_is_homogeneous : scheme_hypothesis.{u}) (k : Type u) [Field k] {M c : ℕ} {A : Scheme.{u}}
    (ρ : A ⟶ affine_space k (ULift.{u, 0} (Fin M))) [IsClosedImmersion ρ] (p : ℕ)
    (h : relative_dimension_condition (structure_morphism_2 k (ULift.{u, 0} (Fin M))) ρ c) :
    relative_dimension_condition (structure_morphism_2 k (ULift.{u, 0} (Fin (M + p))))
      (ρ ≫ sum_left_inclusion k M p ≫
        (affine_space_reindex_iso (ulift_fin_sum_equiv.{u} M p) (Spec (CommRingCat.of k))).hom) (c + p) := by
  have h1 := affine_relative_dimension eval2_smul_of_is_homogeneous k ρ p h
  have h2 := h1.relative_dimension_comp_iso
    (affine_space_reindex_iso (ulift_fin_sum_equiv.{u} M p) (Spec (CommRingCat.of k)))
    (structure_morphism_2 k (ULift.{u, 0} (Fin (M + p))))
    (reindex_comp_structure_morphism k (ulift_fin_sum_equiv.{u} M p))
  rwa [Category.assoc] at h2

end relative_dimension_condition

end SchemeGeometry_7

end
