import Mathlib
import R.LiftUnique_M92452
import R.SchemeResolutionProperty_M25534
import R.CoordinateEqAppTop_M08729
import R.RelativeDimensionIffLocalCharts_M59985
import R.EtaleCoordinateChart_M97060
import R.SchemeHypothesis_M88821
import R.ProjectionCompStructure_M24582
import R.AnalyticAtMatrixOf_M30912
import R.PlaneInterpolationBound_M40628
import R.KernelFlatBaseChange_M04974
import R.FiniteBlowupSequenceOfRelation_M95276
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry_7

def affine_space_origin (k : Type u) [Field k] (m : ℕ) :
    Spec (CommRingCat.of k) ⟶ affine_space k (ULift.{u, 0} (Fin m)) :=
  AffineSpace.homOfVector (𝟙 (Spec (CommRingCat.of k))) (fun _ => 0)

@[simp]
theorem affine_origin_comp_structure (k : Type u) [Field k] (m : ℕ) :
    affine_space_origin k m ≫ structure_morphism_2 k (ULift.{u, 0} (Fin m)) =
      𝟙 (Spec (CommRingCat.of k)) := by
  unfold affine_space_origin
  simp

@[simp]
theorem origin_structure_assoc (k : Type u) [Field k] (m : ℕ) {Z : Scheme.{u}}
    (g : Spec (CommRingCat.of k) ⟶ Z) :
    affine_space_origin k m ≫ structure_morphism_2 k (ULift.{u, 0} (Fin m)) ≫ g = g := by
  rw [← Category.assoc, affine_origin_comp_structure, Category.id_comp]

theorem coordinate_origin (k : Type u) [Field k] (m : ℕ)
    (i : ULift.{u, 0} (Fin m)) :
    affine_coordinate_section (affine_space_origin k m) i = 0 := by
  simp [coordinate_eq_app_top, affine_space_origin]

@[simp]
theorem origin_app_top_coord (k : Type u) [Field k] (m : ℕ)
    (i : ULift.{u, 0} (Fin m)) :
    (ConcreteCategory.hom (Scheme.Hom.appTop (affine_space_origin k m)))
        (AffineSpace.coord (Spec (CommRingCat.of k)) i) = 0 := by
  simp [affine_space_origin]

theorem eq_origin_of_coordinates_zero (k : Type u) [Field k] (m : ℕ)
    (f : Spec (CommRingCat.of k) ⟶ affine_space k (ULift.{u, 0} (Fin m)))
    (hf : f ≫ structure_morphism_2 k (ULift.{u, 0} (Fin m)) = 𝟙 (Spec (CommRingCat.of k)))
    (h_loc_18213 : ∀ i : ULift.{u, 0} (Fin m), affine_coordinate_section f i = 0) :
    f = affine_space_origin k m := by
  refine AffineSpace.hom_ext ?_ ?_
  · simpa only [affine_space_origin, AffineSpace.homOfVector_over] using hf
  · intro i
    simpa only [affine_space_origin, AffineSpace.homOfVector_appTop_coord, coordinate_eq_app_top]
      using h_loc_18213 i

theorem is_closed_immersion_origin (k : Type u) [Field k] (m : ℕ) :
    IsClosedImmersion (affine_space_origin k m) := by
  have hsurj : Function.Surjective
      (ConcreteCategory.hom (Scheme.Hom.appTop (affine_space_origin k m))) := by
    intro x
    refine ⟨(ConcreteCategory.hom
        (Scheme.Hom.appTop (structure_morphism_2 k (ULift.{u, 0} (Fin m))))) x, ?_⟩
    have h1 : Scheme.Hom.appTop (structure_morphism_2 k (ULift.{u, 0} (Fin m))) ≫
        Scheme.Hom.appTop (affine_space_origin k m) =
        Scheme.Hom.appTop (𝟙 (Spec (CommRingCat.of k))) := by
      rw [← Scheme.Hom.comp_appTop, affine_origin_comp_structure]
    have h2 : (ConcreteCategory.hom (Scheme.Hom.appTop (affine_space_origin k m)))
        ((ConcreteCategory.hom
          (Scheme.Hom.appTop (structure_morphism_2 k (ULift.{u, 0} (Fin m))))) x) =
        (ConcreteCategory.hom
          (Scheme.Hom.appTop (structure_morphism_2 k (ULift.{u, 0} (Fin m))) ≫
            Scheme.Hom.appTop (affine_space_origin k m))) x := by
      simp
    rw [h2, h1]
    simp
  apply IsClosedImmersion.of_surjective_of_isAffine
  exact hsurj

instance closed_immersion_origin (k : Type u) [Field k] (m : ℕ) :
    IsClosedImmersion (affine_space_origin k m) :=
  is_closed_immersion_origin k m

private theorem app_top_id (X : Scheme.{u}) :
    Scheme.Hom.appTop (𝟙 X) = 𝟙 (X.presheaf.obj (Opposite.op ⊤)) := by
  simp [Scheme.Hom.appTop]

private theorem app_top_hom_inv {X Y : Scheme.{u}} (e : X ≅ Y)
    (x : ↑(X.presheaf.obj (Opposite.op ⊤))) :
    CommRingCat.Hom.hom (Scheme.Hom.appTop e.hom)
        (CommRingCat.Hom.hom (Scheme.Hom.appTop e.inv) x) = x := by
  have h : Scheme.Hom.appTop e.inv ≫ Scheme.Hom.appTop e.hom =
      𝟙 (X.presheaf.obj (Opposite.op ⊤)) := by
    rw [← Scheme.Hom.comp_appTop, e.hom_inv_id, app_top_id]
  have h2 := congrArg (fun φ => CommRingCat.Hom.hom φ x) h
  simpa using h2

private theorem nontrivial_sections_spec_field (k : Type u) [Field k] :
    Nontrivial ↑((Spec (CommRingCat.of k)).presheaf.obj (Opposite.op ⊤)) := by
  refine ⟨⟨1, 0, fun h => ?_⟩⟩
  have h3 := congrArg (fun z => CommRingCat.Hom.hom (Scheme.ΓSpecIso (CommRingCat.of k)).hom z) h
  simp only [map_one, map_zero] at h3
  have h4 : (1 : k) = 0 := h3
  exact one_ne_zero h4

private def polynomial_to_affine_sections (k : Type u) [Field k] (m : ℕ) :
    MvPolynomial (ULift.{u, 0} (Fin m)) k →+*
      ↑((affine_space k (ULift.{u, 0} (Fin m))).presheaf.obj (Opposite.op ⊤)) :=
  RingHom.comp
    (CommRingCat.Hom.hom (Scheme.Hom.appTop
      (AffineSpace.SpecIso (ULift.{u, 0} (Fin m)) (CommRingCat.of k)).hom))
    (CommRingCat.Hom.hom (Scheme.ΓSpecIso
      (CommRingCat.of (MvPolynomial (ULift.{u, 0} (Fin m)) k))).inv)

private theorem affine_spec_iso_app_top (k : Type u) [Field k] (m : ℕ)
    (x : MvPolynomial (ULift.{u, 0} (Fin m)) k) :
    polynomial_to_affine_sections k m x =
      CommRingCat.Hom.hom (Scheme.Hom.appTop
        (AffineSpace.SpecIso (ULift.{u, 0} (Fin m)) (CommRingCat.of k)).hom)
        (CommRingCat.Hom.hom (Scheme.ΓSpecIso
          (CommRingCat.of (MvPolynomial (ULift.{u, 0} (Fin m)) k))).inv x) := rfl

private theorem affine_polynomial_map_variable (k : Type u) [Field k] (m : ℕ)
    (i : ULift.{u, 0} (Fin m)) :
    polynomial_to_affine_sections k m (MvPolynomial.X i) =
      AffineSpace.coord (Spec (CommRingCat.of k)) i := by
  have hX : CommRingCat.Hom.hom (Scheme.Hom.appTop
        (AffineSpace.SpecIso (ULift.{u, 0} (Fin m)) (CommRingCat.of k)).inv)
        (AffineSpace.coord (Spec (CommRingCat.of k)) i) =
      CommRingCat.Hom.hom (Scheme.ΓSpecIso
        (CommRingCat.of (MvPolynomial (ULift.{u, 0} (Fin m)) k))).inv (MvPolynomial.X i) := by
    exact AffineSpace.SpecIso_inv_appTop_coord ..
  rw [affine_spec_iso_app_top, ← hX]
  exact app_top_hom_inv _ _

private theorem surjective_polynomial_sections (k : Type u) [Field k] (m : ℕ) :
    Function.Surjective (polynomial_to_affine_sections k m) := by
  intro x
  refine ⟨CommRingCat.Hom.hom (Scheme.ΓSpecIso
      (CommRingCat.of (MvPolynomial (ULift.{u, 0} (Fin m)) k))).hom
      (CommRingCat.Hom.hom (Scheme.Hom.appTop
        (AffineSpace.SpecIso (ULift.{u, 0} (Fin m)) (CommRingCat.of k)).inv) x), ?_⟩
  have hinv : CommRingCat.Hom.hom (Scheme.ΓSpecIso
        (CommRingCat.of (MvPolynomial (ULift.{u, 0} (Fin m)) k))).inv
      (CommRingCat.Hom.hom (Scheme.ΓSpecIso
        (CommRingCat.of (MvPolynomial (ULift.{u, 0} (Fin m)) k))).hom
        (CommRingCat.Hom.hom (Scheme.Hom.appTop
          (AffineSpace.SpecIso (ULift.{u, 0} (Fin m)) (CommRingCat.of k)).inv) x)) =
      CommRingCat.Hom.hom (Scheme.Hom.appTop
        (AffineSpace.SpecIso (ULift.{u, 0} (Fin m)) (CommRingCat.of k)).inv) x := by
    exact CommRingCat.inv_hom_apply ..
  rw [affine_spec_iso_app_top, hinv, app_top_hom_inv]

private theorem sub_constant_mem_span_vars {σ : Type u} {A : Type u} [CommRing A]
    (p : MvPolynomial σ A) :
    p - MvPolynomial.C (MvPolynomial.constantCoeff p) ∈
      Ideal.span (Set.range (MvPolynomial.X : σ → MvPolynomial σ A)) := by
  induction p using MvPolynomial.induction_on
  · rename_i a
    simp only [MvPolynomial.constantCoeff_C, sub_self]
    exact Ideal.zero_mem _
  · rename_i q r hq hr
    have log_height_add_le_of_finrank_le : q + r - MvPolynomial.C (MvPolynomial.constantCoeff (q + r)) =
        (q - MvPolynomial.C (MvPolynomial.constantCoeff q)) +
          (r - MvPolynomial.C (MvPolynomial.constantCoeff r)) := by
      simp only [map_add]
      ring
    rw [log_height_add_le_of_finrank_le]
    exact Ideal.add_mem _ hq hr
  · rename_i q i hq
    have hmul : q * MvPolynomial.X i -
        MvPolynomial.C (MvPolynomial.constantCoeff (q * MvPolynomial.X i)) =
        q * MvPolynomial.X i := by
      simp
    rw [hmul]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)

private theorem ker_eq_span_vars {σ : Type u} {K : Type u} [Field K] {T : Type u}
    [CommRing T] [Nontrivial T] (g : MvPolynomial σ K →+* T)
    (hg : ∀ i, g (MvPolynomial.X i) = 0) :
    RingHom.ker g = Ideal.span (Set.range (MvPolynomial.X : σ → MvPolynomial σ K)) := by
  have hlo_136 : Ideal.span (Set.range (MvPolynomial.X : σ → MvPolynomial σ K)) ≤ RingHom.ker g := by
    rw [Ideal.span_le]
    rintro x ⟨i, rfl⟩
    simpa [RingHom.mem_ker] using hg i
  refine le_antisymm ?_ hlo_136
  intro p hp
  have hsub := sub_constant_mem_span_vars (σ := σ) (A := K) p
  have h1 : g (p - MvPolynomial.C (MvPolynomial.constantCoeff p)) = 0 :=
    RingHom.mem_ker.mp (hlo_136 hsub)
  have hp0 : g p = 0 := RingHom.mem_ker.mp hp
  have h0 : g (MvPolynomial.C (MvPolynomial.constantCoeff p)) = 0 := by
    rw [map_sub, hp0, zero_sub, neg_eq_zero] at h1
    exact h1
  have hc : MvPolynomial.constantCoeff p = 0 := by
    have hinj : Function.Injective (g.comp (MvPolynomial.C : K →+* MvPolynomial σ K)) :=
      RingHom.injective _
    apply hinj
    simpa using h0
  have hpe : p = p - MvPolynomial.C (MvPolynomial.constantCoeff p) := by
    rw [hc, map_zero, sub_zero]
  rw [hpe]
  exact hsub

private theorem ker_eq_span_image {A B C : Type u} [CommRing A] [CommRing B]
    [CommRing C] (ψ : A →+* B) (hsurj : Function.Surjective ψ) (g : B →+* C) (s : Set A)
    (h : RingHom.ker (g.comp ψ) = Ideal.span s) :
    RingHom.ker g = Ideal.span (ψ '' s) := by
  have h1 : Ideal.comap ψ (RingHom.ker g) = Ideal.span s := by
    rw [← h]
    ext x
    simp [RingHom.mem_ker, Ideal.mem_comap]
  have h2 : Ideal.map ψ (Ideal.comap ψ (RingHom.ker g)) = RingHom.ker g :=
    Ideal.map_comap_of_surjective ψ hsurj _
  rw [← h2, h1, Ideal.map_span]

private theorem origin_ker_eq_span_coords (k : Type u) [Field k] (m : ℕ) :
    RingHom.ker (CommRingCat.Hom.hom (Scheme.Hom.appTop (affine_space_origin k m))) =
      Ideal.span (Set.range fun i : Fin m =>
        AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up.{u, 0} i)) := by
  have := nontrivial_sections_spec_field k
  have hcomp : RingHom.ker
      ((CommRingCat.Hom.hom (Scheme.Hom.appTop (affine_space_origin k m))).comp
        (polynomial_to_affine_sections k m)) =
      Ideal.span (Set.range
        (MvPolynomial.X : ULift.{u, 0} (Fin m) → MvPolynomial (ULift.{u, 0} (Fin m)) k)) := by
    refine ker_eq_span_vars _ ?_
    intro i
    rw [RingHom.comp_apply, affine_polynomial_map_variable k m i]
    exact origin_app_top_coord k m i
  have main := ker_eq_span_image (polynomial_to_affine_sections k m)
    (surjective_polynomial_sections k m)
    (CommRingCat.Hom.hom (Scheme.Hom.appTop (affine_space_origin k m))) _ hcomp
  rw [main]
  congr 1
  ext y
  constructor
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨j, rfl⟩ := hp
    exact ⟨j.down, (affine_polynomial_map_variable k m j).symm⟩
  · rintro ⟨i, rfl⟩
    exact ⟨MvPolynomial.X (ULift.up.{u, 0} i), Set.mem_range_self _,
      affine_polynomial_map_variable k m (ULift.up.{u, 0} i)⟩

theorem ker_affine_origin (k : Type u) [Field k] (m : ℕ) :
    Scheme.Hom.ker (affine_space_origin k m) = coordinate_ideal_sheaf k m Finset.univ := by
  have : QuasiCompact (affine_space_origin k m) := inferInstance
  have exists_det_difference_representation : RingHom.ker (CommRingCat.Hom.hom (Scheme.Hom.app (affine_space_origin k m) ⊤)) =
      Ideal.span (Set.range fun i : Fin m =>
        AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up.{u, 0} i)) :=
    origin_ker_eq_span_coords k m
  refine Scheme.IdealSheafData.ext_of_isAffine ?_
  rw [affine_coordinate_span]
  simpa using exists_det_difference_representation

private theorem affine_coordinate_comp {k : Type u} [Field k]
    {Y Z : Scheme.{u}} {n : Type u} (f : Y ⟶ Z) (g : Z ⟶ affine_space k n) (i : n) :
    affine_coordinate_section (f ≫ g) i =
      (ConcreteCategory.hom (Scheme.Hom.appTop f)) (affine_coordinate_section g i) := by
  rw [coordinate_eq_app_top, coordinate_eq_app_top, Scheme.Hom.comp_appTop]
  rfl

@[simp]
theorem inclusion_comp_projection_left (k : Type u) [Field k] (n m : ℕ) :
    sum_left_inclusion k n m ≫ affine_projection_left k n m = 𝟙 (affine_space k (ULift.{u, 0} (Fin n))) := by
  refine AffineSpace.hom_ext ?_ ?_
  · rw [Category.assoc, projection_comp_structure, comp_structure_morphism, Category.id_comp]
  · rintro ⟨a⟩
    have h : affine_coordinate_section (sum_left_inclusion k n m ≫ affine_projection_left k n m) (ULift.up.{u, 0} a) =
        AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up.{u, 0} a) := by
      rw [affine_coordinate_comp, coordinate_eq_app_top (affine_projection_left k n m),
        affine_coord_inl, ← coordinate_eq_app_top, left_inclusion_coordinate_1]
    rw [← coordinate_eq_app_top, h]
    simp

@[simp]
theorem sum_left_inclusion_fst_assoc (k : Type u) [Field k] (n m : ℕ) {Z : Scheme.{u}}
    (g : affine_space k (ULift.{u, 0} (Fin n)) ⟶ Z) :
    sum_left_inclusion k n m ≫ affine_projection_left k n m ≫ g = g := by
  rw [← Category.assoc, inclusion_comp_projection_left, Category.id_comp]

@[simp]
theorem snd_section_comp_projection (k : Type u) [Field k] (n m : ℕ) :
    affine_snd_section k n m ≫ affine_snd_projection k n m = 𝟙 (affine_space k (ULift.{u, 0} (Fin m))) := by
  refine AffineSpace.hom_ext ?_ ?_
  · rw [Category.assoc, sum_projection_over_base, sum_inclusion_over_base, Category.id_comp]
  · rintro ⟨b⟩
    have h : affine_coordinate_section (affine_snd_section k n m ≫ affine_snd_projection k n m) (ULift.up.{u, 0} b) =
        AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up.{u, 0} b) := by
      rw [affine_coordinate_comp, coordinate_eq_app_top (affine_snd_projection k n m),
        sum_projection_right_coord, ← coordinate_eq_app_top, snd_section_coord_inr]
    rw [← coordinate_eq_app_top, h]
    simp

@[simp]
theorem snd_section_projection_assoc (k : Type u) [Field k] (n m : ℕ) {Z : Scheme.{u}}
    (g : affine_space k (ULift.{u, 0} (Fin m)) ⟶ Z) :
    affine_snd_section k n m ≫ affine_snd_projection k n m ≫ g = g := by
  rw [← Category.assoc, snd_section_comp_projection, Category.id_comp]

theorem zero_section_snd (k : Type u) [Field k] (n m : ℕ) :
    sum_left_inclusion k n m ≫ affine_snd_projection k n m =
      structure_morphism_2 k (ULift.{u, 0} (Fin n)) ≫ affine_space_origin k m := by
  refine AffineSpace.hom_ext ?_ ?_
  · rw [Category.assoc, sum_projection_over_base, comp_structure_morphism, Category.assoc,
      affine_origin_comp_structure, Category.comp_id]
  · rintro ⟨b⟩
    have h : affine_coordinate_section (sum_left_inclusion k n m ≫ affine_snd_projection k n m) (ULift.up.{u, 0} b) = 0 := by
      rw [affine_coordinate_comp, coordinate_eq_app_top (affine_snd_projection k n m),
        sum_projection_right_coord, ← coordinate_eq_app_top, left_inclusion_right_coord]
    have h2 : affine_coordinate_section
        (structure_morphism_2 k (ULift.{u, 0} (Fin n)) ≫ affine_space_origin k m)
        (ULift.up.{u, 0} b) = 0 := by
      rw [affine_coordinate_comp, coordinate_origin, map_zero]
    rw [← coordinate_eq_app_top, ← coordinate_eq_app_top, h, h2]

theorem snd_section_fst (k : Type u) [Field k] (n m : ℕ) :
    affine_snd_section k n m ≫ affine_projection_left k n m =
      structure_morphism_2 k (ULift.{u, 0} (Fin m)) ≫ affine_space_origin k n := by
  refine AffineSpace.hom_ext ?_ ?_
  · rw [Category.assoc, projection_comp_structure, sum_inclusion_over_base, Category.assoc,
      affine_origin_comp_structure, Category.comp_id]
  · rintro ⟨a⟩
    have h : affine_coordinate_section (affine_snd_section k n m ≫ affine_projection_left k n m) (ULift.up.{u, 0} a) = 0 := by
      rw [affine_coordinate_comp, coordinate_eq_app_top (affine_projection_left k n m),
        affine_coord_inl, ← coordinate_eq_app_top, snd_section_coord_inl]
    have h2 : affine_coordinate_section (structure_morphism_2 k (ULift.{u, 0} (Fin m)) ≫
        affine_space_origin k n) (ULift.up.{u, 0} a) = 0 := by
      rw [affine_coordinate_comp, coordinate_origin]
      simp
    rw [← coordinate_eq_app_top, ← coordinate_eq_app_top, h, h2]

theorem ker_left_inclusion (eval2_smul_of_is_homogeneous : scheme_hypothesis.{u}) (k : Type u) [Field k] (n m : ℕ) :
    Scheme.Hom.ker (sum_left_inclusion k n m) =
      (Scheme.Hom.ker (affine_space_origin k m)).comap (affine_snd_projection k n m) := by
  have hsmooth : AlgebraicGeometry.Smooth (affine_snd_projection k n m) := smooth_affine_snd_projection eval2_smul_of_is_homogeneous k n m
  have exists_chain_preimage : AlgebraicGeometry.Flat (affine_snd_projection k n m) := inferInstance
  have h_loc_15676 : IsPullback (structure_morphism_2 k (ULift.{u, 0} (Fin n)))
      (sum_left_inclusion k n m ≫ affine_projection_left k n m)
      (affine_space_origin k m ≫ structure_morphism_2 k (ULift.{u, 0} (Fin m)))
      (structure_morphism_2 k (ULift.{u, 0} (Fin n))) := by
    rw [inclusion_comp_projection_left, affine_origin_comp_structure]
    exact IsPullback.id_vert _
  have hsq : IsPullback (structure_morphism_2 k (ULift.{u, 0} (Fin n))) (sum_left_inclusion k n m)
      (affine_space_origin k m) (affine_snd_projection k n m) :=
    IsPullback.of_bot h_loc_15676 (zero_section_snd k n m).symm
      (affine_space_product_is_pullback k n m).flip
  have : QuasiCompact (affine_space_origin k m) := inferInstance
  have : QuasiCompact (sum_left_inclusion k n m) := quasi_compact_of_pullback hsq
  exact kernel_flat_base_change hsq

private theorem is_pullback_snd_section (k : Type u) [Field k] (n m : ℕ) :
    IsPullback (structure_morphism_2 k (ULift.{u, 0} (Fin m))) (affine_snd_section k n m)
      (affine_space_origin k n) (affine_projection_left k n m) := by
  have h0 : IsPullback (𝟙 (affine_space k (ULift.{u, 0} (Fin m))))
      (structure_morphism_2 k (ULift.{u, 0} (Fin m)))
      (structure_morphism_2 k (ULift.{u, 0} (Fin m)))
      (𝟙 (Spec (CommRingCat.of k))) :=
    IsPullback.of_horiz_isIso ⟨by simp⟩
  have s : IsPullback (structure_morphism_2 k (ULift.{u, 0} (Fin m)))
      (affine_snd_section k n m ≫ affine_snd_projection k n m)
      (affine_space_origin k n ≫ structure_morphism_2 k (ULift.{u, 0} (Fin n)))
      (structure_morphism_2 k (ULift.{u, 0} (Fin m))) := by
    rw [snd_section_comp_projection, affine_origin_comp_structure]
    exact h0.flip
  exact IsPullback.of_bot s (snd_section_fst k n m).symm
    (affine_space_product_is_pullback k n m)

theorem ker_snd_section (eval2_smul_of_is_homogeneous : scheme_hypothesis.{u}) (k : Type u) [Field k] (n m : ℕ) :
    Scheme.Hom.ker (affine_snd_section k n m) =
      (Scheme.Hom.ker (affine_space_origin k n)).comap (affine_projection_left k n m) := by
  have hsmooth : AlgebraicGeometry.Smooth (affine_projection_left k n m) := smooth_affine_fst_projection eval2_smul_of_is_homogeneous k n m
  have exists_chain_preimage : AlgebraicGeometry.Flat (affine_projection_left k n m) := inferInstance
  have tangent_size_one_of_height_axioms : AlgebraicGeometry.QuasiCompact (affine_space_origin k n) := inferInstance
  have rat_norm_inv_two_le_one : AlgebraicGeometry.QuasiCompact (affine_snd_section k n m) := inferInstance
  exact kernel_flat_base_change (is_pullback_snd_section k n m)

theorem left_inclusion_codimension (eval2_smul_of_is_homogeneous : scheme_hypothesis.{u}) (k : Type u) [Field k]
    (n m : ℕ) :
    relative_dimension_condition (structure_morphism_2 k (ULift.{u, 0} (Fin n ⊕ Fin m)))
      (sum_left_inclusion k n m) m := by
  have commuting_matrix_polynomial_relation : AlgebraicGeometry.Smooth (affine_snd_projection k n m) := smooth_affine_snd_projection eval2_smul_of_is_homogeneous k n m
  intro x
  refine ⟨⊤, ?_, (⊤ : (affine_space k (ULift.{u, 0} (Fin n ⊕ Fin m))).Opens).ι ≫
      affine_snd_projection k n m, ?_, ?_, ?_⟩
  · trivial
  · infer_instance
  · rw [Category.assoc, sum_projection_over_base]
  · rw [restrict_ideal_sheaf_eq_comap_1, ker_left_inclusion eval2_smul_of_is_homogeneous, ker_affine_origin,
      Scheme.IdealSheafData.comap_comp]

theorem relative_dimension_snd_section (eval2_smul_of_is_homogeneous : scheme_hypothesis.{u}) (k : Type u) [Field k]
    (n m : ℕ) :
    relative_dimension_condition (structure_morphism_2 k (ULift.{u, 0} (Fin n ⊕ Fin m)))
      (affine_snd_section k n m) n := by
  have hsmooth : AlgebraicGeometry.Smooth (affine_projection_left k n m) := smooth_affine_fst_projection eval2_smul_of_is_homogeneous k n m
  intro x
  refine ⟨⊤, by simp, (⊤ : (affine_space k (ULift.{u, 0} (Fin n ⊕ Fin m))).Opens).ι ≫
      affine_projection_left k n m, inferInstance, ?_, ?_⟩
  · rw [Category.assoc, projection_comp_structure]
  · rw [restrict_ideal_sheaf_eq_comap_1, ker_snd_section eval2_smul_of_is_homogeneous k n m, ker_affine_origin k n]
    simp [Scheme.IdealSheafData.comap_comp]

end SchemeGeometry_7

end
