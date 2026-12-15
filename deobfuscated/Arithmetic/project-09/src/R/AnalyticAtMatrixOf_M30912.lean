import Mathlib
import R.LiftUnique_M92452
import R.SchemeResolutionProperty_M25534
import R.IdealSheafImageEqKernel_M61719
import R.CoordinateEqAppTop_M08729
import R.EtaleCoordinateChart_M97060
import R.IdealSheavesNilOfSmooth_M93428
import R.SchemeHypothesis_M88821
import R.AffineTargetData_M21731
import R.SchemeResolutionAux_M39239
import R.PlaneInterpolationBound_M40628
import R.BlowupSequencePullbackCompatibility_M16510
import R.HomCongruenceOfTraceNondegenerate_M31313
import R.FiniteBlowupSequenceOfRelation_M95276
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry_7

theorem admissible_center_of_support_ne_univ {X : Scheme.{u}} [IrreducibleSpace ↥X]
    (I : X.IdealSheafData) (h : (↑I.support : Set ↥X) ≠ Set.univ) :
    is_admissible_center I := by
  intro T hT hsub
  have huniv : IsIrreducible (Set.univ : Set ↥X) := IrreducibleSpace.isIrreducible_univ ↥X
  have hle : (Set.univ : Set ↥X) ⊆ T := hT.2 huniv (Set.subset_univ T)
  exact h (Set.univ_subset_iff.mp (hle.trans hsub))

private theorem closed_immersion_injective {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsClosedImmersion f] : Function.Injective ⇑f.base :=
  (Scheme.Hom.isClosedEmbedding f).injective

private theorem closed_immersion_range_closed {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsClosedImmersion f] : IsClosed (Set.range ⇑f.base) :=
  (Scheme.Hom.isClosedEmbedding f).isClosed_range

private theorem support_ker_closed_immersion_1 {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsClosedImmersion f] :
    ((Scheme.Hom.ker f).support : Set ↥Y) = Set.range ⇑f.base := by
  have nonvanishing_on_closed_ball_of_frequently := (closed_immersion_range_closed f).closure_eq
  simp [Scheme.Hom.support_ker, nonvanishing_on_closed_ball_of_frequently]

theorem admissible_center_comp_closed {Y A A' : Scheme.{u}} (j : Y ⟶ A) (i : A ⟶ A')
    [IsClosedImmersion j] [IsClosedImmersion i] [IrreducibleSpace ↥A']
    (h : is_admissible_center (Scheme.Hom.ker j)) :
    is_admissible_center (Scheme.Hom.ker (j ≫ i)) := by
  refine admissible_center_of_support_ne_univ _ ?_
  rw [support_ker_closed_immersion_1 (j ≫ i)]
  intro hrange
  have hsurj : ∀ z : ↥A', ∃ y : ↥Y, (j ≫ i).base y = z := by
    intro z
    have hz : z ∈ Set.range ⇑(j ≫ i).base := by
      rw [hrange]
      exact Set.mem_univ z
    exact Set.mem_range.mp hz
  obtain ⟨a'⟩ : Nonempty ↥A' := inferInstance
  obtain ⟨y, -⟩ := hsurj a'
  have h_loc_5007 : ∀ b : ↥A, ∃ y' : ↥Y, j.base y' = b := by
    intro b
    obtain ⟨y', hy'⟩ := hsurj (i.base b)
    refine ⟨y', closed_immersion_injective i ?_⟩
    simpa using hy'
  refine h (irreducibleComponent (j.base y))
    (irreducibleComponent_mem_irreducibleComponents _) ?_
  rw [support_ker_closed_immersion_1 j]
  intro b _
  exact Set.mem_range.mpr (h_loc_5007 b)

private theorem app_top_comp_apply {X Y Z : Scheme.{u}} (a : X ⟶ Y) (b : Y ⟶ Z)
    (x : ↑(Z.presheaf.obj (Opposite.op ⊤))) :
    (ConcreteCategory.hom (Scheme.Hom.appTop (a ≫ b))) x
      = (ConcreteCategory.hom (Scheme.Hom.appTop a))
          ((ConcreteCategory.hom (Scheme.Hom.appTop b)) x) := by
  have h : Scheme.Hom.appTop (a ≫ b) = Scheme.Hom.appTop b ≫ Scheme.Hom.appTop a := by
    simp
  rw [h]
  rfl

theorem affine_morphism_of_local_coordinates {R : CommRingCat.{u}} {N M : Type u}
    (f : AffineSpace N (Spec R) ⟶ AffineSpace M (Spec R))
    (over_object : f ≫ (AffineSpace M (Spec R) ↘ Spec R) = (AffineSpace N (Spec R) ↘ Spec R))
    (h_loc_18213 : ∀ i : N, ∃ s : ↑((AffineSpace M (Spec R)).presheaf.obj (Opposite.op ⊤)),
      (ConcreteCategory.hom (Scheme.Hom.appTop f)) s = AffineSpace.coord (Spec R) i) :
    IsClosedImmersion f := by
  choose s hs using h_loc_18213
  have h_loc_9186 : ∀ i : N,
      (ConcreteCategory.hom (Scheme.Hom.appTop
        (AffineSpace.homOfVector (AffineSpace M (Spec R) ↘ Spec R) s)))
        (AffineSpace.coord (Spec R) i) = s i := by
    intro i
    simp [AffineSpace.homOfVector_appTop_coord]
  have key : f ≫ AffineSpace.homOfVector (AffineSpace M (Spec R) ↘ Spec R) s
      = 𝟙 (AffineSpace N (Spec R)) := by
    apply AffineSpace.hom_ext
    · simp [over_object]
    · intro i
      rw [app_top_comp_apply, h_loc_9186 i, hs i]
      simp
  have hsurj : Function.Surjective (ConcreteCategory.hom (Scheme.Hom.appTop f)) := by
    intro x
    refine ⟨(ConcreteCategory.hom (Scheme.Hom.appTop
      (AffineSpace.homOfVector (AffineSpace M (Spec R) ↘ Spec R) s))) x, ?_⟩
    have h : (ConcreteCategory.hom (Scheme.Hom.appTop
          (f ≫ AffineSpace.homOfVector (AffineSpace M (Spec R) ↘ Spec R) s))) x
        = (ConcreteCategory.hom (Scheme.Hom.appTop (𝟙 (AffineSpace N (Spec R))))) x := by
      rw [key]
    rw [app_top_comp_apply] at h
    simpa using h
  exact IsClosedImmersion.of_surjective_of_isAffine f hsurj

def sum_left_inclusion (k : Type u) [Field k] (n m : ℕ) :
    affine_space k (ULift.{u, 0} (Fin n)) ⟶ affine_space k (ULift.{u, 0} (Fin n ⊕ Fin m)) :=
  AffineSpace.homOfVector (structure_morphism_2 k (ULift.{u, 0} (Fin n)))
    (left_affine_coordinates n m (𝟙 (affine_space k (ULift.{u, 0} (Fin n)))))

def affine_snd_section (k : Type u) [Field k] (n m : ℕ) :
    affine_space k (ULift.{u, 0} (Fin m)) ⟶ affine_space k (ULift.{u, 0} (Fin n ⊕ Fin m)) :=
  AffineSpace.homOfVector (structure_morphism_2 k (ULift.{u, 0} (Fin m)))
    (right_affine_coordinates n m (𝟙 (affine_space k (ULift.{u, 0} (Fin m)))))

@[simp]
theorem comp_structure_morphism (k : Type u) [Field k] (n m : ℕ) :
    sum_left_inclusion k n m ≫ structure_morphism_2 k (ULift.{u, 0} (Fin n ⊕ Fin m)) =
      structure_morphism_2 k (ULift.{u, 0} (Fin n)) := by
  simp [sum_left_inclusion]

@[simp]
theorem sum_inclusion_over_base (k : Type u) [Field k] (n m : ℕ) :
    affine_snd_section k n m ≫ structure_morphism_2 k (ULift.{u, 0} (Fin n ⊕ Fin m)) =
      structure_morphism_2 k (ULift.{u, 0} (Fin m)) := by
  simp [affine_snd_section]

private theorem coordinate_section_id {k : Type u} [Field k] {N : Type u} (j : N) :
    affine_coordinate_section (𝟙 (affine_space k N)) j
      = AffineSpace.coord (Spec (CommRingCat.of k)) j := by
  simp

theorem left_inclusion_coordinate (k : Type u) [Field k] (n m : ℕ)
    (i : ULift.{u, 0} (Fin n ⊕ Fin m)) :
    affine_coordinate_section (sum_left_inclusion k n m) i =
      Sum.elim (fun a : Fin n =>
          AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up.{u, 0} a))
        (fun _ : Fin m => 0) i.down := by
  have h : affine_coordinate_section (sum_left_inclusion k n m) i
      = left_affine_coordinates n m (𝟙 (affine_space k (ULift.{u, 0} (Fin n)))) i := by
    simp only [coordinate_eq_app_top, sum_left_inclusion, AffineSpace.homOfVector_appTop_coord]
  rw [h]
  obtain ⟨j⟩ := i
  cases j with
  | inl a =>
      show affine_coordinate_section (𝟙 (affine_space k (ULift.{u, 0} (Fin n)))) (ULift.up.{u, 0} a)
          = AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up.{u, 0} a)
      exact coordinate_section_id _
  | inr _ => rfl

theorem left_inclusion_coordinate_1 (k : Type u) [Field k] (n m : ℕ) (a : Fin n) :
    affine_coordinate_section (sum_left_inclusion k n m) (ULift.up.{u, 0} (Sum.inl a)) =
      AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up.{u, 0} a) :=
  left_inclusion_coordinate k n m (ULift.up.{u, 0} (Sum.inl a))

theorem left_inclusion_right_coord (k : Type u) [Field k] (n m : ℕ) (b : Fin m) :
    affine_coordinate_section (sum_left_inclusion k n m) (ULift.up.{u, 0} (Sum.inr b)) = 0 :=
  left_inclusion_coordinate k n m (ULift.up.{u, 0} (Sum.inr b))

theorem second_section_coordinate (k : Type u) [Field k] (n m : ℕ)
    (i : ULift.{u, 0} (Fin n ⊕ Fin m)) :
    affine_coordinate_section (affine_snd_section k n m) i =
      Sum.elim (fun _ : Fin n => 0)
        (fun b : Fin m =>
          AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up.{u, 0} b)) i.down := by
  have h : affine_coordinate_section (affine_snd_section k n m) i
      = right_affine_coordinates n m (𝟙 (affine_space k (ULift.{u, 0} (Fin m)))) i := by
    simp only [coordinate_eq_app_top, affine_snd_section, AffineSpace.homOfVector_appTop_coord]
  rw [h]
  obtain ⟨j⟩ := i
  cases j with
  | inl _ => rfl
  | inr b =>
      show affine_coordinate_section (𝟙 (affine_space k (ULift.{u, 0} (Fin m)))) (ULift.up.{u, 0} b)
          = AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up.{u, 0} b)
      exact coordinate_section_id _

theorem snd_section_coord_inl (k : Type u) [Field k] (n m : ℕ) (a : Fin n) :
    affine_coordinate_section (affine_snd_section k n m) (ULift.up.{u, 0} (Sum.inl a)) = 0 :=
  second_section_coordinate k n m (ULift.up.{u, 0} (Sum.inl a))

theorem snd_section_coord_inr (k : Type u) [Field k] (n m : ℕ) (b : Fin m) :
    affine_coordinate_section (affine_snd_section k n m) (ULift.up.{u, 0} (Sum.inr b)) =
      AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up.{u, 0} b) :=
  second_section_coordinate k n m (ULift.up.{u, 0} (Sum.inr b))

theorem left_inclusion_closed_immersion (k : Type u) [Field k] (n m : ℕ) :
    IsClosedImmersion (sum_left_inclusion k n m) := by
  refine affine_morphism_of_local_coordinates (sum_left_inclusion k n m)
    (comp_structure_morphism k n m) ?_
  rintro ⟨a⟩
  refine ⟨AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up.{u, 0} (Sum.inl a)), ?_⟩
  have h : affine_coordinate_section (sum_left_inclusion k n m) (ULift.up.{u, 0} (Sum.inl a))
      = AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up.{u, 0} a) :=
    left_inclusion_coordinate_1 k n m a
  exact h

theorem second_section_closed_immersion (k : Type u) [Field k] (n m : ℕ) :
    IsClosedImmersion (affine_snd_section k n m) := by
  refine affine_morphism_of_local_coordinates (R := CommRingCat.of k)
    (N := ULift.{u, 0} (Fin m)) (M := ULift.{u, 0} (Fin n ⊕ Fin m))
    (affine_snd_section k n m) (sum_inclusion_over_base k n m) ?_
  intro i
  refine ⟨AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up.{u, 0} (Sum.inr i.down)), ?_⟩
  exact second_section_coordinate k n m (ULift.up.{u, 0} (Sum.inr i.down))

instance closed_immersion_sum_left (k : Type u) [Field k] (n m : ℕ) :
    IsClosedImmersion (sum_left_inclusion k n m) :=
  left_inclusion_closed_immersion k n m

instance closed_immersion_snd_section (k : Type u) [Field k] (n m : ℕ) :
    IsClosedImmersion (affine_snd_section k n m) :=
  second_section_closed_immersion k n m

theorem comp_sum_left_inclusion {k : Type u} [Field k] {Y : Scheme.{u}} (n m : ℕ)
    (q : Y ⟶ Spec (CommRingCat.of k)) (f : Y ⟶ affine_space k (ULift.{u, 0} (Fin n)))
    (hf : f ≫ structure_morphism_2 k (ULift.{u, 0} (Fin n)) = q) :
    f ≫ sum_left_inclusion k n m = AffineSpace.homOfVector q (left_affine_coordinates n m f) := by
  apply AffineSpace.hom_ext
  · simp [hf]
  · intro i
    obtain ⟨j⟩ := i
    rw [app_top_comp_apply, AffineSpace.homOfVector_appTop_coord, ← coordinate_eq_app_top,
      left_inclusion_coordinate]
    cases j with
    | inl _ => rfl
    | inr _ => exact map_zero _

theorem comp_affine_snd_section {k : Type u} [Field k] {Y : Scheme.{u}} (n m : ℕ)
    (q : Y ⟶ Spec (CommRingCat.of k)) (f : Y ⟶ affine_space k (ULift.{u, 0} (Fin m)))
    (hf : f ≫ structure_morphism_2 k (ULift.{u, 0} (Fin m)) = q) :
    f ≫ affine_snd_section k n m = AffineSpace.homOfVector q (right_affine_coordinates n m f) := by
  apply AffineSpace.hom_ext
  · simp [hf]
  · rintro ⟨j⟩
    rw [app_top_comp_apply, AffineSpace.homOfVector_appTop_coord]
    cases j with
    | inl a =>
        have h := snd_section_coord_inl k n m a
        rw [coordinate_eq_app_top] at h
        rw [h, map_zero, sum_coordinate_inl]
    | inr b =>
        have h := snd_section_coord_inr k n m b
        rw [coordinate_eq_app_top] at h
        rw [h, sum_coordinate_inr, coordinate_eq_app_top]

theorem scheme_data_compatible.analytic_at_matrix_of {X : Scheme.{u}} (s : BlowupSequence_1 X) :
    scheme_data_compatible (𝟙 X) s s := by
  refine ⟨rfl, fun i _ => 𝟙 (s.extend_by_product i), by simp, fun i _ => ?_, fun i _ => ?_⟩
  · exact IsPullback.of_id_fst
  · simp

theorem compatible_of_nontrivial_centers {X : Scheme.{u}} (s t : BlowupSequence_1 X)
    (h : compatible_blowup_sequences (𝟙 X) s t) (hc : ∀ i : ℕ, i < t.length → t.center i ≠ ⊤) :
    s.isomorphic_blowup_sequences t := by
  have : AlgebraicGeometry.Surjective (𝟙 X) := inferInstance
  exact scheme_data_compatible.plane_interpolation_bound (h.scheme_data_compatible_of_proper_centers hc)
    (scheme_data_compatible.analytic_at_matrix_of t)

private theorem smooth_affine_space_1 (eval2_smul_of_is_homogeneous : scheme_hypothesis.{u}) (k : Type u)
    [Field k] (n : ℕ) :
    AlgebraicGeometry.Smooth (structure_morphism_2 k (ULift.{u, 0} (Fin n))) :=
  eval2_smul_of_is_homogeneous k n

private theorem empty_boundary_affine_space (eval2_smul_of_is_homogeneous : scheme_hypothesis.{u}) (k : Type u)
    [Field k] (n : ℕ) :
    ideal_sheaves_over_field (structure_morphism_2 k (ULift.{u, 0} (Fin n))) [] := by
  have : AlgebraicGeometry.Smooth (structure_morphism_2 k (ULift.{u, 0} (Fin n))) := eval2_smul_of_is_homogeneous k n
  exact ideal_sheaves_nil_of_smooth_1 (structure_morphism_2 k (ULift.{u, 0} (Fin n)))

def AffineTargetData.admissible_embedding_data (eval2_smul_of_is_homogeneous : scheme_hypothesis.{u}) {k : Type u} [Field k] [CharZero k]
    {Y : Scheme.{u}} {p : Y ⟶ Spec (CommRingCat.of k)} (n : ℕ)
    (e : Y ⟶ affine_space k (ULift.{u, 0} (Fin n))) [IsClosedImmersion e]
    (exists_det_difference_representation : is_admissible_center (Scheme.Hom.ker e))
    (hcomp : e ≫ structure_morphism_2 k (ULift.{u, 0} (Fin n)) = p) :
    AffineTargetData k Y p where
  base_scheme := affine_space k (ULift.{u, 0} (Fin n))
  structure_morphism_1 := structure_morphism_2 k (ULift.{u, 0} (Fin n))
  emb := e
  is_affine := by unfold affine_space; infer_instance
  smooth_morphism := smooth_affine_space_1 eval2_smul_of_is_homogeneous k n
  locally_of_finite_type := by unfold structure_morphism_2; infer_instance
  quasi_compact_1 := by unfold structure_morphism_2; infer_instance
  is_closed_immersion_1 := inferInstance
  scheme_witness_spec := exists_det_difference_representation
  comp_eq := hcomp
  chosen_scheme_property := empty_boundary_affine_space eval2_smul_of_is_homogeneous k n

@[simp]
theorem AffineTargetData.admissible_center_of_embedding (eval2_smul_of_is_homogeneous : scheme_hypothesis.{u}) {k : Type u} [Field k]
    [CharZero k] {Y : Scheme.{u}} {p : Y ⟶ Spec (CommRingCat.of k)} (n : ℕ)
    (e : Y ⟶ affine_space k (ULift.{u, 0} (Fin n))) [IsClosedImmersion e]
    (exists_det_difference_representation : is_admissible_center (Scheme.Hom.ker e))
    (hcomp : e ≫ structure_morphism_2 k (ULift.{u, 0} (Fin n)) = p) :
    (AffineTargetData.admissible_embedding_data eval2_smul_of_is_homogeneous n e exists_det_difference_representation hcomp).base_scheme =
      affine_space k (ULift.{u, 0} (Fin n)) :=
  rfl

end SchemeGeometry_7

end
