import Mathlib
import R.LiftUnique_M92452
import R.IdealSheafImageEqKernel_M61719
import R.CoordinateEqAppTop_M08729
import R.SchemeHypothesis_M88821
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemeGeometry_7

def affine_space_pair {n₁ n₂ n : Type u} (e : n₁ ⊕ n₂ ≃ n) (S : Scheme.{u}) {X : Scheme.{u}}
    (f : X ⟶ AffineSpace n₁ S) (g : X ⟶ AffineSpace n₂ S) :
    X ⟶ AffineSpace n S :=
  AffineSpace.homOfVector (f ≫ AffineSpace n₁ S ↘ S)
    (fun i =>
      Sum.elim (fun a => f.appTop (AffineSpace.coord S a))
        (fun b => g.appTop (AffineSpace.coord S b)) (e.symm i))

@[simp]
theorem affine_pair_coord_inl {n₁ n₂ n : Type u} (e : n₁ ⊕ n₂ ≃ n) (S : Scheme.{u})
    {X : Scheme.{u}} (f : X ⟶ AffineSpace n₁ S) (g : X ⟶ AffineSpace n₂ S) (a : n₁) :
    (affine_space_pair e S f g).appTop (AffineSpace.coord S (e (Sum.inl a))) =
      f.appTop (AffineSpace.coord S a) := by
  simp [affine_space_pair]

@[simp]
theorem affine_pair_coord_inr {n₁ n₂ n : Type u} (e : n₁ ⊕ n₂ ≃ n) (S : Scheme.{u})
    {X : Scheme.{u}} (f : X ⟶ AffineSpace n₁ S) (g : X ⟶ AffineSpace n₂ S) (b : n₂) :
    (affine_space_pair e S f g).appTop (AffineSpace.coord S (e (Sum.inr b))) =
      g.appTop (AffineSpace.coord S b) := by
  simp [affine_space_pair]

theorem affine_pair_structure {n₁ n₂ n : Type u} (e : n₁ ⊕ n₂ ≃ n) (S : Scheme.{u})
    {X : Scheme.{u}} (f : X ⟶ AffineSpace n₁ S) (g : X ⟶ AffineSpace n₂ S) :
    affine_space_pair e S f g ≫ AffineSpace n S ↘ S = f ≫ AffineSpace n₁ S ↘ S := by
  simp [affine_space_pair]

private theorem affine_pair_reindex_left {n₁ n₂ n : Type u} (e : n₁ ⊕ n₂ ≃ n) (S : Scheme.{u})
    {X : Scheme.{u}} (f : X ⟶ AffineSpace n₁ S) (g : X ⟶ AffineSpace n₂ S) :
    affine_space_pair e S f g ≫ AffineSpace.reindex (S := S) (fun a : n₁ => e (Sum.inl a)) = f := by
  refine AffineSpace.hom_ext ?_ (fun a => ?_)
  · simp [affine_space_pair]
  · rw [AlgebraicGeometry.Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
    simp

private theorem affine_pair_reindex_right {n₁ n₂ n : Type u} (e : n₁ ⊕ n₂ ≃ n) (S : Scheme.{u})
    {X : Scheme.{u}} (f : X ⟶ AffineSpace n₁ S) (g : X ⟶ AffineSpace n₂ S)
    (hfg : f ≫ (AffineSpace n₁ S ↘ S) = g ≫ (AffineSpace n₂ S ↘ S)) :
    affine_space_pair e S f g ≫ AffineSpace.reindex (S := S) (fun b : n₂ => e (Sum.inr b)) = g := by
  refine AffineSpace.hom_ext ?_ (fun b => ?_)
  · simpa [affine_space_pair] using hfg
  · rw [AlgebraicGeometry.Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
    simp

private theorem affine_space_sum_ext {n₁ n₂ n : Type u} (e : n₁ ⊕ n₂ ≃ n) (S : Scheme.{u})
    {X : Scheme.{u}} (f : X ⟶ AffineSpace n₁ S) (g : X ⟶ AffineSpace n₂ S)
    (m : X ⟶ AffineSpace n S)
    (h₁ : m ≫ AffineSpace.reindex (S := S) (fun a : n₁ => e (Sum.inl a)) = f)
    (h₂ : m ≫ AffineSpace.reindex (S := S) (fun b : n₂ => e (Sum.inr b)) = g) :
    m = affine_space_pair e S f g := by
  refine AffineSpace.hom_ext ?_ (fun i => ?_)
  · have h : (m ≫ AffineSpace.reindex (S := S) (fun a : n₁ => e (Sum.inl a))) ≫
        (AffineSpace n₁ S ↘ S) = f ≫ (AffineSpace n₁ S ↘ S) := by rw [h₁]
    simpa [affine_space_pair] using h
  · obtain ⟨j, rfl⟩ : ∃ j, e j = i := ⟨e.symm i, e.apply_symm_apply i⟩
    obtain (a | b) := j
    · have h : (m ≫ AffineSpace.reindex (S := S) (fun a : n₁ => e (Sum.inl a))).appTop
          (AffineSpace.coord S a) = f.appTop (AffineSpace.coord S a) := by rw [h₁]
      rw [AlgebraicGeometry.Scheme.Hom.comp_appTop, CommRingCat.comp_apply] at h
      simpa using h
    · have h : (m ≫ AffineSpace.reindex (S := S) (fun b : n₂ => e (Sum.inr b))).appTop
          (AffineSpace.coord S b) = g.appTop (AffineSpace.coord S b) := by rw [h₂]
      rw [AlgebraicGeometry.Scheme.Hom.comp_appTop, CommRingCat.comp_apply] at h
      simpa using h

theorem affine_reindex_pullback {n₁ n₂ n : Type u} (e : n₁ ⊕ n₂ ≃ n) (S : Scheme.{u}) :
    IsPullback
      (AffineSpace.reindex (S := S) (fun a : n₁ => e (Sum.inl a)))
      (AffineSpace.reindex (S := S) (fun b : n₂ => e (Sum.inr b)))
      (AffineSpace n₁ S ↘ S) (AffineSpace n₂ S ↘ S) := by
  have hcomm : CommSq
      (AffineSpace.reindex (S := S) (fun a : n₁ => e (Sum.inl a)))
      (AffineSpace.reindex (S := S) (fun b : n₂ => e (Sum.inr b)))
      (AffineSpace n₁ S ↘ S) (AffineSpace n₂ S ↘ S) := ⟨by simp⟩
  have h_exists_120 : Limits.pullback.fst (AffineSpace n₁ S ↘ S) (AffineSpace n₂ S ↘ S) ≫
      (AffineSpace n₁ S ↘ S) =
      Limits.pullback.snd (AffineSpace n₁ S ↘ S) (AffineSpace n₂ S ↘ S) ≫
      (AffineSpace n₂ S ↘ S) := Limits.pullback.condition
  have hA : affine_space_pair e S
      (Limits.pullback.fst (AffineSpace n₁ S ↘ S) (AffineSpace n₂ S ↘ S))
      (Limits.pullback.snd (AffineSpace n₁ S ↘ S) (AffineSpace n₂ S ↘ S)) ≫
      AffineSpace.reindex (S := S) (fun a : n₁ => e (Sum.inl a)) =
      Limits.pullback.fst (AffineSpace n₁ S ↘ S) (AffineSpace n₂ S ↘ S) :=
    affine_pair_reindex_left e S _ _
  have hB : affine_space_pair e S
      (Limits.pullback.fst (AffineSpace n₁ S ↘ S) (AffineSpace n₂ S ↘ S))
      (Limits.pullback.snd (AffineSpace n₁ S ↘ S) (AffineSpace n₂ S ↘ S)) ≫
      AffineSpace.reindex (S := S) (fun b : n₂ => e (Sum.inr b)) =
      Limits.pullback.snd (AffineSpace n₁ S ↘ S) (AffineSpace n₂ S ↘ S) :=
    affine_pair_reindex_right e S _ _ h_exists_120
  have local_valuation_transfer_of_variable_family : (𝟙 (AffineSpace n S)) = affine_space_pair e S
      (AffineSpace.reindex (S := S) (fun a : n₁ => e (Sum.inl a)))
      (AffineSpace.reindex (S := S) (fun b : n₂ => e (Sum.inr b))) :=
    affine_space_sum_ext e S _ _ _ (Category.id_comp _) (Category.id_comp _)
  refine IsPullback.of_iso_pullback hcomm
    { hom := Limits.pullback.lift _ _ hcomm.w
      inv := affine_space_pair e S
        (Limits.pullback.fst (AffineSpace n₁ S ↘ S) (AffineSpace n₂ S ↘ S))
        (Limits.pullback.snd (AffineSpace n₁ S ↘ S) (AffineSpace n₂ S ↘ S))
      hom_inv_id := ?_
      inv_hom_id := ?_ }
    (Limits.pullback.lift_fst _ _ _) (Limits.pullback.lift_snd _ _ _)
  · rw [local_valuation_transfer_of_variable_family]
    refine affine_space_sum_ext e S _ _ _ ?_ ?_
    · rw [Category.assoc, hA]
      exact Limits.pullback.lift_fst _ _ _
    · rw [Category.assoc, hB]
      exact Limits.pullback.lift_snd _ _ _
  · refine Limits.pullback.hom_ext ?_ ?_
    · rw [Category.assoc, Limits.pullback.lift_fst, Category.id_comp]
      exact hA
    · rw [Category.assoc, Limits.pullback.lift_snd, Category.id_comp]
      exact hB

theorem is_pullback_affine_sum (n₁ n₂ : Type u) (S : Scheme.{u}) :
    IsPullback
      (AffineSpace.reindex (S := S) (Sum.inl : n₁ → n₁ ⊕ n₂))
      (AffineSpace.reindex (S := S) (Sum.inr : n₂ → n₁ ⊕ n₂))
      (AffineSpace n₁ S ↘ S) (AffineSpace n₂ S ↘ S) := by
  have h := affine_reindex_pullback (Equiv.refl (n₁ ⊕ n₂)) S
  exact h

def sum_ulift_equiv (n m : ℕ) :
    (ULift.{u} (Fin n) ⊕ ULift.{u} (Fin m)) ≃ ULift.{u} (Fin n ⊕ Fin m) where
  toFun := Sum.elim (fun a => ULift.up (Sum.inl a.down)) (fun b => ULift.up (Sum.inr b.down))
  invFun := fun i =>
    Sum.elim (fun a => Sum.inl (ULift.up a)) (fun b => Sum.inr (ULift.up b)) i.down
  left_inv := by rintro (⟨a⟩ | ⟨b⟩) <;> rfl
  right_inv := by rintro ⟨a | b⟩ <;> rfl

@[simp]
theorem sum_ulift_inl (n m : ℕ) (a : Fin n) :
    sum_ulift_equiv.{u} n m (Sum.inl (ULift.up a)) = ULift.up (Sum.inl a) := rfl

@[simp]
theorem sum_ulift_inr (n m : ℕ) (b : Fin m) :
    sum_ulift_equiv.{u} n m (Sum.inr (ULift.up b)) = ULift.up (Sum.inr b) := rfl

@[simp]
theorem sum_ulift_symm_inl (n m : ℕ) (a : Fin n) :
    (sum_ulift_equiv.{u} n m).symm (ULift.up (Sum.inl a)) = Sum.inl (ULift.up a) := rfl

@[simp]
theorem sum_ulift_symm_inr (n m : ℕ) (b : Fin m) :
    (sum_ulift_equiv.{u} n m).symm (ULift.up (Sum.inr b)) = Sum.inr (ULift.up b) := rfl

def affine_snd_projection (k : Type u) [Field k] (n m : ℕ) :
    affine_space k (ULift.{u} (Fin n ⊕ Fin m)) ⟶ affine_space k (ULift.{u} (Fin m)) :=
  AffineSpace.reindex (S := Spec (CommRingCat.of k))
    (fun j : ULift.{u} (Fin m) => (ULift.up (Sum.inr j.down) : ULift.{u} (Fin n ⊕ Fin m)))

def affine_projection_left (k : Type u) [Field k] (n m : ℕ) :
    affine_space k (ULift.{u} (Fin n ⊕ Fin m)) ⟶ affine_space k (ULift.{u} (Fin n)) :=
  AffineSpace.reindex (S := Spec (CommRingCat.of k))
    (fun j : ULift.{u} (Fin n) => (ULift.up (Sum.inl j.down) : ULift.{u} (Fin n ⊕ Fin m)))

@[simp]
theorem sum_projection_over_base (k : Type u) [Field k] (n m : ℕ) :
    affine_snd_projection k n m ≫ structure_morphism_2 k (ULift.{u} (Fin m)) =
      structure_morphism_2 k (ULift.{u} (Fin n ⊕ Fin m)) := by
  simp [affine_snd_projection]

@[simp]
theorem sum_projection_right_coord (k : Type u) [Field k] (n m : ℕ) (j : Fin m) :
    (affine_snd_projection k n m).appTop
        (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up j)) =
      AffineSpace.coord (Spec (CommRingCat.of k))
        (ULift.up (Sum.inr j) : ULift.{u} (Fin n ⊕ Fin m)) := by
  simp [affine_snd_projection]

@[simp]
theorem projection_comp_structure (k : Type u) [Field k] (n m : ℕ) :
    affine_projection_left k n m ≫ structure_morphism_2 k (ULift.{u} (Fin n)) =
      structure_morphism_2 k (ULift.{u} (Fin n ⊕ Fin m)) := by
  simp [affine_projection_left]

@[simp]
theorem affine_coord_inl (k : Type u) [Field k] (n m : ℕ) (j : Fin n) :
    (affine_projection_left k n m).appTop
        (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up j)) =
      AffineSpace.coord (Spec (CommRingCat.of k))
        (ULift.up (Sum.inl j) : ULift.{u} (Fin n ⊕ Fin m)) := by
  simp [affine_projection_left]

theorem affine_space_product_is_pullback (k : Type u) [Field k] (n m : ℕ) :
    IsPullback (affine_projection_left k n m) (affine_snd_projection k n m)
      (structure_morphism_2 k (ULift.{u} (Fin n)))
      (structure_morphism_2 k (ULift.{u} (Fin m))) :=
  affine_reindex_pullback (sum_ulift_equiv.{u} n m) (Spec (CommRingCat.of k))

theorem smooth_affine_snd_projection (hs : scheme_hypothesis.{u}) (k : Type u) [Field k] (n m : ℕ) :
    AlgebraicGeometry.Smooth (affine_snd_projection k n m) :=
  MorphismProperty.of_isPullback (P := @AlgebraicGeometry.Smooth)
    (affine_space_product_is_pullback k n m) (hs k n)

theorem smooth_affine_fst_projection (hs : scheme_hypothesis.{u}) (k : Type u) [Field k] (n m : ℕ) :
    AlgebraicGeometry.Smooth (affine_projection_left k n m) := by
  have eval2_smul_of_is_homogeneous : AlgebraicGeometry.Smooth (structure_morphism_2 k (ULift.{u} (Fin m))) := hs k m
  have hpb : IsPullback (affine_projection_left k n m) (affine_snd_projection k n m)
      (structure_morphism_2 k (ULift.{u} (Fin n)))
      (structure_morphism_2 k (ULift.{u} (Fin m))) :=
    affine_reindex_pullback (sum_ulift_equiv.{u} n m) (Spec (CommRingCat.of k))
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback hpb.flip eval2_smul_of_is_homogeneous

theorem smooth_affine_sum (hs : scheme_hypothesis.{u}) (k : Type u) [Field k]
    (n m : ℕ) :
    AlgebraicGeometry.Smooth (structure_morphism_2 k (ULift.{u} (Fin n ⊕ Fin m))) := by
  have hn : AlgebraicGeometry.Smooth (structure_morphism_2 k (ULift.{u} (Fin n))) := hs k n
  have hm : AlgebraicGeometry.Smooth (structure_morphism_2 k (ULift.{u} (Fin m))) := hs k m
  have hbc : MorphismProperty.IsStableUnderBaseChange
      (@AlgebraicGeometry.Smooth : MorphismProperty Scheme.{u}) := inferInstance
  have hfst : AlgebraicGeometry.Smooth (affine_projection_left k n m) :=
    hbc.of_isPullback (affine_space_product_is_pullback k n m).flip hm
  have hcomp : AlgebraicGeometry.Smooth
      (affine_projection_left k n m ≫ structure_morphism_2 k (ULift.{u} (Fin n))) :=
    MorphismProperty.comp_mem (@AlgebraicGeometry.Smooth : MorphismProperty Scheme.{u})
      _ _ hfst hn
  rwa [projection_comp_structure] at hcomp

def affine_chart_morphism_2 (k : Type u) [Field k] (n m c : ℕ)
    (U : (affine_space k (ULift.{u} (Fin n))).Opens)
    (φ : U.toScheme ⟶ affine_space k (ULift.{u} (Fin c))) :
    (affine_projection_left k n m ⁻¹ᵁ U).toScheme ⟶ affine_space k (ULift.{u} (Fin c ⊕ Fin m)) :=
  AffineSpace.homOfVector
    ((affine_projection_left k n m ⁻¹ᵁ U).ι ≫ structure_morphism_2 k (ULift.{u} (Fin n ⊕ Fin m)))
    (fun i =>
      Sum.elim
        (fun a : Fin c =>
          (AlgebraicGeometry.morphismRestrict (affine_projection_left k n m) U ≫ φ).appTop
            (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up a)))
        (fun b : Fin m =>
          ((affine_projection_left k n m ⁻¹ᵁ U).ι).appTop
            (AffineSpace.coord (Spec (CommRingCat.of k))
              (ULift.up (Sum.inr b) : ULift.{u} (Fin n ⊕ Fin m))))
        i.down)

theorem affine_projection_over_base (k : Type u) [Field k] (n m c : ℕ)
    (U : (affine_space k (ULift.{u} (Fin n))).Opens)
    (φ : U.toScheme ⟶ affine_space k (ULift.{u} (Fin c))) :
    affine_chart_morphism_2 k n m c U φ ≫ structure_morphism_2 k (ULift.{u} (Fin c ⊕ Fin m)) =
      (affine_projection_left k n m ⁻¹ᵁ U).ι ≫ structure_morphism_2 k (ULift.{u} (Fin n ⊕ Fin m)) := by
  simp [affine_chart_morphism_2]

theorem affine_extension_snd (k : Type u) [Field k] (n m c : ℕ)
    (U : (affine_space k (ULift.{u} (Fin n))).Opens)
    (φ : U.toScheme ⟶ affine_space k (ULift.{u} (Fin c))) :
    affine_chart_morphism_2 k n m c U φ ≫ affine_snd_projection k c m =
      (affine_projection_left k n m ⁻¹ᵁ U).ι ≫ affine_snd_projection k n m := by
  refine AffineSpace.hom_ext ?_ ?_
  · rw [Category.assoc, sum_projection_over_base, Category.assoc, sum_projection_over_base, affine_projection_over_base]
  · rintro ⟨j⟩
    simp only [AlgebraicGeometry.Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
    rw [sum_projection_right_coord, sum_projection_right_coord]
    simp [affine_chart_morphism_2]

theorem affine_morphism_over_base (k : Type u) [Field k] (n m c : ℕ)
    (U : (affine_space k (ULift.{u} (Fin n))).Opens)
    (φ : U.toScheme ⟶ affine_space k (ULift.{u} (Fin c)))
    (hφ : φ ≫ structure_morphism_2 k (ULift.{u} (Fin c)) =
      U.ι ≫ structure_morphism_2 k (ULift.{u} (Fin n))) :
    AlgebraicGeometry.morphismRestrict (affine_projection_left k n m) U ≫ φ =
      affine_chart_morphism_2 k n m c U φ ≫ affine_projection_left k c m := by
  refine AffineSpace.hom_ext ?_ ?_
  · have h1 : (AlgebraicGeometry.morphismRestrict (affine_projection_left k n m) U ≫ φ) ≫
        structure_morphism_2 k (ULift.{u} (Fin c)) =
        (affine_projection_left k n m ⁻¹ᵁ U).ι ≫ structure_morphism_2 k (ULift.{u} (Fin n ⊕ Fin m)) := by
      rw [Category.assoc, hφ, morphismRestrict_ι_assoc, projection_comp_structure]
    have h2 : (affine_chart_morphism_2 k n m c U φ ≫ affine_projection_left k c m) ≫
        structure_morphism_2 k (ULift.{u} (Fin c)) =
        (affine_projection_left k n m ⁻¹ᵁ U).ι ≫ structure_morphism_2 k (ULift.{u} (Fin n ⊕ Fin m)) := by
      rw [Category.assoc, projection_comp_structure, affine_projection_over_base]
    exact h1.trans h2.symm
  · rintro ⟨j⟩
    have h : (affine_chart_morphism_2 k n m c U φ ≫ affine_projection_left k c m).appTop
        (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up j)) =
        (AlgebraicGeometry.morphismRestrict (affine_projection_left k n m) U ≫ φ).appTop
        (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up j)) := by
      rw [AlgebraicGeometry.Scheme.Hom.comp_appTop, CommRingCat.comp_apply, affine_coord_inl]
      simp [affine_chart_morphism_2]
    exact h.symm

theorem affine_space_open_projection (k : Type u) [Field k] (n m c : ℕ)
    (U : (affine_space k (ULift.{u} (Fin n))).Opens)
    (φ : U.toScheme ⟶ affine_space k (ULift.{u} (Fin c)))
    (hφ : φ ≫ structure_morphism_2 k (ULift.{u} (Fin c)) =
      U.ι ≫ structure_morphism_2 k (ULift.{u} (Fin n))) :
    IsPullback (affine_chart_morphism_2 k n m c U φ)
      (AlgebraicGeometry.morphismRestrict (affine_projection_left k n m) U)
      (affine_projection_left k c m) φ := by
  have h_le_7972 : IsPullback (AlgebraicGeometry.morphismRestrict (affine_projection_left k n m) U)
      (affine_projection_left k n m ⁻¹ᵁ U).ι U.ι (affine_projection_left k n m) :=
    AlgebraicGeometry.isPullback_morphismRestrict (affine_projection_left k n m) U
  have h_loc_6437 := h_le_7972.paste_vert (affine_space_product_is_pullback k n m)
  have h_loc_12503 : IsPullback (AlgebraicGeometry.morphismRestrict (affine_projection_left k n m) U)
      (affine_chart_morphism_2 k n m c U φ ≫ affine_snd_projection k c m)
      (φ ≫ structure_morphism_2 k (ULift.{u} (Fin c)))
      (structure_morphism_2 k (ULift.{u} (Fin m))) := by
    rw [affine_extension_snd, hφ]
    exact h_loc_6437
  exact (h_loc_12503.of_bot (affine_morphism_over_base k n m c U φ hφ)
    (affine_space_product_is_pullback k c m)).flip

theorem smooth_affine_chart_over_base (_hs : scheme_hypothesis.{u}) (k : Type u) [Field k] (n m c : ℕ)
    (U : (affine_space k (ULift.{u} (Fin n))).Opens)
    (φ : U.toScheme ⟶ affine_space k (ULift.{u} (Fin c)))
    [AlgebraicGeometry.Smooth φ]
    (hφ : φ ≫ structure_morphism_2 k (ULift.{u} (Fin c)) =
      U.ι ≫ structure_morphism_2 k (ULift.{u} (Fin n))) :
    AlgebraicGeometry.Smooth (affine_chart_morphism_2 k n m c U φ) := by
  have hsmooth : AlgebraicGeometry.Smooth φ := ‹AlgebraicGeometry.Smooth φ›
  exact MorphismProperty.of_isPullback (P := @AlgebraicGeometry.Smooth)
    (affine_space_open_projection k n m c U φ hφ).flip hsmooth

end SchemeGeometry_7

end
