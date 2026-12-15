import Mathlib
import R.EtaleCoordinateChart_M97060
import R.MemSupportComapOfMemSupport_M17658
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry Opposite

noncomputable section

namespace SchemeGeometry_7

theorem coordinate_ideal_sheaf_empty (k : Type u) [Field k] (m : ℕ) :
    coordinate_ideal_sheaf k m (∅ : Finset (Fin m)) = ⊥ := by
  rw [affine_coordinate_span]
  simp only [Finset.coe_empty, Set.image_empty, Ideal.span_empty]
  ext U
  simp [Ideal.map_bot]

theorem coordinate_hyperplane_ideal (k : Type u) [Field k] (m : ℕ) (j : Fin m) :
    coordinate_ideal_sheaf k m {j} =
      Scheme.IdealSheafData.ofIdealTop
        (Ideal.span {AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up j)}) := by
  have h : ((fun i : Fin m => AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up i)) ''
      (({j} : Finset (Fin m)) : Set (Fin m))) =
      {AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up j)} := by
    rw [Finset.coe_singleton, Set.image_singleton]
  rw [affine_coordinate_span, h]

def affine_chart_endomorphism_1 (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) (s : Fin m) :
    coordinate_space k m ⟶ coordinate_space k m :=
  AffineSpace.homOfVector (structure_morphism k m)
    (fun i : ULift.{u} (Fin m) =>
      if i.down ∈ S ∧ i.down ≠ s then
        AffineSpace.coord (Spec (CommRingCat.of k)) i *
          AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up s)
      else AffineSpace.coord (Spec (CommRingCat.of k)) i)

@[simp]
theorem chart_endomorphism_over_base (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) (s : Fin m) :
    affine_chart_endomorphism_1 k m S s ≫ structure_morphism k m = structure_morphism k m := by
  apply AffineSpace.homOfVector_over

@[simp]
theorem chart_pullback_coord (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) (s : Fin m)
    (i : ULift.{u} (Fin m)) :
    (affine_chart_endomorphism_1 k m S s).appTop.hom (AffineSpace.coord (Spec (CommRingCat.of k)) i) =
      if i.down ∈ S ∧ i.down ≠ s then
        AffineSpace.coord (Spec (CommRingCat.of k)) i *
          AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up s)
      else AffineSpace.coord (Spec (CommRingCat.of k)) i := by
  exact AffineSpace.homOfVector_appTop_coord ..

theorem chart_endomorphism_coord (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m))
    (s : Fin m) (j : Fin m) (hj : j ∈ S) (hjs : j ≠ s) :
    (affine_chart_endomorphism_1 k m S s).appTop.hom
        (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up j)) =
      AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up j) *
        AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up s) := by
  have hc : (ULift.up j : ULift.{u} (Fin m)).down ∈ S ∧
      (ULift.up j : ULift.{u} (Fin m)).down ≠ s := ⟨hj, hjs⟩
  rw [chart_pullback_coord k m S s (ULift.up j : ULift.{u} (Fin m)), if_pos hc]

theorem chart_pullback_pivot (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m))
    (s : Fin m) :
    (affine_chart_endomorphism_1 k m S s).appTop.hom
        (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up s)) =
      AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up s) := by
  have hc : ¬ ((ULift.up s : ULift.{u} (Fin m)).down ∈ S ∧
      (ULift.up s : ULift.{u} (Fin m)).down ≠ s) := by
    rintro ⟨-, h⟩
    exact h rfl
  rw [chart_pullback_coord k m S s (ULift.up s : ULift.{u} (Fin m)), if_neg hc]

theorem affine_coord_pullback (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m))
    (s : Fin m) (j : Fin m) (hj : j ∉ S) :
    (affine_chart_endomorphism_1 k m S s).appTop.hom
        (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up j)) =
      AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up j) := by
  have hc : ¬ ((ULift.up j : ULift.{u} (Fin m)).down ∈ S ∧
      (ULift.up j : ULift.{u} (Fin m)).down ≠ s) := fun h => hj h.1
  rw [chart_pullback_coord k m S s (ULift.up j : ULift.{u} (Fin m)), if_neg hc]

theorem comap_coordinate_ideal_mul (k : Type u) [Field k] (m : ℕ)
    (S : Finset (Fin m)) (s : Fin m) (j : Fin m) (hj : j ∈ S) (hjs : j ≠ s) :
    (coordinate_ideal_sheaf k m {j}).comap (affine_chart_endomorphism_1 k m S s) =
      coordinate_ideal_sheaf k m {j} * coordinate_ideal_sheaf k m {s} := by
  rw [coordinate_hyperplane_ideal, coordinate_hyperplane_ideal,
    Scheme.IdealSheafData.comap_of_ideal_top,
    ← Scheme.IdealSheafData.of_ideal_top_mul, Ideal.map_span, Set.image_singleton,
    chart_endomorphism_coord k m S s j hj hjs,
    Ideal.span_singleton_mul_span_singleton]

theorem comap_pivot_ideal (k : Type u) [Field k] (m : ℕ)
    (S : Finset (Fin m)) (s : Fin m) :
    (coordinate_ideal_sheaf k m {s}).comap (affine_chart_endomorphism_1 k m S s) = coordinate_ideal_sheaf k m {s} := by
  rw [coordinate_hyperplane_ideal, Scheme.IdealSheafData.comap_of_ideal_top,
    Ideal.map_span, Set.image_singleton, chart_pullback_pivot k m S s]

theorem comap_external_coordinate_ideal (k : Type u) [Field k] (m : ℕ)
    (S : Finset (Fin m)) (s : Fin m) (j : Fin m) (hj : j ∉ S) :
    (coordinate_ideal_sheaf k m {j}).comap (affine_chart_endomorphism_1 k m S s) = coordinate_ideal_sheaf k m {j} := by
  rw [coordinate_hyperplane_ideal, Scheme.IdealSheafData.comap_of_ideal_top,
    Ideal.map_span, Set.image_singleton, affine_coord_pullback k m S s j hj]

theorem comap_stratum_ideal (k : Type u) [Field k] (m : ℕ)
    (S : Finset (Fin m)) (s : Fin m) (hs : s ∈ S) :
    (coordinate_ideal_sheaf k m S).comap (affine_chart_endomorphism_1 k m S s) = coordinate_ideal_sheaf k m {s} := by
  have key : Ideal.map ((affine_chart_endomorphism_1 k m S s).appTop.hom)
      (Ideal.span
        ((fun i : Fin m => AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up i)) ''
          (S : Set (Fin m)))) =
      Ideal.span {AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up s)} := by
    rw [Ideal.map_span]
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro y ⟨z, ⟨i, hi, rfl⟩, rfl⟩
      have hiS : i ∈ S := Finset.mem_coe.mp hi
      show (affine_chart_endomorphism_1 k m S s).appTop.hom
          (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up i)) ∈
          Ideal.span {AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up s)}
      by_cases h : i = s
      · have h2 : (affine_chart_endomorphism_1 k m S s).appTop.hom
            (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up i)) =
            AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up s) := by
          rw [h]
          exact chart_pullback_pivot k m S s
        rw [h2]
        exact Ideal.mem_span_singleton_self _
      · rw [chart_endomorphism_coord k m S s i hiS h]
        exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      have hmem : (affine_chart_endomorphism_1 k m S s).appTop.hom
          (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up s)) ∈
          ((affine_chart_endomorphism_1 k m S s).appTop.hom ''
            ((fun i : Fin m => AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up i)) ''
              (S : Set (Fin m)))) :=
        Set.mem_image_of_mem _ (Set.mem_image_of_mem _ (Finset.mem_coe.mpr hs))
      rw [chart_pullback_pivot k m S s] at hmem
      exact Ideal.subset_span hmem
  rw [affine_coordinate_span, Scheme.IdealSheafData.comap_of_ideal_top, key,
    coordinate_hyperplane_ideal]

theorem etale_chart_compatibility {X X₁ : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {p₁ : X₁ ⟶ Spec (CommRingCat.of k)}
    {U : X.Opens} {V : X₁.Opens} {m : ℕ} {S : Finset (Fin m)} {s : Fin m}
    (c : EtaleCoordinateChart p U m) (c₁ : EtaleCoordinateChart p₁ V m)
    (g : V.toScheme ⟶ U.toScheme)
    (hg : c₁.map ≫ affine_chart_endomorphism_1 k m S s = g ≫ c.map) (T : Finset (Fin m)) :
    (c.coordinate_stratum_ideal_1 T).comap g =
      ((coordinate_ideal_sheaf k m T).comap (affine_chart_endomorphism_1 k m S s)).comap c₁.map := by
  rw [EtaleCoordinateChart.coordinate_ideal_eq_comap, ← Scheme.IdealSheafData.comap_comp, ← hg,
    Scheme.IdealSheafData.comap_comp]

theorem etale_chart_coordinate_transform {X X₁ : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {p₁ : X₁ ⟶ Spec (CommRingCat.of k)}
    {U : X.Opens} {V : X₁.Opens} {m : ℕ} {S : Finset (Fin m)} {s : Fin m}
    (c : EtaleCoordinateChart p U m) (c₁ : EtaleCoordinateChart p₁ V m)
    (g : V.toScheme ⟶ U.toScheme)
    (hg : c₁.map ≫ affine_chart_endomorphism_1 k m S s = g ≫ c.map)
    (j : Fin m) (hj : j ∈ S) (hjs : j ≠ s) :
    (c.coordinate_stratum_ideal_1 {j}).comap g = c₁.coordinate_stratum_ideal_1 {j} * c₁.coordinate_stratum_ideal_1 {s} := by
  rw [etale_chart_compatibility c c₁ g hg {j},
    comap_coordinate_ideal_mul k m S s j hj hjs,
    Scheme.IdealSheafData.ideal_sheaf_comap_mul]
  rfl

theorem etale_chart_pivot_transform {X X₁ : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {p₁ : X₁ ⟶ Spec (CommRingCat.of k)}
    {U : X.Opens} {V : X₁.Opens} {m : ℕ} {S : Finset (Fin m)} {s : Fin m}
    (c : EtaleCoordinateChart p U m) (c₁ : EtaleCoordinateChart p₁ V m)
    (g : V.toScheme ⟶ U.toScheme)
    (hg : c₁.map ≫ affine_chart_endomorphism_1 k m S s = g ≫ c.map) :
    (c.coordinate_stratum_ideal_1 {s}).comap g = c₁.coordinate_stratum_ideal_1 {s} := by
  rw [etale_chart_compatibility c c₁ g hg {s},
    comap_pivot_ideal k m S s]
  rfl

theorem etale_chart_external_transform {X X₁ : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {p₁ : X₁ ⟶ Spec (CommRingCat.of k)}
    {U : X.Opens} {V : X₁.Opens} {m : ℕ} {S : Finset (Fin m)} {s : Fin m}
    (c : EtaleCoordinateChart p U m) (c₁ : EtaleCoordinateChart p₁ V m)
    (g : V.toScheme ⟶ U.toScheme)
    (hg : c₁.map ≫ affine_chart_endomorphism_1 k m S s = g ≫ c.map)
    (j : Fin m) (hj : j ∉ S) :
    (c.coordinate_stratum_ideal_1 {j}).comap g = c₁.coordinate_stratum_ideal_1 {j} := by
  rw [etale_chart_compatibility c c₁ g hg {j},
    comap_external_coordinate_ideal k m S s j hj]
  rfl

theorem etale_chart_stratum_transform {X X₁ : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {p₁ : X₁ ⟶ Spec (CommRingCat.of k)}
    {U : X.Opens} {V : X₁.Opens} {m : ℕ} {S : Finset (Fin m)} {s : Fin m}
    (c : EtaleCoordinateChart p U m) (c₁ : EtaleCoordinateChart p₁ V m)
    (g : V.toScheme ⟶ U.toScheme)
    (hg : c₁.map ≫ affine_chart_endomorphism_1 k m S s = g ≫ c.map) (hs : s ∈ S) :
    (c.coordinate_stratum_ideal_1 S).comap g = c₁.coordinate_stratum_ideal_1 {s} := by
  rw [etale_chart_compatibility c c₁ g hg S,
    comap_stratum_ideal k m S s hs]
  rfl

end SchemeGeometry_7

end
