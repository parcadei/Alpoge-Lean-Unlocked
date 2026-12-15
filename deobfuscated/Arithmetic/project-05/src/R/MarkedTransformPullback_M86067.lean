import Mathlib
import R.EtaleCoordinateChart_M97060

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemeGeometry_7

private theorem generalizing_of_flat {X Y : Scheme.{u}} (f : X ⟶ Y) [AlgebraicGeometry.Flat f] :
    GeneralizingMap (fun x : ↥X => f x) :=
  AlgebraicGeometry.Flat.generalizingMap f

theorem closure_image_irreducible_component
    {X Y : Scheme.{u}} (f : X ⟶ Y) (hf : GeneralizingMap (fun x : ↥X => f x))
    {C : Set ↥X} (hC : C ∈ irreducibleComponents ↥X) :
    closure ((fun x : ↥X => f x) '' C) ∈ irreducibleComponents ↥Y := by
  have hcont : Continuous (fun x : ↥X => f x) := f.continuous
  have h_loc_18062 : IsIrreducible C := hC.1
  have h_le_3171 : ∀ ⦃b : Set ↥X⦄, IsIrreducible b → C ≤ b → b ≤ C := hC.2
  have h_subset_110 : closure C = C :=
    subset_antisymm (h_le_3171 h_loc_18062.closure subset_closure) subset_closure
  have h_loc_16356 : IsClosed C := by rw [← h_subset_110]; exact isClosed_closure
  obtain ⟨η, hη⟩ := QuasiSober.sober h_loc_18062 h_loc_16356
  have complex_coordinates : closure ({η} : Set ↥X) = C := hη
  have h_mem_1449 : η ∈ C := by rw [← complex_coordinates]; exact subset_closure rfl
  have key : closure ((fun x : ↥X => f x) '' C) = closure ({f η} : Set ↥Y) := by
    have h1 : (fun x : ↥X => f x) '' C ⊆ closure ({f η} : Set ↥Y) := by
      rw [← complex_coordinates]
      intro w hw
      have exists_norm_reduction := image_closure_subset_closure_image hcont hw
      rwa [Set.image_singleton] at exists_norm_reduction
    have h2 : ({f η} : Set ↥Y) ⊆ (fun x : ↥X => f x) '' C :=
      Set.singleton_subset_iff.mpr (Set.mem_image_of_mem _ h_mem_1449)
    exact subset_antisymm (closure_minimal h1 isClosed_closure) (closure_mono h2)
  have hmax : ∀ y : ↥Y, y ⤳ f η → y = f η := by
    intro y hy
    obtain ⟨x', h_arg_4489, hfx'⟩ := hf hy
    have h1 : η ∈ closure ({x'} : Set ↥X) := specializes_iff_mem_closure.mp h_arg_4489
    have h2 : C ⊆ closure ({x'} : Set ↥X) := by
      rw [← complex_coordinates]
      exact closure_minimal (Set.singleton_subset_iff.mpr h1) isClosed_closure
    have h3 : closure ({x'} : Set ↥X) ⊆ C := h_le_3171 isIrreducible_singleton.closure h2
    have h_mem_1042 : x' ∈ C := h3 (subset_closure rfl)
    have h_loc_9294 : η ⤳ x' := specializes_iff_mem_closure.mpr (by rw [complex_coordinates]; exact h_mem_1042)
    have hA : nhds x' ≤ nhds η := h_arg_4489
    have hB : nhds η ≤ nhds x' := h_loc_9294
    have h_mem_1598 : Inseparable x' η := le_antisymm hA hB
    have hxx : x' = η := h_mem_1598.eq
    rw [← hfx', hxx]
  rw [key]
  refine ⟨isIrreducible_singleton.closure, ?_⟩
  intro Z int_109 hsub
  have hZ' : IsIrreducible Z := int_109
  have h_loc_2927 : closure ({f η} : Set ↥Y) ⊆ Z := hsub
  obtain ⟨z, hz⟩ := QuasiSober.sober hZ'.closure isClosed_closure
  have hz' : closure ({z} : Set ↥Y) = closure Z := hz
  have h1 : f η ∈ closure ({z} : Set ↥Y) := by
    rw [hz']
    exact subset_closure (h_loc_2927 (subset_closure rfl))
  have h2 : z = f η := hmax z (specializes_iff_mem_closure.mpr h1)
  show Z ⊆ closure ({f η} : Set ↥Y)
  intro w hw
  rw [← h2, hz']
  exact subset_closure hw

theorem support_comap_eq_preimage {X Y : Scheme.{u}} (f : X ⟶ Y) (I : Y.IdealSheafData) :
    ((I.comap f).support : Set ↥X) = (fun x : ↥X => f x) ⁻¹' (I.support : Set ↥Y) := by
  rw [AlgebraicGeometry.Scheme.IdealSheafData.support_comap I f]
  rfl

namespace is_admissible_center

theorem admissible_comap_of_generalizing {X Y : Scheme.{u}} {I : Y.IdealSheafData}
    (hI : is_admissible_center I) (f : X ⟶ Y)
    (hf : GeneralizingMap (fun x : ↥X => f x)) :
    is_admissible_center (I.comap f) := by
  intro T hT hsub
  have h_loc_2927 : closure ((fun x : ↥X => f x) '' T) ⊆ (I.support : Set ↥Y) := by
    refine closure_minimal ?_ I.support.2
    rintro _ ⟨x, h_loc_6446, rfl⟩
    have hx : x ∈ ((I.comap f).support : Set ↥X) := hsub h_loc_6446
    rw [support_comap_eq_preimage f I] at hx
    exact hx
  exact hI _ (closure_image_irreducible_component f hf hT) h_loc_2927

theorem ideal_sheaf_condition_flat_comap {X Y : Scheme.{u}} {I : Y.IdealSheafData}
    (hI : is_admissible_center I) (f : X ⟶ Y) [AlgebraicGeometry.Flat f] :
    is_admissible_center (I.comap f) :=
  hI.admissible_comap_of_generalizing f (generalizing_of_flat f)

theorem marked_transform_pullback {X Y : Scheme.{u}} {I : Y.IdealSheafData}
    (hI : is_admissible_center I) (f : X ⟶ Y) [AlgebraicGeometry.IsOpenImmersion f] :
    is_admissible_center (I.comap f) :=
  hI.admissible_comap_of_generalizing f f.isOpenEmbedding.generalizingMap

end is_admissible_center

theorem closure_image_component_of_flat
    {X Y : Scheme.{u}} (f : X ⟶ Y) [AlgebraicGeometry.Flat f]
    {C : Set ↥X} (hC : C ∈ irreducibleComponents ↥X) :
    closure ((fun x : ↥X => f x) '' C) ∈ irreducibleComponents ↥Y :=
  closure_image_irreducible_component f (generalizing_of_flat f) hC

end SchemeGeometry_7
