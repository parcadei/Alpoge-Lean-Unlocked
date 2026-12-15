import Mathlib

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemeGeometry_7

theorem mem_component_iff_of_generalizing
    {X Y : Scheme.{u}} (f : X ⟶ Y) (hf : GeneralizingMap (fun x : ↥X => f x))
    {C : Set ↥Y} (hC : C ∈ irreducibleComponents ↥Y) (x : ↥X) :
    (fun x : ↥X => f x) x ∈ C ↔
      ∃ C' : Set ↥X, C' ∈ irreducibleComponents ↥X ∧ x ∈ C' ∧
        closure ((fun x : ↥X => f x) '' C') = C := by
  have hcont : Continuous (fun x : ↥X => f x) := f.base.hom.continuous
  constructor
  · intro hx
    obtain ⟨η, hη⟩ := QuasiSober.sober hC.1 (isClosed_of_mem_irreducibleComponents C hC)
    have complex_coordinates : closure ({η} : Set ↥Y) = C := hη
    have h_loc_23743 : (fun x : ↥X => f x) x ∈ closure ({η} : Set ↥Y) := by
      rw [complex_coordinates]
      exact hx
    have hspec : η ⤳ (fun x : ↥X => f x) x := specializes_iff_mem_closure.mpr h_loc_23743
    obtain ⟨x', h_arg_1702, hfx'⟩ := hf hspec
    refine ⟨irreducibleComponent x', irreducibleComponent_mem_irreducibleComponents x',
      ?_, ?_⟩
    · have hsub : closure ({x'} : Set ↥X) ⊆ irreducibleComponent x' :=
        closure_minimal (Set.singleton_subset_iff.2 mem_irreducibleComponent)
          isClosed_irreducibleComponent
      exact hsub (specializes_iff_mem_closure.mp h_arg_1702)
    · have hsub : C ⊆ closure ((fun x : ↥X => f x) '' irreducibleComponent x') := by
        rw [← complex_coordinates]
        refine closure_minimal (Set.singleton_subset_iff.2 ?_) isClosed_closure
        exact subset_closure ⟨x', mem_irreducibleComponent, hfx'⟩
      have hirr : IsIrreducible (closure ((fun x : ↥X => f x) '' irreducibleComponent x')) :=
        (isIrreducible_irreducibleComponent.image (fun x : ↥X => f x)
          hcont.continuousOn).closure
      exact Set.Subset.antisymm (hC.2 hirr hsub) hsub
  · rintro ⟨C', -, h_mem_794, rfl⟩
    exact subset_closure ⟨x, h_mem_794, rfl⟩

theorem preimage_component_eq_sunion_of_generalizing
    {X Y : Scheme.{u}} (f : X ⟶ Y) (hf : GeneralizingMap (fun x : ↥X => f x))
    {C : Set ↥Y} (hC : C ∈ irreducibleComponents ↥Y) :
    (fun x : ↥X => f x) ⁻¹' C =
      ⋃₀ {C' : Set ↥X | C' ∈ irreducibleComponents ↥X ∧
        closure ((fun x : ↥X => f x) '' C') = C} := by
  refine Set.ext fun x => ⟨fun hx => ?_, fun hx => ?_⟩
  · obtain ⟨C', hC', h_mem_794, nonvanishing_on_closed_ball_of_frequently⟩ :=
      (mem_component_iff_of_generalizing f hf hC x).1 hx
    exact ⟨C', ⟨hC', nonvanishing_on_closed_ball_of_frequently⟩, h_mem_794⟩
  · obtain ⟨C', ⟨hC', nonvanishing_on_closed_ball_of_frequently⟩, h_mem_794⟩ := hx
    exact (mem_component_iff_of_generalizing f hf hC x).2
      ⟨C', hC', h_mem_794, nonvanishing_on_closed_ball_of_frequently⟩

theorem mem_component_iff_of_flat
    {X Y : Scheme.{u}} (f : X ⟶ Y) [AlgebraicGeometry.Flat f]
    {C : Set ↥Y} (hC : C ∈ irreducibleComponents ↥Y) (x : ↥X) :
    (fun x : ↥X => f x) x ∈ C ↔
      ∃ C' : Set ↥X, C' ∈ irreducibleComponents ↥X ∧ x ∈ C' ∧
        closure ((fun x : ↥X => f x) '' C') = C := by
  have hf : GeneralizingMap (fun x : ↥X => f x) :=
    AlgebraicGeometry.Flat.generalizingMap (f := f)
  exact mem_component_iff_of_generalizing f hf hC x

theorem preimage_component_eq_sunion_of_flat
    {X Y : Scheme.{u}} (f : X ⟶ Y) [AlgebraicGeometry.Flat f]
    {C : Set ↥Y} (hC : C ∈ irreducibleComponents ↥Y) :
    (fun x : ↥X => f x) ⁻¹' C =
      ⋃₀ {C' : Set ↥X | C' ∈ irreducibleComponents ↥X ∧
        closure ((fun x : ↥X => f x) '' C') = C} := by
  refine Set.ext fun x => ⟨fun hx => ?_, fun hx => ?_⟩
  · obtain ⟨C', hC', h_mem_794, nonvanishing_on_closed_ball_of_frequently⟩ :=
      (mem_component_iff_of_flat f hC x).1 hx
    exact ⟨C', ⟨hC', nonvanishing_on_closed_ball_of_frequently⟩, h_mem_794⟩
  · obtain ⟨C', ⟨hC', nonvanishing_on_closed_ball_of_frequently⟩, h_mem_794⟩ := hx
    exact (mem_component_iff_of_flat f hC x).2 ⟨C', hC', h_mem_794, nonvanishing_on_closed_ball_of_frequently⟩

end SchemeGeometry_7
