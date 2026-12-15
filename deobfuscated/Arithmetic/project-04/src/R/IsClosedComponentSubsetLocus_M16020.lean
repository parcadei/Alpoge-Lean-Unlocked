import Mathlib
import R.IsNoetherianOfIdealMorphism_M73586
import R.MapComapClosedImmersion_M18840
import R.StableUnderBaseChangedEndomorphism_M91027
import R.ExistsBoundAfterMatrixMap_M56247
import R.BoundaryPrefixInvariance_M32825
import R.IdealSheafComapLaws_M59391
import R.BoundarySupportPreimage_M52022
import R.BoundaryStepSpec_M33294
import R.BoundaryIdealsEq_M76172
import R.CubicSplittingHeightTransfer_M17238
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.SchemeOverField_M99152
import R.StructureMorphismZero_M25883
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry

namespace SchemeGeometry_7

namespace SchemeGeometry

private theorem boundary_prefix_pullback_compatibility {X Y : Scheme.{u}} (p : Y ⟶ X)
    (B : List X.IdealSheafData) (E' : List Y.IdealSheafData) (j : ℕ)
    (h_loc_14001 : SchemeOverField.boundary_list_relation (List.map (fun D => D.comap p) B) E')
    (h_loc_24431 : List.take (j + 1) E' = List.take (j + 1) (List.map (fun D => D.comap p) B))
    (hj : j < B.length) (h_le_5530 : j < E'.length) :
    SchemeOverField.boundary_list_relation (List.take (E'.length - 1) (E'.eraseIdx j))
      (List.map (fun D => D.comap p) (List.take (B.length - 1) (B.eraseIdx j))) := by
  have e1 : List.take (E'.length - 1) (E'.eraseIdx j) = E'.eraseIdx j :=
    List.take_of_length_le (le_of_eq (List.length_eraseIdx_of_lt h_le_5530))
  have e2 : List.take (B.length - 1) (B.eraseIdx j) = B.eraseIdx j :=
    List.take_of_length_le (le_of_eq (List.length_eraseIdx_of_lt hj))
  rw [e1, e2, ← List.eraseIdx_map]
  exact h_loc_14001.symm.boundary_relation_erase j h_loc_24431

private theorem is_closed_component_subset_locus {X : Type u} [TopologicalSpace X]
    (pri_108 : ∀ x : X, IsOpen (connectedComponent x)) (P : Set X) :
    IsClosed {x : X | connectedComponent x ⊆ P} := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro x hx
  refine ⟨connectedComponent x, ?_, pri_108 x, mem_connectedComponent⟩
  intro y hy
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq] at hx ⊢
  intro hsub
  refine hx ?_
  rw [connectedComponent_eq hy]
  exact hsub

theorem base_changed_boundary_relation (T : SchemeOverField.{u}) (j : ℕ)
    (hj : j < T.boundary.length) (K : Type u) [Field K] [CharZero K] (f : T.base →+* K)
    (E' : List (T.stable_under_base_changed_endomorphism K f).scheme.IdealSheafData)
    (h_loc_14001 : SchemeOverField.boundary_list_relation (T.stable_under_base_changed_endomorphism K f).boundary E')
    (h_loc_24431 : List.take (j + 1) E' = List.take (j + 1) (T.stable_under_base_changed_endomorphism K f).boundary)
    (h_le_5530 : j < E'.length) :
    SchemeOverField.boundary_list_relation
      (List.take (E'.length - 1)
        ((boundary_ideals ((T.stable_under_base_changed_endomorphism K f).with_boundary E')).eraseIdx j))
      (List.map (fun D => D.comap (base_field_fiber T K f))
        (List.take (T.boundary.length - 1) ((boundary_ideals T).eraseIdx j))) := by
  rw [boundary_ideals_eq ((T.stable_under_base_changed_endomorphism K f).with_boundary E'), boundary_ideals_eq T]
  exact boundary_prefix_pullback_compatibility (base_field_fiber T K f) T.boundary E' j h_loc_14001 h_loc_24431 hj h_le_5530

theorem normalized_boundary_condition (T : SchemeOverField.{u}) (hV : T.theta_value_entry_nonvanishing) (j : ℕ)
    (hj : j < T.boundary.length) : boundary_entry_condition T j hj := by
  intro h
  have := hV.is_noetherian_of_ideal_morphism
  have := SchemeGeometry_7.noetherian_space_subscheme (T.boundary.get ⟨j, hj⟩)
  have h_loc_1824 : TopologicalSpace.NoetherianSpace
      ↥((boundary_component_open_1 T j hj h).toScheme) :=
    inferInstanceAs (TopologicalSpace.NoetherianSpace ↥(boundary_component_locus_2 T j hj))
  have hqc : AlgebraicGeometry.QuasiCompact
      ((boundary_component_open_1 T j hj h).ι ≫ (T.boundary.get ⟨j, hj⟩).subschemeι) := by
    constructor
    intro V _ _
    exact TopologicalSpace.NoetherianSpace.isCompact _
  have hclosed : IsClosed (boundary_component_locus_2 T j hj) :=
    is_closed_component_subset_locus
      (fun x => open_connected_component_noetherian _ x) _
  have hinj : Function.Injective ⇑(T.boundary.get ⟨j, hj⟩).subschemeι :=
    (Scheme.Hom.isClosedEmbedding (T.boundary.get ⟨j, hj⟩).subschemeι).injective
  have h_loc_2541 : IsClosed (⇑(T.boundary.get ⟨j, hj⟩).subschemeι '' boundary_component_locus_2 T j hj) :=
    (Scheme.Hom.isClosedEmbedding (T.boundary.get ⟨j, hj⟩).subschemeι).isClosedMap _ hclosed
  have hU : Set.range ⇑(boundary_component_open_1 T j hj h).ι = boundary_component_locus_2 T j hj :=
    Scheme.Opens.range_ι _
  have hcomp : ⇑((boundary_component_open_1 T j hj h).ι ≫ (T.boundary.get ⟨j, hj⟩).subschemeι)
      = ⇑(T.boundary.get ⟨j, hj⟩).subschemeι ∘ ⇑(boundary_component_open_1 T j hj h).ι := by
    funext x
    simp
  have hrange :
      Set.range ⇑((boundary_component_open_1 T j hj h).ι ≫ (T.boundary.get ⟨j, hj⟩).subschemeι)
        = ⇑(T.boundary.get ⟨j, hj⟩).subschemeι '' boundary_component_locus_2 T j hj := by
    rw [hcomp, Set.range_comp, hU]
  have hsupp : ((AlgebraicGeometry.Scheme.Hom.ker
        ((boundary_component_open_1 T j hj h).ι ≫
          (T.boundary.get ⟨j, hj⟩).subschemeι)).support : Set ↥T.scheme)
      = closure (Set.range
          ⇑((boundary_component_open_1 T j hj h).ι ≫ (T.boundary.get ⟨j, hj⟩).subschemeι)) := by
    rw [AlgebraicGeometry.Scheme.Hom.support_ker]
  rw [hsupp, hrange, h_loc_2541.closure_eq]
  exact Set.preimage_image_eq _ hinj

end SchemeGeometry

end SchemeGeometry_7
