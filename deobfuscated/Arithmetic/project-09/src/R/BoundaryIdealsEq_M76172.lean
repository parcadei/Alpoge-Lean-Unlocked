import Mathlib
import R.SchemeResolutionProperty_M25534
import R.IdealSheafPullbackEqComap_M66304
import R.MemOrderAtLeastLocus_M29553
import R.StableUnderBaseChangedEndomorphism_M91027
import R.ContDiffClmApplyOfContDiff_M49707
import R.ContDiffClmApplyOfContDiff_M10244
import R.TowerAmbientEmbedding_M28606
import R.SchemeTowerOver_M88987
import R.SchemeTowerIdealConditions_M49967
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.SchemeOverField_M99152
import R.SemilinearDegreeTransfer_M95436
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

open scoped Classical

noncomputable section

namespace SchemeGeometry_7

namespace SchemeGeometry

noncomputable abbrev distinguished_ideal (T : SchemeOverField.{u}) : T.scheme.IdealSheafData :=
  T.ideal.comap (𝟙 T.scheme)

noncomputable abbrev boundary_ideals (T : SchemeOverField.{u}) : List T.scheme.IdealSheafData :=
  T.boundary.map (fun D => D.comap (𝟙 T.scheme))

@[simp]
theorem boundary_ideals_eq (T : SchemeOverField.{u}) : boundary_ideals T = T.boundary := by
  simp [boundary_ideals]

noncomputable abbrev boundary_ideal (T : SchemeOverField.{u}) (j : ℕ) (hj : j < T.boundary.length) :
    T.scheme.IdealSheafData :=
  semilinear_degree_transfer ((T.ideal.comap (𝟙 T.scheme)).comap (𝟙 T.scheme))
    (pullback_ideal_sheaf (𝟙 T.scheme) (boundary_ideal_sheaf T j hj)) T.mult

noncomputable abbrev boundary_at_index (T : SchemeOverField.{u}) (j : ℕ) (hj : j < T.boundary.length) :
    List T.scheme.IdealSheafData :=
  (T.boundary.map (fun D => D.comap (𝟙 T.scheme))).map
      (transform_ideal_sheaf (𝟙 T.scheme) (boundary_ideal_sheaf T j hj)) ++
    [pullback_ideal_sheaf (𝟙 T.scheme) (boundary_ideal_sheaf T j hj)]

noncomputable def boundary_induction_step (hres : scheme_resolution_property_3.{u})
    (hno : noetherian_of_ideal_morphism_condition.{u}) (T : SchemeOverField.{u})
    (alg : ∀ S : SchemeOverField.{u}, S.dim < T.dim → S.UltrafilterSpecialization) (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (hdn : (replace_boundary_data T j hj I₀ E₀).dim < T.dim ∧ AlgebraicGeometry.IsNoetherian T.scheme)
    (hpr : (IdealSheafTowerWithProjections.compatible_tower_of_centers
      (alg (replace_boundary_data T j hj I₀ E₀) hdn.1)).toSchemeTowerOver.admissible_scheme_tower) :
    SchemeTowerOver T.scheme :=
  letI := hdn.2
  lift_closed_immersion_tower (T.boundary.get ⟨j, hj⟩).subschemeι
    (IdealSheafTowerWithProjections.compatible_tower_of_centers (alg (replace_boundary_data T j hj I₀ E₀) hdn.1)).toSchemeTowerOver
    hres hno hpr

theorem boundary_ideal_of_order_preimage (T : SchemeOverField.{u}) (j : ℕ) (hj : j < T.boundary.length)
    (h : IsOpen {x : ↥(T.boundary.get ⟨j, hj⟩).subscheme |
      connectedComponent x ⊆
        ⇑(T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹' order_at_least_locus T.ideal T.mult}) :
    boundary_ideal_sheaf T j hj =
      Scheme.Hom.ker
        (@AlgebraicGeometry.Scheme.Opens.ι (T.boundary.get ⟨j, hj⟩).subscheme
            ⟨{x : ↥(T.boundary.get ⟨j, hj⟩).subscheme |
                connectedComponent x ⊆
                  ⇑(T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹' order_at_least_locus T.ideal T.mult}, h⟩ ≫
          (T.boundary.get ⟨j, hj⟩).subschemeι) :=
  boundary_ideal_eq_of_locus_1 T j hj h

theorem boundary_ideal_eq_of_locus (T : SchemeOverField.{u}) (j : ℕ) (hj : j < T.boundary.length)
    (h : ¬ IsOpen {x : ↥(T.boundary.get ⟨j, hj⟩).subscheme |
      connectedComponent x ⊆
        ⇑(T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹' order_at_least_locus T.ideal T.mult}) :
    boundary_ideal_sheaf T j hj = ⊤ :=
  boundary_eq_of_order_locus T j hj h

theorem resolution_of_nonempty_locus (hres : scheme_resolution_property_3.{u})
    (hno : noetherian_of_ideal_morphism_condition.{u}) (T : SchemeOverField.{u})
    (alg : ∀ S : SchemeOverField.{u}, S.dim < T.dim → S.UltrafilterSpecialization) (j : ℕ) (hj : j < T.boundary.length)
    (hcs : order_at_least_locus T.ideal T.mult ≠ (∅ : Set ↥T.scheme))
    (int_109 : boundary_ideal_sheaf T j hj = ⊤)
    (hdn : (replace_boundary_data T j hj (distinguished_ideal T) (boundary_ideals T)).dim < T.dim ∧
      AlgebraicGeometry.IsNoetherian T.scheme)
    (hpr : (IdealSheafTowerWithProjections.compatible_tower_of_centers (alg (replace_boundary_data T j hj (distinguished_ideal T)
      (boundary_ideals T)) hdn.1)).toSchemeTowerOver.admissible_scheme_tower)
    (uniform_intermediate_valuation_condition_1 : (boundary_induction_step hres hno T alg j hj (distinguished_ideal T) (boundary_ideals T) hdn hpr).SchemeTowerIdealConditions
      T.structure_morphism_to_spec T.ideal T.mult T.boundary) :
    con_101 hres hno T alg j =
      ((boundary_induction_step hres hno T alg j hj (distinguished_ideal T) (boundary_ideals T) hdn hpr).ideal_sheaf_tower_of_centers
        T.structure_morphism_to_spec T.ideal T.mult T.boundary uniform_intermediate_valuation_condition_1).boundary_tower_of_maximal := by
  have := hdn.2
  refine (extend_resolution_nonempty hres hno T alg j hj hcs int_109).trans ?_
  exact boundary_step_initial_data hres hno T alg j hj (distinguished_ideal T) (boundary_ideals T) id
    hdn.1 hpr uniform_intermediate_valuation_condition_1

theorem boundary_of_nonempty_locus (hres : scheme_resolution_property_3.{u})
    (hno : noetherian_of_ideal_morphism_condition.{u}) (T : SchemeOverField.{u})
    (alg : ∀ S : SchemeOverField.{u}, S.dim < T.dim → S.UltrafilterSpecialization) (j : ℕ) (hj : j < T.boundary.length)
    (hcs : order_at_least_locus T.ideal T.mult ≠ (∅ : Set ↥T.scheme))
    (int_109 : boundary_ideal_sheaf T j hj ≠ ⊤)
    (hb : ideal_morphism_condition (𝟙 T.scheme) (boundary_ideal_sheaf T j hj))
    (hdn : (replace_boundary_data T j hj (boundary_ideal T j hj) (boundary_at_index T j hj)).dim < T.dim ∧
      AlgebraicGeometry.IsNoetherian T.scheme)
    (hpr : (IdealSheafTowerWithProjections.compatible_tower_of_centers
      (alg (replace_boundary_data T j hj (boundary_ideal T j hj) (boundary_at_index T j hj))
        hdn.1)).toSchemeTowerOver.admissible_scheme_tower)
    (uniform_intermediate_valuation_condition_1 : (SchemeTowerOver.extend_tower_map (boundary_ideal_sheaf T j hj) hb
        (boundary_induction_step hres hno T alg j hj (boundary_ideal T j hj) (boundary_at_index T j hj)
          hdn hpr)).SchemeTowerIdealConditions T.structure_morphism_to_spec T.ideal T.mult T.boundary) :
    con_101 hres hno T alg j =
      ((SchemeTowerOver.extend_tower_map (boundary_ideal_sheaf T j hj) hb
          (boundary_induction_step hres hno T alg j hj (boundary_ideal T j hj) (boundary_at_index T j hj)
            hdn hpr)).ideal_sheaf_tower_of_centers
        T.structure_morphism_to_spec T.ideal T.mult T.boundary uniform_intermediate_valuation_condition_1).boundary_tower_of_maximal := by
  have := hdn.2
  refine (extend_boundary_nonempty hres hno T alg j hj hcs int_109 hb).trans ?_
  exact boundary_step_initial_data hres hno T alg j hj (boundary_ideal T j hj) (boundary_at_index T j hj)
    (SchemeTowerOver.extend_tower_map (boundary_ideal_sheaf T j hj) hb) hdn.1 hpr uniform_intermediate_valuation_condition_1

end SchemeGeometry

end SchemeGeometry_7
