import Mathlib
import R.LiftUnique_M92452
import R.SchemeResolutionProperty_M25534
import R.IdealSheafPullbackEqComap_M66304
import R.MemOrderAtLeastLocus_M29553
import R.StableUnderBaseChangedEndomorphism_M91027
import R.ContDiffClmApplyOfContDiff_M49707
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

namespace SchemeTowerOver

def prepend_tower_obj {X : Scheme.{u}} (d : SchemeTowerOver X) : ℕ → Scheme.{u}
  | 0 => X
  | (n + 1) => d.obj n

def prepend_transition {X : Scheme.{u}} (d : SchemeTowerOver X) :
    (i : ℕ) → d.prepend_tower_obj (i + 1) ⟶ d.prepend_tower_obj i
  | 0 => d.isoZero.hom
  | (n + 1) => d.map n

def prepend_center {X : Scheme.{u}} (d : SchemeTowerOver X) (Z : X.IdealSheafData) :
    (i : ℕ) → (d.prepend_tower_obj i).IdealSheafData
  | 0 => Z
  | (n + 1) => d.center n

theorem extended_stage_ideal_morphism {X : Scheme.{u}} (Z : X.IdealSheafData)
    (int_109 : ideal_morphism_condition (𝟙 X) Z) (d : SchemeTowerOver X) (i : ℕ) (hi : i < d.length + 1) :
    ideal_morphism_condition (d.prepend_transition i) (d.prepend_center Z i) := by
  cases i with
  | zero =>
      have h := int_109.blowup_compatible_of_iso d.isoZero
      rw [Category.comp_id] at h
      exact h
  | succ n =>
      exact d.boundary_lt_eq n (by omega)

def extend_tower_map {X : Scheme.{u}} (Z : X.IdealSheafData) (int_109 : ideal_morphism_condition (𝟙 X) Z)
    (d : SchemeTowerOver X) : SchemeTowerOver X where
  length := d.length + 1
  obj := d.prepend_tower_obj
  map := d.prepend_transition
  isoZero := Iso.refl X
  center := d.prepend_center Z
  boundary_lt_eq := fun i hi => extended_stage_ideal_morphism Z int_109 d i hi

section h_arg_13277

variable {X : Scheme.{u}} (Z : X.IdealSheafData) (int_109 : ideal_morphism_condition (𝟙 X) Z) (d : SchemeTowerOver X)

@[simp] theorem extend_tower_length : (extend_tower_map Z int_109 d).length = d.length + 1 := rfl

@[simp] theorem extend_tower_obj_zero : (extend_tower_map Z int_109 d).obj 0 = X := rfl

@[simp] theorem extend_tower_obj_succ (n : ℕ) : (extend_tower_map Z int_109 d).obj (n + 1) = d.obj n := rfl

@[simp] theorem extend_tower_map_zero : (extend_tower_map Z int_109 d).map 0 = d.isoZero.hom := rfl

@[simp] theorem extend_tower_map_succ (n : ℕ) : (extend_tower_map Z int_109 d).map (n + 1) = d.map n := rfl

@[simp] theorem extend_iso_zero_1 : (extend_tower_map Z int_109 d).isoZero = Iso.refl X := rfl

@[simp] theorem extend_center_zero : (extend_tower_map Z int_109 d).center 0 = Z := rfl

@[simp] theorem extend_center_succ (n : ℕ) : (extend_tower_map Z int_109 d).center (n + 1) = d.center n := rfl

end h_arg_13277

def admissible_scheme_tower {S : Scheme.{u}} (d : SchemeTowerOver S) : Prop :=
  ∀ i, i < d.length → ∀ W ∈ irreducibleComponents ↥(d.obj i),
    ¬ W ⊆ ((d.center i).support : Set ↥(d.obj i))

end SchemeTowerOver

namespace SchemeGeometry

def boundary_component_locus_1 (T : SchemeOverField.{u}) (j : ℕ) (hj : j < T.boundary.length) :
    Set ↥(T.boundary.get ⟨j, hj⟩).subscheme :=
  {x | connectedComponent x ⊆
    ⇑(T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹' order_at_least_locus T.ideal T.mult}

noncomputable def boundary_ideal_sheaf (T : SchemeOverField.{u}) (j : ℕ) (hj : j < T.boundary.length) :
    T.scheme.IdealSheafData :=
  if h : IsOpen {x : ↥(T.boundary.get ⟨j, hj⟩).subscheme |
      connectedComponent x ⊆
        ⇑(T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹' order_at_least_locus T.ideal T.mult} then
    Scheme.Hom.ker
      (@AlgebraicGeometry.Scheme.Opens.ι (T.boundary.get ⟨j, hj⟩).subscheme
          ⟨{x : ↥(T.boundary.get ⟨j, hj⟩).subscheme |
              connectedComponent x ⊆
                ⇑(T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹' order_at_least_locus T.ideal T.mult}, h⟩ ≫
        (T.boundary.get ⟨j, hj⟩).subschemeι)
  else ⊤

theorem boundary_ideal_eq_of_locus_1 (T : SchemeOverField.{u}) (j : ℕ) (hj : j < T.boundary.length)
    (h : IsOpen {x : ↥(T.boundary.get ⟨j, hj⟩).subscheme |
      connectedComponent x ⊆
        ⇑(T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹' order_at_least_locus T.ideal T.mult}) :
    boundary_ideal_sheaf T j hj =
      Scheme.Hom.ker
        (@AlgebraicGeometry.Scheme.Opens.ι (T.boundary.get ⟨j, hj⟩).subscheme
            ⟨{x : ↥(T.boundary.get ⟨j, hj⟩).subscheme |
                connectedComponent x ⊆
                  ⇑(T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹' order_at_least_locus T.ideal T.mult}, h⟩ ≫
          (T.boundary.get ⟨j, hj⟩).subschemeι) := dif_pos h

theorem boundary_eq_of_order_locus (T : SchemeOverField.{u}) (j : ℕ) (hj : j < T.boundary.length)
    (h : ¬ IsOpen {x : ↥(T.boundary.get ⟨j, hj⟩).subscheme |
      connectedComponent x ⊆
        ⇑(T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹' order_at_least_locus T.ideal T.mult}) :
    boundary_ideal_sheaf T j hj = ⊤ := by
  exact dif_neg h

noncomputable def replace_boundary_data (T : SchemeOverField.{u}) (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData) : SchemeOverField.{u} :=
  T.subst (T.boundary.get ⟨j, hj⟩).subscheme
    ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.structure_morphism_to_spec)
    (I₀.comap (T.boundary.get ⟨j, hj⟩).subschemeι)
    (((E₀.eraseIdx j).take (T.boundary.length - 1)).map
      (fun D => D.comap (T.boundary.get ⟨j, hj⟩).subschemeι))

noncomputable def ten_variable_degree_induction (hres : scheme_resolution_property_3.{u})
    (hno : noetherian_of_ideal_morphism_condition.{u}) (T : SchemeOverField.{u})
    (alg : ∀ S : SchemeOverField.{u}, S.dim < T.dim → S.UltrafilterSpecialization) (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (pre : SchemeTowerOver T.scheme → SchemeTowerOver T.scheme) : T.UltrafilterSpecialization :=
  if hdn : (replace_boundary_data T j hj I₀ E₀).dim < T.dim ∧
      AlgebraicGeometry.IsNoetherian T.scheme then
    letI := hdn.2
    if hpr : (IdealSheafTowerWithProjections.compatible_tower_of_centers
        (alg (replace_boundary_data T j hj I₀ E₀) hdn.1)).toSchemeTowerOver.admissible_scheme_tower then
      if uniform_intermediate_valuation_condition_1 : (pre (lift_closed_immersion_tower (T.boundary.get ⟨j, hj⟩).subschemeι
          (IdealSheafTowerWithProjections.compatible_tower_of_centers (alg (replace_boundary_data T j hj I₀ E₀) hdn.1)).toSchemeTowerOver
          hres hno hpr)).SchemeTowerIdealConditions T.structure_morphism_to_spec T.ideal T.mult T.boundary then
        ((pre (lift_closed_immersion_tower (T.boundary.get ⟨j, hj⟩).subschemeι
            (IdealSheafTowerWithProjections.compatible_tower_of_centers (alg (replace_boundary_data T j hj I₀ E₀) hdn.1)).toSchemeTowerOver
            hres hno hpr)).ideal_sheaf_tower_of_centers T.structure_morphism_to_spec T.ideal T.mult T.boundary uniform_intermediate_valuation_condition_1).boundary_tower_of_maximal
      else ideal_boundary_sequence_extension T.structure_morphism_to_spec T.ideal T.mult T.boundary
    else ideal_boundary_sequence_extension T.structure_morphism_to_spec T.ideal T.mult T.boundary
  else ideal_boundary_sequence_extension T.structure_morphism_to_spec T.ideal T.mult T.boundary

theorem boundary_step_initial_data (hres : scheme_resolution_property_3.{u})
    (hno : noetherian_of_ideal_morphism_condition.{u}) (T : SchemeOverField.{u})
    (alg : ∀ S : SchemeOverField.{u}, S.dim < T.dim → S.UltrafilterSpecialization) (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (pre : SchemeTowerOver T.scheme → SchemeTowerOver T.scheme)
    [AlgebraicGeometry.IsNoetherian T.scheme]
    (hdim : (replace_boundary_data T j hj I₀ E₀).dim < T.dim)
    (hpr : (IdealSheafTowerWithProjections.compatible_tower_of_centers
      (alg (replace_boundary_data T j hj I₀ E₀) hdim)).toSchemeTowerOver.admissible_scheme_tower)
    (uniform_intermediate_valuation_condition_1 : (pre (lift_closed_immersion_tower (T.boundary.get ⟨j, hj⟩).subschemeι
        (IdealSheafTowerWithProjections.compatible_tower_of_centers (alg (replace_boundary_data T j hj I₀ E₀) hdim)).toSchemeTowerOver
        hres hno hpr)).SchemeTowerIdealConditions T.structure_morphism_to_spec T.ideal T.mult T.boundary) :
    ten_variable_degree_induction hres hno T alg j hj I₀ E₀ pre =
      ((pre (lift_closed_immersion_tower (T.boundary.get ⟨j, hj⟩).subschemeι
          (IdealSheafTowerWithProjections.compatible_tower_of_centers (alg (replace_boundary_data T j hj I₀ E₀) hdim)).toSchemeTowerOver
          hres hno hpr)).ideal_sheaf_tower_of_centers T.structure_morphism_to_spec T.ideal T.mult T.boundary uniform_intermediate_valuation_condition_1).boundary_tower_of_maximal := by
  have h1 : (replace_boundary_data T j hj I₀ E₀).dim < T.dim ∧
      AlgebraicGeometry.IsNoetherian T.scheme := ⟨hdim, inferInstance⟩
  exact (dif_pos h1).trans ((dif_pos hpr).trans (dif_pos uniform_intermediate_valuation_condition_1))

theorem boundary_induction_initial (hres : scheme_resolution_property_3.{u})
    (hno : noetherian_of_ideal_morphism_condition.{u}) (T : SchemeOverField.{u})
    (alg : ∀ S : SchemeOverField.{u}, S.dim < T.dim → S.UltrafilterSpecialization) (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (pre : SchemeTowerOver T.scheme → SchemeTowerOver T.scheme)
    (h : ¬ ((replace_boundary_data T j hj I₀ E₀).dim < T.dim ∧
      AlgebraicGeometry.IsNoetherian T.scheme)) :
    ten_variable_degree_induction hres hno T alg j hj I₀ E₀ pre =
      ideal_boundary_sequence_extension T.structure_morphism_to_spec T.ideal T.mult T.boundary := by
  unfold ten_variable_degree_induction
  exact dif_neg h

theorem boundary_induction_step_1 (hres : scheme_resolution_property_3.{u})
    (hno : noetherian_of_ideal_morphism_condition.{u}) (T : SchemeOverField.{u})
    (alg : ∀ S : SchemeOverField.{u}, S.dim < T.dim → S.UltrafilterSpecialization) (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (pre : SchemeTowerOver T.scheme → SchemeTowerOver T.scheme)
    [AlgebraicGeometry.IsNoetherian T.scheme]
    (hdim : (replace_boundary_data T j hj I₀ E₀).dim < T.dim)
    (hpr : ¬ (IdealSheafTowerWithProjections.compatible_tower_of_centers
      (alg (replace_boundary_data T j hj I₀ E₀) hdim)).toSchemeTowerOver.admissible_scheme_tower) :
    ten_variable_degree_induction hres hno T alg j hj I₀ E₀ pre =
      ideal_boundary_sequence_extension T.structure_morphism_to_spec T.ideal T.mult T.boundary := by
  have hdn : (replace_boundary_data T j hj I₀ E₀).dim < T.dim ∧
      AlgebraicGeometry.IsNoetherian T.scheme := ⟨hdim, inferInstance⟩
  have h_loc_18042 : ¬ (IdealSheafTowerWithProjections.compatible_tower_of_centers
      (alg (replace_boundary_data T j hj I₀ E₀) hdn.1)).toSchemeTowerOver.admissible_scheme_tower := hpr
  unfold ten_variable_degree_induction
  rw [dif_pos hdn, dif_neg h_loc_18042]

theorem boundary_induction_transport (hres : scheme_resolution_property_3.{u})
    (hno : noetherian_of_ideal_morphism_condition.{u}) (T : SchemeOverField.{u})
    (alg : ∀ S : SchemeOverField.{u}, S.dim < T.dim → S.UltrafilterSpecialization) (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (pre : SchemeTowerOver T.scheme → SchemeTowerOver T.scheme)
    [AlgebraicGeometry.IsNoetherian T.scheme]
    (hdim : (replace_boundary_data T j hj I₀ E₀).dim < T.dim)
    (hpr : (IdealSheafTowerWithProjections.compatible_tower_of_centers
      (alg (replace_boundary_data T j hj I₀ E₀) hdim)).toSchemeTowerOver.admissible_scheme_tower)
    (uniform_intermediate_valuation_condition_1 : ¬ (pre (lift_closed_immersion_tower (T.boundary.get ⟨j, hj⟩).subschemeι
        (IdealSheafTowerWithProjections.compatible_tower_of_centers (alg (replace_boundary_data T j hj I₀ E₀) hdim)).toSchemeTowerOver
        hres hno hpr)).SchemeTowerIdealConditions T.structure_morphism_to_spec T.ideal T.mult T.boundary) :
    ten_variable_degree_induction hres hno T alg j hj I₀ E₀ pre =
      ideal_boundary_sequence_extension T.structure_morphism_to_spec T.ideal T.mult T.boundary := by
  have h1 : (replace_boundary_data T j hj I₀ E₀).dim < T.dim ∧
      AlgebraicGeometry.IsNoetherian T.scheme := ⟨hdim, inferInstance⟩
  exact (dif_pos h1).trans ((dif_pos hpr).trans (dif_neg uniform_intermediate_valuation_condition_1))

noncomputable def con_101 (hres : scheme_resolution_property_3.{u})
    (hno : noetherian_of_ideal_morphism_condition.{u}) (T : SchemeOverField.{u})
    (alg : ∀ S : SchemeOverField.{u}, S.dim < T.dim → S.UltrafilterSpecialization) (j : ℕ) : T.UltrafilterSpecialization :=
  if hj : j < T.boundary.length then
    if order_at_least_locus T.ideal T.mult = (∅ : Set ↥T.scheme) then
      ideal_boundary_sequence_extension T.structure_morphism_to_spec T.ideal T.mult T.boundary
    else
      if boundary_ideal_sheaf T j hj = ⊤ then
        ten_variable_degree_induction hres hno T alg j hj (T.ideal.comap (𝟙 T.scheme))
          (T.boundary.map (fun D => D.comap (𝟙 T.scheme))) id
      else
        if hb : ideal_morphism_condition (𝟙 T.scheme) (boundary_ideal_sheaf T j hj) then
          ten_variable_degree_induction hres hno T alg j hj
            (semilinear_degree_transfer ((T.ideal.comap (𝟙 T.scheme)).comap (𝟙 T.scheme))
              (pullback_ideal_sheaf (𝟙 T.scheme) (boundary_ideal_sheaf T j hj)) T.mult)
            ((T.boundary.map (fun D => D.comap (𝟙 T.scheme))).map
                (transform_ideal_sheaf (𝟙 T.scheme) (boundary_ideal_sheaf T j hj)) ++
              [pullback_ideal_sheaf (𝟙 T.scheme) (boundary_ideal_sheaf T j hj)])
            (SchemeTowerOver.extend_tower_map (boundary_ideal_sheaf T j hj) hb)
        else ideal_boundary_sequence_extension T.structure_morphism_to_spec T.ideal T.mult T.boundary
  else ideal_boundary_sequence_extension T.structure_morphism_to_spec T.ideal T.mult T.boundary

theorem boundary_stage_ideal_eq (hres : scheme_resolution_property_3.{u})
    (hno : noetherian_of_ideal_morphism_condition.{u}) (T : SchemeOverField.{u})
    (alg : ∀ S : SchemeOverField.{u}, S.dim < T.dim → S.UltrafilterSpecialization) (j : ℕ)
    (hj : ¬ j < T.boundary.length) :
    con_101 hres hno T alg j = ideal_boundary_sequence_extension T.structure_morphism_to_spec T.ideal T.mult T.boundary := by
  unfold con_101
  exact dif_neg hj

theorem resolution_of_empty_order_locus (hres : scheme_resolution_property_3.{u})
    (hno : noetherian_of_ideal_morphism_condition.{u}) (T : SchemeOverField.{u})
    (alg : ∀ S : SchemeOverField.{u}, S.dim < T.dim → S.UltrafilterSpecialization) (j : ℕ)
    (hj : j < T.boundary.length) (hcs : order_at_least_locus T.ideal T.mult = (∅ : Set ↥T.scheme)) :
    con_101 hres hno T alg j = ideal_boundary_sequence_extension T.structure_morphism_to_spec T.ideal T.mult T.boundary := by
  unfold con_101
  rw [dif_pos hj, if_pos hcs]

theorem extend_resolution_nonempty (hres : scheme_resolution_property_3.{u})
    (hno : noetherian_of_ideal_morphism_condition.{u}) (T : SchemeOverField.{u})
    (alg : ∀ S : SchemeOverField.{u}, S.dim < T.dim → S.UltrafilterSpecialization) (j : ℕ)
    (hj : j < T.boundary.length) (hcs : order_at_least_locus T.ideal T.mult ≠ (∅ : Set ↥T.scheme))
    (int_109 : boundary_ideal_sheaf T j hj = ⊤) :
    con_101 hres hno T alg j =
      ten_variable_degree_induction hres hno T alg j hj (T.ideal.comap (𝟙 T.scheme))
        (T.boundary.map (fun D => D.comap (𝟙 T.scheme))) id := by
  unfold con_101
  rw [dif_pos hj, if_neg hcs, if_pos int_109]

theorem extend_boundary_nonempty (hres : scheme_resolution_property_3.{u})
    (hno : noetherian_of_ideal_morphism_condition.{u}) (T : SchemeOverField.{u})
    (alg : ∀ S : SchemeOverField.{u}, S.dim < T.dim → S.UltrafilterSpecialization) (j : ℕ)
    (hj : j < T.boundary.length) (hcs : order_at_least_locus T.ideal T.mult ≠ (∅ : Set ↥T.scheme))
    (int_109 : boundary_ideal_sheaf T j hj ≠ ⊤) (hb : ideal_morphism_condition (𝟙 T.scheme) (boundary_ideal_sheaf T j hj)) :
    con_101 hres hno T alg j =
      ten_variable_degree_induction hres hno T alg j hj
        (semilinear_degree_transfer ((T.ideal.comap (𝟙 T.scheme)).comap (𝟙 T.scheme))
          (pullback_ideal_sheaf (𝟙 T.scheme) (boundary_ideal_sheaf T j hj)) T.mult)
        ((T.boundary.map (fun D => D.comap (𝟙 T.scheme))).map
            (transform_ideal_sheaf (𝟙 T.scheme) (boundary_ideal_sheaf T j hj)) ++
          [pullback_ideal_sheaf (𝟙 T.scheme) (boundary_ideal_sheaf T j hj)])
        (SchemeTowerOver.extend_tower_map (boundary_ideal_sheaf T j hj) hb) := by
  unfold con_101
  rw [dif_pos hj, if_neg hcs, if_neg int_109, dif_pos hb]

theorem boundary_reduction_of_nonempty (hres : scheme_resolution_property_3.{u})
    (hno : noetherian_of_ideal_morphism_condition.{u}) (T : SchemeOverField.{u})
    (alg : ∀ S : SchemeOverField.{u}, S.dim < T.dim → S.UltrafilterSpecialization) (j : ℕ)
    (hj : j < T.boundary.length) (hcs : order_at_least_locus T.ideal T.mult ≠ (∅ : Set ↥T.scheme))
    (int_109 : boundary_ideal_sheaf T j hj ≠ ⊤) (hb : ¬ ideal_morphism_condition (𝟙 T.scheme) (boundary_ideal_sheaf T j hj)) :
    con_101 hres hno T alg j = ideal_boundary_sequence_extension T.structure_morphism_to_spec T.ideal T.mult T.boundary := by
  unfold con_101
  rw [dif_pos hj, if_neg hcs, if_neg int_109, dif_neg hb]

noncomputable def specialization_of_dim_induction (hres : scheme_resolution_property_3.{u})
    (hno : noetherian_of_ideal_morphism_condition.{u}) (T : SchemeOverField.{u})
    (alg : ∀ S : SchemeOverField.{u}, S.dim < T.dim → S.UltrafilterSpecialization) (j : ℕ) : T.UltrafilterSpecialization :=
  con_101 hres hno T alg j

theorem boundary_step_eq_successor (hres : scheme_resolution_property_3.{u})
    (hno : noetherian_of_ideal_morphism_condition.{u}) (T : SchemeOverField.{u})
    (alg : ∀ S : SchemeOverField.{u}, S.dim < T.dim → S.UltrafilterSpecialization) (j : ℕ) :
    specialization_of_dim_induction hres hno T alg j = con_101 hres hno T alg j := rfl

end SchemeGeometry

end SchemeGeometry_7
