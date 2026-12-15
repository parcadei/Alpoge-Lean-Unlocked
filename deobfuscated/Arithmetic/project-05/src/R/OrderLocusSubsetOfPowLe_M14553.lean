import Mathlib
import R.SchemeResolutionProperty_M25534
import R.TransitionIsBlowup_M98547
import R.IdealSheafPullbackEqComap_M66304
import R.LaurentCoefficientBound_M09965
import R.OpenLePreimageTop_M26590
import R.MemOrderAtLeastLocus_M29553
import R.DifferentialBasisOfUnitDet_M20108
import R.MemSupportComapOfMemSupport_M17658
import R.StableUnderBaseChangedEndomorphism_M91027
import R.BoundaryStepMapEqComp_M40691
import R.ContDiffClmApplyOfContDiff_M10244
import R.SchemeReductionPrinciples_M51575
import R.TowerAmbientEmbedding_M28606
import R.SchemeTowerOver_M88987
import R.SchemeTowerIdealConditions_M49967
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.SchemeOverField_M99152
import R.StructureMorphismZero_M25883
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry_7

private theorem i_sup_le_zero {Y : Scheme.{u}} (G : ℕ → Y.IdealSheafData) :
    (⨆ l, ⨆ _ : l ≤ 0, G l) = G 0 := by
  simp only [Nat.le_zero]
  exact iSup_iSup_eq_left

namespace SchemeTowerOver

theorem ideal_transform_tower_congr {X : Scheme.{u}} (d : SchemeTowerOver X) (I I' : X.IdealSheafData)
    (h : I.comap (d.proj 0) = I'.comap (d.proj 0)) (m t : ℕ) :
    d.ideal_transform_tower I m t = d.ideal_transform_tower I' m t := by
  induction t with
  | zero =>
    rw [ideal_transform_tower_zero, ideal_transform_tower_zero, ← d.proj_zero_1]
    exact h
  | succ t ih =>
    rw [tower_transform_step, tower_transform_step, ih]

theorem tower_transform_list_congr {X : Scheme.{u}} (d : SchemeTowerOver X) (E E' : List X.IdealSheafData)
    (h : List.map (fun D => D.comap (d.proj 0)) E = List.map (fun D => D.comap (d.proj 0)) E')
    (t : ℕ) :
    d.transform_ideal_list_2 E t = d.transform_ideal_list_2 E' t := by
  induction t with
  | zero =>
    rw [transform_list_zero, transform_list_zero, ← d.proj_zero_1]
    exact h
  | succ t ih =>
    rw [boundary_succ, boundary_succ, ih]

theorem controlled_transform_factorization {X : Scheme.{u}} (d : SchemeTowerOver X)
    (K A : X.IdealSheafData) (m l t : ℕ)
    (h_loc_21380 : ideal_sheaf_condition_3 (pullback_ideal_sheaf (d.map t) (d.center t)))
    (hK : ∃ B : (d.obj (t + 1)).IdealSheafData,
      pullback_ideal_sheaf (d.map t) (d.center t) ^ (m - l) * B =
        (d.ideal_transform_tower K (m - l) t).comap (d.map t))
    (hA : ∃ B : (d.obj (t + 1)).IdealSheafData,
      pullback_ideal_sheaf (d.map t) (d.center t) ^ m * B = (d.ideal_transform_tower A m t).comap (d.map t))
    (hle : d.ideal_transform_tower K (m - l) t ^ m ≤ d.ideal_transform_tower A m t ^ (m - l)) :
    d.ideal_transform_tower K (m - l) (t + 1) ^ m ≤ d.ideal_transform_tower A m (t + 1) ^ (m - l) := by
  have hKs := d.ideal_transform_comparison K (m - l) t hK
  have hAs := d.ideal_transform_comparison A m t hA
  have hcomap : (d.ideal_transform_tower K (m - l) t ^ m).comap (d.map t) ≤
      (d.ideal_transform_tower A m t ^ (m - l)).comap (d.map t) :=
    Scheme.IdealSheafData.comap_mono _ hle
  rw [Scheme.IdealSheafData.comap_pow, Scheme.IdealSheafData.comap_pow, ← hKs, ← hAs,
    mul_pow, mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm (m - l) m] at hcomap
  exact (h_loc_21380.pow (m * (m - l))).ideal_mul_le_mul_cancel_left hcomap

end SchemeTowerOver

theorem order_locus_subset_of_pow_le (k : Type u) [Field k] [CharZero k]
    {Y : Scheme.{u}} (p : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (K A : Y.IdealSheafData) (l m : ℕ) (hlm : l < m) (h : K ^ m ≤ A ^ (m - l)) :
    order_at_least_locus A m ⊆ order_at_least_locus K (m - l) := by
  intro x hx
  rw [mem_order_at_least_locus] at hx
  rw [mem_order_at_least_locus]
  have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (by omega)
  have hml : 1 ≤ m - l := by omega
  have h1 : ideal_order_at (A ^ (m - l)) x ≤ ideal_order_at (K ^ m) x := ideal_order_antitone_2 h x
  rw [ideal_order_pow k p A (m - l) x, ideal_order_pow k p K m x] at h1
  have h2 : ((m - l : ℕ) : ℕ∞) * ((m : ℕ) : ℕ∞) ≤ ((m - l : ℕ) : ℕ∞) * ideal_order_at A x :=
    (enat_mul_le_mul_iff hml m (ideal_order_at A x)).mpr hx
  have h3 : ((m : ℕ) : ℕ∞) * ((m - l : ℕ) : ℕ∞) ≤ ((m : ℕ) : ℕ∞) * ideal_order_at K x := by
    calc ((m : ℕ) : ℕ∞) * ((m - l : ℕ) : ℕ∞)
        = ((m - l : ℕ) : ℕ∞) * ((m : ℕ) : ℕ∞) := mul_comm _ _
      _ ≤ ((m - l : ℕ) : ℕ∞) * ideal_order_at A x := h2
      _ ≤ ((m : ℕ) : ℕ∞) * ideal_order_at K x := h1
  exact (enat_mul_le_mul_iff hm (m - l) (ideal_order_at K x)).mp h3

theorem comap_bounded_sup {Y Y' : Scheme.{u}} (f : Y' ⟶ Y) (n : ℕ) (G : ℕ → Y.IdealSheafData) :
    (⨆ l ≤ n, G l).comap f = ⨆ l ≤ n, (G l).comap f := by
  induction n with
  | zero => rw [i_sup_le_zero, i_sup_le_zero]
  | succ n ih =>
    rw [Nat.iSup_le_succ, Nat.iSup_le_succ, Scheme.IdealSheafData.comap_sup, ih]

theorem mem_support_bounded_sup {Y : Scheme.{u}} (n : ℕ) (G : ℕ → Y.IdealSheafData) (y : Y)
    (h : ∀ l ≤ n, y ∈ (G l).support) : y ∈ (⨆ l ≤ n, G l).support := by
  revert h
  induction n with
  | zero =>
    intro h
    rw [i_sup_le_zero]
    exact h 0 le_rfl
  | succ n ih =>
    intro h
    rw [Nat.iSup_le_succ, mem_support_iff_stalk_le_maximal_ideal, ideal_stalk_sup]
    refine sup_le ?_ ?_
    · exact (mem_support_iff_stalk_le_maximal_ideal _ _).mp
        (ih fun l hl => h l (hl.trans (Nat.le_succ n)))
    · exact (mem_support_iff_stalk_le_maximal_ideal _ _).mp (h (n + 1) le_rfl)

namespace SchemeGeometry

variable (hres : scheme_resolution_property_3.{u}) (hno : noetherian_of_ideal_morphism_condition.{u})
    (T : SchemeOverField.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ)
    (hj : j < T.boundary.length) (I₀ : T.scheme.IdealSheafData)
    (E₀ : List T.scheme.IdealSheafData) (s : (replace_boundary_data T j hj I₀ E₀).UltrafilterSpecialization)
    (hpr : (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver.admissible_scheme_tower)

noncomputable abbrev replacement_morphism : (replace_boundary_data T j hj I₀ E₀).scheme ⟶ T.scheme :=
  (T.boundary.get ⟨j, hj⟩).subschemeι

noncomputable abbrev boundary_step_structure_map (t : ℕ) :
    (resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).obj t ⟶ Spec (CommRingCat.of T.base) :=
  (resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).proj t ≫ T.structure_morphism_to_spec

noncomputable abbrev resolved_boundary_ideal [AlgebraicGeometry.LocallyOfFiniteType T.structure_morphism_to_spec]
    (l t : ℕ) : ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).obj t).IdealSheafData :=
  (resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).ideal_transform_tower
    (iterate_ideal_sheaf_1 T.base T.structure_morphism_to_spec l I₀) (T.mult - l) t

theorem boundary_step_proj (t : ℕ) :
    boundary_resolution_step hres hno T j hj I₀ E₀ s hpr t ≫ (resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).proj t =
      s.structure_morphism_to_spec t ≫ replacement_morphism T j hj I₀ E₀ := by
  induction t with
  | zero =>
    have h0 : (resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).isoZero = Iso.refl T.scheme :=
      closed_immersion_center_compatibility (T.boundary.get ⟨j, hj⟩).subschemeι
        (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver hres hno hpr
    rw [SchemeTowerOver.proj_zero_1, h0, boundary_resolution_zero, IdealBoundarySequence.structure_morphism_zero, Iso.refl_hom]
    exact Category.comp_id _
  | succ t ih =>
    have is_unit_of_matrix_base_change := boundary_step_map_eq_comp hres hno T j hj I₀ E₀ s hpr t
    have h_loc_4400 : s.transition_map t ≫ s.structure_morphism_to_spec t = s.structure_morphism_to_spec (t + 1) := by
      rw [BlowupSequence_1.transition_map_eq_descend]
      exact BlowupSequence_1.transition_comp_structure_morphism s.toBlowupSequence_1 (Nat.le_succ t)
    have e1 : boundary_resolution_step hres hno T j hj I₀ E₀ s hpr (t + 1) ≫
          (resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).proj (t + 1) =
        boundary_resolution_step hres hno T j hj I₀ E₀ s hpr (t + 1) ≫
          ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).map t ≫
            (resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).proj t) :=
      congrArg (fun f => boundary_resolution_step hres hno T j hj I₀ E₀ s hpr (t + 1) ≫ f)
        (SchemeTowerOver.proj_succ (resolve_boundary_step hres hno T j hj I₀ E₀ s hpr) t)
    have e2 : boundary_resolution_step hres hno T j hj I₀ E₀ s hpr (t + 1) ≫
          ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).map t ≫
            (resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).proj t) =
        (boundary_resolution_step hres hno T j hj I₀ E₀ s hpr (t + 1) ≫
          (resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).map t) ≫
            (resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).proj t :=
      (Category.assoc _ _ _).symm
    have spe_100 : (boundary_resolution_step hres hno T j hj I₀ E₀ s hpr (t + 1) ≫
          (resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).map t) ≫
            (resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).proj t =
        (s.transition_map t ≫ boundary_resolution_step hres hno T j hj I₀ E₀ s hpr t) ≫
          (resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).proj t :=
      congrArg (fun f => f ≫ (resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).proj t) is_unit_of_matrix_base_change
    have finite_prime_condition_of_max_valuation_diff : (s.transition_map t ≫ boundary_resolution_step hres hno T j hj I₀ E₀ s hpr t) ≫
          (resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).proj t =
        s.transition_map t ≫ (boundary_resolution_step hres hno T j hj I₀ E₀ s hpr t ≫
          (resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).proj t) :=
      Category.assoc _ _ _
    have integral_polynomial_hypothesis_of_aux_conditions : s.transition_map t ≫ (boundary_resolution_step hres hno T j hj I₀ E₀ s hpr t ≫
          (resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).proj t) =
        s.transition_map t ≫ (s.structure_morphism_to_spec t ≫ replacement_morphism T j hj I₀ E₀) :=
      congrArg (fun f => s.transition_map t ≫ f) ih
    have eval_zero_combination_eq_sq : s.transition_map t ≫ (s.structure_morphism_to_spec t ≫ replacement_morphism T j hj I₀ E₀) =
        (s.transition_map t ≫ s.structure_morphism_to_spec t) ≫ replacement_morphism T j hj I₀ E₀ :=
      (Category.assoc _ _ _).symm
    have h_loc_14860 : (s.transition_map t ≫ s.structure_morphism_to_spec t) ≫ replacement_morphism T j hj I₀ E₀ =
        s.structure_morphism_to_spec (t + 1) ≫ replacement_morphism T j hj I₀ E₀ :=
      congrArg (fun f => f ≫ replacement_morphism T j hj I₀ E₀) h_loc_4400
    exact e1.trans (e2.trans (spe_100.trans (finite_prime_condition_of_max_valuation_diff.trans (integral_polynomial_hypothesis_of_aux_conditions.trans (eval_zero_combination_eq_sq.trans h_loc_14860)))))

end SchemeGeometry

end SchemeGeometry_7

end
