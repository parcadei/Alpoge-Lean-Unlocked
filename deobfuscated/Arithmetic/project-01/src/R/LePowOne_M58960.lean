import Mathlib
import R.TransitionIsBlowup_M98547
import R.IdealSheafPullbackEqComap_M66304
import R.SmoothCompOfCenterCondition_M40120
import R.LaurentCoefficientBound_M09965
import R.EtaleCoordinateChart_M97060
import R.IdealBoundaryOfSmoothCenter_M97966
import R.MemOrderAtLeastLocus_M29553
import R.ExistsAffineOpenNeighborhood_M95754
import R.SmoothPullbackDifferentialIdeal_M29073
import R.MatrixMeasureMulLe_M80962
import R.StableUnderBaseChangedEndomorphism_M91027
import R.ResolutionStepOfSmooth_M49351
import R.IdealSpecializationAxioms_M37858
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.SchemeOverField_M99152
import R.StructureMorphismZero_M25883
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry_7

def boundary_sequence_property : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (X X₁ : Scheme.{u})
      (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
      [AlgebraicGeometry.LocallyOfFiniteType p]
      (π : X₁ ⟶ X) (Z : X.IdealSheafData) (E : List X.IdealSheafData),
      boundary_resolution_condition p Z E → ideal_morphism_condition π Z →
      ∀ [AlgebraicGeometry.IsLocallyNoetherian X₁] [AlgebraicGeometry.Smooth (π ≫ p)]
        [AlgebraicGeometry.LocallyOfFiniteType (π ≫ p)]
        (A : X.IdealSheafData) (μ : ℕ), 1 ≤ μ → A ≤ Z ^ μ →
      ∀ A₁ : X₁.IdealSheafData,
        pullback_ideal_sheaf π Z ^ μ * A₁ = A.comap π →
        (ideal_sheaf_transform k p A μ).comap π ≤
          pullback_ideal_sheaf π Z * ideal_sheaf_transform k (π ≫ p) A₁ μ

theorem boundary_sequence_stage_structure {k : Type u} [Field k] {V : Scheme.{u}}
    {q : V ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.Smooth q] {A : V.IdealSheafData}
    {μ : ℕ} {E : List V.IdealSheafData} (u : IdealBoundarySequence q A μ E) (i : ℕ)
    (hi : i ≤ u.length) : AlgebraicGeometry.Smooth (u.structure_morphism_to_spec i ≫ q) := by
  revert hi
  induction i with
  | zero =>
    intro _
    have h0 : u.structure_morphism_to_spec 0 ≫ q = u.isoZero.hom ≫ q := by
      rw [BlowupSequence_1.structure_morphism_zero]
    rw [h0]
    infer_instance
  | succ j ih =>
    intro hj1
    have hj : j < u.length := hj1
    have := ih hj.le
    have hsucc : u.structure_morphism_to_spec (j + 1) ≫ q = u.transition_map j ≫ (u.structure_morphism_to_spec j ≫ q) := by
      rw [BlowupSequence_1.structure_morphism_succ_1, Category.assoc]
    rw [hsucc]
    exact smooth_comp_of_center_condition (u.boundary_open_subscheme_property j hj) (u.transition_is_blowup j hj)

private theorem le_pow_one {X : Scheme.{u}} {b Z : X.IdealSheafData} (h : b ≤ Z) :
    b ≤ Z ^ 1 := by
  rw [pow_one]; exact h

private theorem ideal_morphism_condition_congr {k : Type u} [Field k] {X : Scheme.{u}}
    (p p' : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType p] [AlgebraicGeometry.LocallyOfFiniteType p']
    (hp : p = p') (I J : X.IdealSheafData) (hI : I = J) (m : ℕ) :
    ideal_sheaf_transform k p I m = ideal_sheaf_transform k p' J m := by
  subst hp
  subst hI
  rfl

namespace IdealBoundarySequence

def noetherian_boundary_tower {k : Type u} [Field k] {V : Scheme.{u}}
    {q : V ⟶ Spec (CommRingCat.of k)} {A : V.IdealSheafData} {μ : ℕ}
    {E : List V.IdealSheafData} (u : IdealBoundarySequence q A μ E)
    (hN : ∀ j : ℕ, j ≤ u.length → AlgebraicGeometry.IsLocallyNoetherian (u.extend_by_product j))
    (i : ℕ) (hi : i < u.length) (b : (u.extend_by_product i).IdealSheafData) (hb : b ≤ u.center i) :
    (u.extend_by_product (i + 1)).IdealSheafData :=
  haveI : AlgebraicGeometry.IsLocallyNoetherian (u.extend_by_product (i + 1)) := hN (i + 1) hi
  controlled_transform (u.transition_map i) (u.center i) b 1 (u.transition_is_blowup i hi)
    (le_pow_one hb)

theorem boundary_sequence_local_noetherian_step {k : Type u} [Field k] {V : Scheme.{u}}
    {q : V ⟶ Spec (CommRingCat.of k)} {A : V.IdealSheafData} {μ : ℕ}
    {E : List V.IdealSheafData} (u : IdealBoundarySequence q A μ E)
    (hN : ∀ j : ℕ, j ≤ u.length → AlgebraicGeometry.IsLocallyNoetherian (u.extend_by_product j))
    (i : ℕ) (hi : i < u.length) (b : (u.extend_by_product i).IdealSheafData) (hb : b ≤ u.center i) :
    pullback_ideal_sheaf (u.transition_map i) (u.center i) * u.noetherian_boundary_tower hN i hi b hb =
      b.comap (u.transition_map i) := by
  have : AlgebraicGeometry.IsLocallyNoetherian (u.extend_by_product (i + 1)) := hN (i + 1) hi
  have h := exceptional_pow_mul_controlled_transform (u.transition_map i) (u.center i) b 1
    (u.transition_is_blowup i hi) (le_pow_one hb)
  rw [pow_one] at h
  exact h

theorem boundary_sequence_noetherian_induction {k : Type u} [Field k] {V : Scheme.{u}}
    {q : V ⟶ Spec (CommRingCat.of k)} {A : V.IdealSheafData} {μ : ℕ}
    {E : List V.IdealSheafData} (u : IdealBoundarySequence q A μ E)
    (hN : ∀ j : ℕ, j ≤ u.length → AlgebraicGeometry.IsLocallyNoetherian (u.extend_by_product j))
    (i : ℕ) (hi : i < u.length) (b : (u.extend_by_product i).IdealSheafData) (hb : b ≤ u.center i)
    (c : (u.extend_by_product (i + 1)).IdealSheafData)
    (hc : pullback_ideal_sheaf (u.transition_map i) (u.center i) * c = b.comap (u.transition_map i)) :
    c = u.noetherian_boundary_tower hN i hi b hb := by
  have : AlgebraicGeometry.IsLocallyNoetherian (u.extend_by_product (i + 1)) := hN (i + 1) hi
  have h : pullback_ideal_sheaf (u.transition_map i) (u.center i) ^ 1 * c = b.comap (u.transition_map i) := by
    rw [pow_one]; exact hc
  exact eq_controlled_transform (u.transition_map i) (u.center i) b 1 (u.transition_is_blowup i hi)
    (le_pow_one hb) c h

theorem boundary_sequence_of_square_condition {k : Type u} [Field k] [CharZero k]
    {V : Scheme.{u}} {q : V ⟶ Spec (CommRingCat.of k)} {A : V.IdealSheafData} {μ : ℕ}
    {E : List V.IdealSheafData} (exists_square_parameter_configuration : boundary_sequence_property.{u})
    (u : IdealBoundarySequence q A μ E) (hμ : 1 ≤ μ)
    (hN : ∀ j : ℕ, j ≤ u.length → AlgebraicGeometry.IsLocallyNoetherian (u.extend_by_product j))
    (i : ℕ) (hi : i < u.length)
    [AlgebraicGeometry.Smooth (u.structure_morphism_to_spec i ≫ q)]
    [AlgebraicGeometry.LocallyOfFiniteType (u.structure_morphism_to_spec i ≫ q)]
    [AlgebraicGeometry.Smooth (u.structure_morphism_to_spec (i + 1) ≫ q)]
    [AlgebraicGeometry.LocallyOfFiniteType (u.structure_morphism_to_spec (i + 1) ≫ q)]
    (b : (u.extend_by_product i).IdealSheafData) (hb : b ≤ u.center i)
    (dedekind_bound_of_eliminant : b ≤ ideal_sheaf_transform k (u.structure_morphism_to_spec i ≫ q) (u.ideal i) μ) :
    u.noetherian_boundary_tower hN i hi b hb ≤
      ideal_sheaf_transform k (u.structure_morphism_to_spec (i + 1) ≫ q) (u.ideal (i + 1)) μ := by
  have : AlgebraicGeometry.IsLocallyNoetherian (u.extend_by_product (i + 1)) := hN (i + 1) hi
  have h_loc_20502 : u.transition_map i ≫ (u.structure_morphism_to_spec i ≫ q) = u.structure_morphism_to_spec (i + 1) ≫ q := by
    rw [← Category.assoc, ← BlowupSequence_1.structure_morphism_succ_1]
  have : AlgebraicGeometry.Smooth (u.transition_map i ≫ (u.structure_morphism_to_spec i ≫ q)) := by
    rw [h_loc_20502]; infer_instance
  have : AlgebraicGeometry.LocallyOfFiniteType (u.transition_map i ≫ (u.structure_morphism_to_spec i ≫ q)) := by
    rw [h_loc_20502]; infer_instance
  have h_loc_241 : u.ideal i ≤ u.center i ^ μ :=
    ideal_boundary_of_smooth_center (u.structure_morphism_to_spec i ≫ q) (u.center i) (u.ideal i) (u.boundary i)
      (u.boundary_open_subscheme_property i hi) μ (u.invariant_boundary_lt_eq i hi)
  have h_loc_3723 := exists_square_parameter_configuration k (u.extend_by_product i) (u.extend_by_product (i + 1)) (u.structure_morphism_to_spec i ≫ q) (u.transition_map i)
    (u.center i) (u.boundary i) (u.boundary_open_subscheme_property i hi) (u.transition_is_blowup i hi)
    (u.ideal i) μ hμ h_loc_241 (u.ideal (i + 1)) (u.boundary_index_lt_1 i hi)
  have hM : ideal_sheaf_transform k (u.transition_map i ≫ (u.structure_morphism_to_spec i ≫ q)) (u.ideal (i + 1)) μ =
      ideal_sheaf_transform k (u.structure_morphism_to_spec (i + 1) ≫ q) (u.ideal (i + 1)) μ :=
    ideal_morphism_condition_congr _ _ h_loc_20502 _ _ rfl μ
  rw [hM] at h_loc_3723
  have h1 : pullback_ideal_sheaf (u.transition_map i) (u.center i) * u.noetherian_boundary_tower hN i hi b hb =
      b.comap (u.transition_map i) := boundary_sequence_local_noetherian_step u hN i hi b hb
  have hF : ideal_sheaf_condition_3 (pullback_ideal_sheaf (u.transition_map i) (u.center i)) :=
    ((smooth_condition_iff (u.transition_map i ≫ (u.structure_morphism_to_spec i ≫ q)) _).1
      (pullback_ideal_over_field (u.boundary_open_subscheme_property i hi) (u.transition_is_blowup i hi))).1
  refine hF.ideal_mul_le_mul_cancel_left ?_
  rw [h1]
  exact le_trans (Scheme.IdealSheafData.comap_mono (u.transition_map i) dedekind_bound_of_eliminant) h_loc_3723

end IdealBoundarySequence

private def truncate_boundary_sequence {k : Type u} [Field k] {V : Scheme.{u}}
    {q : V ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType q]
    {A' : V.IdealSheafData} {μ : ℕ} {E' : List V.IdealSheafData}
    (u : IdealBoundarySequence q A' μ E')
    (hN : ∀ i : ℕ, i ≤ u.length → AlgebraicGeometry.IsLocallyNoetherian (u.extend_by_product i)) :
    ∀ i : ℕ, (u.extend_by_product i).IdealSheafData := fun i =>
  Nat.rec (motive := fun j => (u.extend_by_product j).IdealSheafData)
    ((ideal_sheaf_transform k q A' μ).comap u.isoZero.hom)
    (fun j exists_alg_equiv_of_fixed_values =>
      if h : j + 1 ≤ u.length then
        @ideal_sheaf_quotient (u.extend_by_product (j + 1)) (hN (j + 1) h) (exists_alg_equiv_of_fixed_values.comap (u.transition_map j))
          (pullback_ideal_sheaf (u.transition_map j) (u.center j))
      else ⊤) i

private theorem finite_type_boundary_sequence_property {k : Type u} [Field k] {V : Scheme.{u}}
    {q : V ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType q]
    {A' : V.IdealSheafData} {μ : ℕ} {E' : List V.IdealSheafData}
    (u : IdealBoundarySequence q A' μ E')
    (hN : ∀ i : ℕ, i ≤ u.length → AlgebraicGeometry.IsLocallyNoetherian (u.extend_by_product i)) (i : ℕ) :
    truncate_boundary_sequence u hN (i + 1) =
      if h : i + 1 ≤ u.length then
        @ideal_sheaf_quotient (u.extend_by_product (i + 1)) (hN (i + 1) h)
          ((truncate_boundary_sequence u hN i).comap (u.transition_map i))
          (pullback_ideal_sheaf (u.transition_map i) (u.center i))
      else ⊤ := rfl

private def boundary_stage_data {k : Type u} [Field k] {V : Scheme.{u}}
    {q : V ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.Smooth q]
    {A' : V.IdealSheafData} {μ : ℕ} {E' : List V.IdealSheafData}
    (u : IdealBoundarySequence q A' μ E') (i : ℕ) (hi : i ≤ u.length) : (u.extend_by_product i).IdealSheafData :=
  haveI := boundary_sequence_stage_structure u i hi
  ideal_sheaf_transform k (u.structure_morphism_to_spec i ≫ q) (u.ideal i) μ

theorem boundary_criterion_of_square_condition (h : boundary_sequence_property.{u}) :
    ideal_resolution_property_1.{u} := by
  intro k _ _ V q _ _ A' μ hμ E' u hN center_eq_comap_1
  have cont_diff_at_smul_fderiv_apply : ∀ i : ℕ, i ≤ u.length → AlgebraicGeometry.Smooth (u.structure_morphism_to_spec i ≫ q) :=
    fun i hi => boundary_sequence_stage_structure u i hi
  have h_loc_21380 : ∀ i : ℕ, i < u.length →
      ideal_sheaf_condition_3 (pullback_ideal_sheaf (u.transition_map i) (u.center i)) := by
    intro i hi
    have := cont_diff_at_smul_fderiv_apply i hi.le
    exact ((smooth_condition_iff (u.transition_map i ≫ (u.structure_morphism_to_spec i ≫ q)) _).1
      (pullback_ideal_over_field (u.boundary_open_subscheme_property i hi) (u.transition_is_blowup i hi))).1
  have h_loc_23425 : ∀ i : ℕ, (hi : i < u.length) →
      truncate_boundary_sequence u hN i ≤ boundary_stage_data u i hi.le → truncate_boundary_sequence u hN i ≤ u.center i := by
    intro i hi hM
    have := cont_diff_at_smul_fderiv_apply i hi.le
    refine center_eq_comap_1 i hi (truncate_boundary_sequence u hN i) ?_
    have h1 : (((u.center i).support : Set ↥(u.extend_by_product i))) ⊆ order_at_least_locus (u.ideal i) μ :=
      u.invariant_boundary_lt_eq i hi
    have h2 : (((boundary_stage_data u i hi.le).support : Set ↥(u.extend_by_product i))) = order_at_least_locus (u.ideal i) μ := by
      show (((ideal_sheaf_transform k (u.structure_morphism_to_spec i ≫ q) (u.ideal i) μ).support :
        Set ↥(u.extend_by_product i))) = _
      rw [ideal_transform_eq_iterate]
      exact support_iterate_eq_order_locus k (u.structure_morphism_to_spec i ≫ q) (u.ideal i) hμ
    have h3 : (((boundary_stage_data u i hi.le).support : Set ↥(u.extend_by_product i))) ⊆
        (((truncate_boundary_sequence u hN i).support : Set ↥(u.extend_by_product i))) := by
      exact_mod_cast Scheme.IdealSheafData.support_antitone hM
    rw [h2] at h3
    exact fun x hx => h3 (h1 hx)
  have heq' : ∀ i : ℕ, i < u.length → truncate_boundary_sequence u hN i ≤ u.center i →
      pullback_ideal_sheaf (u.transition_map i) (u.center i) * truncate_boundary_sequence u hN (i + 1) =
        (truncate_boundary_sequence u hN i).comap (u.transition_map i) := by
    intro i hi hb
    have hi' : i + 1 ≤ u.length := hi
    have : AlgebraicGeometry.IsLocallyNoetherian (u.extend_by_product (i + 1)) := hN (i + 1) hi'
    have hI : (truncate_boundary_sequence u hN i).comap (u.transition_map i) ≤
        pullback_ideal_sheaf (u.transition_map i) (u.center i) ^ 1 :=
      comap_le_pullback_pow (u.transition_map i) (le_pow_one hb)
    rw [pow_one] at hI
    have hc : truncate_boundary_sequence u hN (i + 1) =
        @ideal_sheaf_quotient (u.extend_by_product (i + 1)) (hN (i + 1) hi')
          ((truncate_boundary_sequence u hN i).comap (u.transition_map i))
          (pullback_ideal_sheaf (u.transition_map i) (u.center i)) := by
      rw [finite_type_boundary_sequence_property, dif_pos hi']
    rw [hc]
    exact (h_loc_21380 i hi).mul_ideal_quotient_eq hI
  have main : ∀ i : ℕ, (hi : i ≤ u.length) → truncate_boundary_sequence u hN i ≤ boundary_stage_data u i hi := by
    intro i
    induction i with
    | zero =>
      intro hi
      have := cont_diff_at_smul_fderiv_apply 0 hi
      have : AlgebraicGeometry.Smooth u.isoZero.hom := inferInstance
      have : AlgebraicGeometry.Smooth (u.isoZero.hom ≫ q) := inferInstance
      show truncate_boundary_sequence u hN 0 ≤ ideal_sheaf_transform k (u.structure_morphism_to_spec 0 ≫ q) (u.ideal 0) μ
      have e1 : ideal_sheaf_transform k (u.structure_morphism_to_spec 0 ≫ q) (u.ideal 0) μ =
          ideal_sheaf_transform k (u.isoZero.hom ≫ q) (A'.comap u.isoZero.hom) μ :=
        ideal_morphism_condition_congr _ _ (by rw [BlowupSequence_1.structure_morphism_zero]) _ _ u.eq_zero_of_pderiv_closed μ
      have e2 : ideal_sheaf_transform k (u.isoZero.hom ≫ q) (A'.comap u.isoZero.hom) μ =
          (ideal_sheaf_transform k q A' μ).comap u.isoZero.hom := by
        simp only [ideal_transform_eq_iterate]
        exact smooth_pullback_differential_ideal k q u.isoZero.hom (μ - 1) A'
      rw [e1, e2]
      exact le_rfl
    | succ j ih =>
      intro hj1
      have hj : j < u.length := hj1
      have h_loc_16660 := ih hj.le
      have hb := h_loc_23425 j hj h_loc_16660
      have hw : truncate_boundary_sequence u hN (j + 1) = u.noetherian_boundary_tower hN j hj (truncate_boundary_sequence u hN j) hb :=
        IdealBoundarySequence.boundary_sequence_noetherian_induction u hN j hj (truncate_boundary_sequence u hN j) hb
          (truncate_boundary_sequence u hN (j + 1)) (heq' j hj hb)
      have := cont_diff_at_smul_fderiv_apply j hj.le
      have := cont_diff_at_smul_fderiv_apply (j + 1) hj1
      rw [hw]
      exact IdealBoundarySequence.boundary_sequence_of_square_condition h u hμ hN j hj
        (truncate_boundary_sequence u hN j) hb h_loc_16660
  exact ⟨truncate_boundary_sequence u hN, rfl, fun i hi => heq' i hi (h_loc_23425 i hi (main i hi.le)),
    fun i hi => h_loc_23425 i hi (main i hi.le)⟩

end SchemeGeometry_7

end
