module

public import P.ExistsResidueSpecialization_M07125
public import P.ProjectivePairBound_M35418
public import P.FiniteFiberMapEqModification_M81457
public import P.FilterFamilyPointModification_M83911
public import P.IterateEqOfFiltrationAgreement_M18613
import P.WeightedConditionIffElimination_M73663
import P.CardOnePointTriple_M35781

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
open MetricCone Had_100

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
    [Algebra (ZMod p) K]
variable {M N : Fin_101.{0} K} {a : AdmissibleSubobjectAction (residue_linear_subgroup p) M} {b : AdmissibleSubobjectAction (residue_linear_subgroup p) N}
open Classical in
def projective_residue_value_3 (z : OnePoint (ZMod p) → M.F) (t : OnePoint K) : M.F :=
  finite_point_modification p (Finset.univ.map (exists_intermediate_field_with_indep_generators p)) (fun v => z (Function.invFun (exists_intermediate_field_with_indep_generators p) v)) t
def projective_family_weight_2 (z : OnePoint (ZMod p) → M.F) : ℝ := isi_100 (projective_residue_value_3 z OnePoint.infty)
namespace EquivariantVectorCovectorFamily
def star (X : EquivariantVectorCovectorFamily a) (l : ℝ≥0) (t : OnePoint K) : M.F := projective_residue_value_3 (fun s => l • X.change_box_modulus s) t
def S (X : EquivariantVectorCovectorFamily a) : ℝ := isi_100 (X.star 1 OnePoint.infty)
def equivariant_pair_condition (X : EquivariantVectorCovectorFamily a) : Prop :=
  isi_100 (X.star 1 OnePoint.infty) = (p - 1) * isi_100 (X.change_box_modulus OnePoint.infty)
def equivariant_pairing_2 (X : EquivariantVectorCovectorFamily a) : M.F := projective_residue_value_3 (fun s => X.F (projective_line_vector_1 s)) OnePoint.infty
def exists_aeval_compatible_specialization (X : EquivariantVectorCovectorFamily a) : ℝ := isi_100 X.equivariant_pairing_2 ^ 2
def field_tower_derivation_property_of_uniformity (X L : EquivariantVectorCovectorFamily a) : ℝ :=
  dist (((p : ℝ≥0) + 1) • X.change_box_modulus OnePoint.infty) ((2 : ℝ≥0) • L.change_box_modulus OnePoint.infty)
structure CompatibleThetaPair (X P : EquivariantVectorCovectorFamily a) : Prop where
  compat : theta_transformation_law X P
  place_outside : P.equivariant_pair_condition
  eq : X.S = field_tower_derivation_property_of_uniformity X P
end EquivariantVectorCovectorFamily

section coprime_plane_polynomial_conditions
omit [Infinite K] [CharP K p] [PerfectRing K p]
theorem inv_fun_apply_projective_lift (s : OnePoint (ZMod p)) : Function.invFun (exists_intermediate_field_with_indep_generators (K := K) p) (exists_intermediate_field_with_indep_generators p s) = s :=
    Function.leftInverse_invFun (exists_intermediate_field_with_indep_generators p).injective s

theorem map_representatives_univ : (Finset.univ.map (exists_intermediate_field_with_indep_generators (K := K) p)).card = p + 1 := by rw [Finset.card_map,
    Finset.card_univ, card_one_point_triple]

theorem sum_over_projective_representatives {A : Type*} [AddCommMonoid A] (f : OnePoint (ZMod p) → A) :
    ∑ v ∈ Finset.univ.map (exists_intermediate_field_with_indep_generators (K := K) p), f (Function.invFun (exists_intermediate_field_with_indep_generators p) v) = ∑ s, f s := by
  rw [Finset.sum_map]
  exact Finset.sum_congr rfl fun s _ => by rw [inv_fun_apply_projective_lift]

private theorem three_le_card_frame_image : 3 ≤ (Finset.univ.map (exists_intermediate_field_with_indep_generators (K := K) p)).card := by
  have := (Fact.out : p.Prime).two_le
  rw [map_representatives_univ]; omega

private theorem marked_fiber_card : ((Finset.univ.map (exists_intermediate_field_with_indep_generators (K := K) p)).card : ℝ) - 2 = p - 1 := by
  rw [map_representatives_univ]; push_cast; ring

private theorem frame_representative_reindex {z : OnePoint (ZMod p) → M.F} (ho : ∀ s t, s ≠ t → Mri_100.compatible_ring_filtrations (z s) (z t))
    {n : ℝ}
    (hn : ∀ s, isi_100 (z s) = n) : FiniteFiltrationConfiguration (Finset.univ.map (exists_intermediate_field_with_indep_generators p)) (fun v => z (Function.invFun (exists_intermediate_field_with_indep_generators
        p) v)) n := ⟨by simpa [inv_fun_apply_projective_lift] using ho, by simpa [inv_fun_apply_projective_lift] using hn⟩

private theorem EquivariantVectorCovectorFamily.change_box_modulus_integrality (X : EquivariantVectorCovectorFamily a) : FiniteFiltrationConfiguration (Finset.univ.map (exists_intermediate_field_with_indep_generators p))
    (fun v => X.change_box_modulus (Function.invFun (exists_intermediate_field_with_indep_generators p) v)) (isi_100 (X.change_box_modulus OnePoint.infty)) := frame_representative_reindex (fun _
        _ h => X.compatible_pair_of_ne_1 h) fun s => X.equivariant_modulus_invariant s OnePoint.infty

end coprime_plane_polynomial_conditions
theorem projective_weight_reindex (z : OnePoint (ZMod p) → M.F) :
    projective_family_weight_2 z = isi_100 (linear_relation_space p (Finset.univ.map (exists_intermediate_field_with_indep_generators p)) fun v => z (Function.invFun (exists_intermediate_field_with_indep_generators p) v)) := (finite_modification_invariant
        p _ _ OnePoint.infty).symm

theorem rank_transfer_of_unit_bound (φ : M.toint_102.Hom N.toint_102) (h : ∀ A : M.Sub Unit, Fin_101.eta_100 (M := N) (φ.app Unit A) =
    Fin_101.eta_100 A)
    (z : OnePoint (ZMod p) → M.F) : projective_family_weight_2 (fun s => Fin_101.map_mem_cone_of_maps_generators φ h (z s)) = projective_family_weight_2 z := by
  simp only [projective_family_weight_2, projective_residue_value_3]
  rw [measure_hom_of_singleton_bounds]
  set x := finite_point_modification p (Finset.univ.map (exists_intermediate_field_with_indep_generators (K := K) p)) (fun v => z (Function.invFun (exists_intermediate_field_with_indep_generators p) v))
      OnePoint.infty
  exact (Mri_100.pairing_le_and_norm_eq _ _ _ x x).2

theorem projective_weight_smul (γ : GL (Fin 2) (ZMod p)) (z : OnePoint (ZMod p) → M.F) : projective_family_weight_2 (fun s => z (γ • s)) =
    projective_family_weight_2 z := by
  classical
  set h_loc_13039 := (γ⁻¹).map (algebraMap (ZMod p) K) with h_mem_88
  have hr : ∀ s, exists_intermediate_field_with_indep_generators (K := K) p (γ⁻¹ • s) = h_loc_13039 • exists_intermediate_field_with_indep_generators p s := fun s => OnePoint.map_smul _ γ⁻¹ s
  have hN : (Finset.univ.map (exists_intermediate_field_with_indep_generators (K := K) p)).image (h_loc_13039 • ·) = Finset.univ.map (exists_intermediate_field_with_indep_generators p) := by
    rw [Finset.map_eq_image, Finset.image_image]
    have e : ((h_loc_13039 • ·) ∘ exists_intermediate_field_with_indep_generators (K := K) p) = exists_intermediate_field_with_indep_generators p ∘ (γ⁻¹ • ·) := funext fun s => (hr s).symm
    rw [e, ← Finset.image_image, Finset.image_univ_of_surjective (MulAction.surjective γ⁻¹)]
  simp only [projective_family_weight_2, projective_residue_value_3]
  symm
  rw [← finite_point_modification_smul p _ (fun v => z (Function.invFun (exists_intermediate_field_with_indep_generators p) v)) OnePoint.infty h_loc_13039,
    finite_modification_basepoint_independent p _ _ (h_loc_13039 • OnePoint.infty) OnePoint.infty, hN]
  refine congrArg isi_100 (finite_point_modification_congr p _ _ _ _ fun v wed_100 => ?_)
  obtain ⟨s, -, rfl⟩ := Finset.mem_map.1 wed_100
  have e : h_loc_13039⁻¹ • exists_intermediate_field_with_indep_generators (K := K) p s = exists_intermediate_field_with_indep_generators p (γ • s) := by
    rw [h_mem_88, ← map_inv, inv_inv]; exact (OnePoint.map_smul _ γ s).symm
  simp only [e, inv_fun_apply_projective_lift]

theorem projective_weight_smul_1 (z : OnePoint (ZMod p) → M.F) : projective_family_weight_2 (fun s => (p : ℝ≥0) • z s) = p * projective_family_weight_2 z := by
  have h := rectification_map (p := p) (z := fun v => z (Function.invFun (exists_intermediate_field_with_indep_generators p) v)) (s := OnePoint.infty)
    (C := Finset.univ) (e := 1)
  simp only [pow_one] at h
  simp only [projective_family_weight_2, projective_residue_value_3]
  rw [finite_modification_basepoint_independent p _ _ OnePoint.infty (coordinate_derivative_of_simple_root p 1 OnePoint.infty), h, gauss_valuation_smul, NNReal.coe_natCast]

theorem EquivariantVectorCovectorFamily.size_eq_prime_power_product (X : EquivariantVectorCovectorFamily a) : X.S = projective_family_weight_2 X.change_box_modulus := by simp only [S, star, projective_family_weight_2, _root_.one_smul]

theorem EquivariantVectorCovectorFamily.local_tests_at_infinity (X : EquivariantVectorCovectorFamily a) : X.equivariant_pair_condition ↔ X.S = (p - 1) * isi_100 (X.change_box_modulus
    OnePoint.infty) := Iff.rfl

variable [IsAlgClosed K]
theorem projective_weight_le_transformed (hM : M.paired_integrals_eq_diagonal = 1) (d : Fin_101.MeasurePreservingSubmoduleMap M N) (z : OnePoint (ZMod p) → M.F) :
    projective_family_weight_2 z ≤ projective_family_weight_2 fun s => d.adjoint_sub_eq_smul_imaginary_unit (z s) := finite_modification_integrality p _ _ _ d _

theorem projective_weight_le_add_dist (hM : M.paired_integrals_eq_diagonal = 1) (z z' : OnePoint (ZMod p) → M.F) :
    projective_family_weight_2 z ≤ projective_family_weight_2 z' + ∑ s, dist (z s) (z' s) := by
  set A := finite_point_modification p (Finset.univ.map (exists_intermediate_field_with_indep_generators (K := K) p)) (fun v => z (Function.invFun (exists_intermediate_field_with_indep_generators p) v))
      OnePoint.infty
  set B := finite_point_modification p (Finset.univ.map (exists_intermediate_field_with_indep_generators (K := K) p)) (fun v => z' (Function.invFun (exists_intermediate_field_with_indep_generators p) v))
      OnePoint.infty
  have t : isi_100 A ≤ isi_100 B + dist A B := (dist_triangle A B 0).trans_eq (add_comm _ _)
  have l := dist_finite_modification_le p (Finset.univ.map (exists_intermediate_field_with_indep_generators (K := K) p)) (fun v => z (Function.invFun (exists_intermediate_field_with_indep_generators p) v))
    (fun v => z' (Function.invFun (exists_intermediate_field_with_indep_generators p) v)) OnePoint.infty
  rw [sum_over_projective_representatives (fun s => dist (z s) (z' s))] at l
  simp only [projective_family_weight_2, projective_residue_value_3]
  linarith

theorem projective_weight_sq_bound (hM : M.paired_integrals_eq_diagonal = 1) (z : OnePoint (ZMod p) → M.F) {n t : ℝ} (hn : ∀ s, isi_100
    (z s) ^ 2 = n)
    (ht : ∀ s s', s ≠ s' → matrix_family_bilinear_form (z s) (z s') = t) : projective_family_weight_2 z ^ 2 ≤ (p ^ 2 + 1) * n + 2 * p * t :=
        modification_norm_sq_equidistant (z := fun v => z (Function.invFun (exists_intermediate_field_with_indep_generators p) v)) map_representatives_univ
    (Fact.out : p.Prime).pos (by simpa [inv_fun_apply_projective_lift] using hn) (by simpa [inv_fun_apply_projective_lift] using ht) _

theorem family_weight_add_sq (hM : M.paired_integrals_eq_diagonal = 1) (z : OnePoint (ZMod p) → M.F) {n n' : M.F} (h : Mri_100.compatible_ring_filtrations
    n n')
    (hk : ∀ s, Mri_100.weighted_witt_matrix_condition n n' (z s)) (h0 : ∑ s, matrix_family_bilinear_form (z s) n = 0) :
    projective_family_weight_2 (fun s => z s ⊞₂ n) ^ 2 = projective_family_weight_2 z ^ 2 + (p + 1) ^ 2 * isi_100 n ^ 2 := by
  have hk' : ∀ v ∈ Finset.univ.map (exists_intermediate_field_with_indep_generators (K := K) p), Mri_100.weighted_witt_matrix_condition n n' (z (Function.invFun (exists_intermediate_field_with_indep_generators p)
      v)) :=
    fun v _ => hk _
  have e := finite_modification_add_smul p _ _ OnePoint.infty h hk' fun _ => 1
  simp only [one_smul, Finset.sum_const, nsmul_eq_mul, mul_one, map_representatives_univ] at e
  have i0 := bilinear_form_finite_modification h hk' OnePoint.infty
  rw [sum_over_projective_representatives (fun s => matrix_family_bilinear_form (z s) n), h0] at i0
  simp only [projective_family_weight_2, projective_residue_value_3]
  rw [e, norm_add_sq_1, matrix_family_bilinear_form_smul_right, i0, gauss_valuation_smul]
  push_cast
  ring

theorem projective_weight_smul_2 (hM : M.paired_integrals_eq_diagonal = 1) (z : OnePoint (ZMod p) → M.F) (ho : ∀ s t, s ≠ t → Mri_100.compatible_ring_filtrations (z s)
    (z t)) {n : ℝ}
    (hn : ∀ s, isi_100 (z s) = n) (h : (p - 1) * n ≤ projective_family_weight_2 z) : projective_family_weight_2 (fun s => (2 / ((p : ℝ≥0) + 1)) • z s)
        = 0 := by
  rw [projective_weight_reindex]
  refine (frame_representative_reindex ho hn).relation_norm_zero_at_critical_scale three_le_card_frame_image (by rw [marked_fiber_card, ← projective_weight_reindex]; exact h)
      ?_
  rw [map_representatives_univ]; push_cast; field_simp

namespace EquivariantVectorCovectorFamily
variable {X Y Z L : EquivariantVectorCovectorFamily a} (hM : M.paired_integrals_eq_diagonal = 1)
include hM
theorem star_eq_smul_star_one (X : EquivariantVectorCovectorFamily a) (l : ℝ≥0) (t) : X.star l t = (l • X).star 1 t := by simp only
    [star, change_box_modulus_smul_weight, _root_.one_smul]

theorem star_size_eq_smul (X : EquivariantVectorCovectorFamily a) (l : ℝ≥0) (t) : isi_100 (X.star l t) = (l • X).S := by
  rw [star_eq_smul_star_one hM, S, star, star, projective_residue_value_3, projective_residue_value_3, finite_modification_basepoint_independent p _ _ t OnePoint.infty]

theorem Eqv.star (h : Eqv X Y) (l t) : X.star l t = Y.star l t := by simp only [EquivariantVectorCovectorFamily.star, h.change_box_modulus]

theorem Eqv.S (h : Eqv X Y) : X.S = Y.S := by rw [EquivariantVectorCovectorFamily.S, EquivariantVectorCovectorFamily.S, Eqv.star hM h]

theorem coordinate_star (i : AdmissibleActionHom a b) (X : EquivariantVectorCovectorFamily a) (l t) : (X.coordinate_le_of_le i).star l t = i.adjoint_sub_eq_smul_imaginary_unit (X.star l t)
    := by
  simp only [star, projective_residue_value_3, change_box_modulus_map, AdmissibleActionHom.adjoint_sub_eq_smul_imaginary_unit, ← map_cone_smul]
  rw [measure_hom_of_singleton_bounds]

theorem coordinate_shift_preserves_space (i : AdmissibleActionHom a b) (X : EquivariantVectorCovectorFamily a) : (X.coordinate_le_of_le i).S = X.S := by
  rw [S, S, coordinate_star hM]
  exact map_preserves_integral_test i.hom (i.eta_100 Unit) _

theorem dual_expansion_preserves_base (X : EquivariantVectorCovectorFamily a) : X.exists_dual_coordinate_expansion.S = X.S := by
  obtain ⟨γ, hγ⟩ := exists_general_linear_box_action (K := K) (p := p)
  rw [size_eq_prime_power_product, size_eq_prime_power_product, show X.exists_dual_coordinate_expansion.change_box_modulus = fun s => X.change_box_modulus (γ • s) from funext (hγ X), projective_weight_smul]

theorem residue_specialization_preserves_base (X : EquivariantVectorCovectorFamily a) (ι) : (X.exists_residue_specialization ι).S = X.S := by
  obtain ⟨g, hg⟩ := action_change_box_modulus (a := a) ι
  rw [size_eq_prime_power_product, size_eq_prime_power_product, show (X.exists_residue_specialization ι).change_box_modulus = fun s => a.adjoint_sub_eq_smul_imaginary_unit g (X.change_box_modulus s) from funext (hg X)]
  exact rank_transfer_of_unit_bound _ _ _

theorem support_le_of_prescribed_local_factors {d : EquivariantSubobjectMap a b} {X' : EquivariantVectorCovectorFamily b} (h : d.PrescribedLocalFactors X X') : X.S ≤ X'.S := by
  rw [size_eq_prime_power_product, size_eq_prime_power_product, show X'.change_box_modulus = fun s => d.adjoint_sub_eq_smul_imaginary_unit (X.change_box_modulus s) from funext h.change_box_modulus]
  exact projective_weight_le_transformed hM d.toMeasurePreservingSubmoduleMap X.change_box_modulus

theorem derivation_lift_identity (X : EquivariantVectorCovectorFamily a) : X.exists_aeval_compatible_specialization = (p + 1) ^ 2 * isi_100 (X.f 0) ^ 2 / 2 + X.S ^ 2 := by
  have e : X.equivariant_pairing_2 = projective_residue_value_3 (fun s => X.change_box_modulus s ⊞₂ (1 / 2 : ℝ≥0) • X.V) OnePoint.infty := by
    rw [equivariant_pairing_2]; congr 1; funext s; exact (X.change_box_add_half s).1.symm
  have key := family_weight_add_sq hM X.change_box_modulus (X.compatible_vector_covector_pair.smul (1 / 2))
    (fun s => X.compatible_vector_covector_pair.weighted_matrix_condition_smul_1 ((theta_transformation_refl X).weighted_conditions_of_theta_law s).1 (1 / 2))
    (Finset.sum_eq_zero fun s _ => X.box_modulus_pairings_vanish s)
  rw [exists_aeval_compatible_specialization, e]
  change projective_family_weight_2 _ ^ 2 = _
  rw [key, ← size_eq_prime_power_product, gauss_valuation_smul, mul_pow, vector_value_square_eq_twice]
  push_cast
  ring

theorem generated_subring_le_iff (X : EquivariantVectorCovectorFamily a) : X.S ≤ (p - 1) * isi_100 (X.change_box_modulus OnePoint.infty) := by
  rw [size_eq_prime_power_product, projective_weight_reindex, ← marked_fiber_card (K := K)]
  exact X.change_box_modulus_integrality.weighted_pair_congr (by have := three_le_card_frame_image (K := K) (p := p); omega)

theorem score_le_add_dist_infty (X Y : EquivariantVectorCovectorFamily a) : X.S ≤ Y.S + (p + 1) * dist (X.change_box_modulus OnePoint.infty) (Y.change_box_modulus
    OnePoint.infty) := by
  rw [size_eq_prime_power_product, size_eq_prime_power_product]
  refine (projective_weight_le_add_dist hM X.change_box_modulus Y.change_box_modulus).trans_eq ?_
  rw [Finset.sum_congr rfl fun s _ => box_distance_independence X Y s OnePoint.infty, Finset.sum_const,
      Finset.card_univ,
    card_one_point_triple, nsmul_eq_mul]
  push_cast
  ring

theorem equivariant_family_weight_smul (X : EquivariantVectorCovectorFamily a) : ((p : ℝ≥0) • X).S = p * X.S := by
  rw [size_eq_prime_power_product, size_eq_prime_power_product, ← projective_weight_smul_1, show ((p : ℝ≥0) • X).change_box_modulus = fun s => (p : ℝ≥0) • X.change_box_modulus s from funext
      (change_box_modulus_smul_weight _ X)]

omit [IsAlgClosed K] hM in
theorem pairing_quadratic_formula (h : theta_transformation_law X L) : field_tower_derivation_property_of_uniformity X L ^ 2 =
    ((p + 1) ^ 2 * isi_100 (X.f 0) ^ 2 - 4 * (p + 1) * has_line_deriv_at_pairing X L + 4 * isi_100 (L.f 0) ^ 2) / 2 := by
  rw [field_tower_derivation_property_of_uniformity, dist_sq_eq_symm_integral, gauss_valuation_smul, gauss_valuation_smul, bilinear_form_smul_invariant, mul_pow, mul_pow, norm_sq_eq_add_of_orthogonal, norm_sq_eq_add_of_orthogonal,
    h.change_modulus_pairing_eq_half]
  push_cast
  ring

theorem equivariant_pair_condition.scaled_equivariant_component_eq_zero (h : L.equivariant_pair_condition) : ((2 / ((p : ℝ≥0) + 1)) • L).S = 0 := by
  rw [size_eq_prime_power_product, show ((2 / ((p : ℝ≥0) + 1)) • L).change_box_modulus = fun s => (2 / ((p : ℝ≥0) + 1)) • L.change_box_modulus s from
    funext (change_box_modulus_smul_weight _ L)]
  exact projective_weight_smul_2 hM L.change_box_modulus (fun _ _ hst => L.compatible_pair_of_ne_1 hst) (fun s => L.equivariant_modulus_invariant s OnePoint.infty)
    (by rw [← size_eq_prime_power_product]; exact h.ge)

theorem torsion_subspace_bound (X : EquivariantVectorCovectorFamily a) (h : L.equivariant_pair_condition) : X.S ≤ field_tower_derivation_property_of_uniformity X L := by
  have hc : ((p : ℝ≥0) + 1) * (2 / ((p : ℝ≥0) + 1)) = 2 := by field_simp
  refine (score_le_add_dist_infty hM X ((2 / ((p : ℝ≥0) + 1)) • L)).trans_eq ?_
  rw [h.scaled_equivariant_component_eq_zero hM, zero_add, field_tower_derivation_property_of_uniformity, change_box_modulus_smul_weight]
  conv_rhs => rw [← hc, ← _root_.smul_smul, MetricCone.dist_smul_smul]
  push_cast
  rfl

omit [IsAlgClosed K] hM in
private theorem equivariant_pair_condition.exists_extension_of_box_condition (h : X.equivariant_pair_condition) : ∃ w : scalar_extension_condition_1 p M, FiberDegreeCompatibility (Finset.univ.map
    (exists_intermediate_field_with_indep_generators p))
    (fun v => X.change_box_modulus (Function.invFun (exists_intermediate_field_with_indep_generators p) v)) (isi_100 (X.change_box_modulus OnePoint.infty)) w :=
        X.change_box_modulus_integrality.exists_extension_of_box_condition three_le_card_frame_image
    (by rw [marked_fiber_card, ← projective_weight_reindex, ← size_eq_prime_power_product]; exact h.ge)

theorem equivariant_pair_of_modulus_bound (h : (p - 1) * isi_100 (X.change_box_modulus OnePoint.infty) ≤ X.S) : X.equivariant_pair_condition :=
    le_antisymm (generated_subring_le_iff hM X) h

theorem equivariant_pair_of_infinity_bound (h : (p - 1) ^ 2 * isi_100 (X.change_box_modulus OnePoint.infty) ^ 2 ≤ X.S ^ 2) :
    X.equivariant_pair_condition := by
  have hp : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  refine equivariant_pair_of_modulus_bound hM ((pow_le_pow_iff_left₀ ?_ (show 0 ≤ X.S from matrix_norm_nonneg _) two_ne_zero).1
    (by rw [mul_pow]; exact h))
  exact mul_nonneg (by linarith) (matrix_norm_nonneg _)

open Classical in
theorem equivariant_pair_condition.prime_power_modulus_comparison (h : X.equivariant_pair_condition) (T : Finset (OnePoint (ZMod p))) (hT : T.card = 3) (s) :
    finite_point_modification p (T.map (exists_intermediate_field_with_indep_generators p)) (fun v => X.change_box_modulus (Function.invFun (exists_intermediate_field_with_indep_generators p) v)) (exists_intermediate_field_with_indep_generators p s) = X.change_box_modulus s := by
  obtain ⟨w, hw⟩ := h.exists_extension_of_box_condition
  have hT' : T.map (exists_intermediate_field_with_indep_generators p) ⊆ Finset.univ.map (exists_intermediate_field_with_indep_generators (K := K) p) := Finset.map_subset_map.2
      (Finset.subset_univ _)
  have hc : (T.map (exists_intermediate_field_with_indep_generators (K := K) p)).card = 3 := by rw [Finset.card_map, hT]
  rw [← finite_fiber_map_eq_modification, (hw.mono hT').linear_relation_space_eq_scaled_form (X.change_box_modulus_integrality.mono hT') (by omega), hc]
  have h1 : ((3 - 2 : ℕ) : ℝ≥0) = 1 := by norm_num
  rw [h1, _root_.one_smul, hw.exi_113 (Finset.mem_map_of_mem _ (Finset.mem_univ s)) (X.equivariant_modulus_invariant _ _),
      inv_fun_apply_projective_lift]

theorem equivariant_pair_condition.congr (h : X.equivariant_pair_condition) (e : Eqv X Y) : Y.equivariant_pair_condition := by
  unfold equivariant_pair_condition at *
  rwa [← Eqv.star hM e, ← e.change_box_modulus]

theorem equivariant_pair_smul_iff : ((p : ℝ≥0) • X).equivariant_pair_condition ↔ X.equivariant_pair_condition := by
  rw [local_tests_at_infinity, local_tests_at_infinity, equivariant_family_weight_smul hM, change_box_modulus_smul_weight, gauss_valuation_smul, NNReal.coe_natCast,
    show ((p : ℝ) - 1) * (p * isi_100 (X.change_box_modulus OnePoint.infty)) = p * ((p - 1) * isi_100 (X.change_box_modulus
        OnePoint.infty)) by ring,
    mul_right_inj' (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)]

theorem equivariant_pair_condition.equivariant_pair_smul_zpow (h : X.equivariant_pair_condition) (n : ℤ) : (((p : ℝ≥0) ^ n) • X).equivariant_pair_condition := by
  have hp : (p : ℝ≥0) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  induction n using Int.induction_on with
  | zero => rw [zpow_zero, EquivariantVectorCovectorFamily.one_smul_family]; exact h
  | succ k ih =>
    rw [zpow_add_one₀ hp, mul_comm, ← EquivariantVectorCovectorFamily.smul_smul_1]
    exact (equivariant_pair_smul_iff hM).2 ih
  | pred k ih =>
    refine (equivariant_pair_smul_iff hM).1 ?_
    rw [EquivariantVectorCovectorFamily.smul_smul_1, zpow_sub_one₀ hp, mul_comm, mul_assoc, inv_mul_cancel₀ hp, mul_one]
    exact ih

theorem zero_smul_equivariant (X : EquivariantVectorCovectorFamily a) : ((0 : ℝ≥0) • X).equivariant_pair_condition := by
  rw [local_tests_at_infinity, size_eq_prime_power_product, show ((0 : ℝ≥0) • X).change_box_modulus = fun _ => 0 from
    funext fun s => by rw [change_box_modulus_smul_weight, MetricCone.nnreal_zero_smul]]
  simp only [projective_family_weight_2, projective_residue_value_3, finite_point_modification_zero, prime_local_map_zero, mul_zero]

theorem equivariant_pair_condition.equivariant_family_limit {X : ℕ → EquivariantVectorCovectorFamily a} (h : ∀ n, (X n).equivariant_pair_condition)
    (hf : Tendsto (fun n => (X n).f 0) atTop (𝓝 (Y.f 0))) (hh : Tendsto (fun n => (X n).h 0) atTop
        (𝓝 (Y.h 0))) :
    Y.equivariant_pair_condition := by
  have hd : Tendsto (fun n => dist ((X n).change_box_modulus OnePoint.infty) (Y.change_box_modulus OnePoint.infty)) atTop (𝓝 0) :=
    squeeze_zero (fun _ => dist_nonneg) (fun n => dist_change_modulus_le _ _ _) (by
      simpa using ((tendsto_iff_dist_tendsto_zero.1 hf).add (tendsto_iff_dist_tendsto_zero.1
          hh)).div_const 2)
  have hS : Tendsto (fun n => (X n).S) atTop (𝓝 Y.S) := by
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_)
      (by simpa using hd.const_mul ((p : ℝ) + 1)))
    have a₂ := score_le_add_dist_infty hM Y (X n)
    rw [dist_comm] at a₂
    rw [Real.dist_eq, abs_sub_le_iff]
    constructor <;> linarith [score_le_add_dist_infty hM (X n) Y]
  exact tendsto_nhds_unique hS ((((tendsto_iff_dist_tendsto_zero.2 hd).dist
      tendsto_const_nhds).const_mul
    ((p : ℝ) - 1)).congr fun n => (h n).symm)

theorem equivariant_pair_condition.bound_of_prescribed_local_factors {d : EquivariantSubobjectMap a b} {X' : EquivariantVectorCovectorFamily b} (h : X.equivariant_pair_condition) (hd : d.PrescribedLocalFactors X X') :
    X'.equivariant_pair_condition := by
  refine equivariant_pair_of_modulus_bound (d.toMeasurePreservingSubmoduleMap.paired_integrals_eq_diagonal.trans hM) ?_
  rw [hd.change_box_modulus, EquivariantSubobjectMap.adjoint_sub_eq_smul_imaginary_unit, Fin_101.MeasurePreservingSubmoduleMap.integral_test_invariant_2]
  exact h.ge.trans (support_le_of_prescribed_local_factors hM hd)

theorem equivariant_pair_coordinate_iff (i : AdmissibleActionHom a b) : (X.coordinate_le_of_le i).equivariant_pair_condition ↔ X.equivariant_pair_condition := by
  rw [local_tests_at_infinity, local_tests_at_infinity, coordinate_shift_preserves_space hM, change_box_modulus_map, AdmissibleActionHom.adjoint_sub_eq_smul_imaginary_unit, map_preserves_integral_test i.hom (i.eta_100 Unit)]

theorem equivariant_pair_condition.exists_dual_coordinate_expansion (h : X.equivariant_pair_condition) : X.exists_dual_coordinate_expansion.equivariant_pair_condition := by
  obtain ⟨γ, hγ⟩ := exists_general_linear_box_action (K := K) (p := p)
  rw [local_tests_at_infinity, dual_expansion_preserves_base hM, hγ, X.equivariant_modulus_invariant (γ • OnePoint.infty) OnePoint.infty]
  exact h

theorem equivariant_pair_condition.exists_residue_specialization (h : X.equivariant_pair_condition) (ι) : (X.exists_residue_specialization ι).equivariant_pair_condition := by
  obtain ⟨g, hg⟩ := action_change_box_modulus (a := a) ι
  rw [local_tests_at_infinity, residue_specialization_preserves_base hM, hg, AdmissibleSubobjectAction.adjoint_sub_eq_smul_imaginary_unit, map_preserves_integral_test (a.hom g) (a.eta_100 g Unit)]
  exact h

omit [IsAlgClosed K] hM [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
private theorem ScalarRetractionFamily.norm_sq_eq_add_of_orthogonal (h : ScalarRetractionFamily X Y Z) (h0 : EquivariantVectorCovectorFamily.has_line_deriv_at_pairing X Y = 0) (s) :
    isi_100 (Z.change_box_modulus s) ^ 2 = isi_100 (X.change_box_modulus s) ^ 2 + isi_100 (Y.change_box_modulus s) ^ 2 := by
  rw [h.change_box_modulus, norm_add_sq_1, h.1.bilinear_form_vanishes_on_box_change h0 s s]
  ring

theorem equivariant_pair_condition.pol_100 (h : ScalarRetractionFamily X Y Z) (h0 : has_line_deriv_at_pairing X Y = 0) (hX : X.equivariant_pair_condition) (hY : Y.equivariant_pair_condition) :
    Z.equivariant_pair_condition := by
  obtain ⟨h_loc_23815, h_mem_432⟩ := hX.exists_extension_of_box_condition
  obtain ⟨h_loc_11377, h_loc_9693⟩ := hY.exists_extension_of_box_condition
  refine equivariant_pair_of_infinity_bound hM ?_
  rw [ScalarRetractionFamily.norm_sq_eq_add_of_orthogonal h h0, size_eq_prime_power_product, projective_weight_reindex, ← marked_fiber_card (K := K)]
  simpa only [h.change_box_modulus] using
    h_mem_432.joint_relation_norm_lower_bound h_loc_9693 X.change_box_modulus_integrality Y.change_box_modulus_integrality three_le_card_frame_image fun _ _ _ _ => h.1.bilinear_form_vanishes_on_box_change h0 _ _

theorem equivariant_pair_condition.weighted_sum_on_count_fibre (h : ScalarRetractionFamily X Y Z) (h0 : has_line_deriv_at_pairing X Y = 0) (int_109 : Z.equivariant_pair_condition) : X.equivariant_pair_condition := by
  have key := modification_norm_sq_orthogonal_family (p := p) (z := fun v => X.change_box_modulus (Function.invFun (exists_intermediate_field_with_indep_generators p) v)) hM
      Y.change_box_modulus_integrality
    (by have := three_le_card_frame_image (K := K) (p := p); omega) (fun _ _ _ _ => h.1.bilinear_form_vanishes_on_box_change h0 _ _)
        OnePoint.infty
  simp only [← h.change_box_modulus, marked_fiber_card] at key
  change projective_family_weight_2 Z.change_box_modulus ^ 2 ≤ projective_family_weight_2 X.change_box_modulus ^ 2 + _ at key
  rw [← size_eq_prime_power_product, ← size_eq_prime_power_product, (local_tests_at_infinity Z).1 int_109, mul_pow, ScalarRetractionFamily.norm_sq_eq_add_of_orthogonal h h0] at key
  exact equivariant_pair_of_infinity_bound hM (by linarith)

theorem equivariant_pair_of_square_le (h : (p ^ 2 + 1) * isi_100 (X.f 0) ^ 2 ≤ X.exists_aeval_compatible_specialization) : X.equivariant_pair_condition := by
  refine equivariant_pair_of_infinity_bound hM ?_
  rw [derivation_lift_identity hM] at h
  rw [norm_sq_eq_add_of_orthogonal]
  nlinarith

theorem CompatibleThetaPair.bound_of_prescribed_local_factors {d : EquivariantSubobjectMap a b} {P : EquivariantVectorCovectorFamily a} {X' P' : EquivariantVectorCovectorFamily b} (h : CompatibleThetaPair X P) (hX :
    d.PrescribedLocalFactors X X')
    (hP : d.PrescribedLocalFactors P P') : CompatibleThetaPair X' P' := by
  have hP' := h.place_outside.bound_of_prescribed_local_factors hM hP
  refine ⟨(hX.local_sections_of_radial_contraction hP h.compat).1, hP', le_antisymm (torsion_subspace_bound (d.toMeasurePreservingSubmoduleMap.paired_integrals_eq_diagonal.trans hM) X' hP')
      ?_⟩
  have hg : field_tower_derivation_property_of_uniformity X' P' ≤ field_tower_derivation_property_of_uniformity X P := by
    rw [field_tower_derivation_property_of_uniformity, field_tower_derivation_property_of_uniformity, hX.change_box_modulus, hP.change_box_modulus, EquivariantSubobjectMap.adjoint_sub_eq_smul_imaginary_unit, EquivariantSubobjectMap.adjoint_sub_eq_smul_imaginary_unit, ← Fin_101.MeasurePreservingSubmoduleMap.action_smul, ←
        Fin_101.MeasurePreservingSubmoduleMap.action_smul]
    exact (d.toMeasurePreservingSubmoduleMap.action_map_lipschitz.dist_le_mul _ _).trans_eq (by rw [NNReal.coe_one, one_mul])
  exact hg.trans (h.eq.symm.trans_le (support_le_of_prescribed_local_factors hM hX))

end EquivariantVectorCovectorFamily

end Ari_102.PrimeLocalAnalysis
