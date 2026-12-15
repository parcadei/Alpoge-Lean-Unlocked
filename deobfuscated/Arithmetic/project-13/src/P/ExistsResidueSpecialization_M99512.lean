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

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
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
theorem map_representatives_univ : (Finset.univ.map (exists_intermediate_field_with_indep_generators (K := K) p)).card = p + 1 := by
  rw [Finset.card_map, Finset.card_univ, card_one_point_triple]
theorem sum_over_projective_representatives {A : Type*} [AddCommMonoid A] (f : OnePoint (ZMod p) → A) :
    ∑ v ∈ Finset.univ.map (exists_intermediate_field_with_indep_generators (K := K) p), f (Function.invFun (exists_intermediate_field_with_indep_generators p) v) = ∑ s, f s := by
  simp only [Finset.sum_map, inv_fun_apply_projective_lift]
private theorem three_le_card_frame_image : 3 ≤ (Finset.univ.map (exists_intermediate_field_with_indep_generators (K := K) p)).card := by
  have := (Fact.out : p.Prime).two_le
  rw [map_representatives_univ]; omega
private theorem marked_fiber_card : ((Finset.univ.map (exists_intermediate_field_with_indep_generators (K := K) p)).card : ℝ) - 2 = p - 1 := by
  rw [map_representatives_univ]; push_cast; ring
private theorem frame_representative_reindex {z : OnePoint (ZMod p) → M.F} (ho : ∀ s t, s ≠ t → Mri_100.compatible_ring_filtrations (z s) (z t)) {n : ℝ}
    (hn : ∀ s, isi_100 (z s) = n) : FiniteFiltrationConfiguration (Finset.univ.map (exists_intermediate_field_with_indep_generators p)) (fun v => z (Function.invFun (exists_intermediate_field_with_indep_generators p) v)) n := by
  refine ⟨fun a ha b hb hab => ho _ _ ?_, fun _ _ => hn _⟩
  obtain ⟨s, -, rfl⟩ := Finset.mem_map.1 ha
  obtain ⟨t, -, rfl⟩ := Finset.mem_map.1 hb
  rw [inv_fun_apply_projective_lift, inv_fun_apply_projective_lift]
  exact fun e => hab (congrArg _ e)
private theorem EquivariantVectorCovectorFamily.change_box_modulus_integrality (X : EquivariantVectorCovectorFamily a) : FiniteFiltrationConfiguration (Finset.univ.map (exists_intermediate_field_with_indep_generators p))
    (fun v => X.change_box_modulus (Function.invFun (exists_intermediate_field_with_indep_generators p) v)) (isi_100 (X.change_box_modulus OnePoint.infty)) :=
  frame_representative_reindex (fun _ _ h => X.compatible_pair_of_ne_1 h) fun s => X.equivariant_modulus_invariant s _
end coprime_plane_polynomial_conditions
theorem projective_weight_reindex (z : OnePoint (ZMod p) → M.F) :
    projective_family_weight_2 z = isi_100 (linear_relation_space p (Finset.univ.map (exists_intermediate_field_with_indep_generators p)) fun v => z (Function.invFun (exists_intermediate_field_with_indep_generators p) v)) := (finite_modification_invariant p _ _ _).symm
theorem rank_transfer_of_unit_bound (φ : M.toint_102.Hom N.toint_102) (h : ∀ A : M.Sub Unit, Fin_101.eta_100 (M := N) (φ.app Unit A) = Fin_101.eta_100 A)
    (z : OnePoint (ZMod p) → M.F) : projective_family_weight_2 (fun s => Fin_101.map_mem_cone_of_maps_generators φ h (z s)) = projective_family_weight_2 z :=
  (congrArg isi_100 (measure_hom_of_singleton_bounds p _ _ _ φ h)).trans (map_preserves_integral_test φ h _)
theorem projective_weight_smul (γ : GL (Fin 2) (ZMod p)) (z : OnePoint (ZMod p) → M.F) : projective_family_weight_2 (fun s => z (γ • s)) = projective_family_weight_2 z := by
  classical
  set γ' : GL (Fin 2) K := γ.map (algebraMap (ZMod p) K) with hγ
  have move : ∀ s, γ' • exists_intermediate_field_with_indep_generators p s = exists_intermediate_field_with_indep_generators p (γ • s) := fun s => (OnePoint.map_smul _ γ s).symm
  have nodes : (Finset.univ.map (exists_intermediate_field_with_indep_generators p)).image (γ' • ·) = Finset.univ.map (exists_intermediate_field_with_indep_generators (K := K) p) := by
    ext v
    simp only [Finset.mem_image, Finset.mem_map, Finset.mem_univ, true_and, exists_exists_eq_and, move]
    exact ⟨fun ⟨s, h⟩ => ⟨_, h⟩, fun ⟨s, h⟩ => ⟨γ⁻¹ • s, by rwa [smul_inv_smul]⟩⟩
  have h := finite_point_modification_smul p (Finset.univ.map (exists_intermediate_field_with_indep_generators p)) (fun v => z (γ • Function.invFun (exists_intermediate_field_with_indep_generators p) v)) OnePoint.infty γ'
  rw [nodes, finite_point_modification_congr p _ _ (fun v => z (Function.invFun (exists_intermediate_field_with_indep_generators p) v)) _ fun v wed_100 => ?_] at h
  · exact (congrArg isi_100 h).symm.trans (finite_modification_basepoint_independent p _ _ _ _)
  · obtain ⟨s, -, rfl⟩ := Finset.mem_map.1 wed_100
    rw [inv_smul_eq_iff.2 ((move (γ⁻¹ • s)).trans (by rw [smul_inv_smul])).symm, inv_fun_apply_projective_lift, inv_fun_apply_projective_lift,
      smul_inv_smul]
theorem projective_weight_smul_1 (z : OnePoint (ZMod p) → M.F) : projective_family_weight_2 (fun s => (p : ℝ≥0) • z s) = p * projective_family_weight_2 z := by
  have h := rectification_map p (fun v : OnePoint K => z (Function.invFun (exists_intermediate_field_with_indep_generators p) v)) OnePoint.infty Finset.univ 1
  rw [pow_one] at h
  exact (finite_modification_basepoint_independent p _ _ _ _).trans ((congrArg isi_100 h).trans (gauss_valuation_smul _ _))
theorem EquivariantVectorCovectorFamily.size_eq_prime_power_product (X : EquivariantVectorCovectorFamily a) : X.S = projective_family_weight_2 X.change_box_modulus := by simp only [S, star, _root_.one_smul, projective_family_weight_2]
theorem EquivariantVectorCovectorFamily.local_tests_at_infinity (X : EquivariantVectorCovectorFamily a) : X.equivariant_pair_condition ↔ X.S = (p - 1) * isi_100 (X.change_box_modulus OnePoint.infty) := Iff.rfl

variable [IsAlgClosed K]
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
theorem projective_weight_le_transformed (hM : M.paired_integrals_eq_diagonal = 1) (d : Fin_101.MeasurePreservingSubmoduleMap M N) (z : OnePoint (ZMod p) → M.F) :
    projective_family_weight_2 z ≤ projective_family_weight_2 fun s => d.adjoint_sub_eq_smul_imaginary_unit (z s) := finite_modification_integrality p _ _ _ d _
theorem projective_weight_le_add_dist (hM : M.paired_integrals_eq_diagonal = 1) (z z' : OnePoint (ZMod p) → M.F) :
    projective_family_weight_2 z ≤ projective_family_weight_2 z' + ∑ s, dist (z s) (z' s) := by
  have h := dist_finite_modification_le p (Finset.univ.map (exists_intermediate_field_with_indep_generators p)) (fun v : OnePoint K => z (Function.invFun (exists_intermediate_field_with_indep_generators p) v))
    (fun v => z' (Function.invFun (exists_intermediate_field_with_indep_generators p) v)) OnePoint.infty
  rw [sum_over_projective_representatives fun s => dist (z s) (z' s)] at h
  exact (dist_triangle _ (projective_residue_value_3 z' OnePoint.infty) 0).trans ((add_le_add_left h _).trans_eq (add_comm _ _))
theorem projective_weight_sq_bound (hM : M.paired_integrals_eq_diagonal = 1) (z : OnePoint (ZMod p) → M.F) {n t : ℝ} (hn : ∀ s, isi_100 (z s) ^ 2 = n)
    (ht : ∀ s s', s ≠ s' → matrix_family_bilinear_form (z s) (z s') = t) : projective_family_weight_2 z ^ 2 ≤ (p ^ 2 + 1) * n + 2 * p * t := by
  refine modification_norm_sq_equidistant map_representatives_univ (Fact.out : p.Prime).pos (fun _ _ => hn _) (fun v wed_100 v' hv' h => ht _ _ ?_) _
  obtain ⟨s, -, rfl⟩ := Finset.mem_map.1 wed_100
  obtain ⟨s', -, rfl⟩ := Finset.mem_map.1 hv'
  rw [inv_fun_apply_projective_lift, inv_fun_apply_projective_lift]
  exact fun e => h (congrArg _ e)
theorem family_weight_add_sq (hM : M.paired_integrals_eq_diagonal = 1) (z : OnePoint (ZMod p) → M.F) {n n' : M.F} (h : Mri_100.compatible_ring_filtrations n n')
    (hk : ∀ s, Mri_100.weighted_witt_matrix_condition n n' (z s)) (h0 : ∑ s, matrix_family_bilinear_form (z s) n = 0) :
    projective_family_weight_2 (fun s => z s ⊞₂ n) ^ 2 = projective_family_weight_2 z ^ 2 + (p + 1) ^ 2 * isi_100 n ^ 2 := by
  have h₁ := finite_modification_square_expansion (p := p) (N := Finset.univ.map (exists_intermediate_field_with_indep_generators p))
    (z := fun v : OnePoint K => z (Function.invFun (exists_intermediate_field_with_indep_generators p) v)) h (fun _ _ => hk _) (fun _ => 1) (fun _ => 0)
    OnePoint.infty
  rw [sum_over_projective_representatives fun s => matrix_family_bilinear_form (z s) n, h0] at h₁
  simpa [card_one_point_triple, projective_family_weight_2, projective_residue_value_3] using h₁
theorem projective_weight_smul_2 (hM : M.paired_integrals_eq_diagonal = 1) (z : OnePoint (ZMod p) → M.F) (ho : ∀ s t, s ≠ t → Mri_100.compatible_ring_filtrations (z s) (z t)) {n : ℝ}
    (hn : ∀ s, isi_100 (z s) = n) (h : (p - 1) * n ≤ projective_family_weight_2 z) : projective_family_weight_2 (fun s => (2 / ((p : ℝ≥0) + 1)) • z s) = 0 := by
  rw [projective_weight_reindex] at h ⊢
  refine (frame_representative_reindex ho hn).relation_norm_zero_at_critical_scale three_le_card_frame_image (by rwa [marked_fiber_card]) ?_
  rw [map_representatives_univ]
  push_cast
  field_simp
namespace EquivariantVectorCovectorFamily
variable {X Y Z L : EquivariantVectorCovectorFamily a} (hM : M.paired_integrals_eq_diagonal = 1)
include hM
theorem star_eq_smul_star_one (X : EquivariantVectorCovectorFamily a) (l : ℝ≥0) (t) : X.star l t = (l • X).star 1 t := by
  simp only [star, change_box_modulus_smul_weight, _root_.one_smul]
theorem star_size_eq_smul (X : EquivariantVectorCovectorFamily a) (l : ℝ≥0) (t) : isi_100 (X.star l t) = (l • X).S := by
  rw [star_eq_smul_star_one hM]
  exact finite_modification_basepoint_independent p _ _ _ _
theorem Eqv.star (h : Eqv X Y) (l t) : X.star l t = Y.star l t := by simp only [EquivariantVectorCovectorFamily.star, h.change_box_modulus]
theorem Eqv.S (h : Eqv X Y) : X.S = Y.S := congrArg isi_100 (h.star hM 1 _)
theorem coordinate_star (i : AdmissibleActionHom a b) (X : EquivariantVectorCovectorFamily a) (l t) : (X.coordinate_le_of_le i).star l t = i.adjoint_sub_eq_smul_imaginary_unit (X.star l t) := by
  simp only [star, projective_residue_value_3, change_box_modulus_map, AdmissibleActionHom.adjoint_sub_eq_smul_imaginary_unit, ← map_cone_smul, measure_hom_of_singleton_bounds]
theorem coordinate_shift_preserves_space (i : AdmissibleActionHom a b) (X : EquivariantVectorCovectorFamily a) : (X.coordinate_le_of_le i).S = X.S :=
  (congrArg isi_100 (coordinate_star hM i X 1 _)).trans (map_preserves_integral_test _ _ _)
theorem dual_expansion_preserves_base (X : EquivariantVectorCovectorFamily a) : X.exists_dual_coordinate_expansion.S = X.S := by
  obtain ⟨γ, h⟩ := exists_general_linear_box_action (K := K) (p := p)
  rw [size_eq_prime_power_product, size_eq_prime_power_product, funext (h X), projective_weight_smul]
theorem residue_specialization_preserves_base (X : EquivariantVectorCovectorFamily a) (ι) : (X.exists_residue_specialization ι).S = X.S := by
  obtain ⟨g, h⟩ := action_change_box_modulus (a := a) ι
  rw [size_eq_prime_power_product, size_eq_prime_power_product, funext (h X)]
  exact rank_transfer_of_unit_bound _ _ _
theorem support_le_of_prescribed_local_factors {d : EquivariantSubobjectMap a b} {X' : EquivariantVectorCovectorFamily b} (h : d.PrescribedLocalFactors X X') : X.S ≤ X'.S := by
  rw [size_eq_prime_power_product, size_eq_prime_power_product, funext h.change_box_modulus]
  exact projective_weight_le_transformed hM d.toMeasurePreservingSubmoduleMap _
theorem derivation_lift_identity (X : EquivariantVectorCovectorFamily a) : X.exists_aeval_compatible_specialization = (p + 1) ^ 2 * isi_100 (X.f 0) ^ 2 / 2 + X.S ^ 2 := by
  have ho : Mri_100.compatible_ring_filtrations ((1 / 2 : ℝ≥0) • X.V) ((1 / 2 : ℝ≥0) • X.V') := compatible_pair_smul_1 X.compatible_vector_covector_pair _
  have h := family_weight_add_sq hM X.change_box_modulus ho (fun s => (weighted_condition_iff_elimination ho).2
    (((weighted_condition_iff_elimination X.compatible_vector_covector_pair).1 (X.theta_transformation_refl.weighted_conditions_of_theta_law s).1).bilinear_rat_smul_left _))
    (Finset.sum_eq_zero fun s _ => X.box_modulus_pairings_vanish s)
  simp only [(X.change_box_add_half _).1] at h
  rw [gauss_valuation_smul, mul_pow, vector_value_square_eq_twice, ← size_eq_prime_power_product] at h
  refine h.trans ?_
  push_cast
  ring
theorem generated_subring_le_iff (X : EquivariantVectorCovectorFamily a) : X.S ≤ (p - 1) * isi_100 (X.change_box_modulus OnePoint.infty) := by
  rw [size_eq_prime_power_product, projective_weight_reindex, ← marked_fiber_card (K := K)]
  exact X.change_box_modulus_integrality.weighted_pair_congr (Nat.le_of_succ_le three_le_card_frame_image)
theorem score_le_add_dist_infty (X Y : EquivariantVectorCovectorFamily a) : X.S ≤ Y.S + (p + 1) * dist (X.change_box_modulus OnePoint.infty) (Y.change_box_modulus OnePoint.infty) := by
  have h := projective_weight_le_add_dist hM X.change_box_modulus Y.change_box_modulus
  rw [Finset.sum_congr rfl fun s _ => box_distance_independence X Y s OnePoint.infty, Finset.sum_const, Finset.card_univ, card_one_point_triple,
    nsmul_eq_mul, Nat.cast_succ] at h
  rwa [size_eq_prime_power_product, size_eq_prime_power_product]
theorem equivariant_family_weight_smul (X : EquivariantVectorCovectorFamily a) : ((p : ℝ≥0) • X).S = p * X.S := by
  rw [size_eq_prime_power_product, size_eq_prime_power_product, funext (change_box_modulus_smul_weight _ X), projective_weight_smul_1]
omit [IsAlgClosed K] hM in
theorem pairing_quadratic_formula (h : theta_transformation_law X L) : field_tower_derivation_property_of_uniformity X L ^ 2 =
    ((p + 1) ^ 2 * isi_100 (X.f 0) ^ 2 - 4 * (p + 1) * has_line_deriv_at_pairing X L + 4 * isi_100 (L.f 0) ^ 2) / 2 := by
  rw [field_tower_derivation_property_of_uniformity, dist_sq_eq_symm_integral, gauss_valuation_smul, gauss_valuation_smul, bilinear_form_smul_invariant, mul_pow, mul_pow, norm_sq_eq_add_of_orthogonal, norm_sq_eq_add_of_orthogonal, h.change_modulus_pairing_eq_half]
  push_cast
  ring
theorem equivariant_pair_condition.scaled_equivariant_component_eq_zero (h : L.equivariant_pair_condition) : ((2 / ((p : ℝ≥0) + 1)) • L).S = 0 := by
  rw [size_eq_prime_power_product, funext (change_box_modulus_smul_weight _ L)]
  exact projective_weight_smul_2 hM L.change_box_modulus (fun _ _ h => L.compatible_pair_of_ne_1 h) (fun s => L.equivariant_modulus_invariant s _) (size_eq_prime_power_product L ▸ (local_tests_at_infinity L).1 h).ge
theorem torsion_subspace_bound (X : EquivariantVectorCovectorFamily a) (h : L.equivariant_pair_condition) : X.S ≤ field_tower_derivation_property_of_uniformity X L := by
  have h₁ := score_le_add_dist_infty hM X ((2 / ((p : ℝ≥0) + 1)) • L)
  have h₂ := MetricCone.dist_smul_smul ((p : ℝ≥0) + 1) (X.change_box_modulus OnePoint.infty) ((2 / ((p : ℝ≥0) + 1)) • L.change_box_modulus OnePoint.infty)
  rw [← mul_smul, mul_div_cancel₀ _ (by positivity), NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one] at h₂
  rwa [h.scaled_equivariant_component_eq_zero hM, zero_add, change_box_modulus_smul_weight, ← h₂] at h₁
omit [IsAlgClosed K] hM in
private theorem equivariant_pair_condition.exists_extension_of_box_condition (h : X.equivariant_pair_condition) : ∃ w : scalar_extension_condition_1 p M, FiberDegreeCompatibility (Finset.univ.map (exists_intermediate_field_with_indep_generators p))
    (fun v => X.change_box_modulus (Function.invFun (exists_intermediate_field_with_indep_generators p) v)) (isi_100 (X.change_box_modulus OnePoint.infty)) w :=
  X.change_box_modulus_integrality.exists_extension_of_box_condition three_le_card_frame_image (by rw [marked_fiber_card, ← projective_weight_reindex, ← size_eq_prime_power_product]; exact ((local_tests_at_infinity X).1 h).ge)
theorem equivariant_pair_of_modulus_bound (h : (p - 1) * isi_100 (X.change_box_modulus OnePoint.infty) ≤ X.S) : X.equivariant_pair_condition := le_antisymm (generated_subring_le_iff hM X) h
theorem equivariant_pair_of_infinity_bound (h : (p - 1) ^ 2 * isi_100 (X.change_box_modulus OnePoint.infty) ^ 2 ≤ X.S ^ 2) : X.equivariant_pair_condition :=
  equivariant_pair_of_modulus_bound hM (le_of_sq_le_sq (by rwa [mul_pow]) (matrix_norm_nonneg _))
open Classical in
theorem equivariant_pair_condition.prime_power_modulus_comparison (h : X.equivariant_pair_condition) (T : Finset (OnePoint (ZMod p))) (hT : T.card = 3) (s) :
    finite_point_modification p (T.map (exists_intermediate_field_with_indep_generators p)) (fun v => X.change_box_modulus (Function.invFun (exists_intermediate_field_with_indep_generators p) v)) (exists_intermediate_field_with_indep_generators p s) = X.change_box_modulus s := by
  obtain ⟨w, hw⟩ := h.exists_extension_of_box_condition
  have sub : T.map (exists_intermediate_field_with_indep_generators (K := K) p) ⊆ Finset.univ.map (exists_intermediate_field_with_indep_generators p) := Finset.map_subset_map.2 T.subset_univ
  rw [← finite_fiber_map_eq_modification, (hw.mono sub).linear_relation_space_eq_scaled_form (X.change_box_modulus_integrality.mono sub) (by simp [hT]), Finset.card_map, hT,
    show ((3 - 2 : ℕ) : ℝ≥0) = 1 by norm_num, _root_.one_smul,
    hw.exi_113 (Finset.mem_map_of_mem _ (Finset.mem_univ s)) (X.equivariant_modulus_invariant _ _), inv_fun_apply_projective_lift]
theorem equivariant_pair_condition.congr (h : X.equivariant_pair_condition) (e : Eqv X Y) : Y.equivariant_pair_condition := by
  rwa [local_tests_at_infinity, ← e.S hM, ← e.change_box_modulus]
theorem equivariant_pair_smul_iff : ((p : ℝ≥0) • X).equivariant_pair_condition ↔ X.equivariant_pair_condition := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [local_tests_at_infinity, local_tests_at_infinity, equivariant_family_weight_smul hM, change_box_modulus_smul_weight, gauss_valuation_smul, NNReal.coe_natCast, mul_left_comm,
    mul_right_inj' hp]
theorem equivariant_pair_condition.equivariant_pair_smul_zpow (h : X.equivariant_pair_condition) (n : ℤ) : (((p : ℝ≥0) ^ n) • X).equivariant_pair_condition := by
  have hp : (p : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have step : ∀ n : ℤ, (((p : ℝ≥0) ^ (n + 1)) • X).equivariant_pair_condition ↔ (((p : ℝ≥0) ^ n) • X).equivariant_pair_condition := fun n => by
    rw [zpow_add_one₀ hp, mul_comm, ← EquivariantVectorCovectorFamily.smul_smul_1, equivariant_pair_smul_iff hM]
  induction n using Int.induction_on with
  | zero => rwa [zpow_zero, EquivariantVectorCovectorFamily.one_smul_family]
  | succ n ih => exact (step n).2 ih
  | pred n ih => exact (step _).1 (by rwa [sub_add_cancel])
theorem zero_smul_equivariant (X : EquivariantVectorCovectorFamily a) : ((0 : ℝ≥0) • X).equivariant_pair_condition := equivariant_pair_of_modulus_bound hM <| by
  rw [change_box_modulus_smul_weight, MetricCone.nnreal_zero_smul, prime_local_map_zero, mul_zero]
  exact matrix_norm_nonneg _
theorem equivariant_pair_condition.equivariant_family_limit {X : ℕ → EquivariantVectorCovectorFamily a} (h : ∀ n, (X n).equivariant_pair_condition)
    (hf : Tendsto (fun n => (X n).f 0) atTop (𝓝 (Y.f 0))) (hh : Tendsto (fun n => (X n).h 0) atTop (𝓝 (Y.h 0))) :
    Y.equivariant_pair_condition := by
  have lim : Tendsto (fun n => dist ((X n).change_box_modulus OnePoint.infty) (Y.change_box_modulus OnePoint.infty)) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => dist_change_modulus_le (X n) Y _) ?_
    simpa using ((tendsto_iff_dist_tendsto_zero.1 hf).add (tendsto_iff_dist_tendsto_zero.1 hh)).div_const 2
  have h₁ := ((tendsto_iff_dist_tendsto_zero.2 lim).dist (tendsto_const_nhds (x := (0 : M.F)))).const_mul ((p : ℝ) - 1)
  have h₂ := (lim.const_mul ((p : ℝ) + 1)).const_add Y.S
  rw [mul_zero, add_zero] at h₂
  exact equivariant_pair_of_modulus_bound hM (le_of_tendsto_of_tendsto' h₁ h₂ fun n =>
    ((local_tests_at_infinity _).1 (h n)).ge.trans (score_le_add_dist_infty hM (X n) Y))
theorem equivariant_pair_condition.bound_of_prescribed_local_factors {d : EquivariantSubobjectMap a b} {X' : EquivariantVectorCovectorFamily b} (h : X.equivariant_pair_condition) (hd : d.PrescribedLocalFactors X X') :
    X'.equivariant_pair_condition := by
  have hN : N.paired_integrals_eq_diagonal = 1 := (total_mass_eq_of_measure_map d.toMeasurePreservingSubmoduleMap).trans hM
  refine equivariant_pair_of_modulus_bound hN (le_trans ?_ (support_le_of_prescribed_local_factors hM hd))
  rw [hd.change_box_modulus, EquivariantSubobjectMap.adjoint_sub_eq_smul_imaginary_unit, norm_map_1, (local_tests_at_infinity X).1 h]
theorem equivariant_pair_coordinate_iff (i : AdmissibleActionHom a b) : (X.coordinate_le_of_le i).equivariant_pair_condition ↔ X.equivariant_pair_condition := by
  rw [local_tests_at_infinity, local_tests_at_infinity, coordinate_shift_preserves_space hM, change_box_modulus_map, AdmissibleActionHom.adjoint_sub_eq_smul_imaginary_unit, map_preserves_integral_test]
theorem equivariant_pair_condition.exists_dual_coordinate_expansion (h : X.equivariant_pair_condition) : X.exists_dual_coordinate_expansion.equivariant_pair_condition := by
  obtain ⟨γ, hγ⟩ := exists_general_linear_box_action (K := K) (p := p)
  rwa [local_tests_at_infinity, dual_expansion_preserves_base hM, hγ, equivariant_modulus_invariant X _ OnePoint.infty]
theorem equivariant_pair_condition.exists_residue_specialization (h : X.equivariant_pair_condition) (ι) : (X.exists_residue_specialization ι).equivariant_pair_condition := by
  obtain ⟨g, hg⟩ := action_change_box_modulus (a := a) ι
  rwa [local_tests_at_infinity, residue_specialization_preserves_base hM, hg, AdmissibleSubobjectAction.adjoint_sub_eq_smul_imaginary_unit, map_preserves_integral_test]
omit [IsAlgClosed K] hM [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
private theorem ScalarRetractionFamily.norm_sq_eq_add_of_orthogonal (h : ScalarRetractionFamily X Y Z) (h0 : EquivariantVectorCovectorFamily.has_line_deriv_at_pairing X Y = 0) (s) :
    isi_100 (Z.change_box_modulus s) ^ 2 = isi_100 (X.change_box_modulus s) ^ 2 + isi_100 (Y.change_box_modulus s) ^ 2 := by
  rw [h.change_box_modulus, norm_add_sq_1, h.1.bilinear_form_vanishes_on_box_change h0, mul_zero, add_zero]
theorem equivariant_pair_condition.pol_100 (h : ScalarRetractionFamily X Y Z) (h0 : has_line_deriv_at_pairing X Y = 0) (hX : X.equivariant_pair_condition) (hY : Y.equivariant_pair_condition) :
    Z.equivariant_pair_condition := by
  obtain ⟨w, hw⟩ := hX.exists_extension_of_box_condition
  obtain ⟨w', hw'⟩ := hY.exists_extension_of_box_condition
  refine equivariant_pair_of_infinity_bound hM ?_
  rw [h.norm_sq_eq_add_of_orthogonal h0, size_eq_prime_power_product, funext h.change_box_modulus, projective_weight_reindex, ← marked_fiber_card (K := K)]
  exact hw.joint_relation_norm_lower_bound hw' X.change_box_modulus_integrality Y.change_box_modulus_integrality three_le_card_frame_image fun _ _ _ _ => h.1.bilinear_form_vanishes_on_box_change h0 _ _
theorem equivariant_pair_condition.weighted_sum_on_count_fibre (h : ScalarRetractionFamily X Y Z) (h0 : has_line_deriv_at_pairing X Y = 0) (int_109 : Z.equivariant_pair_condition) : X.equivariant_pair_condition := by
  have h₁ : projective_family_weight_2 (fun s => X.change_box_modulus s ⊞₂ Y.change_box_modulus s) ^ 2 ≤ projective_family_weight_2 X.change_box_modulus ^ 2 + _ :=
    modification_norm_sq_orthogonal_family hM Y.change_box_modulus_integrality (Nat.le_of_succ_le three_le_card_frame_image) (fun _ _ _ _ => h.1.bilinear_form_vanishes_on_box_change h0 _ _) _
  rw [← funext h.change_box_modulus, ← size_eq_prime_power_product, ← size_eq_prime_power_product, (local_tests_at_infinity Z).1 int_109, mul_pow, h.norm_sq_eq_add_of_orthogonal h0, marked_fiber_card] at h₁
  exact equivariant_pair_of_infinity_bound hM (by linarith)
theorem equivariant_pair_of_square_le (h : (p ^ 2 + 1) * isi_100 (X.f 0) ^ 2 ≤ X.exists_aeval_compatible_specialization) : X.equivariant_pair_condition := by
  rw [derivation_lift_identity hM] at h
  refine equivariant_pair_of_infinity_bound hM ?_
  rw [norm_sq_eq_add_of_orthogonal]
  linarith
theorem CompatibleThetaPair.bound_of_prescribed_local_factors {d : EquivariantSubobjectMap a b} {P : EquivariantVectorCovectorFamily a} {X' P' : EquivariantVectorCovectorFamily b} (h : CompatibleThetaPair X P) (hX : d.PrescribedLocalFactors X X')
    (hP : d.PrescribedLocalFactors P P') : CompatibleThetaPair X' P' := by
  have hN : N.paired_integrals_eq_diagonal = 1 := (total_mass_eq_of_measure_map d.toMeasurePreservingSubmoduleMap).trans hM
  obtain ⟨hc, hip⟩ := hX.local_sections_of_radial_contraction hP h.compat
  have hu := h.place_outside.bound_of_prescribed_local_factors hM hP
  have hg : field_tower_derivation_property_of_uniformity X' P' = field_tower_derivation_property_of_uniformity X P := (sq_eq_sq₀ dist_nonneg dist_nonneg).1 <| by
    change field_tower_derivation_property_of_uniformity X' P' ^ 2 = field_tower_derivation_property_of_uniformity X P ^ 2
    rw [pairing_quadratic_formula hc, pairing_quadratic_formula h.compat, hip, hX.1, hP.1, EquivariantSubobjectMap.adjoint_sub_eq_smul_imaginary_unit, EquivariantSubobjectMap.adjoint_sub_eq_smul_imaginary_unit, norm_map_1, norm_map_1]
  exact ⟨hc, hu, le_antisymm (torsion_subspace_bound hN X' hu) (by rw [hg, ← h.eq]; exact support_le_of_prescribed_local_factors hM hX)⟩
end EquivariantVectorCovectorFamily

end Ari_102.PrimeLocalAnalysis
