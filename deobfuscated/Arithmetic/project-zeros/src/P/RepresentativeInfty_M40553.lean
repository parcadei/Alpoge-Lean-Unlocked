module
public import P.PolynomialPairIndexLift_M24901
public import P.ProjectiveResidueClass_M50558

@[expose] public section

open Polynomial
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.Filter.NormalizedActionData.local_prime_condition_of_gluing

open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.weighted_atlas_transform Ari_102.Pri_101 MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.ring_lift_compatible ExtendedRiemannHypothesis_1.Filter

section Closure

variable {p : ℕ} [Fact p.Prime]

theorem polynomial_pair_index_map_1 (f g : (ZMod p)[X]) :
    polynomial_pair_index (f.map (algebraMap (ZMod p) (padic_matrix_set_transform p))) (g.map (algebraMap (ZMod p) (padic_matrix_set_transform p))) = polynomial_pair_index f g := by
  simp only [polynomial_pair_index, Polynomial.natDegree_map]

theorem torsion_invariant_base_change_1 (a b : ZMod p) :
    tangent_minor_cross_identity (algebraMap (ZMod p) (padic_matrix_set_transform p) a) (algebraMap (ZMod p) (padic_matrix_set_transform p) b) = exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p (tangent_minor_cross_identity a b) := by
  unfold tangent_minor_cross_identity
  by_cases ha : a = 0
  · simp [ha, exists_intermediate_field_with_indep_generators]
  · have ha' : algebraMap (ZMod p) (padic_matrix_set_transform p) a ≠ 0 := (_root_.map_ne_zero _).mpr ha
    simp [ha, ha', exists_intermediate_field_with_indep_generators, map_div₀]

theorem representative_infty : exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p (OnePoint.infty : OnePoint (ZMod p)) = OnePoint.infty := by
  simp [exists_intermediate_field_with_indep_generators]

theorem residue_fixed_representative (v : ZMod p) :
    exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p (v : OnePoint (ZMod p)) = ((algebraMap (ZMod p) (padic_matrix_set_transform p) v : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p)) := by
  simp [exists_intermediate_field_with_indep_generators]

theorem residue_coordinates_representative_1 (f g : (ZMod p)[X]) (x : OnePoint (ZMod p)) :
    factorization_residue_coordinates f g (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p x) = exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p (rational_map_apply f g x) := by
  unfold factorization_residue_coordinates lift_residue_polynomial
  cases x with
  | infty =>
    rw [representative_infty]
    simp only [rational_map_apply, OnePoint.elim_infty, polynomial_pair_index_map_1, Polynomial.coeff_map]
    exact torsion_invariant_base_change_1 _ _
  | coe v =>
    rw [residue_fixed_representative]
    simp only [rational_map_apply, OnePoint.elim_some, Polynomial.eval_map, Polynomial.eval₂_at_apply]
    exact torsion_invariant_base_change_1 _ _

theorem projective_combination_frame (f g : (ZMod p)[X]) (x : OnePoint (ZMod p)) :
    projective_polynomial_combination (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p x) (f.map (algebraMap (ZMod p) (padic_matrix_set_transform p))) (g.map (algebraMap (ZMod p) (padic_matrix_set_transform p))) =
      (projective_polynomial_combination x f g).map (algebraMap (ZMod p) (padic_matrix_set_transform p)) := by
  cases x with
  | infty =>
    rw [representative_infty]
    simp only [projective_polynomial_combination, OnePoint.elim_infty]
  | coe v =>
    rw [residue_fixed_representative]
    simp only [projective_polynomial_combination, OnePoint.elim_some, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C]

theorem finite_place_order_frame (D : ℕ) (q : (ZMod p)[X]) (x : OnePoint (ZMod p)) :
    finite_place_order (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p x) D (q.map (algebraMap (ZMod p) (padic_matrix_set_transform p))) = finite_place_order x D q := by
  cases x with
  | infty =>
    rw [representative_infty]
    simp only [finite_place_order, OnePoint.elim_infty, Polynomial.natDegree_map]
  | coe v =>
    rw [residue_fixed_representative]
    simp only [finite_place_order, OnePoint.elim_some]
    exact (Polynomial.eq_rootMultiplicity_map (algebraMap (ZMod p) (padic_matrix_set_transform p)).injective v).symm

theorem residue_coordinates_representative (f g : (ZMod p)[X]) (x : OnePoint (ZMod p)) (hx : rational_map_apply f g x = x) :
    factorization_residue_coordinates f g (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p x) = exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p x ∧
      local_polynomial_order f g (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p x) = finite_place_order x (polynomial_pair_index f g) (projective_polynomial_combination x f g) := by
  have h1 := residue_coordinates_representative_1 f g x
  rw [hx] at h1
  refine ⟨h1, ?_⟩
  unfold local_polynomial_order
  rw [h1]
  exact (congrArg (finite_place_order (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p x) (polynomial_pair_index f g)) (projective_combination_frame f g x)).trans (finite_place_order_frame _ _ x)

end Closure

section Identity

variable {k : Type} [Field k]

theorem polynomial_pair_index_one_X : polynomial_pair_index (1 : k[X]) X = 1 := by
  simp [polynomial_pair_index]

theorem rational_map_one_x (x : OnePoint k) : rational_map_apply (1 : k[X]) X x = x := by
  cases x with
  | infty => simp [rational_map_apply, polynomial_pair_index_one_X, tangent_minor_cross_identity, Polynomial.coeff_one]
  | coe v => simp [rational_map_apply, tangent_minor_cross_identity]

theorem finite_place_order_one_x (x : OnePoint k) : finite_place_order x 1 (projective_polynomial_combination x (1 : k[X]) X) = 1 := by
  cases x with
  | infty => simp [finite_place_order, projective_polynomial_combination]
  | coe v => simp [finite_place_order, projective_polynomial_combination, Polynomial.rootMultiplicity_X_sub_C_self]

end Identity

section coprime_plane_polynomial_conditions

variable {p : ℕ} [Fact p.Prime]

theorem faithful_representation_fiber : Function.Injective fun v : Fin 3 => marked_geometric_fiber.exists_multiple_of_eigenvalue_mem p (faithful_killing_representation v) := by
  intro i j h
  have h1 : (1 : ZMod p) ≠ 0 := one_ne_zero
  fin_cases i <;> fin_cases j <;> simp [marked_geometric_fiber.exists_multiple_of_eigenvalue_mem, faithful_killing_representation] at h ⊢
  all_goals first | exact h1 (by linear_combination h) | exact h1 (by linear_combination -h)

theorem projective_residue_class_section (v : Fin 3) : projective_residue_class p (marked_geometric_fiber.exists_multiple_of_eigenvalue_mem p (faithful_killing_representation v)) = v := by
  have hinj := faithful_representation_fiber (p := p)
  unfold projective_residue_class
  split_ifs with h0 h1
  · exact (hinj h0).symm
  · exact (hinj h1).symm
  · fin_cases v
    · exact absurd rfl h0
    · exact absurd rfl h1
    · rfl

theorem sum_projective_residue_class {β : Type*} [AddCommMonoid β] (f : Fin 3 → β) :
    ∑ x ∈ projective_residues_1 p, f (projective_residue_class p x) = ∑ v, f v := by
  classical
  unfold projective_residues_1
  rw [Finset.sum_image (fun a _ b _ h => faithful_representation_fiber h)]
  exact Finset.sum_congr rfl fun v _ => by rw [projective_residue_class_section]

theorem card_projective_residues : (projective_residues_1 p).card = 3 := by
  classical
  unfold projective_residues_1
  rw [Finset.card_image_of_injective _ faithful_representation_fiber]
  simp

theorem projective_residue_left_inverse {x : OnePoint (ZMod p)} (hx : x ∈ projective_residues_1 p) : marked_geometric_fiber.exists_multiple_of_eigenvalue_mem p (faithful_killing_representation (projective_residue_class p x)) = x := by
  classical
  unfold projective_residues_1 at hx
  obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hx
  rw [projective_residue_class_section]

theorem eigenvalue_mem_projective_residues (v : Fin 3) : marked_geometric_fiber.exists_multiple_of_eigenvalue_mem p (faithful_killing_representation v) ∈ projective_residues_1 p := by
  classical
  unfold projective_residues_1
  exact Finset.mem_image.2 ⟨v, Finset.mem_univ _, rfl⟩

theorem exists_projective_rep_and_value (x : OnePoint (ZMod p)) : ∃ t : marked_geometric_fiber, marked_geometric_fiber.exists_multiple_of_eigenvalue_mem p t = x := by
  cases x with
  | infty => exact ⟨none, rfl⟩
  | coe k =>
    refine ⟨some ((k.val : ℕ) : ℤ), ?_⟩
    show ((((k.val : ℕ) : ℤ) : ZMod p) : OnePoint (ZMod p)) = (k : OnePoint (ZMod p))
    simp

end coprime_plane_polynomial_conditions

end ExtendedRiemannHypothesis_1.Filter.NormalizedActionData.local_prime_condition_of_gluing
