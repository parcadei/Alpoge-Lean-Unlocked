module

public import P.SliceIntersectionDimensionBound_M62709
public import P.EvalEqZeroOfAevalEqZeroOfIndep_M41421

@[expose] public section

namespace Ari_102.PolynomialEliminationData.dedekind_bound_1.DirectionalValuationData
open Finset FiniteCombinatorics_1 Classical
open FiniteModularCombinatorics (modular_matrix_space)
open W (F)
open Comp (depends_on_one_coordinate integral_field_realization_norm_of_coords valuation_nat_cast_eq_one_of_ne_zero decode_encode_of_lt_two_pow binary_encoding_lt_two_pow binary_encoding_injective binary_encoding_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
variable {D OrthogonalMatrixSplitting X Λ W : Type} [Fintype D] [Fintype OrthogonalMatrixSplitting] [Fintype X] {z : ℕ} [Fact (2 ≤ z)]

abbrev PrimitiveIdempotentData (D OrthogonalMatrixSplitting : Type) := D × ArithmeticCompatibility D OrthogonalMatrixSplitting × ArithmeticCompatibility D OrthogonalMatrixSplitting

section cells
variable (cl : PrimitiveIdempotentData D OrthogonalMatrixSplitting → Bool → Fin z → Λ) (g : PairedRepresentationBounds D OrthogonalMatrixSplitting)
def integer_ring_criterion_of_saturation : Fin 4 → Fin z → Λ := ![cl (paired_compatibility_data g) false, cl (map_bilinear_expression g) false, cl (paired_compatibility_data g) true, cl (map_bilinear_expression g) true]
def curve_point_bound_of_auxiliary_bounds (s : ℕ × ℕ) (v : Fin 4) (p : ℕ) : Λ := integer_ring_criterion_of_saturation cl g v (.ofNat z (p + (![s.1, s.2, s.1, s.2] v - eval_eq_zero_of_aeval_eq_zero_of_indep s * 4)))
def signed_block_index (b : Bool) (p : Fin 5) (s : Bool) : Fin 4 :=
  cond s (![block_corner_index (!b) false false, block_corner_index (!b) true false, 2, 2, 3] p) (![0, 2, 0, 0, 1] p)
abbrev ind_102 (D OrthogonalMatrixSplitting Λ : Type) (z : ℕ) := Λ ⊕ (PairedRepresentationBounds D OrthogonalMatrixSplitting × Fin 4) × Bool × Fin z
def conjugate_commutation_criterion (b : Bool) (s : ℕ × ℕ) (p : Fin 5) (t : Bool) (j : Fin z) : ind_102 D OrthogonalMatrixSplitting Λ z :=
  let v := signed_block_index b p t
  let u := cond t (.inl (curve_point_bound_of_auxiliary_bounds cl g s v j)) (.inr ((g, v), false, j))
  ![u, u, .inr ((g, v), true, j), .inl (integer_ring_criterion_of_saturation cl g v j), .inl (integer_ring_criterion_of_saturation cl g v j)] p
end cells

variable (π : D → Equiv.Perm X) (cl : PrimitiveIdempotentData D OrthogonalMatrixSplitting → Bool → Fin z → Λ) (n : PrimitiveIdempotentData D OrthogonalMatrixSplitting → X → ℕ)
def paired_action (g : PairedRepresentationBounds D OrthogonalMatrixSplitting) (v : Fin 4) (o : X) : X × ArithmeticCompatibility D OrthogonalMatrixSplitting := (exists_generic_point_of_prime π g v o, admissible_polynomial_family_estimate g v)
lemma representation_index_injective (g : PairedRepresentationBounds D OrthogonalMatrixSplitting) (v) : (paired_action π g v).Injective := fun _ _ h => (exists_generic_point_of_prime π g v).injective (congrArg Prod.fst h)
def representation_indices (o : X) (g : PairedRepresentationBounds D OrthogonalMatrixSplitting) : ℕ × ℕ := (n (paired_compatibility_data g) o, n (map_bilinear_expression g) o)
def com_108 (a : X × ArithmeticCompatibility D OrthogonalMatrixSplitting → Λ → W) : Prop :=
  (∀ (k : finite_pair_index_1 D OrthogonalMatrixSplitting) o (j : Fin z), j < n k o →
    a (o, k.1.2.1) (cl k false j) = a (π k.1.1 o, k.1.2.2) (cl k true j)) ∧
  ∀ g o, (∀ j : Fin z, j < n (paired_compatibility_data g) o - eval_eq_zero_of_aeval_eq_zero_of_indep (representation_indices n o g) * 4 →
      a (paired_action π g 0 o) (integer_ring_criterion_of_saturation cl g 0 j) = a (paired_action π g 2 o) (integer_ring_criterion_of_saturation cl g 2 j)) ∧
    ∀ j : Fin z, j < n (map_bilinear_expression g) o - eval_eq_zero_of_aeval_eq_zero_of_indep (representation_indices n o g) * 4 →
      a (paired_action π g 1 o) (integer_ring_criterion_of_saturation cl g 1 j) = a (paired_action π g 3 o) (integer_ring_criterion_of_saturation cl g 3 j)
def differential_membership_iff (a : X × ArithmeticCompatibility D OrthogonalMatrixSplitting → Λ → W) (g : PairedRepresentationBounds D OrthogonalMatrixSplitting) (o : X) (j : ℕ) : Fin 4 → Fin 4 → W :=
  indexed_coordinate_value (curve_point_bound_of_auxiliary_bounds cl g (representation_indices n o g)) j fun v => a (paired_action π g v o)

variable {π cl n}
lemma forall_fin_lt_split {a m : ℕ} (h : m ≤ a) (h' : a ≤ z) (P : Fin z → Prop) : (∀ j : Fin z, j < a → P j) ↔
    (∀ j : Fin z, j < a - m → P j) ∧ ∀ p < m, P (.ofNat z (p + (a - m))) := by
  refine ⟨fun H => ⟨fun j hj => H j (by omega), fun p hp => H _ ((Nat.mod_le ..).trans_lt (by omega))⟩,
    fun H j hj => if e : j < a - m then H.1 j e else ?_⟩
  simpa [Nat.sub_add_cancel (not_lt.1 e)] using H.2 (j - (a - m)) (by omega)
lemma forall_iff_forall_blocks_of_four {c : ℕ} (hc : c ≤ z) (P : ℕ → Prop) :
    (∀ p < c * 4, P p) ↔ ∀ j : Fin z, j < c → ∀ r : Fin 4, P (r + 4 * j) :=
  ⟨fun H j hj r => H _ (by have := r.2; omega), fun H p hp => by
    simpa [Nat.mod_add_div] using H ⟨p / 4, by omega⟩ (by dsimp only; omega) ⟨p % 4, by omega⟩⟩
lemma representation_index_size_bounds (o : X) (g : PairedRepresentationBounds D OrthogonalMatrixSplitting) : eval_eq_zero_of_aeval_eq_zero_of_indep (representation_indices n o g) * 4 ≤ n (paired_compatibility_data g) o ∧ eval_eq_zero_of_aeval_eq_zero_of_indep (representation_indices n o g) * 4 ≤ n (map_bilinear_expression g) o :=
  le_min_iff.1 (bounded_presentation_mono (representation_indices n o g))

lemma paired_index_apply (hn : ∀ k o, n k o ≤ z) (a : X × ArithmeticCompatibility D OrthogonalMatrixSplitting → Λ → W) :
    (∀ k o (j : Fin z), j < n k o → a (valuation_bound_polynomial_eval π k.1 false o, cond false k.2.2 k.2.1) (cl k false j) =
      a (valuation_bound_polynomial_eval π k.1 true o, cond true k.2.2 k.2.1) (cl k true j)) ↔
    com_108 π cl n a ∧ ∀ u : (PairedRepresentationBounds D OrthogonalMatrixSplitting × X) × Fin z, u.2 < eval_eq_zero_of_aeval_eq_zero_of_indep (representation_indices n u.1.2 u.1.1) →
      differential_membership_iff π cl n a u.1.1 u.1.2 u.2 0 = differential_membership_iff π cl n a u.1.1 u.1.2 u.2 2 ∧
      differential_membership_iff π cl n a u.1.1 u.1.2 u.2 1 = differential_membership_iff π cl n a u.1.1 u.1.2 u.2 3 := by
  rw [compatibility_map_bijective.surjective.forall, Sum.forall, Sum.forall, com_108, and_assoc]
  refine and_congr Iff.rfl ?_
  simp only [Prod.forall (α := PairedRepresentationBounds D OrthogonalMatrixSplitting × X), Prod.forall (β := X), ← forall_and]
  refine forall_congr' fun g => forall_congr' fun o => ?_
  rw [forall_and, forall_and, forall_and]
  have k := representation_index_size_bounds (n := n) o g
  have k' : eval_eq_zero_of_aeval_eq_zero_of_indep (representation_indices n o g) ≤ z := by have := hn (paired_compatibility_data g) o; omega
  refine (and_congr (forall_fin_lt_split k.1 (hn ..) _) (forall_fin_lt_split k.2 (hn ..) _)).trans (and_and_and_comm.trans ?_)
  rw [forall_iff_forall_blocks_of_four k', forall_iff_forall_blocks_of_four k']
  simp only [funext_iff, imp_and, forall_and]
  rfl

abbrev ChainMatrixConditions (D OrthogonalMatrixSplitting Λ : Type) (z : ℕ) := (ArithmeticCompatibility D OrthogonalMatrixSplitting × ArithmeticCompatibility D OrthogonalMatrixSplitting) × ind_102 D OrthogonalMatrixSplitting Λ z
variable (cl) in
def chain_matrix_data (m : finite_pair_index_1 D OrthogonalMatrixSplitting → ℕ) (b b' : Bool) (k : finite_pair_index_1 D OrthogonalMatrixSplitting) (p : Fin 5) : has_normalized_inverse_data z (ChainMatrixConditions D OrthogonalMatrixSplitting Λ z) :=
  (if p = 0 then m (pair_index_transform b b' k) else 0, (false, true), fun t j =>
    (cond t (ope_100 b' k.1.2.2, k.1.2.2) (ope_100 b k.1.2.1, k.1.2.1), .inl (cl (pair_index_transform b b' k) t j)))
variable (cl) in
def normalized_chain_inverse (μ : PairedRepresentationBounds D OrthogonalMatrixSplitting → filtered_power_submodule) (b : Bool) (g : PairedRepresentationBounds D OrthogonalMatrixSplitting) (p : Fin 5) : has_normalized_inverse_data z (ChainMatrixConditions D OrthogonalMatrixSplitting Λ z) :=
  (algebraic_dependence_over_tower b (μ (rational_bound_of_scaled_adjoint_pair b p g)) p, sd b p, fun t j =>
    ((admissible_polynomial_family_estimate (rational_bound_of_scaled_adjoint_pair b p g) (signed_block_index b p t), ope_100 b (admissible_polynomial_family_estimate (rational_bound_of_scaled_adjoint_pair b p g) (signed_block_index b p t))), conjugate_commutation_criterion cl (rational_bound_of_scaled_adjoint_pair b p g) b (μ (rational_bound_of_scaled_adjoint_pair b p g)).1 p t j))
variable (π cl n) in
def norm_sq_mul_pow_le_sum_of_squares (μ : X → PairedRepresentationBounds D OrthogonalMatrixSplitting → filtered_power_submodule) (op : X → Bool) (q : finite_pair_index_1 D OrthogonalMatrixSplitting ⊕ PairedRepresentationBounds D OrthogonalMatrixSplitting) (p : Fin 5) (o : X) : has_normalized_inverse_data z (ChainMatrixConditions D OrthogonalMatrixSplitting Λ z) :=
  q.elim (fun k => chain_matrix_data cl (n · o) (op o) (op (π k.1.1 o)) k p) fun g => normalized_chain_inverse cl (μ o) (op o) g p
variable (π) in
def paired_branch_step (b : Bool) (x : X × ArithmeticCompatibility D OrthogonalMatrixSplitting) : X × ArithmeticCompatibility D OrthogonalMatrixSplitting × ArithmeticCompatibility D OrthogonalMatrixSplitting := (exists_product_coeff_of_bounded_degree π (ope_100 b x.2) x.1, x.2, ope_100 b x.2)
variable (π cl n) in
def paired_representation_condition (μ : X → PairedRepresentationBounds D OrthogonalMatrixSplitting → filtered_power_submodule) (op : X → Bool) (a : X × ArithmeticCompatibility D OrthogonalMatrixSplitting → ind_102 D OrthogonalMatrixSplitting Λ z → W) : Prop :=
  com_108 π cl n (fun x l => a x (.inl l)) ∧ ∀ g o, chain_label_condition (!op o) (eval_eq_zero_of_aeval_eq_zero_of_indep (μ o g).1) ((μ o g).2 !op o) (curve_point_bound_of_auxiliary_bounds cl g (μ o g).1)
    fun v l => a (paired_action π g v o) (l.map id ((g, v), ·))

variable {μ : X → PairedRepresentationBounds D OrthogonalMatrixSplitting → filtered_power_submodule} {op : X → Bool}
lemma chain_entry_comparison (hμ : ∀ o g, (μ o g).1 = representation_indices n o g) (a : X → ChainMatrixConditions D OrthogonalMatrixSplitting Λ z → W) :
    (∀ q o p (j : Fin z), j < (norm_sq_mul_pow_le_sum_of_squares π cl n μ op q p o).1 →
      a (abs_sum_le_of_forall_le π q (norm_sq_mul_pow_le_sum_of_squares π cl n μ op q p o).2.1.1 o) ((norm_sq_mul_pow_le_sum_of_squares π cl n μ op q p o).2.2 false j) =
        a (abs_sum_le_of_forall_le π q (norm_sq_mul_pow_le_sum_of_squares π cl n μ op q p o).2.1.2 o) ((norm_sq_mul_pow_le_sum_of_squares π cl n μ op q p o).2.2 true j)) ↔
    paired_representation_condition π cl n μ op fun x l => a (paired_branch_step π (op x.1) x).1 ((paired_branch_step π (op x.1) x).2, l) := by
  rw [paired_representation_condition, com_108, and_assoc]
  refine Sum.forall.trans (and_congr ?_ ?_)
  · rw [forall_comm, iff_comm, forall_comm]
    refine forall_congr' fun o => ?_
    rw [(compatibility_map_apply (op o) fun k => op (π k o)).surjective.forall]
    refine forall_congr' fun k => ?_
    simp [Fin.forall_fin_succ, pair_index_transform, abs_sum_le_of_forall_le, norm_sq_mul_pow_le_sum_of_squares, chain_matrix_data, paired_branch_step]
  · rw [← forall_and, forall_comm, iff_comm]
    refine (forall_congr' fun g => forall_and.symm).trans (forall_comm.trans (forall_congr' fun o => ?_))
    rw [iff_comm, forall_comm, forall_congr' fun p => (pair_transform_involutive (op o) p).surjective.forall, forall_comm]
    refine forall_congr' fun g => ?_
    simp only [norm_sq_mul_pow_le_sum_of_squares, normalized_chain_inverse, Sum.elim_inr, pair_transform_involutive _ _ g, hμ, chain_label_condition]
    cases h : op o <;>
      simp [h, hμ, Fin.forall_fin_succ, rational_bound_of_scaled_adjoint_pair, sd, signed_block_index, admissible_polynomial_family_estimate, exists_generic_point_of_prime, abs_sum_le_of_forall_le, exists_product_coeff_of_bounded_degree, paired_compatibility_data, map_bilinear_expression, conjugate_commutation_criterion, block_corner_index, algebraic_dependence_over_tower, paired_branch_step, paired_action, representation_indices] <;>
      simp [ope_100] <;> tauto

lemma sum_eq_sum_paired_components {M : Type} [AddCommMonoid M] (f : PrimitiveIdempotentData D OrthogonalMatrixSplitting → M) :
    ∑ k, f k = ∑ k : finite_pair_index_1 D OrthogonalMatrixSplitting, f k + (∑ g, f (paired_compatibility_data g) + ∑ g, f (map_bilinear_expression g)) := by
  rw [← compatibility_map_bijective.sum_comp, Fintype.sum_sum_type, Fintype.sum_sum_type]; rfl

lemma representation_row_bound {K : ℕ} (hμ : ∀ o g, (μ o g).1 = representation_indices n o g) (hr : ∀ o g row, (μ o g).2 row ≤ 8 * eval_eq_zero_of_aeval_eq_zero_of_indep (μ o g).1)
    (hn : ∀ k o, n k o ≤ K) (q p o) : (norm_sq_mul_pow_le_sum_of_squares π cl n μ op q p o).1 ≤ 2 * K := by
  rcases q with k | g
  · have := hn (pair_index_transform (op o) (op (π k.1.1 o)) k) o
    simp only [norm_sq_mul_pow_le_sum_of_squares, chain_matrix_data, Sum.elim_inl]; split_ifs <;> omega
  · simp only [norm_sq_mul_pow_le_sum_of_squares, normalized_chain_inverse, Sum.elim_inr]
    generalize rational_bound_of_scaled_adjoint_pair _ _ _ = g
    have a := representation_index_size_bounds (n := n) o g; have b := hr o g !op o; have := hn (paired_compatibility_data g) o; have := hn (map_bilinear_expression g) o
    fin_cases p <;> simp [algebraic_dependence_over_tower, hμ, representation_indices] at a b ⊢ <;> omega

lemma norm_bound_le_triple_sum (hμ : ∀ o g, (μ o g).1 = representation_indices n o g) (hr : ∀ o g row, (μ o g).2 row ≤ 8 * eval_eq_zero_of_aeval_eq_zero_of_indep (μ o g).1) :
    ∑ q, ∑ o, ∑ p, (norm_sq_mul_pow_le_sum_of_squares π cl n μ op q p o).1 ≤ 3 * ∑ k, ∑ o, n k o := by
  rw [sum_comm, sum_comm (f := n), mul_sum]
  refine sum_le_sum fun o _ => ?_
  rw [Fintype.sum_sum_type, sum_eq_sum_paired_components, mul_add]
  refine add_le_add ?_ ?_
  · rw [← (compatibility_map_apply (op o) fun k => op (π k o)).bijective.sum_comp fun k : finite_pair_index_1 D OrthogonalMatrixSplitting => n k o]
    simp [norm_sq_mul_pow_le_sum_of_squares, chain_matrix_data]; omega
  · simp only [norm_sq_mul_pow_le_sum_of_squares, normalized_chain_inverse, Sum.elim_inr]
    rw [sum_comm, sum_congr rfl fun p _ => (pair_transform_involutive (op o) p).bijective.sum_comp fun g =>
      algebraic_dependence_over_tower (op o) (μ o g) p, sum_comm, ← sum_add_distrib, mul_sum]
    refine sum_le_sum fun g _ => ?_
    have a := representation_index_size_bounds (n := n) o g; have b := hr o g !op o
    simp [algebraic_dependence_over_tower, hμ, representation_indices, Fin.sum_univ_five] at a b ⊢; omega

abbrev encard_ge_of_short_vector (q : finite_pair_index_1 D OrthogonalMatrixSplitting ⊕ PairedRepresentationBounds D OrthogonalMatrixSplitting) : ℕ := q.elim (fun _ => 640) fun _ => 1279

lemma sum_sq_coordinate_weights (o : X) : ∑ q, (∑ p, ((norm_sq_mul_pow_le_sum_of_squares π cl n μ op q p o).coordinate_weight : ℝ)) ^ 2 / encard_ge_of_short_vector q =
    (∑ k : finite_pair_index_1 D OrthogonalMatrixSplitting, (n k o : ℝ) ^ 2) / 640 + submodule_dimension_bound_of_span (μ o) (op o) / 1279 := by
  rw [Fintype.sum_sum_type]
  congr 1
  · conv_rhs => rw [← (compatibility_map_apply (op o) fun k => op (π k o)).bijective.sum_comp, sum_div]
    simp [has_normalized_inverse_data.coordinate_weight, norm_sq_mul_pow_le_sum_of_squares, chain_matrix_data]
  · rw [submodule_dimension_bound_of_span, sum_div]; rfl

end
end Ari_102.PolynomialEliminationData.dedekind_bound_1.DirectionalValuationData
