import P.ExplicitInequalities_M86570
import P.ComputableTupleHeightWeight_M68729

namespace NumberFieldEmbeddings_1.exponential_integrability_flag_lifting.CommonModulusApproximation_1

open Finset NumberFieldPolynomials_6 ind_102.val_166

open private computable_field_bound_of_components from P.ComputableFieldBoundOfComponents_M65116

variable {e C : ℕ → ℕ → ℕ} {α : Type} [Primcodable α] {g N d k t : α → ℕ}

theorem computable_double_sum_range {f : α → ℕ → ℕ → ℕ} (ht : Computable t)
    (hf : Computable fun x : α × ℕ × ℕ => f x.1 x.2.1 x.2.2) :
    Computable fun x => ∑ g ∈ range (t x + 1), ∑ k ∈ range (t x + 1), f x g k :=
  show Computable fun x => ((List.range (t x + 1)).map fun g => ((List.range (t x + 1)).map (f x g)).sum).sum from
    computable_list_sum_3 (map (exists_preimage_of_polynomial_relation (resolution_step_of_smooth ht)) (computable_list_sum_3 (map (exists_preimage_of_polynomial_relation (resolution_step_of_smooth (ht.comp .fst)))
      (hf.comp ((Computable.fst.comp .fst).pair ((Computable.snd.comp .fst).pair .snd))))))

variable (he : Computable₂ e) (hC : Computable₂ C) (hg : Computable g) (hN : Computable N) (hd : Computable d)
include he hC hg hN hd

theorem computable_parameter_list : Computable fun x => list_computation_bound e C (g x) (N x) (d x) := by
  obtain ⟨r, hr, eval_append_rename_right⟩ : ∃ r, Computable r ∧ ∀ x, list_size_bound (g x) (N x) (d x) = r x :=
    ⟨_, computable_list_size_bound hg hN hd, fun _ => rfl⟩
  obtain ⟨c, hc, aeval_tower_eq_eval_map⟩ : ∃ c, Computable c ∧ ∀ x, cardinality_bound (g x) (N x) = c x :=
    ⟨_, Computable₂.comp (f := cardinality_bound) (ArithmeticAnalysis.computable_polynomial_complexity.comp computable_field_bound_of_components) hg hN,
      fun _ => rfl⟩
  obtain ⟨D, hD, lie_derivation_defects⟩ : ∃ D : α × ℕ → ℕ, Computable D ∧ ∀ x j, polynomial_complexity_bound_of_sequence (e j) (g x) (N x) (r x) = D (x, j) :=
    ⟨_, computable_parameterized_polynomial_bound (hg.comp .fst) (hN.comp .fst) he .snd (hr.comp .fst), fun _ _ => rfl⟩
  obtain ⟨T, hT, eT⟩ : ∃ T : α × ℕ → ℕ, Computable T ∧ ∀ x j, bound (e j) (separated_basis_degree_bound (g x) (N x) (r x)) = T (x, j) :=
    ⟨_, (computable_bound_2 he).comp .snd ((computable_polynomial_degree_bound_7 hg hN hr).comp .fst), fun _ _ => rfl⟩
  obtain ⟨m, hm, em⟩ : ∃ m, Computable m ∧ ∀ x,
      polynomial_order_bound (g x) (N x) ((List.range (d x + 1)).map fun j => D (x, j)).sum = m x :=
    ⟨_, computable_polynomial_order_bound hg hN (computable_list_sum_3 (map (exists_preimage_of_polynomial_relation (add hd (.const 1))) hD)), fun _ => rfl⟩
  obtain ⟨S, hS, logarithmic_error_bound_1⟩ : ∃ S : α × ℕ → ℕ, Computable S ∧ ∀ x j,
      ((List.range (T (x, j) + 1)).map (C j)).sum = S (x, j) :=
    ⟨_, computable_list_sum_3 (map (h := fun x n => C x.2 n) (exists_preimage_of_polynomial_relation (add hT (.const 1)))
      (hC.comp (Computable.snd.comp .fst) .snd)), fun _ _ => rfl⟩
  simp only [list_computation_bound, eval_append_rename_right, aeval_tower_eq_eval_map, lie_derivation_defects, eT, em, logarithmic_error_bound_1]
  fun_prop

theorem computable_auxiliary_list : Computable fun x => translated_frame_prime_degree_bound e C (g x) (N x) (d x) := by
  obtain ⟨r, hr, eval_append_rename_right⟩ : ∃ r, Computable r ∧ ∀ x, list_size_bound (g x) (N x) (d x) = r x :=
    ⟨_, computable_list_size_bound hg hN hd, fun _ => rfl⟩
  obtain ⟨D, hD, lie_derivation_defects⟩ : ∃ D : α × ℕ → ℕ, Computable D ∧ ∀ x j, polynomial_complexity_bound_of_sequence (e j) (g x) (N x) (r x) = D (x, j) :=
    ⟨_, computable_parameterized_polynomial_bound (hg.comp .fst) (hN.comp .fst) he .snd (hr.comp .fst), fun _ _ => rfl⟩
  obtain ⟨S, hS, logarithmic_error_bound_1⟩ : ∃ S, Computable S ∧ ∀ x, list_computation_bound e C (g x) (N x) (d x) = S x :=
    ⟨_, computable_parameter_list he hC hg hN hd, fun _ => rfl⟩
  obtain ⟨Z, int_109, eZ⟩ : ∃ Z, Computable Z ∧ ∀ x, tuple_height_weight (3 ^ (1 + S x * 2 + 4 ^ g x * d x + d x)) = Z x :=
    ⟨_, computable_tuple_height_weight.comp (by fun_prop), fun _ => rfl⟩
  simp only [translated_frame_prime_degree_bound, eval_append_rename_right, lie_derivation_defects, logarithmic_error_bound_1, eZ]
  exact add (computable_list_sum_3 (map (exists_preimage_of_polynomial_relation (add hd (.const 1))) hD)) (add (.const 1) int_109)

omit he hC hN in
theorem computable_polynomial_law_degree (hk : Computable k) : Computable fun x => polynomial_law_degree (g x) (k x) (d x) := by
  unfold polynomial_law_degree integral_degree_bound_7 matrix_dimension_bound_1
  fun_prop

attribute [local irreducible] Computable

omit hg hN in
theorem computable_prime_parameter (ht : Computable t) : Computable fun x => degree_threshold_2 e C (d x) (t x) := by
  unfold degree_threshold_2
  refine mul (.const 2) (counting_profile_condition_factorial (computable_double_sum_range (f := fun x g k =>
    (translated_frame_prime_degree_bound e C g (2 * matrix_dimension_bound_1 g) (polynomial_law_degree g k (d x)) + 2) * (2 * matrix_dimension_bound_1 g) ^ 2) ht ?_))
  have hN : Computable fun x : α × ℕ × ℕ => 2 * matrix_dimension_bound_1 x.2.1 := by
    unfold matrix_dimension_bound_1
    fun_prop
  have hD := computable_polynomial_law_degree (Computable.fst.comp .snd) (hd.comp .fst) (Computable.snd.comp .snd)
  have hT := computable_auxiliary_list he hC (Computable.fst.comp .snd) hN hD
  exact mul (add hT (.const 2)) (pow hN (.const 2))

omit hg hN in
theorem computable_prime_bound (ht : Computable t) : Computable fun x => height_degree_bound e C (d x) (t x) := by
  unfold height_degree_bound
  refine computable_double_sum_range (f := fun x g k => (list_complexity_bound_1 (polynomial_law_degree g k (d x)) + 2 * 64 ^ g + 2) *
    (((16 * (2 * matrix_dimension_bound_1 g * k) ^ 2) ^ g) ^ 2 + (4 ^ g * polynomial_law_degree g k (d x) + 2) *
      computation_limit e C g (2 * matrix_dimension_bound_1 g) (polynomial_law_degree g k (d x))) *
    (polynomial_law_degree g k (d x) * (2 * matrix_dimension_bound_1 g) ^ 2) + polynomial_law_degree g k (d x)) ht ?_
  have hN : Computable fun x : α × ℕ × ℕ => 2 * matrix_dimension_bound_1 x.2.1 := by
    unfold matrix_dimension_bound_1
    fun_prop
  have hD := computable_polynomial_law_degree (Computable.fst.comp .snd) (hd.comp .fst) (Computable.snd.comp .snd)
  obtain ⟨M, hM, leibniz_defect_le_1⟩ : ∃ M, Computable M ∧ ∀ x : α × ℕ × ℕ,
      computation_limit e C x.2.1 (2 * matrix_dimension_bound_1 x.2.1) (polynomial_law_degree x.2.1 x.2.2 (d x.1)) = M x :=
    ⟨_, computable_list_bound_1 (Computable.fst.comp .snd) hN he hC hD, fun _ => rfl⟩
  obtain ⟨S, hS, logarithmic_error_bound_1⟩ : ∃ S, Computable S ∧ ∀ x : α × ℕ × ℕ,
      list_complexity_bound_1 (polynomial_law_degree x.2.1 x.2.2 (d x.1)) = S x :=
    ⟨_, computable_list_transform_1.comp hD, fun _ => rfl⟩
  obtain ⟨L, hL, eL⟩ : ∃ L, Computable L ∧ ∀ x : α × ℕ × ℕ, polynomial_law_degree x.2.1 x.2.2 (d x.1) = L x := ⟨_, hD, fun _ => rfl⟩
  obtain ⟨V, hV, polynomial_eval_at_point⟩ : ∃ V, Computable V ∧ ∀ x : α × ℕ × ℕ, 2 * matrix_dimension_bound_1 x.2.1 = V x := ⟨_, hN, fun _ => rfl⟩
  simp only [leibniz_defect_le_1, logarithmic_error_bound_1]
  simp only [eL, polynomial_eval_at_point]
  fun_prop

omit hg hN hd in
theorem computable_binary_prime_function : Computable₂ (scaled_translated_frame_bound e C) := by
  have hT := computable_prime_parameter (α := (ℕ × ℕ) × ℕ × ℕ × ℕ) he hC (Computable.snd.comp .fst)
    (t := fun q => 8 * q.1.1 + q.2.1) (by fun_prop)
  have hL := computable_prime_bound (α := (ℕ × ℕ) × ℕ × ℕ × ℕ) he hC (Computable.snd.comp .fst)
    (t := fun q => 8 * q.1.1 + q.2.1) (by fun_prop)
  obtain ⟨T, hT, eT⟩ : ∃ T, Computable T ∧ ∀ q : (ℕ × ℕ) × ℕ × ℕ × ℕ, degree_threshold_2 e C q.1.2 (8 * q.1.1 + q.2.1) = T q :=
    ⟨_, hT, fun _ => rfl⟩
  obtain ⟨L, hL, eL⟩ : ∃ L, Computable L ∧ ∀ q : (ℕ × ℕ) × ℕ × ℕ × ℕ, height_degree_bound e C q.1.2 (8 * q.1.1 + q.2.1) = L q :=
    ⟨_, hL, fun _ => rfl⟩
  have step : Computable fun q : (ℕ × ℕ) × ℕ × ℕ × ℕ => ridout_reduction_of_small_coordinates e C q.1.2 (8 * q.1.1) q.2 := by
    simp only [ridout_reduction_of_small_coordinates, eT, eL, logarithmic_error_term, polynomial_level_bound]
    fun_prop
  have it : Computable fun a : ℕ × ℕ => (ridout_reduction_of_small_coordinates e C a.2 (8 * a.1))^[8 * a.1 + 1] (1, 1, 1) :=
    iterate step (by fun_prop) (.const _)
  unfold Computable₂ scaled_translated_frame_bound weight_factor
  exact mul (mul (.const 128) (add .snd (.const 1))) (snd (snd it))

end NumberFieldEmbeddings_1.exponential_integrability_flag_lifting.CommonModulusApproximation_1
