import P.TupleHeightWeight_M75772

namespace NumberFieldEmbeddings_1

open NumberFieldPolynomials_6 ind_102.val_166

open private computable_field_bound_of_components from P.ComputableFieldBoundOfComponents_M65116

variable {e C : ℕ → ℕ → ℕ} {α : Type} [Primcodable α] {g N d k r : α → ℕ}

theorem computable_bound_2 (he : Computable₂ e) : Computable₂ fun k n => bound (e k) n := by
  have hs : Computable₂ fun k n => con_101 (e k) n := by
    obtain ⟨f, hf, lie_generators_eq_smul⟩ : ∃ f : ℕ × ℕ → ℕ, Computable f ∧ ∀ k n, e k n = f (k, n) := ⟨_, he, fun _ _ => rfl⟩
    simp only [Computable₂, con_101, lie_generators_eq_smul]
    fun_prop
  exact iterate (h := fun (x : ℕ × ℕ) n => con_101 (e x.1) n) (n := fun x => x.2 + 1) (g := fun x => x.2)
    (hs.comp (Computable.fst.comp .fst) .snd) (Computable.succ.comp .snd) .snd

theorem computable_tuple_height_weight : Computable tuple_height_weight := computable_list_sum_3 (map computable_integer_tuple_list (tuple_height .snd))

theorem computable_list_transform_1 : Computable list_complexity_bound_1 := by
  unfold list_complexity_bound_1
  fun_prop

variable (hg : Computable g) (hN : Computable N)
include hg hN

theorem computable_polynomial_order_bound (hk : Computable k) : Computable fun x => polynomial_order_bound (g x) (N x) (k x) := by
  unfold polynomial_order_bound
  fun_prop

theorem computable_projective_weight (hk : Computable k) : Computable fun x => projective_weight (k x) (g x) (N x) := by
  unfold projective_weight
  fun_prop

theorem degree_list_computable (hd : Computable d) : Computable fun x => degree_bound_of_parameters (g x) (N x) (d x) := by
  unfold degree_bound_of_parameters
  fun_prop

theorem computable_list_size_bound (hd : Computable d) : Computable fun x => list_size_bound (g x) (N x) (d x) := by
  have hk := computable_genus_degree_bound.comp hg hN
  unfold list_size_bound number_field_polynomial_degree_bound
  exact add (mul hd (add (add (mul (add (computable_projective_weight hg hN hk) (.const 1)) hk) (.const 1))
    (computable_list_transform_1.comp hd))) (.const 1)

theorem computable_polynomial_degree_bound_7 (hr : Computable r) : Computable fun x => separated_basis_degree_bound (g x) (N x) (r x) := by
  have hk := computable_genus_degree_bound.comp hg hN
  unfold separated_basis_degree_bound
  exact add (add (add (add (computable_projective_weight hg hN hk) (mul hr (pow hN (mul (.const 2) hg)))) hr) hk) (.const 1)

theorem computable_parameterized_polynomial_bound (he : Computable₂ e) (hk : Computable k) (hr : Computable r) :
    Computable fun x => polynomial_complexity_bound_of_sequence (e (k x)) (g x) (N x) (r x) := by
  have : Computable fun x => (N x ^ (2 * g x) + 1) * polynomial_level_bound (g x) (N x) := by
    unfold polynomial_level_bound
    fun_prop
  unfold polynomial_complexity_bound_of_sequence
  exact add ((computable_bound_2 he).comp hk (computable_polynomial_degree_bound_7 hg hN hr)) this

theorem indexed_degree_list_computable (hd : Computable d) (hk : Computable k) :
    Computable fun x => period_degree_bound_1 (g x) (N x) (d x) (k x) := by
  have : Computable fun x => 3 ^ (1 + k x * 2 + 4 ^ g x * d x + d x) := by fun_prop
  unfold period_degree_bound_1
  exact add hk (mul (add (.const 1) hk)
    (pow (computable_polynomial_order_bound hg hN (add (.const 1) (computable_tuple_height_weight.comp this))) (.const 2)))

theorem computable_list_bound_1 (he : Computable₂ e) (hC : Computable₂ C) (hd : Computable d) :
    Computable fun x => computation_limit e C (g x) (N x) (d x) := by
  refine indexed_degree_list_computable hg hN hd ?_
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

theorem bounded_list_computable (he : Computable₂ e) (hC : Computable₂ C) (hd : Computable d) :
    Computable fun x => list_encoding_bound e C (g x) (N x) (d x) := by
  have level := degree_list_computable hg hN hd
  unfold list_encoding_bound
  exact add (computable_list_bound_1 hg hN he hC level) level

end NumberFieldEmbeddings_1
