import P.Bounded_M07340

namespace NumberFieldEmbeddings_1.denominator_number_field_valuation_condition

open IdealMatrices LinearIndependenceBounds MatrixSubmodules_4
open private computable_growth_index_bound from P.ValuationCoverOfFiniteData_M85154

attribute [local irreducible] Computable

attribute [local fun_prop] computable_tower_constant computable_number_field_degree_bound computable_matrix_norm_scale
  computable_matrix_norm computable_polynomial_matrix computable_differential_dimension_bound computable_growth_index_bound

@[fun_prop] theorem computable_tuple_height_weight : Computable tuple_height_weight :=
  int_106.val_166.computable_list_sum_3 (int_106.val_166.map computable_integer_tuple_list (int_106.val_166.tuple_height .snd))

@[fun_prop] theorem computable_matrix_parameter : Computable trace_matrix_size_bound := by
  unfold trace_matrix_size_bound
  fun_prop

@[fun_prop] theorem computable_matrix_size_bound : Computable matrix_size_bound_4 := by
  unfold matrix_size_bound_4
  fun_prop

@[fun_prop] theorem computable_number_field_degree_bound_1 : Computable number_field_degree_bound := by
  unfold number_field_degree_bound
  fun_prop

@[fun_prop] theorem computable_number_field_parameter_1 : Computable field_degree_bound_4 := by
  unfold field_degree_bound_4
  fun_prop

@[fun_prop] theorem computable_number_field_function : Computable field_degree_threshold := by
  unfold field_degree_threshold
  fun_prop

@[fun_prop] theorem computable_field_auxiliary : Computable factorial_field_degree_bound := by
  unfold factorial_field_degree_bound
  fun_prop

@[fun_prop] theorem computable_field_constant : Computable weight_factor_condition := by
  unfold weight_factor_condition
  fun_prop

@[fun_prop] theorem computable_height_error : Computable height_error_term := by
  unfold height_error_term
  fun_prop

@[fun_prop] theorem computable_binary_polynomial_size_bound : Computable polynomial_size_bound_of_two_parameters := by
  unfold polynomial_size_bound_of_two_parameters
  fun_prop

@[fun_prop] theorem computable_extension_degree_bound : Computable factorial_two_pow_mul_self := by
  unfold factorial_two_pow_mul_self
  fun_prop

@[fun_prop] theorem computable_auxiliary_degree_bound_3 : Computable hom_family_extension_degree_bound := by
  unfold hom_family_extension_degree_bound
  fun_prop

@[fun_prop] theorem computable_field_bound_2 : Computable field_size_bound_3 := by
  unfold field_size_bound_3
  fun_prop

variable {α : Type} [Primcodable α] {b n S k : α → ℕ} (hb : Computable b) (hS : Computable S)
include hb hS

@[fun_prop] theorem computable_arithmetic_bound_2 : Computable fun a => counting_tower_bound (b a) (S a) := by
  unfold counting_tower_bound
  fun_prop

@[fun_prop] theorem computable_polynomial_level_bound : Computable fun a => polynomial_level_bound (b a) (S a) := by
  unfold polynomial_level_bound
  fun_prop

@[fun_prop] theorem computable_submodule_bound_2 : Computable fun a => submodule_bound_of_finite_ring_bounds (b a) (S a) := by
  unfold submodule_bound_of_finite_ring_bounds
  fun_prop

@[fun_prop] theorem computable_field_count_bound : Computable fun a => field_count_bound (b a) (S a) := by
  unfold field_count_bound
  fun_prop

@[fun_prop] theorem computable_field_degree_bound : Computable fun a => field_degree_bound_1 (b a) (S a) := by
  unfold field_degree_bound_1 field_degree_bound
  fun_prop

@[fun_prop] theorem computable_indexed_field_bound (hk : Computable k) : Computable fun a => field_size_bound_1 (b a) (S a) (k a) := by
  unfold field_size_bound_1 extension_degree_bound_2
  fun_prop

@[fun_prop] theorem computable_number_field_matrix_bound (hk : Computable k) : Computable fun a => number_field_matrix_bound (b a) (S a) (k a) := by
  simp only [number_field_matrix_bound, ← tuple_height_weight.eq_1]
  fun_prop

@[fun_prop] theorem computable_indexed_field_parameter (hk : Computable k) :
    Computable fun a => extension_degree_sum_bound (b a) (S a) (k a) := by
  have s : ∀ m (f : ℕ → ℕ), ∑ g ∈ .range m, f g = ((List.range m).map f).sum := fun _ _ => rfl
  simp only [extension_degree_sum_bound, s]
  fun_prop

variable (hn : Computable n)
include hn

@[fun_prop] theorem computable_field_complexity_bound : Computable fun a => field_complexity_bound (b a) (n a) (S a) := by
  simp only [field_complexity_bound]
  fun_prop

@[fun_prop] theorem computable_integral_bound_2 (hk : Computable k) :
    Computable fun a => finite_height_bound (b a) (n a) (k a) (S a) := by
  unfold finite_height_bound
  fun_prop

@[fun_prop] theorem computable_indexed_field_bound_1 (hk : Computable k) :
    Computable fun a => uniformization_size_bound (b a) (n a) (S a) (k a) := by
  have u : Computable fun B => B * 2 ^ B + 2 + (B * B + (B * 2 ^ B + 2)) + 1 + height_error_term B := by fun_prop
  have v : Computable fun x : ℕ × ℕ => x.2 + 3 ^ (towerConst_1 x.2 * (x.1 * x.1.factorial + x.1 + 1)) := by fun_prop
  have d : Computable fun a => (((16 * k a) ^ 2) ^ (2 * b a)).factorial * b a + (16 * k a) ^ 2 := by fun_prop
  have w : Computable fun a => field_size_bound_1 (b a) (S a) (k a) + (b a + b a + 1 + k a) := by fun_prop
  simpa only [uniformization_size_bound] using u.comp (int_106.val_166.add (int_106.val_166.add (v.comp (hn.pair d))
    (v.comp (hn.pair (computable_number_field_degree_bound_1.comp (int_106.val_166.add hb hk))))) w)

theorem computable_field_dimension_bound : Computable fun a => field_degree_bound_2 (b a) (n a) (S a) := by
  unfold field_degree_bound_2
  fun_prop

theorem computable_field_dimension_parameter : Computable fun a => field_degree_bound_3 (b a) (n a) (S a) := by
  have k := int_106.val_166.counting_profile_condition_factorial (computable_field_degree_bound hb hS)
  have l := computable_field_count_bound hb k
  have B := computable_indexed_field_bound_1 hb hS hn l
  have D := int_106.val_166.add (int_106.val_166.add (computable_integral_bound_2 hb B hn k)
    (int_106.val_166.mul (int_106.val_166.mul hn B) (int_106.val_166.mul (.const 2) (int_106.val_166.pow l (.const 2))))) B
  have u : Computable fun H => (H * H) ^ H * 2 ^ H * H ^ H + H := by fun_prop
  simpa only [field_degree_bound_3] using
    int_106.val_166.add (u.comp (int_106.val_166.pow (.const 3) (int_106.val_166.mul D D))) (int_106.val_166.add (int_106.val_166.add k D) D)

theorem computable_uniform_field_bound : Computable fun a => field_size_bound (b a) (n a) (S a) := by
  unfold field_size_bound
  fun_prop

end NumberFieldEmbeddings_1.denominator_number_field_valuation_condition
