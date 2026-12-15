import P.ExistsRingMapsWithNilpotentImages_M58304
import P.NormSqMulPowLeSumOfSquares_M62421
set_option autoImplicit false
noncomputable section
namespace PolynomialMatrix_4
variable {i j k R a : ℕ} {α β : Type}
theorem le_refinement_of_growth_bound (hR : ContainsSpecialLinear_1 R) (h : Le 99 (E 0 R) a) : a ≤ exists_ring_maps_with_nilpotent_images 99 R := h hR
namespace Le
theorem relation_term_value (h : a ≤ R) : Le j (E k R) a := measure_singleton_eq_zero (exists_alg_hom_of_relations k h)
theorem le_of_index_le (h : a ≤ E i R) (hik : i ≤ k) : Le j (E k R) a := measure_singleton_eq_zero (up h hik)
theorem le_card_fin {x : Fintype (Fin a)} (h : Le j R a) : Le j R (@Fintype.card (Fin a) x) := h.hei_100 (by convert (Fintype.card_fin a).le)
theorem le_card_sum [Fintype α] [Fintype β] {x : Fintype (α ⊕ β)} (h : Le j R (Fintype.card α)) (h' : Le j R (Fintype.card β)) :
    Le (j + 1) R (@Fintype.card (α ⊕ β) x) := (h.add h').hei_100 (by convert Fintype.card_sum.le)
theorem le_card_prod [Fintype α] [Fintype β] {x : Fintype (α × β)} (h : Le j R (Fintype.card α)) (h' : Le j R (Fintype.card β)) :
    Le (j + 1) R (@Fintype.card (α × β) x) := (h.mul h').hei_100 (by convert (Fintype.card_prod α β).le)
theorem le_card_option [Fintype α] {x : Fintype (Option α)} (h : Le j R (Fintype.card α)) :
    Le (j + 1) R (@Fintype.card (Option α) x) := (h.add (b := 1) exists_exponential_counting_parameters).hei_100 (by convert Fintype.card_option.le)
theorem le_card_subtype [Fintype α] {p : α → Prop} {x : Fintype {y // p y}} (h : Le j R (Fintype.card α)) :
    Le j R (@Fintype.card {y // p y} x) := h.hei_100 (Fintype.card_subtype_le p)
theorem le_card_fun [Fintype α] [Fintype β] {x : Fintype (α → β)} (h : Le j R (Fintype.card α)) (h' : Le j R (Fintype.card β)) :
    Le (j + 2) R (@Fintype.card (α → β) x) := (h'.pow h).hei_100 (by classical convert (Fintype.card_fun (α := α) (β := β)).le)
end Le
theorem add_le_of_power_bounds {b b' c y B : ℕ} {x A : ℝ} (hb : ContainsSpecialLinear_1 b') (h1 : b ≤ b') (h2 : c ≤ b') (exists_preimage_of_mem_degree_zero : 0 ≤ A) (hx : x ≤ A ^ c)
    (hy : (y : ℝ) ≤ A ^ c) (hB : B ≤ E j (b + ⌈x⌉₊)) : B + y ≤ E (j + 2) (b' + ⌈A⌉₊) := by
  have p : A ^ c ≤ (⌈A⌉₊ ^ c : ℕ) := by push_cast; exact pow_le_pow_left₀ exists_preimage_of_mem_degree_zero (Nat.le_ceil A) c
  have hR : ContainsSpecialLinear_1 (b' + ⌈A⌉₊) := hb.mono (Nat.le_add_right _ _)
  have q : b + ⌈A⌉₊ ^ c ≤ E 1 (b' + ⌈A⌉₊) := valuation_comparison_of_relations hR ((Le.measure_singleton_eq_zero (h1.trans (Nat.le_add_right _ _))).add
    ((Le.measure_singleton_eq_zero (Nat.le_add_left _ _)).pow (Le.measure_singleton_eq_zero (h2.trans (Nat.le_add_right _ _)))))
  refine con_101 hR ((Le.measure_singleton_eq_zero ?_).add (Le.measure_singleton_eq_zero (up ((Nat.cast_le.1 (hy.trans p)).trans ((Nat.le_add_left _ _).trans q)) (by omega))))
  rw [← exp_iterate_add]
  exact hB.trans (bound_mono_right j ((Nat.add_le_add_left (Nat.ceil_le.2 (hx.trans p)) b).trans q))
end PolynomialMatrix_4

namespace is_admissible_matrix
def labeled_family_agreement (c : ℕ) (f : ℝ → ℝ) : Prop := ∀ A : ℝ, 2 ≤ A → 0 ≤ f A ∧ f A ≤ A ^ c
namespace labeled_family_agreement
variable {f f' : ℝ → ℝ} {c c' : ℕ}
theorem differential_elimination_bound (h : labeled_family_agreement c f) (b : c ≤ c') : ∃ c ≤ c', ∀ A : ℝ, 2 ≤ A → 0 ≤ f A ∧ f A ≤ A ^ c := ⟨c, b, h⟩
theorem const (a : ℕ) : labeled_family_agreement a fun _ => a := fun A hA => ⟨Nat.cast_nonneg a,
  le_trans (show (a : ℝ) ≤ 2 ^ a by exact_mod_cast Nat.lt_two_pow_self.le) (pow_le_pow_left₀ zero_le_two hA a)⟩
theorem tendsto_of_flat_valuation_transfer : labeled_family_agreement 1 fun _ => 1 := by simpa using const 1
theorem exists_rescaled_parameter_bounds : labeled_family_agreement 2 fun _ => 2 := by simpa using const 2
theorem analytic_at_matrix_of : labeled_family_agreement 1 fun A => A := fun A h => ⟨by linarith, by simp⟩
theorem mul (h : labeled_family_agreement c f) (h' : labeled_family_agreement c' f') : labeled_family_agreement (c + c') fun A => f A * f' A := fun A hA =>
  ⟨mul_nonneg (h A hA).1 (h' A hA).1, by rw [pow_add]; exact mul_le_mul (h A hA).2 (h' A hA).2 (h' A hA).1 (by positivity)⟩
theorem add (h : labeled_family_agreement c f) (h' : labeled_family_agreement c' f') : labeled_family_agreement (c + c' + 1) fun A => f A + f' A := fun A hA => by
  refine ⟨add_nonneg (h A hA).1 (h' A hA).1, ?_⟩
  have a := (h A hA).2.trans (pow_le_pow_right₀ (by linarith) (Nat.le_add_right c c'))
  have b := (h' A hA).2.trans (pow_le_pow_right₀ (by linarith) (Nat.le_add_left c' c))
  have := mul_le_mul_of_nonneg_left hA (show 0 ≤ A ^ (c + c') by positivity)
  rw [pow_succ]
  show f A + f' A ≤ _
  linarith
theorem pow (h : labeled_family_agreement c f) (n : ℕ) : labeled_family_agreement (c * n) fun A => f A ^ n := fun A hA =>
  ⟨pow_nonneg (h A hA).1 n, by rw [pow_mul]; exact pow_le_pow_left₀ (h A hA).1 (h A hA).2 n⟩
end labeled_family_agreement
def cardinality_bound_function_condition (c : ℕ) (f : ℕ → ℕ) : Prop := ∀ W, 2 ≤ W → f W ≤ W ^ c
namespace cardinality_bound_function_condition
variable {f h : ℕ → ℕ} {a b : ℕ}
theorem differential_elimination_bound (x : cardinality_bound_function_condition a f) (y : a ≤ b) : ∃ c ≤ b, ∀ W, 2 ≤ W → f W ≤ W ^ c := ⟨a, y, x⟩
theorem const (k : ℕ) : cardinality_bound_function_condition k fun _ => k := fun _ h => Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left h k)
theorem analytic_at_matrix_of : cardinality_bound_function_condition 1 fun W => W := fun _ _ => by simp
theorem mul (x : cardinality_bound_function_condition a f) (y : cardinality_bound_function_condition b h) : cardinality_bound_function_condition (a + b) fun W => f W * h W := fun W w =>
  pow_add W a b ▸ Nat.mul_le_mul (x W w) (y W w)
theorem add (x : cardinality_bound_function_condition a f) (y : cardinality_bound_function_condition b h) : cardinality_bound_function_condition (a + b + 1) fun W => f W + h W := fun W w => by
  have h1 := (x W w).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right a b))
  have h2 := (y W w).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_left b a))
  have := Nat.mul_le_mul_left (W ^ (a + b)) w
  rw [pow_succ]
  show f W + h W ≤ _
  omega
theorem pow (x : cardinality_bound_function_condition a f) (k : ℕ) : cardinality_bound_function_condition (a * k) fun W => f W ^ k := fun W w => pow_mul W a k ▸ Nat.pow_le_pow_left (x W w) k
end cardinality_bound_function_condition
def sequence_growth_condition_3 (e : ℕ) (f : ℕ → ℕ) : Prop := ∀ N, f N ≤ (N + 2) ^ e
namespace sequence_growth_condition_3
variable {f h : ℕ → ℕ} {a b : ℕ}
theorem differential_elimination_bound (x : sequence_growth_condition_3 a f) (y : a ≤ b) : ∃ c ≤ b, ∀ N, f N ≤ (N + 2) ^ c := ⟨a, y, x⟩
theorem mono (x : sequence_growth_condition_3 a f) (y : a ≤ b) : sequence_growth_condition_3 b f := fun N => (x N).trans (Nat.pow_le_pow_right (by omega) y)
theorem const (c : ℕ) : sequence_growth_condition_3 c fun _ => c := fun N => Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) c)
theorem analytic_at_matrix_of : sequence_growth_condition_3 1 fun N => N := fun N => by simp
theorem mul (x : sequence_growth_condition_3 a f) (y : sequence_growth_condition_3 b h) : sequence_growth_condition_3 (a + b) fun N => f N * h N := fun N =>
  pow_add (N + 2) a b ▸ Nat.mul_le_mul (x N) (y N)
theorem add (x : sequence_growth_condition_3 a f) (y : sequence_growth_condition_3 b h) : sequence_growth_condition_3 (a + b + 1) fun N => f N + h N := fun N => by
  have h1 := (x N).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right a b))
  have h2 := (y N).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_left b a))
  rw [pow_succ]
  show f N + h N ≤ _
  nlinarith [Nat.zero_le ((N + 2) ^ (a + b) * N)]
theorem pow (x : sequence_growth_condition_3 a f) (k : ℕ) : sequence_growth_condition_3 (a * k) fun N => f N ^ k := fun N =>
  pow_mul (N + 2) a k ▸ Nat.pow_le_pow_left (x N) k
theorem comp (x : sequence_growth_condition_3 a f) (y : sequence_growth_condition_3 b h) : sequence_growth_condition_3 ((b + 2 + 1) * a) fun N => f (h N) := fun N =>
  (x _).trans ((y.add (const 2)).pow a N)
theorem norm_sq_mul_pow_le_sum_of_squares (κ : Type) [Fintype κ] : sequence_growth_condition_3 ((Fintype.card κ).factorial + (1 + 1 + 1) * Fintype.card κ) (period_coordinate_list.norm_sq_mul_pow_le_sum_of_squares κ) :=
  (const _).mul ((analytic_at_matrix_of.add (const 1)).pow _)
theorem analytic_growth_bound_of_local_estimates (κ : Type) [Fintype κ] : sequence_growth_condition_3 ((Fintype.card κ + (1 + 1) + 2 + 1) *
    ((Fintype.card κ).factorial + (1 + 1 + 1) * Fintype.card κ)) (period_coordinate_list.analytic_growth_bound_of_local_estimates κ) := (norm_sq_mul_pow_le_sum_of_squares κ).comp ((const _).mul (analytic_at_matrix_of.mul analytic_at_matrix_of))
end sequence_growth_condition_3
end is_admissible_matrix
