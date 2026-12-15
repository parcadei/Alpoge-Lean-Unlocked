import P.ExistsRingMapsWithNilpotentImages_M07940
set_option autoImplicit false

namespace ArithmeticPolynomials_5
def ContainsSpecialLinear_1 (R : ℕ) : Prop := 65536 ≤ R
theorem refinement_succ_eq_mul (k x : ℕ) : exists_ring_maps_with_nilpotent_images (k + 1) x = 2 ^ exists_ring_maps_with_nilpotent_images k x := rfl
theorem map_polynomial_map (a b x : ℕ) : exists_ring_maps_with_nilpotent_images a (exists_ring_maps_with_nilpotent_images b x) = exists_ring_maps_with_nilpotent_images (a + b) x := by
  induction a with
  | zero => rw [Nat.zero_add]; rfl
  | succ a ih => rw [refinement_succ_eq_mul, ih, Nat.add_right_comm, refinement_succ_eq_mul]
theorem refinement_mono_left {a b : ℕ} (h : a ≤ b) (x : ℕ) : exists_ring_maps_with_nilpotent_images a x ≤ exists_ring_maps_with_nilpotent_images b x :=
  monotone_nat_of_le_succ (f := fun k => exists_ring_maps_with_nilpotent_images k x) (fun _ => Nat.lt_two_pow_self.le) h
theorem term_le_fibre_bound (k x : ℕ) : x ≤ exists_ring_maps_with_nilpotent_images k x := refinement_mono_left (Nat.zero_le k) x
theorem matrix_diff_mono (k : ℕ) {x y : ℕ} (h : x ≤ y) : exists_ring_maps_with_nilpotent_images k x ≤ exists_ring_maps_with_nilpotent_images k y := by
  induction k with
  | zero => exact h
  | succ k ih => exact Nat.pow_le_pow_right two_pos ih
theorem ContainsSpecialLinear_1.mono {R has_prescribed_valuation_weights_1 : ℕ} (h : ContainsSpecialLinear_1 R) (h2 : R ≤ has_prescribed_valuation_weights_1) : ContainsSpecialLinear_1 has_prescribed_valuation_weights_1 := le_trans h h2
def Le (j R a : ℕ) : Prop := ContainsSpecialLinear_1 R → a ≤ exists_ring_maps_with_nilpotent_images j R
theorem reduced_gram_coordinate_bound {x : ℕ} (h : ContainsSpecialLinear_1 x) : x * x ≤ 2 ^ x := by
  have h4 : 4 ≤ x := le_trans (by norm_num) h
  clear h
  induction x, h4 using Nat.le_induction with
  | base => norm_num
  | succ n hn ih => rw [pow_succ]; nlinarith
theorem ContainsSpecialLinear_1.exists_ring_maps_with_nilpotent_images {R : ℕ} (h : ContainsSpecialLinear_1 R) (j : ℕ) : ContainsSpecialLinear_1 (exists_ring_maps_with_nilpotent_images j R) := h.mono (term_le_fibre_bound j R)
namespace Le
variable {j R a b : ℕ}
theorem measure_singleton_eq_zero (h : a ≤ R) : Le j R a := fun _ => h.trans (term_le_fibre_bound j R)
theorem exists_exponential_counting_parameters (h : a ≤ 65536 := by norm_num) : Le j R a := fun hR => (h.trans hR).trans (term_le_fibre_bound j R)
theorem bounded_projection_nat_cast (h : a ≤ 65536) : Le j R a := exists_exponential_counting_parameters h
theorem hei_100 (h : a ≤ b) (hb : Le j R b) : Le j R a := fun hR => h.trans (hb hR)
theorem mono {k : ℕ} (h : Le j R a) (hjk : j ≤ k := by norm_num) : Le k R a := fun hR => (h hR).trans (refinement_mono_left hjk R)
theorem mul (ha : Le j R a) (hb : Le j R b) : Le (j + 1) R (a * b) := fun hR =>
  (Nat.mul_le_mul (ha hR) (hb hR)).trans (reduced_gram_coordinate_bound (hR.exists_ring_maps_with_nilpotent_images j))
theorem add (ha : Le j R a) (hb : Le j R b) : Le (j + 1) R (a + b) := fun hR => by
  have h1 := ha hR; have h2 := hb hR; have h3 := reduced_gram_coordinate_bound (hR.exists_ring_maps_with_nilpotent_images j); have h4 : 65536 ≤ exists_ring_maps_with_nilpotent_images j R := hR.exists_ring_maps_with_nilpotent_images j
  rw [refinement_succ_eq_mul]; nlinarith
theorem pow (ha : Le j R a) (hb : Le j R b) : Le (j + 2) R (a ^ b) := fun hR => by
  calc a ^ b ≤ (2 ^ exists_ring_maps_with_nilpotent_images j R) ^ b := Nat.pow_le_pow_left ((ha hR).trans Nat.lt_two_pow_self.le) b
    _ = 2 ^ (exists_ring_maps_with_nilpotent_images j R * b) := (pow_mul _ _ _).symm
    _ ≤ 2 ^ exists_ring_maps_with_nilpotent_images (j + 1) R := Nat.pow_le_pow_right two_pos ((Nat.mul_le_mul_left _ (hb hR)).trans (reduced_gram_coordinate_bound (hR.exists_ring_maps_with_nilpotent_images j)))
theorem norm_group_error_le (ha : Le j R a) : Le (j + 2) R a.factorial := (ha.pow ha).hei_100 a.factorial_le_pow
theorem max (ha : Le j R a) (hb : Le j R b) : Le j R (max a b) := fun hR => max_le (ha hR) (hb hR)
theorem fg_adjoin_and_is_transcendence_basis (ha : Le j R a) : Le j R (a - b) := ha.hei_100 (Nat.sub_le _ _)
theorem pol_100 {ι : Type} {s : Finset ι} {f : ι → ℕ} (hs : Le j R s.card) (hf : ∀ i ∈ s, Le j R (f i)) :
    Le (j + 1) R (∑ i ∈ s, f i) := fun hR =>
  (Finset.sum_le_card_nsmul s f _ fun i hi => hf i hi hR).trans
    ((Nat.mul_le_mul_right _ (hs hR)).trans (reduced_gram_coordinate_bound (hR.exists_ring_maps_with_nilpotent_images j)))
end Le
def abs_le_iterate (j R : ℕ) (x : ℝ) : Prop := ∃ a : ℕ, |x| ≤ a ∧ Le j R a
namespace abs_le_iterate
variable {j R b : ℕ} {x y : ℝ}
theorem measure_singleton_eq_zero (h0 : 0 ≤ x) (h : x ≤ R) : abs_le_iterate j R x := ⟨R, by rwa [abs_of_nonneg h0], Le.measure_singleton_eq_zero le_rfl⟩
theorem exists_exponential_counting_parameters (h : |x| ≤ 65536 := by norm_num) : abs_le_iterate j R x := ⟨65536, by exact_mod_cast h, Le.exists_exponential_counting_parameters⟩
theorem derivation_valuation_bound_mono (h : Le j R b) : abs_le_iterate j R b := ⟨b, (Nat.abs_cast b).le, h⟩
theorem hei_100 (h : |x| ≤ |y|) (hy : abs_le_iterate j R y) : abs_le_iterate j R x := let ⟨a, h1, h2⟩ := hy; ⟨a, h.trans h1, h2⟩
theorem mono {k : ℕ} (h : abs_le_iterate j R x) (hjk : j ≤ k := by norm_num) : abs_le_iterate k R x :=
  let ⟨a, h1, h2⟩ := h; ⟨a, h1, h2.mono hjk⟩
theorem add (hx : abs_le_iterate j R x) (hy : abs_le_iterate j R y) : abs_le_iterate (j + 1) R (x + y) :=
  let ⟨a, h1, h2⟩ := hx; let ⟨b, h3, h4⟩ := hy
  ⟨a + b, (abs_add_le _ _).trans (by push_cast; linarith), h2.add h4⟩
theorem mul (hx : abs_le_iterate j R x) (hy : abs_le_iterate j R y) : abs_le_iterate (j + 1) R (x * y) :=
  let ⟨a, h1, h2⟩ := hx; let ⟨b, h3, h4⟩ := hy
  ⟨a * b, by rw [abs_mul]; push_cast; gcongr, h2.mul h4⟩
theorem pow (hx : abs_le_iterate j R x) (hb : Le j R b) : abs_le_iterate (j + 2) R (x ^ b) :=
  let ⟨a, h1, h2⟩ := hx
  ⟨a ^ b, by rw [abs_pow]; push_cast; gcongr, h2.pow hb⟩
theorem max (hx : abs_le_iterate j R x) (hy : abs_le_iterate j R y) : abs_le_iterate j R (max x y) := by
  rcases max_choice x y with h | h <;> rwa [h]
theorem valuation_lifting_of_independent_triple (hx : abs_le_iterate j R x) : abs_le_iterate j R |x| := hx.hei_100 (abs_abs x).le
theorem exp (hx : abs_le_iterate j R x) : abs_le_iterate (j + 2) R (Real.exp x) :=
  let ⟨a, h1, h2⟩ := hx
  ⟨3 ^ a, by
    rw [Real.abs_exp]; push_cast
    calc Real.exp x ≤ Real.exp (a * 1) := Real.exp_le_exp.2 (by rw [mul_one]; exact (le_abs_self x).trans h1)
      _ = Real.exp 1 ^ a := Real.exp_nat_mul 1 a
      _ ≤ 3 ^ a := by gcongr; exact (Real.exp_one_lt_d9.trans (by norm_num)).le, Le.pow Le.exists_exponential_counting_parameters h2⟩
theorem bounded_sum_nat_ceil (hx : abs_le_iterate j R x) : Le j R ⌈x⌉₊ :=
  let ⟨_, h1, h2⟩ := hx; h2.hei_100 (Nat.ceil_le.2 ((le_abs_self x).trans h1))
end abs_le_iterate

def T (k x : ℕ) : ℕ := exists_ring_maps_with_nilpotent_images k (x + 65536)
theorem contains_special_linear_growth (k x : ℕ) : ContainsSpecialLinear_1 (T k x) := (Nat.le_add_left _ _).trans (term_le_fibre_bound k _)
theorem le_iterate (k x : ℕ) : x ≤ T k x := (Nat.le_add_right _ _).trans (term_le_fibre_bound k _)
theorem transform_mono {j k x y : ℕ} (h : j ≤ k) (h' : x ≤ y) : T j x ≤ T k y :=
  (refinement_mono_left h _).trans (matrix_diff_mono _ (Nat.add_le_add_right h' _))
theorem box_integer_coordinates {a j k x y : ℕ} (h : a ≤ T j x) (hjk : j ≤ k := by omega) (hxy : x ≤ y := by omega) : a ≤ T k y :=
  h.trans (transform_mono hjk hxy)
theorem exists_alg_hom_of_relations {a x : ℕ} (k : ℕ) (h : a ≤ x := by omega) : a ≤ T k x := h.trans (le_iterate k x)
theorem flat_local_transfer_1 {a n x : ℕ} (j k : ℕ) (h : Le j (T k x) a) (hn : j + k ≤ n := by omega) : a ≤ T n x :=
  box_integer_coordinates ((h (contains_special_linear_growth k x)).trans_eq (map_polynomial_map j k _)) hn le_rfl
theorem le_succ_iterate_of_abs_le {a : ℝ} {n x : ℕ} (j k : ℕ) (h : abs_le_iterate j (T k x) a) (hn : j + k ≤ n := by omega) : a ≤ T n x :=
  let ⟨_, h1, h2⟩ := h; ((le_abs_self a).trans h1).trans (Nat.cast_le.2 (flat_local_transfer_1 j k h2 hn))
theorem Le.T {j R a : ℕ} (k : ℕ) (h : Le j R a) : Le (k + (j + 1)) R (T k a) := fun hR =>
  (matrix_diff_mono k ((h.add Le.exists_exponential_counting_parameters) hR)).trans_eq (map_polynomial_map _ _ _)
theorem growth_comp_le {j k x y : ℕ} (h : y ≤ T k x) : T j y ≤ T (j + k + 1) x := flat_local_transfer_1 (j + (0 + 1)) k ((Le.measure_singleton_eq_zero h).T j)
theorem iterate_le_index_mul (j n x : ℕ) : (T j)^[n] x ≤ T ((j + 1) * n) x := by
  induction n with
  | zero => exact le_iterate _ _
  | succ n ih => rw [Function.iterate_succ_apply']; exact box_integer_coordinates (growth_comp_le ih) (le_of_eq (by ring))
theorem add_le_refinement (k x : ℕ) : x + k ≤ exists_ring_maps_with_nilpotent_images k x := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => exact Nat.succ_le_of_lt (ih.trans_lt Nat.lt_two_pow_self)
theorem recursive_growth_le (k x : ℕ) : T k x ≤ exists_ring_maps_with_nilpotent_images (k + x + 4) 1 := by
  rw [← map_polynomial_map, ← map_polynomial_map, T, add_comm]
  exact matrix_diff_mono _ (add_le_refinement x _)

example {x a b : ℕ} (ha : a ≤ x) (hb : b ≤ T 3 x) : (a + 2) ^ b * b.factorial + 7 ≤ T 20 x := by
  have ha := exists_alg_hom_of_relations 3 ha
  refine flat_local_transfer_1 9 3 ?_
  repeat' first | exact Le.measure_singleton_eq_zero (by with_reducible assumption) | (apply Le.bounded_projection_nat_cast; decide) | apply Le.add | apply Le.mul | apply Le.pow | apply Le.norm_group_error_le

end ArithmeticPolynomials_5
