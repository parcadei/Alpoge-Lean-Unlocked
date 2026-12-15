import P.ExistsRingMapsWithNilpotentImages_M75166
set_option autoImplicit false

namespace ArithmeticPolynomials_5.Q
def exists_ring_maps_with_nilpotent_images (k x : ℕ) : ℕ := x ^ 2 ^ k
def ContainsSpecialLinear_1 (R : ℕ) : Prop := 65536 ≤ R
theorem refinement_succ_eq_mul (k x : ℕ) : exists_ring_maps_with_nilpotent_images (k + 1) x = exists_ring_maps_with_nilpotent_images k x * exists_ring_maps_with_nilpotent_images k x := by rw [exists_ring_maps_with_nilpotent_images, exists_ring_maps_with_nilpotent_images, pow_succ, pow_mul, sq]
theorem map_polynomial_map (a b x : ℕ) : exists_ring_maps_with_nilpotent_images a (exists_ring_maps_with_nilpotent_images b x) = exists_ring_maps_with_nilpotent_images (a + b) x := by rw [exists_ring_maps_with_nilpotent_images, exists_ring_maps_with_nilpotent_images, exists_ring_maps_with_nilpotent_images, ← pow_mul, ← pow_add, add_comm]
theorem refinement_mono_left {a b : ℕ} (h : a ≤ b) (x : ℕ) : exists_ring_maps_with_nilpotent_images a x ≤ exists_ring_maps_with_nilpotent_images b x :=
  monotone_nat_of_le_succ (f := fun k => exists_ring_maps_with_nilpotent_images k x) (fun k => (Nat.le_mul_self _).trans_eq (refinement_succ_eq_mul k x).symm) h
theorem term_le_fibre_bound (k x : ℕ) : x ≤ exists_ring_maps_with_nilpotent_images k x := Nat.le_self_pow (by positivity) x
theorem matrix_diff_mono (k : ℕ) {x y : ℕ} (h : x ≤ y) : exists_ring_maps_with_nilpotent_images k x ≤ exists_ring_maps_with_nilpotent_images k y := Nat.pow_le_pow_left h _
theorem ContainsSpecialLinear_1.mono {R R' : ℕ} (h : ContainsSpecialLinear_1 R) (h' : R ≤ R') : ContainsSpecialLinear_1 R' := le_trans h h'
theorem ContainsSpecialLinear_1.exists_ring_maps_with_nilpotent_images {R : ℕ} (h : ContainsSpecialLinear_1 R) (j : ℕ) : ContainsSpecialLinear_1 (exists_ring_maps_with_nilpotent_images j R) := h.mono (term_le_fibre_bound j R)
def Le (j R a : ℕ) : Prop := ContainsSpecialLinear_1 R → a ≤ exists_ring_maps_with_nilpotent_images j R
namespace Le
variable {j R a b : ℕ}
theorem measure_singleton_eq_zero (h : a ≤ R) : Le j R a := fun _ => h.trans (term_le_fibre_bound j R)
theorem exists_exponential_counting_parameters (h : a ≤ 65536 := by norm_num) : Le j R a := fun hR => (h.trans hR).trans (term_le_fibre_bound j R)
theorem bounded_projection_nat_cast (h : a ≤ 65536) : Le j R a := exists_exponential_counting_parameters h
theorem mul (ha : Le j R a) (hb : Le j R b) : Le (j + 1) R (a * b) := fun hR =>
  (Nat.mul_le_mul (ha hR) (hb hR)).trans_eq (refinement_succ_eq_mul j R).symm
theorem add (ha : Le j R a) (hb : Le j R b) : Le (j + 1) R (a + b) := fun hR =>
  ((add_le_add (ha hR) (hb hR)).trans_eq (two_mul _).symm).trans
    ((Nat.mul_le_mul_right _ (le_trans (by norm_num) (hR.exists_ring_maps_with_nilpotent_images j))).trans_eq (refinement_succ_eq_mul j R).symm)
theorem sq_le_sum_norm_pow_sq (ha : Le j R a) : Le (j + 1) R (a ^ 2) := _root_.sq a ▸ ha.mul ha
theorem pow (i : ℕ) (ha : Le j R a) (hb : b ≤ 2 ^ i) : Le (j + i) R (a ^ b) := fun hR => (Nat.pow_le_pow_left (ha hR) b).trans
  ((Nat.pow_le_pow_right (le_trans (by norm_num) (hR.exists_ring_maps_with_nilpotent_images j)) hb).trans_eq ((map_polynomial_map i j R).trans (by rw [add_comm])))
end Le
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
theorem growth_comp_le {j k x y : ℕ} (h : y ≤ T k x) : T j y ≤ T (j + k + 1) x :=
  (matrix_diff_mono j (flat_local_transfer_1 1 k (Le.add (j := 0) (.measure_singleton_eq_zero h) .exists_exponential_counting_parameters) le_rfl)).trans_eq ((map_polynomial_map _ _ _).trans (by rw [T]; congr 1; omega))
theorem iterated_bound_of_le {j k x y : ℕ} (n : ℕ) (h : y ≤ T k x) (hn : j + k + 1 ≤ n := by omega) : T j y ≤ T n x := box_integer_coordinates (growth_comp_le h) hn le_rfl
theorem lie_factor_iso_scale (k x : ℕ) : 2 ^ k ≤ T k x := (Nat.lt_pow_self (by omega)).le
theorem toT {a k x : ℕ} (h : a ≤ T k x) : a ≤ ArithmeticPolynomials_5.T k x := h.trans (by
  clear h
  induction k with
  | zero => exact (pow_one _).le
  | succ k ih => exact ((refinement_succ_eq_mul _ _).trans_le (Nat.mul_le_mul ih ih)).trans (ArithmeticPolynomials_5.reduced_gram_coordinate_bound (ArithmeticPolynomials_5.contains_special_linear_growth k x)))
theorem growth_function_le_double_exp {k x n : ℕ} (h : k + x + 4 ≤ n) : T k x ≤ 2 ^ 2 ^ n := by
  have a : ∀ y i, y + 2 ^ i ≤ 2 ^ (y + i) := fun y i => by
    rw [pow_add]; nlinarith [Nat.lt_two_pow_self (n := y), Nat.one_le_two_pow (n := i)]
  refine (Nat.pow_le_pow_left ((a x 16).trans (Nat.pow_le_pow_right two_pos (a x 4))) _).trans ?_
  rw [← pow_mul, ← pow_add]
  exact Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos (by omega))
theorem growth_bound_of_le_growth_function {a k x n : ℕ} (h : a ≤ T k x) (deformed_anticommutator : 2 ≤ x) (hn : k + 5 ≤ n := by omega) : a ≤ x ^ 2 ^ n := by
  have b : 2 ^ 31 ≤ x ^ 31 := Nat.pow_le_pow_left deformed_anticommutator 31
  refine h.trans ((Nat.pow_le_pow_left (show x + 65536 ≤ x ^ 2 ^ 5 by rw [show 2 ^ 5 = 31 + 1 from rfl, pow_succ]; nlinarith) _).trans ?_)
  rw [← pow_mul, ← pow_add]
  exact Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right two_pos (by omega))

end ArithmeticPolynomials_5.Q
