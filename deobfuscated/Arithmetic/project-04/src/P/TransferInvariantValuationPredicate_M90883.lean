import P.Core_M92971
import P.PowMulMemOfSpanMulLe_M14676
import P.PadicComplexValuation_M67588
set_option autoImplicit false
namespace IntegralPolynomialRelations_3

def A (j : ℕ) : ℕ → ℕ := FieldCoordinates_2.A (j + 5)
def U (c x : ℕ) : ℕ := (FieldCoordinates_2.A 3)^[c] x
theorem iterate_bound_succ_1 (j x : ℕ) : A (j + 1) x = (A j)^[x + 99] x := FieldCoordinates_2.iterate_bound_succ_1 (j + 5) x
theorem valuation_bound_mono_3 (j : ℕ) : Monotone (A j) := FieldCoordinates_2.valuation_bound_mono_3 _
theorem le_expanded_bound_of_level_le (j x : ℕ) : x ≤ A j x := FieldCoordinates_2.le_expanded_bound_of_level_le _ x
theorem iterate_mono_3 (j : ℕ) {a b x y : ℕ} (h : a ≤ b) (h' : x ≤ y) : (A j)^[a] x ≤ (A j)^[b] y := FieldCoordinates_2.iterate_mono_3 _ h h'
theorem le_iterate_bounded_step (j a x : ℕ) : x ≤ (A j)^[a] x := FieldCoordinates_2.le_iterate_bounded_step _ a x
theorem iterate_le_succ_level (j : ℕ) {n x y : ℕ} (h : n ≤ y + 99) (h' : x ≤ y) : (A j)^[n] x ≤ A (j + 1) y := FieldCoordinates_2.iterate_le_succ_level (j + 5) h h'
theorem index_comparison {j j' x x' : ℕ} (h : j ≤ j' + 5 := by omega) (h' : x ≤ x' := by omega) : FieldCoordinates_2.A j x ≤ A j' x' := FieldCoordinates_2.generated_subring_le h h'
theorem generated_subring_le {j j' x x' : ℕ} (h : j ≤ j') (h' : x ≤ x') : A j x ≤ A j' x' := FieldCoordinates_2.generated_subring_le (by omega) h'
theorem small_index_estimate {k x y : ℕ} (j : ℕ) (h : k ≤ 99 := by omega) (h' : x ≤ y := by omega) : ArithmeticPolynomials_5.T k x ≤ A j y := FieldCoordinates_2.small_index_estimate _ h h'
theorem iterate_mono_index_input {i j a x y : ℕ} (h : i ≤ j) (h' : x ≤ y) : (A i)^[a] x ≤ (A j)^[a] y := FieldCoordinates_2.iterate_mono_index_input (by omega) h'
theorem up {i j n a x : ℕ} (h : a ≤ (A j)^[n] x) (e : i ≤ j := by omega) : A i a ≤ (A j)^[n + 1] x := FieldCoordinates_2.up h (by omega)
theorem weighted_polynomial_submodule_of_lattice_pairs {i i' j x y : ℕ} (e : i ≤ j := by omega) (e' : i' ≤ j := by omega) (h : x ≤ y := by omega) : A i (A i' x) ≤ A (j + 1) y :=
  (up (up (n := 0) h e') e).trans (iterate_le_succ_level j (by omega) le_rfl)
theorem index_bound_transfer {i i' i'' j x y : ℕ} (e : i ≤ j := by omega) (e' : i' ≤ j := by omega) (e'' : i'' ≤ j := by omega)
    (h : x ≤ y := by omega) : A i (A i' (A i'' x)) ≤ A (j + 1) y :=
  (up (up (up (n := 0) h e'') e') e).trans (iterate_le_succ_level j (by omega) le_rfl)
theorem special_linear_small_rank (j x : ℕ) : x + 65536 ≤ A j x := FieldCoordinates_2.special_linear_small_rank _ x
theorem reduce_to_relatively_closed_field {a x : ℕ} (j k : ℕ) (h : ArithmeticPolynomials_5.Le k (ArithmeticPolynomials_5.T 0 x) a) (hk : k ≤ 99 := by omega) : a ≤ A j x := FieldCoordinates_2.reduce_to_relatively_closed_field _ k h hk
theorem zero_iterate_apply (x : ℕ) : U 0 x = x := rfl
theorem root_submonoid_le {c c' x x' : ℕ} (h : c ≤ c' := by omega) (h' : x ≤ x' := by omega) : U c x ≤ U c' x' := FieldCoordinates_2.iterate_mono_3 3 h h'
theorem le_upper_bound (c x : ℕ) : x ≤ U c x := FieldCoordinates_2.le_iterate_bounded_step 3 c x
theorem growth_comp_add (a b x : ℕ) : U a (U b x) = U (a + b) x := (Function.iterate_add_apply _ a b x).symm
theorem period_block_projection {a b c x y : ℕ} (h : y ≤ U b x) (e : a + b ≤ c := by omega) : U a y ≤ U c x :=
  (root_submonoid_le le_rfl h).trans ((growth_comp_add a b x).trans_le (root_submonoid_le e le_rfl))
theorem nat_growth_bound {j c x y : ℕ} (h : y ≤ U c x) (e : j ≤ 3 := by omega) : FieldCoordinates_2.A j y ≤ U (c + 1) x := FieldCoordinates_2.up h e
theorem bounded_power_estimate {k c x y : ℕ} (h : y ≤ U c x) (e : k ≤ 99 := by omega) : ArithmeticPolynomials_5.T k y ≤ U (c + 1) x := (FieldCoordinates_2.small_index_estimate 3 e le_rfl).trans (nat_growth_bound h)
theorem mul_le_succ_bound {a x : ℕ} (c k : ℕ) (h : ArithmeticPolynomials_5.Le k (ArithmeticPolynomials_5.T 0 (U c x)) a) (hk : k ≤ 99 := by omega) : a ≤ U (c + 1) x :=
  (FieldCoordinates_2.reduce_to_relatively_closed_field 3 k h hk).trans (nat_growth_bound le_rfl)
theorem add_le_succ_growth (c x : ℕ) : x + 65536 ≤ U (c + 1) x := (FieldCoordinates_2.special_linear_small_rank 3 x).trans (nat_growth_bound (le_upper_bound c x))
theorem iterate_u_le_coordinate_bound {c n x y : ℕ} (h : c * n ≤ y) (h' : x ≤ y) : (U c)^[n] x ≤ FieldCoordinates_2.A 4 y :=
  (congrFun (Function.iterate_mul (FieldCoordinates_2.A 3) c n) x).ge.trans (FieldCoordinates_2.iterate_le_succ_level 3 (by omega) h')
theorem nat_bound_of_small_constant {c x : ℕ} (h : c ≤ 65536 := by omega) : U c x ≤ (FieldCoordinates_2.A 4)^[2] x :=
  have := FieldCoordinates_2.special_linear_small_rank 4 x
  FieldCoordinates_2.iterate_le_succ_level 3 (by omega) (FieldCoordinates_2.le_expanded_bound_of_level_le 4 x)
theorem special_linear_of_iterate {n x y : ℕ} (j : ℕ) (h : n ≤ 99 := by omega) (h' : x ≤ y := by omega) : (FieldCoordinates_2.A 4)^[n] x ≤ A j y :=
  (FieldCoordinates_2.iterate_le_succ_level 4 (by omega) h').trans (FieldCoordinates_2.generated_subring_le (by omega) le_rfl)
theorem nat_bound_with_aux_index {c x y : ℕ} (j : ℕ) (h : c ≤ 65536 := by omega) (h' : x ≤ y := by omega) : U c x ≤ A j y := (nat_bound_of_small_constant h).trans (special_linear_of_iterate j (by omega) h')
theorem ack_succ_add (m n : ℕ) : ack (m + 1) n = (ack m)^[n + 1] 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [ack_succ_succ, ih, Function.iterate_succ_apply' _ (n + 1)]
theorem ack_le_field_coordinate_bound (j x : ℕ) : ack (j + 3) x ≤ FieldCoordinates_2.A j x := by
  induction j generalizing x with
  | zero =>
    rw [zero_add, ack_three]
    exact (Nat.sub_le _ _).trans ((Nat.pow_le_pow_right two_pos (by omega : x + 3 ≤ x + 65536)).trans (FieldCoordinates_2.small_index_estimate (k := 1) 0))
  | succ j ih =>
    rw [add_right_comm, ack_succ_add, FieldCoordinates_2.iterate_bound_succ_1]
    have := FieldCoordinates_2.special_linear_small_rank j x
    exact ((FieldCoordinates_2.valuation_bound_mono_3 j).le_iterate_of_le ih _ 1).trans ((FieldCoordinates_2.iterate_mono_3 j le_rfl (by omega : 1 ≤ FieldCoordinates_2.A j x)).trans
      (FieldCoordinates_2.iterate_mono_3 j (a := x + 1 + 1) (by omega) le_rfl))
theorem polynomial_method_bound {k c x y : ℕ} (h : y ≤ U c x) : PolynomialMethods.A k y ≤ U (k + c) x :=
  ((FieldCoordinates_2.valuation_bound_mono_3 3).le_iterate_of_le (ack_le_field_coordinate_bound 3) k y).trans (period_block_projection h le_rfl)
theorem transfer_invariant_valuation_predicate (j : ℕ) : PolynomialMethods.GradedFractionGenerators (A j) := ⟨valuation_bound_mono_3 j, fun R => (polynomial_method_bound (c := 0) le_rfl).trans (nat_bound_with_aux_index j)⟩
attribute [irreducible] A U
end IntegralPolynomialRelations_3
