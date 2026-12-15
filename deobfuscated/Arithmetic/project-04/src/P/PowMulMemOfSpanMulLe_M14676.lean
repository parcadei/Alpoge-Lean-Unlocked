import P.Core_M92971
import P.WeightedDegreeSequenceCondition_M01073
set_option autoImplicit false
open IntermediateField E291425 PolynomialExtensions_1 WeierstrassCoordinates_1 IntegralPolynomials.EffectiveForm_1
open Fintype (card)
open MvPolynomial (aeval)
open scoped Classical
noncomputable section
namespace FieldCoordinates_2

theorem mem_zero_part_iff_eventually_killed (x : ℕ) : A 0 x = ArithmeticPolynomials_5.T 99 x := by with_unfolding_all exact congrFun (rfl : A 0 = fun x => ArithmeticPolynomials_5.T 99 x) x
theorem iterate_bound_succ_1 (j x : ℕ) : A (j + 1) x = (A j)^[x + 99] x := by
  with_unfolding_all exact congrFun (rfl : A (j + 1) = fun x => (A j)^[x + 99] x) x
theorem iterate_le_iterate_of_le {G : ℕ → ℕ} (m : Monotone G) (l : ∀ x, x ≤ G x) {a b x y : ℕ} (h : a ≤ b) (h' : x ≤ y) : G^[a] x ≤ G^[b] y :=
  (m.iterate a h').trans (Function.monotone_iterate_of_id_le (fun x => l x) h y)
theorem monotone_and_extensive (j : ℕ) : Monotone (A j) ∧ ∀ x, x ≤ A j x := by
  induction j with
  | zero => exact ⟨fun _ _ h => by rw [mem_zero_part_iff_eventually_killed, mem_zero_part_iff_eventually_killed]; exact ArithmeticPolynomials_5.transform_mono le_rfl h, fun x => by rw [mem_zero_part_iff_eventually_killed]; exact ArithmeticPolynomials_5.le_iterate 99 x⟩
  | succ j ih => exact ⟨fun _ _ h => by rw [iterate_bound_succ_1, iterate_bound_succ_1]; exact iterate_le_iterate_of_le ih.1 ih.2 (Nat.add_le_add_right h _) h,
      fun x => by rw [iterate_bound_succ_1]; exact iterate_le_iterate_of_le ih.1 ih.2 (Nat.zero_le _) le_rfl⟩
theorem valuation_bound_mono_3 (j : ℕ) : Monotone (A j) := (monotone_and_extensive j).1
theorem le_expanded_bound_of_level_le (j x : ℕ) : x ≤ A j x := (monotone_and_extensive j).2 x
theorem iterate_mono_3 (j : ℕ) {a b x y : ℕ} (h : a ≤ b) (h' : x ≤ y) : (A j)^[a] x ≤ (A j)^[b] y := iterate_le_iterate_of_le (valuation_bound_mono_3 j) (le_expanded_bound_of_level_le j) h h'
theorem le_iterate_bounded_step (j a x : ℕ) : x ≤ (A j)^[a] x := iterate_mono_3 j (Nat.zero_le a) le_rfl
theorem iterate_le_succ_level (j : ℕ) {n x y : ℕ} (h : n ≤ y + 99) (h' : x ≤ y) : (A j)^[n] x ≤ A (j + 1) y :=
  (iterate_mono_3 j h h').trans_eq (iterate_bound_succ_1 j y).symm
theorem generated_subring_le {j j' x x' : ℕ} (h : j ≤ j') (h' : x ≤ x') : A j x ≤ A j' x' :=
  (valuation_bound_mono_3 j h').trans (monotone_nat_of_le_succ (f := fun j => A j x') (fun j => iterate_le_succ_level j (n := 1) (by omega) le_rfl) h)
theorem small_index_estimate {k x y : ℕ} (j : ℕ) (h : k ≤ 99 := by omega) (h' : x ≤ y := by omega) : ArithmeticPolynomials_5.T k x ≤ A j y :=
  ((ArithmeticPolynomials_5.transform_mono h h').trans_eq (mem_zero_part_iff_eventually_killed y).symm).trans (generated_subring_le (Nat.zero_le j) le_rfl)
theorem iterate_mono_index_input {i j a x y : ℕ} (h : i ≤ j) (h' : x ≤ y) : (A i)^[a] x ≤ (A j)^[a] y := by
  induction a with
  | zero => exact h'
  | succ a ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply']; exact generated_subring_le h ih
theorem up {i j n a x : ℕ} (h : a ≤ (A j)^[n] x) (e : i ≤ j := by omega) : A i a ≤ (A j)^[n + 1] x := by
  rw [Function.iterate_succ_apply']; exact generated_subring_le e h
theorem weighted_polynomial_submodule_of_lattice_pairs {i i' j x y : ℕ} (e : i ≤ j := by omega) (e' : i' ≤ j := by omega) (h : x ≤ y := by omega) : A i (A i' x) ≤ A (j + 1) y :=
  (up (up (n := 0) h e') e).trans (iterate_le_succ_level j (by omega) le_rfl)
theorem index_bound_transfer {i i' i'' j x y : ℕ} (e : i ≤ j := by omega) (e' : i' ≤ j := by omega) (e'' : i'' ≤ j := by omega)
    (h : x ≤ y := by omega) : A i (A i' (A i'' x)) ≤ A (j + 1) y :=
  (up (up (up (n := 0) h e'') e') e).trans (iterate_le_succ_level j (by omega) le_rfl)
theorem special_linear_small_rank (j x : ℕ) : x + 65536 ≤ A j x := small_index_estimate (k := 0) (x := x) j
theorem reduce_to_relatively_closed_field {a x : ℕ} (j k : ℕ) (h : ArithmeticPolynomials_5.Le k (ArithmeticPolynomials_5.T 0 x) a) (hk : k ≤ 99 := by omega) : a ≤ A j x :=
  (ArithmeticPolynomials_5.flat_local_transfer_1 (n := k) k 0 h).trans (small_index_estimate j)

variable {g g' : ℕ}
theorem normalized_inverse_mono {σ : Type} {P : MvPolynomial σ ℤ} (e : g ≤ g') (h : Bounded_1 g P) : Bounded_1 g' P :=
  ⟨h.1.trans e, h.2.trans (Nat.pow_le_pow_right two_pos e)⟩
theorem exceptional_mono_2 {σ K : Type} [CommRing K] {t : σ → K} (e : g ≤ g') : Exceptional_1 g t → Exceptional_1 g' t :=
  fun ⟨H, a, b, c⟩ => ⟨H, a, normalized_inverse_mono e b, c⟩
theorem NormalizedWeightCoordinates.mono {a : Alg_100} (h : NormalizedWeightCoordinates g a) (e : g ≤ g') : NormalizedWeightCoordinates g' a := exceptional_mono_2 e h
theorem NormalizedWeightCoordinates.pow_mul_mem_of_span_mul_le {a : Alg_100} (h : NormalizedWeightCoordinates g a) : a ∈ LevelFieldConditions g := subset_adjoin _ _ h
theorem level_field_conditions_mono (e : g ≤ g') : LevelFieldConditions g ≤ LevelFieldConditions g' := adjoin.mono _ _ _ fun _ h => NormalizedWeightCoordinates.mono h e
theorem PolynomialExpressionBound.mono {Ω τ : Type} [Field Ω] [Fintype τ] {y : τ → Ω} {u : Ω} (h : PolynomialExpressionBound y g u) (e : g ≤ g') : PolynomialExpressionBound y g' u :=
  ⟨h.1.trans e, exceptional_mono_2 e h.2⟩
theorem mem_algebraic_closure_iff_2 {Ω : Type} [Field Ω] [Algebra Alg_100 Ω] {s : Set Ω} {u : Ω} : u ∈ vanishing_of_monomial_relations s ↔ IsAlgebraic (adjoin Alg_100 s) u :=
  mem_algebraicClosure_iff (F := adjoin Alg_100 s)
section
end
end FieldCoordinates_2
