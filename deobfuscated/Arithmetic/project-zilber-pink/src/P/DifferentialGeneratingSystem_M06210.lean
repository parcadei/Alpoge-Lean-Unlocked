import P.ExistsUniformValuationBoundOfIsAlgebra_M02019

set_option autoImplicit false
namespace PolynomialMethods.J
abbrev Sc := ℕ → ℕ
def B (m : ℕ) : Sc := (ack m)^[9]
def DifferentialGeneratingSystem (m i : ℕ) (X : Sc → Prop) : Prop := ∀ F, GradedFractionGenerators F → B m ≤ F → X (mem_succ_of_bounded_iteration^[i] F)
def MonotoneSubadditiveFunctional (X : Sc → Prop) : Prop := ∀ F G, (∀ R, F R ≤ G R) → X F → X G
variable {m m' i i' : ℕ} {F G : Sc} {X : Sc → Prop}

theorem id_le_prime_power_window (g : GradedFractionGenerators F) (R : ℕ) : R ≤ F R := (NumberFieldPolynomials_5.polynomial_sum_range_bound le_rfl).trans (g.le R)
theorem iterate_le_succ_level (g : GradedFractionGenerators F) {a b : ℕ} (h : a ≤ b) (R : ℕ) : F^[a] R ≤ F^[b] R := Function.monotone_iterate_of_id_le (id_le_prime_power_window g) h R
theorem le_iteration_bound (g : GradedFractionGenerators F) (R : ℕ) : F R ≤ mem_succ_of_bounded_iteration F R := iterate_le_succ_level g (a := 1) (by decide) R
theorem graded_generators_iterate (g : GradedFractionGenerators F) : GradedFractionGenerators (mem_succ_of_bounded_iteration F) := ⟨g.mono.iterate _, fun R => (g.le R).trans (le_iteration_bound g R)⟩
theorem graded_fraction_generators_iterate (g : GradedFractionGenerators F) (i : ℕ) : GradedFractionGenerators (mem_succ_of_bounded_iteration^[i] F) := by
  induction i with
  | zero => exact g
  | succ i h => rw [Function.iterate_succ_apply']; exact graded_generators_iterate h
theorem le_iterate_bounded_step (g : GradedFractionGenerators F) (i : ℕ) : F ≤ mem_succ_of_bounded_iteration^[i] F := by
  induction i with
  | zero => exact le_rfl
  | succ i h => rw [Function.iterate_succ_apply']; exact fun R => (h R).trans (le_iteration_bound (graded_fraction_generators_iterate g i) R)
theorem localized_indicator_weight_sub_eq (g : GradedFractionGenerators F) (R : ℕ) : 1 ≤ F R := ((ack_pos 6 _).trans_eq (NumberFieldPolynomials_5.iterate_bound_succ (j := 8)).symm).trans_le (g.le R)
theorem le_derivation_finset_prod (g : GradedFractionGenerators F) (R : ℕ) : F R ≤ derivation_finset_prod F R := iterate_le_succ_level g (a := 1) (localized_indicator_weight_sub_eq g R) R
theorem graded_generators_derivation_prod (g : GradedFractionGenerators F) : GradedFractionGenerators (derivation_finset_prod F) :=
  ⟨fun _ _ h => (iterate_le_succ_level g (g.mono h) _).trans (g.mono.iterate _ h), fun R => (g.le R).trans (le_derivation_finset_prod g R)⟩
theorem valuation_matrix_aeval (m : ℕ) : Monotone (ack m) := ack_mono_right m
theorem generated_filtration_le_mul (h : m ≤ m') : B m ≤ B m' := (valuation_matrix_aeval m).iterate_le_of_le (fun R => ack_mono_left R h) 9
theorem graded_fraction_generators_of_six_le (h : 6 ≤ m) : GradedFractionGenerators (B m) := ⟨(valuation_matrix_aeval m).iterate _, generated_filtration_le_mul h⟩
theorem ack_le_bound (m R : ℕ) : ack m R ≤ B m R := Function.monotone_iterate_of_id_le (fun x => (lt_ack_right m x).le) (by decide : 1 ≤ 9) R

theorem DifferentialGeneratingSystem.at (h : DifferentialGeneratingSystem m i X) (g : GradedFractionGenerators F) (l : B m' ≤ F) (i' : ℕ) (a : m ≤ m' := by decide) (b : i ≤ i' := by decide) : X (mem_succ_of_bounded_iteration^[i'] F) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le b
  rw [Function.iterate_add_apply]
  exact h _ (graded_fraction_generators_iterate g k) (((generated_filtration_le_mul a).trans l).trans (le_iterate_bounded_step g k))
theorem DifferentialGeneratingSystem.is_term_fintype_sum (k : ℕ) (h : ∀ F, GradedFractionGenerators F → B m ≤ F → X (mem_succ_of_bounded_iteration^[k] (mem_succ_of_bounded_iteration^[i] F))) : DifferentialGeneratingSystem m (k + i) X := fun F g l => by
  rw [Function.iterate_add_apply]; exact h F g l
theorem DifferentialGeneratingSystem.exists_bounded_homogeneous_matrix (h : ∀ F, GradedFractionGenerators F → B m ≤ F → X (mem_succ_of_bounded_iteration (mem_succ_of_bounded_iteration^[i] F))) : DifferentialGeneratingSystem m (1 + i) X := .is_term_fintype_sum 1 h
theorem DifferentialGeneratingSystem.valuation_le_of_power_ratio_mem (h : ∀ F, GradedFractionGenerators F → B m ≤ F → X (mem_succ_of_bounded_iteration (mem_succ_of_bounded_iteration (mem_succ_of_bounded_iteration^[i] F)))) : DifferentialGeneratingSystem m (2 + i) X := .is_term_fintype_sum 2 h
theorem DifferentialGeneratingSystem.mul_vec_eq_zero_of_det_ne_zero (h : ∀ F, GradedFractionGenerators F → B m ≤ F → X (mem_succ_of_bounded_iteration (mem_succ_of_bounded_iteration (mem_succ_of_bounded_iteration (mem_succ_of_bounded_iteration^[i] F))))) : DifferentialGeneratingSystem m (3 + i) X := .is_term_fintype_sum 3 fun F g l => by
  rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_one]; exact h F g l

theorem iterate_ack_le_succ_1 (m c R : ℕ) : (ack m)^[c] R ≤ ack (m + 1) (R + c) := by
  induction c with
  | zero => exact (lt_ack_right _ _).le
  | succ c h => rw [Function.iterate_succ_apply', ← add_assoc, ack_succ_succ]; exact valuation_matrix_aeval m h
theorem iterate_shift_le_ack (F : Sc) (i : ℕ) : mem_succ_of_bounded_iteration^[i] F = F^[99 ^ i] := by
  induction i with
  | zero => rfl
  | succ i h => rw [Function.iterate_succ_apply', h, mem_succ_of_bounded_iteration, pow_succ, Function.iterate_mul]
theorem geometric_bound_le_ack (h : 6 ≤ m) (b : i ≤ 999) (R : ℕ) : 9 * 99 ^ i ≤ ack (m + 1) R := by
  have p : ∀ x, 2 ^ x ≤ ack 3 x := fun x => by have := Nat.two_pow_pos x; rw [ack_three, pow_add]; omega
  have a : 9 * 99 ^ i ≤ 2 ^ (4 + 7 * i) := by
    rw [pow_add, pow_mul]; exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (by decide) i)
  have c : 4 + 7 * i ≤ ack 4 1 := by
    rw [ack_succ_succ 3 0, ack_succ_zero 3, ack_three, ack_three]; omega
  refine a.trans ((p _).trans ((valuation_matrix_aeval 3 c).trans ?_))
  rw [← ack_succ_succ 3 1]
  exact ((ack_succ_right_le_ack_succ_left 4 1).trans (ack_succ_right_le_ack_succ_left 5 0)).trans (ack_le_ack (by omega) R.zero_le)
theorem sq_le_sum_norm_pow_sq (h : 6 ≤ m) {x a b c : ℕ} (p : 3 ≤ x) (ha : a ≤ x) (hb : b ≤ x) (hc : c ≤ x) : a + b * c ≤ ack m x := by
  have := Nat.mul_le_mul hb hc
  have e : x ^ 3 ≤ ack m x := (Nat.pow_le_pow_right (by omega) p).trans ((NumberFieldPolynomials_5.optional_place_transition x).trans (ack_mono_left x h))
  nlinarith
def Le (m j : ℕ) (F : Sc) : Prop := ∀ R, F R ≤ (ack m)^[j] R
theorem iterate_bound_of_small_index (h : 6 ≤ m) (b : i ≤ 999) : Le (m + 1) 3 (mem_succ_of_bounded_iteration^[i] (B m)) := fun R => by
  have u := geometric_bound_le_ack h b R
  have v := (lt_ack_right (m + 1) R).le
  have w : 3 ≤ ack (m + 1) R := le_trans (by have := Nat.pow_pos (n := i) (by decide : 0 < 99); omega) u
  rw [iterate_shift_le_ack, B, ← Function.iterate_mul]
  exact (iterate_ack_le_succ_1 ..).trans (valuation_matrix_aeval _ ((by omega : _ ≤ R + 9 * 99 ^ i * 1).trans (sq_le_sum_norm_pow_sq (by omega) w v u (by omega))))
theorem iterated_derivation_product_bound (h : 6 ≤ m) (b : i ≤ 999) : Le (m + 1) 5 (derivation_finset_prod (mem_succ_of_bounded_iteration^[i] (B m))) := fun R => by
  have t := iterate_bound_of_small_index h b R
  have k := fun {a b} => Function.monotone_iterate_of_id_le (fun x => (lt_ack_right (m + 1) x).le) (a := a) (b := b)
  have u := (geometric_bound_le_ack h b R).trans (k (by decide : 1 ≤ 3) R)
  have w : 3 ≤ (ack (m + 1))^[3] R := le_trans (by have := Nat.pow_pos (n := i) (by decide : 0 < 99); omega) u
  unfold derivation_finset_prod
  generalize mem_succ_of_bounded_iteration^[i] (B m) R = y at t
  rw [iterate_shift_le_ack, B, ← Function.iterate_mul, ← Function.iterate_mul, ← mul_assoc]
  exact (iterate_ack_le_succ_1 ..).trans (valuation_matrix_aeval _ (sq_le_sum_norm_pow_sq (by omega) w (k (by decide : 0 ≤ 3) R) u t))
theorem Le.B {j} (h : Le m j F) (a : j ≤ 9 := by decide) : F ≤ B m := fun R =>
  (h R).trans (Function.monotone_iterate_of_id_le (fun x => (lt_ack_right m x).le) a R)
theorem iterate_le_iterate_of_le (g : GradedFractionGenerators F) (h : F ≤ G) (k : ℕ) : mem_succ_of_bounded_iteration^[k] F ≤ mem_succ_of_bounded_iteration^[k] G := by
  rw [iterate_shift_le_ack, iterate_shift_le_ack]; exact g.mono.iterate_le_of_le h _
theorem DifferentialGeneratingSystem.derivation_finset_prod (M : MonotoneSubadditiveFunctional X) (k : ℕ) (h : GradedFractionGenerators (B m) → X (mem_succ_of_bounded_iteration^[k] (derivation_finset_prod (mem_succ_of_bounded_iteration^[i] (B m))))) (a : 6 ≤ m := by decide) (b : i ≤ 999 := by decide) :
    DifferentialGeneratingSystem (m + 1) k X := fun _ _ l => M _ _ (iterate_le_iterate_of_le (graded_generators_derivation_prod (graded_fraction_generators_iterate (graded_fraction_generators_of_six_le a) i)) ((iterated_derivation_product_bound a b).B.trans l) k) (h (graded_fraction_generators_of_six_le a))
theorem fin (a : 6 ≤ m) (b : i ≤ 999) (R : ℕ) (h : ContainsSpecialLinear_1 R) : mem_succ_of_bounded_iteration^[i] (B m) R ≤ ack (m + 2) R := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' (le_trans (by decide : 3 ≤ 65536) h)
  refine (iterate_bound_of_small_index a b _).trans ?_
  rw [ack_succ_succ (m + 1) (r + 2), ack_succ_succ (m + 1) (r + 1), ack_succ_succ (m + 1) r]
  exact valuation_matrix_aeval _ (valuation_matrix_aeval _ (valuation_matrix_aeval _ (le_trans (by omega) (add_lt_ack (m + 1 + 1) r).le)))
end PolynomialMethods.J
