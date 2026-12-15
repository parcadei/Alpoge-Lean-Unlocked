import P.PairEqCodeOfEquality_M90806

set_option autoImplicit false
namespace PolynomialMethods.J
variable {m i : ℕ} {F : Sc} {X : Sc → Prop}
theorem geometric_growth_le_ackermann (h : 6 ≤ m) (b : i ≤ 9000) (R : ℕ) : 9 * 99 ^ i ≤ ack (m + 1) R := by
  have p : ∀ x, 2 ^ x ≤ ack 3 x := fun x => by have := Nat.two_pow_pos x; rw [ack_three, pow_add]; omega
  have a : 9 * 99 ^ i ≤ 2 ^ (4 + 7 * i) := by
    rw [pow_add, pow_mul]; exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (by decide) i)
  have c : 4 + 7 * i ≤ ack 4 1 := by
    rw [ack_succ_succ 3 0, ack_succ_zero 3, ack_three, ack_three]; omega
  refine a.trans ((p _).trans ((valuation_matrix_aeval 3 c).trans ?_))
  rw [← ack_succ_succ 3 1]
  exact ((ack_succ_right_le_ack_succ_left 4 1).trans (ack_succ_right_le_ack_succ_left 5 0)).trans (ack_le_ack (by omega) R.zero_le)
theorem iterate_le_ackermann_1 (h : 6 ≤ m) (b : i ≤ 9000) : Le (m + 1) 3 (mem_succ_of_bounded_iteration^[i] (B m)) := fun R => by
  have u := geometric_growth_le_ackermann h b R
  have v := (lt_ack_right (m + 1) R).le
  have w : 3 ≤ ack (m + 1) R := le_trans (by have := Nat.pow_pos (n := i) (by decide : 0 < 99); omega) u
  rw [iterate_shift_le_ack, B, ← Function.iterate_mul]
  exact (iterate_ack_le_succ_1 ..).trans (valuation_matrix_aeval _ ((by omega : _ ≤ R + 9 * 99 ^ i * 1).trans (sq_le_sum_norm_pow_sq (by omega) w v u (by omega))))
theorem derived_iterate_le_ackermann (h : 6 ≤ m) (b : i ≤ 9000) : Le (m + 1) 5 (PolynomialMethods.derivation_finset_prod (mem_succ_of_bounded_iteration^[i] (B m))) := fun R => by
  have t := iterate_le_ackermann_1 h b R
  have k := fun {a b} => Function.monotone_iterate_of_id_le (fun x => (lt_ack_right (m + 1) x).le) (a := a) (b := b)
  have u := (geometric_growth_le_ackermann h b R).trans (k (by decide : 1 ≤ 3) R)
  have w : 3 ≤ (ack (m + 1))^[3] R := le_trans (by have := Nat.pow_pos (n := i) (by decide : 0 < 99); omega) u
  unfold PolynomialMethods.derivation_finset_prod
  generalize mem_succ_of_bounded_iteration^[i] (B m) R = y at t
  rw [iterate_shift_le_ack, B, ← Function.iterate_mul, ← Function.iterate_mul, ← mul_assoc]
  exact (iterate_ack_le_succ_1 ..).trans (valuation_matrix_aeval _ (sq_le_sum_norm_pow_sq (by omega) w (k (by decide : 0 ≤ 3) R) u t))
theorem DifferentialGeneratingSystem.subadditive_iteration_bound_1 (M : MonotoneSubadditiveFunctional X) (k : ℕ) (h : GradedFractionGenerators (B m) → X (mem_succ_of_bounded_iteration^[k] (PolynomialMethods.derivation_finset_prod (mem_succ_of_bounded_iteration^[i] (B m))))) (a : 6 ≤ m := by decide) (b : i ≤ 9000 := by decide) :
    DifferentialGeneratingSystem (m + 1) k X := fun _ _ l => M _ _ (iterate_le_iterate_of_le (graded_generators_derivation_prod (graded_fraction_generators_iterate (graded_fraction_generators_of_six_le a) i)) ((derived_iterate_le_ackermann a b).B.trans l) k) (h (graded_fraction_generators_of_six_le a))
theorem arithmetic_matrix_domain_of_action (a : 6 ≤ m) (b : i ≤ 9000) (R : ℕ) (h : ContainsSpecialLinear_1 R) : mem_succ_of_bounded_iteration^[i] (B m) R ≤ ack (m + 2) R := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' (le_trans (by decide : 3 ≤ 65536) h)
  refine (iterate_le_ackermann_1 a b _).trans ?_
  rw [ack_succ_succ (m + 1) (r + 2), ack_succ_succ (m + 1) (r + 1), ack_succ_succ (m + 1) r]
  exact valuation_matrix_aeval _ (valuation_matrix_aeval _ (valuation_matrix_aeval _ (le_trans (by omega) (add_lt_ack (m + 1 + 1) r).le)))
theorem DifferentialGeneratingSystem.subadditive_iteration_bound_2 (M : MonotoneSubadditiveFunctional X) (k j : ℕ) (T : Sc → Sc) (e : ∀ G, T G = mem_succ_of_bounded_iteration^[k] (PolynomialMethods.derivation_finset_prod (mem_succ_of_bounded_iteration^[j] G)))
    (h : ∀ F, GradedFractionGenerators F → B m ≤ F → X (T (mem_succ_of_bounded_iteration^[i] F))) (a : 6 ≤ m := by decide) (b : j + i ≤ 9000 := by decide) : DifferentialGeneratingSystem (m + 1) k X :=
  .subadditive_iteration_bound_1 M k (fun g => by rw [Function.iterate_add_apply, ← e]; exact h _ g le_rfl) a b
theorem DifferentialGeneratingSystem.iteration_induction (h : ∀ F G, GradedFractionGenerators F → B m ≤ F → (∀ R, PolynomialMethods.derivation_finset_prod (mem_succ_of_bounded_iteration (mem_succ_of_bounded_iteration^[i] F)) R ≤ G R) → X G) (a : 6 ≤ m := by decide)
    (b : i + 1 ≤ 9000 := by decide) : DifferentialGeneratingSystem (m + 1) 0 X := fun G _ l =>
  h _ G (graded_fraction_generators_of_six_le a) le_rfl (by have := (derived_iterate_le_ackermann a b).B.trans l; rwa [Function.iterate_succ_apply'] at this)
theorem differential_system_small_rank (h : DifferentialGeneratingSystem m i intermediate_field_valuation_extension_condition_2) (a : 6 ≤ m ∧ m ≤ 11 := by decide) (b : i ≤ 9000 := by decide) : intermediate_field_valuation_extension_condition_2 fixed_subfield :=
  (h _ (graded_fraction_generators_of_six_le a.1) le_rfl).imp fun _ n => explicit_inequalities_mono n fun R r => (arithmetic_matrix_domain_of_action a.1 b R r).trans (ack_mono_left R (by omega))
theorem small_range_sequence_bound (e : F = B m) (i : ℕ) (a : 6 ≤ m ∧ m ≤ 16 := by decide) (b : i ≤ 9000 := by decide) (R : ℕ) (r : ContainsSpecialLinear_1 R) :
    mem_succ_of_bounded_iteration^[i] F R ≤ ack 18 R := e ▸ (arithmetic_matrix_domain_of_action a.1 b R r).trans (ack_mono_left R (by omega))
theorem iterate_five_apply (G : Sc) : mem_succ_of_bounded_iteration^[5] G = mem_succ_of_bounded_iteration (mem_succ_of_bounded_iteration (mem_succ_of_bounded_iteration (mem_succ_of_bounded_iteration (mem_succ_of_bounded_iteration G)))) := by rw [Function.iterate_succ_apply', fou_104]
theorem iterate_six_apply (G : Sc) : mem_succ_of_bounded_iteration^[6] G = mem_succ_of_bounded_iteration (mem_succ_of_bounded_iteration (mem_succ_of_bounded_iteration (mem_succ_of_bounded_iteration (mem_succ_of_bounded_iteration (mem_succ_of_bounded_iteration G))))) := by rw [Function.iterate_succ_apply', iterate_five_apply]
def scale_dominates_family (k : ℕ) (F : Sc) : Prop := ∀ R, A k R ≤ F R
theorem scaling_eq_zero_of_mul_vec_eq_zero {k : ℕ} (g : GradedFractionGenerators F) (h : k ≤ 9 := by decide) : scale_dominates_family k F := fun R => (NumberFieldPolynomials_5.level_bound_mono h).trans (g.le R)
theorem graded_fraction_index_bound {k : ℕ} (g : GradedFractionGenerators F) (h : k ≤ 882 := by decide) : scale_dominates_family k (mem_succ_of_bounded_iteration F) := fun R =>
  (((valuation_matrix_aeval 6).iterate k) (id_le_prime_power_window g R)).trans (graded_fraction_generator_bound g h)
end PolynomialMethods.J
