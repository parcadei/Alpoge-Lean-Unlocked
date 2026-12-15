import P.Bounded_M53959
import P.DedekindHeightBoundSpec_M66118
import P.SexticHomogenizationEval_M67170

namespace w_arith.LevelSeven_1.ExplicitInequalities_1
open Corollaries_1

theorem ack_add_le_shift (m n k : ℕ) : ack m (n + k) ≤ ack (m + k) n := by
  induction k generalizing m with
  | zero => rfl
  | succ k h => exact (ack_succ_right_le_ack_succ_left m _).trans ((h _).trans_eq (by congr 1; omega))

theorem iterate_ack_le (m n b : ℕ) : (ack m)^[n] b ≤ ack (m + 1) (b + n) := by
  induction n with
  | zero => exact (lt_ack_right _ _).le
  | succ n h => rw [Function.iterate_succ_apply', ← add_assoc, ack_succ_succ]; exact ack_mono_right m h

theorem ack_bounds_add_mul_pow {a b x y : ℕ} (ha : a ≤ x) (hb : b ≤ x) (hy : ack 4 (x + 3) ≤ y) :
    a + b ≤ y ∧ a * b ≤ y ∧ a ^ b ≤ y := by
  have p : ∀ y, 2 * 2 ^ y ≤ ack 3 y := fun y => by
    have := Nat.one_le_two_pow (n := y); rw [ack_three, pow_add]; omega
  have q : ∀ y z, y ≤ z → 2 ^ y ≤ ack 3 z := fun y z h => by
    have := p y; have : ack 3 y ≤ ack 3 z := ack_mono_right 3 h; omega
  have l : x ≤ 2 ^ x := Nat.lt_two_pow_self.le
  have h1 : x + x ≤ ack 3 x := by have := p x; omega
  have h2 : x * x ≤ ack 3 (ack 3 x) := (Nat.mul_le_mul l l).trans (pow_add 2 x x ▸ q _ _ h1)
  have h3 : a ^ b ≤ ack 3 (ack 3 (ack 3 x)) := (Nat.pow_le_pow_left (ha.trans l) b).trans
    (pow_mul 2 x b ▸ q _ _ ((Nat.mul_le_mul_left x hb).trans h2))
  have h4 : ack 3 (ack 3 (ack 3 x)) ≤ y := (iterate_ack_le 3 3 x).trans hy
  have := lt_ack_right 3 (ack 3 x); have := lt_ack_right 3 (ack 3 (ack 3 x)); have := Nat.mul_le_mul ha hb
  omega

theorem ackermann_arithmetic_bounds {a b x : ℕ} (m : ℕ) (ha : a ≤ x) (hb : b ≤ x) :
    a + b ≤ ack (m + 7) x ∧ a * b ≤ ack (m + 7) x ∧ a ^ b ≤ ack (m + 7) x :=
  ack_bounds_add_mul_pow ha hb ((ack_add_le_shift 4 x 3).trans (ack_mono_left x (by omega)))

theorem pow_le_ack_of_lt (b : ℕ) : (b + 2) ^ (b + 2) ≤ (ack 4)^[5] b := by
  refine (ack_bounds_add_mul_pow le_rfl le_rfl (ack_mono_right 4 (?_ : _ ≤ ack 4 (ack 4 (ack 4 (ack 4 b)))))).2.2
  have := add_lt_ack 4 b; have := lt_ack_right 4 (ack 4 b); have := lt_ack_right 4 (ack 4 (ack 4 b))
  have := lt_ack_right 4 (ack 4 (ack 4 (ack 4 b)))
  omega

structure Le (m j x a : ℕ) : Prop where
  le : a ≤ (ack (m + 7))^[j] x

variable {m i j x a b : ℕ}
theorem Le.con_101 {c : ℕ} (h : c ≤ ack (m + 7) ((ack (m + 7))^[j] x)) : Le m (j + 1) x c :=
  ⟨by rwa [Function.iterate_succ_apply']⟩
theorem Le.add (ha : Le m j x a) (hb : Le m j x b) : Le m (j + 1) x (a + b) := .con_101 (ackermann_arithmetic_bounds m ha.le hb.le).1
theorem Le.mul (ha : Le m j x a) (hb : Le m j x b) : Le m (j + 1) x (a * b) := .con_101 (ackermann_arithmetic_bounds m ha.le hb.le).2.1
theorem Le.pow (ha : Le m j x a) (hb : Le m j x b) : Le m (j + 1) x (a ^ b) := .con_101 (ackermann_arithmetic_bounds m ha.le hb.le).2.2
theorem Le.le_succ_of_le_ack {k : ℕ} (h : b ≤ ack k a) (hk : k ≤ m + 7) (ha : Le m j x a) : Le m (j + 1) x b :=
  .con_101 (h.trans (ack_le_ack hk ha.le))
theorem Le.mono (ha : Le m i x a) (h : i ≤ j) : Le m j x a := by
  induction h with
  | refl => exact ha
  | step _ k => exact .con_101 (k.le.trans (lt_ack_right _ _).le)
theorem Le.exists_valuation_adapted_coordinates (h : a ≤ x) : Le m j x a := Le.mono (i := 0) ⟨h⟩ j.zero_le
theorem Le.max (ha : Le m j x a) (hb : Le m j x b) : Le m j x (max a b) := ⟨max_le ha.le hb.le⟩

macro "exists_uniform_bound_of_induction" : tactic => `(tactic| repeat' first
  | exact Le.mono (by with_reducible assumption) (by omega)
  | with_reducible apply Le.add | with_reducible apply Le.mul | with_reducible apply Le.pow | exact Le.exists_valuation_adapted_coordinates (by omega))

theorem arithmetic_bounds_of_common_scale {e H n : ℕ} (hx : 4 ≤ x) (he : Le 0 j x e) (hH : Le 0 j x H) (hn : Le 0 j x n) :
    (Le 0 (j + 30) x (dedekind_exponent_bound e) ∧ Le 0 (j + 30) x (height_degree_bound_1 e H + H) ∧ Le 0 (j + 30) x (e * (n + 1))) ∧
    Le 0 (j + 30) x (valuation_product_degree_bound e H n) ∧ Le 0 (j + 30) x (integral_height_bound_1 e H n) ∧
    Le 0 (j + 30) x (arithmetic_size_bound_2 e H) ∧ Le 0 (j + 30) x (iteration_bound e H) := by
  have a : Le 0 (j + 4) x (number_field_height_bound_4 e H) := by unfold number_field_height_bound_4; exists_uniform_bound_of_induction
  have b : Le 0 (j + 18) x (field_height_bound_3 e H) := by
    unfold field_height_bound_3; rw [number_field_height_bound_4.eq_1 (2 * e + 1)]; unfold degree_height_cutoff_majorant degree_height_threshold degree_height_cutoff; exists_uniform_bound_of_induction
  have c : Le 0 (j + 5) x (transcendence_basis_height_bound e H) := by unfold transcendence_basis_height_bound; exists_uniform_bound_of_induction
  have d : Le 0 (j + 12) x (valuation_height_bound e H) := by unfold valuation_height_bound; exists_uniform_bound_of_induction
  unfold dedekind_exponent_bound height_degree_bound_1 dedekind_degree_height_bound valuation_product_degree_bound integral_height_bound_1 arithmetic_size_bound_2 iteration_bound
    adic_height_bound integral_degree_bound_5 field_height_bound_1 scaled_successor_height_bound
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;> exists_uniform_bound_of_induction

theorem relation_weight_gap_bound (hx : 4 ≤ x) (k : ℕ) : ∀ j e H n, Le 0 j x e → Le 0 j x H → Le 0 j x n →
    Le 0 (j + 32 * k + 30) x (blowup_step_bound k (e, H, n)) ∧ Le 0 (j + 32 * k + 30) x (height_iteration_bound k (e, H, n)) := by
  induction k with
  | zero => exact fun j e H n he hH hn => have s := (arithmetic_bounds_of_common_scale hx he hH hn).2; ⟨s.1, s.2.1⟩
  | succ k ih =>
    intro j e H n he hH hn
    obtain ⟨⟨s1, s2, mul_vec_eq_zero_of_det_ne_zero⟩, determinant_product_equations_of_pos, det_102, -⟩ := arithmetic_bounds_of_common_scale hx he hH hn
    have dominates_ackermann_of_graded_generators : Le 0 (j + 30) x (height_degree_bound_1 e H) := ⟨(Nat.le_add_right _ _).trans s2.le⟩
    obtain ⟨t1, t2⟩ := ih _ _ _ _ s1 dominates_ackermann_of_graded_generators mul_vec_eq_zero_of_det_ne_zero
    refine ⟨(determinant_product_equations_of_pos.mono (by omega)).max (t1.mono (by omega)), (det_102.mono (by omega)).max ?_⟩
    exact ((t2.add ((arithmetic_bounds_of_common_scale hx s1 dominates_ackermann_of_graded_generators mul_vec_eq_zero_of_det_ne_zero).2.2.2.1.mono (by omega))).add
      ((arithmetic_bounds_of_common_scale hx s1 s2 mul_vec_eq_zero_of_det_ne_zero).2.2.2.2.mono (by omega))).mono (by omega)

theorem combine_iterate_bounds {G K : ℕ → ℕ} (hG : ∀ b, G b ≤ ack 12 b) (hK : ∀ n, K n ≤ ack 4 (10 + 2 ^ 15 * (n + 2)))
    (hx : 84 ≤ x) : Le 5 19 x (bound x ((x + 3) ^ 3) G (combined_arithmetic_bound ramification_height_degree_bound dedekind_height_bound_3 K)) ∧
      Le 5 19 x (2 * scale_dominates_zero ((x + 3) ^ 3) + 2) := by
  have hn : Le 5 2 x ((x + 3) ^ 3) := by exists_uniform_bound_of_induction
  generalize (x + 3) ^ 3 = n at hn
  have h1 : Le 5 6 x (scale_dominates_zero n) := by unfold scale_dominates_zero; exists_uniform_bound_of_induction
  have h2 : Le 5 4 x (degree_expression_le_exp n) := by unfold degree_expression_le_exp; exists_uniform_bound_of_induction
  have h3 : Le 5 6 x (G (degree_expression_le_exp n ^ 4)) := .le_succ_of_le_ack (hG _) le_rfl (by exists_uniform_bound_of_induction)
  have h4 : Le 5 7 x (exponential_growth_index n + 1) := by unfold exponential_growth_index; exists_uniform_bound_of_induction
  have h5 : Le 5 7 x (2 * scale_dominates_zero n) := by exists_uniform_bound_of_induction
  have abv_100 : Le 5 4 x (6 * n ^ 2) := by exists_uniform_bound_of_induction
  have h7 : Le 5 16 x ((Finset.range (6 * n ^ 2 + 1)).sup fun d =>
      combined_arithmetic_bound ramification_height_degree_bound dedekind_height_bound_3 K d (exponential_growth_index n) (2 * scale_dominates_zero n)) := ⟨Finset.sup_le fun d hd => by
    have hd : Le 5 4 x d := ⟨(Nat.lt_succ_iff.1 (Finset.mem_range.1 hd)).trans abv_100.le⟩
    have hy : Le 5 7 x ((ack (5 + 7))^[7] x) := ⟨le_rfl⟩
    obtain ⟨a, b⟩ := relation_weight_gap_bound (Le.exists_valuation_adapted_coordinates (m := 5) (j := 7) (show 4 ≤ x by omega)).le d 0 _ _ _
      ⟨(hd.mono (by omega)).le⟩ ⟨h4.le⟩ ⟨h5.le⟩
    generalize (ack (5 + 7))^[7] x = y at hy a b
    have a : Le 5 9 x (ramification_height_degree_bound d (exponential_growth_index n) (2 * scale_dominates_zero n)) := .le_succ_of_le_ack (a.le.trans (iterate_ack_le _ _ _)) (by omega) (by exists_uniform_bound_of_induction)
    have b : Le 5 9 x (dedekind_height_bound_3 d (exponential_growth_index n) (2 * scale_dominates_zero n)) := .le_succ_of_le_ack (b.le.trans (iterate_ack_le _ _ _)) (by omega) (by exists_uniform_bound_of_induction)
    have c : Le 5 13 x (K (ramification_height_degree_bound d (exponential_growth_index n) (2 * scale_dominates_zero n))) := .le_succ_of_le_ack (hK _) (by omega) (by exists_uniform_bound_of_induction)
    refine Le.le ?_
    unfold combined_arithmetic_bound; exists_uniform_bound_of_induction⟩
  unfold bound polynomial_expression_bound_neg_j
  constructor <;> exists_uniform_bound_of_induction

theorem combined_arithmetic_estimate {G K : ℕ → ℕ} (hG : ∀ b, G b ≤ ack 12 b) (hK : ∀ n, K n ≤ ack 4 (10 + 2 ^ 15 * (n + 2)))
    (he : x = ack 12 8) {R k : ℕ} (hR : R ≠ 0) (hk : k ≤ 2 * scale_dominates_zero ((x + 3) ^ 3) + 2) :
    bound x ((x + 3) ^ 3) G (combined_arithmetic_bound ramification_height_degree_bound dedekind_height_bound_3 K) * R ^ k ≤ (2 * R) ^ ack 13 28 := by
  subst he
  have hx : 84 ≤ ack 12 8 := le_trans (by norm_num) (ackermann_arithmetic_bounds (a := 8) (b := 8) 5 le_rfl le_rfl).2.2
  obtain ⟨⟨a⟩, ⟨b⟩⟩ := combine_iterate_bounds hG hK hx
  have c : (ack (5 + 7))^[19] (ack 12 8) ≤ ack 13 28 :=
    (Function.iterate_succ_apply (ack 12) 19 8).ge.trans (iterate_ack_le 12 20 8)
  rw [mul_pow]
  exact Nat.mul_le_mul ((a.trans c).trans Nat.lt_two_pow_self.le)
    (Nat.pow_le_pow_right (Nat.pos_of_ne_zero hR) (hk.trans (b.trans c)))

end w_arith.LevelSeven_1.ExplicitInequalities_1
