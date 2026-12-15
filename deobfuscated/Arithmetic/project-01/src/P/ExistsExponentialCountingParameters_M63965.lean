import P.ResidueMatrixCondition_M90018
import P.ValuationBoundOfFourTermRelation_M18263

set_option autoImplicit false
namespace TorsionPoints_1.P.finite_fiber_closure
open PolynomialMatrix_4

theorem ack_six_succ (k : ℕ) : ack 5 (ack 6 k) = ack 6 (k + 1) := (ack_succ_succ 5 k).symm

theorem ackermann_contains_special_linear : ContainsSpecialLinear_1 (ack 5 1) := by
  have e0 : ack 4 0 = 13 := by rw [show ack 4 0 = ack 3 1 from ack_succ_zero 3, ack_three] <;> norm_num
  have e1 : ack 4 1 = 65533 := by
    rw [show ack 4 1 = ack 3 (ack 4 0) from ack_succ_succ 3 0, e0, ack_three] <;> norm_num
  have e2 : ack 5 1 = ack 4 (ack 4 1) := by
    rw [show ack 5 1 = ack 4 (ack 5 0) from ack_succ_succ 4 0, show ack 5 0 = ack 4 1 from ack_succ_zero 4]
  have h := add_lt_ack 4 (ack 4 1)
  unfold ContainsSpecialLinear_1; rw [e2]; omega

theorem addition_formula_derivatives {n a : ℕ} (hn : ContainsSpecialLinear_1 n) (h : Le 99 n a) : a ≤ ack 5 (ack 5 n) := by
  have h2 : n + 99 ≤ ack 5 n := by
    have := ack_le_ack (show 2 ≤ 5 by norm_num) (le_refl n)
    rw [ack_two] at this; unfold ContainsSpecialLinear_1 at hn; omega
  exact (h hn).trans ((refinement_le_ack 99 n).trans (ack_le_ack (by norm_num) h2))

theorem rank_preserving_evaluation_bound {z a : ℕ} (hz : ContainsSpecialLinear_1 z) (h : Le 99 z a) : a ≤ ack 5 (z.factorial + 999) :=
  (h hz).trans ((refinement_le_ack 99 z).trans (ack_le_ack (by norm_num) (by have := Nat.self_le_factorial z; omega)))

theorem abs_power_bound_mono {a b c R X Y : ℕ} (hR : ContainsSpecialLinear_1 R) (hac : a < c) (hbc : b < c) (hX : X ≤ exists_uniform_valuation_bound_of_is_algebraic b R Y) :
    exists_uniform_valuation_bound_of_is_algebraic a R X ≤ exists_uniform_valuation_bound_of_is_algebraic c R Y := by
  unfold exists_uniform_valuation_bound_of_is_algebraic at *
  have hA : E a R ≤ E (max a b) R := exp_bound_mono (le_max_left a b) R
  have hB : E b R ≤ E (max a b) R := exp_bound_mono (le_max_right a b) R
  have hM : ContainsSpecialLinear_1 (E (max a b) R) := hR.E _
  have h4 : exists_ring_maps_with_nilpotent_images (E (max a b) R) (E (max a b) R) ≤ E c R := by
    rw [← growth_succ_1]; exact exp_bound_mono (Nat.succ_le_of_lt (max_lt hac hbc)) R
  generalize E (max a b) R = M at hA hB hM h4
  have int_109 : 2 ≤ Y + 2 := by omega
  have hM1 : 1 ≤ M := le_trans (by norm_num) hM
  have h1 : X + 2 ≤ (Y + 2) ^ M + 2 := by
    have := Nat.pow_le_pow_right (show 0 < Y + 2 by omega) hB
    omega
  have t : 2 ≤ (Y + 2) ^ M := int_109.trans ((pow_one (Y + 2)).symm.le.trans (Nat.pow_le_pow_right (by omega) hM1))
  have h2 : (Y + 2) ^ M + 2 ≤ (Y + 2) ^ (M + 1) := by
    rw [pow_succ]; nlinarith [Nat.mul_le_mul_left ((Y + 2) ^ M) int_109]
  have h3 : (M + 1) * M ≤ exists_ring_maps_with_nilpotent_images M M := by
    have : Le 2 M ((M + 1) * M) := Le.mul (Le.add (Le.measure_singleton_eq_zero le_rfl) Le.exists_exponential_counting_parameters) (Le.measure_singleton_eq_zero le_rfl)
    exact (this hM).trans (refinement_mono_left (le_trans (by norm_num) hM) M)
  calc (X + 2) ^ E a R ≤ ((Y + 2) ^ (M + 1)) ^ E a R := Nat.pow_le_pow_left (h1.trans h2) _
    _ ≤ ((Y + 2) ^ (M + 1)) ^ M := Nat.pow_le_pow_right (by positivity) hA
    _ = (Y + 2) ^ ((M + 1) * M) := (pow_mul _ _ _).symm
    _ ≤ (Y + 2) ^ E c R := Nat.pow_le_pow_right (by omega) (h3.trans h4)

theorem dual_tangent_relation (a R X : ℕ) (hR : ContainsSpecialLinear_1 R) : X ≤ exists_uniform_valuation_bound_of_is_algebraic a R X ∧ exists_uniform_valuation_bound_of_is_algebraic a (E 1 R) X = exists_uniform_valuation_bound_of_is_algebraic (a + 1) R X ∧
    ∀ n ≤ R, 4 ^ (n * n) * X ≤ exists_uniform_valuation_bound_of_is_algebraic 1 R X ∧ X ^ n ≤ exists_uniform_valuation_bound_of_is_algebraic 1 R X ∧
      (E 1 R * X * (E 1 R * X)) ^ 2 ≤ exists_uniform_valuation_bound_of_is_algebraic 2 R X := by
  have hX : 1 ≤ X + 2 := by omega
  refine ⟨?_, by unfold exists_uniform_valuation_bound_of_is_algebraic; rw [exp_iterate_add], fun n hn => ⟨?_, ?_, ?_⟩⟩
  · unfold exists_uniform_valuation_bound_of_is_algebraic
    have h0 : 1 ≤ E a R := le_trans (le_trans (by norm_num) hR) (le_expansion a R)
    calc X ≤ X + 2 := Nat.le_add_right X 2
      _ = (X + 2) ^ 1 := (pow_one _).symm
      _ ≤ (X + 2) ^ E a R := Nat.pow_le_pow_right hX h0
  · unfold exists_uniform_valuation_bound_of_is_algebraic
    have h4 : 4 ≤ (X + 2) ^ 2 := by nlinarith
    have hl : 2 * (n * n) + 1 ≤ E 1 R := valuation_comparison_of_relations hR (by
      repeat' first | exact Le.measure_singleton_eq_zero hn | (apply Le.bounded_projection_nat_cast; decide) | apply Le.add | apply Le.mul)
    calc 4 ^ (n * n) * X ≤ (X + 2) ^ (2 * (n * n)) * (X + 2) ^ 1 := by
          rw [pow_mul (X + 2) 2 (n * n), pow_one]
          exact Nat.mul_le_mul (Nat.pow_le_pow_left h4 _) (Nat.le_add_right X 2)
      _ = (X + 2) ^ (2 * (n * n) + 1) := (pow_add _ _ _).symm
      _ ≤ (X + 2) ^ E 1 R := Nat.pow_le_pow_right hX hl
  · unfold exists_uniform_valuation_bound_of_is_algebraic
    exact (Nat.pow_le_pow_left (Nat.le_add_right X 2) n).trans
      (Nat.pow_le_pow_right hX (hn.trans (le_expansion 1 R)))
  · unfold exists_uniform_valuation_bound_of_is_algebraic
    have hF : E 1 R * X ≤ (X + 2) ^ (E 1 R + 1) := by
      rw [pow_succ]
      exact Nat.mul_le_mul (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) _))
        (Nat.le_add_right X 2)
    have hl : (E 1 R + 1 + (E 1 R + 1)) * 2 ≤ E 2 R := con_101 (k := 1) hR (by
      repeat' first | exact Le.measure_singleton_eq_zero le_rfl | (apply Le.bounded_projection_nat_cast; decide) | apply Le.add | apply Le.mul)
    calc (E 1 R * X * (E 1 R * X)) ^ 2 ≤ ((X + 2) ^ (E 1 R + 1) * (X + 2) ^ (E 1 R + 1)) ^ 2 :=
          Nat.pow_le_pow_left (Nat.mul_le_mul hF hF) 2
      _ = (X + 2) ^ ((E 1 R + 1 + (E 1 R + 1)) * 2) := by rw [← pow_add, ← pow_mul]
      _ ≤ (X + 2) ^ E 2 R := Nat.pow_le_pow_right hX hl

theorem ackermann_satisfies_scale_condition (H : ℕ) : Sc H (ack 5 ((ack 5 (H + 99)).factorial + 999)) := by
  have hz : ContainsSpecialLinear_1 (ack 5 (H + 99)) := ackermann_contains_special_linear.mono (ack_mono_right 5 (by omega))
  have hh : ∀ h', h' ≤ H → h' ≤ ack 5 (H + 99) := fun h' h => by
    have := lt_ack_right 5 (H + 99); omega
  refine ⟨hz.mono ((Nat.self_le_factorial _).trans ((Nat.le_add_right _ 999).trans (lt_ack_right 5 _).le)),
    fun h' hh' => ⟨?_, ?_, ?_⟩⟩
  · show ack 5 ((ack 5 (h' + 99)).factorial + 999) ≤ _
    exact ack_mono_right 5 (Nat.add_le_add_right (Nat.factorial_le (ack_mono_right 5 (by omega))) 999)
  · have h1 := hh h' hh'
    refine rank_preserving_evaluation_bound hz ?_
    unfold SiegelGeometry.N.dist_le_of_rare_residue_error
    repeat' first | exact Le.measure_singleton_eq_zero h1 | (apply Le.bounded_projection_nat_cast; decide) | apply Le.add | apply Le.mul | apply Le.pow
  · exact rank_preserving_evaluation_bound hz (Le.mul Le.exists_exponential_counting_parameters (Le.measure_singleton_eq_zero (hh h' hh')))

theorem iterated_growth_le_ackermann (g : ℕ) :
    E 99 (ack 5 ((ack 5 (32 * (g + 1) ^ 2 + 99)).factorial + 999)) ≤ ack 6 (g + 9) := by
  have hG : ContainsSpecialLinear_1 (ack 6 g) := ackermann_contains_special_linear.mono (by rw [← ack_succ_zero 5]; exact ack_mono_right 6 (Nat.zero_le g))
  have hg : g ≤ ack 6 g := (lt_ack_right 6 g).le
  have s1 : 32 * (g + 1) ^ 2 + 99 ≤ ack 6 (g + 1 + 1) := by
    rw [← ack_six_succ, ← ack_six_succ]
    refine addition_formula_derivatives hG ?_
    repeat' first | exact Le.measure_singleton_eq_zero hg | (apply Le.bounded_projection_nat_cast; decide) | apply Le.add | apply Le.mul | apply Le.pow
  have s2 : ack 5 (32 * (g + 1) ^ 2 + 99) ≤ ack 6 (g + 1 + 1 + 1) :=
    (ack_mono_right 5 s1).trans (ack_six_succ _).le
  have hz : ContainsSpecialLinear_1 (ack 5 (32 * (g + 1) ^ 2 + 99)) := ackermann_contains_special_linear.mono (ack_mono_right 5 (by omega))
  have mul_vec_eq_zero_of_det_ne_zero : (ack 5 (32 * (g + 1) ^ 2 + 99)).factorial + 1197 ≤ ack 6 (g + 1 + 1 + 1 + 1 + 1) := by
    rw [← ack_six_succ, ← ack_six_succ]
    exact addition_formula_derivatives (hz.mono s2) (Le.add (Le.norm_group_error_le (Le.measure_singleton_eq_zero s2)) Le.exists_exponential_counting_parameters)
  calc E 99 _ ≤ ack 5 ((ack 5 (32 * (g + 1) ^ 2 + 99)).factorial + 999 + 2 * 99) := iterate_le_ackermann_2 le_rfl 99
    _ ≤ ack 5 (ack 6 (g + 1 + 1 + 1 + 1 + 1)) := ack_mono_right 5 (by omega)
    _ = ack 6 (g + 1 + 1 + 1 + 1 + 1 + 1) := ack_six_succ _
    _ ≤ ack 6 (g + 9) := ack_mono_right 6 (by omega)

theorem exists_uniform_rep_norm_bound (g : ℕ) : ∃ R, Sc (32 * (g + 1) ^ 2) R ∧ ∀ d, 0 < d → exists_uniform_valuation_bound_of_is_algebraic 99 R d ≤ bound g d := by
  refine ⟨_, ackermann_satisfies_scale_condition _, fun d hd => ?_⟩
  unfold exists_uniform_valuation_bound_of_is_algebraic bound
  have hA : ContainsSpecialLinear_1 (ack 6 (g + 9)) := ackermann_contains_special_linear.mono (by rw [← ack_succ_zero 5]; exact ack_mono_right 6 (Nat.zero_le _))
  have has_deriv_at_linear_mul_difference : d + 2 ≤ ack 6 (g + 9) * d := by unfold ContainsSpecialLinear_1 at hA; nlinarith
  exact (Nat.pow_le_pow_left has_deriv_at_linear_mul_difference _).trans (Nat.pow_le_pow_right (Nat.mul_pos (ack_pos 6 _) hd) (iterated_growth_le_ackermann g))

end TorsionPoints_1.P.finite_fiber_closure

theorem TorsionPoints_1.P.exists_exponential_counting_parameters : TorsionPoints_1.finite_fiber_closure :=
  ⟨fun _ _ _ _ _ _ hR hac hbc hX => TorsionPoints_1.P.finite_fiber_closure.abs_power_bound_mono hR hac hbc hX,
    fun a R X hR => TorsionPoints_1.P.finite_fiber_closure.dual_tangent_relation a R X hR, TorsionPoints_1.P.finite_fiber_closure.exists_uniform_rep_norm_bound⟩
