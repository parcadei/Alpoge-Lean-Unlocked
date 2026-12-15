import P.Value_M61093

noncomputable section
namespace ExplicitBounds_1.ArithmeticCoordinates.absolute_value_condition_12
open w_arith
open D Polynomial

variable {F : Type} [Field F]

private theorem coeff_pderiv_1 (i : Fin 2) (G : (OrthogonalTripotentDecomposition F)[X]) (n : ℕ) :
    (exists_monic_division_degree_bound i G).coeff n = MvPolynomial.pderiv i (G.coeff n) := by
  by_cases h : G.coeff n = 0 <;> simp [exists_monic_division_degree_bound, Polynomial.coeff_monomial, h]

private theorem eventually_transform_add_1 (i : Fin 2) (G H : (OrthogonalTripotentDecomposition F)[X]) : exists_monic_division_degree_bound i (G + H) = exists_monic_division_degree_bound i G + exists_monic_division_degree_bound i H := by
  ext1 n
  simp [coeff_pderiv_1]

private theorem deriv_mul_eventually (i : Fin 2) (G H : (OrthogonalTripotentDecomposition F)[X]) : exists_monic_division_degree_bound i (G * H) = exists_monic_division_degree_bound i G * H + G * exists_monic_division_degree_bound i H := by
  ext1 n
  simp only [coeff_pderiv_1, Polynomial.coeff_add, Polynomial.coeff_mul, map_sum, Derivation.leibniz,
      smul_eq_mul,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem coefficient_derivative_c (i : Fin 2) (a : OrthogonalTripotentDecomposition F) : exists_monic_division_degree_bound i (Polynomial.C a) =
    Polynomial.C (MvPolynomial.pderiv i a) := by
  ext1 n
  by_cases hn : n = 0 <;> simp [coeff_pderiv_1, Polynomial.coeff_C, hn]

private theorem coordinate_vanishes_on_variable (i : Fin 2) : exists_monic_division_degree_bound i (Polynomial.X : (OrthogonalTripotentDecomposition F)[X]) = 0 := by
  ext1 n
  by_cases hn : n = 1 <;> simp [coeff_pderiv_1, Polynomial.coeff_X, hn, eq_comm]

private theorem value_direct_sum_ge_log_card (u v : F) (δ : (OrthogonalTripotentDecomposition F)[X] → (OrthogonalTripotentDecomposition F)[X]) (log_height_add_le_of_finrank_le : ∀ a b, δ (a + b) = δ a + δ b)
    (hmul : ∀ a b, δ (a * b) = δ a * b + a * δ b)
    (hC : ∀ c : F, δ (Polynomial.C (MvPolynomial.C c)) = 0)
    (Q : MvPolynomial (Fin 3) F) :
    δ (exists_chart_for_parameter_fiber u v Q) =
      ∑ j, exists_chart_for_parameter_fiber u v (MvPolynomial.pderiv j Q) * δ (exists_chart_for_parameter_fiber u v (MvPolynomial.X j)) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [hC]
  | add p q hp hq => simp only [map_add, log_height_add_le_of_finrank_le, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p n hp =>
    rw [map_mul, hmul, hp]
    fin_cases n <;>
      simp [Fin.sum_univ_three, Derivation.leibniz, MvPolynomial.pderiv_X, Pi.single_apply] <;> ring

private theorem chart_first_variable (u v : F) :
    exists_chart_for_parameter_fiber u v (MvPolynomial.X 0) =
      Polynomial.C (MvPolynomial.X 0) + Polynomial.C (MvPolynomial.C u) * Polynomial.X := by
  simp [exists_chart_for_parameter_fiber]

private theorem chart_middle_variable (u v : F) : exists_chart_for_parameter_fiber u v (MvPolynomial.X 1) = Polynomial.X := by
  simp [exists_chart_for_parameter_fiber]

private theorem chart_last_variable (u v : F) :
    exists_chart_for_parameter_fiber u v (MvPolynomial.X 2) =
      Polynomial.C (MvPolynomial.X 1) + Polynomial.C (MvPolynomial.C v) * Polynomial.X := by
  simp [exists_chart_for_parameter_fiber]

private theorem pderiv_chart_first (u v : F) (Q : MvPolynomial (Fin 3) F) :
    exists_monic_division_degree_bound 0 (exists_chart_for_parameter_fiber u v Q) = exists_chart_for_parameter_fiber u v (MvPolynomial.pderiv 0 Q) := by
  rw [value_direct_sum_ge_log_card u v (exists_monic_division_degree_bound 0) (eventually_transform_add_1 0) (deriv_mul_eventually 0) (fun c => by simp [coefficient_derivative_c]),
    Fin.sum_univ_three, chart_first_variable, chart_middle_variable, chart_last_variable]
  simp [eventually_transform_add_1, deriv_mul_eventually, coefficient_derivative_c, coordinate_vanishes_on_variable, MvPolynomial.pderiv_X]

private theorem pderiv_chart_second (u v : F) (Q : MvPolynomial (Fin 3) F) :
    exists_monic_division_degree_bound 1 (exists_chart_for_parameter_fiber u v Q) = exists_chart_for_parameter_fiber u v (MvPolynomial.pderiv 2 Q) := by
  rw [value_direct_sum_ge_log_card u v (exists_monic_division_degree_bound 1) (eventually_transform_add_1 1) (deriv_mul_eventually 1) (fun c => by simp [coefficient_derivative_c]),
    Fin.sum_univ_three, chart_first_variable, chart_middle_variable, chart_last_variable]
  simp [eventually_transform_add_1, deriv_mul_eventually, coefficient_derivative_c, coordinate_vanishes_on_variable, MvPolynomial.pderiv_X]

private theorem derivative_chart (u v : F) (Q : MvPolynomial (Fin 3) F) :
    derivative (exists_chart_for_parameter_fiber u v Q) = Polynomial.C (MvPolynomial.C u) * exists_chart_for_parameter_fiber u v
        (MvPolynomial.pderiv 0 Q) +
      exists_chart_for_parameter_fiber u v (MvPolynomial.pderiv 1 Q) + Polynomial.C (MvPolynomial.C v) * exists_chart_for_parameter_fiber u v
          (MvPolynomial.pderiv 2 Q) := by
  rw [value_direct_sum_ge_log_card u v derivative (fun a b => derivative_add) (fun a b => derivative_mul)
      (fun c => derivative_C),
    Fin.sum_univ_three, chart_first_variable, chart_middle_variable, chart_last_variable]
  simp
  ring

private theorem value_lift_translate (L : Type) [Field L] [Algebra F L] (u v : F) (x y z : L)
    (P : MvPolynomial (Fin 3) F) :
    value_1 (lift L (exists_chart_for_parameter_fiber u v P)) x y z =
      MvPolynomial.aeval ![x + algebraMap F L u * y, y, z + algebraMap F L v * y] P := by
  unfold value_1 lift
  induction P using MvPolynomial.induction_on with
  | C a => simp [exists_chart_for_parameter_fiber, MvPolynomial.algebraMap_eq, Polynomial.algebraMap_apply]
  | add p q hp hq => simp only [map_add, Polynomial.map_add, Polynomial.eval₂_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, Polynomial.map_mul, Polynomial.eval₂_mul, hp, MvPolynomial.aeval_X]
    congr 1
    fin_cases i <;> simp [exists_chart_for_parameter_fiber]

private theorem value_lift_const_mul (L : Type) [Field L] [Algebra F L] (k : F) (H : (OrthogonalTripotentDecomposition F)[X])
    (x y z : L) :
    value_1 (lift L (Polynomial.C (MvPolynomial.C k) * H)) x y z =
        algebraMap F L k * value_1 (lift L H) x y z := by
  unfold value_1 lift
  simp [Polynomial.map_mul, Polynomial.eval₂_mul]

private theorem lift_value_add (L : Type) [Field L] [Algebra F L] (A B : (OrthogonalTripotentDecomposition F)[X]) (x y z : L) :
    value_1 (lift L (A + B)) x y z = value_1 (lift L A) x y z + value_1 (lift L B) x y z := by
  unfold value_1 lift
  simp [Polynomial.map_add, Polynomial.eval₂_add]

theorem chart_derivative_ne_zero {N : ℕ} {G : MvPolynomial (Fin 3) F} (hS : Smooth_1 N G) {u v : F}
    (hc : MvPolynomial.eval ![u, 1, v] G ≠ 0) {x y z : AlgebraicClosure F}
    (hp : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) :
    value_1 (lift _ (exists_monic_division_degree_bound 0 (exists_full_root_presentation G u v))) x y z ≠ 0 ∨ value_1 (lift _ (exists_monic_division_degree_bound 1 (exists_full_root_presentation G u v))) x y z ≠ 0 ∨
      value_1 (lift _ (derivative (exists_full_root_presentation G u v))) x y z ≠ 0 := by
  obtain ⟨P, h_loc_20177⟩ : ∃ P : Fin 3 → AlgebraicClosure F,
      P = ![x + algebraMap F _ u * y, y, z + algebraMap F _ v * y] := ⟨_, rfl⟩
  have hk : algebraMap F (AlgebraicClosure F) (MvPolynomial.eval ![u, 1, v] G)⁻¹ ≠ 0 := by
    rw [map_inv₀]
    exact inv_ne_zero ((_root_.map_ne_zero _).2 hc)
  have h_loc_17015 : ∀ i : Fin 2, exists_monic_division_degree_bound i (exists_full_root_presentation G u v) =
      Polynomial.C (MvPolynomial.C (MvPolynomial.eval ![u, 1, v] G)⁻¹) * exists_monic_division_degree_bound i (exists_chart_for_parameter_fiber u v G) := by
    intro i
    rw [exists_full_root_presentation, deriv_mul_eventually, coefficient_derivative_c, MvPolynomial.pderiv_C]
    simp
  have hP : P ≠ 0 := by
    intro h
    have hy : y = 0 := by simpa [h_loc_20177] using congrFun h 1
    have hx : x = 0 := by simpa [h_loc_20177, hy] using congrFun h 0
    have hz : z = 0 := by simpa [h_loc_20177, hy] using congrFun h 2
    rcases hp with hp | hp | hp
    exacts [hp hx, hp hy, hp hz]
  obtain ⟨i, hi⟩ := hS.2 P hP
  rw [MvPolynomial.pderiv_map, MvPolynomial.eval_map, ← MvPolynomial.aeval_def] at hi
  by_contra eva_108
  simp only [not_or, not_not] at eva_108
  obtain ⟨e0, e1, e2⟩ := eva_108
  rw [h_loc_17015, value_lift_const_mul, pderiv_chart_first, value_lift_translate, ← h_loc_20177, mul_eq_zero,
      or_iff_right hk] at e0
  rw [h_loc_17015, value_lift_const_mul, pderiv_chart_second, value_lift_translate, ← h_loc_20177, mul_eq_zero,
      or_iff_right hk] at e1
  rw [exists_full_root_presentation, derivative_mul, derivative_C, zero_mul, zero_add, value_lift_const_mul, derivative_chart,
    lift_value_add, lift_value_add, value_lift_const_mul, value_lift_const_mul, value_lift_translate,
        value_lift_translate,
    value_lift_translate, ← h_loc_20177, mul_eq_zero, or_iff_right hk, e0, e1] at e2
  simp only [mul_zero, add_zero, zero_add] at e2
  have szp_100 : ∀ j : Fin 3, MvPolynomial.aeval P (MvPolynomial.pderiv j G) = 0 := by
    intro j
    fin_cases j
    exacts [e0, e2, e1]
  exact hi (szp_100 i)

end ExplicitBounds_1.ArithmeticCoordinates.absolute_value_condition_12
