import Mathlib
import P.AnalyticIndexList_M55075
import P.AnalyticComplexityBound_M58891
import P.VerticalDerivationIteratedConnectionZe_M82337
import P.PolynomialRingProperty_M49594

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace residue_matrix_condition_6.M.CoefficientValuation_1

open MvPolynomial residue_matrix_condition_6 residue_matrix_condition_6.M residue_matrix_condition_6.M.ModularMatrixPolynomials

noncomputable section

section Val
variable {K : Type} [Field K] (nu : AddValuation K (WithTop ℤ))

def domain_vector_condition (k : ℤ) (x : K) : Prop := ((k : ℤ) : WithTop ℤ) ≤ nu x

theorem local_rank_bound_of_over (k : ℤ) : domain_vector_condition nu k 0 := by simp [domain_vector_condition]

theorem local_contribution_add {k : ℤ} {x y : K} (hx : domain_vector_condition nu k x) (hy : domain_vector_condition nu k y) : domain_vector_condition nu k (x + y) :=
  nu.map_le_add hx hy

theorem local_bound_neg {k : ℤ} {x : K} (hx : domain_vector_condition nu k x) : domain_vector_condition nu k (-x) := by
  unfold domain_vector_condition; rwa [nu.map_neg]

theorem local_bound_sub {k : ℤ} {x y : K} (hx : domain_vector_condition nu k x) (hy : domain_vector_condition nu k y) : domain_vector_condition nu k (x - y) := by
  rw [sub_eq_add_neg]; exact local_contribution_add nu hx (local_bound_neg nu hy)

theorem place_bound_const_mul {a b : ℤ} {x y : K} (hx : domain_vector_condition nu a x) (hy : domain_vector_condition nu b y) : domain_vector_condition nu (a + b) (x * y) := by
  unfold domain_vector_condition at *; rw [nu.map_mul, WithTop.coe_add]; exact add_le_add hx hy

theorem place_order_antitone {a b : ℤ} {x : K} (hab : a ≤ b) (hx : domain_vector_condition nu b x) : domain_vector_condition nu a x :=
  le_trans (by exact_mod_cast hab) hx

theorem local_bound_sum {ι : Type} (s : Finset ι) (f : ι → K) (k : ℤ) (h : ∀ i ∈ s, domain_vector_condition nu k (f i)) :
    domain_vector_condition nu k (∑ i ∈ s, f i) :=
  AddValuation.map_le_sum nu h

theorem local_bound_pow {a : ℤ} {x : K} (hx : domain_vector_condition nu a x) (n : ℕ) : domain_vector_condition nu (n * a) (x ^ n) := by
  induction n with
  | zero => simp [domain_vector_condition]
  | succ n ih =>
    rw [pow_succ]
    have := place_bound_const_mul nu ih hx
    convert this using 2; push_cast; ring

theorem order_one_iff_nonunit : domain_vector_condition nu 0 (1 : K) := by simp [domain_vector_condition]

theorem domain_vector_condition_of_eq {k : ℤ} {x y : K} (h : x = y) (hy : domain_vector_condition nu k y) : domain_vector_condition nu k x := h ▸ hy

end Val

section IntegralMatrixHypotheses
variable {K : Type} [Field K] [CharZero K] (nu : AddValuation K (WithTop ℤ))
  (hQ : ∀ c : ℚ, c ≠ 0 → nu (algebraMap ℚ K c) = 0)
include hQ

theorem domain_vector_rational (c : ℚ) : domain_vector_condition nu 0 (algebraMap ℚ K c) := by
  by_cases hc : c = 0
  · simp [hc, domain_vector_condition]
  · unfold domain_vector_condition; rw [hQ c hc]; simp

theorem local_bound_aeval {y : Fin 5 → K} (hy : ∀ i, domain_vector_condition nu 0 (y i)) (p : analytic_parameter_space_1 ℚ) : domain_vector_condition nu 0 (aeval y p) := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [aeval_C]; exact domain_vector_rational nu hQ a
  | add p q hp hq => rw [map_add]; exact local_contribution_add nu hp hq
  | mul_X p n hp => rw [map_mul, aeval_X]; simpa using place_bound_const_mul nu hp (hy n)

omit hQ in
def ev (y : Fin 5 → K) (t : K) (μ : ℕ) (u : PowerSeries (analytic_parameter_space_1 ℚ)) : K :=
  ∑ j ∈ Finset.range (μ + 1), aeval y (PowerSeries.coeff j u) * t ^ j

theorem domain_vector_ev {y : Fin 5 → K} (hy : ∀ i, domain_vector_condition nu 0 (y i)) {t : K} (ht : domain_vector_condition nu 0 t) (μ : ℕ)
    (u : PowerSeries (analytic_parameter_space_1 ℚ)) : domain_vector_condition nu 0 (ev y t μ u) := by
  refine local_bound_sum nu _ _ 0 fun j _ => ?_
  simpa using place_bound_const_mul nu (local_bound_aeval nu hQ hy _) (by simpa using local_bound_pow nu ht j)

omit hQ in
theorem ev_add (y : Fin 5 → K) (t : K) (μ : ℕ) (u v : PowerSeries (analytic_parameter_space_1 ℚ)) :
    ev y t μ (u + v) = ev y t μ u + ev y t μ v := by
  simp [ev, add_mul, Finset.sum_add_distrib]

omit hQ in
theorem eval_aeval_sum_option (y : Fin 5 → K) (t : K) (μ : ℕ) (u v : PowerSeries (analytic_parameter_space_1 ℚ)) :
    ev y t μ (u - v) = ev y t μ u - ev y t μ v := by
  simp [ev, sub_mul, Finset.sum_sub_distrib]

omit hQ in
theorem ev_const (y : Fin 5 → K) (t : K) (μ : ℕ) (b : analytic_parameter_space_1 ℚ) :
    ev y t μ (PowerSeries.C b) = aeval y b := by
  unfold ev
  rw [Finset.sum_eq_single 0]
  · simp
  · intro j _ hj; simp [PowerSeries.coeff_C, hj]
  · simp

omit hQ in
theorem ev_mul_const (y : Fin 5 → K) (t : K) (μ : ℕ) (u : PowerSeries (analytic_parameter_space_1 ℚ)) (b : analytic_parameter_space_1 ℚ) :
    ev y t μ (u * PowerSeries.C b) = ev y t μ u * aeval y b := by
  simp only [ev, PowerSeries.coeff_mul_C, map_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

omit hQ in
theorem ev_eq_trunc_eval (y : Fin 5 → K) (t : K) (μ : ℕ) (u : PowerSeries (analytic_parameter_space_1 ℚ)) :
    ev y t μ u = (PowerSeries.trunc (μ + 1) u).eval₂ (aeval y).toRingHom t := by
  rw [Polynomial.eval₂_eq_sum_range' _ (PowerSeries.natDegree_trunc_lt u μ)]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [PowerSeries.coeff_trunc, if_pos (Finset.mem_range.1 hj)]
  rfl

theorem domain_condition_eval {y : Fin 5 → K} (hy : ∀ i, domain_vector_condition nu 0 (y i)) {t : K} (ht : domain_vector_condition nu 0 t)
    (r : Polynomial (analytic_parameter_space_1 ℚ)) : domain_vector_condition nu 0 (r.eval₂ (aeval y).toRingHom t) := by
  rw [Polynomial.eval₂_eq_sum_range]
  refine local_bound_sum nu _ _ 0 fun j _ => ?_
  simpa using place_bound_const_mul nu (local_bound_aeval nu hQ hy (r.coeff j)) (by simpa using local_bound_pow nu ht j)

theorem ev_mul_congr {y : Fin 5 → K} (hy : ∀ i, domain_vector_condition nu 0 (y i)) {t : K} (ht : domain_vector_condition nu 1 t) (μ : ℕ)
    (u v : PowerSeries (analytic_parameter_space_1 ℚ)) :
    domain_vector_condition nu (μ + 1) (ev y t μ (u * v) - ev y t μ u * ev y t μ v) := by
  have exc_101 : domain_vector_condition nu 0 t := place_order_antitone nu (by norm_num) ht
  set p := PowerSeries.trunc (μ + 1) u * PowerSeries.trunc (μ + 1) v
  have h1 : ev y t μ (u * v) = (PowerSeries.trunc (μ + 1) (p : PowerSeries (analytic_parameter_space_1 ℚ))).eval₂
      (aeval y).toRingHom t := by
    rw [ev_eq_trunc_eval, ← PowerSeries.trunc_trunc_mul_trunc, ← Polynomial.coe_mul]
  have h2 : ev y t μ u * ev y t μ v = p.eval₂ (aeval y).toRingHom t := by
    rw [ev_eq_trunc_eval, ev_eq_trunc_eval, Polynomial.eval₂_mul]
  have hdvd : (Polynomial.X ^ (μ + 1) : Polynomial (analytic_parameter_space_1 ℚ)) ∣
      PowerSeries.trunc (μ + 1) (p : PowerSeries (analytic_parameter_space_1 ℚ)) - p := by
    rw [Polynomial.X_pow_dvd_iff]
    intro d hd
    rw [Polynomial.coeff_sub, PowerSeries.coeff_trunc, if_pos hd, Polynomial.coeff_coe, sub_self]
  obtain ⟨r, hr⟩ := hdvd
  rw [h1, h2, ← Polynomial.eval₂_sub, hr, Polynomial.eval₂_mul, Polynomial.eval₂_X_pow]
  have := place_bound_const_mul nu (local_bound_pow nu ht (μ + 1)) (domain_condition_eval nu hQ hy exc_101 r)
  refine place_order_antitone nu (le_of_eq ?_) this
  push_cast; ring

end IntegralMatrixHypotheses

section GradedPowerSeriesAction

theorem exists_coordinate_power_series_hom : ∃ Φ : analytic_parameter_space_1 ℚ →+* PowerSeries (analytic_parameter_space_1 ℚ), ∀ b, Φ b = coordinate_power_series_1 b := by
  obtain ⟨⟨Φ, hΦ⟩, _⟩ := residue_matrix_condition_6.G.polynomial_ring_property_1 (analytic_parameter_space_1 ℚ) (analytic_parameter_space_1 ℚ) ((D ℚ).restrictScalars ℤ) (RingHom.id _)
  exact ⟨Φ, fun b => (hΦ b).trans rfl⟩

theorem coordinate_power_series_add (b c : analytic_parameter_space_1 ℚ) : coordinate_power_series_1 (b + c) = coordinate_power_series_1 b + coordinate_power_series_1 c := by
  obtain ⟨Φ, hΦ⟩ := exists_coordinate_power_series_hom; rw [← hΦ, ← hΦ, ← hΦ, map_add]

theorem coordinate_power_series_mul (b c : analytic_parameter_space_1 ℚ) : coordinate_power_series_1 (b * c) = coordinate_power_series_1 b * coordinate_power_series_1 c := by
  obtain ⟨Φ, hΦ⟩ := exists_coordinate_power_series_hom; rw [← hΦ, ← hΦ, ← hΦ, map_mul]

theorem coordinate_power_series_const (a : ℚ) : coordinate_power_series_1 (C a) = PowerSeries.C (C a) := by
  ext j
  cases j with
  | zero => simp [coordinate_power_series_1]
  | succ j =>
    have h0 : D ℚ (C a : analytic_parameter_space_1 ℚ) = 0 := by
      rw [show (C a : analytic_parameter_space_1 ℚ) = algebraMap ℚ (analytic_parameter_space_1 ℚ) a from rfl, Derivation.map_algebraMap]
    simp only [coordinate_power_series_1, PowerSeries.coeff_mk, Function.iterate_succ_apply, h0,
      Function.iterate_fixed (map_zero (D ℚ)), smul_zero, PowerSeries.coeff_C]
    simp

theorem map_mul_inverse_power (j : ℕ) : ∃ c : analytic_parameter_space_1 ℚ, (D ℚ)^[j] (tendsto_inv_pow_at_top_zero ℚ) = c * tendsto_inv_pow_at_top_zero ℚ := by
  induction j with
  | zero => exact ⟨1, by simp⟩
  | succ j ih =>
    obtain ⟨c, hc⟩ := ih
    refine ⟨c * (-2 * weierstrass_index_1 ℚ * (2 * weierstrass_coordinates ℚ - 1)) + D ℚ c, ?_⟩
    rw [Function.iterate_succ_apply', hc, Derivation.leibniz, finite_coordinate_identity ℚ, smul_eq_mul, smul_eq_mul]
    ring

end GradedPowerSeriesAction

section congruent_at_prime
variable {K : Type} [Field K] [CharZero K] (nu : AddValuation K (WithTop ℤ))
  (hQ : ∀ c : ℚ, c ≠ 0 → nu (algebraMap ℚ K c) = 0)
include hQ

theorem domain_condition_succ {y q : Fin 5 → K} (hy : ∀ i, domain_vector_condition nu 0 (y i)) (hq : ∀ i, domain_vector_condition nu 0 (q i)) {t : K}
    (ht : domain_vector_condition nu 1 t) (μ : ℕ) (hg : ∀ i, domain_vector_condition nu (μ + 1) (ev y t μ (coordinate_power_series_1 (X i)) - q i)) (b : analytic_parameter_space_1 ℚ) :
    domain_vector_condition nu (μ + 1) (ev y t μ (coordinate_power_series_1 b) - aeval q b) := by
  have exc_101 : domain_vector_condition nu 0 t := place_order_antitone nu (by norm_num) ht
  induction b using MvPolynomial.induction_on with
  | C a => rw [coordinate_power_series_const, ev_const, aeval_C, aeval_C, sub_self]; exact local_rank_bound_of_over nu _
  | add p r hp hr =>
    rw [coordinate_power_series_add, ev_add, map_add, add_sub_add_comm]; exact local_contribution_add nu hp hr
  | mul_X p n hp =>
    rw [coordinate_power_series_mul, map_mul, aeval_X]
    have e : ev y t μ (coordinate_power_series_1 p * coordinate_power_series_1 (X n)) - aeval q p * q n =
        (ev y t μ (coordinate_power_series_1 p * coordinate_power_series_1 (X n)) - ev y t μ (coordinate_power_series_1 p) * ev y t μ (coordinate_power_series_1 (X n))) +
        ev y t μ (coordinate_power_series_1 p) * (ev y t μ (coordinate_power_series_1 (X n)) - q n) + q n * (ev y t μ (coordinate_power_series_1 p) - aeval q p) := by
      ring
    rw [e]
    refine local_contribution_add nu (local_contribution_add nu (ev_mul_congr nu hQ hy ht μ _ _) ?_) ?_
    · simpa using place_bound_const_mul nu (domain_vector_ev nu hQ hy exc_101 μ (coordinate_power_series_1 p)) (hg n)
    · simpa using place_bound_const_mul nu (hq n) hp

omit hQ in
theorem ev_coordinate_power_series_first (y : Fin 5 → K) (t : K) (μ : ℕ) (hμ : 1 ≤ μ) :
    ev y t μ (coordinate_power_series_1 (X 0)) = y 0 + t := by
  obtain ⟨m, rfl⟩ : ∃ m, μ = m + 1 := ⟨μ - 1, by omega⟩
  have hD : D ℚ (X 0 : analytic_parameter_space_1 ℚ) = 1 := weierstrass_coordinate_deriv_eq_one ℚ
  have h2 : ∀ j, (D ℚ)^[j + 2] (X 0 : analytic_parameter_space_1 ℚ) = 0 := by
    intro j
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hD, (D ℚ).map_one_eq_zero,
      Function.iterate_fixed (map_zero (D ℚ))]
  unfold ev
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  simp only [coordinate_power_series_1, PowerSeries.coeff_mk, h2, smul_zero, map_zero, zero_mul, Finset.sum_const_zero]
  simp [hD]; ring

theorem translated_parameter_relation {y q : Fin 5 → K} (hy : ∀ i, domain_vector_condition nu 0 (y i)) (hq : ∀ i, domain_vector_condition nu 0 (q i)) {t : K}
    (ht : domain_vector_condition nu 1 t) (μ : ℕ) (hμ : 1 ≤ μ) (tan_101 : q 0 = y 0 + t)
    (h_loc_23522 : 2 * y 0 * (y 0 - 1) * y 1 = 1) (hrq : 2 * q 0 * (q 0 - 1) * q 1 = 1)
    (hg : ∀ i ∈ ({2, 3, 4} : Finset (Fin 5)), domain_vector_condition nu (μ + 1) (ev y t μ (coordinate_power_series_1 (X i)) - q i))
    (b : analytic_parameter_space_1 ℚ) : domain_vector_condition nu (μ + 1) (ev y t μ (coordinate_power_series_1 b) - aeval q b) := by
  have exc_101 : domain_vector_condition nu 0 t := place_order_antitone nu (by norm_num) ht
  set e1 := ev y t μ (coordinate_power_series_1 (X 1)) with he1
  have hr0 : ∀ z : Fin 5 → K, aeval z (tendsto_inv_pow_at_top_zero ℚ) = 2 * z 0 * (z 0 - 1) * z 1 - 1 := by
    intro z; simp [tendsto_inv_pow_at_top_zero, weierstrass_coordinates, weierstrass_index_1]
  have h_loc_5497 : ev y t μ (coordinate_power_series_1 (tendsto_inv_pow_at_top_zero ℚ)) = 0 := by
    unfold ev
    refine Finset.sum_eq_zero fun j _ => ?_
    obtain ⟨c, hc⟩ := map_mul_inverse_power j
    simp [coordinate_power_series_1, PowerSeries.coeff_mk, hc, map_smul, map_mul, hr0, h_loc_23522]
  have step : ∀ q' : Fin 5 → K, (∀ i, domain_vector_condition nu 0 (q' i)) → q' 0 = q 0 →
      (∀ i ∈ ({2, 3, 4} : Finset (Fin 5)), q' i = q i) →
      domain_vector_condition nu (μ + 1) (e1 - q' 1) → ∀ b : analytic_parameter_space_1 ℚ, domain_vector_condition nu (μ + 1) (ev y t μ (coordinate_power_series_1 b) - aeval q' b) := by
    intro q' hq' h0 h_arg_10259 h1
    refine domain_condition_succ nu hQ hy hq' ht μ fun i => ?_
    fin_cases i
    · simp only [Fin.zero_eta]
      rw [ev_coordinate_power_series_first y t μ hμ, h0, tan_101, sub_self]; exact local_rank_bound_of_over nu _
    · exact h1
    · show domain_vector_condition nu _ (ev y t μ (coordinate_power_series_1 (X 2)) - q' 2)
      have := hg 2 (by simp); rwa [h_arg_10259 2 (by simp)]
    · show domain_vector_condition nu _ (ev y t μ (coordinate_power_series_1 (X 3)) - q' 3)
      have := hg 3 (by simp); rwa [h_arg_10259 3 (by simp)]
    · show domain_vector_condition nu _ (ev y t μ (coordinate_power_series_1 (X 4)) - q' 4)
      have := hg 4 (by simp); rwa [h_arg_10259 4 (by simp)]
  have h_loc_14307 := step (Function.update q 1 e1)
    (fun i => by
      by_cases h : i = 1
      · subst h; simpa using domain_vector_ev nu hQ hy exc_101 μ (coordinate_power_series_1 (X 1))
      · simpa [h] using hq i)
    (by simp) (fun i hi => by fin_cases hi <;> simp) (by simp; exact local_rank_bound_of_over nu _) (tendsto_inv_pow_at_top_zero ℚ)
  rw [h_loc_5497, zero_sub, hr0] at h_loc_14307
  simp only [Function.update_self, ne_eq, Fin.zero_eq_one_iff, OfNat.ofNat_ne_one, not_false_eq_true,
    Function.update_of_ne] at h_loc_14307
  have h1 : domain_vector_condition nu (μ + 1) (e1 - q 1) := by
    have := local_bound_neg nu (place_bound_const_mul nu (hq 1) h_loc_14307)
    rw [zero_add] at this
    refine domain_vector_condition_of_eq nu ?_ this
    linear_combination (-e1) * hrq
  exact step q hq rfl (fun _ _ => rfl) h1 b

end congruent_at_prime

section residue_derivation_compatible
variable {K : Type} [Field K] [CharZero K]

theorem aeval_deriv_int_eq_rat (y : Fin 5 → K) (i : Fin 5) :
    aeval y (D ℤ (X i)) = aeval y (D ℚ (X i)) := by
  fin_cases i <;> simp [derivation_variable]

theorem aeval_vector_field_int_eq_rat (y : Fin 5 → K) (m : Fin 3) (i : Fin 5) :
    aeval y (V ℤ m (X i)) = aeval y (V ℚ m (X i)) := by
  fin_cases m <;> fin_cases i <;> simp [V, raising_derivation_var, weight_derivation_var, lowering_derivation_var]

theorem coordinate_derivation_expansion (d : Derivation ℚ K K) (y : Fin 5 → K) (h_loc_23522 : 2 * y 0 * (y 0 - 1) * y 1 = 1)
    (n : Fin 3 → K) (hn : IsUltrametricSeminorm d y n) (i : Fin 5) :
    d (y i) = d (y 0) * aeval y (D ℚ (X i)) + ∑ m : Fin 3, n m * aeval y (V ℚ m (X i)) := by
  have h2 : d (2 : K) = 0 := by have := d.map_natCast 2; simpa using this
  fin_cases i
  · simp [derivation_variable, V, raising_derivation_var, weight_derivation_var, lowering_derivation_var, Fin.sum_univ_three]
  · have h := congrArg d h_loc_23522
    simp only [Derivation.leibniz, Derivation.map_one_eq_zero, map_sub, h2, smul_eq_mul] at h
    simp [derivation_variable, V, raising_derivation_var, weight_derivation_var, lowering_derivation_var, Fin.sum_univ_three]
    linear_combination y 1 * h - d (y 1) * h_loc_23522
  · have := hn 0
    simp only [triple_index_map_2, aeval_deriv_int_eq_rat, aeval_vector_field_int_eq_rat] at this
    simpa using this
  · have := hn 1
    simp only [triple_index_map_2, aeval_deriv_int_eq_rat, aeval_vector_field_int_eq_rat] at this
    simpa using this
  · have := hn 2
    simp only [triple_index_map_2, aeval_deriv_int_eq_rat, aeval_vector_field_int_eq_rat] at this
    simpa using this

theorem derivation_aeval_chain_rule (d : Derivation ℚ K K) (y : Fin 5 → K) (h_loc_23522 : 2 * y 0 * (y 0 - 1) * y 1 = 1)
    (n : Fin 3 → K) (hn : IsUltrametricSeminorm d y n) (b : analytic_parameter_space_1 ℚ) :
    d (aeval y b) = d (y 0) * aeval y (D ℚ b) + ∑ m : Fin 3, n m * aeval y (V ℚ m b) := by
  induction b using MvPolynomial.induction_on with
  | C a =>
    have hc : (C a : analytic_parameter_space_1 ℚ) = algebraMap ℚ (analytic_parameter_space_1 ℚ) a := rfl
    rw [aeval_C, Derivation.map_algebraMap, hc]
    simp [Derivation.map_algebraMap]
  | add p r hp hr =>
    simp only [map_add, hp, hr, mul_add, Finset.sum_add_distrib]; ring
  | mul_X p i hp =>
    have hg := coordinate_derivation_expansion d y h_loc_23522 n hn i
    simp only [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, map_add, hp, hg,
      Fin.sum_univ_three] at *
    ring

theorem derivation_evaluation_chain_rule (d : Derivation ℚ K K) (y : Fin 5 → K) (h_loc_23522 : 2 * y 0 * (y 0 - 1) * y 1 = 1)
    (n : Fin 3 → K) (hn : IsUltrametricSeminorm d y n) (t : K) (μ : ℕ) (u : PowerSeries (analytic_parameter_space_1 ℚ)) :
    d (ev y t μ u) = d (y 0) * ev y t μ (transform_power_series (D ℚ) u) +
      ∑ m : Fin 3, n m * ev y t μ (transform_power_series (V ℚ m) u) +
      d t * (ev y t μ (PowerSeries.derivative (R := analytic_parameter_space_1 ℚ) u) -
        ((μ : K) + 1) * aeval y (PowerSeries.coeff (μ + 1) u) * t ^ μ) := by
  have hA : ∀ j, d (aeval y (PowerSeries.coeff j u) * t ^ j) =
      (d (y 0) * aeval y (PowerSeries.coeff j (transform_power_series (D ℚ) u)) +
        ∑ m : Fin 3, n m * aeval y (PowerSeries.coeff j (transform_power_series (V ℚ m) u))) * t ^ j +
      d t * (aeval y (PowerSeries.coeff j u) * ((j : K) * t ^ (j - 1))) := by
    intro j
    rw [Derivation.leibniz, Derivation.leibniz_pow, derivation_aeval_chain_rule d y h_loc_23522 n hn]
    simp only [transform_power_series, PowerSeries.coeff_mk, smul_eq_mul, nsmul_eq_mul]
    ring
  have hB : ∑ j ∈ Finset.range (μ + 1), aeval y (PowerSeries.coeff j u) * ((j : K) * t ^ (j - 1)) =
      ev y t μ (PowerSeries.derivative (R := analytic_parameter_space_1 ℚ) u) -
        ((μ : K) + 1) * aeval y (PowerSeries.coeff (μ + 1) u) * t ^ μ := by
    unfold ev
    rw [Finset.sum_range_succ', Finset.sum_range_succ]
    simp only [PowerSeries.coeff_derivative, map_mul, map_add, map_natCast, map_one, Nat.cast_zero,
      zero_mul, mul_zero, add_zero, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
    have hs : ∑ x ∈ Finset.range μ, aeval y (PowerSeries.coeff (x + 1) u) * (((x : K) + 1) * t ^ x) =
        ∑ x ∈ Finset.range μ, aeval y (PowerSeries.coeff (x + 1) u) * ((x : K) + 1) * t ^ x :=
      Finset.sum_congr rfl fun _ _ => by ring
    rw [hs]; ring
  unfold ev
  rw [map_sum, Finset.sum_congr rfl fun j _ => hA j, Finset.sum_add_distrib, ← Finset.mul_sum, hB]
  simp only [Finset.sum_mul, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]
  rfl

end residue_derivation_compatible

section Core
variable {K : Type} [Field K] [CharZero K] (nu : AddValuation K (WithTop ℤ))
  (hQ : ∀ c : ℚ, c ≠ 0 → nu (algebraMap ℚ K c) = 0)
include hQ

omit hQ in
theorem polynomial_eval_congr_mod_maximal (y : Fin 5 → K) (t : K) (μ : ℕ) (f : Fin 3 → PowerSeries (analytic_parameter_space_1 ℚ)) :
    ev y t μ (∑ m, f m) = ∑ m, ev y t μ (f m) := by
  simp only [Fin.sum_univ_three, ev_add]

omit hQ in
def lie_coordinate_transform (y : Fin 5 → K) (t : K) (μ : ℕ) : Matrix (Fin 3) (Fin 3) K :=
  Matrix.of fun m k => ev y t μ (subspace_weight m k)

theorem place_nat_cast (n : ℕ) : domain_vector_condition nu 0 (n : K) := by
  have := domain_vector_rational nu hQ n; simpa using this

theorem domain_vector_lie_transform {y : Fin 5 → K} (hy : ∀ i, domain_vector_condition nu 0 (y i)) {t : K} (ht : domain_vector_condition nu 0 t) (μ : ℕ)
    (m k : Fin 3) : domain_vector_condition nu 0 (lie_coordinate_transform y t μ m k) := domain_vector_ev nu hQ hy ht μ _

theorem domain_vector_estimate_of_congruence {y q : Fin 5 → K} (hy : ∀ i, domain_vector_condition nu 0 (y i)) (hq : ∀ i, domain_vector_condition nu 0 (q i))
    (ht : domain_vector_condition nu 1 (q 0 - y 0)) (h_loc_23522 : 2 * y 0 * (y 0 - 1) * y 1 = 1)
    (hrq : 2 * q 0 * (q 0 - 1) * q 1 = 1) (μ : ℕ) (hμ : 1 ≤ μ)
    (hg : ∀ i ∈ ({2, 3, 4} : Finset (Fin 5)),
      domain_vector_condition nu (μ + 1) (ev y (q 0 - y 0) μ (coordinate_power_series_1 (X i)) - q i))
    (d : Derivation ℚ K K) (e N : ℤ) (he : 0 ≤ e) (hN : 0 ≤ N)
    (hd : ∀ (k : ℤ) (f : K), domain_vector_condition nu k f → domain_vector_condition nu (k - e) (d f))
    (n n' : Fin 3 → K) (hn : IsUltrametricSeminorm d y n) (hn' : IsUltrametricSeminorm d q n') (hnb : ∀ k, domain_vector_condition nu (-N) (n k))
    (r : Fin 3) :
    domain_vector_condition nu (μ - e - N) (∑ m, ((lie_coordinate_transform y (q 0 - y 0) μ).mulVec n m - n' m) *
      aeval q (V ℚ m (X (triple_index_map_2 r)))) := by
  set t := q 0 - y 0 with h_arg_10601
  have exc_101 : domain_vector_condition nu 0 t := place_order_antitone nu (by norm_num) ht
  have tan_101 : q 0 = y 0 + t := by rw [h_arg_10601]; ring
  set b : analytic_parameter_space_1 ℚ := X (triple_index_map_2 r)
  have hcong := translated_parameter_relation nu hQ hy hq ht μ hμ tan_101 h_loc_23522 hrq hg
  have exists_minor_with_bounded_coordinates_1 := hd _ _ (hcong b)
  have hdi_100 : ∀ f, domain_vector_condition nu 0 f → domain_vector_condition nu (-e) (d f) := fun f hf => by simpa using hd 0 f hf
  have log_product_ratio_le_matrix_bound := place_bound_const_mul nu (hdi_100 _ (hq 0)) (hcong (D ℚ b))
  have sum_finite_place_le_height : ∀ k, domain_vector_condition nu (-N + (μ + 1)) (n k * (ev y t μ (∑ m, subspace_weight m k * coordinate_power_series_1 (V ℚ m b)) -
      ∑ m, lie_coordinate_transform y t μ m k * aeval q (V ℚ m b))) := by
    intro k
    refine place_bound_const_mul nu (hnb k) ?_
    rw [polynomial_eval_congr_mod_maximal, ← Finset.sum_sub_distrib]
    refine local_bound_sum nu _ _ _ fun m _ => ?_
    have e : ev y t μ (subspace_weight m k * coordinate_power_series_1 (V ℚ m b)) - lie_coordinate_transform y t μ m k * aeval q (V ℚ m b) =
        (ev y t μ (subspace_weight m k * coordinate_power_series_1 (V ℚ m b)) - ev y t μ (subspace_weight m k) * ev y t μ (coordinate_power_series_1 (V ℚ m b))) +
        lie_coordinate_transform y t μ m k * (ev y t μ (coordinate_power_series_1 (V ℚ m b)) - aeval q (V ℚ m b)) := by
      simp only [lie_coordinate_transform, Matrix.of_apply]; ring
    rw [e]
    exact local_contribution_add nu (ev_mul_congr nu hQ hy ht μ _ _) (by simpa using place_bound_const_mul nu (domain_vector_lie_transform nu hQ hy exc_101 μ m k) (hcong _))
  have h_loc_2581 : domain_vector_condition nu 0 ((μ : K) + 1) := by
    have := place_nat_cast nu hQ (μ + 1); push_cast at this; exact this
  have spanning_family_vanishing_criterion : domain_vector_condition nu (-e + ((0 + 0) + μ * 1)) (d t * (((μ : K) + 1) *
      aeval y (PowerSeries.coeff (μ + 1) (coordinate_power_series_1 b)) * t ^ μ)) :=
    place_bound_const_mul nu (hdi_100 _ exc_101) (place_bound_const_mul nu (place_bound_const_mul nu h_loc_2581 (local_bound_aeval nu hQ hy _)) (local_bound_pow nu ht μ))
  have number_field_polynomial_4 := derivation_evaluation_chain_rule d y h_loc_23522 n hn t μ (coordinate_power_series_1 b)
  have double_block_equiv_1 := derivation_aeval_chain_rule d q hrq n' hn' b
  obtain ⟨h_le_377, h_le_5644⟩ := number_field_valuation_condition_92 b
  rw [h_le_377, h_le_5644] at number_field_polynomial_4
  have h_loc_5968 : ∀ k, transform_power_series (V ℚ k) (coordinate_power_series_1 b) = ∑ m, subspace_weight m k * coordinate_power_series_1 (V ℚ m b) := fun k => finite_connection_identity k b
  simp only [h_loc_5968] at number_field_polynomial_4
  have hdt : d t = d (q 0) - d (y 0) := by rw [h_arg_10601, map_sub]
  have key : (∑ m, ((lie_coordinate_transform y t μ).mulVec n m - n' m) * aeval q (V ℚ m b)) =
      d (ev y t μ (coordinate_power_series_1 b) - aeval q b) - d (q 0) * (ev y t μ (coordinate_power_series_1 (D ℚ b)) - aeval q (D ℚ b)) -
        ∑ k, n k * (ev y t μ (∑ m, subspace_weight m k * coordinate_power_series_1 (V ℚ m b)) - ∑ m, lie_coordinate_transform y t μ m k * aeval q (V ℚ m b)) +
        d t * (((μ : K) + 1) * aeval y (PowerSeries.coeff (μ + 1) (coordinate_power_series_1 b)) * t ^ μ) := by
    rw [map_sub, number_field_polynomial_4, double_block_equiv_1]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hdt]
    ring
  rw [key]
  refine local_contribution_add nu (local_bound_sub nu (local_bound_sub nu (place_order_antitone nu (by omega) exists_minor_with_bounded_coordinates_1) (place_order_antitone nu (by omega) log_product_ratio_le_matrix_bound))
    (local_bound_sum nu _ _ _ fun k _ => place_order_antitone nu (by omega) (sum_finite_place_le_height k))) (place_order_antitone nu (by push_cast; omega) spanning_family_vanishing_criterion)

theorem aeval_ternary_matrix {y : Fin 5 → K} (h_loc_23522 : 2 * y 0 * (y 0 - 1) * y 1 = 1) (i j : Fin 3) :
    aeval y (ternary_matrix ℚ i j) = parameter_matrix_3 (y 0) i j := by
  have h0 : 2 * y 0 * (y 0 - 1) ≠ 0 := by intro h; rw [h, zero_mul] at h_loc_23522; exact zero_ne_one h_loc_23522
  have ha : residue_matrix_condition_6.a (y 0) = y 1 := by
    rw [residue_matrix_condition_6.a, eq_comm, eq_div_iff h0]; linear_combination h_loc_23522
  have hc : y 1 * y 0 * (y 0 - 1) = 1 / 2 := by linear_combination h_loc_23522 / 2
  fin_cases i <;> fin_cases j <;> simp [ternary_matrix, parameter_matrix_3, ternary_matrix_1, weierstrass_index_1, weierstrass_coordinate_data, weierstrass_coordinates, ha, hc]

omit hQ in
theorem derivation_subspace_weight_eq_zero (j : Fin 3) (m k : Fin 3) : transform_power_series (V ℚ j) (subspace_weight m k) = 0 := by
  ext i
  simp [transform_power_series, subspace_weight, Derivation.map_smul, vertical_derivation_iterated_connection_zero]

theorem domain_vector_estimate_of_weight {y q : Fin 5 → K} (hy : ∀ i, domain_vector_condition nu 0 (y i)) (hq : ∀ i, domain_vector_condition nu 0 (q i))
    (ht : domain_vector_condition nu 1 (q 0 - y 0)) (h_loc_23522 : 2 * y 0 * (y 0 - 1) * y 1 = 1)
    (hrq : 2 * q 0 * (q 0 - 1) * q 1 = 1) (μ : ℕ) (hμ : 1 ≤ μ)
    (hg : ∀ i ∈ ({2, 3, 4} : Finset (Fin 5)),
      domain_vector_condition nu (μ + 1) (ev y (q 0 - y 0) μ (coordinate_power_series_1 (X i)) - q i))
    (d : Derivation ℚ K K) (e : ℤ) (he : 0 ≤ e)
    (hd : ∀ (k : ℤ) (f : K), domain_vector_condition nu k f → domain_vector_condition nu (k - e) (d f))
    (n : Fin 3 → K) (hn : IsUltrametricSeminorm d y n) (m k : Fin 3) :
    domain_vector_condition nu (μ - e) (d (lie_coordinate_transform y (q 0 - y 0) μ m k) -
      (d (q 0) • (parameter_matrix_3 (q 0) * lie_coordinate_transform y (q 0 - y 0) μ) - d (y 0) • (lie_coordinate_transform y (q 0 - y 0) μ * parameter_matrix_3 (y 0))) m k) := by
  set t := q 0 - y 0 with h_arg_10601
  have exc_101 : domain_vector_condition nu 0 t := place_order_antitone nu (by norm_num) ht
  have tan_101 : q 0 = y 0 + t := by rw [h_arg_10601]; ring
  have hcong := translated_parameter_relation nu hQ hy hq ht μ hμ tan_101 h_loc_23522 hrq hg
  have hdi_100 : ∀ f, domain_vector_condition nu 0 f → domain_vector_condition nu (-e) (d f) := fun f hf => by simpa using hd 0 f hf
  have hE := derivation_evaluation_chain_rule d y h_loc_23522 n hn t μ (subspace_weight m k)
  have h1f := congrFun (congrFun connection_polynomial_relation m) k
  have h_loc_19801 := congrFun (congrFun parameter_field_identity m) k
  simp only [Matrix.map_apply, Matrix.add_apply] at h1f h_loc_19801
  have h_loc_3951 : transform_power_series (D ℚ) (subspace_weight m k) = PowerSeries.derivative (R := analytic_parameter_space_1 ℚ) (subspace_weight m k) -
      (subspace_weight * (ternary_matrix ℚ).map PowerSeries.C) m k := by rw [h1f]; ring
  simp only [derivation_subspace_weight_eq_zero] at hE
  have h_loc_5497 : ev y t μ 0 = 0 := by simp [ev]
  rw [h_loc_3951, h_loc_19801] at hE
  simp only [h_loc_5497, mul_zero, Finset.sum_const_zero, add_zero] at hE
  have hA : ev y t μ ((subspace_weight * (ternary_matrix ℚ).map PowerSeries.C) m k) = (lie_coordinate_transform y t μ * parameter_matrix_3 (y 0)) m k := by
    simp only [Matrix.mul_apply, Fin.sum_univ_three, ev_add, Matrix.map_apply, ev_mul_const, lie_coordinate_transform,
      Matrix.of_apply, aeval_ternary_matrix nu hQ h_loc_23522]
  have hB : domain_vector_condition nu (μ + 1) (ev y t μ (((ternary_matrix ℚ).map coordinate_power_series_1 * subspace_weight) m k) - (parameter_matrix_3 (q 0) * lie_coordinate_transform y t μ) m k) := by
    simp only [Matrix.mul_apply, Fin.sum_univ_three, ev_add, Matrix.map_apply]
    have hr : ∀ r : Fin 3, domain_vector_condition nu (μ + 1) (ev y t μ (coordinate_power_series_1 (ternary_matrix ℚ m r) * subspace_weight r k) -
        parameter_matrix_3 (q 0) m r * lie_coordinate_transform y t μ r k) := by
      intro r
      have e : ev y t μ (coordinate_power_series_1 (ternary_matrix ℚ m r) * subspace_weight r k) - parameter_matrix_3 (q 0) m r * lie_coordinate_transform y t μ r k =
          (ev y t μ (coordinate_power_series_1 (ternary_matrix ℚ m r) * subspace_weight r k) - ev y t μ (coordinate_power_series_1 (ternary_matrix ℚ m r)) * ev y t μ (subspace_weight r k)) +
          lie_coordinate_transform y t μ r k * (ev y t μ (coordinate_power_series_1 (ternary_matrix ℚ m r)) - aeval q (ternary_matrix ℚ m r)) := by
        rw [aeval_ternary_matrix nu hQ hrq]; simp only [lie_coordinate_transform, Matrix.of_apply]; ring
      rw [e]
      exact local_contribution_add nu (ev_mul_congr nu hQ hy ht μ _ _)
        (by simpa using place_bound_const_mul nu (domain_vector_lie_transform nu hQ hy exc_101 μ r k) (hcong _))
    have e2 : ev y t μ (coordinate_power_series_1 (ternary_matrix ℚ m 0) * subspace_weight 0 k) + ev y t μ (coordinate_power_series_1 (ternary_matrix ℚ m 1) * subspace_weight 1 k) +
        ev y t μ (coordinate_power_series_1 (ternary_matrix ℚ m 2) * subspace_weight 2 k) -
        (parameter_matrix_3 (q 0) m 0 * lie_coordinate_transform y t μ 0 k + parameter_matrix_3 (q 0) m 1 * lie_coordinate_transform y t μ 1 k + parameter_matrix_3 (q 0) m 2 * lie_coordinate_transform y t μ 2 k) =
        (ev y t μ (coordinate_power_series_1 (ternary_matrix ℚ m 0) * subspace_weight 0 k) - parameter_matrix_3 (q 0) m 0 * lie_coordinate_transform y t μ 0 k) +
        (ev y t μ (coordinate_power_series_1 (ternary_matrix ℚ m 1) * subspace_weight 1 k) - parameter_matrix_3 (q 0) m 1 * lie_coordinate_transform y t μ 1 k) +
        (ev y t μ (coordinate_power_series_1 (ternary_matrix ℚ m 2) * subspace_weight 2 k) - parameter_matrix_3 (q 0) m 2 * lie_coordinate_transform y t μ 2 k) := by ring
    rw [e2]
    exact local_contribution_add nu (local_contribution_add nu (hr 0) (hr 1)) (hr 2)
  have h_loc_2581 : domain_vector_condition nu 0 ((μ : K) + 1) := by
    have := place_nat_cast nu hQ (μ + 1); push_cast at this; exact this
  have spanning_family_vanishing_criterion : domain_vector_condition nu (-e + ((0 + 0) + μ * 1)) (d t * (((μ : K) + 1) *
      aeval y (PowerSeries.coeff (μ + 1) (subspace_weight m k)) * t ^ μ)) :=
    place_bound_const_mul nu (hdi_100 _ exc_101) (place_bound_const_mul nu (place_bound_const_mul nu h_loc_2581 (local_bound_aeval nu hQ hy _)) (local_bound_pow nu ht μ))
  have log_product_ratio_le_matrix_bound := place_bound_const_mul nu (hdi_100 _ (hq 0)) hB
  have hdt : d t = d (q 0) - d (y 0) := by rw [h_arg_10601, map_sub]
  have key : d (lie_coordinate_transform y t μ m k) - (d (q 0) • (parameter_matrix_3 (q 0) * lie_coordinate_transform y t μ) - d (y 0) • (lie_coordinate_transform y t μ * parameter_matrix_3 (y 0))) m k =
      d (q 0) * (ev y t μ (((ternary_matrix ℚ).map coordinate_power_series_1 * subspace_weight) m k) - (parameter_matrix_3 (q 0) * lie_coordinate_transform y t μ) m k) -
        d t * (((μ : K) + 1) * aeval y (PowerSeries.coeff (μ + 1) (subspace_weight m k)) * t ^ μ) := by
    have hP : lie_coordinate_transform y t μ m k = ev y t μ (subspace_weight m k) := rfl
    rw [hP, hE, eval_aeval_sum_option, hA, ← h_loc_19801, hdt]
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [key]
  exact local_bound_sub nu (place_order_antitone nu (by omega) log_product_ratio_le_matrix_bound) (place_order_antitone nu (by push_cast; omega) spanning_family_vanishing_criterion)

omit hQ in
theorem shifted_subspace_weight_coefficient {y : Fin 5 → K} (t : K) (μ : ℕ) (hμ : 2 ≤ μ) :
    ∃ s, lie_coordinate_transform y t μ 0 2 = t ^ 2 * (y 1 ^ 2 + t * s) ∧
      s = ∑ j ∈ Finset.range (μ - 2), aeval y (PowerSeries.coeff (j + 3) (subspace_weight 0 2)) * t ^ j := by
  obtain ⟨m, rfl⟩ : ∃ m, μ = m + 2 := ⟨μ - 2, by omega⟩
  obtain ⟨h0, h1, h2⟩ := iterated_connection_relation
  refine ⟨∑ j ∈ Finset.range m, aeval y (PowerSeries.coeff (j + 3) (subspace_weight 0 2)) * t ^ j, ?_, by simp⟩
  simp only [lie_coordinate_transform, Matrix.of_apply, ev]
  rw [show m + 2 + 1 = m + 3 by ring, Finset.sum_range_succ', Finset.sum_range_succ',
    Finset.sum_range_succ', h0, h1, h2]
  have hs : ∑ i ∈ Finset.range m, aeval y (PowerSeries.coeff (i + 1 + 1 + 1) (subspace_weight 0 2)) * t ^ (i + 1 + 1 + 1) =
      t ^ 2 * (t * ∑ j ∈ Finset.range m, aeval y (PowerSeries.coeff (j + 3) (subspace_weight 0 2)) * t ^ j) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hs]
  simp [weierstrass_index_1]
  ring

end Core

section polynomial_bound_of_theta_value_table
variable {K : Type} [Field K] [CharZero K] (nu : AddValuation K (WithTop ℤ))
  (hQ : ∀ c : ℚ, c ≠ 0 → nu (algebraMap ℚ K c) = 0)

omit [CharZero K] in
theorem local_quotient_estimate {k L : ℤ} {a x : K} (h : domain_vector_condition nu k (a * x)) (ha : nu a ≤ (L : WithTop ℤ)) :
    domain_vector_condition nu (k - L) x := by
  unfold domain_vector_condition at *
  rw [nu.map_mul] at h
  cases hx : nu x with
  | top => exact le_top
  | coe b =>
    cases hA : nu a with
    | top => rw [hA] at ha; exact absurd ha (by simp)
    | coe c =>
      rw [hx, hA] at h; rw [hA] at ha
      have h1 : k ≤ c + b := by exact_mod_cast h
      have h2 : c ≤ L := by exact_mod_cast ha
      exact_mod_cast (show k - L ≤ b by omega)

omit [CharZero K] in
def valuation_domain_subring : Subring K where
  carrier := {x | domain_vector_condition nu 0 x}
  mul_mem' := fun {a b} ha hb => by simpa using place_bound_const_mul nu ha hb
  one_mem' := order_one_iff_nonunit nu
  add_mem' := fun ha hb => local_contribution_add nu ha hb
  zero_mem' := local_rank_bound_of_over nu 0
  neg_mem' := fun ha => local_bound_neg nu ha

omit [CharZero K] in
theorem domain_det_and_adjugate (M : Matrix (Fin 3) (Fin 3) K) (hM : ∀ i j, domain_vector_condition nu 0 (M i j)) :
    domain_vector_condition nu 0 M.det ∧ ∀ i j, domain_vector_condition nu 0 (M.adjugate i j) := by
  let M' : Matrix (Fin 3) (Fin 3) (valuation_domain_subring nu) := fun i j => ⟨M i j, hM i j⟩
  have hM' : (valuation_domain_subring nu).subtype.mapMatrix M' = M := by ext i j; rfl
  refine ⟨?_, fun i j => ?_⟩
  · rw [← hM', ← RingHom.map_det]; exact (M'.det).2
  · rw [← hM', ← RingHom.map_adjugate]; exact (M'.adjugate i j).2

omit [CharZero K] in
theorem domain_condition_adjugate (π : K) (hπ : nu π = 1) (A : ℕ) (M : Matrix (Fin 3) (Fin 3) K)
    (hM : ∀ i j, domain_vector_condition nu (-A) (M i j)) :
    domain_vector_condition nu (-(3 * A)) M.det ∧ ∀ i j, domain_vector_condition nu (-(2 * A)) (M.adjugate i j) := by
  have hp : ∀ k : ℕ, nu (π ^ k) = (k : ℤ) := by
    intro k; rw [nu.map_pow, hπ]; simp
  have hM' : ∀ i j, domain_vector_condition nu 0 ((π ^ A • M) i j) := by
    intro i j
    have := place_bound_const_mul nu (show domain_vector_condition nu A (π ^ A) by unfold domain_vector_condition; rw [hp]) (hM i j)
    simpa [Matrix.smul_apply, smul_eq_mul] using this
  obtain ⟨h1, h2⟩ := domain_det_and_adjugate nu _ hM'
  rw [Matrix.det_smul, Fintype.card_fin, ← pow_mul] at h1
  refine ⟨?_, fun i j => ?_⟩
  · have := local_quotient_estimate nu h1 (le_of_eq (hp _)); simpa [mul_comm] using this
  · have h := h2 i j
    rw [Matrix.adjugate_smul, Fintype.card_fin, Matrix.smul_apply, smul_eq_mul, ← pow_mul] at h
    have := local_quotient_estimate nu h (le_of_eq (hp _)); simpa [mul_comm] using this

include hQ in
theorem domain_parameter_matrix_entry {y : Fin 5 → K} (h_loc_23522 : 2 * y 0 * (y 0 - 1) * y 1 = 1) (hy1 : domain_vector_condition nu 0 (y 1))
    (i j : Fin 3) : domain_vector_condition nu 0 (parameter_matrix_3 (y 0) i j) := by
  rw [← aeval_ternary_matrix nu hQ h_loc_23522]
  have h2 : domain_vector_condition nu 0 (2 : K) := by simpa using place_nat_cast nu hQ 2
  have hh : domain_vector_condition nu 0 (1 / 2 : K) := by simpa using domain_vector_rational nu hQ (1 / 2)
  have hc : y 1 * y 0 * (y 0 - 1) = 1 / 2 := by linear_combination h_loc_23522 / 2
  have hh' : domain_vector_condition nu 0 (2⁻¹ : K) := by simpa using hh
  fin_cases i <;> fin_cases j <;> simp [ternary_matrix, ternary_matrix_1, weierstrass_index_1, weierstrass_coordinate_data, weierstrass_coordinates, hc] <;> (first | exact local_rank_bound_of_over nu 0 | exact hy1 | exact local_bound_neg nu hh' | exact local_bound_neg nu (order_one_iff_nonunit nu) | simpa using place_bound_const_mul nu h2 hy1)

include hQ in
theorem domain_vector_of_parameter_relation {exists_integral_lift_of_integer : Type} [Field exists_integral_lift_of_integer] [Algebra exists_integral_lift_of_integer K] (exists_continuous_polynomial_divided_difference : Derivation exists_integral_lift_of_integer K K)
    {y q : Fin 5 → K} (h_loc_23522 : 2 * y 0 * (y 0 - 1) * y 1 = 1) (hrq : 2 * q 0 * (q 0 - 1) * q 1 = 1)
    (hy1 : domain_vector_condition nu 0 (y 1)) (tangent_size_one_of_height_axioms : domain_vector_condition nu 0 (q 1)) (hy0 : domain_vector_condition nu 0 (y 0)) (tan_101 : domain_vector_condition nu 0 (q 0))
    (P : Matrix (Fin 3) (Fin 3) K) (hP0 : ∀ i j, domain_vector_condition nu 0 (P i j)) (e A coordinate_bilinear_form μ' : ℤ) (he : 0 ≤ e)
    (hd : ∀ (k : ℤ) (f : K), domain_vector_condition nu k f → domain_vector_condition nu (k - e) (exists_continuous_polynomial_divided_difference f))
    (hP : ∀ m k, domain_vector_condition nu μ' (exists_continuous_polynomial_divided_difference (P m k) - (exists_continuous_polynomial_divided_difference (q 0) • (parameter_matrix_3 (q 0) * P) - exists_continuous_polynomial_divided_difference (y 0) • (P * parameter_matrix_3 (y 0))) m k))
    (m m' : Fin 3 → K) (hm : ∀ i, domain_vector_condition nu (-A) (m i)) (hmm : ∀ i, domain_vector_condition nu coordinate_bilinear_form (m' i - (P.mulVec m) i))
    (hK : coordinate_bilinear_form ≤ μ' - A) :
    (∀ i, domain_vector_condition nu (coordinate_bilinear_form - e) (derivation_triple exists_continuous_polynomial_divided_difference (q 0) m' i - (P.mulVec (derivation_triple exists_continuous_polynomial_divided_difference (y 0) m)) i)) ∧
      (∀ i, domain_vector_condition nu (-(A + e)) (derivation_triple exists_continuous_polynomial_divided_difference (y 0) m i)) := by
  have hdi_100 : ∀ f, domain_vector_condition nu 0 f → domain_vector_condition nu (-e) (exists_continuous_polynomial_divided_difference f) := fun f hf => by simpa using hd 0 f hf
  have hB := domain_parameter_matrix_entry nu hQ h_loc_23522 hy1
  have hB' := domain_parameter_matrix_entry nu hQ hrq tangent_size_one_of_height_axioms
  constructor
  · intro i
    have key : derivation_triple exists_continuous_polynomial_divided_difference (q 0) m' i - (P.mulVec (derivation_triple exists_continuous_polynomial_divided_difference (y 0) m)) i =
        exists_continuous_polynomial_divided_difference (m' i - (P.mulVec m) i) - exists_continuous_polynomial_divided_difference (q 0) * ∑ r, parameter_matrix_3 (q 0) i r * (m' r - (P.mulVec m) r) +
        ∑ r, (exists_continuous_polynomial_divided_difference (P i r) - (exists_continuous_polynomial_divided_difference (q 0) • (parameter_matrix_3 (q 0) * P) - exists_continuous_polynomial_divided_difference (y 0) • (P * parameter_matrix_3 (y 0))) i r) * m r := by
      simp only [derivation_triple, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.mul_apply,
        Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, map_add, map_sub, Derivation.leibniz]
      ring
    rw [key]
    refine local_contribution_add nu (local_bound_sub nu (hd _ _ (hmm i)) ?_) (local_bound_sum nu _ _ _ fun r _ => ?_)
    · have := place_bound_const_mul nu (hdi_100 _ tan_101) (local_bound_sum nu Finset.univ _ (0 + coordinate_bilinear_form) fun r _ => place_bound_const_mul nu (hB' i r) (hmm r))
      exact place_order_antitone nu (by omega) this
    · exact place_order_antitone nu (by omega) (place_bound_const_mul nu (hP i r) (hm r))
  · intro i
    simp only [derivation_triple]
    refine local_bound_sub nu (place_order_antitone nu (by omega) (hd (-A) _ (hm i))) ?_
    have := place_bound_const_mul nu (hdi_100 _ hy0) (local_bound_sum nu Finset.univ _ (0 + -A) fun r _ => place_bound_const_mul nu (hB i r) (hm r))
    exact place_order_antitone nu (show -(A + e) ≤ -e + (0 + -A) by omega)
      (domain_vector_condition_of_eq nu (by simp [Matrix.mulVec, dotProduct]) this)

end polynomial_bound_of_theta_value_table

section Final
variable {K : Type} [Field K] [CharZero K] (nu : AddValuation K (WithTop ℤ))
  (hQ : ∀ c : ℚ, c ≠ 0 → nu (algebraMap ℚ K c) = 0)

omit [CharZero K] in
theorem index_le_twice_order {k : ℤ} {T : ℕ} {t w : K} (h : domain_vector_condition nu k (t ^ 2 * w)) (ht : nu t ≤ (T : WithTop ℤ))
    (hw : ¬ domain_vector_condition nu 1 w) : k ≤ 2 * T := by
  unfold domain_vector_condition at *
  rw [nu.map_mul, nu.map_pow] at h
  cases hwv : nu w with
  | top => exact absurd (hwv ▸ le_top) hw
  | coe c =>
    cases htv : nu t with
    | top => rw [htv] at ht; exact absurd ht (by simp)
    | coe τ =>
      rw [hwv, htv] at h; rw [htv] at ht; rw [hwv] at hw
      have h1 : k ≤ 2 * τ + c := by
        rw [← WithTop.coe_nsmul, ← WithTop.coe_add] at h
        have h' : k ≤ 2 • τ + c := by exact_mod_cast h
        simpa using h'
      have h2 : τ ≤ T := by exact_mod_cast ht
      have h3 : c < 1 := by
        by_contra hc; push_neg at hc; exact hw (by exact_mod_cast hc)
      omega

include hQ in
theorem domain_vector_comparison {exists_integral_lift_of_integer : Type} [Field exists_integral_lift_of_integer] [Algebra exists_integral_lift_of_integer K] (exists_continuous_polynomial_divided_difference : Derivation exists_integral_lift_of_integer K K) (π : K)
    (hπ : nu π = 1) {y q : Fin 5 → K} (hy : ∀ i, domain_vector_condition nu 0 (y i)) (hq : ∀ i, domain_vector_condition nu 0 (q i))
    (ht : domain_vector_condition nu 1 (q 0 - y 0)) (h_loc_23522 : 2 * y 0 * (y 0 - 1) * y 1 = 1)
    (hrq : 2 * q 0 * (q 0 - 1) * q 1 = 1) (μ : ℕ) (hμ : 2 ≤ μ)
    (hg : ∀ i ∈ ({2, 3, 4} : Finset (Fin 5)),
      domain_vector_condition nu (μ + 1) (ev y (q 0 - y 0) μ (coordinate_power_series_1 (X i)) - q i))
    (d dl : Derivation ℚ K K) (hdl : ⇑dl = ⇑exists_continuous_polynomial_divided_difference) (e N L T h_arg_12088 h_arg_9308 : ℕ)
    (hd : ∀ (k : ℤ) (f : K), domain_vector_condition nu k f → domain_vector_condition nu (k - e) (d f))
    (h_loc_13138 : ∀ (k : ℤ) (f : K), domain_vector_condition nu k f → domain_vector_condition nu (k - e) (dl f))
    (n n' padic_value_prime_zpow : Fin 3 → K) (hn : IsUltrametricSeminorm d y n) (hn' : IsUltrametricSeminorm d q n') (hnl : IsUltrametricSeminorm dl y padic_value_prime_zpow)
    (hnb : ∀ k, domain_vector_condition nu (-N) (n k)) (hL : nu (aeval q (real_regularity_at ℚ)) ≤ (L : WithTop ℤ))
    (hT : nu (q 0 - y 0) ≤ (T : WithTop ℤ))
    (h_loc_2247 : (derivation_matrix_1 exists_continuous_polynomial_divided_difference (y 0) n).det ≠ 0) (h_loc_22966 : nu (derivation_matrix_1 exists_continuous_polynomial_divided_difference (y 0) n).det ≤ (h_arg_12088 : WithTop ℤ))
    (h_loc_20176 : ∀ r, ((derivation_matrix_1 exists_continuous_polynomial_divided_difference (y 0) n).det • derivation_triple exists_continuous_polynomial_divided_difference (q 0) (derivation_triple exists_continuous_polynomial_divided_difference (q 0) (derivation_triple exists_continuous_polynomial_divided_difference (q 0) n')) -
        (derivation_matrix_1 exists_continuous_polynomial_divided_difference (q 0) n').mulVec ((derivation_matrix_1 exists_continuous_polynomial_divided_difference (y 0) n).adjugate.mulVec
          (derivation_triple exists_continuous_polynomial_divided_difference (y 0) (derivation_triple exists_continuous_polynomial_divided_difference (y 0) (derivation_triple exists_continuous_polynomial_divided_difference (y 0) n))))) r ≠ 0 →
        nu (((derivation_matrix_1 exists_continuous_polynomial_divided_difference (y 0) n).det • derivation_triple exists_continuous_polynomial_divided_difference (q 0) (derivation_triple exists_continuous_polynomial_divided_difference (q 0) (derivation_triple exists_continuous_polynomial_divided_difference (q 0) n')) -
        (derivation_matrix_1 exists_continuous_polynomial_divided_difference (q 0) n').mulVec ((derivation_matrix_1 exists_continuous_polynomial_divided_difference (y 0) n).adjugate.mulVec
          (derivation_triple exists_continuous_polynomial_divided_difference (y 0) (derivation_triple exists_continuous_polynomial_divided_difference (y 0) (derivation_triple exists_continuous_polynomial_divided_difference (y 0) n))))) r) ≤ (h_arg_9308 : WithTop ℤ))
    (hM2 : ∀ Ψ : Matrix (Fin 3) (Fin 3) K,
      Ψ.map exists_continuous_polynomial_divided_difference = exists_continuous_polynomial_divided_difference (q 0) • (parameter_matrix_3 (q 0) * Ψ) - exists_continuous_polynomial_divided_difference (y 0) • (Ψ * parameter_matrix_3 (y 0)) → Ψ 0 2 = 0)
    (h_loc_15676 : 2 * T + h_arg_12088 + h_arg_9308 + 20 * e + 10 * N + L < μ) : False := by
  set t := q 0 - y 0 with h_arg_10601
  have exc_101 : domain_vector_condition nu 0 t := place_order_antitone nu (by norm_num) ht
  set P := lie_coordinate_transform y t μ with h_loc_20177
  have hP0 : ∀ i j, domain_vector_condition nu 0 (P i j) := domain_vector_lie_transform nu hQ hy exc_101 μ
  set W : Matrix (Fin 3) (Fin 3) K := Matrix.of fun m r => aeval q (V ℚ m (X (triple_index_map_2 r))) with h_loc_14994
  have h_ne_zero_699 : ∀ i j, domain_vector_condition nu 0 (W i j) := fun i j => local_bound_aeval nu hQ hq _
  have h_loc_11904 : W.det = 24 * aeval q (real_regularity_at ℚ) := by
    have h_loc_23711 : W = (aeval q).toRingHom.mapMatrix (analytic_parameter_matrix ℚ) := by ext i j; rfl
    rw [h_loc_23711, ← RingHom.map_det, analytic_linear_independence_2 ℚ]; simp
  have h_mem_374 : nu W.det ≤ (L : WithTop ℤ) := by
    rw [h_loc_11904, nu.map_mul]
    have h_loc_19667 : nu (24 : K) = 0 := by
      have := hQ 24 (by norm_num); simpa using this
    rw [h_loc_19667, zero_add]; exact hL
  have h1 := domain_vector_estimate_of_congruence nu hQ hy hq ht h_loc_23522 hrq μ (by omega) hg d e N (by omega) (by omega) hd n n' hn hn' hnb
  have hK0 : ∀ i, domain_vector_condition nu ((μ : ℤ) - e - N - L) (n' i - (P.mulVec n) i) := by
    intro i
    set v : Fin 3 → K := fun m => (P.mulVec n) m - n' m
    have wed_100 : (W.det • v) i = ∑ r, (∑ m, v m * W m r) * W.adjugate r i := by
      have := congrFun (show (Matrix.vecMul (Matrix.vecMul v W) W.adjugate) = W.det • v by
        rw [Matrix.vecMul_vecMul, Matrix.mul_adjugate, Matrix.vecMul_smul, Matrix.vecMul_one]) i
      rw [← this]; simp [Matrix.vecMul, dotProduct]
    have hs : domain_vector_condition nu ((μ : ℤ) - e - N) ((W.det • v) i) := by
      rw [wed_100]
      exact local_bound_sum nu _ _ _ fun r _ =>
        place_order_antitone nu (by omega) (place_bound_const_mul nu (h1 r) ((domain_det_and_adjugate nu W h_ne_zero_699).2 r i))
    rw [Pi.smul_apply, smul_eq_mul] at hs
    have := local_bound_neg nu (local_quotient_estimate nu hs h_mem_374)
    simp only [v, neg_sub] at this
    exact this
  have hP : ∀ m k, domain_vector_condition nu ((μ : ℤ) - e)
      (exists_continuous_polynomial_divided_difference (P m k) - (exists_continuous_polynomial_divided_difference (q 0) • (parameter_matrix_3 (q 0) * P) - exists_continuous_polynomial_divided_difference (y 0) • (P * parameter_matrix_3 (y 0))) m k) := by
    intro m k
    have := domain_vector_estimate_of_weight nu hQ hy hq ht h_loc_23522 hrq μ (by omega) hg dl e (by omega) h_loc_13138 padic_value_prime_zpow hnl m k
    rw [hdl] at this; exact this
  have h_loc_15436 : ∀ (k : ℤ) (f : K), domain_vector_condition nu k f → domain_vector_condition nu (k - e) (exists_continuous_polynomial_divided_difference f) := by rw [← hdl]; exact h_loc_13138
  have hy1 := hy 1; have tangent_size_one_of_height_axioms := hq 1; have hy0 := hy 0; have tan_101 := hq 0
  obtain ⟨c1, evr_100⟩ := domain_vector_of_parameter_relation nu hQ exists_continuous_polynomial_divided_difference h_loc_23522 hrq hy1 tangent_size_one_of_height_axioms hy0 tan_101 P hP0 e N _ _ (by omega) h_loc_15436 hP n n'
    hnb hK0 (by omega)
  obtain ⟨c2, blm_100⟩ := domain_vector_of_parameter_relation nu hQ exists_continuous_polynomial_divided_difference h_loc_23522 hrq hy1 tangent_size_one_of_height_axioms hy0 tan_101 P hP0 e (N + e) _ _ (by omega) h_loc_15436 hP
    _ _ evr_100 c1 (by omega)
  obtain ⟨curve_point_vanishing_of_fiber_hypotheses, def_100⟩ := domain_vector_of_parameter_relation nu hQ exists_continuous_polynomial_divided_difference h_loc_23522 hrq hy1 tangent_size_one_of_height_axioms hy0 tan_101 P hP0 e (N + e + e) _ _ (by omega)
    h_loc_15436 hP _ _ blm_100 c2 (by omega)
  set NormalizedWeightCoordinates := derivation_matrix_1 exists_continuous_polynomial_divided_difference (y 0) n
  set h_loc_15930 := derivation_matrix_1 exists_continuous_polynomial_divided_difference (q 0) n'
  set v := derivation_triple exists_continuous_polynomial_divided_difference (y 0) (derivation_triple exists_continuous_polynomial_divided_difference (y 0) (derivation_triple exists_continuous_polynomial_divided_difference (y 0) n))
  set v' := derivation_triple exists_continuous_polynomial_divided_difference (q 0) (derivation_triple exists_continuous_polynomial_divided_difference (q 0) (derivation_triple exists_continuous_polynomial_divided_difference (q 0) n'))
  set E := h_loc_15930 - P * NormalizedWeightCoordinates with hE
  have hPN : ∀ i j, (P * NormalizedWeightCoordinates) i j = (P.mulVec (![n, derivation_triple exists_continuous_polynomial_divided_difference (y 0) n, derivation_triple exists_continuous_polynomial_divided_difference (y 0) (derivation_triple exists_continuous_polynomial_divided_difference (y 0) n)] j)) i := by
    intro i j; simp [NormalizedWeightCoordinates, derivation_matrix_1, Matrix.mul_apply, Matrix.mulVec, dotProduct]
  set A2 : ℕ := N + 2 * e
  have h_loc_5309 : ∀ i j, domain_vector_condition nu (-(A2 : ℕ)) (NormalizedWeightCoordinates i j) := by
    intro i j
    fin_cases j
    · simpa [NormalizedWeightCoordinates, derivation_matrix_1] using place_order_antitone nu (by push_cast; omega) (hnb i)
    · simpa [NormalizedWeightCoordinates, derivation_matrix_1] using place_order_antitone nu (by push_cast; omega) (evr_100 i)
    · simpa [NormalizedWeightCoordinates, derivation_matrix_1] using place_order_antitone nu (by push_cast; omega) (blm_100 i)
  have h_loc_3842 : ∀ i j, domain_vector_condition nu ((μ : ℤ) - e - N - L - 2 * e) (E i j) := by
    intro i j
    simp only [hE, Matrix.sub_apply, hPN]
    fin_cases j
    · simpa [h_loc_15930, derivation_matrix_1] using place_order_antitone nu (by omega) (hK0 i)
    · simpa [h_loc_15930, derivation_matrix_1] using place_order_antitone nu (by omega) (c1 i)
    · simpa [h_loc_15930, derivation_matrix_1] using place_order_antitone nu (by omega) (c2 i)
  obtain ⟨h_loc_3858, h_loc_1666⟩ := domain_condition_adjugate nu π hπ A2 NormalizedWeightCoordinates h_loc_5309
  have h_loc_19386 : NormalizedWeightCoordinates.det • v' - h_loc_15930.mulVec (NormalizedWeightCoordinates.adjugate.mulVec v) =
      NormalizedWeightCoordinates.det • (v' - P.mulVec v) - E.mulVec (NormalizedWeightCoordinates.adjugate.mulVec v) := by
    have hN' : h_loc_15930 = E + P * NormalizedWeightCoordinates := by rw [hE]; abel
    rw [hN', Matrix.add_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec v NormalizedWeightCoordinates, Matrix.mul_adjugate,
      Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_smul, smul_sub]
    abel
  have h_loc_25089 : NormalizedWeightCoordinates.det • v' = h_loc_15930.mulVec (NormalizedWeightCoordinates.adjugate.mulVec v) := by
    rw [← sub_eq_zero]
    funext r
    by_contra eva_108
    have h_loc_10555 : domain_vector_condition nu ((μ : ℤ) - e - N - L - 3 * e - 3 * A2 - (N + 3 * e) - 2 * A2 - 2 * e)
        ((NormalizedWeightCoordinates.det • v' - h_loc_15930.mulVec (NormalizedWeightCoordinates.adjugate.mulVec v)) r) := by
      rw [h_loc_19386, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      refine local_bound_sub nu ?_ ?_
      · exact place_order_antitone nu (by push_cast; omega) (place_bound_const_mul nu h_loc_3858 (curve_point_vanishing_of_fiber_hypotheses r))
      · simp only [Matrix.mulVec, dotProduct]
        refine local_bound_sum nu _ _ _ fun j _ => ?_
        refine place_order_antitone nu (by push_cast; omega) (place_bound_const_mul nu (h_loc_3842 r j) (local_bound_sum nu _ _ (-(2 * A2 : ℤ) +
          -((N + e + e + e : ℕ) : ℤ)) fun s _ => place_bound_const_mul nu (h_loc_1666 j s) (def_100 s)))
    have hle := h_loc_20176 r eva_108
    have := le_trans h_loc_10555 hle
    have : (μ : ℤ) - e - N - L - 3 * e - 3 * A2 - (N + 3 * e) - 2 * A2 - 2 * e ≤ h_arg_9308 := by
      exact_mod_cast this
    push_cast [A2] at this
    omega
  have h_loc_5091 := field_algebra_condition_15 exists_integral_lift_of_integer K exists_continuous_polynomial_divided_difference (y 0) (q 0) n n' h_loc_2247 h_loc_25089
  have hz := hM2 _ h_loc_5091
  have hU : IsUnit NormalizedWeightCoordinates.det := isUnit_iff_ne_zero.mpr h_loc_2247
  have hPs : h_loc_15930 * NormalizedWeightCoordinates⁻¹ = E * NormalizedWeightCoordinates⁻¹ + P := by
    rw [hE, Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hU, Matrix.mul_one]; abel
  rw [hPs, Matrix.add_apply] at hz
  have h_loc_4913 : NormalizedWeightCoordinates.det * (E * NormalizedWeightCoordinates⁻¹) 0 2 = (E * NormalizedWeightCoordinates.adjugate) 0 2 := by
    rw [Matrix.inv_def, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul, ← mul_assoc,
      Ring.inverse_eq_inv', mul_inv_cancel₀ h_loc_2247, one_mul]
  have hdP : domain_vector_condition nu ((μ : ℤ) - e - N - L - 2 * e + -(2 * A2 : ℤ)) (NormalizedWeightCoordinates.det * P 0 2) := by
    have e1 : NormalizedWeightCoordinates.det * P 0 2 = -(E * NormalizedWeightCoordinates.adjugate) 0 2 := by
      rw [← h_loc_4913]; linear_combination NormalizedWeightCoordinates.det * hz
    rw [e1]
    refine local_bound_neg nu ?_
    simp only [Matrix.mul_apply]
    exact local_bound_sum nu _ _ _ fun r _ => by
      exact_mod_cast place_bound_const_mul nu (h_loc_3842 0 r) (h_loc_1666 r 2)
  have h_loc_2652 := local_quotient_estimate nu hdP h_loc_22966
  obtain ⟨s, hs, h_arg_579⟩ := shifted_subspace_weight_coefficient (y := y) t μ hμ
  have hs0 : domain_vector_condition nu 0 s := by
    rw [h_arg_579]; exact local_bound_sum nu _ _ _ fun j _ => by
      simpa using place_bound_const_mul nu (local_bound_aeval nu hQ hy _) (by simpa using local_bound_pow nu exc_101 j)
  have hw : ¬ domain_vector_condition nu 1 (y 1 ^ 2 + t * s) := by
    intro h
    have h2 : domain_vector_condition nu 1 (y 1 ^ 2) := by
      have := local_bound_sub nu h (show domain_vector_condition nu 1 (t * s) by simpa using place_bound_const_mul nu ht hs0)
      simpa using this
    have hc : domain_vector_condition nu 0 (2 * y 0 * (y 0 - 1)) := by
      have h2' : domain_vector_condition nu 0 (2 : K) := by simpa using place_nat_cast nu hQ 2
      simpa using place_bound_const_mul nu (place_bound_const_mul nu h2' hy0) (local_bound_sub nu hy0 (order_one_iff_nonunit nu))
    have := place_bound_const_mul nu h2 (local_bound_pow nu hc 2)
    have h1 : y 1 ^ 2 * (2 * y 0 * (y 0 - 1)) ^ 2 = 1 := by linear_combination (1 + 2 * y 0 * (y 0 - 1) * y 1) * h_loc_23522
    rw [h1] at this
    unfold domain_vector_condition at this; rw [nu.map_one] at this
    have hlo_156 : ((1 : ℤ) : WithTop ℤ) ≤ ((0 : ℤ) : WithTop ℤ) := this
    exact absurd (WithTop.coe_le_coe.mp hlo_156) (by norm_num)
  have hs' : P 0 2 = t ^ 2 * (y 1 ^ 2 + t * s) := hs
  rw [hs'] at h_loc_2652
  have := index_le_twice_order nu h_loc_2652 hT hw
  push_cast [A2] at this
  omega

end Final

end

end residue_matrix_condition_6.M.CoefficientValuation_1
