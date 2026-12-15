module
public import P.UniformBasisBound_M84485

@[expose] public section

noncomputable section

namespace w_arith.scalar_extension_condition_1
open w_arith.V.EffectiveForm_1 NumberField Polynomial
open scoped Polynomial.Bivariate

namespace algebraic_approximation_bound

variable {F : Type} [Field F] [NumberField F] {K : Type} [Field K] [Algebra F K] {J : ℝ} {x y : K} {n : ℕ}
  {w w' : K}

theorem exists_bounded_local_ideal_expansion : algebraic_approximation_bound F J x y n 0 :=
  ⟨0, 1, by simp, by simp, by simp, by simp⟩

theorem tendsto_of_flat_valuation_transfer : algebraic_approximation_bound F J x y n 1 :=
  ⟨1, 1, by simp, by simp, by simp, by simp⟩

theorem eval {P : F[X][Y]} (hP : (field_weight_filtration F J).energy_gap_le_perturbed_norm_sq.size P ≤ n) :
    algebraic_approximation_bound F J x y n (aevalAeval x y P) :=
  ⟨P, 1, hP, by simp, by simp, by simp⟩

theorem const {c : F} (hc : (field_weight_filtration F J).size c ≤ n) : algebraic_approximation_bound F J x y n (algebraMap F K c) := by
  refine ⟨C (C c), 1, ?_, by simp, by simp, by simp⟩
  exact ((field_weight_filtration F J).map_pow_and_aeval_of_map_mul_right.polynomial_size_constant_le (C c)).trans (((field_weight_filtration F J).polynomial_size_constant_le c).trans hc)

theorem natCast {N : ℕ} (hN : N ≤ n) : algebraic_approximation_bound F J x y n (N : K) := by
  have := const (x := x) (y := y) (K := K) (J := J) (((field_weight_filtration F J).size_nat_cast_le N).trans hN)
  rwa [map_natCast] at this

theorem exi_106 (h : algebraic_approximation_bound F J x y n w) : algebraic_approximation_bound F J x y n (-w) := by
  obtain ⟨P, Q, hP, hQ, h_ne_zero_368, hw⟩ := h
  refine ⟨-P, Q, by rwa [WeightedRingFiltration.alg_of_size_neg], hQ, h_ne_zero_368, ?_⟩
  rw [map_neg, ← hw, neg_mul]

theorem exi_104 (h : algebraic_approximation_bound F J x y n w) : algebraic_approximation_bound F J x y n w⁻¹ := by
  by_cases hw0 : w = 0
  · rw [hw0, inv_zero]
    exact exists_bounded_local_ideal_expansion
  · obtain ⟨P, Q, hP, hQ, h_ne_zero_368, hw⟩ := h
    have hP0 : aevalAeval x y P ≠ 0 := hw ▸ mul_ne_zero hw0 h_ne_zero_368
    exact ⟨Q, P, hQ, hP, hP0, by rw [← hw, ← mul_assoc, inv_mul_cancel₀ hw0, one_mul]⟩

private theorem approximation_bound_add {m m' : ℕ} (h : algebraic_approximation_bound F J x y m w) (h' : algebraic_approximation_bound F J x y m' w') :
    algebraic_approximation_bound F J x y (m + m' + 1) (w + w') := by
  obtain ⟨P, Q, hP, hQ, h_ne_zero_368, hw⟩ := h
  obtain ⟨P', Q', hP', hQ', h_loc_2149, hw'⟩ := h'
  refine ⟨P * Q' + P' * Q, Q * Q', ?_, ?_, ?_, ?_⟩
  · have h0 : (field_weight_filtration F J).energy_gap_le_perturbed_norm_sq.size (P * Q' + P' * Q) ≤
        max ((field_weight_filtration F J).energy_gap_le_perturbed_norm_sq.size (P * Q')) ((field_weight_filtration F J).energy_gap_le_perturbed_norm_sq.size (P' * Q)) + 1 :=
      (field_weight_filtration F J).map_pow_and_aeval_of_map_mul_right.polynomial_size_le_max_succ _ _
    have h1 := (field_weight_filtration F J).energy_gap_le_perturbed_norm_sq.alg_of_size_mul_2 P Q'
    have h2 := (field_weight_filtration F J).energy_gap_le_perturbed_norm_sq.alg_of_size_mul_2 P' Q
    omega
  · have := (field_weight_filtration F J).energy_gap_le_perturbed_norm_sq.alg_of_size_mul_2 Q Q'
    omega
  · rw [map_mul]
    exact mul_ne_zero h_ne_zero_368 h_loc_2149
  · rw [map_add, map_mul, map_mul, map_mul, ← hw, ← hw']
    ring

private theorem power_series_lift_relation {m m' : ℕ} (h : algebraic_approximation_bound F J x y m w) (h' : algebraic_approximation_bound F J x y m' w') :
    algebraic_approximation_bound F J x y (m + m') (w * w') := by
  obtain ⟨P, Q, hP, hQ, h_ne_zero_368, hw⟩ := h
  obtain ⟨P', Q', hP', hQ', h_loc_2149, hw'⟩ := h'
  refine ⟨P * P', Q * Q', ?_, ?_, ?_, ?_⟩
  · exact ((field_weight_filtration F J).energy_gap_le_perturbed_norm_sq.alg_of_size_mul_2 P P').trans (by omega)
  · exact ((field_weight_filtration F J).energy_gap_le_perturbed_norm_sq.alg_of_size_mul_2 Q Q').trans (by omega)
  · rw [map_mul]
    exact mul_ne_zero h_ne_zero_368 h_loc_2149
  · rw [map_mul, map_mul, ← hw, ← hw']
    ring

private theorem submodule_limit_estimate {m : ℕ} (h : algebraic_approximation_bound F J x y m w) (k : ℕ) :
    algebraic_approximation_bound F J x y (k * m) (w ^ k) := by
  induction k with
  | zero =>
    rw [zero_mul, pow_zero]
    exact tendsto_of_flat_valuation_transfer
  | succ k ih =>
    rw [pow_succ, add_mul, one_mul]
    exact power_series_lift_relation ih h

private theorem weighted_matrix_sum_linear {β : Type*} {m : ℕ} (s : Finset β) {u : β → K} :
    (∀ a ∈ s, algebraic_approximation_bound F J x y m (u a)) → algebraic_approximation_bound F J x y (s.card * (m + 1)) (∑ a ∈ s, u a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro _
    rw [Finset.card_empty, zero_mul, Finset.sum_empty]
    exact exists_bounded_local_ideal_expansion
  | @insert a s ha ih =>
    intro hu
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    refine (approximation_bound_add (hu a (Finset.mem_insert_self a s)) (ih fun c hc => hu c (Finset.mem_insert_of_mem hc))).mono ?_
    exact Nat.le_of_eq (by ring)

private theorem linear_factor_product_identity_1 {β : Type*} {m : ℕ} (s : Finset β) {u : β → K} :
    (∀ a ∈ s, algebraic_approximation_bound F J x y m (u a)) → algebraic_approximation_bound F J x y (s.card * m) (∏ a ∈ s, u a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro _
    rw [Finset.card_empty, zero_mul, Finset.prod_empty]
    exact tendsto_of_flat_valuation_transfer
  | @insert a s ha ih =>
    intro hu
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    refine (power_series_lift_relation (hu a (Finset.mem_insert_self a s)) (ih fun c hc => hu c (Finset.mem_insert_of_mem hc))).mono ?_
    exact Nat.le_of_eq (by ring)

variable {G : ℕ → ℕ} (hG : Num_100 G) {i b : ℕ} {α : Type*}
include hG

private theorem le_of_quadratic_bounds {m : ℕ} (hm : m ≤ (G^[i] b + 2) ^ 2) : m ≤ G^[i + 1] b :=
  hm.trans (hG.pow_le_iterate_succ_of_prime_power_window (x := G^[i] b + 2) (y := 2) le_rfl (by omega))

theorem up {j : ℕ} (h : algebraic_approximation_bound F J x y (G^[i] b) w) (hij : i ≤ j) :
    algebraic_approximation_bound F J x y (G^[j] b) w :=
  h.mono (hG.iterate_le_size_add_mul hij le_rfl)

theorem left : algebraic_approximation_bound F J x y (G^[i + 1] b) x := by
  refine ⟨C X, 1, ?_, by simp, by simp, by rw [map_one, mul_one, aevalAeval_X]⟩
  exact ((field_weight_filtration F J).map_pow_and_aeval_of_map_mul_right.polynomial_size_constant_le X).trans ((field_weight_filtration F J).size_variable_le_one.trans hG.one_le_log_norm_discr_sum)

theorem right : algebraic_approximation_bound F J x y (G^[i + 1] b) y := by
  refine ⟨X, 1, ?_, by simp, by simp, by rw [map_one, mul_one, aevalAeval_Y]⟩
  exact (field_weight_filtration F J).map_pow_and_aeval_of_map_mul_right.size_variable_le_one.trans hG.one_le_log_norm_discr_sum

theorem add (h : algebraic_approximation_bound F J x y (G^[i] b) w) (h' : algebraic_approximation_bound F J x y (G^[i] b) w') :
    algebraic_approximation_bound F J x y (G^[i + 1] b) (w + w') :=
  (approximation_bound_add h h').mono (le_of_quadratic_bounds hG (by nlinarith))

theorem fg_adjoin_and_is_transcendence_basis (h : algebraic_approximation_bound F J x y (G^[i] b) w) (h' : algebraic_approximation_bound F J x y (G^[i] b) w') :
    algebraic_approximation_bound F J x y (G^[i + 1] b) (w - w') := by
  rw [sub_eq_add_neg]
  exact add hG h h'.exi_106

theorem mul (h : algebraic_approximation_bound F J x y (G^[i] b) w) (h' : algebraic_approximation_bound F J x y (G^[i] b) w') :
    algebraic_approximation_bound F J x y (G^[i + 1] b) (w * w') :=
  (power_series_lift_relation h h').mono (hG.lev_100 le_rfl le_rfl)

theorem hol_100 (h : algebraic_approximation_bound F J x y (G^[i] b) w) (h' : algebraic_approximation_bound F J x y (G^[i] b) w') :
    algebraic_approximation_bound F J x y (G^[i + 1] b) (w / w') := by
  rw [div_eq_mul_inv]
  exact mul hG h h'.exi_104

theorem smul {c : F} (h : algebraic_approximation_bound F J x y (G^[i] b) w) (hc : (field_weight_filtration F J).size c ≤ G^[i] b) :
    algebraic_approximation_bound F J x y (G^[i + 1] b) (c • w) := by
  rw [Algebra.smul_def]
  exact mul hG (const hc) h

theorem pow {k : ℕ} (h : algebraic_approximation_bound F J x y (G^[i] b) w) (hk : k ≤ G^[i] b) :
    algebraic_approximation_bound F J x y (G^[i + 1] b) (w ^ k) :=
  (submodule_limit_estimate h k).mono (hG.mat_101 hk le_rfl)

theorem pol_100 {s : Finset α} {u : α → K} (hs : s.card ≤ G^[i] b)
    (hu : ∀ a ∈ s, algebraic_approximation_bound F J x y (G^[i] b) (u a)) :
    algebraic_approximation_bound F J x y (G^[i + 1] b) (∑ a ∈ s, u a) :=
  (weighted_matrix_sum_linear s hu).mono (le_of_quadratic_bounds hG (by nlinarith [Nat.mul_le_mul_right (G^[i] b + 1) hs]))

theorem witt_filtration_finset_prod {s : Finset α} {u : α → K} (hs : s.card ≤ G^[i] b)
    (hu : ∀ a ∈ s, algebraic_approximation_bound F J x y (G^[i] b) (u a)) :
    algebraic_approximation_bound F J x y (G^[i + 1] b) (∏ a ∈ s, u a) :=
  (linear_factor_product_identity_1 s hu).mono (hG.mat_101 hs le_rfl)

theorem small_section_of_prime_power_window [Fintype α] {c : α → F} {u : α → K} (hα : Nat.card α ≤ G^[i] b)
    (hc : ∀ a, (field_weight_filtration F J).size (c a) ≤ G^[i] b) (hu : ∀ a, algebraic_approximation_bound F J x y (G^[i] b) (u a)) :
    algebraic_approximation_bound F J x y (G^[i + 2] b) (∑ a, c a • u a) :=
  pol_100 hG (i := i + 1) (hG.up (hG.univ_card_le_iterate hα) (by omega)) fun a _ => smul hG (hu a) (hc a)

end algebraic_approximation_bound

end w_arith.scalar_extension_condition_1
