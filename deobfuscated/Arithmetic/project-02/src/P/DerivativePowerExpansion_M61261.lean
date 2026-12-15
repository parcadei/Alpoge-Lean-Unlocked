module
public import P.PolynomialDataOfCore_M03898
public import P.ExistsBivariateRemainderOfDegreeLt_M43091
public import P.ExistsPolynomialEvalRepresentation_M34542
public import P.CoeffLeDegreeOfNonneg_M60464

@[expose] public section

noncomputable section

open has_bounded_polynomial_representation.V IntermediateFieldArithmetic Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1

variable {k K : Type} [Field k] [IsAlgClosed k] [Field K] [Algebra k K] [Mie_100 k K] {σ : ValuativeRankOneBounds} {ξ υ : K}
  {G : σ.Γ → k[X][Y]} {N : σ.FilteredRationalSection → k[X][Y]}

private theorem negative_part_apply_1 (x : K) (P : PadicComplexValuation k K) : (exists_monic_division_degree_bound k x)⁻ P = max (-P.valuation_pow_degree_le_of_total_degree_le x) 0 := by
  rw [negPart_def, Finsupp.sup_apply, Finsupp.neg_apply, Finsupp.zero_apply, local_order_eq_valuation_exponent]

omit [IsAlgClosed k] [Mie_100 k K] in
private theorem effective_divisor_apply_le_degree {D : Isr_100 k K} (h : 0 ≤ D) (P : PadicComplexValuation k K) : D P ≤ D.degree := by
  rw [Finsupp.degree_apply]
  by_cases hP : P ∈ D.support
  · exact Finset.single_le_sum (fun Q _ => by simpa using Finsupp.le_def.1 h Q) hP
  · rw [Finsupp.notMem_support_iff.1 hP]
    exact Finset.sum_nonneg fun Q _ => by simpa using Finsupp.le_def.1 h Q

omit [IsAlgClosed k] [Mie_100 k K] in
private theorem int_cast_ne_zero_of_degree_bound {n : ℕ} (hk : polynomial_ring_condition k n) {e : ℤ} (h0 : 0 < e) (hn : e ≤ n) :
    (e : k) ≠ 0 := by
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h0.le
  rw [Int.cast_natCast]
  exact hk m (by omega) (by omega)

private theorem PlaneFunctionFieldPresentation.order_at_place_of_eval_sub {x y : K} {G : k[X][Y]} (h : PlaneFunctionFieldPresentation x y G)
    (hk : polynomial_ring_condition k G.natDegree) {P : PadicComplexValuation k K} (hx : P.1 x ≤ 1) :
    0 < P.valuation_pow_degree_le_of_total_degree_le (x - algebraMap k K (P.ev x)) ∧ P.valuation_pow_degree_le_of_total_degree_le (x - algebraMap k K (P.ev x)) ≤ G.natDegree ∧
      order_at_place k x P = P.valuation_pow_degree_le_of_total_degree_le (x - algebraMap k K (P.ev x)) - 1 := by
  set t := x - algebraMap k K (P.ev x)
  have exc_101 : t ≠ 0 := fun e => h.transcendental (by
    rw [show x = algebraMap k K (P.ev x) by rw [← sub_eq_zero]; exact e]; exact isAlgebraic_algebraMap _)
  have hpos : 0 < P.valuation_pow_degree_le_of_total_degree_le t := (P.valuation_factor_pos_of_finite exc_101).2 (PadicComplexValuation.from_spec_eval_of_is_affine_open P hx)
  have hle : P.valuation_pow_degree_le_of_total_degree_le t ≤ G.natDegree := by
    rw [h.natDegree_eq]; exact order_sub_const_le_finrank h.transcendental P _
  refine ⟨hpos, hle, ?_⟩
  have hd : rat_func_derivation k P.u x = rat_func_derivation k P.u t := by
    rw [map_sub, Derivation.map_algebraMap, sub_zero]
  rw [order_at_place, hd, (valuation_derivative_eq_sub_one P exc_101 (int_cast_ne_zero_of_degree_bound hk hpos hle)).2]

private theorem PlaneFunctionFieldPresentation.order_at_place_of_zero {x y : K} {G : k[X][Y]} (h : PlaneFunctionFieldPresentation x y G)
    (hk : polynomial_ring_condition k G.natDegree) {P : PadicComplexValuation k K} (hx : ¬P.1 x ≤ 1) :
    0 < -P.valuation_pow_degree_le_of_total_degree_le x ∧ -P.valuation_pow_degree_le_of_total_degree_le x ≤ G.natDegree ∧ order_at_place k x P = P.valuation_pow_degree_le_of_total_degree_le x - 1 := by
  have hx0 : x ≠ 0 := fun e => hx (by simp [e])
  have hpos : 0 < -P.valuation_pow_degree_le_of_total_degree_le x := by
    have := (P.valuation_exponent_nonneg x).not.2 hx; omega
  have hle : -P.valuation_pow_degree_le_of_total_degree_le x ≤ G.natDegree := by
    have := effective_divisor_apply_le_degree (negPart_nonneg (exists_monic_division_degree_bound k x)) P
    rw [degree_eq_finrank h.transcendental, negative_part_apply_1, ← h.natDegree_eq] at this
    omega
  refine ⟨hpos, hle, ?_⟩
  rw [order_at_place, (valuation_derivative_eq_sub_one P hx0 (by
    rw [show P.valuation_pow_degree_le_of_total_degree_le x = -(-P.valuation_pow_degree_le_of_total_degree_le x) by ring, Int.cast_neg, neg_ne_zero]
    exact int_cast_ne_zero_of_degree_bound hk hpos hle)).2]

private theorem PlaneFunctionFieldPresentation.power_span_clear_derivative_denominator {x y : K} {G : k[X][Y]} (h : PlaneFunctionFieldPresentation x y G)
    (hd : bivariate_total_degree_le_1 G.natDegree G) (hk : polynomial_ring_condition k G.natDegree) (hsep : valuation_tuple_condition k x) {w : ℕ} (hw : 0 < w)
    {s : K} (hs : s ∈ power_span_1 k x w) :
    s * aevalAeval x y (derivative G) ^ (w * G.natDegree - 1) ∈
      galois_double_theta_translate ((((w * G.natDegree - 1) * (G.natDegree - 1) : ℕ) : ℤ) • (exists_monic_division_degree_bound k x)⁻) := by
  set n := G.natDegree
  set g := aevalAeval x y (derivative G)
  have hg : g ≠ 0 := h.derivative_ne_zero_iff.2 hsep
  have hx0 : x ≠ 0 := fun e => h.transcendental (e ▸ isAlgebraic_zero)
  have h_mem_2490 : g ∈ galois_double_theta_translate (((n - 1 : ℕ) : ℤ) • (exists_monic_division_degree_bound k x)⁻) :=
    aeval_aeval_mem_divisor_space hx0 (mem_closure_double_theta_translate hx0 h.monic hd h.aeval_eq_zero) hd.derivative_coeff_bound
  rcases eq_or_ne s 0 with rfl | hs0
  · simp
  refine (mem_divisor_space_iff_2 (mul_ne_zero hs0 (pow_ne_zero _ hg))).2 fun P => ?_
  have h1 := (mem_divisor_space_iff_2 hs0).1 hs P
  have h2 := (mem_divisor_space_iff_2 hg).1 h_mem_2490 P
  have form_nonneg_of_mem : 0 < n := h.nat_degree_pos_of_irreducible_dvd_monic
  set W := w * n - 1 with hW
  simp only [Finsupp.smul_apply, smul_eq_mul, valuation_expansion_eq hsep, negative_part_apply_1] at h1 h2 ⊢
  rw [P.valuation_exponent_mul hs0 (pow_ne_zero _ hg), ← zpow_natCast, P.valuation_exponent_zpow_1]
  have hn1 : ((n - 1 : ℕ) : ℤ) = n - 1 := by omega
  have h_ne_zero_699 : (0 : ℤ) ≤ W := by positivity
  rw [hn1] at h2
  push_cast [hn1]
  by_cases hx : P.1 x ≤ 1
  · have hxo : 0 ≤ P.valuation_pow_degree_le_of_total_degree_le x := (P.valuation_exponent_nonneg x).2 hx
    rw [max_eq_right (by omega)]
    have hy := valuation_le_one_of_monic P h.monic h.aeval_eq_zero hx
    have hg1 : 0 ≤ P.valuation_pow_degree_le_of_total_degree_le g := (P.valuation_exponent_nonneg _).2 (bivariate_evaluation_valuation_le_one P hx hy _)
    obtain ⟨he0, smo_100, hdx⟩ := h.order_at_place_of_eval_sub hk hx
    rcases hg1.eq_or_lt with hg0 | hg0
    · have hlo_168 : iterated_derivative_bound x y G P := ⟨hx, by rw [P.valuation_eq_exp_neg_valuation_exponent hg, ← hg0, neg_zero, WithZero.exp_zero]⟩
      have := hlo_168.order_at_place_eq_zero h.monic h.aeval_eq_zero h.adjoin_eq_top_of_consecutive_orders
      rw [this] at h1
      rw [← hg0]
      simp only [mul_zero, neg_zero, add_zero] at h1 ⊢
      exact h1
    · have h_mem_119 : (W : ℤ) = w * n - 1 := by
        have : 1 ≤ w * n := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero hw.ne' form_nonneg_of_mem.ne')
        omega
      rw [hdx] at h1
      nlinarith [mul_nonneg h_ne_zero_699 (show (0:ℤ) ≤ P.valuation_pow_degree_le_of_total_degree_le g - 1 by omega),
        mul_nonneg (show (0:ℤ) ≤ w by positivity) (show (0:ℤ) ≤ n - P.valuation_pow_degree_le_of_total_degree_le (x - algebraMap k K (P.ev x)) by omega)]
  · obtain ⟨he0, smo_100, hdx⟩ := h.order_at_place_of_zero hk hx
    rw [max_eq_left (by omega)] at h2 ⊢
    rw [hdx] at h1
    nlinarith [mul_le_mul_of_nonneg_left h2 h_ne_zero_699, show (0:ℤ) ≤ w by positivity]

omit [IsAlgClosed k] [Mie_100 k K] in
private theorem pow_mem_translated_space {A : Isr_100 k K} {u : K} (hu : u ∈ galois_double_theta_translate A) (j : ℕ) : u ^ j ∈ galois_double_theta_translate ((j : ℤ) • A) := by
  induction j with
  | zero => simp [mem_divisor_space_iff]
  | succ j ih =>
    rw [pow_succ, Nat.cast_succ, add_smul, one_smul]
    exact mul_mem_divisor_space_add ih hu

omit [IsAlgClosed k] [Mie_100 k K] in
private theorem bivariate_eval_term_sum {α : Type} (s : Finset α) (x y : K) (G : k[X][Y]) (n w : ℕ) (u : α → k[X][Y]) :
    bivariate_eval_term x y G n w (∑ a ∈ s, u a) = ∑ a ∈ s, bivariate_eval_term x y G n w (u a) := by
  simp only [bivariate_eval_term, map_sum, Finset.sum_div]

private theorem power_span_change_of_parameter {ξ t : K} (hξ : valuation_tuple_condition k ξ) (ht : valuation_tuple_condition k t) {w : ℕ} {s : K}
    (hs : s ∈ power_span_1 k ξ w) : s / rat_func_derivation k ξ t ^ w ∈ power_span_1 k t w := by
  have hD : rat_func_derivation k ξ t ≠ 0 := (parameter_iff_derivation_ne_zero hξ).1 ht
  rcases eq_or_ne s 0 with rfl | hs0
  · simp
  rw [power_span_1, mem_divisor_space_iff_1 hs0] at hs
  rw [power_span_1, mem_divisor_space_iff_1 (div_ne_zero hs0 (pow_ne_zero _ hD)), relative_derivation_change hξ ht, div_eq_mul_inv,
    deriv_mul_eventually hs0 (inv_ne_zero (pow_ne_zero _ hD)), ← zpow_natCast, ← zpow_neg, divisor_pow_1]
  convert hs using 1
  rw [smul_add, neg_smul]
  abel

private theorem neg_twice_pole_le_order {x : K} (hx : valuation_tuple_condition k x) (P : PadicComplexValuation k K) : -(2 * (exists_monic_division_degree_bound k x)⁻ P) ≤ order_at_place k x P := by
  rw [negative_part_apply_1]
  by_cases h1 : P.1 x ≤ 1
  · have := (P.valuation_exponent_nonneg x).2 h1
    have h0 : 0 ≤ order_at_place k x P := (P.valuation_exponent_nonneg _).2 (valuation_derivation_le_one P h1)
    rw [max_eq_right (by omega)]
    omega
  · have hneg : P.valuation_pow_degree_le_of_total_degree_le x < 0 := by have := (P.valuation_exponent_nonneg x).not.2 h1; omega
    have hx0 : x ≠ 0 := fun e => h1    (by simp [e])
    have hd : rat_func_derivation k P.u x ≠ 0 :=   (parameter_iff_derivation_ne_zero (padic_complex_valuation_bound P)).1 hx
    have wed_100 := valuation_derivative_le            P hx0
    rw [P.valuation_eq_exp_neg_valuation_exponent hd, WithZero.exp_le_exp] at wed_100
    rw [max_eq_left (by omega), order_at_place]
    omega

theorem PlaneFunctionFieldPresentation.exists_bivariate_representative_of_power_span {x y : K} {G : k[X][Y]} {n : ℕ} (h : PlaneFunctionFieldPresentation x y G)
    (hn : G.natDegree = n) (hd : bivariate_total_degree_le_1 n G) (hk : polynomial_ring_condition k n) {w : ℕ} (hw : 0 < w) {s : K}
    (hs : s ∈ power_span_1 k x w) : ∃ u : k[X][Y], u.degree < n ∧ bivariate_total_degree_le_1 (w * n ^ 2) u ∧ s = bivariate_eval_term x y G n w u := by
  subst hn
  have form_nonneg_of_mem := h.nat_degree_pos_of_irreducible_dvd_monic
  have hsep : valuation_tuple_condition k x := valuation_tuple_of_transcendental_generator h.transcendental h.adjoin_eq_top_of_consecutive_orders
    (by rw [← h.natDegree_eq]; exact hk _ form_nonneg_of_mem le_rfl)
  have hg := h.derivative_ne_zero_iff.2 hsep
  obtain ⟨q, h_loc_3709, hqt, hq⟩ := h.exists_bivariate_remainder_of_degree_lt hd hsep (h.power_span_clear_derivative_denominator hd hk hsep hw hs)
  have hwn : 1 ≤ w * G.natDegree := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero hw.ne' form_nonneg_of_mem.ne')
  refine ⟨q, h_loc_3709, hqt.mono ?_, ?_⟩
  · obtain ⟨b, hb⟩ : ∃ b, G.natDegree = b + 1 := ⟨_, (Nat.sub_add_cancel form_nonneg_of_mem).symm⟩
    rw [hb] at hwn ⊢
    obtain ⟨a, ha⟩ : ∃ a, w * (b + 1) = a + 1 := ⟨_, (Nat.sub_add_cancel hwn).symm⟩
    rw [ha]
    simp only [Nat.add_sub_cancel]
    have e : a * b + (b + 1) - 1 = a * b + b := by omega
    rw [e, sq, ← mul_assoc, ha]
    nlinarith
  · rw [bivariate_eval_term, ← hq, eq_div_iff (pow_ne_zero _ hg), mul_assoc, ← pow_succ, Nat.sub_add_cancel hwn]

namespace ValuativeRankOneBounds

theorem MonicFamilyConditions.exists_bounded_polynomial_representation_1 (h : σ.MonicFamilyConditions ξ υ G N) (hk : polynomial_ring_condition k σ.eight_times_genus_sub_one) (c : σ.Γ) {w : ℕ}
    (hw : 0 < w) {s : K} (hs : s ∈ power_span_1 k ξ w) :
    ∃ u : k[X][Y], bivariate_total_degree_le_1 (w * σ.eight_times_genus_sub_one ^ 2) u ∧ s = σ.weighted_bivariate_value ξ υ G N c w u := by
  obtain ⟨-, hξ, -⟩ := h.presentation_derivative_ne_zero
  have hxc := h.valuation_growth_of_transcendental c
  have hD : rat_func_derivation k ξ (σ.x_coord ξ υ G N c) ≠ 0 := (parameter_iff_derivation_ne_zero hξ).1 hxc
  obtain ⟨u, -, hu, e⟩ := (h.energy_gap_le_perturbed_norm_sq c).exists_bivariate_representative_of_power_span (h.natDegree_eq c) (h.degree_condition_2 c) hk hw
    (power_span_change_of_parameter hξ hxc hs)
  refine ⟨u, hu, ?_⟩
  rw [weighted_bivariate_value, ← e, div_mul_cancel₀ _ (pow_ne_zero _ hD)]

private theorem PolynomialReconstructionConditions.valuation_algebraic_unit_bound (h : σ.PolynomialReconstructionConditions ξ υ G N) (c : σ.Γ) :
    rat_func_derivation k ξ (σ.x_coord ξ υ G N c) ^ 4 / σ.chart_coordinate ξ υ G N c 0 ∈
      galois_double_theta_translate (((9 : ℕ) : ℤ) • (exists_monic_division_degree_bound k (σ.x_coord ξ υ G N c))⁻) := by
  obtain ⟨-, hξ, -⟩ := h.polynomial_data_of_core.presentation_derivative_ne_zero
  have hc := h.exists_chart_for_parameter_fiber c
  have hxc : valuation_tuple_condition k (σ.x_coord ξ υ G N c) := hc.valuation_growth_of_transcendental
  have hD : rat_func_derivation k ξ (σ.x_coord ξ υ G N c) ≠ 0 := (parameter_iff_derivation_ne_zero hξ).1 hxc
  have hs0 := hc.local_factor_congruence.1
  refine (mem_divisor_space_iff_2 (div_ne_zero (pow_ne_zero _ hD) hs0)).2 fun P => ?_
  have e1 := congrArg (· P) hc.negative_part_eq_add_four_smul
  have e2 := congrArg (· P) (relative_derivation_change hξ hxc)
  have spe_100 := neg_twice_pole_le_order hxc P
  simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, local_order_eq_valuation_exponent, valuation_expansion_eq hxc] at e1 e2 ⊢
  rw [div_eq_mul_inv, P.valuation_exponent_mul (pow_ne_zero _ hD) (inv_ne_zero hs0), ← zpow_natCast, P.valuation_exponent_zpow_1,
    ← zpow_neg_one, P.valuation_exponent_zpow_1]
  push_cast at e1 ⊢
  linarith

theorem PolynomialReconstructionConditions.exists_bounded_derivative_power_congruence (h : σ.PolynomialReconstructionConditions ξ υ G N) (c : σ.Γ) {u : k[X][Y]}
    (hu : σ.chart_coordinate ξ υ G N c 0 = σ.weighted_bivariate_value ξ υ G N c 4 u) :
    ∃ V : k[X][Y], bivariate_total_degree_le_1 (σ.eight_times_genus_sub_one + 8) V ∧ G c ∣ derivative (G c) ^ (4 * σ.eight_times_genus_sub_one + 1) - u * V := by
  obtain ⟨-, hξ, -⟩ := h.polynomial_data_of_core.presentation_derivative_ne_zero
  have hc := h.exists_chart_for_parameter_fiber c
  have hp := hc.energy_gap_le_perturbed_norm_sq
  have hD : rat_func_derivation k ξ (σ.x_coord ξ υ G N c) ≠ 0 := (parameter_iff_derivation_ne_zero hξ).1 hc.valuation_growth_of_transcendental
  have hs0 := hc.local_factor_congruence.1
  have hg := hp.derivative_ne_zero_iff.2 hc.valuation_growth_of_transcendental
  obtain ⟨q, -, hq, e⟩ := hp.exists_bivariate_remainder_of_degree_lt hc.degree_condition_2 hc.valuation_growth_of_transcendental (h.valuation_algebraic_unit_bound c)
  rw [h.natDegree_eq c] at hq
  refine ⟨q, hq.mono (by omega), ?_⟩
  rw [weighted_bivariate_value, bivariate_eval_term, div_mul_eq_mul_div, eq_div_iff (pow_ne_zero _ hg)] at hu
  rw [← hp.laurent_aeval_eq_zero_iff, map_sub, map_mul, map_pow, ← e, sub_eq_zero, div_mul_eq_mul_div,
    mul_div_assoc', eq_div_iff hs0]
  linear_combination aevalAeval (σ.x_coord ξ υ G N c) (σ.affine_y ξ υ G N c) (derivative (G c)) * hu

theorem PolynomialReconstructionConditions.derivative_power_interpolation_identity (h : σ.PolynomialReconstructionConditions ξ υ G N) (c : σ.Γ) (j : Fin 3) :
    ∃ A : Fin 2 → k[X][Y], (∀ b, bivariate_total_degree_le_1 (3 * σ.eight_times_genus_sub_one + 1) (A b)) ∧
      G σ.subfield_degree_condition_holds_1 ∣ N (σ.s c j) ^ (4 * σ.eight_times_genus_sub_one + 1) -
        ∑ b, σ.polynomial_coordinate_value N (σ.base b) (3 * σ.eight_times_genus_sub_one + 1) (A b) *
          (N (σ.s (σ.base b) 0) * σ.bivariate_polynomial_1 G N (σ.base b)) := by
  have hpc := h.polynomial_data_of_core
  obtain ⟨hp, hξ, -⟩ := hpc.presentation_derivative_ne_zero
  have hA : (((4 : ℕ) : ℤ) • relative_derivation_at k ξ).degree = σ.eight_times_genus_sub_one := by
    have := (h.exists_chart_for_parameter_fiber c).nat_degree_eq
    rw [h.natDegree_eq c] at this
    exact this.symm
  have hg : 2 * prime_matrix_condition_of_siegel_geometry k K + 1 ≤ σ.eight_times_genus_sub_one := by
    rw [h.integral_basis_comparison, eight_times_genus_sub_one]
    have := σ.two_le
    omega
  obtain ⟨q, q', hq, hq', e⟩ := derivative_bound_or_of_plane_presentations (h.exists_chart_for_parameter_fiber (σ.base 0)) (h.exists_chart_for_parameter_fiber (σ.base 1)) hA hg h.cover
    le_rfl (pow_mem_translated_space ((h.exists_chart_for_parameter_fiber c).mem j) (4 * σ.eight_times_genus_sub_one + 1))
  have hm : 4 * σ.eight_times_genus_sub_one + 1 - σ.eight_times_genus_sub_one = 3 * σ.eight_times_genus_sub_one + 1 := by omega
  rw [hm] at hq hq' e
  refine ⟨![q, q'], fun b => by fin_cases b <;> assumption, ?_⟩
  rw [← hp.bivariate_eval_eq_iff_dvd_sub hξ σ.eight_times_genus_sub_one ((4 * σ.eight_times_genus_sub_one + 1) * 4), bivariate_eval_term_pow, bivariate_eval_term_sum,
    Fin.sum_univ_two]
  have e0 := hpc.chart_coordinate_evaluation (σ.base 0) (3 * σ.eight_times_genus_sub_one + 1) q
  have e1 := hpc.chart_coordinate_evaluation (σ.base 1) (3 * σ.eight_times_genus_sub_one + 1) q'
  have p0 := hpc.chart_coordinate_eval_1 (σ.base 0)
  have p1 := hpc.chart_coordinate_eval_1 (σ.base 1)
  unfold bivariate_polynomial_value at e0 e1 p0 p1
  have hw : (4 * σ.eight_times_genus_sub_one + 1) * 4 = 4 * (3 * σ.eight_times_genus_sub_one + 1) + 4 * σ.eight_times_genus_sub_one := by ring
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hw, bivariate_eval_term_mul, e0, e1, p0, p1]
  exact e

theorem PolynomialReconstructionConditions.derivative_power_expansion (h : σ.PolynomialReconstructionConditions ξ υ G N) :
    ∃ α ∈ power_span_1 k ξ 40, ∃ γ ∈ power_span_1 k ξ 40, σ.chart_coordinate ξ υ G N (σ.base 1) 0 ^ 19 =
      α * σ.chart_coordinate ξ υ G N σ.subfield_degree_condition_holds_1 0 ^ 9 + γ * σ.chart_coordinate ξ υ G N σ.subfield_degree_condition_holds_1 0 ^ 8 := by
  obtain ⟨-, hξ, -⟩ := h.polynomial_data_of_core.presentation_derivative_ne_zero
  have hc0 := h.exists_chart_for_parameter_fiber σ.subfield_degree_condition_holds_1
  have hs0 := hc0.local_factor_congruence.1
  have h_mem_573 := hc0.negative_part_eq_add_four_smul
  have hx : triple_invariant (σ.chart_coordinate ξ υ G N σ.subfield_degree_condition_holds_1) = ξ := h.inherited_polynomial_eq
  rw [hx] at h_mem_573
  set W := relative_derivation_at k ξ with h_loc_14994
  set s0 := σ.chart_coordinate ξ υ G N σ.subfield_degree_condition_holds_1 0 with h_arg_8832
  have hloc : ∀ P : PadicComplexValuation k K, (P.1 ξ ≤ 1 → 0 ≤ W P ∧ P.valuation_pow_degree_le_of_total_degree_le s0 = -(4 * W P)) ∧
      (¬P.1 ξ ≤ 1 → W P = -2 ∧ P.valuation_pow_degree_le_of_total_degree_le s0 = 1 - 4 * W P) := by
    intro P
    have e := congrArg (· P) h_mem_573
    have hW : W P = order_at_place k ξ P := valuation_expansion_eq hξ P
    simp only [negative_part_apply_1, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, local_order_eq_valuation_exponent] at e
    push_cast at e
    constructor
    · intro hx1
      have := (P.valuation_exponent_nonneg ξ).2 hx1
      have h0 : 0 ≤ order_at_place k ξ P := (P.valuation_exponent_nonneg _).2 (valuation_derivation_le_one P hx1)
      rw [max_eq_right (by omega)] at e
      omega
    · intro hx1
      have hneg : P.valuation_pow_degree_le_of_total_degree_le ξ < 0 := by have := (P.valuation_exponent_nonneg ξ).not.2 hx1; omega
      have h1 : P.valuation_pow_degree_le_of_total_degree_le ξ = -1 := by have := h.aeval_unramified_of_derivations_eq_zero P; omega
      have h_ne_zero_246 : ξ ≠ 0 := fun e0 => hx1 (by simp [e0])
      have hd := (valuation_derivative_eq_sub_one P h_ne_zero_246 (by rw [h1]; simp)).2
      rw [max_eq_left (by omega)] at e
      have polynomial_compatibility_6 : W P = -2 := by rw [hW, order_at_place, hd, h1]; norm_num
      exact ⟨polynomial_compatibility_6, by omega⟩
  have ord_pow : ∀ (P : PadicComplexValuation k K) (m : ℕ), P.valuation_pow_degree_le_of_total_degree_le (s0 ^ m) = m * P.valuation_pow_degree_le_of_total_degree_le s0 := fun P m => by
    rw [← zpow_natCast, P.valuation_exponent_zpow_1]
  have hmem : ∀ m : ℕ, 8 ≤ m → m ≤ 9 → s0 ^ m ∈ galois_double_theta_translate ((36 : ℤ) • W) := fun m hm hm' =>
    (mem_divisor_space_iff_2 (pow_ne_zero _ hs0)).2 fun P => by
      rw [ord_pow, Finsupp.smul_apply, smul_eq_mul]
      by_cases hx1 : P.1 ξ ≤ 1
      · obtain ⟨h0, h1⟩ := (hloc P).1 hx1
        rw [h1]
        have : (m : ℤ) ≤ 9 := by exact_mod_cast hm'
        nlinarith [mul_nonneg (show (0 : ℤ) ≤ 9 - m by omega) h0]
      · obtain ⟨h0, h1⟩ := (hloc P).2 hx1
        rw [h1, h0]
        have : (8 : ℤ) ≤ m := by exact_mod_cast hm
        nlinarith
  have hme_109 : ∀ P, derivation_regular_at ((36 : ℤ) • W) (s0 ^ 9) P ∨ derivation_regular_at ((36 : ℤ) • W) (s0 ^ 8) P := fun P => by
    rw [regular_at_iff_order_eq (pow_ne_zero _ hs0), regular_at_iff_order_eq (pow_ne_zero _ hs0), ord_pow, ord_pow,
      Finsupp.smul_apply, smul_eq_mul]
    by_cases hx1 : P.1 ξ ≤ 1
    · left
      rw [((hloc P).1 hx1).2]
      push_cast
      ring
    · right
      obtain ⟨h0, h1⟩ := (hloc P).2 hx1
      rw [h1, h0]
      norm_num
  have hA : (((4 : ℕ) : ℤ) • W).degree = σ.eight_times_genus_sub_one := by
    have := hc0.nat_degree_eq
    rw [h.natDegree_eq] at this
    exact this.symm
  have exists_weighted_homogeneous_monic_relation : 2 * (prime_matrix_condition_of_siegel_geometry k K : ℤ) - 1 ≤ ((76 : ℤ) • W - (36 : ℤ) • W - (36 : ℤ) • W).degree := by
    have e : (76 : ℤ) • W - (36 : ℤ) • W - (36 : ℤ) • W = ((4 : ℕ) : ℤ) • W := by
      rw [← sub_smul, ← sub_smul]
      norm_num
    rw [e, hA, h.integral_basis_comparison, eight_times_genus_sub_one]
    have := σ.two_le
    omega
  have hw : σ.chart_coordinate ξ υ G N (σ.base 1) 0 ^ 19 ∈ galois_double_theta_translate ((76 : ℤ) • W) := by
    have := pow_mem_translated_space ((h.exists_chart_for_parameter_fiber (σ.base 1)).mem 0) 19
    rwa [smul_smul] at this
  obtain ⟨_, ⟨f, hf, rfl⟩, _, ⟨f', hf', rfl⟩, e⟩ := Submodule.mem_sup.1
    ((divisor_degree_estimate (hmem 9 (by norm_num) le_rfl) (hmem 8 le_rfl (by norm_num)) (pow_ne_zero _ hs0) (pow_ne_zero _ hs0)
      hme_109 exists_weighted_homogeneous_monic_relation).le hw)
  have hlo_139 : (76 : ℤ) • W - (36 : ℤ) • W = ((40 : ℕ) : ℤ) • W := by
    rw [← sub_smul]
    norm_num
  rw [hlo_139] at hf hf'
  refine ⟨f, hf, f', hf', ?_⟩
  rw [← e]
  simp only [LinearMap.mulLeft_apply]
  ring

end ValuativeRankOneBounds

end w_arith.scalar_extension_condition_1
