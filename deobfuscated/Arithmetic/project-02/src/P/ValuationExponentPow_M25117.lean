module
public import P.PolynomialDataOfCore_M03898
public import P.CoeffLeDegreeOfNonneg_M60464

@[expose] public section

noncomputable section

open has_bounded_polynomial_representation.V IntermediateFieldArithmetic Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1

variable {k K : Type} [Field k] [IsAlgClosed k] [Field K] [Algebra k K] [Mie_100 k K] {σ : ValuativeRankOneBounds} {ξ υ : K}
  {G : σ.Γ → k[X][Y]} {N : σ.FilteredRationalSection → k[X][Y]}

section Helpers

variable {x y : K} {H : k[X][Y]} {n : ℕ}

omit [IsAlgClosed k] [Mie_100 k K] in
private theorem bivariate_eval_term_congr (hH : aevalAeval x y H = 0) {w : ℕ} {u v : k[X][Y]} (h : H ∣ u - v) :
    bivariate_eval_term x y H n w u = bivariate_eval_term x y H n w v := by
  obtain ⟨c, hc⟩ := h
  have e := congrArg (aevalAeval x y) hc
  rw [map_sub, map_mul, hH, zero_mul, sub_eq_zero] at e
  rw [bivariate_eval_term, bivariate_eval_term, e]

omit [IsAlgClosed k] [Mie_100 k K] in
private theorem bivariate_eval_term_zero (u : k[X][Y]) : bivariate_eval_term x y H n 0 u = aevalAeval x y u := by
  simp [bivariate_eval_term]

omit [IsAlgClosed k] [Mie_100 k K] in
private theorem bivariate_eval_term_add (w : ℕ) (u v : k[X][Y]) :
    bivariate_eval_term x y H n w (u + v) = bivariate_eval_term x y H n w u + bivariate_eval_term x y H n w v := by
  simp [bivariate_eval_term, add_div]

omit [IsAlgClosed k] [Mie_100 k K] in
private theorem bivariate_eval_term_sum {α : Type} (s : Finset α) (w : ℕ) (u : α → k[X][Y]) :
    bivariate_eval_term x y H n w (∑ a ∈ s, u a) = ∑ a ∈ s, bivariate_eval_term x y H n w (u a) := by
  simp [bivariate_eval_term, map_sum, Finset.sum_div]

omit [IsAlgClosed k] [Mie_100 k K] in
private theorem valuation_exponent_pow (P : PadicComplexValuation k K) (f : K) (m : ℕ) : P.valuation_pow_degree_le_of_total_degree_le (f ^ m) = m * P.valuation_pow_degree_le_of_total_degree_le f := by
  rw [← zpow_natCast, P.valuation_exponent_zpow_1]

omit [IsAlgClosed k] [Mie_100 k K] in
private theorem neg_divisor_le_valuation {P : PadicComplexValuation k K} {D : Isr_100 k K} {f : K} (hf : f ≠ 0) (h : f ∈ galois_double_theta_translate D) :
    -D P ≤ P.valuation_pow_degree_le_of_total_degree_le f := by
  have h' : P.1 f ≤ WithZero.exp (D P) := h P
  rw [P.valuation_eq_exp_neg_valuation_exponent hf, WithZero.exp_le_exp] at h'
  omega

omit [IsAlgClosed k] [Mie_100 k K] in
private theorem regular_at_iff_order_eq_neg {P : PadicComplexValuation k K} {D : Isr_100 k K} {f : K} (hf : f ≠ 0) :
    derivation_regular_at D f P ↔ P.valuation_pow_degree_le_of_total_degree_le f = -D P := by
  rw [derivation_regular_at, P.valuation_eq_exp_neg_valuation_exponent hf]
  constructor
  · intro h
    have := WithZero.exp_injective h
    omega
  · intro h
    rw [h, neg_neg]

omit [IsAlgClosed k] [Mie_100 k K] in
private theorem ne_zero_of_regular_derivation {P : PadicComplexValuation k K} {D : Isr_100 k K} {f : K} (h : derivation_regular_at D f P) : f ≠ 0 := by
  rintro rfl
  rw [derivation_regular_at, map_zero] at h
  exact WithZero.exp_ne_zero h.symm

omit [IsAlgClosed k] [Mie_100 k K] in
private theorem valuation_ratio_multiplier_lt {P : PadicComplexValuation k K} {a b : K} (hb : b ≠ 0) (h : a ≠ 0 → P.valuation_pow_degree_le_of_total_degree_le b < P.valuation_pow_degree_le_of_total_degree_le a) : P.1 a < P.1 b := by
  rcases eq_or_ne a 0 with rfl | ha
  · rw [map_zero]
    exact zero_lt_iff.2 ((_root_.map_ne_zero _).2 hb)
  · rw [P.valuation_eq_exp_neg_valuation_exponent ha, P.valuation_eq_exp_neg_valuation_exponent hb, WithZero.exp_lt_exp]
    have := h ha
    omega

omit [IsAlgClosed k] [Mie_100 k K] in
private theorem valuation_aeval_map_le_one (P : PadicComplexValuation k K) {x : K} (hx : P.1 x ≤ 1) (q : k[X]) :
    P.1 (aeval x q) ≤ 1 := by
  induction q using Polynomial.induction_on with
  | C a => rw [aeval_C]; exact (P.valuation_exponent_nonneg _).1 (by rw [P.order_constant_eq_zero])
  | add p q hp hq => rw [map_add]; exact P.1.map_add_le hp hq
  | monomial j a h =>
    rw [pow_succ, ← mul_assoc, map_mul, aeval_X, map_mul]
    exact mul_le_one' h hx

omit [IsAlgClosed k] [Mie_100 k K] in
private theorem valuation_algebra_map_le_one_2 (P : PadicComplexValuation k K) (a : k) : P.1 (algebraMap k K a) ≤ 1 :=
  (P.valuation_exponent_nonneg _).1 (by rw [P.order_constant_eq_zero])

end Helpers

theorem PolynomialDegreeParameters.SectionDivisibilityRelations.polynomial_coefficient_relation {β : PolynomialDegreeParameters σ} {π : k[X]} {a : Fin β.r → k}
    (h : β.SectionDivisibilityRelations (G σ.subfield_degree_condition_holds_1) N π a) (hA : σ.PolynomialReconstructionConditions ξ υ G N) (hd : π.natDegree = β.d)
    (ha : Function.Injective a) : β.DistinctSpecializationData ξ (σ.section_value ξ υ G N) π a := by
  obtain ⟨h_loc_20923, hsep, hΔ⟩ := hA.polynomial_data_of_core.presentation_derivative_ne_zero
  have hne_106 : aevalAeval ξ υ (G σ.subfield_degree_condition_holds_1) = 0 := h_loc_20923.aeval_eq_zero
  have uniformizer_ne_zero_1 : 0 < π.natDegree := hd ▸ β.d_pos
  set n := σ.eight_times_genus_sub_one
  set t := aeval ξ π with ht
  set f := σ.section_value ξ υ G N
  set s0 := σ.s σ.subfield_degree_condition_holds_1 0
  set τ : Fin β.r → K := fun i => t - algebraMap k K (a i) with hτ
  have h_loc_22353 : Transcendental k t := (transcendental_aeval_and_finrank hsep.1 uniformizer_ne_zero_1).1
  have h_le_4907 : ∀ i, τ i ≠ 0 := fun i e => h_loc_22353 (by
    rw [hτ, sub_eq_zero] at e
    rw [e]
    exact isAlgebraic_algebraMap _)
  have h_loc_2874 : ∀ s, f s = bivariate_eval_term ξ υ (G σ.subfield_degree_condition_holds_1) n (σ.wt s) (N s) := fun s => rfl
  have h_le_1465 : σ.wt s0 = 4 := σ.weight_eq_four _ _
  have h_loc_15935 : σ.chart_coordinate ξ υ G N σ.subfield_degree_condition_holds_1 0 = f s0 := by
    rw [h_loc_2874, h_le_1465]
    rfl
  have h_ne_zero_587 : f s0 ≠ 0 := h_loc_15935 ▸ hA.polynomial_data_of_core.ne_zero σ.subfield_degree_condition_holds_1
  have e1 : (∏ i, τ i) * f s0 ^ β.m = f β.eta * aeval ξ (derivative π) := by
    have e := bivariate_eval_term_congr (n := n) (w := 4 * β.m) hne_106 h.eta
    have L : bivariate_eval_term ξ υ (G σ.subfield_degree_condition_holds_1) n (4 * β.m)
        ((∏ i, C (π - C (a i))) * N s0 ^ β.m) = (∏ i, τ i) * f s0 ^ β.m := by
      rw [show 4 * β.m = 0 + β.m * 4 by ring, bivariate_eval_term_mul, bivariate_eval_term_pow, bivariate_eval_term_zero, map_prod, h_loc_2874,
        h_le_1465]
      simp [hτ, ht]
    have R : bivariate_eval_term ξ υ (G σ.subfield_degree_condition_holds_1) n (4 * β.m)
        (N β.eta * (C (derivative π) * derivative (G σ.subfield_degree_condition_holds_1) ^ σ.eight_times_genus_sub_one)) =
        f β.eta * aeval ξ (derivative π) := by
      rw [← β.index_succ, bivariate_eval_term_mul, h_loc_2874]
      congr 1
      rw [bivariate_eval_term, map_mul, map_pow, aevalAeval_C, one_mul, mul_div_assoc, div_self (pow_ne_zero _ hΔ),
        mul_one]
    rw [← L, ← R]
    exact e
  have e2 : ∀ i e, τ i * f (β.bot i e) = f (β.top i e) * f β.eta ^ (e.val + 1) := by
    intro i e
    have e' := bivariate_eval_term_congr (n := n) (w := σ.wt (β.bot i e)) hne_106 (h.factor i e)
    have L : bivariate_eval_term ξ υ (G σ.subfield_degree_condition_holds_1) n (σ.wt (β.bot i e)) (C (π - C (a i)) * N (β.bot i e)) =
        τ i * f (β.bot i e) := by
      rw [← zero_add (σ.wt (β.bot i e)), bivariate_eval_term_mul, bivariate_eval_term_zero]
      simp [hτ, ht, h_loc_2874]
    have R : bivariate_eval_term ξ υ (G σ.subfield_degree_condition_holds_1) n (σ.wt (β.bot i e)) (N (β.top i e) * N β.eta ^ (e.val + 1)) =
        f (β.top i e) * f β.eta ^ (e.val + 1) := by
      rw [β.eq_zero_of_weight_gt_bound, bivariate_eval_term_mul, bivariate_eval_term_pow]
    rw [← L, ← R]
    exact e'
  have spe_100 : ∀ i, f s0 ^ β.M = τ i * f (β.fifth_inclusion i) +
      ∑ e, f (β.exceptional_index_injection i e) * (f (β.top i e) * f (β.bot i e)) := by
    intro i
    have e' := bivariate_eval_term_congr (n := n) (w := 4 * β.M) hne_106 (h.exists_integer_of_power_basis_exists_root i)
    have L : bivariate_eval_term ξ υ (G σ.subfield_degree_condition_holds_1) n (4 * β.M) (N s0 ^ β.M) = f s0 ^ β.M := by
      rw [show 4 * β.M = β.M * 4 by ring, bivariate_eval_term_pow, h_loc_2874, h_le_1465]
    have R : bivariate_eval_term ξ υ (G σ.subfield_degree_condition_holds_1) n (4 * β.M) (C (π - C (a i)) * N (β.fifth_inclusion i) +
        ∑ e, N (β.exceptional_index_injection i e) * (N (β.top i e) * N (β.bot i e))) =
        τ i * f (β.fifth_inclusion i) + ∑ e, f (β.exceptional_index_injection i e) * (f (β.top i e) * f (β.bot i e)) := by
      rw [bivariate_eval_term_add, bivariate_eval_term_sum]
      congr 1
      · rw [← β.pointwise_refl_eq i, ← zero_add (σ.wt (β.fifth_inclusion i)), bivariate_eval_term_mul, bivariate_eval_term_zero]
        simp [hτ, ht, h_loc_2874]
      · refine Finset.sum_congr rfl fun e _ => ?_
        rw [← β.index_bound_eq i e, ← mul_assoc, bivariate_eval_term_mul, bivariate_eval_term_mul, mul_assoc]
    rw [← L, ← R]
    exact e'
  have h_ne_zero_42 : (∏ i, τ i) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => h_le_4907 i
  have h_ne_zero_145 : (∏ i, τ i) * f s0 ^ β.m ≠ 0 := mul_ne_zero h_ne_zero_42 (pow_ne_zero _ h_ne_zero_587)
  rw [e1] at h_ne_zero_145
  have h_le_6318 : f β.eta ≠ 0 := left_ne_zero_of_mul h_ne_zero_145
  have h_ne_zero_316 : aeval ξ (derivative π) ≠ 0 := right_ne_zero_of_mul h_ne_zero_145
  have hdt : rat_func_derivation k ξ t = aeval ξ (derivative π) := by
    rw [ht, Derivation.map_aeval, rat_func_derivation_self_1 hsep, smul_eq_mul, mul_one]
  have polynomial_criterion_of_level_bounds : valuation_tuple_condition k t := (parameter_iff_derivation_ne_zero hsep).2 (hdt ▸ h_ne_zero_316)
  have h_loc_16126 : ∀ P, order_at_place k t P = relative_derivation_at k ξ P + P.valuation_pow_degree_le_of_total_degree_le (aeval ξ (derivative π)) := by
    intro P
    rw [← valuation_expansion_eq polynomial_criterion_of_level_bounds, relative_derivation_change hsep polynomial_criterion_of_level_bounds, Finsupp.add_apply, local_order_eq_valuation_exponent, hdt]
  have hei_109 : ∀ (P : PadicComplexValuation k K) s, f s ≠ 0 → -(σ.wt s * relative_derivation_at k ξ P) ≤ P.valuation_pow_degree_le_of_total_degree_le (f s) := by
    intro P s hs
    have := neg_divisor_le_valuation (P := P) hs (hA.mem s)
    simpa [Finsupp.smul_apply, smul_eq_mul] using this
  have h_loc_1628 : ∀ P : PadicComplexValuation k K, P.valuation_pow_degree_le_of_total_degree_le (∏ i, τ i) + β.m * P.valuation_pow_degree_le_of_total_degree_le (f s0) =
      P.valuation_pow_degree_le_of_total_degree_le (f β.eta) + P.valuation_pow_degree_le_of_total_degree_le (aeval ξ (derivative π)) := by
    intro P
    have := congrArg P.valuation_pow_degree_le_of_total_degree_le e1
    rwa [P.valuation_exponent_mul h_ne_zero_42 (pow_ne_zero _ h_ne_zero_587), P.valuation_exponent_mul h_le_6318 h_ne_zero_316, valuation_exponent_pow] at this
  have h_loc_2157 : ∀ P : PadicComplexValuation k K, P.1 ξ ≤ 1 → P.valuation_pow_degree_le_of_total_degree_le (f s0) = -(4 * relative_derivation_at k ξ P) := by
    intro P hP
    have hc := ((hA.exists_chart_for_parameter_fiber σ.subfield_degree_condition_holds_1).toAnalyticGroupCoordinatesAtOne.invariant_integral_iff_regular P).1
      (by rw [← ValuativeRankOneBounds.x_coord, hA.inherited_polynomial_eq]; exact hP)
    rw [h_loc_15935] at hc
    rw [(regular_at_iff_order_eq_neg h_ne_zero_587).1 hc]
    simp [Finsupp.smul_apply]
  have hinf : ∀ P : PadicComplexValuation k K, ¬P.1 ξ ≤ 1 → P.valuation_pow_degree_le_of_total_degree_le ξ = -1 ∧ P.valuation_pow_degree_le_of_total_degree_le t = -β.d := by
    intro P hP
    have h1 := hA.aeval_unramified_of_derivations_eq_zero P
    have h2 : P.valuation_pow_degree_le_of_total_degree_le ξ < 0 := lt_of_not_ge fun c => hP ((P.valuation_exponent_nonneg _).1 c)
    have hξ : P.valuation_pow_degree_le_of_total_degree_le ξ = -1 := by omega
    refine ⟨hξ, ?_⟩
    have e := congrArg (· P) (pole_divisor_aeval ξ uniformizer_ne_zero_1)
    simp only [negPart_def, Finsupp.sup_apply, Finsupp.neg_apply, Finsupp.zero_apply,
      Finsupp.smul_apply, smul_eq_mul, local_order_eq_valuation_exponent, hξ] at e
    rw [hd] at e
    have has_matrix_derivative_at_ratio : (0 : ℤ) < β.d := by exact_mod_cast β.d_pos
    rw [← ht, show max (- -1 : ℤ) 0 = 1 by norm_num, mul_one] at e
    omega
  have hreg : ∀ P : PadicComplexValuation k K, P.1 ξ ≤ 1 → P.1 t ≤ 1 := fun P hP => valuation_aeval_map_le_one P hP π
  have h_loc_1104 : ∀ (P : PadicComplexValuation k K) i, P.1 ξ ≤ 1 → P.1 (τ i) ≤ 1 := fun P i hP =>
    P.1.map_sub_le (hreg P hP) (valuation_algebra_map_le_one_2 P _)
  have h_loc_14561 : ∀ P : PadicComplexValuation k K, P.1 ξ ≤ 1 → 0 ≤ order_at_place k t P := fun P hP =>
    (P.valuation_exponent_nonneg _).2 (valuation_derivation_le_one P (hreg P hP))
  refine ⟨ha, polynomial_criterion_of_level_bounds, ?_, ?_, hinf⟩
  ·
    intro P hP h_loc_12494
    have hu : ∀ i, P.1 (τ i) = 1 := fun i => le_antisymm (h_loc_1104 P i hP) (not_lt.1 (h_loc_12494 i))
    have hpr : P.valuation_pow_degree_le_of_total_degree_le (∏ i, τ i) = 0 := by
      rw [PadicComplexValuation.valuation_pow_degree_le_of_total_degree_le, map_prod, Finset.prod_eq_one fun i _ => hu i]
      simp
    have h1 := h_loc_1628 P
    have h2 := h_loc_2157 P hP
    have h3 := hei_109 P β.eta h_le_6318
    have h4 := h_loc_16126 P
    have h5 := h_loc_14561 P hP
    have hw := β.index_succ
    have hw' : ((σ.wt β.eta : ℕ) : ℤ) + 1 = 4 * β.m := by exact_mod_cast hw
    rw [hpr, h2] at h1
    show order_at_place k t P = 0
    have key : order_at_place k t P = -(P.valuation_pow_degree_le_of_total_degree_le (f β.eta) + σ.wt β.eta * relative_derivation_at k ξ P) := by
      linear_combination h4 - h1 + (relative_derivation_at k ξ P) * hw'
    linarith
  ·
    intro P i hPi
    have h_lt_962 : P.1 (τ i) < 1 := hPi
    have hP : P.1 ξ ≤ 1 := by
      by_contra hP
      have h1 := (hinf P hP).2
      have hti : t = τ i + algebraMap k K (a i) := by simp [hτ]
      have h2 : P.1 t ≤ 1 := by
        rw [hti]
        exact P.1.map_add_le h_lt_962.le (valuation_algebra_map_le_one_2 P _)
      have := (P.valuation_exponent_nonneg t).2 h2
      have := β.d_pos
      omega
    have hu : ∀ j, j ≠ i → P.1 (τ j) = 1 := by
      intro j hj
      have hij : a i - a j ≠ 0 := sub_ne_zero.2 fun e => hj (ha e).symm
      have hji : τ j = algebraMap k K (a i - a j) + τ i := by
        simp only [hτ, map_sub]
        ring
      rw [hji, Valuation.map_add_eq_of_lt_left, P.2.2 _ hij]
      rw [P.2.2 _ hij]
      exact h_lt_962
    have hpr : P.valuation_pow_degree_le_of_total_degree_le (∏ j, τ j) = P.valuation_pow_degree_le_of_total_degree_le (τ i) := by
      unfold PadicComplexValuation.valuation_pow_degree_le_of_total_degree_le
      rw [map_prod, Finset.prod_eq_single i (fun j _ hj => hu j hj) (fun h => absurd (Finset.mem_univ i) h)]
    have h_le_1815 : 1 ≤ P.valuation_pow_degree_le_of_total_degree_le (τ i) := by
      have := (P.valuation_factor_pos_of_finite (h_le_4907 i)).2 h_lt_962
      omega
    have h0 := h_loc_2157 P hP
    have hg0 : f s0 ^ β.M ≠ 0 := pow_ne_zero _ h_ne_zero_587
    have h_loc_1450 : P.valuation_pow_degree_le_of_total_degree_le (f s0 ^ β.M) = -(4 * β.M * relative_derivation_at k ξ P) := by
      rw [valuation_exponent_pow, h0]
      ring
    obtain ⟨e, he0, he⟩ : ∃ e, f (β.exceptional_index_injection i e) * (f (β.top i e) * f (β.bot i e)) ≠ 0 ∧
        P.valuation_pow_degree_le_of_total_degree_le (f (β.exceptional_index_injection i e) * (f (β.top i e) * f (β.bot i e))) ≤ P.valuation_pow_degree_le_of_total_degree_le (f s0 ^ β.M) := by
      by_contra eva_108
      push Not at eva_108
      have hlt : P.1 (τ i * f (β.fifth_inclusion i) + ∑ e, f (β.exceptional_index_injection i e) * (f (β.top i e) * f (β.bot i e))) <
          P.1 (f s0 ^ β.M) := by
        refine Valuation.map_add_lt _ (valuation_ratio_multiplier_lt hg0 fun hc => ?_)
          (Valuation.map_sum_lt _ ((_root_.map_ne_zero _).2 hg0) fun e _ => valuation_ratio_multiplier_lt hg0 (eva_108 e))
        have hc' := right_ne_zero_of_mul hc
        rw [P.valuation_exponent_mul (h_le_4907 i) hc', h_loc_1450]
        have hl := hei_109 P (β.fifth_inclusion i) hc'
        have hw : ((σ.wt (β.fifth_inclusion i) : ℕ) : ℤ) = 4 * β.M := by exact_mod_cast β.pointwise_refl_eq i
        rw [hw] at hl
        linarith
      rw [← spe_100 i] at hlt
      exact lt_irrefl _ hlt
    have hc0 := left_ne_zero_of_mul he0
    have denominator_mul_height_le_prod := right_ne_zero_of_mul he0
    have exc_101 := left_ne_zero_of_mul denominator_mul_height_le_prod
    have analytic_polynomial_condition_of_special_linear := right_ne_zero_of_mul denominator_mul_height_le_prod
    rw [P.valuation_exponent_mul hc0 denominator_mul_height_le_prod, P.valuation_exponent_mul exc_101 analytic_polynomial_condition_of_special_linear, h_loc_1450] at he
    have lc := hei_109 P _ hc0
    have lt := hei_109 P _ exc_101
    have lb := hei_109 P _ analytic_polynomial_condition_of_special_linear
    have hW : ((σ.wt (β.exceptional_index_injection i e) : ℕ) : ℤ) + σ.wt (β.top i e) + σ.wt (β.bot i e) = 4 * β.M := by
      exact_mod_cast β.index_bound_eq i e
    have h_loc_7224 : (σ.wt (β.exceptional_index_injection i e) : ℤ) * relative_derivation_at k ξ P + σ.wt (β.top i e) * relative_derivation_at k ξ P +
        σ.wt (β.bot i e) * relative_derivation_at k ξ P = 4 * β.M * relative_derivation_at k ξ P := by
      rw [← hW]
      ring
    have h_loc_1908 : P.valuation_pow_degree_le_of_total_degree_le (f (β.top i e)) = -(σ.wt (β.top i e) * relative_derivation_at k ξ P) := by linarith
    have h_loc_12032 : P.valuation_pow_degree_le_of_total_degree_le (f (β.bot i e)) = -(σ.wt (β.bot i e) * relative_derivation_at k ξ P) := by linarith
    have hf2 := congrArg P.valuation_pow_degree_le_of_total_degree_le (e2 i e)
    rw [P.valuation_exponent_mul (h_le_4907 i) analytic_polynomial_condition_of_special_linear, P.valuation_exponent_mul exc_101 (pow_ne_zero _ h_le_6318), valuation_exponent_pow, h_loc_1908, h_loc_12032] at hf2
    push_cast at hf2
    have hwb : ((σ.wt (β.bot i e) : ℕ) : ℤ) = σ.wt (β.top i e) + (e.val + 1) * σ.wt β.eta := by
      exact_mod_cast β.eq_zero_of_weight_gt_bound i e
    have hfac : P.valuation_pow_degree_le_of_total_degree_le (τ i) = (e.val + 1) * (P.valuation_pow_degree_le_of_total_degree_le (f β.eta) + σ.wt β.eta * relative_derivation_at k ξ P) := by
      linear_combination hf2 + relative_derivation_at k ξ P * hwb
    have h1 := h_loc_1628 P
    rw [hpr, h0] at h1
    have h4 := h_loc_16126 P
    have hw' : ((σ.wt β.eta : ℕ) : ℤ) + 1 = 4 * β.m := by exact_mod_cast β.index_succ
    have key : order_at_place k t P = P.valuation_pow_degree_le_of_total_degree_le (τ i) - (P.valuation_pow_degree_le_of_total_degree_le (f β.eta) + σ.wt β.eta * relative_derivation_at k ξ P) := by
      linear_combination h4 - h1 + relative_derivation_at k ξ P * hw'
    have has_deriv_at_radial_eval : rat_func_derivation k P.u (τ i) = rat_func_derivation k P.u t := by simp [hτ]
    have h_ne_zero_629 : rat_func_derivation k P.u t ≠ 0 := (parameter_iff_derivation_ne_zero (padic_complex_valuation_bound P)).1 polynomial_criterion_of_level_bounds
    have hb := valuation_derivative_le P (h_le_4907 i)
    rw [has_deriv_at_radial_eval, P.valuation_eq_exp_neg_valuation_exponent h_ne_zero_629, WithZero.exp_le_exp] at hb
    have hq : P.valuation_pow_degree_le_of_total_degree_le (τ i) - 1 ≤ order_at_place k t P := by
      show _ ≤ P.valuation_pow_degree_le_of_total_degree_le (rat_func_derivation k P.u t)
      linarith
    have h_le_1058 : P.valuation_pow_degree_le_of_total_degree_le (f β.eta) + σ.wt β.eta * relative_derivation_at k ξ P = 1 := by
      have hle : P.valuation_pow_degree_le_of_total_degree_le (f β.eta) + σ.wt β.eta * relative_derivation_at k ξ P ≤ 1 := by linarith
      rcases le_or_gt (P.valuation_pow_degree_le_of_total_degree_le (f β.eta) + σ.wt β.eta * relative_derivation_at k ξ P) 0 with hn | hn
      · have : ((e.val : ℤ) + 1) * (P.valuation_pow_degree_le_of_total_degree_le (f β.eta) + σ.wt β.eta * relative_derivation_at k ξ P) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by positivity) hn
        linarith
      · omega
    refine ⟨e, ?_, ?_, h_le_6318, h_le_1058, ?_, ?_⟩
    · show P.valuation_pow_degree_le_of_total_degree_le (τ i) = _
      rw [hfac, h_le_1058, mul_one]
    · show order_at_place k t P = _
      rw [key, hfac, h_le_1058]
      ring
    · rw [regular_at_iff_order_eq_neg exc_101, h_loc_1908]
      simp [Finsupp.smul_apply]
    · rw [regular_at_iff_order_eq_neg analytic_polynomial_condition_of_special_linear, h_loc_12032]
      simp [Finsupp.smul_apply]

theorem PolynomialDegreeParameters.PolynomialIdentityWitness.polynomial_coefficient_relation {β : PolynomialDegreeParameters σ} {x : σ.ChartCoefficientIndex → k} {y : β.RootVariable → k}
    (h : PolynomialDegreeParameters.PolynomialIdentityWitness y x) (hA : ValuativeRankOneBounds.PolynomialValueReconstruction x ξ υ) :
    β.DistinctSpecializationData ξ (σ.section_value ξ υ (ValuativeRankOneBounds.exists_local_hypersurface_presentation x) (ValuativeRankOneBounds.section_polynomial x)) (PolynomialDegreeParameters.finite_family_polynomial y)
      (PolynomialDegreeParameters.fin_indexed_coefficient y) := by
  have exists_weighted_homogeneous_monic_relation : (∑ j : Fin β.d, monomial j.val (y (.coeff j))).degree < β.d := by
    simpa only [← C_mul_X_pow_eq_monomial] using degree_sum_fin_lt fun j : Fin β.d => y (.coeff j)
  refine h.identities.polynomial_coefficient_relation hA.toPolynomialReconstructionConditions ?_ fun i j hij => ?_
  · rw [PolynomialDegreeParameters.finite_family_polynomial, natDegree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), natDegree_X_pow]
  · by_contra eva_108
    have := h.inverse i j eva_108
    rw [hij, sub_self, zero_mul] at this
    exact zero_ne_one this

end w_arith.scalar_extension_condition_1
