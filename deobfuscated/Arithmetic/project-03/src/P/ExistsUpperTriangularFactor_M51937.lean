module
public import P.ExistsNearbyValueWithBoundedFinset_M08533
public import P.LocalFactorCongruence_M41472

@[expose] public section

noncomputable section

open has_bounded_polynomial_representation.V IntermediateFieldArithmetic Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1

variable {k K : Type} [Field k] [IsAlgClosed k] [Field K] [Algebra k K] [Mie_100 k K]
  {ξ s η : K} {π : k[X]} {r d m w : ℕ} {a : Fin r → k}

omit [IsAlgClosed k] [Mie_100 k K] in
private theorem valuation_aeval_le_pow_total_degree (P : PadicComplexValuation k K) (x : K) (q : k[X]) :
    P.1 (aeval x q) ≤ max 1 (P.1 x) ^ q.natDegree := by
  rw [aeval_eq_sum_range]
  refine Valuation.map_sum_le _ fun i hi => ?_
  rw [Algebra.smul_def, map_mul, map_pow]
  refine mul_le_of_le_one_of_le ((P.valuation_exponent_nonneg _).1 (by rw [P.order_constant_eq_zero])) ?_
  exact (pow_le_pow_left₀ zero_le (le_max_right _ _) i).trans
    (pow_le_pow_right₀ (le_max_left _ _) (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)))

omit [IsAlgClosed k] [Mie_100 k K] in
private theorem valuation_aeval_monic (P : PadicComplexValuation k K) {x : K} (hx : P.1 x = WithZero.exp 1) {q : k[X]}
    (hq : q.Monic) : P.1 (aeval x q) = WithZero.exp (q.natDegree : ℤ) := by
  have hlt : P.1 (aeval x (∑ i ∈ Finset.range q.natDegree, C (q.coeff i) * X ^ i)) <
      WithZero.exp (q.natDegree : ℤ) := by
    rw [map_sum]
    refine Valuation.map_sum_lt _ WithZero.exp_ne_zero fun i hi => ?_
    rw [map_mul, aeval_C, map_pow, aeval_X, map_mul, map_pow, hx, ← WithZero.exp_nsmul, nsmul_eq_mul,
      mul_one]
    refine (mul_le_of_le_one_left' ((P.valuation_exponent_nonneg _).1 (by rw [P.order_constant_eq_zero]))).trans_lt ?_
    exact WithZero.exp_lt_exp.2 (by have := Finset.mem_range.1 hi; omega)
  conv_lhs => rw [hq.as_sum]
  rw [map_add, Valuation.map_add_eq_of_lt_left] <;>
    rw [map_pow, aeval_X, map_pow, hx, ← WithZero.exp_nsmul, nsmul_eq_mul, mul_one]
  exact hlt

private theorem exists_regular_theta_translate {A : Isr_100 k K} (hA : 2 * (prime_matrix_condition_of_siegel_geometry k K : ℤ) ≤ A.degree) (Q : PadicComplexValuation k K) :
    ∃ f ∈ galois_double_theta_translate A, derivation_regular_at A f Q := by
  have h1 := riemann_roch_identity (D := A) (by omega)
  have h2 := riemann_roch_identity (D := A - field_range_le_of_ratios_generate Q) (by rw [map_sub, Finsupp.degree_single]; omega)
  rw [map_sub, Finsupp.degree_single] at h2
  have hlt : galois_double_theta_translate (A - field_range_le_of_ratios_generate Q) < galois_double_theta_translate A := Submodule.lt_of_le_of_finrank_lt_finrank
    (theta_translate_mono (sub_le_self _ (by simp))) (by change lie_residual_commutes _ < lie_residual_commutes _; omega)
  obtain ⟨f, hf, hf'⟩ := SetLike.exists_of_lt hlt
  exact ⟨f, hf, valuation_eq_exp_divisor hf hf'⟩

omit [IsAlgClosed k] [Mie_100 k K] in
private theorem neg_part_apply (D : Isr_100 k K) (P : PadicComplexValuation k K) : D⁻ P = max (-D P) 0 := by
  rw [negPart_def, Finsupp.sup_apply, Finsupp.neg_apply, Finsupp.zero_apply]

omit [IsAlgClosed k] [Mie_100 k K] in
private theorem positive_part_apply (D : Isr_100 k K) (P : PadicComplexValuation k K) : D⁺ P = max (D P) 0 := by
  rw [posPart_def, Finsupp.sup_apply, Finsupp.zero_apply]

omit [IsAlgClosed k] [Mie_100 k K] in
private theorem valuation_subring_lt_one_iff (P : PadicComplexValuation k K) {f : K} (hf : f ≠ 0) : P.1 f < 1 ↔ 0 < P.valuation_pow_degree_le_of_total_degree_le f := by
  rw [P.valuation_eq_exp_neg_valuation_exponent hf, ← WithZero.exp_zero, WithZero.exp_lt_exp, neg_lt_zero]

theorem MinimalPolynomialConditions.exists_upper_triangular_factor (h : MinimalPolynomialConditions ξ s π d a) (hlt_103 : η ≠ 0) (hη : η ∈ power_span_1 k ξ w) (i : Fin r)
    (h_loc_11950 : ∀ P : PadicComplexValuation k K, P.1 (aeval ξ π - algebraMap k K (a i)) < 1 → P.valuation_pow_degree_le_of_total_degree_le η + w * relative_derivation_at k ξ P = 1) {e v : ℕ}
    (wed_100 : 4 * d + 2 ≤ v) {Q : PadicComplexValuation k K} (hQ : Q.valuation_pow_degree_le_of_total_degree_le (aeval ξ π - algebraMap k K (a i)) = e) (he : 0 < e) :
    ∃ T ∈ power_span_1 k ξ v, ∃ D ∈ power_span_1 k ξ (v + e * w), (aeval ξ π - algebraMap k K (a i)) * D = T * η ^ e ∧
      derivation_regular_at ((v : ℤ) • relative_derivation_at k ξ) T Q := by
  obtain ⟨h_le_4907, exists_weighted_homogeneous_monic_relation, -, -, -⟩ := h.exists_nearby_value_with_bounded_finset (a i)
  set τ := aeval ξ π - algebraMap k K (a i) with hτ
  have hW := (derivation_dimension_eq (k := k) h.valuation_growth_of_transcendental).1
  have hg := h.curve_polynomial_of_transcendental
  let E : Isr_100 k K := (exists_monic_division_degree_bound k τ).mapRange (fun z => max (z - e) 0) (by simp)
  have hE : ∀ P, E P = max (P.valuation_pow_degree_le_of_total_degree_le τ - e) 0 := fun P => by simp [E, local_order_eq_valuation_exponent]
  have h_loc_1940 : 0 ≤ E := Finsupp.le_def.2 fun P => by simp [hE]
  have hc : (((8 * prime_matrix_condition_of_siegel_geometry k K - 8) * d : ℕ) : ℤ) = (8 * (prime_matrix_condition_of_siegel_geometry k K : ℤ) - 8) * d := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega)]; push_cast; ring
  have h_le_4664 : E.degree ≤ (8 * (prime_matrix_condition_of_siegel_geometry k K : ℤ) - 8) * d := by
    rw [← hc, ← exists_weighted_homogeneous_monic_relation]
    have := has_bounded_polynomial_representation.V.ValuationExtension_1.degree_nonneg_of_effective (D := (exists_monic_division_degree_bound k τ)⁺ - E) (Finsupp.le_def.2 fun P => by
      rw [Finsupp.coe_zero, Pi.zero_apply, Finsupp.sub_apply, positive_part_apply, hE, local_order_eq_valuation_exponent]
      exact sub_nonneg.2 (max_le_max (by omega) le_rfl))
    rw [map_sub] at this
    omega
  have hv' : (4 * d + 2 : ℤ) ≤ v := by exact_mod_cast wed_100
  have height_bound_prod := mul_le_mul_of_nonneg_right hv' (show (0 : ℤ) ≤ 2 * prime_matrix_condition_of_siegel_geometry k K - 2 by omega)
  obtain ⟨T, hT, h_mem_229⟩ := exists_regular_theta_translate (A := (v : ℤ) • relative_derivation_at k ξ - E) (by
    rw [map_sub, map_zsmul, hW, smul_eq_mul]
    nlinarith) Q
  have h_le_784 : E Q = 0 := by rw [hE, hQ]; simp
  have adj_101 : T ≠ 0 := h_mem_229.local_factor_congruence
  have hD0 : T * η ^ e / τ ≠ 0 := div_ne_zero (mul_ne_zero adj_101 (pow_ne_zero _ hlt_103)) h_le_4907
  refine ⟨T, theta_translate_mono (sub_le_self _ h_loc_1940) hT, T * η ^ e / τ, ?_, by field_simp, ?_⟩
  · have complex_coordinates := (mem_divisor_space_iff_2 hlt_103).1 hη
    have hT' := (mem_divisor_space_iff_2 adj_101).1 hT
    refine (mem_divisor_space_iff_2 hD0).2 fun P => ?_
    have h_loc_5402 : P.valuation_pow_degree_le_of_total_degree_le (T * η ^ e / τ) + P.valuation_pow_degree_le_of_total_degree_le τ = P.valuation_pow_degree_le_of_total_degree_le T + e * P.valuation_pow_degree_le_of_total_degree_le η := by
      rw [← P.valuation_exponent_mul hD0 h_le_4907, div_mul_cancel₀ _ h_le_4907, P.valuation_exponent_mul adj_101 (pow_ne_zero _ hlt_103), ← zpow_natCast,
        P.valuation_exponent_zpow_1]
    have a1 := hT' P
    have a2 := complex_coordinates P
    have a3 := hE P
    simp only [Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul] at a1 a2 ⊢
    push_cast
    by_cases hz : P.1 τ < 1
    · have h1 := h_loc_11950 P hz
      have h2 := congrArg ((e : ℤ) * ·) h1
      have h3 : P.valuation_pow_degree_le_of_total_degree_le τ - e ≤ E P := by rw [a3]; exact le_max_left _ _
      linarith
    · have h1 : P.valuation_pow_degree_le_of_total_degree_le τ ≤ 0 := not_lt.1 fun c => hz ((valuation_subring_lt_one_iff P h_le_4907).2 c)
      have h2 : 0 ≤ (e : ℤ) * (P.valuation_pow_degree_le_of_total_degree_le η + w * relative_derivation_at k ξ P) := mul_nonneg (by positivity) (by linarith)
      have h3 : 0 ≤ E P := by rw [a3]; exact le_max_right _ _
      linarith
  · unfold derivation_regular_at at h_mem_229 ⊢
    rw [h_mem_229, Finsupp.sub_apply, h_le_784, sub_zero]

theorem MinimalPolynomialConditions.exists_resultant_bezout_coeffs (h : MinimalPolynomialConditions ξ s π d a) (hlt_103 : η ≠ 0) (i : Fin r)
    (h_loc_11950 : ∀ P : PadicComplexValuation k K, P.1 (aeval ξ π - algebraMap k K (a i)) < 1 → P.valuation_pow_degree_le_of_total_degree_le η + w * relative_derivation_at k ξ P = 1) {c M : ℕ}
    (hc : c = (8 * prime_matrix_condition_of_siegel_geometry k K - 8) * d) {v b : Fin c → ℕ} {T D : Fin c → K} (hT : ∀ e, T e ∈ power_span_1 k ξ (v e))
    (hD : ∀ e, D e ∈ power_span_1 k ξ (v e + (e.val + 1) * w))
    (hfac : ∀ e, (aeval ξ π - algebraMap k K (a i)) * D e = T e * η ^ (e.val + 1))
    (hex : ∀ (e : Fin c) (Q : PadicComplexValuation k K), Q.valuation_pow_degree_le_of_total_degree_le (aeval ξ π - algebraMap k K (a i)) = e.val + 1 →
      derivation_regular_at ((v e : ℤ) • relative_derivation_at k ξ) (T e) Q)
    (hb : ∀ e, 4 * d + 4 ≤ b e) (hM : ∀ e, b e + v e + (v e + (e.val + 1) * w) = 4 * M) :
    ∃ α ∈ power_span_1 k ξ (4 * M), ∃ β : Fin c → K, (∀ e, β e ∈ power_span_1 k ξ (b e)) ∧
      s ^ M = (aeval ξ π - algebraMap k K (a i)) * α + ∑ e, β e * (T e * D e) := by
  classical
  obtain ⟨h_le_4907, exists_weighted_homogeneous_monic_relation, hle, hfin, -⟩ := h.exists_nearby_value_with_bounded_finset (a i)
  set τ := aeval ξ π - algebraMap k K (a i) with hτ
  set W := relative_derivation_at k ξ with h_loc_14994
  have hW := (derivation_dimension_eq (k := k) h.valuation_growth_of_transcendental).1
  have hg := h.curve_polynomial_of_transcendental
  have hs0 := h.ne_zero
  have hq : (π - C (a i)).Monic := h.monic.sub_of_left (degree_C_le.trans_lt (by
    rw [degree_eq_natDegree h.monic.ne_zero, h.natDegree_eq]; exact_mod_cast h.pos))
  have h_loc_14150 : aeval ξ (π - C (a i)) = τ := by rw [map_sub, aeval_C]
  have h_loc_3709 : (π - C (a i)).natDegree = d := by rw [natDegree_sub_C, h.natDegree_eq]
  have h_loc_23654 : ∀ P : PadicComplexValuation k K, P.valuation_pow_degree_le_of_total_degree_le ξ = -1 → P.valuation_pow_degree_le_of_total_degree_le τ = -d := fun P hP => by
    have h_ne_zero_246 : ξ ≠ 0 := by rintro rfl; simp [PadicComplexValuation.valuation_pow_degree_le_of_total_degree_le] at hP
    have := valuation_aeval_monic P (x := ξ) (by rw [P.valuation_eq_exp_neg_valuation_exponent h_ne_zero_246, hP, neg_neg]) hq
    rw [h_loc_14150, h_loc_3709] at this
    exact order_eq_neg_exponent this
  have hreg : ∀ P : PadicComplexValuation k K, 0 ≤ P.valuation_pow_degree_le_of_total_degree_le ξ → 0 ≤ P.valuation_pow_degree_le_of_total_degree_le τ := fun P hP => by
    have := valuation_aeval_le_pow_total_degree P ξ (π - C (a i))
    rw [h_loc_14150, max_eq_left ((P.valuation_exponent_nonneg _).1 hP), one_pow] at this
    exact (P.valuation_exponent_nonneg _).2 this
  have hsP : ∀ P : PadicComplexValuation k K, P.valuation_pow_degree_le_of_total_degree_le s + 4 * W P = max (-P.valuation_pow_degree_le_of_total_degree_le ξ) 0 := fun P => by
    have := congrArg (fun D : Isr_100 k K => D P) h.negative_part_eq_add_four_smul
    simp only [neg_part_apply, Finsupp.add_apply, Finsupp.smul_apply, local_order_eq_valuation_exponent, smul_eq_mul] at this
    rw [this]; push_cast; ring
  have h_loc_3104 : ∀ n : ℕ, s ^ n ∈ galois_double_theta_translate (((4 * n : ℕ) : ℤ) • W) := fun n =>
    (mem_divisor_space_iff_2 (pow_ne_zero _ hs0)).2 fun P => by
      rw [← zpow_natCast, P.valuation_exponent_zpow_1, Finsupp.smul_apply, smul_eq_mul]
      have h1 : -(4 * W P) ≤ P.valuation_pow_degree_le_of_total_degree_le s := by have := hsP P; have := le_max_right (-P.valuation_pow_degree_le_of_total_degree_le ξ) 0; linarith
      have := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg n : (0 : ℤ) ≤ n)
      push_cast; linarith
  set U := τ * s ^ d with h_arg_1752
  have h_loc_10578 : U ≠ 0 := mul_ne_zero h_le_4907 (pow_ne_zero _ hs0)
  have h_le_5373 : ∀ P : PadicComplexValuation k K, 0 ≤ P.valuation_pow_degree_le_of_total_degree_le U + 4 * d * W P ∧ (P.valuation_pow_degree_le_of_total_degree_le τ ≤ 0 → P.valuation_pow_degree_le_of_total_degree_le U + 4 * d * W P = 0) := by
    intro P
    have e1 : P.valuation_pow_degree_le_of_total_degree_le U = P.valuation_pow_degree_le_of_total_degree_le τ + d * P.valuation_pow_degree_le_of_total_degree_le s := by
      rw [h_arg_1752, P.valuation_exponent_mul h_le_4907 (pow_ne_zero _ hs0), ← zpow_natCast, P.valuation_exponent_zpow_1]
    have e2 := hsP P
    rcases (h.aeval_unramified_of_derivations_eq_zero P).eq_or_lt with h1 | h1
    · have spe_100 := h_loc_23654 P h1.symm
      have finite_prime_condition_of_max_valuation_diff : P.valuation_pow_degree_le_of_total_degree_le s + 4 * W P = 1 := by rw [e2, ← h1]; norm_num
      have integral_polynomial_hypothesis_of_aux_conditions : P.valuation_pow_degree_le_of_total_degree_le U + 4 * d * W P = 0 := by linear_combination e1 + spe_100 + (d : ℤ) * finite_prime_condition_of_max_valuation_diff
      exact ⟨integral_polynomial_hypothesis_of_aux_conditions.ge, fun _ => integral_polynomial_hypothesis_of_aux_conditions⟩
    · have spe_100 := hreg P (by omega)
      have finite_prime_condition_of_max_valuation_diff : P.valuation_pow_degree_le_of_total_degree_le s + 4 * W P = 0 := by rw [e2]; exact max_eq_right (by omega)
      have integral_polynomial_hypothesis_of_aux_conditions : P.valuation_pow_degree_le_of_total_degree_le U + 4 * d * W P = P.valuation_pow_degree_le_of_total_degree_le τ := by linear_combination e1 + (d : ℤ) * finite_prime_condition_of_max_valuation_diff
      exact ⟨by rw [integral_polynomial_hypothesis_of_aux_conditions]; exact spe_100, fun h' => by rw [integral_polynomial_hypothesis_of_aux_conditions]; omega⟩
  have h_mem_1572 : U ∈ galois_double_theta_translate (((4 * d : ℕ) : ℤ) • W) := (mem_divisor_space_iff_2 h_loc_10578).2 fun P => by
    rw [Finsupp.smul_apply, smul_eq_mul]; push_cast; linarith [(h_le_5373 P).1]
  let J : Fin c → ℤ := fun e => b e - 4 * d - 2
  let elliptic_quotient_parameter : ℤ := 4 * M - 4 * d - 2
  have blo_104 : ∀ e, ((v e : ℕ) : ℤ) • W + ((v e + (e.val + 1) * w : ℕ) : ℤ) • W + J e • W = elliptic_quotient_parameter • W := by
    intro e
    rw [← add_smul, ← add_smul]
    congr 1
    have := congrArg (Nat.cast : ℕ → ℤ) (hM e)
    push_cast at this ⊢
    simp only [J, elliptic_quotient_parameter]
    linarith
  let φ : ((e : Fin c) → galois_double_theta_translate (J e • W)) →ₗ[k] K :=
    ∑ e, (LinearMap.mulLeft k (T e * D e)).comp ((galois_double_theta_translate (J e • W)).subtype.comp (LinearMap.proj e))
  have hφ : ∀ u, φ u = ∑ e, T e * D e * u e := fun u => by simp [φ, mul_assoc]
  have h_le_4513 : LinearMap.range φ ≤ galois_double_theta_translate (elliptic_quotient_parameter • W) := by
    rintro _ ⟨u, rfl⟩
    rw [hφ]
    exact Submodule.sum_mem _ fun e _ => blo_104 e ▸ mul_mem_divisor_space_add (mul_mem_divisor_space_add (hT e) (hD e)) (u e).2
  have hS : {P : PadicComplexValuation k K | P.1 τ < 1}.Finite := Set.finite_coe_iff.1 hfin
  have hnot : ∀ Q ∈ hS.toFinset, ¬LinearMap.range φ ≤ galois_double_theta_translate (elliptic_quotient_parameter • W - field_range_le_of_ratios_generate Q) := by
    intro Q hQ hle'
    rw [Set.Finite.mem_toFinset] at hQ
    have hn := (valuation_subring_lt_one_iff Q h_le_4907).1 hQ
    have hnc : Q.valuation_pow_degree_le_of_total_degree_le τ ≤ c := by rw [hc]; exact hle Q
    let e0 : Fin c := ⟨(Q.valuation_pow_degree_le_of_total_degree_le τ - 1).toNat, by omega⟩
    have he0 : Q.valuation_pow_degree_le_of_total_degree_le τ = e0.val + 1 := by simp only [e0]; omega
    have h_mem_229 := hex e0 Q he0
    have adj_101 := h_mem_229.local_factor_congruence
    have hD0 : D e0 ≠ 0 := fun h0 => by
      have := hfac e0
      rw [h0, mul_zero] at this
      exact mul_ne_zero adj_101 (pow_ne_zero _ hlt_103) this.symm
    have h_loc_16574 : derivation_regular_at (((v e0 + (e0.val + 1) * w : ℕ) : ℤ) • W) (D e0) Q := (regular_at_iff_order_eq hD0).2 (by
      have e1 := congrArg Q.valuation_pow_degree_le_of_total_degree_le (hfac e0)
      rw [Q.valuation_exponent_mul h_le_4907 hD0, Q.valuation_exponent_mul adj_101 (pow_ne_zero _ hlt_103), ← zpow_natCast, Q.valuation_exponent_zpow_1] at e1
      have e2 := (regular_at_iff_order_eq adj_101).1 h_mem_229
      have spe_100 := h_loc_11950 Q hQ
      simp only [Finsupp.smul_apply, smul_eq_mul] at e2 ⊢
      push_cast at e1 ⊢
      linear_combination e1 - he0 + e2 + ((e0.val : ℤ) + 1) * spe_100)
    have hJ2 : 2 ≤ J e0 := by simp only [J]; have := hb e0; omega
    obtain ⟨u0, hu0, h_arg_10405⟩ := exists_regular_theta_translate (A := J e0 • W) (by
      rw [map_zsmul, hW, smul_eq_mul]
      nlinarith) Q
    have hx : T e0 * D e0 * u0 ∈ LinearMap.range φ :=
      ⟨Pi.single e0 ⟨u0, hu0⟩, by
        rw [hφ, Finset.sum_eq_single e0 (fun e _ he => by simp [Pi.single_eq_of_ne he]) (by simp),
          Pi.single_eq_same]⟩
    have hxQ := (h_mem_229.mul h_loc_16574).mul h_arg_10405
    rw [blo_104 e0] at hxQ
    exact not_mem_of_exact_valuation hxQ (hle' hx)
  obtain ⟨V, hV, h_loc_23770⟩ := exists_simultaneous_exact_valuations h_le_4513 hS.toFinset hnot
  obtain ⟨P₀, hP₀⟩ : ∃ P : PadicComplexValuation k K, P.1 τ < 1 := by
    by_contra hno
    simp only [not_exists, not_lt] at hno
    have h0 : (exists_monic_division_degree_bound k τ)⁺ = 0 := Finsupp.ext fun P => by
      rw [positive_part_apply, Finsupp.zero_apply, local_order_eq_valuation_exponent]
      exact max_eq_right (not_lt.1 fun c => (not_lt.2 (hno P)) ((valuation_subring_lt_one_iff P h_le_4907).2 c))
    rw [h0, map_zero] at exists_weighted_homogeneous_monic_relation
    exact (Nat.cast_ne_zero.2 (Nat.mul_pos (by omega) h.pos).ne') exists_weighted_homogeneous_monic_relation.symm
  have hV0 : V ≠ 0 := derivation_regular_at.local_factor_congruence (A := elliptic_quotient_parameter • W) (P := P₀)
    (h_loc_23770 P₀ (by rw [Set.Finite.mem_toFinset]; exact hP₀))
  have hme_109 : ∀ P, derivation_regular_at (((4 * d : ℕ) : ℤ) • W) U P ∨ derivation_regular_at (elliptic_quotient_parameter • W) V P := fun P => by
    by_cases hz : P.1 τ < 1
    · exact .inr (h_loc_23770 P (by rw [Set.Finite.mem_toFinset]; exact hz))
    · refine .inl ((regular_at_iff_order_eq h_loc_10578).2 ?_)
      have := (h_le_5373 P).2 (not_lt.1 fun c => hz ((valuation_subring_lt_one_iff P h_le_4907).2 c))
      rw [Finsupp.smul_apply, smul_eq_mul]; push_cast; linarith
  have hsup := divisor_degree_estimate (D := ((4 * M : ℕ) : ℤ) • W) h_mem_1572 (h_le_4513 hV) h_loc_10578 hV0 hme_109 (by
    rw [← sub_smul, ← sub_smul, map_zsmul, hW, smul_eq_mul]
    have : ((4 * M : ℕ) : ℤ) - ((4 * d : ℕ) : ℤ) - elliptic_quotient_parameter = 2 := by simp only [elliptic_quotient_parameter]; push_cast; ring
    rw [this]; omega)
  have h_mem_1607 : s ^ M ∈ galois_double_theta_translate (((4 * M : ℕ) : ℤ) • W) := h_loc_3104 M
  rw [hsup] at h_mem_1607
  obtain ⟨y, ⟨al, dependent_of_height_axioms, rfl⟩, z, ⟨be, hbe, rfl⟩, hyz⟩ := Submodule.mem_sup.1 h_mem_1607
  obtain ⟨u, rfl⟩ := hV
  refine ⟨s ^ d * al, ?_, fun e => u e * be, fun e => ?_, ?_⟩
  · have := mul_mem_divisor_space_add (h_loc_3104 d) dependent_of_height_axioms
    rwa [add_sub_cancel] at this
  · have := mul_mem_divisor_space_add (u e).2 hbe
    refine theta_translate_mono (le_of_eq ?_) this
    rw [← sub_smul, ← add_smul]
    congr 1
    simp only [J, elliptic_quotient_parameter]; push_cast; ring
  · rw [← hyz, LinearMap.mulLeft_apply, LinearMap.mulLeft_apply, hφ, Finset.sum_mul, h_arg_1752, mul_assoc]
    congr 1
    exact Finset.sum_congr rfl fun e _ => by ring

end w_arith.scalar_extension_condition_1
