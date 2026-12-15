module
public import P.FixedPointOfProjectiveOrder_M49675

@[expose] public section

open Polynomial Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace com_125.polynomial_map_family_condition
open Ari_102 Ari_102.PrimeLocalAnalysis

variable {p : ℕ} [Fact p.Prime]

def projective_subset_weight (N : Finset (OnePoint (ZMod p))) (ω : OnePoint (ZMod p) → ℝ≥0) : ℝ :=
  ∑ v ∈ N, (2 * min (ω v : ℝ) 1 - ω v) - 2

theorem polynomial_pair_index_one_X : polynomial_pair_index (1 : (ZMod p)[X]) X = 1 := by
  simp [polynomial_pair_index]

theorem order_one_x (v : OnePoint (ZMod p)) : finite_place_order v 1 (projective_polynomial_combination v (1 : (ZMod p)[X]) X) = 1 := by
  induction v using OnePoint.rec with
  | infty => simp
  | coe c => simp [rootMultiplicity_X_sub_C_self]

theorem weighted_order_frobenius_identity (a : OnePoint (ZMod p) → ℕ) (N : Finset (OnePoint (ZMod p))) (e : ℕ) :
    weighted_order_sum a N (1 ^ p ^ e) (X ^ p ^ e) = ∑ v ∈ N, min (a v : ℤ) (2 * p ^ e - a v) - 2 * p ^ e := by
  have hc : IsCoprime (1 : (ZMod p)[X]) X := isCoprime_one_left
  have hD : polynomial_pair_index (1 : (ZMod p)[X]) X ≠ 0 := by rw [polynomial_pair_index_one_X]; exact one_ne_zero
  have exists_weighted_homogeneous_monic_relation : polynomial_pair_index ((1 : (ZMod p)[X]) ^ p ^ e) (X ^ p ^ e) = p ^ e := by
    rw [PolynomialEvaluation_2.polynomial_pair_index_pow, polynomial_pair_index_one_X, mul_one]
  have hl : ∀ v : OnePoint (ZMod p), projective_polynomial_combination v ((1 : (ZMod p)[X]) ^ p ^ e) (X ^ p ^ e) ≠ 0 := by
    intro v h0
    have := PolynomialEvaluation_2.pair_index_zero_of_combination_zero (hc.pow (m := p ^ e) (n := p ^ e)) h0
    rw [exists_weighted_homogeneous_monic_relation] at this
    exact pow_ne_zero e (Fact.out : p.Prime).ne_zero this
  have h_loc_11950 : ∀ v : OnePoint (ZMod p),
      finite_place_order v (p ^ e) (projective_polynomial_combination v ((1 : (ZMod p)[X]) ^ p ^ e) (X ^ p ^ e)) = p ^ e := by
    intro v
    have h := PolynomialEvaluation_2.finite_place_order_frobenius hc hD e v
    rw [exists_weighted_homogeneous_monic_relation, polynomial_pair_index_one_X, order_one_x, mul_one] at h
    exact h
  simp only [weighted_order_sum, weighted_order_difference, id]
  rw [Finset.sum_congr rfl fun v _ => PolynomialEvaluation_2.projective_combination_degree_bound (a v) v v (hl v)]
  rw [exists_weighted_homogeneous_monic_relation]
  simp only [h_loc_11950]
  push_cast
  ring

theorem min_reflection_eq (w : ℝ) : min w (2 - w) = 2 * min w 1 - w := by
  rcases le_total w 1 with h | h
  · rw [min_eq_left (by linarith), min_eq_left h]; ring
  · rw [min_eq_right (by linarith), min_eq_right h]; ring

variable (N : Finset (OnePoint (ZMod p))) (ω : OnePoint (ZMod p) → ℝ≥0)

theorem tendsto_normalized_weighted_order :
    Tendsto (fun e => (weighted_order_sum (wt p ω e) N (expand _ (p ^ e) 1) (expand _ (p ^ e) X) : ℝ) / p ^ e) atTop
      (𝓝 (projective_subset_weight N ω)) := by
  have h_loc_24996 : (fun e => (weighted_order_sum (wt p ω e) N (expand _ (p ^ e) 1) (expand _ (p ^ e) X) : ℝ) / p ^ e) =
      fun e => ∑ v ∈ N, min ((wt p ω e v : ℝ) / p ^ e) (2 - (wt p ω e v : ℝ) / p ^ e) - 2 := by
    funext e
    have hq : (0 : ℝ) < (p : ℝ) ^ e := PrimePolynomials.prime_pow_pos e
    rw [map_one, expand_X, ← one_pow (p ^ e), weighted_order_frobenius_identity]
    push_cast
    rw [sub_div, Finset.sum_div, mul_div_cancel_right₀ _ hq.ne']
    congr 1
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← min_div_div_right hq.le, sub_div, mul_div_cancel_right₀ _ hq.ne']
  rw [h_loc_24996]
  have h : Tendsto (fun e => ∑ v ∈ N, min ((wt p ω e v : ℝ) / p ^ e) (2 - (wt p ω e v : ℝ) / p ^ e) - 2) atTop
      (𝓝 (∑ v ∈ N, min (ω v : ℝ) (2 - ω v) - 2)) :=
    (tendsto_finsetSum _ fun v _ =>
      (PrimePolynomials.tendsto_normalized_weight ω v).min (tendsto_const_nhds.sub (PrimePolynomials.tendsto_normalized_weight ω v))).sub_const 2
  simpa only [projective_subset_weight, min_reflection_eq] using h

theorem projective_weight_eq_and_map_id (h : 0 < projective_subset_weight N ω) : (projective_weight_sum_2 N ω : ℝ) = projective_subset_weight N ω ∧ weighted_point_map N ω = id := by
  obtain ⟨h1, h2⟩ := projective_weight_sum_eq_limit N ω (isCoprime_one_left : IsCoprime (1 : (ZMod p)[X]) X) h
    (tendsto_normalized_weighted_order N ω)
  refine ⟨h1, ?_⟩
  rw [h2]
  simpa using (PolynomialEvaluation_2.rational_map_frobenius_eq_id (p := p) 0)

theorem positive_weight_le_sum : max (projective_subset_weight N ω) 0 ≤ projective_weight_sum_2 N ω := by
  by_cases h : 0 < projective_subset_weight N ω
  · rw [max_eq_left h.le]
    exact (projective_weight_eq_and_map_id N ω h).1.symm.le
  · exact max_le (le_trans (not_lt.1 h) (NNReal.coe_nonneg _)) (NNReal.coe_nonneg _)

open Classical in
theorem weight_eq_fixed_sub_moved (h : 0 < projective_weight_sum_2 N ω) :
    (projective_weight_sum_2 N ω : ℝ) ≤ ∑ v ∈ N with weighted_point_map N ω v = v, (ω v : ℝ) - ∑ v ∈ N with weighted_point_map N ω v ≠ v, (ω v : ℝ) := by
  obtain ⟨F, G, hFG⟩ := PrimePolynomials.exists_local_reconstruction_polynomials ω N
  obtain ⟨hlim, exi_115⟩ := tendsto_normalized_polynomial_count N ω F G hFG
  have hR : Tendsto (fun e => ∑ v ∈ N with weighted_point_map N ω v = v, (wt p ω e v : ℝ) / p ^ e -
      ∑ v ∈ N with weighted_point_map N ω v ≠ v, (wt p ω e v : ℝ) / p ^ e) atTop
      (𝓝 (∑ v ∈ N with weighted_point_map N ω v = v, (ω v : ℝ) - ∑ v ∈ N with weighted_point_map N ω v ≠ v, (ω v : ℝ))) :=
    (tendsto_finsetSum _ fun v _ => PrimePolynomials.tendsto_normalized_weight ω v).sub
      (tendsto_finsetSum _ fun v _ => PrimePolynomials.tendsto_normalized_weight ω v)
  refine le_of_tendsto_of_tendsto hlim hR ?_
  filter_upwards [exi_115 h] with e he
  have hq : (0 : ℝ) < (p : ℝ) ^ e := PrimePolynomials.prime_pow_pos e
  have hle := weighted_order_fixed_point_bound (wt p ω e) N (hFG e).1
  rw [he] at hle
  have int_109 : weighted_order_sum (wt p ω e) N (F e) (G e) ≤
      ∑ v ∈ N with weighted_point_map N ω v = v, (wt p ω e v : ℤ) - ∑ v ∈ N with weighted_point_map N ω v ≠ v, (wt p ω e v : ℤ) := by
    have h0 : (0 : ℤ) ≤ 2 * polynomial_pair_index (F e) (G e) := by positivity
    linarith
  have hle' : (weighted_order_sum (wt p ω e) N (F e) (G e) : ℝ) ≤
      ∑ v ∈ N with weighted_point_map N ω v = v, (wt p ω e v : ℝ) - ∑ v ∈ N with weighted_point_map N ω v ≠ v, (wt p ω e v : ℝ) := by
    exact_mod_cast int_109
  rw [← Finset.sum_div, ← Finset.sum_div, ← sub_div]
  exact div_le_div_of_nonneg_right hle' hq.le

open Classical in
theorem sum_weight_le_twice_fixed (h : 0 < projective_weight_sum_2 N ω) :
    ∑ v ∈ N, (ω v : ℝ) ≤ 2 * ∑ v ∈ N with weighted_point_map N ω v = v, (ω v : ℝ) := by
  have h1 := weight_eq_fixed_sub_moved N ω h
  have h2 := Finset.sum_filter_add_sum_filter_not N (fun v => weighted_point_map N ω v = v) fun v => (ω v : ℝ)
  have h3 : (0 : ℝ) < projective_weight_sum_2 N ω := h
  linarith

open Classical in
theorem weighted_point_map_extend_zero :
    projective_weight_sum_2 Finset.univ (fun v => if v ∈ N then ω v else 0) = projective_weight_sum_2 N ω ∧
      (0 < projective_weight_sum_2 N ω → weighted_point_map Finset.univ (fun v => if v ∈ N then ω v else 0) = weighted_point_map N ω) := by
  set ω' : OnePoint (ZMod p) → ℝ≥0 := fun v => if v ∈ N then ω v else 0 with h_loc_10146
  have weight_difference_bound : ∀ e (f g : (ZMod p)[X]), weighted_order_sum (wt p ω' e) Finset.univ f g = weighted_order_sum (wt p ω e) N f g := by
    intro e f g
    simp only [weighted_order_sum, weighted_order_difference, id]
    congr 1
    rw [← Finset.sum_subset (Finset.subset_univ N)]
    · refine Finset.sum_congr rfl fun v wed_100 => ?_
      simp [h_loc_10146, wt, wed_100]
    · intro v _ wed_100
      have h0 : wt p ω' e v = 0 := by simp [h_loc_10146, wt, wed_100]
      rw [h0, submodule_le_of_prime_scale]
      split_ifs
      · simp
      · simp only [Nat.cast_zero, sub_zero]
        exact min_eq_left (by positivity)
  have h_loc_2824 : ∀ e (f g : (ZMod p)[X]), local_reconstruction_condition (wt p ω' e) Finset.univ f g ↔ local_reconstruction_condition (wt p ω e) N f g := by
    intro e f g
    simp only [local_reconstruction_condition, weight_difference_bound]
  obtain ⟨F, G, hFG⟩ := PrimePolynomials.exists_local_reconstruction_polynomials ω N
  have h_loc_6560 : ∀ e, local_reconstruction_condition (wt p ω' e) Finset.univ (F e) (G e) := fun e => (h_loc_2824 e _ _).2 (hFG e)
  obtain ⟨hl, wed_100⟩ := tendsto_normalized_polynomial_count N ω F G hFG
  obtain ⟨hl', hv'⟩ := tendsto_normalized_polynomial_count Finset.univ ω' F G h_loc_6560
  simp only [weight_difference_bound] at hl'
  have heq : projective_weight_sum_2 Finset.univ ω' = projective_weight_sum_2 N ω := NNReal.coe_injective (tendsto_nhds_unique hl' hl)
  refine ⟨heq, fun h => ?_⟩
  obtain ⟨e, he, lie_bracket_eq_zero_of_ne⟩ := ((wed_100 h).and (hv' (by rw [heq]; exact h))).exists
  exact lie_bracket_eq_zero_of_ne.symm.trans he

open Classical in
theorem card_weighted_fixed_points_le (h_mem_2487 : ∑ v ∈ N, (ω v : ℝ) ≤ 2 * p) {x : ℝ} (hx : 0 < x)
    (hδ : max x (max ((N.card : ℝ) / p) (projective_subset_weight N ω)) < projective_weight_sum_2 N ω) :
    ((Finset.univ.filter fun v => weighted_point_map N ω v = v).card : ℝ) ≤ (∑ v ∈ N, (ω v : ℝ)) * N.card / (2 * x) + 1 := by
  obtain ⟨F, G, hFG⟩ := PrimePolynomials.exists_local_reconstruction_polynomials ω N
  obtain ⟨hlim, exi_115⟩ := tendsto_normalized_polynomial_count N ω F G hFG
  obtain ⟨hx', h_mem_588⟩ := max_lt_iff.1 hδ
  obtain ⟨hk', local_valuation_transfer_of_variable_family⟩ := max_lt_iff.1 h_mem_588
  have h_lt_109 : 0 < projective_weight_sum_2 N ω := NNReal.coe_pos.1 (hx.trans hx')
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have e1 := hlim.eventually (lt_mem_nhds hx')
  have e2 := hlim.eventually (lt_mem_nhds hk')
  have hT : Tendsto (fun e : ℕ => projective_subset_weight N ω + 2 * (N.card : ℝ) / (p : ℝ) ^ e) atTop (𝓝 (projective_subset_weight N ω)) := by
    simpa using tendsto_const_nhds.add (PrimePolynomials.tendsto_div_qparam_pow (p := p) (2 * (N.card : ℝ)))
  have spe_100 := (hlim.sub hT).eventually (lt_mem_nhds (sub_pos.2 local_valuation_transfer_of_variable_family))
  obtain ⟨e, h1, h2, h3, h4⟩ := (e1.and (e2.and (spe_100.and (exi_115 h_lt_109)))).exists
  rw [← h4]
  have h_loc_24669 := sub_pos.1 h3
  have hc := (hFG e).1
  have hq : (0 : ℝ) < (p : ℝ) ^ e := PrimePolynomials.prime_pow_pos e
  have weight_difference_bound : (0 : ℝ) < weighted_order_sum (wt p ω e) N (F e) (G e) := (div_pos_iff_of_pos_right hq).1 (hx.trans h1)
  have h_ne_zero_348 : 0 ≤ ∑ v ∈ N, (ω v : ℝ) := Finset.sum_nonneg fun v _ => NNReal.coe_nonneg _
  have hsum : ∑ v ∈ N, (wt p ω e v : ℝ) ≤ (p : ℝ) ^ e * ∑ v ∈ N, (ω v : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ => ?_
    have := PrimePolynomials.finsupp_weight_bound ω e v
    rw [div_le_iff₀ hq] at this
    linarith
  have hlo_118 : 0 ≤ (∑ v ∈ N, (ω v : ℝ)) * N.card / (2 * x) := by positivity
  by_cases hD : polynomial_pair_index (F e) (G e) = 0
  · have hfix := card_fixed_points_le_index_succ Finset.univ hc (ne_mul_x_of_index_zero hc hD)
    rw [hD] at hfix
    have : ((Finset.univ.filter fun v => rational_map_apply (F e) (G e) v = v).card : ℝ) ≤ 1 := by exact_mod_cast hfix
    linarith
  obtain ⟨r, f₀, g₀, hf, hg, hc₀, hW, h_loc_8654, -, com_102, -⟩ := exists_separable_frobenius_decomposition hc hD
  have c1 := weighted_order_sum_le_card_sub (wt p ω e) N (r := r) hc₀ hW
  have c2 := weighted_order_sum_le_degree_correction (wt p ω e) N r f₀ g₀
  rw [← hf, ← hg] at c1 c2
  have h_loc_7735 : (weighted_order_sum (wt p ω e) N (F e) (G e) : ℝ) ≤ ((N.card : ℝ) - 2) * (p : ℝ) ^ r := by exact_mod_cast c1
  have h_loc_22604 : (weighted_order_sum (wt p ω e) N (F e) (G e) : ℝ) ≤
      ∑ v ∈ N, (wt p ω e v : ℝ) - 2 * (p : ℝ) ^ r * polynomial_pair_index f₀ g₀ := by exact_mod_cast c2
  have hpr : (0 : ℝ) < (p : ℝ) ^ r := pow_pos hp0 r
  rw [com_102]
  by_cases hX : g₀ = f₀ * X
  · exfalso
    have hc1 : IsCoprime f₀ (f₀ * X ^ 1) := by rw [pow_one, ← hX]; exact hc₀
    have hD1 : polynomial_pair_index f₀ g₀ = 1 := by
      have := PolynomialEvaluation_2.pair_index_mul_x_pow hc1
      rw [pow_one, ← hX] at this
      exact this
    rw [hD1, Nat.cast_one, mul_one] at h_loc_22604
    have hmul : (p : ℝ) ^ e * ∑ v ∈ N, (ω v : ℝ) ≤ (p : ℝ) ^ e * (2 * p) := mul_le_mul_of_nonneg_left h_mem_2487 hq.le
    have hr1 : (p : ℝ) ^ r < (p : ℝ) ^ (e + 1) := by rw [pow_succ]; linarith
    have h_le_2875 : p ^ r < p ^ (e + 1) := by exact_mod_cast hr1
    have h_loc_16212 : r ≤ e := by
      by_contra hlt
      exact absurd h_le_2875 (not_lt.2 (Nat.pow_le_pow_right (Fact.out : p.Prime).pos (show e + 1 ≤ r by omega)))
    have valuation_condition_of_analytic_hypotheses : (0 : ℝ) < N.card := by
      by_contra matrix_comparison_of_local_data
      have h_le_331 : (N.card : ℝ) ≤ 0 := not_lt.1 matrix_comparison_of_local_data
      nlinarith [hpr, h_le_331, h_loc_7735, weight_difference_bound]
    have hA : (N.card : ℝ) / p * (p : ℝ) ^ e < weighted_order_sum (wt p ω e) N (F e) (G e) := (lt_div_iff₀ hq).1 h2
    have hB : (N.card : ℝ) * (p : ℝ) ^ e < (N.card : ℝ) * ((p : ℝ) ^ r * p) := by
      have h5 : (N.card : ℝ) / p * (p : ℝ) ^ e * p = (N.card : ℝ) * (p : ℝ) ^ e := by
        rw [div_mul_eq_mul_div, div_mul_cancel₀ _ hp0.ne']
      have abv_100 := mul_lt_mul_of_pos_right (hA.trans_le h_loc_7735) hp0
      nlinarith [h5, abv_100, mul_pos hpr hp0]
    have smo_100 : (p : ℝ) ^ e < (p : ℝ) ^ (r + 1) := by rw [pow_succ]; exact lt_of_mul_lt_mul_left hB valuation_condition_of_analytic_hypotheses.le
    have h_loc_11888 : p ^ e < p ^ (r + 1) := by exact_mod_cast smo_100
    have h_loc_14828 : e ≤ r := by
      by_contra hlt
      exact absurd h_loc_11888 (not_lt.2 (Nat.pow_le_pow_right (Fact.out : p.Prime).pos (show r + 1 ≤ e by omega)))
    have twisted_real_part_cosine_bound : r = e := le_antisymm h_loc_16212 h_loc_14828
    have curve_point_vanishing_of_fiber_hypotheses := frobenius_weighted_order_le (wt p ω e) N r hc₀ hD1
    rw [← hf, ← hg, twisted_real_part_cosine_bound] at curve_point_vanishing_of_fiber_hypotheses
    have h_loc_17425 : (weighted_order_sum (wt p ω e) N (F e) (G e) : ℝ) ≤
        ∑ v ∈ N, min (wt p ω e v : ℝ) (2 * (p : ℝ) ^ e - wt p ω e v) - 2 * (p : ℝ) ^ e := by exact_mod_cast curve_point_vanishing_of_fiber_hypotheses
    have hlip : ∀ v ∈ N, min (wt p ω e v : ℝ) (2 * (p : ℝ) ^ e - wt p ω e v) ≤
        min ((p : ℝ) ^ e * ω v) (2 * (p : ℝ) ^ e - (p : ℝ) ^ e * ω v) + 2 := by
      intro v _
      have hu := PrimePolynomials.finsupp_weight_bound ω e v
      have hl := PrimePolynomials.weight_sub_le_normalized_weight ω e v
      rw [div_le_iff₀ hq] at hu
      rw [le_div_iff₀ hq, sub_mul, div_mul_cancel₀ _ hq.ne'] at hl
      rw [← min_add_add_right]
      exact le_min (le_trans (min_le_left _ _) (by linarith)) (le_trans (min_le_right _ _) (by linarith))
    have h_loc_15317 : (p : ℝ) ^ e * projective_subset_weight N ω =
        ∑ v ∈ N, min ((p : ℝ) ^ e * ω v) (2 * (p : ℝ) ^ e - (p : ℝ) ^ e * ω v) - 2 * (p : ℝ) ^ e := by
      rw [projective_subset_weight, mul_sub, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun v _ => ?_
        rw [← min_reflection_eq, mul_min_of_nonneg _ _ hq.le]
        ring_nf
      · ring
    have exists_bounded_automorphy_factor_1 := Finset.sum_le_sum hlip
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at exists_bounded_automorphy_factor_1
    have h_loc_20777 : (p : ℝ) ^ e * projective_subset_weight N ω + 2 * N.card < weighted_order_sum (wt p ω e) N (F e) (G e) := by
      have := (lt_div_iff₀ hq).1 h_loc_24669
      rw [add_mul, div_mul_cancel₀ _ hq.ne'] at this
      linarith
    linarith
  · have hfix := card_fixed_points_le_index_succ Finset.univ hc₀ hX
    have h_loc_19603 : ((Finset.univ.filter fun v => rational_map_apply f₀ g₀ v = v).card : ℝ) ≤ polynomial_pair_index f₀ g₀ + 1 := by
      exact_mod_cast hfix
    have hA : 2 * (p : ℝ) ^ r * polynomial_pair_index f₀ g₀ < (p : ℝ) ^ e * ∑ v ∈ N, (ω v : ℝ) := by linarith
    have hB : x * (p : ℝ) ^ e < (N.card : ℝ) * (p : ℝ) ^ r := by
      have := (lt_div_iff₀ hq).1 h1
      nlinarith
    have hA' : x * (2 * (p : ℝ) ^ r * polynomial_pair_index f₀ g₀) < x * ((p : ℝ) ^ e * ∑ v ∈ N, (ω v : ℝ)) :=
      mul_lt_mul_of_pos_left hA hx
    have hB' : x * (p : ℝ) ^ e * ∑ v ∈ N, (ω v : ℝ) ≤ (N.card : ℝ) * (p : ℝ) ^ r * ∑ v ∈ N, (ω v : ℝ) :=
      mul_le_mul_of_nonneg_right hB.le h_ne_zero_348
    have hC : (p : ℝ) ^ r * (2 * x * polynomial_pair_index f₀ g₀) < (p : ℝ) ^ r * ((∑ v ∈ N, (ω v : ℝ)) * N.card) := by
      nlinarith
    have hD' := lt_of_mul_lt_mul_left hC hpr.le
    have hle : (polynomial_pair_index f₀ g₀ : ℝ) ≤ (∑ v ∈ N, (ω v : ℝ)) * N.card / (2 * x) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    linarith

theorem projective_set_weight_le_1 (hk : 2 ≤ N.card) (w : ℝ≥0) :
    (projective_set_weight N w : ℝ) ≤ max (N.card * (w : ℝ) - 2) (((N.card : ℝ) - 2) / p) := by
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have valuation_condition_of_analytic_hypotheses : (2 : ℝ) ≤ N.card := by exact_mod_cast hk
  refine PolynomialEvaluation_2.projective_weight_le_of_uniform_bound N w (c := 0) fun e f g hc => ?_
  rw [add_zero]
  have hq : (0 : ℝ) < (p : ℝ) ^ e := PrimePolynomials.prime_pow_pos e
  have hm0 : 0 ≤ max (N.card * (w : ℝ) - 2) (((N.card : ℝ) - 2) / p) :=
    le_max_of_le_right (div_nonneg (by linarith) hp0.le)
  by_cases hD : polynomial_pair_index f g = 0
  · have h0 := PolynomialEvaluation_2.weighted_order_sum_le_of_index_zero (PolynomialEvaluation_2.norm_kronecker_eq_mul p w e) N hc hD
    have h_loc_23187 : (weighted_order_sum (fun _ => PolynomialEvaluation_2.norm_kronecker_eq_mul p w e) N f g : ℝ) ≤ ((2 : ℝ) - N.card) * PolynomialEvaluation_2.norm_kronecker_eq_mul p w e := by exact_mod_cast h0
    have h1 : ((2 : ℝ) - N.card) * PolynomialEvaluation_2.norm_kronecker_eq_mul p w e ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _)
    nlinarith [mul_nonneg hm0 hq.le]
  obtain ⟨r, f₀, g₀, hf, hg, hc₀, hW, h_loc_8654, -, -, -⟩ := exists_separable_frobenius_decomposition hc hD
  subst hf hg
  have hpr : (0 : ℝ) < (p : ℝ) ^ r := pow_pos hp0 r
  rcases le_or_gt e r with torsion_points_modular_matrix_property | torsion_points_modular_matrix_property
  · have c2 := weighted_order_sum_le_degree_correction (fun _ => PolynomialEvaluation_2.norm_kronecker_eq_mul p w e) N r f₀ g₀
    simp only [Finset.sum_const, nsmul_eq_mul] at c2
    have h_loc_22604 : (weighted_order_sum (fun _ => PolynomialEvaluation_2.norm_kronecker_eq_mul p w e) N (f₀ ^ p ^ r) (g₀ ^ p ^ r) : ℝ) ≤
        N.card * (PolynomialEvaluation_2.norm_kronecker_eq_mul p w e : ℝ) - 2 * (p : ℝ) ^ r * polynomial_pair_index f₀ g₀ := by exact_mod_cast c2
    have hl := PolynomialEvaluation_2.generated_le_of_subset p w e
    have hA : (N.card : ℝ) * PolynomialEvaluation_2.norm_kronecker_eq_mul p w e ≤ N.card * ((p : ℝ) ^ e * w) :=
      mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _)
    have hB : (p : ℝ) ^ e ≤ (p : ℝ) ^ r * polynomial_pair_index f₀ g₀ := by
      calc (p : ℝ) ^ e ≤ (p : ℝ) ^ r := pow_le_pow_right₀ hp1 torsion_points_modular_matrix_property
        _ = (p : ℝ) ^ r * 1 := (mul_one _).symm
        _ ≤ (p : ℝ) ^ r * polynomial_pair_index f₀ g₀ := mul_le_mul_of_nonneg_left (by exact_mod_cast h_loc_8654) hpr.le
    have hC : (N.card * (w : ℝ) - 2) * (p : ℝ) ^ e ≤
        max (N.card * (w : ℝ) - 2) (((N.card : ℝ) - 2) / p) * (p : ℝ) ^ e :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) hq.le
    nlinarith
  · have c1 := weighted_order_sum_le_card_sub (fun _ => PolynomialEvaluation_2.norm_kronecker_eq_mul p w e) N (r := r) hc₀ hW
    have h_loc_7735 : (weighted_order_sum (fun _ => PolynomialEvaluation_2.norm_kronecker_eq_mul p w e) N (f₀ ^ p ^ r) (g₀ ^ p ^ r) : ℝ) ≤ ((N.card : ℝ) - 2) * (p : ℝ) ^ r := by
      exact_mod_cast c1
    have hpe : (p : ℝ) ^ r * p ≤ (p : ℝ) ^ e := by
      rw [← pow_succ]; exact pow_le_pow_right₀ hp1 torsion_points_modular_matrix_property
    have hE : ((N.card : ℝ) - 2) * (p : ℝ) ^ r = ((N.card : ℝ) - 2) / p * ((p : ℝ) ^ r * p) := by
      rw [div_mul_eq_mul_div, eq_div_iff hp0.ne']; ring
    have hF : ((N.card : ℝ) - 2) / p * ((p : ℝ) ^ r * p) ≤ ((N.card : ℝ) - 2) / p * (p : ℝ) ^ e :=
      mul_le_mul_of_nonneg_left hpe (div_nonneg (by linarith) hp0.le)
    have hG : ((N.card : ℝ) - 2) / p * (p : ℝ) ^ e ≤
        max (N.card * (w : ℝ) - 2) (((N.card : ℝ) - 2) / p) * (p : ℝ) ^ e :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) hq.le
    linarith

theorem projective_weight_le_card_div_prime (hk : 3 ≤ N.card) {w : ℝ≥0} (hw : N.card * (w : ℝ) ≤ 2) :
    (projective_set_weight N w : ℝ) ≤ N.card / p := by
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  refine (projective_set_weight_le_1 N (by omega) w).trans (max_le ?_ ?_)
  · have : (0 : ℝ) ≤ N.card / p := div_nonneg (Nat.cast_nonneg _) hp0
    linarith
  · exact div_le_div_of_nonneg_right (by linarith) hp0

end com_125.polynomial_map_family_condition
