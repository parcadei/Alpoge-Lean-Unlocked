module
public import P.ValuationPowDegreeLeOfTotalDegreeLe_M39135

@[expose] public section

noncomputable section
namespace Corollaries_1.ArithmeticBasis_1
open Finset

section Order
variable {K : Type} [Field K] (v : Valuation K (WithZero (Multiplicative ℤ))) {x y : K}

theorem valuation_exponent_mul (hx : x ≠ 0) (hy : y ≠ 0) : valuation_pow_degree_le_of_total_degree_le v (x * y) = valuation_pow_degree_le_of_total_degree_le v x + valuation_pow_degree_le_of_total_degree_le v y := by
  rw [valuation_pow_degree_le_of_total_degree_le, valuation_pow_degree_le_of_total_degree_le, valuation_pow_degree_le_of_total_degree_le, map_mul, WithZero.log_mul (v.ne_zero_iff.2 hx) (v.ne_zero_iff.2 hy), neg_add]

theorem valuation_exponent_inv_3 (x : K) : valuation_pow_degree_le_of_total_degree_le v x⁻¹ = -valuation_pow_degree_le_of_total_degree_le v x := by rw [valuation_pow_degree_le_of_total_degree_le, valuation_pow_degree_le_of_total_degree_le, map_inv₀, WithZero.log_inv]

theorem ord_div (hx : x ≠ 0) (hy : y ≠ 0) : valuation_pow_degree_le_of_total_degree_le v (x / y) = valuation_pow_degree_le_of_total_degree_le v x - valuation_pow_degree_le_of_total_degree_le v y := by
  rw [div_eq_mul_inv, valuation_exponent_mul v hx (inv_ne_zero hy), valuation_exponent_inv_3, sub_eq_add_neg]

theorem valuation_neg (x : K) : valuation_pow_degree_le_of_total_degree_le v (-x) = valuation_pow_degree_le_of_total_degree_le v x := by rw [valuation_pow_degree_le_of_total_degree_le, valuation_pow_degree_le_of_total_degree_le, v.map_neg]

theorem le_valuation_exponent_iff (hx : x ≠ 0) (m : ℤ) : m ≤ valuation_pow_degree_le_of_total_degree_le v x ↔ v x ≤ WithZero.exp (-m) := by
  rw [valuation_pow_degree_le_of_total_degree_le, le_neg, WithZero.log_le_iff_le_exp (v.ne_zero_iff.2 hx)]

theorem valuation_exponent_zero_iff (hx : x ≠ 0) : valuation_pow_degree_le_of_total_degree_le v x = 0 ↔ v x = 1 := by
  rw [valuation_pow_degree_le_of_total_degree_le, neg_eq_zero]
  refine ⟨fun h => ?_, fun h => by rw [h, WithZero.log_one]⟩
  rw [← WithZero.exp_log (v.ne_zero_iff.2 hx), h, WithZero.exp_zero]

theorem valuation_exponent_sum_ge {ι : Type} {s : Finset ι} {z : ι → K} {m : ℤ} (h : ∀ i ∈ s, z i ≠ 0 → m ≤ valuation_pow_degree_le_of_total_degree_le v (z i))
    (hs : ∑ i ∈ s, z i ≠ 0) : m ≤ valuation_pow_degree_le_of_total_degree_le v (∑ i ∈ s, z i) := by
  refine (le_valuation_exponent_iff v hs m).2 (v.map_sum_le fun i hi => ?_)
  by_cases hz : z i = 0
  · simp [hz]
  · exact (le_valuation_exponent_iff v hz m).1 (h i hi hz)

theorem order_add_of_order_lt_1 (hx : x ≠ 0) (hy : y ≠ 0) (h : valuation_pow_degree_le_of_total_degree_le v x < valuation_pow_degree_le_of_total_degree_le v y) : x + y ≠ 0 ∧ valuation_pow_degree_le_of_total_degree_le v (x + y) = valuation_pow_degree_le_of_total_degree_le v x := by
  have wed_100 : v y < v x := by
    rw [valuation_pow_degree_le_of_total_degree_le, valuation_pow_degree_le_of_total_degree_le, neg_lt_neg_iff] at h
    exact (WithZero.log_lt_log (v.ne_zero_iff.2 hy) (v.ne_zero_iff.2 hx)).1 h
  have := v.map_add_eq_of_lt_left wed_100
  exact ⟨v.ne_zero_iff.1 (this ▸ v.ne_zero_iff.2 hx), by rw [valuation_pow_degree_le_of_total_degree_le, valuation_pow_degree_le_of_total_degree_le, this]⟩

theorem valuation_distance_nonneg (t t' : K) : 0 ≤ submodule_le_of_prime_scale v t t' := le_max_left _ _

end Order

namespace WeightedValuationFamily
variable {K : Type} [Field K] (X : WeightedValuationFamily K) {u u' u'' : K}

theorem local_factor_congruence (h : u ∈ X.Γ) : u ≠ 0 := left_ne_zero_of_mul_eq_one (X.mul_inverse_eq_one_1 u h)

theorem group_map_eq_inv (h : u ∈ X.Γ) : X.disjoint_average_norm_dist_bounds u = u⁻¹ := eq_inv_of_mul_eq_one_right (X.mul_inverse_eq_one_1 u h)

theorem log_bound_add_nonneg (u : K) : 0 ≤ X.size u :=
  sum_nonneg fun p _ => mul_nonneg (Int.cast_nonneg (abs_nonneg _)) (X.w_nonneg p)

theorem algebraic_size_div (h : u ≠ 0) (h' : u' ≠ 0) :
    X.size (u / u') = ∑ p, (|valuation_pow_degree_le_of_total_degree_le (X.val p) u - valuation_pow_degree_le_of_total_degree_le (X.val p) u'| : ℤ) * X.w p := by
  simp only [size, ord_div _ h h']

theorem size_div_comm (h : u ≠ 0) (h' : u' ≠ 0) : X.size (u / u') = X.size (u' / u) := by
  simp only [X.algebraic_size_div h h', X.algebraic_size_div h' h, abs_sub_comm]

theorem size_div_triangle (h : u ≠ 0) (h' : u' ≠ 0) (h'' : u'' ≠ 0) :
    X.size (u / u'') ≤ X.size (u / u') + X.size (u' / u'') := by
  rw [X.algebraic_size_div h h'', X.algebraic_size_div h h', X.algebraic_size_div h' h'', ← sum_add_distrib]
  refine sum_le_sum fun p _ => ?_
  rw [← add_mul, ← Int.cast_add]
  exact mul_le_mul_of_nonneg_right (Int.cast_le.2 (abs_sub_le _ _ _)) (X.w_nonneg p)

theorem size_le_tuple_height {ι : Type} [Fintype ι] (z : ι → K) (i : ι) : X.size (z i) ≤ X.tuple_height z :=
  single_le_sum (f := fun i => X.size (z i)) (fun _ _ => X.log_bound_add_nonneg _) (mem_univ i)

end WeightedValuationFamily

section Weights
variable {K ι : Type} [Fintype ι] {b : ι → K → ℝ}

theorem conditional_complexity_nonneg (b : ι → K → ℝ) (Y : Finset K) : 0 ≤ lie_word_functional_of_graph_condition b Y :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

theorem complexity_eq_sum_sq (b : ι → K → ℝ) (Y : Finset K) : lie_word_functional_of_graph_condition b Y = ∑ u ∈ Y, ∑ i, b i u ^ 2 := sum_comm

theorem weighted_sum_condition.lifting_degree_decomposition {A : Finset K} (h : weighted_sum_condition A b) : lie_word_functional_of_graph_condition b A ≤ Fintype.card ι := by
  simpa [lie_word_functional_of_graph_condition] using sum_le_card_nsmul univ (fun i => paired_integrals_eq_diagonal (b i) A) 1 fun i _ => (h i).2

theorem weighted_norm_le_sum_of_cover {κ : Type} (hb : ∀ i u, 0 ≤ b i u) {Z : Finset (ι → K)} (s : Finset κ)
    (W : κ → Finset (ι → K)) (h : ∀ z ∈ Z, ∃ k ∈ s, z ∈ W k) : weighted_norm_mul_le b Z ≤ ∑ k ∈ s, weighted_norm_mul_le b (W k) := by
  classical
  have hp : ∀ z : ι → K, 0 ≤ ∏ i, b i (z i) := fun z => prod_nonneg fun i _ => hb i _
  calc weighted_norm_mul_le b Z ≤ ∑ z ∈ Z, ∑ k ∈ s, if z ∈ W k then ∏ i, b i (z i) else 0 := by
        refine sum_le_sum fun z hz => ?_
        obtain ⟨k, hk, hz⟩ := h z hz
        refine le_trans (le_of_eq ?_) (single_le_sum (f := fun k => if z ∈ W k then ∏ i, b i (z i) else 0)
          (fun k _ => by split_ifs; exacts [hp z, le_rfl]) hk)
        simp only [hz, ite_true]
    _ ≤ ∑ k ∈ s, weighted_norm_mul_le b (W k) := by
        rw [sum_comm]
        refine sum_le_sum fun k _ => ?_
        rw [← sum_filter]
        exact sum_le_sum_of_subset_of_nonneg (fun z hz => (mem_filter.1 hz).2) fun z _ _ => hp z

end Weights

end Corollaries_1.ArithmeticBasis_1
