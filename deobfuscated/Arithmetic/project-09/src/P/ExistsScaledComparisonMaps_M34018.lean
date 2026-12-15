module

public import P.ExistsLocalReconstructionChart_M01257
import P.PrimePowPos_M54024

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis

section Real
variable {p : ℕ} [Fact p.Prime]
theorem tendsto_weighted_order_sum (N : Finset (OnePoint (ZMod p))) (ω : OnePoint (ZMod p) → ℝ≥0) :
    ∃ (δ : ℝ≥0) (φ : OnePoint (ZMod p) → OnePoint (ZMod p)), ∀ f g : ℕ → (ZMod p)[X],
      (∀ e, local_reconstruction_condition (wt p ω e) N (f e) (g e)) →
      Tendsto (fun e => (weighted_order_sum (wt p ω e) N (f e) (g e) : ℝ) / p ^ e) atTop (𝓝 δ) ∧
        (0 < δ → ∀ᶠ e in atTop, rational_map_apply (f e) (g e) = φ) := by
  obtain ⟨δ, hδ⟩ := PrimePolynomials.exists_limit_normalized_projective_order ω N
  have ht : ∀ f g : ℕ → (ZMod p)[X], (∀ e, local_reconstruction_condition (wt p ω e) N (f e) (g e)) →
      Tendsto (fun e => (weighted_order_sum (wt p ω e) N (f e) (g e) : ℝ) / p ^ e) atTop (𝓝 δ) := fun f g h =>
    hδ.congr fun e => by rw [PrimePolynomials.projective_order_sum_eq_weighted (h e)]
  by_cases h0 : 0 < δ
  · obtain ⟨φ, hφ⟩ := PrimePolynomials.eventually_rational_map_eq ω hδ h0
    exact ⟨δ, φ, fun f g h => ⟨ht f g h, fun _ => hφ f g h⟩⟩
  · exact ⟨δ, id, fun f g h => ⟨ht f g h, fun h => absurd h h0⟩⟩
def projective_weight_sum_2 (N : Finset (OnePoint (ZMod p))) (ω : OnePoint (ZMod p) → ℝ≥0) : ℝ≥0 := (tendsto_weighted_order_sum N ω).choose
def weighted_point_map (N : Finset (OnePoint (ZMod p))) (ω : OnePoint (ZMod p) → ℝ≥0) : OnePoint (ZMod p) → OnePoint (ZMod p) :=
  (tendsto_weighted_order_sum N ω).choose_spec.choose
abbrev projective_set_weight (N : Finset (OnePoint (ZMod p))) (ω : ℝ≥0) : ℝ≥0 := projective_weight_sum_2 N fun _ => ω
abbrev exists_scaled_comparison_maps (N : Finset (OnePoint (ZMod p))) (ω : ℝ≥0) : OnePoint (ZMod p) → OnePoint (ZMod p) := weighted_point_map N fun _ => ω
variable (N : Finset (OnePoint (ZMod p))) (ω ω' : OnePoint (ZMod p) → ℝ≥0)
theorem tendsto_normalized_polynomial_count (f g : ℕ → (ZMod p)[X]) (h : ∀ e, local_reconstruction_condition (wt p ω e) N (f e) (g e)) :
    Tendsto (fun e => (weighted_order_sum (wt p ω e) N (f e) (g e) : ℝ) / p ^ e) atTop (𝓝 (projective_weight_sum_2 N ω)) ∧
      (0 < projective_weight_sum_2 N ω → ∀ᶠ e in atTop, rational_map_apply (f e) (g e) = weighted_point_map N ω) :=
  (tendsto_weighted_order_sum N ω).choose_spec.choose_spec f g h
private theorem tendsto_normalized_weight_sum : Tendsto (fun e => (PrimePolynomials.projective_order_sum (wt p ω e) N : ℝ) / p ^ e) atTop (𝓝 (projective_weight_sum_2 N ω)) := by
  obtain ⟨F, G, h⟩ := PrimePolynomials.exists_local_reconstruction_polynomials ω N
  exact (tendsto_normalized_polynomial_count N ω F G h).1.congr fun e => by rw [PrimePolynomials.projective_order_sum_eq_weighted (h e)]
theorem projective_weight_sum_eq_limit {f g : (ZMod p)[X]} (h : IsCoprime f g) {δ : ℝ} (hδ : 0 < δ)
    (hl : Tendsto (fun e => (weighted_order_sum (wt p ω e) N (expand _ (p ^ e) f) (expand _ (p ^ e) g) : ℝ) / p ^ e)
      atTop (𝓝 δ)) : (projective_weight_sum_2 N ω : ℝ) = δ ∧ weighted_point_map N ω = rational_map_apply f g := by
  have hc : ∀ e, IsCoprime (expand (ZMod p) (p ^ e) f) (expand _ (p ^ e) g) := fun e =>
    h.map (expand (ZMod p) (p ^ e)).toRingHom
  have hp : ∀ᶠ e in atTop, 0 < weighted_order_sum (wt p ω e) N (expand _ (p ^ e) f) (expand _ (p ^ e) g) := by
    filter_upwards [hl.eventually_const_lt hδ] with e he
    exact_mod_cast (div_pos_iff_of_pos_right (PrimePolynomials.prime_pow_pos e)).1 he
  have prime_measure_eq_3 : (projective_weight_sum_2 N ω : ℝ) = δ := by
    refine tendsto_nhds_unique_of_eventuallyEq (tendsto_normalized_weight_sum N ω) hl ?_
    filter_upwards [hp] with e he
    rw [PrimePolynomials.projective_order_sum_eq_weighted (PrimePolynomials.local_reconstruction_of_even (PrimePolynomials.weight_even ω e) (hc e) he)]
  refine ⟨prime_measure_eq_3, ?_⟩
  obtain ⟨F, G, hFG⟩ := PrimePolynomials.exists_local_reconstruction_polynomials ω N
  have h0 : 0 < projective_weight_sum_2 N ω := NNReal.coe_pos.1 (prime_measure_eq_3 ▸ hδ)
  obtain ⟨e, h1, h2⟩ := (((tendsto_normalized_polynomial_count N ω F G hFG).2 h0).and hp).exists
  rw [← h1, PrimePolynomials.rational_map_eq_of_positive_order (PrimePolynomials.weight_even ω e) (hFG e) (hc e) h2, PrimePolynomials.rational_map_expand_prime_pow]
theorem abs_weight_sum_sub_le : |(projective_weight_sum_2 N ω : ℝ) - projective_weight_sum_2 N ω'| ≤ ∑ v ∈ N, |(ω v : ℝ) - ω' v| :=
  le_of_tendsto_of_tendsto' ((tendsto_normalized_weight_sum N ω).sub (tendsto_normalized_weight_sum N ω')).abs (PrimePolynomials.tendsto_normalized_weight_distance ω ω')
    fun e => PrimePolynomials.normalized_projective_order_sub_le (PrimePolynomials.weight_even ω' e) (PrimePolynomials.weight_even ω e) e 0
theorem weight_sum_bound_of_distinct_points (h : weighted_point_map N ω ≠ weighted_point_map N ω') :
    min (projective_weight_sum_2 N ω) (projective_weight_sum_2 N ω') = 0 ∨ (projective_weight_sum_2 N ω : ℝ) + projective_weight_sum_2 N ω' ≤ ∑ v ∈ N, |(ω v : ℝ) - ω' v| := by
  refine or_iff_not_imp_left.2 fun h0 => ?_
  obtain ⟨h1, h2⟩ := lt_min_iff.1 (pos_iff_ne_zero.2 h0)
  obtain ⟨F, G, hFG⟩ := PrimePolynomials.exists_local_reconstruction_polynomials ω N
  obtain ⟨F', G', h_loc_6560⟩ := PrimePolynomials.exists_local_reconstruction_polynomials ω' N
  obtain ⟨t, hφ⟩ := tendsto_normalized_polynomial_count N ω F G hFG
  obtain ⟨t', hφ'⟩ := tendsto_normalized_polynomial_count N ω' F' G' h_loc_6560
  refine le_of_tendsto_of_tendsto (t.add t') (PrimePolynomials.tendsto_normalized_weight_distance ω ω') ?_
  filter_upwards [hφ h1, hφ' h2] with e he lie_bracket_eq_zero_of_ne
  have hle := (PrimePolynomials.rational_map_eq_or_order_le_neg (PrimePolynomials.weight_even ω' e) (h_loc_6560 e) (hFG e).1).resolve_left
    fun wed_100 => h (he.symm.trans (wed_100.symm.trans lie_bracket_eq_zero_of_ne))
  have hle' : (weighted_order_sum (wt p ω' e) N (F e) (G e) : ℝ) / p ^ e ≤ -(weighted_order_sum (wt p ω' e) N (F' e) (G' e) / p ^ e) := by
    rw [← neg_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hle) (PrimePolynomials.prime_pow_pos e).le
  have hlip := PrimePolynomials.normalized_weighted_order_sub_le (N := N) (wt p ω' e) (wt p ω e) (F e) (G e) e 0
  simp only [pow_zero, expand_one, add_zero] at hlip
  linarith [(abs_le.1 hlip).2]
theorem projective_weight_sum_le_sum_1 : projective_weight_sum_2 N ω ≤ ∑ v ∈ N, ω v := by
  obtain ⟨F, G, hFG⟩ := PrimePolynomials.exists_local_reconstruction_polynomials ω N
  rw [← NNReal.coe_le_coe, NNReal.coe_sum]
  refine le_of_tendsto' (tendsto_normalized_polynomial_count N ω F G hFG).1 fun e => ?_
  have h : (weighted_order_sum (wt p ω e) N (F e) (G e) : ℝ) ≤ ∑ v ∈ N, (wt p ω e v : ℝ) := by
    exact_mod_cast PrimePolynomials.weighted_order_sum_le_sum (wt p ω e) N (F e) (G e)
  refine (div_le_div_of_nonneg_right h (PrimePolynomials.prime_pow_pos e).le).trans ?_
  rw [Finset.sum_div]
  exact Finset.sum_le_sum fun v _ => PrimePolynomials.finsupp_weight_bound ω e v
theorem weighted_point_scale_invariant : projective_weight_sum_2 N (fun v => p * ω v) = p * projective_weight_sum_2 N ω ∧
    (0 < projective_weight_sum_2 N ω → weighted_point_map N (fun v => p * ω v) = weighted_point_map N ω) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  obtain ⟨F, G, hFG⟩ := PrimePolynomials.exists_local_reconstruction_polynomials ω N
  obtain ⟨t, hφ⟩ := tendsto_normalized_polynomial_count N ω F G hFG
  obtain ⟨t', hφ'⟩ := tendsto_normalized_polynomial_count N (fun v => p * ω v) (fun e => F (e + 1)) (fun e => G (e + 1))
    fun e => PrimePolynomials.differential_height_mul ω e ▸ hFG (e + 1)
  have hδ : projective_weight_sum_2 N (fun v => p * ω v) = p * projective_weight_sum_2 N ω := by
    refine NNReal.coe_injective (tendsto_nhds_unique t' ?_)
    refine ((t.comp (tendsto_add_atTop_nat 1)).const_mul (p : ℝ)).congr fun e => ?_
    have : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne'
    simp only [PrimePolynomials.differential_height_mul, Function.comp, pow_succ]
    field_simp
  refine ⟨hδ, fun h0 => ?_⟩
  have h1 := hφ' (hδ ▸ mul_pos (Nat.cast_pos.2 hp) h0)
  obtain ⟨e, h2, h3⟩ := (h1.and ((tendsto_add_atTop_nat 1).eventually (hφ h0))).exists
  exact h2.symm.trans h3
end Real

end Ari_102.PrimeLocalAnalysis
