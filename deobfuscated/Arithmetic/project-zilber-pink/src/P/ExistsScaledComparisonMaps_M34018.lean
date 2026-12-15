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
  obtain ⟨φ, hφ⟩ : ∃ φ : OnePoint (ZMod p) → OnePoint (ZMod p), 0 < δ → ∀ f g : ℕ → (ZMod p)[X],
      (∀ e, local_reconstruction_condition (wt p ω e) N (f e) (g e)) → ∀ᶠ e in atTop, rational_map_apply (f e) (g e) = φ := by
    by_cases h0 : 0 < δ
    · exact (PrimePolynomials.eventually_rational_map_eq ω hδ (NNReal.coe_pos.2 h0)).imp fun _ h _ => h
    · exact ⟨id, fun h => absurd h h0⟩
  exact ⟨δ, φ, fun f g hb => ⟨hδ.congr fun e => by rw [PrimePolynomials.projective_order_sum_eq_weighted (hb e)], (hφ · f g hb)⟩⟩
def projective_weight_sum_2 (N : Finset (OnePoint (ZMod p))) (ω : OnePoint (ZMod p) → ℝ≥0) : ℝ≥0 :=
  (tendsto_weighted_order_sum N ω).choose
def weighted_point_map (N : Finset (OnePoint (ZMod p))) (ω : OnePoint (ZMod p) → ℝ≥0) :
    OnePoint (ZMod p) → OnePoint (ZMod p) :=
  (tendsto_weighted_order_sum N ω).choose_spec.choose
abbrev projective_set_weight (N : Finset (OnePoint (ZMod p))) (ω : ℝ≥0) : ℝ≥0 := projective_weight_sum_2 N fun _ => ω
abbrev exists_scaled_comparison_maps (N : Finset (OnePoint (ZMod p))) (ω : ℝ≥0) : OnePoint (ZMod p) → OnePoint (ZMod p) :=
  weighted_point_map N fun _ => ω
variable (N : Finset (OnePoint (ZMod p))) (ω ω' : OnePoint (ZMod p) → ℝ≥0)
theorem tendsto_normalized_polynomial_count (f g : ℕ → (ZMod p)[X]) (h : ∀ e, local_reconstruction_condition (wt p ω e) N (f e) (g e)) :
    Tendsto (fun e => (weighted_order_sum (wt p ω e) N (f e) (g e) : ℝ) / p ^ e) atTop (𝓝 (projective_weight_sum_2 N ω)) ∧
      (0 < projective_weight_sum_2 N ω → ∀ᶠ e in atTop, rational_map_apply (f e) (g e) = weighted_point_map N ω) :=
  (tendsto_weighted_order_sum N ω).choose_spec.choose_spec f g h
private theorem tendsto_normalized_weight_sum :
    Tendsto (fun e => (PrimePolynomials.projective_order_sum (wt p ω e) N : ℝ) / p ^ e) atTop (𝓝 (projective_weight_sum_2 N ω)) := by
  obtain ⟨F, G, hb⟩ := PrimePolynomials.exists_local_reconstruction_polynomials ω N
  exact (tendsto_normalized_polynomial_count N ω F G hb).1.congr fun e => by rw [PrimePolynomials.projective_order_sum_eq_weighted (hb e)]
theorem projective_weight_sum_eq_limit {f g : (ZMod p)[X]} (h : IsCoprime f g) {δ : ℝ} (hδ : 0 < δ)
    (hl : Tendsto (fun e => (weighted_order_sum (wt p ω e) N (expand _ (p ^ e) f) (expand _ (p ^ e) g) : ℝ) /
      p ^ e) atTop (𝓝 δ)) : (projective_weight_sum_2 N ω : ℝ) = δ ∧ weighted_point_map N ω = rational_map_apply f g := by
  have hc : ∀ e, IsCoprime (expand (ZMod p) (p ^ e) f) (expand _ (p ^ e) g) := fun e =>
    h.map (expand (ZMod p) (p ^ e)).toRingHom
  have hpos : ∀ᶠ e in atTop, 0 < weighted_order_sum (wt p ω e) N (expand _ (p ^ e) f) (expand _ (p ^ e) g) :=
    (hl.eventually_const_lt hδ).mono fun e he => by
      exact_mod_cast (div_pos_iff_of_pos_right (PrimePolynomials.prime_pow_pos e)).1 he
  have hd : (projective_weight_sum_2 N ω : ℝ) = δ := by
    refine tendsto_nhds_unique (tendsto_normalized_weight_sum N ω) (hl.congr' (hpos.mono fun e he => ?_))
    dsimp only
    rw [PrimePolynomials.projective_order_sum_eq_weighted (PrimePolynomials.local_reconstruction_of_even (PrimePolynomials.weight_even ω e) (hc e) he)]
  obtain ⟨F, G, hb⟩ := PrimePolynomials.exists_local_reconstruction_polynomials ω N
  have hφ := (tendsto_normalized_polynomial_count N ω F G hb).2 (by rw [← NNReal.coe_pos, hd]; exact hδ)
  obtain ⟨e, he, hp⟩ := (hφ.and hpos).exists
  refine ⟨hd, ?_⟩
  rw [← he, PrimePolynomials.rational_map_eq_of_positive_order (PrimePolynomials.weight_even ω e) (hb e) (hc e) hp,
    PrimePolynomials.rational_map_expand_prime_pow]
private theorem sum_abs_scaled_sub_eq_div (a a' : OnePoint (ZMod p) → ℕ) (e : ℕ) :
    ∑ v ∈ N, |(a v : ℝ) / p ^ e - (a' v : ℝ) / p ^ e| =
      ((∑ v ∈ N, |(a v : ℤ) - a' v| : ℤ) : ℝ) / p ^ e := by
  push_cast
  simp_rw [Finset.sum_div, ← sub_div, abs_div, abs_of_pos (PrimePolynomials.prime_pow_pos e)]
theorem abs_weight_sum_sub_le : |(projective_weight_sum_2 N ω : ℝ) - projective_weight_sum_2 N ω'| ≤ ∑ v ∈ N, |(ω v : ℝ) - ω' v| := by
  refine le_of_tendsto_of_tendsto' ((tendsto_normalized_weight_sum N ω).sub (tendsto_normalized_weight_sum N ω')).abs
    (PrimePolynomials.tendsto_normalized_weight_distance ω ω') fun e => ?_
  simpa only [add_zero] using
    PrimePolynomials.normalized_projective_order_sub_le (N := N) (PrimePolynomials.weight_even ω' e) (PrimePolynomials.weight_even ω e) e 0
theorem weight_sum_bound_of_distinct_points (h : weighted_point_map N ω ≠ weighted_point_map N ω') :
    min (projective_weight_sum_2 N ω) (projective_weight_sum_2 N ω') = 0 ∨
      (projective_weight_sum_2 N ω : ℝ) + projective_weight_sum_2 N ω' ≤ ∑ v ∈ N, |(ω v : ℝ) - ω' v| := by
  refine or_iff_not_imp_left.2 fun h0 => ?_
  obtain ⟨h1, h2⟩ := lt_min_iff.1 (pos_iff_ne_zero.2 h0)
  obtain ⟨F, G, hb⟩ := PrimePolynomials.exists_local_reconstruction_polynomials ω N
  obtain ⟨F', G', hb'⟩ := PrimePolynomials.exists_local_reconstruction_polynomials ω' N
  have ev := ((tendsto_normalized_polynomial_count N ω F G hb).2 h1).and ((tendsto_normalized_polynomial_count N ω' F' G' hb').2 h2)
  refine le_of_tendsto_of_tendsto ((tendsto_normalized_weight_sum N ω).add (tendsto_normalized_weight_sum N ω'))
    (PrimePolynomials.tendsto_normalized_weight_distance ω ω') (ev.mono fun e ⟨e1, e2⟩ => ?_)
  have h3 := (PrimePolynomials.rational_map_eq_or_order_le_neg (PrimePolynomials.weight_even ω' e) (hb' e) (hb e).1).resolve_left
    (by rw [e1, e2]; exact h.symm)
  have h4 := (abs_le.1 (abs_weighted_order_sum_sub_le (wt p ω e) (wt p ω' e) N (F e) (G e))).2
  dsimp only
  rw [sum_abs_scaled_sub_eq_div, PrimePolynomials.projective_order_sum_eq_weighted (hb e), PrimePolynomials.projective_order_sum_eq_weighted (hb' e), ← add_div]
  refine div_le_div_of_nonneg_right ?_ (PrimePolynomials.prime_pow_pos e).le
  exact_mod_cast (by linarith : weighted_order_sum (wt p ω e) N (F e) (G e) +
    weighted_order_sum (wt p ω' e) N (F' e) (G' e) ≤ ∑ v ∈ N, |(wt p ω e v : ℤ) - wt p ω' e v|)
theorem projective_weight_sum_le_sum_1 : projective_weight_sum_2 N ω ≤ ∑ v ∈ N, ω v := by
  obtain ⟨F, G, hb⟩ := PrimePolynomials.exists_local_reconstruction_polynomials ω N
  rw [← NNReal.coe_le_coe, NNReal.coe_sum]
  refine le_of_tendsto_of_tendsto' (tendsto_normalized_weight_sum N ω)
    (tendsto_finsetSum N fun v _ => PrimePolynomials.tendsto_normalized_weight ω v) fun e => ?_
  rw [PrimePolynomials.projective_order_sum_eq_weighted (hb e), ← Finset.sum_div]
  refine div_le_div_of_nonneg_right ?_ (PrimePolynomials.prime_pow_pos e).le
  exact_mod_cast PrimePolynomials.weighted_order_sum_le_sum (wt p ω e) N (F e) (G e)
theorem weighted_point_scale_invariant : projective_weight_sum_2 N (fun v => p * ω v) = p * projective_weight_sum_2 N ω ∧
    (0 < projective_weight_sum_2 N ω → weighted_point_map N (fun v => p * ω v) = weighted_point_map N ω) := by
  have h1 : (projective_weight_sum_2 N (fun v => p * ω v) : ℝ) = p * projective_weight_sum_2 N ω := by
    refine tendsto_nhds_unique (tendsto_normalized_weight_sum N _)
      ((((tendsto_normalized_weight_sum N ω).comp (tendsto_add_atTop_nat 1)).const_mul (p : ℝ)).congr fun e => ?_)
    simp only [Function.comp_apply, PrimePolynomials.differential_height_mul, pow_succ']
    rw [mul_div_assoc', mul_div_mul_left _ _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)]
  refine ⟨by exact_mod_cast h1, fun h0 => ?_⟩
  obtain ⟨F, G, hb⟩ := PrimePolynomials.exists_local_reconstruction_polynomials ω N
  have hb1 : ∀ e, local_reconstruction_condition (wt p (fun v => p * ω v) e) N (F (e + 1)) (G (e + 1)) := fun e => by
    rw [PrimePolynomials.differential_height_mul]; exact hb (e + 1)
  have hpos : 0 < projective_weight_sum_2 N (fun v => p * ω v) := by
    rw [← NNReal.coe_pos, h1]
    exact mul_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) (NNReal.coe_pos.2 h0)
  obtain ⟨e, he1, intertwine_transformed_operator⟩ := (((tendsto_normalized_polynomial_count N _ (F <| · + 1) (G <| · + 1) hb1).2 hpos).and
    ((tendsto_add_atTop_nat 1).eventually ((tendsto_normalized_polynomial_count N ω F G hb).2 h0))).exists
  exact he1.symm.trans intertwine_transformed_operator
end Real
end Ari_102.PrimeLocalAnalysis
