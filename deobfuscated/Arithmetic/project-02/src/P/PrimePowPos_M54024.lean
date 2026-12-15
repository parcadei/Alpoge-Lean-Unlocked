module

public import P.ProjectiveOrderSumEqWeighted_M60514

@[expose] public section

open Filter Topology Polynomial
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.PrimePolynomials

variable {p : ℕ} [Fact p.Prime] {N : Finset (OnePoint (ZMod p))} {a a' : OnePoint (ZMod p) → ℕ}
  {f g : (ZMod p)[X]}

section valuation_extension_condition_2
theorem weighted_order_expand (a : OnePoint (ZMod p) → ℕ) (N : Finset (OnePoint (ZMod p))) (f g : (ZMod p)[X])
    (j : ℕ) : weighted_order_sum (fun v => p ^ j * a v) N (expand _ (p ^ j) f) (expand _ (p ^ j) g) =
      p ^ j * weighted_order_sum a N f g := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h := weighted_order_sum_expand (fun v => p ^ j * a v) N (expand _ (p ^ j) f) (expand _ (p ^ j) g)
    simp only [expand_expand, ← mul_assoc, ← pow_succ', ih] at h
    exact h

theorem rational_map_expand_prime_pow (f g : (ZMod p)[X]) (j : ℕ) :
    rational_map_apply (expand _ (p ^ j) f) (expand _ (p ^ j) g) = rational_map_apply f g := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ', ← expand_expand, ← expand_expand, rational_map_expand_prime, ih]

theorem reconstruction_expand_prime_power (ha : ∀ v, Even (a v)) (h : local_reconstruction_condition a N f g) (j : ℕ) :
    local_reconstruction_condition (fun v => p ^ j * a v) N (expand _ (p ^ j) f) (expand _ (p ^ j) g) := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    have h := reconstruction_expand_prime (fun v => (ha v).mul_left (p ^ j)) ih
    simp only [expand_expand, ← mul_assoc, ← pow_succ'] at h
    exact h

theorem projective_order_sum_scale (ha : ∀ v, Even (a v)) (j : ℕ) : projective_order_sum (fun v => p ^ j * a v) N = p ^ j * projective_order_sum a N := by
  obtain ⟨f, g, h, -⟩ := exists_local_reconstruction_chart a ha N
  rw [projective_order_sum_eq_weighted (reconstruction_expand_prime_power ha h j), weighted_order_expand, projective_order_sum_eq_weighted h]
end valuation_extension_condition_2

section scaled_space
theorem prime_pow_pos (e : ℕ) : (0 : ℝ) < (p : ℝ) ^ e := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) e

theorem normalized_diff_le_sum {x y : ℤ} {e j : ℕ}
    (h : |x - p ^ j * y| ≤ ∑ v ∈ N, |(a' v : ℤ) - ((p ^ j * a v : ℕ) : ℤ)|) :
    |(x : ℝ) / p ^ (e + j) - y / p ^ e| ≤ ∑ v ∈ N, |(a' v : ℝ) / p ^ (e + j) - a v / p ^ e| := by
  have he := prime_pow_pos (p := p) e
  have hj := prime_pow_pos (p := p) j
  have hs : ∀ s t : ℝ, |s / p ^ (e + j) - t / p ^ e| = |s - p ^ j * t| / p ^ (e + j) := fun s t => by
    rw [← abs_of_pos (prime_pow_pos (p := p) (e + j)), ← abs_div, abs_of_pos (prime_pow_pos (p := p) (e + j)), pow_add]
    congr 1
    field_simp
  simp only [hs, ← Finset.sum_div]
  refine div_le_div_of_nonneg_right ?_ (prime_pow_pos _).le
  exact_mod_cast h

theorem normalized_projective_order_sub_le (ha : ∀ v, Even (a v)) (ha' : ∀ v, Even (a' v)) (e j : ℕ) :
    |(projective_order_sum a' N : ℝ) / p ^ (e + j) - projective_order_sum a N / p ^ e| ≤
      ∑ v ∈ N, |(a' v : ℝ) / p ^ (e + j) - a v / p ^ e| := by
  refine normalized_diff_le_sum ?_
  rw [← projective_order_sum_scale ha j]
  exact projective_order_sum_difference_bound ha' fun v => (ha v).mul_left _

theorem normalized_weighted_order_sub_le (a a' : OnePoint (ZMod p) → ℕ) (f g : (ZMod p)[X]) (e j : ℕ) :
    |(weighted_order_sum a' N (expand _ (p ^ j) f) (expand _ (p ^ j) g) : ℝ) / p ^ (e + j) - weighted_order_sum a N f g / p ^ e| ≤
      ∑ v ∈ N, |(a' v : ℝ) / p ^ (e + j) - a v / p ^ e| := by
  refine normalized_diff_le_sum ?_
  rw [← weighted_order_expand]
  exact abs_weighted_order_sum_sub_le _ _ N _ _
end scaled_space

section Weights
variable (ω : OnePoint (ZMod p) → ℝ≥0)

omit [Fact p.Prime] in
theorem weight_even (e : ℕ) (v : OnePoint (ZMod p)) : Even (wt p ω e v) := even_two_mul _

theorem finsupp_weight_bound (e : ℕ) (v : OnePoint (ZMod p)) : (wt p ω e v : ℝ) / p ^ e ≤ ω v := by
  have h : ((⌊(p : ℝ≥0) ^ e * ω v / 2⌋₊ : ℝ≥0) : ℝ) ≤ ((p : ℝ≥0) ^ e * ω v / 2 : ℝ≥0) :=
    NNReal.coe_le_coe.2 (Nat.floor_le zero_le)
  rw [div_le_iff₀ (prime_pow_pos e), wt]
  push_cast at h ⊢
  linarith

theorem weight_sub_le_normalized_weight (e : ℕ) (v : OnePoint (ZMod p)) : (ω v : ℝ) - 2 / p ^ e ≤ (wt p ω e v : ℝ) / p ^ e := by
  have h : (((p : ℝ≥0) ^ e * ω v / 2 : ℝ≥0) : ℝ) < ((⌊(p : ℝ≥0) ^ e * ω v / 2⌋₊ + 1 : ℝ≥0) : ℝ) :=
    NNReal.coe_lt_coe.2 (Nat.lt_floor_add_one _)
  rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ (prime_pow_pos e), wt]
  push_cast at h ⊢
  linarith

theorem tendsto_div_qparam_pow (c : ℝ) : Tendsto (fun e : ℕ => c / (p : ℝ) ^ e) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop
    (tendsto_pow_atTop_atTop_of_one_lt (Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt))

theorem tendsto_normalized_weight (v : OnePoint (ZMod p)) : Tendsto (fun e => (wt p ω e v : ℝ) / p ^ e) atTop (𝓝 (ω v)) := by
  have h : Tendsto (fun e : ℕ => (ω v : ℝ) - 2 / p ^ e) atTop (𝓝 (ω v)) := by
    simpa using tendsto_const_nhds.sub (tendsto_div_qparam_pow (p := p) 2)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le h tendsto_const_nhds (fun e => weight_sub_le_normalized_weight ω e v) fun e => finsupp_weight_bound ω e v

omit [Fact p.Prime] in
theorem differential_height_mul (e : ℕ) : wt p (fun v => p * ω v) e = wt p ω (e + 1) := by
  funext v
  simp only [wt, pow_succ, mul_assoc]

theorem tendsto_normalized_shift (e : ℕ) : Tendsto (fun j => e + j) atTop atTop :=
  tendsto_atTop_mono (fun j => Nat.le_add_left j e) tendsto_id

theorem tendsto_sum_weight_errors (c : OnePoint (ZMod p) → ℝ) (e : ℕ) :
    Tendsto (fun j => ∑ v ∈ N, |(wt p ω (e + j) v : ℝ) / p ^ (e + j) - c v|) atTop
      (𝓝 (∑ v ∈ N, |(ω v : ℝ) - c v|)) := by
  refine tendsto_finsetSum _ fun v _ => Tendsto.abs (Tendsto.sub_const ?_ _)
  exact (tendsto_normalized_weight ω v).comp (tendsto_normalized_shift e)

theorem tendsto_normalized_weight_distance (ω' : OnePoint (ZMod p) → ℝ≥0) :
    Tendsto (fun e => ∑ v ∈ N, |(wt p ω e v : ℝ) / p ^ e - (wt p ω' e v : ℝ) / p ^ e|) atTop
      (𝓝 (∑ v ∈ N, |(ω v : ℝ) - ω' v|)) :=
  tendsto_finsetSum _ fun v _ => ((tendsto_normalized_weight ω v).sub (tendsto_normalized_weight ω' v)).abs
end Weights

section Limit
variable (ω : OnePoint (ZMod p) → ℝ≥0)

theorem exists_limit_normalized_projective_order (N : Finset (OnePoint (ZMod p))) :
    ∃ δ : ℝ≥0, Tendsto (fun e => (projective_order_sum (wt p ω e) N : ℝ) / p ^ e) atTop (𝓝 δ) := by
  have hc : CauchySeq fun e => (projective_order_sum (wt p ω e) N : ℝ) / p ^ e := by
    refine cauchySeq_of_le_tendsto_0' (fun e => (N.card * 2 : ℝ) / p ^ e) (fun e m hm => ?_) (tendsto_div_qparam_pow _)
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [dist_comm, Real.dist_eq]
    refine (normalized_projective_order_sub_le (weight_even ω e) (weight_even ω (e + j)) e j).trans ?_
    rw [mul_div_assoc, ← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun v _ => abs_le.2 ?_
    have h2 : (2 : ℝ) / p ^ (e + j) ≤ 2 / p ^ e :=
      div_le_div_of_nonneg_left zero_le_two (prime_pow_pos e)
        (pow_le_pow_right₀ (Nat.one_le_cast.2 (Fact.out : p.Prime).one_le) hm)
    constructor <;> linarith [finsupp_weight_bound ω e v, weight_sub_le_normalized_weight ω e v, finsupp_weight_bound ω (e + j) v, weight_sub_le_normalized_weight ω (e + j) v]
  obtain ⟨δ, hδ⟩ := cauchySeq_tendsto_of_complete hc
  have h0 : 0 ≤ δ := by
    refine ge_of_tendsto' hδ fun e => div_nonneg ?_ (prime_pow_pos e).le
    obtain ⟨f, g, h, h0⟩ := exists_local_reconstruction_chart _ (weight_even ω e) N
    rw [projective_order_sum_eq_weighted h]
    exact_mod_cast h0
  exact ⟨⟨δ, h0⟩, hδ⟩

theorem eventually_rational_map_eq_1 (h : IsCoprime f g) {e : ℕ}
    (hlt : ∑ v ∈ N, |(ω v : ℝ) - a v / p ^ e| < weighted_order_sum a N f g / p ^ e) {F G : ℕ → (ZMod p)[X]}
    (hFG : ∀ m, local_reconstruction_condition (wt p ω m) N (F m) (G m)) : ∀ᶠ m in atTop, rational_map_apply (F m) (G m) = rational_map_apply f g := by
  obtain ⟨j₀, degree_budget⟩ := eventually_atTop.1 ((tendsto_sum_weight_errors ω _ e).eventually_lt_const hlt)
  refine eventually_atTop.2 ⟨e + j₀, fun m hm => ?_⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (le_self_add.trans hm)
  have h1 := degree_budget j (by omega)
  have h2 := (abs_le.1 (normalized_weighted_order_sub_le (N := N) a (wt p ω (e + j)) f g e j)).1
  have h3 : (0 : ℝ) < (weighted_order_sum (wt p ω (e + j)) N (expand _ (p ^ j) f) (expand _ (p ^ j) g) : ℝ) / p ^ (e + j) := by
    linarith
  rw [← rational_map_expand_prime_pow f g j]
  refine rational_map_eq_of_positive_order (weight_even ω _) (hFG _) (h.map (expand (ZMod p) (p ^ j)).toRingHom) ?_
  exact_mod_cast (div_pos_iff_of_pos_right (prime_pow_pos _)).1 h3

theorem eventually_rational_map_eq {δ : ℝ} (hδ : Tendsto (fun e => (projective_order_sum (wt p ω e) N : ℝ) / p ^ e) atTop (𝓝 δ))
    (h0 : 0 < δ) : ∃ φ, ∀ F G : ℕ → (ZMod p)[X], (∀ m, local_reconstruction_condition (wt p ω m) N (F m) (G m)) →
      ∀ᶠ m in atTop, rational_map_apply (F m) (G m) = φ := by
  have hz : Tendsto (fun e => ∑ v ∈ N, |(ω v : ℝ) - wt p ω e v / p ^ e|) atTop (𝓝 0) := by
    simpa [abs_sub_comm] using tendsto_sum_weight_errors (N := N) ω (fun v => ω v) 0
  obtain ⟨e, he⟩ := (hz.eventually_lt hδ h0).exists
  obtain ⟨f, g, h, -⟩ := exists_local_reconstruction_chart _ (weight_even ω e) N
  rw [projective_order_sum_eq_weighted h] at he
  exact ⟨rational_map_apply f g, fun F G hFG => eventually_rational_map_eq_1 ω h.1 he hFG⟩

theorem exists_local_reconstruction_polynomials (N : Finset (OnePoint (ZMod p))) :
    ∃ F G : ℕ → (ZMod p)[X], ∀ m, local_reconstruction_condition (wt p ω m) N (F m) (G m) := by
  choose F G h _ using fun m => exists_local_reconstruction_chart _ (weight_even ω m) N
  exact ⟨F, G, h⟩
end Limit

end Ari_102.PrimeLocalAnalysis.PrimePolynomials
