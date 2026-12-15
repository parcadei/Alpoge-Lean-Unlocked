module
public import P.ProjectiveOrderSumEqWeighted_M60514

@[expose] public section

open Filter Topology Polynomial
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.PrimePolynomials

variable {p : ℕ} [Fact p.Prime] {N : Finset (OnePoint (ZMod p))} {a a' : OnePoint (ZMod p) → ℕ}
  {f g : (ZMod p)[X]}

private theorem exists_local_reconstruction_2 {k : Type} [Field k] (a : OnePoint k → ℕ) (N : Finset (OnePoint k)) :
    ∃ f g : k[X], local_reconstruction_condition a N f g := by
  set S := {x | ∃ f g : k[X], IsCoprime f g ∧ weighted_order_sum a N f g = x}
  have eva_108 : S.Nonempty := ⟨_, 1, 0, isCoprime_one_left, rfl⟩
  have noe_100 : BddAbove S := ⟨_, by rintro _ ⟨f, g, -, rfl⟩; exact weighted_order_sum_le_sum a N f g⟩
  obtain ⟨f, g, hc, hfg⟩ := Int.csSup_mem eva_108 noe_100
  exact ⟨f, g, hc, fun f' g' h' => hfg ▸ le_csSup noe_100 ⟨f', g', h', rfl⟩⟩

section valuation_extension_condition_2
theorem weighted_order_expand (a : OnePoint (ZMod p) → ℕ) (N : Finset (OnePoint (ZMod p))) (f g : (ZMod p)[X])
    (j : ℕ) : weighted_order_sum (fun v => p ^ j * a v) N (expand _ (p ^ j) f) (expand _ (p ^ j) g) =
      p ^ j * weighted_order_sum a N f g := by
  induction j with
  | zero => simp [expand_one]
  | succ j ih => simp [pow_succ', mul_assoc, expand_mul, weighted_order_sum_expand, ih]

theorem rational_map_expand_prime_pow (f g : (ZMod p)[X]) (j : ℕ) :
    rational_map_apply (expand _ (p ^ j) f) (expand _ (p ^ j) g) = rational_map_apply f g := by
  induction j with
  | zero => simp [expand_one]
  | succ j ih => simp [pow_succ', expand_mul, rational_map_expand_prime, ih]

theorem reconstruction_expand_prime_power (ha : ∀ v, Even (a v)) (h : local_reconstruction_condition a N f g) (j : ℕ) :
    local_reconstruction_condition (fun v => p ^ j * a v) N (expand _ (p ^ j) f) (expand _ (p ^ j) g) := by
  induction j with
  | zero => simpa [expand_one] using h
  | succ j ih => simpa [pow_succ', mul_assoc, expand_mul] using reconstruction_expand_prime (fun v => (ha v).mul_left _) ih

theorem projective_order_sum_scale (ha : ∀ v, Even (a v)) (j : ℕ) : projective_order_sum (fun v => p ^ j * a v) N = p ^ j * projective_order_sum a N := by
  obtain ⟨f, g, h⟩ := exists_local_reconstruction_2 a N
  rw [projective_order_sum_eq_weighted (reconstruction_expand_prime_power ha h j), projective_order_sum_eq_weighted h, weighted_order_expand]
end valuation_extension_condition_2

section scaled_space
theorem prime_pow_pos (e : ℕ) : (0 : ℝ) < (p : ℝ) ^ e := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) e

theorem normalized_diff_le_sum {x y : ℤ} {e j : ℕ}
    (h : |x - p ^ j * y| ≤ ∑ v ∈ N, |(a' v : ℤ) - ((p ^ j * a v : ℕ) : ℤ)|) :
    |(x : ℝ) / p ^ (e + j) - y / p ^ e| ≤ ∑ v ∈ N, |(a' v : ℝ) / p ^ (e + j) - a v / p ^ e| := by
  have hP := prime_pow_pos (p := p) (e + j)
  have key : ∀ u w : ℝ, u / p ^ (e + j) - w / p ^ e = (u - p ^ j * w) / p ^ (e + j) := fun u w => by
    rw [pow_add]; field_simp [(prime_pow_pos (p := p) e).ne', (prime_pow_pos (p := p) j).ne']
  simp_rw [key, abs_div, abs_of_pos hP, ← Finset.sum_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) hP.le

theorem normalized_projective_order_sub_le (ha : ∀ v, Even (a v)) (ha' : ∀ v, Even (a' v)) (e j : ℕ) :
    |(projective_order_sum a' N : ℝ) / p ^ (e + j) - projective_order_sum a N / p ^ e| ≤
      ∑ v ∈ N, |(a' v : ℝ) / p ^ (e + j) - a v / p ^ e| := by
  apply normalized_diff_le_sum
  rw [← projective_order_sum_scale ha j]
  exact projective_order_sum_difference_bound ha' fun v => (ha v).mul_left _

theorem normalized_weighted_order_sub_le (a a' : OnePoint (ZMod p) → ℕ) (f g : (ZMod p)[X]) (e j : ℕ) :
    |(weighted_order_sum a' N (expand _ (p ^ j) f) (expand _ (p ^ j) g) : ℝ) / p ^ (e + j) - weighted_order_sum a N f g / p ^ e| ≤
      ∑ v ∈ N, |(a' v : ℝ) / p ^ (e + j) - a v / p ^ e| := by
  apply normalized_diff_le_sum
  rw [← weighted_order_expand]
  unfold weighted_order_sum weighted_order_difference
  rw [sub_sub_sub_cancel_right, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v _ => ?_)
  unfold submodule_le_of_prime_scale
  split_ifs
  · exact le_rfl
  refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
  rw [sub_sub_sub_cancel_left, abs_sub_comm (_ : ℤ), max_self]
end scaled_space

section Weights
variable (ω : OnePoint (ZMod p) → ℝ≥0)

omit [Fact p.Prime] in
theorem weight_even (e : ℕ) (v : OnePoint (ZMod p)) : Even (wt p ω e v) := even_two_mul _

omit [Fact p.Prime] in
private theorem weight_rounding_bounds (e : ℕ) (v : OnePoint (ZMod p)) :
    (wt p ω e v : ℝ) ≤ p ^ e * ω v ∧ (p : ℝ) ^ e * ω v < wt p ω e v + 2 := by
  have h1 := NNReal.coe_le_coe.mpr (Nat.floor_le (show (0 : ℝ≥0) ≤ (p : ℝ≥0) ^ e * ω v / 2 from zero_le))
  have h2 := NNReal.coe_lt_coe.mpr (Nat.lt_floor_add_one ((p : ℝ≥0) ^ e * ω v / 2))
  push_cast at h1 h2
  unfold wt; push_cast; constructor <;> linarith

theorem finsupp_weight_bound (e : ℕ) (v : OnePoint (ZMod p)) : (wt p ω e v : ℝ) / p ^ e ≤ ω v := by
  rw [div_le_iff₀ (prime_pow_pos e)]; linarith [(weight_rounding_bounds ω e v).1]

theorem weight_sub_le_normalized_weight (e : ℕ) (v : OnePoint (ZMod p)) : (ω v : ℝ) - 2 / p ^ e ≤ (wt p ω e v : ℝ) / p ^ e := by
  rw [le_div_iff₀ (prime_pow_pos e), sub_mul, div_mul_cancel₀ _ (prime_pow_pos e).ne']
  linarith [(weight_rounding_bounds ω e v).2]

theorem tendsto_div_qparam_pow (c : ℝ) : Tendsto (fun e : ℕ => c / (p : ℝ) ^ e) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast (Fact.out : p.Prime).one_lt))

theorem tendsto_normalized_weight (v : OnePoint (ZMod p)) : Tendsto (fun e => (wt p ω e v : ℝ) / p ^ e) atTop (𝓝 (ω v)) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using tendsto_const_nhds.sub (tendsto_div_qparam_pow (p := p) 2))
    tendsto_const_nhds (weight_sub_le_normalized_weight ω · v) (finsupp_weight_bound ω · v)

omit [Fact p.Prime] in
theorem differential_height_mul (e : ℕ) : wt p (fun v => p * ω v) e = wt p ω (e + 1) := by
  funext v; simp only [wt, pow_succ, mul_assoc]

theorem tendsto_normalized_shift (e : ℕ) : Tendsto (fun j => e + j) atTop atTop :=
  tendsto_atTop_mono (fun j => Nat.le_add_left j e) tendsto_id

theorem tendsto_sum_weight_errors (c : OnePoint (ZMod p) → ℝ) (e : ℕ) :
    Tendsto (fun j => ∑ v ∈ N, |(wt p ω (e + j) v : ℝ) / p ^ (e + j) - c v|) atTop
      (𝓝 (∑ v ∈ N, |(ω v : ℝ) - c v|)) :=
  tendsto_finsetSum N fun v _ => (((tendsto_normalized_weight ω v).comp (tendsto_normalized_shift e)).sub tendsto_const_nhds).abs

theorem tendsto_normalized_weight_distance (ω' : OnePoint (ZMod p) → ℝ≥0) :
    Tendsto (fun e => ∑ v ∈ N, |(wt p ω e v : ℝ) / p ^ e - (wt p ω' e v : ℝ) / p ^ e|) atTop
      (𝓝 (∑ v ∈ N, |(ω v : ℝ) - ω' v|)) :=
  tendsto_finsetSum N fun v _ => ((tendsto_normalized_weight ω v).sub (tendsto_normalized_weight ω' v)).abs
end Weights

section Limit
variable (ω : OnePoint (ZMod p) → ℝ≥0)

private theorem normalized_order_sum_dist_le (N : Finset (OnePoint (ZMod p))) {e m : ℕ} (hm : e ≤ m) :
    dist ((projective_order_sum (wt p ω m) N : ℝ) / p ^ m) (projective_order_sum (wt p ω e) N / p ^ e) ≤ N.card * (2 / p ^ e) := by
  rw [Real.dist_eq]
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hm
  refine (normalized_projective_order_sub_le (weight_even ω e) (weight_even ω _) e j).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ _ fun v _ => abs_sub_le_iff.2 ?_).trans_eq (nsmul_eq_mul _ _)
  have hle : 2 / (p : ℝ) ^ (e + j) ≤ 2 / p ^ e := by
    gcongr
    exacts [prime_pow_pos e, by exact_mod_cast (Fact.out : p.Prime).one_lt.le]
  constructor <;> linarith [finsupp_weight_bound ω (e + j) v, weight_sub_le_normalized_weight ω (e + j) v, finsupp_weight_bound ω e v, weight_sub_le_normalized_weight ω e v]

theorem exists_limit_normalized_projective_order (N : Finset (OnePoint (ZMod p))) :
    ∃ δ : ℝ≥0, Tendsto (fun e => (projective_order_sum (wt p ω e) N : ℝ) / p ^ e) atTop (𝓝 δ) := by
  have hc : CauchySeq fun e => (projective_order_sum (wt p ω e) N : ℝ) / p ^ e := by
    refine cauchySeq_of_le_tendsto_0 (fun e => 2 * (N.card * (2 / (p : ℝ) ^ e))) (fun n m e hn hm => ?_) ?_
    · rw [two_mul]
      exact (dist_triangle_right _ _ _).trans (add_le_add (normalized_order_sum_dist_le ω N hn) (normalized_order_sum_dist_le ω N hm))
    · simpa using ((tendsto_div_qparam_pow (p := p) 2).const_mul (N.card : ℝ)).const_mul 2
  obtain ⟨δ, hδ⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨⟨δ, ge_of_tendsto' hδ fun e => div_nonneg ?_ (prime_pow_pos e).le⟩, hδ⟩
  obtain ⟨f, g, h⟩ := exists_local_reconstruction_2 (wt p ω e) N
  exact_mod_cast projective_order_sum_eq_weighted h ▸ weighted_order_sum_nonneg (weight_even ω e) h

theorem eventually_rational_map_eq_1 (h : IsCoprime f g) {e : ℕ}
    (hlt : ∑ v ∈ N, |(ω v : ℝ) - a v / p ^ e| < weighted_order_sum a N f g / p ^ e) {F G : ℕ → (ZMod p)[X]}
    (hFG : ∀ m, local_reconstruction_condition (wt p ω m) N (F m) (G m)) : ∀ᶠ m in atTop, rational_map_apply (F m) (G m) = rational_map_apply f g := by
  obtain ⟨J, blo_104⟩ := eventually_atTop.1 ((tendsto_sum_weight_errors ω (fun v => (a v : ℝ) / p ^ e) e).eventually
    (gt_mem_nhds hlt))
  refine eventually_atTop.2 ⟨e + J, fun m hm => ?_⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (show e ≤ m by omega)
  have hd := (abs_le.1 (normalized_weighted_order_sub_le (N := N) a (wt p ω (e + j)) f g e j)).1
  have hpos := (div_pos_iff_of_pos_right (prime_pow_pos (e + j))).1 (by linarith [blo_104 j (by omega)])
  rw [rational_map_eq_of_positive_order (weight_even ω _) (hFG _) (by simpa using h.map (expand (ZMod p) (p ^ j)).toRingHom)
    (by exact_mod_cast hpos), rational_map_expand_prime_pow]

theorem eventually_rational_map_eq {δ : ℝ} (hδ : Tendsto (fun e => (projective_order_sum (wt p ω e) N : ℝ) / p ^ e) atTop (𝓝 δ))
    (h0 : 0 < δ) : ∃ φ, ∀ F G : ℕ → (ZMod p)[X], (∀ m, local_reconstruction_condition (wt p ω m) N (F m) (G m)) →
      ∀ᶠ m in atTop, rational_map_apply (F m) (G m) = φ := by
  obtain ⟨e, he1, intertwine_transformed_operator⟩ := ((hδ.eventually (lt_mem_nhds (half_lt_self h0))).and
    ((tendsto_div_qparam_pow (p := p) (N.card * 2)).eventually (gt_mem_nhds (half_pos h0)))).exists
  obtain ⟨f, g, hb⟩ := exists_local_reconstruction_2 (wt p ω e) N
  refine ⟨rational_map_apply f g, fun F G hFG => eventually_rational_map_eq_1 (a := wt p ω e) (e := e) ω hb.1 ?_ hFG⟩
  rw [projective_order_sum_eq_weighted hb] at he1
  have : ∑ v ∈ N, |(ω v : ℝ) - wt p ω e v / p ^ e| ≤ N.card * (2 / p ^ e) := by
    refine (Finset.sum_le_card_nsmul _ _ _ fun v _ => abs_sub_le_iff.2 ⟨?_, ?_⟩).trans_eq (nsmul_eq_mul _ _) <;>
      linarith [finsupp_weight_bound ω e v, weight_sub_le_normalized_weight ω e v, div_pos two_pos (prime_pow_pos (p := p) e)]
  rw [mul_div_assoc] at intertwine_transformed_operator; linarith

theorem exists_local_reconstruction_polynomials (N : Finset (OnePoint (ZMod p))) :
    ∃ F G : ℕ → (ZMod p)[X], ∀ m, local_reconstruction_condition (wt p ω m) N (F m) (G m) := by
  choose F G h using fun m => exists_local_reconstruction_2 (wt p ω m) N
  exact ⟨F, G, h⟩
end Limit

end Ari_102.PrimeLocalAnalysis.PrimePolynomials
