module
public import P.ExistsScaledComparisonMaps_M34018
public import P.NormKroneckerEqMul_M21198

@[expose] public section

open Filter Topology Polynomial
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.Filter

open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.PrimeLocalAnalysis.PolynomialEvaluation_2

namespace PrimePolynomial

theorem min_reflection_le_center (a b : ℤ) : min a (2 * b - a) ≤ b := by
  rcases le_total a b with h | h
  · exact min_le_of_left_le h
  · exact min_le_of_right_le (by linarith)

section Field

variable {k : Type} [Field k]

theorem weighted_order_le_sum_sub_twice_index (a : OnePoint k → ℕ) (N : Finset (OnePoint k)) (f g : k[X]) :
    weighted_order_sum a N f g ≤ ∑ v ∈ N, (a v : ℤ) - 2 * (polynomial_pair_index f g : ℤ) := by
  have h : ∑ v ∈ N, submodule_le_of_prime_scale (a v) v v f g ≤ ∑ v ∈ N, (a v : ℤ) :=
    Finset.sum_le_sum fun v _ => local_order_le_cutoff (a v) v v f g
  show ∑ v ∈ N, submodule_le_of_prime_scale (a v) (id v) (id v) f g - 2 * (polynomial_pair_index f g : ℤ) ≤ _
  exact sub_le_sub_right h _

theorem exists_local_reconstruction_1 (a : OnePoint k → ℕ) (N : Finset (OnePoint k)) :
    ∃ f g : k[X], local_reconstruction_condition a N f g := by
  classical
  obtain ⟨m, ⟨f, g, hfg, rfl⟩, hm⟩ :=
    Int.exists_greatest_of_bdd (P := fun z => ∃ f g : k[X], IsCoprime f g ∧ weighted_order_sum a N f g = z)
      ⟨∑ v ∈ N, (a v : ℤ), by
        rintro z ⟨f, g, -, rfl⟩
        have h1 := weighted_order_le_sum_sub_twice_index a N f g
        have h2 : (0 : ℤ) ≤ (polynomial_pair_index f g : ℤ) := by positivity
        linarith⟩
      ⟨_, 1, 0, isCoprime_one_left, rfl⟩
  exact ⟨f, g, hfg, fun f' g' h' => hm _ ⟨f', g', h', rfl⟩⟩

theorem weighted_order_le_twice_weight_sub_sum (a : OnePoint k → ℕ) {N : Finset (OnePoint k)} (hN : N.Nonempty)
    {f g : k[X]} (h : IsCoprime f g) (hD : polynomial_pair_index f g = 0) :
    ∃ v ∈ N, weighted_order_sum a N f g ≤ 2 * (a v : ℤ) - ∑ u ∈ N, (a u : ℤ) := by
  classical
  have eva_108 : ∀ u, projective_polynomial_combination u f g ≠ 0 → submodule_le_of_prime_scale (a u) u u f g ≤ -(a u : ℤ) := by
    intro u hu
    rw [projective_combination_degree_bound _ _ _ hu]
    have h1 := finite_place_order_le hu (nat_degree_projective_combination_le_1 u f g) u
    have h2 : (finite_place_order u (polynomial_pair_index f g) (projective_polynomial_combination u f g) : ℤ) ≤ 0 := by
      have : finite_place_order u (polynomial_pair_index f g) (projective_polynomial_combination u f g) = 0 := by omega
      rw [this]; rfl
    exact min_le_of_right_le (by linarith)
  have weight_difference_bound : weighted_order_sum a N f g = ∑ u ∈ N, submodule_le_of_prime_scale (a u) u u f g := by
    show ∑ u ∈ N, submodule_le_of_prime_scale (a u) (id u) (id u) f g - 2 * (polynomial_pair_index f g : ℤ) = _
    rw [hD]; simp
  by_cases hz : ∃ v ∈ N, projective_polynomial_combination v f g = 0
  · obtain ⟨v, wed_100, height_cons_one_le_sum⟩ := hz
    refine ⟨v, wed_100, ?_⟩
    rw [weight_difference_bound]
    have hs : ∑ u ∈ N, submodule_le_of_prime_scale (a u) u u f g ≤
        ∑ u ∈ N, ((if u = v then 2 * (a u : ℤ) else 0) - (a u : ℤ)) := by
      refine Finset.sum_le_sum fun u _ => ?_
      split_ifs with huv
      · have := local_order_le_cutoff (a u) u u f g
        linarith
      · have := eva_108 u fun h0 => huv (projective_zero_unique h h0 height_cons_one_le_sum)
        linarith
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq', if_pos wed_100] at hs
    exact hs
  · push_neg at hz
    obtain ⟨v, wed_100⟩ := hN
    refine ⟨v, wed_100, ?_⟩
    rw [weight_difference_bound]
    have hs : ∑ u ∈ N, submodule_le_of_prime_scale (a u) u u f g ≤ ∑ u ∈ N, -(a u : ℤ) :=
      Finset.sum_le_sum fun u hu => eva_108 u (hz u hu)
    rw [Finset.sum_neg_distrib] at hs
    have : (0 : ℤ) ≤ a v := Int.natCast_nonneg _
    linarith

end Field

variable {p : ℕ} [Fact p.Prime]

theorem weighted_order_le_prime_power_and_sum (a : OnePoint (ZMod p) → ℕ) {N : Finset (OnePoint (ZMod p))} (h3 : N.card = 3)
    {f g : (ZMod p)[X]} (h : IsCoprime f g) (hD : polynomial_pair_index f g ≠ 0) :
    ∃ i : ℕ, weighted_order_sum a N f g ≤ (p : ℤ) ^ i ∧ weighted_order_sum a N f g ≤ ∑ v ∈ N, (a v : ℤ) - 2 * (p : ℤ) ^ i := by
  classical
  have hl : ∀ v, projective_polynomial_combination v f g ≠ 0 := fun v h0 => hD (pair_index_zero_of_combination_zero h h0)
  have weight_difference_bound : weighted_order_sum a N f g = ∑ v ∈ N, min (a v : ℤ) (2 * (finite_place_order v (polynomial_pair_index f g) (projective_polynomial_combination v f g) : ℤ) - a v) -
      2 * (polynomial_pair_index f g : ℤ) := by
    show ∑ v ∈ N, submodule_le_of_prime_scale (a v) (id v) (id v) f g - 2 * (polynomial_pair_index f g : ℤ) = _
    congr 1
    exact Finset.sum_congr rfl fun v _ => projective_combination_degree_bound _ _ _ (hl v)
  rw [weight_difference_bound]
  obtain ⟨i, f₀, g₀, rfl, rfl, hc, hW⟩ := siegel_family_monic_estimate h hD
  have h_loc_8654 : polynomial_pair_index f₀ g₀ ≠ 0 := by
    intro h0; apply hD; rw [polynomial_pair_index_pow, h0, mul_zero]
  refine ⟨i, ?_⟩
  simp_rw [finite_place_order_frobenius hc h_loc_8654 i, polynomial_pair_index_pow]
  have h_loc_1282 := sum_projective_orders_bound hW N
  rw [h3] at h_loc_1282
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp h3
  simp only [Finset.sum_insert (show x ∉ ({y, z} : Finset _) by simp [hxy, hxz]),
    Finset.sum_insert (show y ∉ ({z} : Finset _) by simp [hyz]), Finset.sum_singleton] at h_loc_1282 ⊢
  push_cast
  have tan_101 : (0 : ℤ) ≤ (p : ℤ) ^ i := by positivity
  generalize finite_place_order x (polynomial_pair_index f₀ g₀) (projective_polynomial_combination x f₀ g₀) = o₁ at h_loc_1282 ⊢
  generalize finite_place_order y (polynomial_pair_index f₀ g₀) (projective_polynomial_combination y f₀ g₀) = o₂ at h_loc_1282 ⊢
  generalize finite_place_order z (polynomial_pair_index f₀ g₀) (projective_polynomial_combination z f₀ g₀) = residue_measure_scale at h_loc_1282 ⊢
  generalize polynomial_pair_index f₀ g₀ = D at h_loc_1282 h_loc_8654 ⊢
  generalize (p : ℤ) ^ i = q at tan_101 ⊢
  have hs : (o₁ : ℤ) + o₂ + residue_measure_scale ≤ 2 * D + 1 := by omega
  have hD1 : (1 : ℤ) ≤ D := by omega
  have hqs := mul_le_mul_of_nonneg_left hs tan_101
  have h_le_7266 := mul_le_mul_of_nonneg_left hD1 tan_101
  have m₁ := min_reflection_le_center (a x : ℤ) (q * o₁)
  have m₂ := min_reflection_le_center (a y : ℤ) (q * o₂)
  have m₃ := min_reflection_le_center (a z : ℤ) (q * residue_measure_scale)
  have n₁ := min_le_left (a x : ℤ) (2 * (q * o₁) - a x)
  have n₂ := min_le_left (a y : ℤ) (2 * (q * o₂) - a y)
  have n₃ := min_le_left (a z : ℤ) (2 * (q * residue_measure_scale) - a z)
  constructor <;> nlinarith

theorem coprime_weighted_order_bound {N : Finset (OnePoint (ZMod p))} (hN : N.card = 3) {ω : OnePoint (ZMod p) → ℝ≥0}
    (hsum : ∑ v ∈ N, ω v ≤ 1) (h_loc_16003 : ∀ v ∈ N, 2 * ω v ≤ ∑ u ∈ N, ω u) (e : ℕ) {f g : (ZMod p)[X]}
    (h : IsCoprime f g) : (weighted_order_sum (wt p ω e) N f g : ℝ) ≤ 1 / p * (p : ℝ) ^ e + 6 := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have hp0 : (0 : ℝ) < p := by linarith
  have hpe : (0 : ℝ) < (p : ℝ) ^ e := pow_pos hp0 e
  have analytic_polynomial_condition_of_special_linear : 0 ≤ 1 / (p : ℝ) * (p : ℝ) ^ e := by positivity
  have h_mem_1513 : ∑ v ∈ N, (ω v : ℝ) ≤ 1 := by exact_mod_cast hsum
  have height_linear_forms_le : ∑ v ∈ N, (wt p ω e v : ℝ) ≤ (p : ℝ) ^ e * ∑ v ∈ N, (ω v : ℝ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun v _ => generated_le_of_subset p (ω v) e
  have hlo : (p : ℝ) ^ e * ∑ v ∈ N, (ω v : ℝ) ≤ ∑ v ∈ N, (wt p ω e v : ℝ) + 6 := by
    have hs : ∑ v ∈ N, (p : ℝ) ^ e * (ω v : ℝ) ≤ ∑ v ∈ N, ((wt p ω e v : ℝ) + 2) :=
      Finset.sum_le_sum fun v _ => (scaled_weight_lt_approximation_plus_two p (ω v) e).le
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, hN] at hs
    norm_num at hs
    linarith
  by_cases hD : polynomial_pair_index f g = 0
  · obtain ⟨v, wed_100, hle⟩ :=
      weighted_order_le_twice_weight_sub_sum (wt p ω e) (Finset.card_pos.mp (by rw [hN]; norm_num)) h hD
    have h_loc_46 : (weighted_order_sum (wt p ω e) N f g : ℝ) ≤ 2 * (wt p ω e v : ℝ) - ∑ u ∈ N, (wt p ω e u : ℝ) := by
      exact_mod_cast hle
    have hv1 : (wt p ω e v : ℝ) ≤ (p : ℝ) ^ e * ω v := generated_le_of_subset p (ω v) e
    have ht : 2 * (ω v : ℝ) ≤ ∑ u ∈ N, (ω u : ℝ) := by exact_mod_cast h_loc_16003 v wed_100
    have ht' := mul_le_mul_of_nonneg_left ht hpe.le
    linarith
  · obtain ⟨i, h1, h2⟩ := weighted_order_le_prime_power_and_sum (wt p ω e) hN h hD
    have h_loc_25080 : (weighted_order_sum (wt p ω e) N f g : ℝ) ≤ (p : ℝ) ^ i := by exact_mod_cast h1
    have h_loc_3341 : (weighted_order_sum (wt p ω e) N f g : ℝ) ≤ ∑ v ∈ N, (wt p ω e v : ℝ) - 2 * (p : ℝ) ^ i := by
      exact_mod_cast h2
    rcases lt_or_ge i e with hi | hi
    · have hpi : (p : ℝ) ^ i * p ≤ (p : ℝ) ^ e := by
        rw [← pow_succ]; exact pow_le_pow_right₀ hp1 hi
      have h3 : (p : ℝ) ^ i ≤ 1 / p * (p : ℝ) ^ e := by
        rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hp0]; linarith
      linarith
    · have hpi : (p : ℝ) ^ e ≤ (p : ℝ) ^ i := pow_le_pow_right₀ hp1 hi
      have h3 := mul_le_mul_of_nonneg_left h_mem_1513 hpe.le
      linarith

end PrimePolynomial

open PrimePolynomial

variable {p : ℕ} [Fact p.Prime]

theorem projective_weight_sum_le_inv (hp : 7 ≤ p) {N : Finset (OnePoint (ZMod p))} (hN : N.card = 3)
    {ω : OnePoint (ZMod p) → ℝ≥0} (hsum : ∑ v ∈ N, ω v ≤ 1) (h_loc_16003 : ∀ v ∈ N, 2 * ω v ≤ ∑ u ∈ N, ω u) :
    (projective_weight_sum_2 N ω : ℝ) ≤ 1 / p := by
  have h_loc_2824 : ∀ e, ∃ f g : (ZMod p)[X], local_reconstruction_condition (wt p ω e) N f g := fun e => exists_local_reconstruction_1 _ N
  choose f g hfg using h_loc_2824
  have hlim := (tendsto_normalized_polynomial_count N ω f g hfg).1
  have hR : Tendsto (fun e : ℕ => 1 / (p : ℝ) + 6 / (p : ℝ) ^ e) atTop (𝓝 (1 / (p : ℝ))) := by
    have := (tendsto_const_nhds : Tendsto (fun _ : ℕ => 1 / (p : ℝ)) atTop (𝓝 (1 / (p : ℝ)))).add
      (tendsto_div_qparam_pow (p := p) 6)
    rwa [add_zero] at this
  refine le_of_tendsto_of_tendsto' hlim hR fun e => ?_
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hpe : (0 : ℝ) < (p : ℝ) ^ e := pow_pos hp0 e
  have hb := coprime_weighted_order_bound hN hsum h_loc_16003 e (hfg e).1
  rw [div_le_iff₀ hpe, add_mul, div_mul_cancel₀ (6 : ℝ) hpe.ne']
  linarith

end ExtendedRiemannHypothesis_1.Filter
