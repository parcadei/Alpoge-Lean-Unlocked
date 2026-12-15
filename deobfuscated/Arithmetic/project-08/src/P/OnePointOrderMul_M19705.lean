module
public import P.MatrixOrbitCondition_M22951
public import P.HeightAlgebraMap_M65979
public import P.ValuationAlgebraMap_M45196

@[expose] public section

namespace Corollaries_1.NumberFieldRamification

open AbcStatement_1 Corollaries_1 IsDedekindDomain NumberField Real Module

section ideal_growth_bound

variable {K : Type} [Field K] [NumberField K]

theorem valuation_eq_exp_neg_of_order_eq (v : HeightOneSpectrum (𝓞 K)) {x : K} (hx : x ≠ 0) :
    v.valuation K x = WithZero.exp (-finite_place_order v x) := by
  rw [finite_place_order, neg_neg, WithZero.exp_log]
  exact (Valuation.ne_zero_iff _).mpr hx

theorem one_point_order_mul (v : HeightOneSpectrum (𝓞 K)) {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    finite_place_order v (x * y) = finite_place_order v x + finite_place_order v y := by
  rw [finite_place_order, finite_place_order, finite_place_order, map_mul, WithZero.log_mul ((Valuation.ne_zero_iff _).mpr hx)
    ((Valuation.ne_zero_iff _).mpr hy)]
  ring

theorem finite_place_order_inv_1 (v : HeightOneSpectrum (𝓞 K)) (x : K) :
    finite_place_order v x⁻¹ = -finite_place_order v x := by
  rw [finite_place_order, finite_place_order, map_inv₀, WithZero.log_inv]

theorem finite_place_order_div (v : HeightOneSpectrum (𝓞 K)) {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    finite_place_order v (x / y) = finite_place_order v x - finite_place_order v y := by
  rw [div_eq_mul_inv, one_point_order_mul v hx (inv_ne_zero hy), finite_place_order_inv_1]
  ring

theorem finite_place_order_pow_3 (v : HeightOneSpectrum (𝓞 K)) {x : K} (hx : x ≠ 0) (n : ℕ) :
    finite_place_order v (x ^ n) = n * finite_place_order v x := by
  induction n with
  | zero => simp [finite_place_order]
  | succ n ih =>
    rw [pow_succ, one_point_order_mul v (pow_ne_zero _ hx) hx, ih]
    push_cast
    ring

theorem reduced_evaluation_eq_one_iff (v : HeightOneSpectrum (𝓞 K)) {x : K} (hx : x ≠ 0) :
    v.valuation K x = 1 ↔ finite_place_order v x = 0 := by
  rw [valuation_eq_exp_neg_of_order_eq v hx, ← WithZero.exp_zero, WithZero.exp_inj, neg_eq_zero]

theorem valuation_le_one_iff_of_lies_above (v : HeightOneSpectrum (𝓞 K)) {x : K} (hx : x ≠ 0) :
    v.valuation K x ≤ 1 ↔ 0 ≤ finite_place_order v x := by
  rw [valuation_eq_exp_neg_of_order_eq v hx, ← WithZero.exp_zero, WithZero.exp_le_exp, neg_nonpos]

theorem one_lt_valuation_div_iff (v : HeightOneSpectrum (𝓞 K)) {x : K} (hx : x ≠ 0) :
    1 < v.valuation K x ↔ finite_place_order v x < 0 := by
  rw [valuation_eq_exp_neg_of_order_eq v hx, ← WithZero.exp_zero, WithZero.exp_lt_exp, neg_pos]

theorem finite_place_order_nat_cast_nonneg (v : HeightOneSpectrum (𝓞 K)) {n : ℕ} (hn : n ≠ 0) :
    0 ≤ finite_place_order v (n : K) := by
  rw [← valuation_le_one_iff_of_lies_above v (Nat.cast_ne_zero.mpr hn)]
  have := v.valuation_le_one (K := K) (n : 𝓞 K)
  simpa using this

theorem min_order_le_order_sub_1 (v : HeightOneSpectrum (𝓞 K)) {x y : K} (hx : x ≠ 0)
    (hy : y ≠ 0) (hxy : x - y ≠ 0) : min (finite_place_order v x) (finite_place_order v y) ≤ finite_place_order v (x - y) := by
  have h := Valuation.map_sub (v.valuation K) x y
  rw [valuation_eq_exp_neg_of_order_eq v hx, valuation_eq_exp_neg_of_order_eq v hy, valuation_eq_exp_neg_of_order_eq v hxy] at h
  rcases le_max_iff.mp h with h | h <;> rw [WithZero.exp_le_exp] at h <;> omega


theorem finite_place_eq_norm_zpow (v : HeightOneSpectrum (𝓞 K)) {x : K} (hx : x ≠ 0) :
    FinitePlace.mk v x = (Ideal.absNorm v.asIdeal : ℝ) ^ (-finite_place_order v x) := by
  rw [FinitePlace.mk_apply, FinitePlace.norm_embedding', valuation_eq_exp_neg_of_order_eq v hx,
    WithZeroMulInt.toNNReal_neg_apply _ WithZero.exp_ne_zero]
  simp only [WithZero.exp, WithZero.unzero_coe, toAdd_ofAdd, zpow_neg]
  push_cast
  rfl

theorem log_abs_norm_pos_1 (v : HeightOneSpectrum (𝓞 K)) :
    0 < log (Ideal.absNorm v.asIdeal : ℝ) :=
  Real.log_pos (by exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v)

theorem pos_log_finite_place (v : HeightOneSpectrum (𝓞 K)) {x : K} (hx : x ≠ 0) :
    posLog (FinitePlace.mk v x) = max 0 (-(finite_place_order v x : ℝ)) * log (Ideal.absNorm v.asIdeal : ℝ) := by
  rw [finite_place_eq_norm_zpow v hx, Real.posLog, Real.log_zpow,
    max_mul_of_nonneg _ _ (log_abs_norm_pos_1 v).le, zero_mul]
  push_cast
  rfl

theorem log_finite_place (v : HeightOneSpectrum (𝓞 K)) {x : K} (hx : x ≠ 0) :
    log (FinitePlace.mk v x) = -(finite_place_order v x : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ) := by
  rw [finite_place_eq_norm_zpow v hx, Real.log_zpow]
  push_cast
  ring

theorem finite_place_eq_one_of_valuation_one (v : HeightOneSpectrum (𝓞 K)) {x : K} (hx : x ≠ 0)
    (h : v.valuation K x = 1) : FinitePlace.mk v x = 1 := by
  rw [finite_place_eq_norm_zpow v hx, (reduced_evaluation_eq_one_iff v hx).mp h, neg_zero, zpow_zero]

theorem finsum_finite_places_eq_sum (f : ℝ → ℝ) (hf : f 1 = 0) {x : K} (hx : x ≠ 0)
    (T : Finset (HeightOneSpectrum (𝓞 K))) (hT : ∀ v, v.valuation K x ≠ 1 → v ∈ T) :
    ∑ᶠ w : FinitePlace K, f (w x) = ∑ v ∈ T, f (FinitePlace.mk v x) := by
  rw [← finsum_comp_equiv FinitePlace.equivHeightOneSpectrum.symm]
  refine finsum_eq_sum_of_support_subset _ fun v wed_100 => ?_
  by_contra h
  exact wed_100 (by
    change f (FinitePlace.mk v x) = 0
    rw [finite_place_eq_one_of_valuation_one v hx (by by_contra h'; exact h (hT v h')), hf])

theorem finprod_finite_places_eq_prod {x : K} (hx : x ≠ 0)
    (T : Finset (HeightOneSpectrum (𝓞 K))) (hT : ∀ v, v.valuation K x ≠ 1 → v ∈ T) :
    ∏ᶠ w : FinitePlace K, w x = ∏ v ∈ T, FinitePlace.mk v x := by
  rw [← finprod_comp_equiv FinitePlace.equivHeightOneSpectrum.symm]
  refine finprod_eq_prod_of_mulSupport_subset _ fun v wed_100 => ?_
  by_contra h
  exact wed_100 (by
    change FinitePlace.mk v x = 1
    exact finite_place_eq_one_of_valuation_one v hx (by by_contra h'; exact h (hT v h')))

theorem sum_embeddings_eq_sum_infinite_places (f : ℝ → ℝ) (x : K) :
    ∑ σ : K →+* ℂ, f ‖σ x‖ = ∑ w : InfinitePlace K, (w.mult : ℝ) * f (w x) := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ (fun σ : K →+* ℂ => InfinitePlace.mk σ)]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.sum_congr rfl (g := fun _ => f (w x)), Finset.sum_const,
    InfinitePlace.card_filter_mk_eq, nsmul_eq_mul]
  intro σ hσ
  rw [← (Finset.mem_filter.mp hσ).2]
  rfl

theorem log_height_eq_sum_local_terms {x : K} (hx : x ≠ 0) (T : Finset (HeightOneSpectrum (𝓞 K)))
    (hT : ∀ v, v.valuation K x ≠ 1 → v ∈ T) :
    Height.logHeight₁ x = ∑ σ : K →+* ℂ, posLog ‖σ x‖ +
      ∑ v ∈ T, max 0 (-(finite_place_order v x : ℝ)) * log (Ideal.absNorm v.asIdeal : ℝ) := by
  rw [NumberField.logHeight₁_eq, sum_embeddings_eq_sum_infinite_places,
    finsum_finite_places_eq_sum posLog Real.posLog_one hx T hT]
  congr 1
  exact Finset.sum_congr rfl fun v _ => pos_log_finite_place v hx

theorem weighted_local_order_le_height {x : K} (hx : x ≠ 0) (T : Finset (HeightOneSpectrum (𝓞 K)))
    (hT : ∀ v, v.valuation K x ≠ 1 → v ∈ T) :
    ∑ v ∈ T, max 0 (finite_place_order v x : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ) ≤
      finrank ℚ K * ht x := by
  have hT' : ∀ v, v.valuation K x⁻¹ ≠ 1 → v ∈ T := fun v h =>
    hT v (by rwa [map_inv₀, ne_eq, inv_eq_one] at h)
  have h := log_height_eq_sum_local_terms (inv_ne_zero hx) T hT'
  rw [Height.logHeight₁_inv] at h
  have hd : (0 : ℝ) < finrank ℚ K := by exact_mod_cast finrank_pos
  rw [ht, mul_div_cancel₀ _ hd.ne', h]
  simp only [finite_place_order_inv_1, Int.cast_neg, neg_neg]
  linarith [Finset.sum_nonneg (s := Finset.univ) fun (σ : K →+* ℂ) _ =>
    Real.posLog_nonneg (x := ‖σ x⁻¹‖)]

theorem sum_order_log_norm {x : K} (hx : x ≠ 0) (T : Finset (HeightOneSpectrum (𝓞 K)))
    (hT : ∀ v, v.valuation K x ≠ 1 → v ∈ T) :
    ∑ σ : K →+* ℂ, posLog ‖σ x‖ +
      ∑ v ∈ T, max 0 (-(finite_place_order v x : ℝ)) * log (Ideal.absNorm v.asIdeal : ℝ) =
      finrank ℚ K * ht x := by
  have hd : (0 : ℝ) < finrank ℚ K := by exact_mod_cast finrank_pos
  rw [ht, mul_div_cancel₀ _ hd.ne', log_height_eq_sum_local_terms hx T hT]

theorem sum_order_log_norm_eq_sum_log_embeddings {x : K} (hx : x ≠ 0) (T : Finset (HeightOneSpectrum (𝓞 K)))
    (hT : ∀ v, v.valuation K x ≠ 1 → v ∈ T) :
    ∑ v ∈ T, (finite_place_order v x : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ) =
      ∑ σ : K →+* ℂ, log ‖σ x‖ := by
  have h := prod_abs_eq_one (K := K) hx
  rw [finprod_finite_places_eq_prod hx T hT] at h
  have hw : ∀ w : InfinitePlace K, 0 < w x := fun w => w.pos_iff.mpr hx
  have hm : ∀ v ∈ T, 0 < FinitePlace.mk v x := fun v _ => FinitePlace.pos_iff.mpr hx
  have h2 := congrArg Real.log h
  rw [Real.log_one, Real.log_mul (Finset.prod_pos fun w _ => pow_pos (hw w) _).ne'
    (Finset.prod_pos hm).ne', Real.log_prod (fun w _ => (pow_pos (hw w) _).ne'),
    Real.log_prod (fun v wed_100 => (hm v wed_100).ne')] at h2
  simp only [Real.log_pow] at h2
  rw [sum_embeddings_eq_sum_infinite_places]
  rw [Finset.sum_congr rfl fun v wed_100 => log_finite_place v hx] at h2
  simp only [neg_mul, Finset.sum_neg_distrib] at h2
  linarith


theorem sum_log_norm_eq_sum_indicator (P : HeightOneSpectrum (𝓞 K) → Prop) [DecidablePred P]
    (T : Finset (HeightOneSpectrum (𝓞 K))) (hT : ∀ v, P v → v ∈ T) :
    (∑ᶠ (v : HeightOneSpectrum (𝓞 K)) (_ : P v), log (Ideal.absNorm v.asIdeal : ℝ)) =
      ∑ v ∈ T, if P v then log (Ideal.absNorm v.asIdeal : ℝ) else 0 := by
  rw [finsum_cond_eq_sum_of_cond_iff _ (t := T.filter P) fun {v} _ =>
    ⟨fun h => Finset.mem_filter.mpr ⟨hT v h, h⟩, fun h => (Finset.mem_filter.mp h).2⟩,
    Finset.sum_filter]

theorem height_nat_cast_2 (n : ℕ) (hn : n ≠ 0) : ht (n : K) = log n := by
  have h := height_int_cast_1 (F := K) (n : ℤ)
  push_cast at h
  rw [h, abs_of_nonneg (Nat.cast_nonneg _),
    max_eq_left (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn)]

theorem order_factors_of_six_mul (v : HeightOneSpectrum (𝓞 K)) {p : ℕ} (hp : p ≠ 0)
    (h : finite_place_order v (6 * p : K) = 0) : finite_place_order v (1728 : K) = 0 ∧ finite_place_order v (p : K) = 0 := by
  have hp' : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr hp
  have e1 : (6 * p : K) ^ 6 = ((1728 : ℕ) : K) * ((27 * p ^ 6 : ℕ) : K) := by push_cast; ring
  have e2 : (6 * p : K) = ((6 : ℕ) : K) * (p : K) := by push_cast; ring
  have abv_100 : (6 * p : K) ≠ 0 := mul_ne_zero (by norm_num) hp'
  have h1 := finite_place_order_pow_3 v abv_100 6
  rw [e1, one_point_order_mul v (by norm_num) (Nat.cast_ne_zero.mpr (by positivity)), h] at h1
  have h2 := one_point_order_mul v (K := K) (x := ((6 : ℕ) : K)) (y := (p : K)) (by norm_num) hp'
  rw [← e2, h] at h2
  have a := finite_place_order_nat_cast_nonneg v (K := K) (n := 1728) (by norm_num)
  have b := finite_place_order_nat_cast_nonneg v (K := K) (n := 27 * p ^ 6) (by positivity)
  have c := finite_place_order_nat_cast_nonneg v (K := K) (n := 6) (by norm_num)
  have d := finite_place_order_nat_cast_nonneg v (K := K) (n := p) hp
  push_cast at a b c d h1 h2
  constructor <;> omega

end ideal_growth_bound

section rational_matrix_bound_3

variable {K : Type} [Field K] [NumberField K]

theorem log_le_of_prime_pow_bound {a b : ℝ} {p : ℕ} (hp : p ≠ 0) (ha : 0 < a) (hb : 0 ≤ b)
    (h : a ≤ (p : ℝ) ^ 300 * max 1 b ^ 3) : log a ≤ 300 * log p + 3 * posLog b := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero hp
  have hm : (0 : ℝ) < max 1 b := lt_of_lt_of_le one_pos (le_max_left _ _)
  have h1 := Real.log_le_log ha h
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
    ← Real.posLog_eq_log_max_one hb] at h1
  push_cast at h1
  linarith

theorem integer_exponent_constraints (k a b n y : ℤ) (hk : k = 2 ∨ k = 10) (t s c : ℤ)
    (ht : t = 3 * a - n) (hs : s = 2 * b - n) (hc : c = 24 * y - 2 * k * n) (exc_101 : 0 ≤ t)
    (hs0 : 0 ≤ s) (hc0 : 0 ≤ c) (hpos : t ≠ 0 ∨ s ≠ 0)
    (hlo_156 : k = 10 → 3 ∣ n) : 24 ≤ 8 * t + 12 * s + c := by
  rcases hk with rfl | rfl
  · omega
  · have := hlo_156 rfl
    omega

theorem unimodular_tuple_estimate_1 (c₄ c₆ D y J : K) (k p : ℕ) (hp : p.Prime) (hk : k = 2 ∨ k = 10)
    (hD : D ≠ 0) (hc₄ : c₄ ≠ 0) (h_loc_21644 : c₆ ≠ 0) (hy : y ≠ 0) (blo_104 : J = c₄ ^ 3 / D)
    (hJ1 : J - 1728 = c₆ ^ 2 / D)
    (hfin : ∀ w : HeightOneSpectrum (𝓞 K),
      3 * min 0 (finite_place_order w J) - 144 * finite_place_order w (p : K) ≤ finite_place_order w (y ^ 24 / D ^ (2 * k)))
    (h_loc_1904 : ∀ σ : K →+* ℂ, ‖σ (y ^ 24 / D ^ (2 * k))‖ ≤ (p : ℝ) ^ 300 * max 1 ‖σ J‖ ^ 3)
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (hS : ∀ w ∈ S, finite_place_order w (6 * p : K) = 0 ∧ 0 ≤ finite_place_order w J ∧
      (finite_place_order w J ≠ 0 ∨ finite_place_order w (J - 1728) ≠ 0) ∧ (k = 10 → (3 : ℤ) ∣ finite_place_order w D)) :
    24 * ∑ w ∈ S, log (Ideal.absNorm w.asIdeal : ℝ) ≤
      finrank ℚ K * (23 * ht J + 12 * (log 1728 + log 2) + 444 * log p) := by
  classical
  have h_loc_16021 : J ≠ 0 := by rw [blo_104]; exact div_ne_zero (pow_ne_zero 3 hc₄) hD
  have h_loc_9291 : J - 1728 ≠ 0 := by rw [hJ1]; exact div_ne_zero (pow_ne_zero 2 h_loc_21644) hD
  have hz : y ^ 24 / D ^ (2 * k) ≠ 0 := div_ne_zero (pow_ne_zero _ hy) (pow_ne_zero _ hD)
  have hp0 : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have h1728 : (1728 : K) ≠ 0 := by norm_num
  set z := y ^ 24 / D ^ (2 * k) with h_arg_1171
  set T := S ∪ prime_support z ∪ prime_support J ∪ prime_support (J - 1728) ∪
    prime_support (p : K) with hT
  have mem_of_commutator_vanishes : ∀ w, (w ∈ S ∨ finite_place_order w z ≠ 0 ∨ finite_place_order w J ≠ 0 ∨ finite_place_order w (J - 1728) ≠ 0 ∨
      finite_place_order w (p : K) ≠ 0) → w ∈ T := by
    intro w h
    simp only [hT, Finset.mem_union, mem_valuation_support_iff hz, mem_valuation_support_iff h_loc_16021,
      mem_valuation_support_iff h_loc_9291, mem_valuation_support_iff hp0, ne_eq, reduced_evaluation_eq_one_iff w hz,
      reduced_evaluation_eq_one_iff w h_loc_16021, reduced_evaluation_eq_one_iff w h_loc_9291, reduced_evaluation_eq_one_iff w hp0]
    tauto
  set l : HeightOneSpectrum (𝓞 K) → ℝ := fun w => log (Ideal.absNorm w.asIdeal : ℝ) with hl
  have hlo_200 : ∀ w, 0 ≤ l w := fun w => (log_abs_norm_pos_1 w).le
  have key : ∀ w ∈ T, 24 * (if w ∈ S then l w else 0) ≤
      8 * (max 0 (finite_place_order w J : ℝ) * l w) + 12 * (max 0 (finite_place_order w (J - 1728) : ℝ) * l w) +
      (finite_place_order w z : ℝ) * l w + 3 * (max 0 (-(finite_place_order w J : ℝ)) * l w) +
      144 * ((finite_place_order w (p : K) : ℝ) * l w) := by
    intro w _
    have hl' := hlo_200 w
    have hf := hfin w
    have hpn := finite_place_order_nat_cast_nonneg w (K := K) hp.ne_zero
    have stable_subspace_of_commuting_span : (3 * min 0 (finite_place_order w J) : ℤ) = -3 * max 0 (-finite_place_order w J) := by
      rcases le_total 0 (finite_place_order w J) with h | h
      · rw [min_eq_left h, max_eq_left (by omega)]; ring
      · rw [min_eq_right h, max_eq_right (by omega)]; ring
    have hbase : (0 : ℝ) ≤ (finite_place_order w z : ℝ) + 3 * max 0 (-(finite_place_order w J : ℝ)) +
        144 * (finite_place_order w (p : K) : ℝ) := by
      have : (0 : ℤ) ≤ finite_place_order w z + 3 * max 0 (-finite_place_order w J) + 144 * finite_place_order w (p : K) := by
        rw [stable_subspace_of_commuting_span] at hf; omega
      exact_mod_cast this
    have m1 : (0 : ℝ) ≤ max 0 (finite_place_order w J : ℝ) := le_max_left _ _
    have dot_product_singleton_words : (0 : ℝ) ≤ max 0 (finite_place_order w (J - 1728) : ℝ) := le_max_left _ _
    split_ifs with hw
    · obtain ⟨abv_100, hj0, eva_108, hlo_156⟩ := hS w hw
      obtain ⟨h_loc_8126, op⟩ := order_factors_of_six_mul w hp.ne_zero abv_100
      have hs := min_order_le_order_sub_1 w h_loc_16021 h1728 h_loc_9291
      rw [h_loc_8126] at hs
      have number_field_measure_constant : finite_place_order w J = 3 * finite_place_order w c₄ - finite_place_order w D := by
        rw [blo_104, finite_place_order_div w (pow_ne_zero 3 hc₄) hD, finite_place_order_pow_3 w hc₄]; push_cast; ring
      have h_loc_10041 : finite_place_order w (J - 1728) = 2 * finite_place_order w c₆ - finite_place_order w D := by
        rw [hJ1, finite_place_order_div w (pow_ne_zero 2 h_loc_21644) hD, finite_place_order_pow_3 w h_loc_21644]; push_cast; ring
      have smul_aeval_mem_of_integral : finite_place_order w z = 24 * finite_place_order w y - 2 * (k : ℤ) * finite_place_order w D := by
        rw [h_arg_1171, finite_place_order_div w (pow_ne_zero _ hy) (pow_ne_zero _ hD), finite_place_order_pow_3 w hy,
          finite_place_order_pow_3 w hD]
        push_cast; ring
      have h_loc_8439 : 0 ≤ finite_place_order w z := by
        rw [op, min_eq_left hj0] at hf; omega
      have hs0 : 0 ≤ finite_place_order w (J - 1728) := le_trans (le_min hj0 le_rfl) hs
      have g := integer_exponent_constraints (k : ℤ) (finite_place_order w c₄) (finite_place_order w c₆) (finite_place_order w D) (finite_place_order w y)
        (by rcases hk with h | h <;> simp [h]) (finite_place_order w J) (finite_place_order w (J - 1728)) (finite_place_order w z)
        number_field_measure_constant h_loc_10041 smul_aeval_mem_of_integral hj0 hs0 h_loc_8439 eva_108 (fun h => hlo_156 (by exact_mod_cast h))
      have transfer_invariant_valuation_predicate : (24 : ℝ) ≤ 8 * (finite_place_order w J : ℝ) + 12 * (finite_place_order w (J - 1728) : ℝ) +
          (finite_place_order w z : ℝ) := by exact_mod_cast g
      have e1 : max 0 (finite_place_order w J : ℝ) = finite_place_order w J := max_eq_right (by exact_mod_cast hj0)
      have e2 : max 0 (finite_place_order w (J - 1728) : ℝ) = finite_place_order w (J - 1728) :=
        max_eq_right (by exact_mod_cast hs0)
      have finite_prime_condition_of_max_valuation_diff : max 0 (-(finite_place_order w J : ℝ)) = 0 :=
        max_eq_left (by have : (0 : ℝ) ≤ finite_place_order w J := by exact_mod_cast hj0
                        linarith)
      have integral_polynomial_hypothesis_of_aux_conditions : (finite_place_order w (p : K) : ℝ) = 0 := by exact_mod_cast op
      rw [e1, e2, finite_prime_condition_of_max_valuation_diff, integral_polynomial_hypothesis_of_aux_conditions]
      nlinarith [mul_le_mul_of_nonneg_right transfer_invariant_valuation_predicate hl']
    · nlinarith [mul_nonneg hbase hl', mul_nonneg m1 hl', mul_nonneg dot_product_singleton_words hl']
  have hsum := Finset.sum_le_sum key
  have hST : S ⊆ T := fun w hw => mem_of_commutator_vanishes w (Or.inl hw)
  rw [← Finset.mul_sum, Finset.sum_ite_mem, Finset.inter_eq_right.mpr hST] at hsum
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have h_loc_13420 := weighted_local_order_le_height h_loc_16021 T fun w h => mem_of_commutator_vanishes w (Or.inr (Or.inr (Or.inl
    (by rwa [ne_eq, reduced_evaluation_eq_one_iff w h_loc_16021] at h))))
  have h_loc_23322 := weighted_local_order_le_height h_loc_9291 T fun w h => mem_of_commutator_vanishes w (Or.inr (Or.inr (Or.inr (Or.inl
    (by rwa [ne_eq, reduced_evaluation_eq_one_iff w h_loc_9291] at h)))))
  have lower_block_projection_1 := sum_order_log_norm h_loc_16021 T fun w h => mem_of_commutator_vanishes w (Or.inr (Or.inr (Or.inl
    (by rwa [ne_eq, reduced_evaluation_eq_one_iff w h_loc_16021] at h))))
  have sZ := sum_order_log_norm_eq_sum_log_embeddings hz T fun w h => mem_of_commutator_vanishes w (Or.inr (Or.inl
    (by rwa [ne_eq, reduced_evaluation_eq_one_iff w hz] at h)))
  have sp := sum_order_log_norm_eq_sum_log_embeddings hp0 T fun w h => mem_of_commutator_vanishes w (Or.inr (Or.inr (Or.inr (Or.inr
    (by rwa [ne_eq, reduced_evaluation_eq_one_iff w hp0] at h)))))
  have hcard : (Fintype.card (K →+* ℂ) : ℝ) = finrank ℚ K := by
    exact_mod_cast NumberField.Embeddings.card K ℂ
  have h_exists_141 : ∑ σ : K →+* ℂ, log ‖σ (p : K)‖ = finrank ℚ K * log p := by
    simp only [map_natCast, Complex.norm_natCast, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, hcard]
  have h_loc_21021 : ∑ σ : K →+* ℂ, log ‖σ z‖ ≤
      finrank ℚ K * (300 * log p) + 3 * ∑ σ : K →+* ℂ, posLog ‖σ J‖ := by
    have := Finset.sum_le_sum fun (σ : K →+* ℂ) (_ : σ ∈ Finset.univ) =>
      log_le_of_prime_pow_bound hp.ne_zero (norm_pos_iff.mpr ((map_ne_zero σ).mpr hz)) (norm_nonneg _)
        (h_loc_1904 σ)
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, hcard] at this
    linarith
  have hsub := height_sub_le_1 J (1728 : K)
  have h_loc_14116 : ht (1728 : K) = log 1728 := by
    have := height_nat_cast_2 (K := K) 1728 (by norm_num); push_cast at this; exact this
  have hd : (0 : ℝ) < finrank ℚ K := by exact_mod_cast finrank_pos
  have h_loc_2927 : finrank ℚ K * ht (J - 1728) ≤ finrank ℚ K * (ht J + log 1728 + log 2) := by
    rw [h_loc_14116] at hsub; exact mul_le_mul_of_nonneg_left hsub hd.le
  nlinarith [hsum, h_loc_13420, h_loc_23322, lower_block_projection_1, sZ, sp, h_exists_141, h_loc_21021, h_loc_2927]

end rational_matrix_bound_3

section DifferentialMatrixModel

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]

open Polynomial in
theorem prime_mem_different {p : ℕ} [Fact p.Prime] [IsCyclotomicExtension {p} F L] :
    (p : 𝓞 L) ∈ differentIdeal (𝓞 F) (𝓞 L) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hζ := IsCyclotomicExtension.zeta_spec p F L
  set z : 𝓞 L := ⟨IsCyclotomicExtension.zeta p F L, hζ.isIntegral hp⟩
  have h_mem_2075 : algebraMap (𝓞 L) L z = IsCyclotomicExtension.zeta p F L := rfl
  have h_lt_49 : z ^ p = 1 := by
    apply FaithfulSMul.algebraMap_injective (𝓞 L) L
    rw [map_pow, h_mem_2075, map_one]
    exact hζ.pow_eq_one
  have hint : IsIntegral (𝓞 F) z := IsIntegralClosure.isIntegral (𝓞 F) L z
  have hdvd : minpoly (𝓞 F) z ∣ X ^ p - 1 :=
    minpoly.isIntegrallyClosed_dvd hint (by simp [h_lt_49])
  obtain ⟨g, hg⟩ := hdvd
  have hmem : aeval z (derivative (minpoly (𝓞 F) z)) ∈ differentIdeal (𝓞 F) (𝓞 L) :=
    aeval_derivative_mem_differentIdeal (𝓞 F) F L z
      (by rw [h_mem_2075]; exact IsCyclotomicExtension.adjoin_primitive_root_eq_top hζ)
  have has_deriv_at_radial_eval := congrArg (fun q => aeval z (derivative q)) hg
  simp only [derivative_sub, derivative_X_pow, derivative_one, sub_zero, derivative_mul, map_add,
    map_mul, minpoly.aeval, zero_mul, add_zero] at has_deriv_at_radial_eval
  have h1 : (p : 𝓞 L) * z ^ (p - 1) ∈ differentIdeal (𝓞 F) (𝓞 L) := by
    have : aeval z (C (p : 𝓞 F) * X ^ (p - 1)) = (p : 𝓞 L) * z ^ (p - 1) := by simp
    rw [← this, map_mul, has_deriv_at_radial_eval]
    exact Ideal.mul_mem_right _ _ hmem
  have h2 : (p : 𝓞 L) = (p : 𝓞 L) * z ^ (p - 1) * z := by
    rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hp, h_lt_49, mul_one]
  rw [h2]
  exact Ideal.mul_mem_right _ _ h1

open Polynomial in
theorem ramification_idx_eq_one {p : ℕ} [Fact p.Prime]
    [IsCyclotomicExtension {p} F L] (v : HeightOneSpectrum (𝓞 F)) (wed_100 : (p : 𝓞 F) ∉ v.asIdeal)
    {P : Ideal (𝓞 L)} (hP : P ∈ v.asIdeal.primesOver (𝓞 L)) : P.ramificationIdx (𝓞 F) = 1 := by
  have : P.IsPrime := hP.1
  have : P.LiesOver v.asIdeal := hP.2
  have hpos := Ideal.ramificationIdx_pos P (𝓞 F)
  have h_loc_1328 : P ^ P.ramificationIdx (𝓞 F) ∣ v.asIdeal.map (algebraMap (𝓞 F) (𝓞 L)) := by
    rw [Ideal.map_algebraMap_eq_finsetProd_pow (S := 𝓞 F) (R := 𝓞 L) v.ne_bot]
    exact Finset.dvd_prod_of_mem _ (by simpa using hP)
  by_contra eva_108
  have h2 : 1 ≤ P.ramificationIdx (𝓞 F) - 1 := by omega
  have hd := pow_sub_one_dvd_differentIdeal_aux (𝓞 F) F L P hpos.ne' v.ne_bot h_loc_1328
  have hle : differentIdeal (𝓞 F) (𝓞 L) ≤ P :=
    Ideal.le_of_dvd ((pow_one P ▸ pow_dvd_pow P h2).trans hd)
  have hpP : (p : 𝓞 L) ∈ P := hle prime_mem_different
  apply wed_100
  rw [Ideal.mem_of_liesOver P v.asIdeal]
  simpa using hpP

theorem sum_log_norm_primes_above {p : ℕ} [Fact p.Prime] [IsCyclotomicExtension {p} F L]
    (v : HeightOneSpectrum (𝓞 F)) (wed_100 : v.valuation F (p : F) = 1) :
    ∑ w ∈ primes_above L {v}, Real.log (Ideal.absNorm w.asIdeal : ℝ) =
      (finrank F L : ℝ) * Real.log (Ideal.absNorm v.asIdeal : ℝ) := by
  classical
  have hv' : (p : 𝓞 F) ∉ v.asIdeal := by
    rw [← HeightOneSpectrum.intValuation_eq_one_iff,
      ← HeightOneSpectrum.valuation_of_algebraMap (K := F)]
    simpa using wed_100
  have is_unit_of_matrix_base_change : v.asIdeal.map (algebraMap (𝓞 F) (𝓞 L)) = ∏ w ∈ primes_above L {v}, w.asIdeal := by
    rw [Ideal.map_algebraMap_eq_finsetProd_pow (S := 𝓞 F) (R := 𝓞 L) v.ne_bot]
    symm
    apply Finset.prod_nbij (fun w => w.asIdeal)
    · intro w hw
      obtain ⟨v', hv'', h⟩ := mem_primes_above_iff.mp hw
      rw [Finset.mem_singleton] at hv''
      subst hv''
      have hw' : w.asIdeal ∈ v'.asIdeal.primesOver (𝓞 L) := ⟨w.isPrime, ⟨h.symm⟩⟩
      exact Set.mem_toFinset.mpr hw'
    · intro a _ b _ h
      exact HeightOneSpectrum.ext h
    · intro P hP
      have hP' : P ∈ v.asIdeal.primesOver (𝓞 L) := by simpa using hP
      refine ⟨⟨P, hP'.1, Ideal.ne_bot_of_mem_primesOver v.ne_bot hP'⟩, ?_, rfl⟩
      exact mem_primes_above_iff.mpr ⟨v, Finset.mem_singleton_self v, hP'.2.over.symm⟩
    · intro w hw
      obtain ⟨v', hv'', h⟩ := mem_primes_above_iff.mp hw
      rw [Finset.mem_singleton] at hv''
      subst hv''
      rw [ramification_idx_eq_one v' hv' ⟨w.isPrime, ⟨h.symm⟩⟩, pow_one]
  have hnorm : Ideal.absNorm v.asIdeal ^ finrank F L =
      ∏ w ∈ primes_above L {v}, Ideal.absNorm w.asIdeal := by
    rw [← map_prod, ← is_unit_of_matrix_base_change, Ideal.absNorm_algebraMap, ← IsFractionRing.finrank_eq (𝓞 F) F (𝓞 L) L]
  have hpos : ∀ w ∈ primes_above L {v}, (0 : ℝ) < Ideal.absNorm w.asIdeal := fun w _ => by
    exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr w.ne_bot)
  have h_le_6664 : (Ideal.absNorm v.asIdeal : ℝ) ^ finrank F L =
      ∏ w ∈ primes_above L {v}, (Ideal.absNorm w.asIdeal : ℝ) := by
    exact_mod_cast hnorm
  rw [← Real.log_prod fun w hw => (hpos w hw).ne', ← Real.log_pow, h_le_6664]


theorem finite_place_order_algebra_map (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 L))
    (h : w.asIdeal.comap (algebraMap (𝓞 F) (𝓞 L)) = v.asIdeal) {x : F} (hx : x ≠ 0) :
    finite_place_order w (algebraMap F L x) = (v.asIdeal.ramificationIdx' w.asIdeal : ℤ) * finite_place_order v x := by
  have : w.asIdeal.LiesOver v.asIdeal := ⟨h.symm⟩
  have e := HeightOneSpectrum.valuation_liesOver L v w x
  rw [valuation_eq_exp_neg_of_order_eq v hx, valuation_eq_exp_neg_of_order_eq w ((map_ne_zero _).mpr hx), ← WithZero.exp_nsmul,
    WithZero.exp_inj, nsmul_eq_mul] at e
  linarith

omit [NumberField F] in
theorem ramification_idx_ne_zero (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 L))
    (h : w.asIdeal.comap (algebraMap (𝓞 F) (𝓞 L)) = v.asIdeal) :
    v.asIdeal.ramificationIdx' w.asIdeal ≠ 0 := by
  have : w.asIdeal.LiesOver v.asIdeal := ⟨h.symm⟩
  exact Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver w.asIdeal v.ne_bot

omit [NumberField F] in
theorem sum_primes_above (S : Finset (HeightOneSpectrum (𝓞 F)))
    (f : HeightOneSpectrum (𝓞 L) → ℝ) :
    ∑ w ∈ primes_above L S, f w = ∑ v ∈ S, ∑ w ∈ primes_above L {v}, f w := by
  classical
  rw [← Finset.sum_biUnion]
  · congr 1
    ext w
    simp only [Finset.mem_biUnion, mem_primes_above_iff, Finset.mem_singleton]
    constructor
    · rintro ⟨v, wed_100, h⟩; exact ⟨v, wed_100, v, rfl, h⟩
    · rintro ⟨v, wed_100, v', rfl, h⟩; exact ⟨v', wed_100, h⟩
  · intro a _ b _ hab
    rw [Function.onFun, Finset.disjoint_left]
    intro w ha hb
    simp only [mem_primes_above_iff, Finset.mem_singleton, exists_eq_left] at ha hb
    exact hab (HeightOneSpectrum.ext (ha.symm.trans hb))

end DifferentialMatrixModel

end Corollaries_1.NumberFieldRamification
