module
public import P.TwoCubic_M22568
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

public section

namespace Corollaries_1

open IsDedekindDomain NumberField Real Module Height AbcStatement_1

variable {F : Type} [Field F] [NumberField F]

section Local

variable (v : HeightOneSpectrum (𝓞 F))

private lemma valuation_eq_exp_neg_of_order_eq {x : F} (hx : x ≠ 0) :
    v.valuation F x = WithZero.exp (-finite_place_order v x) := by
  rw [finite_place_order, neg_neg, WithZero.exp_log ((Valuation.ne_zero_iff _).2 hx)]

private lemma one_point_order_mul {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    finite_place_order v (x * y) = finite_place_order v x + finite_place_order v y := by
  simp only [finite_place_order, map_mul]
  rw [WithZero.log_mul ((Valuation.ne_zero_iff _).2 hx) ((Valuation.ne_zero_iff _).2 hy)]
  ring

private lemma finite_place_order_pow_3 (x : F) (k : ℕ) : finite_place_order v (x ^ k) = k * finite_place_order v x := by
  simp only [finite_place_order, map_pow, WithZero.log_pow, nsmul_eq_mul]
  ring

private lemma finite_place_order_inv_1 (x : F) : finite_place_order v x⁻¹ = -finite_place_order v x := by
  simp only [finite_place_order, map_inv₀, WithZero.log_inv]

private lemma order_zero_of_valuation_one {x : F} (hx : x ≠ 0) (h : v.valuation F x = 1) : finite_place_order v x = 0 := by
  rw [valuation_eq_exp_neg_of_order_eq v hx, ← WithZero.exp_zero, WithZero.exp_inj, neg_eq_zero] at h
  exact h

private lemma min_order_le_order_sub {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a - b ≠ 0) :
    min (finite_place_order v a) (finite_place_order v b) ≤ finite_place_order v (a - b) := by
  have h := Valuation.map_sub (v.valuation F) a b
  rw [valuation_eq_exp_neg_of_order_eq v hab, valuation_eq_exp_neg_of_order_eq v ha, valuation_eq_exp_neg_of_order_eq v hb] at h
  rcases le_total (-finite_place_order v a) (-finite_place_order v b) with h' | h'
  · rw [max_eq_right (WithZero.exp_le_exp.2 h'), WithZero.exp_le_exp] at h
    omega
  · rw [max_eq_left (WithZero.exp_le_exp.2 h'), WithZero.exp_le_exp] at h
    omega

private lemma j_invariant_order_formula {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) (hlo_110 : W.c₄ ≠ 0) :
    finite_place_order v (jInv_1 W / 1728) = 3 * finite_place_order v W.c₄ - finite_place_order v W.Δ - finite_place_order v (1728 : F) := by
  have h1728 : (1728 : F) ≠ 0 := by norm_num
  have e : jInv_1 W / 1728 = W.c₄ ^ 3 * (W.Δ⁻¹ * (1728 : F)⁻¹) := by
    rw [jInv_1]
    ring
  rw [e, one_point_order_mul v (pow_ne_zero 3 hlo_110) (mul_ne_zero (inv_ne_zero hΔ) (inv_ne_zero h1728)),
    one_point_order_mul v (inv_ne_zero hΔ) (inv_ne_zero h1728), finite_place_order_pow_3, finite_place_order_inv_1, finite_place_order_inv_1]
  push_cast
  ring

private lemma min_disc_order_le_conductor_add_pole {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) (hlo_110 : W.c₄ ≠ 0)
    (h_loc_21023 : W.c₆ ≠ 0) :
    (minDiscOrd_1 v W : ℤ) + finite_place_order v (1728 : F) ≤
      max 0 (-finite_place_order v (jInv_1 W / 1728)) + local_conductor_exponent v W := by
  have h1728 : (1728 : F) ≠ 0 := by norm_num
  have hrel : W.c₆ ^ 2 = W.c₄ ^ 3 - 1728 * W.Δ := by linear_combination W.c_relation
  have abv_100 : min (finite_place_order v (W.c₄ ^ 3)) (finite_place_order v (1728 * W.Δ)) ≤ finite_place_order v (W.c₆ ^ 2) := by
    rw [hrel]
    exact min_order_le_order_sub v (pow_ne_zero 3 hlo_110) (mul_ne_zero h1728 hΔ)
      (hrel ▸ pow_ne_zero 2 h_loc_21023)
  rw [finite_place_order_pow_3, finite_place_order_pow_3, one_point_order_mul v h1728 hΔ] at abv_100
  rw [j_invariant_order_formula v hΔ hlo_110]
  simp only [local_conductor_exponent, local_discriminant_order, local_szpiro_exponent, local_discriminant_order_1]
  push_cast at abv_100 ⊢
  omega

end Local

section Finite

private lemma log_abs_norm_pos_1 (v : HeightOneSpectrum (𝓞 F)) :
    0 < log (Ideal.absNorm v.asIdeal : ℝ) :=
  Real.log_pos (by exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v)

private lemma to_nnreal_exp {e : NNReal} (he : e ≠ 0) (n : ℤ) :
    WithZeroMulInt.toNNReal he (WithZero.exp n) = e ^ n := by
  rw [WithZeroMulInt.toNNReal_neg_apply he WithZero.exp_ne_zero]
  rfl

private lemma finite_place_eq_norm_pow_neg_order_1 (v : HeightOneSpectrum (𝓞 F)) {y : F} (hy : y ≠ 0) :
    FinitePlace.mk v y = (Ideal.absNorm v.asIdeal : ℝ) ^ (-finite_place_order v y) := by
  rw [FinitePlace.mk_apply, FinitePlace.norm_embedding', valuation_eq_exp_neg_of_order_eq v hy, to_nnreal_exp]
  push_cast
  rfl

private lemma log_finite_place_1 (v : HeightOneSpectrum (𝓞 F)) {y : F} (hy : y ≠ 0) :
    log (FinitePlace.mk v y) = -(finite_place_order v y : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ) := by
  rw [finite_place_eq_norm_pow_neg_order_1 v hy, Real.log_zpow]
  push_cast
  ring

private lemma pos_log_eq_neg_order_mul_log_norm (v : HeightOneSpectrum (𝓞 F)) {y : F} (hy : y ≠ 0) :
    posLog (FinitePlace.mk v y) =
      ((max 0 (-finite_place_order v y) : ℤ) : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ) := by
  rw [posLog, log_finite_place_1 v hy]
  have hL := log_abs_norm_pos_1 v
  rcases le_total 0 (-finite_place_order v y) with h | h
  · rw [max_eq_right h, max_eq_right]
    · push_cast
      ring
    · have : (0 : ℝ) ≤ -(finite_place_order v y : ℝ) := by exact_mod_cast h
      nlinarith
  · rw [max_eq_left h, max_eq_left]
    · simp
    · have : -(finite_place_order v y : ℝ) ≤ 0 := by exact_mod_cast h
      nlinarith

private lemma finite_support_finite_place_pos_log (y : F) :
    (Function.support fun v : HeightOneSpectrum (𝓞 F) ↦
      posLog (FinitePlace.mk v y)).Finite := by
  by_cases hy : y = 0
  · convert Set.finite_empty
    ext v
    simp [hy]
  have h : (Function.mulSupport fun w : FinitePlace F ↦ w y).Finite :=
    FinitePlace.hasFiniteMulSupport hy
  have hinj : Function.Injective fun v : HeightOneSpectrum (𝓞 F) ↦ FinitePlace.mk v :=
    FinitePlace.equivHeightOneSpectrum.symm.injective
  refine (h.preimage fun a _ b _ hab ↦ hinj hab).subset fun v wed_100 ↦ ?_
  simp only [Function.mem_support, Set.mem_preimage, Function.mem_mulSupport] at wed_100 ⊢
  intro h1
  exact wed_100 (by rw [h1, Real.posLog_one])

private lemma finite_valuation_ne_one_3 {y : F} (hy : y ≠ 0) :
    {v : HeightOneSpectrum (𝓞 F) | v.valuation F y ≠ 1}.Finite := by
  refine ((finite_support_finite_place_pos_log y).union (finite_support_finite_place_pos_log y⁻¹)).subset fun v wed_100 ↦ ?_
  have hv' : finite_place_order v y ≠ 0 := by
    intro h
    apply wed_100
    rw [valuation_eq_exp_neg_of_order_eq v hy, h, neg_zero, WithZero.exp_zero]
  have hL := log_abs_norm_pos_1 v
  simp only [Set.mem_union, Function.mem_support]
  rw [pos_log_eq_neg_order_mul_log_norm v hy, pos_log_eq_neg_order_mul_log_norm v (inv_ne_zero hy), finite_place_order_inv_1]
  rcases lt_or_gt_of_ne hv' with h | h
  · left
    have : (0 : ℝ) < ((max 0 (-finite_place_order v y) : ℤ) : ℝ) := by
      exact_mod_cast (lt_max_of_lt_right (by omega))
    positivity
  · right
    have : (0 : ℝ) < ((max 0 (- -finite_place_order v y) : ℤ) : ℝ) := by
      exact_mod_cast (lt_max_of_lt_right (by omega))
    positivity

private lemma finite_exceptional_height_one_primes (y : F) :
    {v : HeightOneSpectrum (𝓞 F) | ¬ DivAt_1 v y 0}.Finite := by
  by_cases hy : y = 0
  · convert Set.finite_empty
    ext v
    simp [DivAt_1, hy]
  refine (finite_valuation_ne_one_3 hy).subset fun v wed_100 h ↦ wed_100 ?_
  simp [DivAt_1, h]

private lemma min_disc_order_eq_zero_of_unit {v : HeightOneSpectrum (𝓞 F)} {W : WeierstrassCurve F}
    (hW : IntegralAt_1 v W) (hΔ : v.valuation F W.Δ = 1) : minDiscOrd_1 v W = 0 := by
  refine Nat.sInf_eq_zero.2 (Or.inl ⟨W, ⟨⟨1, (one_smul _ _).symm⟩, hW⟩, ?_⟩)
  simp only [DivAt_1, hΔ, zero_add, Nat.cast_one]
  rw [← WithZero.exp_zero, WithZero.exp_le_exp]
  omega

private def tuple_exceptional_places (W : WeierstrassCurve F) : Set (HeightOneSpectrum (𝓞 F)) :=
  {v | ¬ IntegralAt_1 v W} ∪ {v | v.valuation F W.Δ ≠ 1} ∪ {v | v.valuation F W.c₄ ≠ 1} ∪
    {v | v.valuation F W.c₆ ≠ 1} ∪ {v | v.valuation F (1728 : F) ≠ 1}

private lemma exceptional_places_finite {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) (hlo_110 : W.c₄ ≠ 0)
    (h_loc_21023 : W.c₆ ≠ 0) : (tuple_exceptional_places W).Finite := by
  refine ((((?_ : Set.Finite _).union (finite_valuation_ne_one_3 hΔ)).union
    (finite_valuation_ne_one_3 hlo_110)).union (finite_valuation_ne_one_3 h_loc_21023)).union
    (finite_valuation_ne_one_3 (by norm_num))
  refine ((((finite_exceptional_height_one_primes W.a₁).union (finite_exceptional_height_one_primes W.a₂)).union
    (finite_exceptional_height_one_primes W.a₃)).union ((finite_exceptional_height_one_primes W.a₄).union
    (finite_exceptional_height_one_primes W.a₆))).subset fun v wed_100 ↦ ?_
  simp only [Set.mem_ofPred_eq, IntegralAt_1, not_and_or] at wed_100
  simp only [Set.mem_union, Set.mem_ofPred_eq]
  tauto

private lemma good_reduction_off_exceptional {W : WeierstrassCurve F} {v : HeightOneSpectrum (𝓞 F)}
    (hΔ : W.Δ ≠ 0) (hlo_110 : W.c₄ ≠ 0) (h_loc_21023 : W.c₆ ≠ 0) (wed_100 : v ∉ tuple_exceptional_places W) :
    minDiscOrd_1 v W = 0 ∧ finite_place_order v (1728 : F) = 0 ∧ local_conductor_exponent v W = 0 := by
  simp only [tuple_exceptional_places, Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at wed_100
  obtain ⟨⟨⟨⟨hW, h_loc_17330⟩, h_le_755⟩, h_le_5589⟩, h_loc_4887⟩ := wed_100
  have hn := min_disc_order_eq_zero_of_unit hW h_loc_17330
  have h1728 := order_zero_of_valuation_one v (by norm_num) h_loc_4887
  have h_loc_17174 := order_zero_of_valuation_one v hΔ h_loc_17330
  have h_loc_4842 := order_zero_of_valuation_one v hlo_110 h_le_755
  have h_loc_7491 := order_zero_of_valuation_one v h_loc_21023 h_le_5589
  refine ⟨hn, h1728, ?_⟩
  simp only [local_conductor_exponent, local_discriminant_order, local_szpiro_exponent, local_discriminant_order_1, hn, h1728, h_loc_17174, h_loc_4842, h_loc_7491]
  norm_num

private lemma sum_order_log_norm_of_j_constant :
    ∑ᶠ v : HeightOneSpectrum (𝓞 F), (finite_place_order v (1728 : F) : ℝ) * log (Ideal.absNorm v.asIdeal) =
      finrank ℚ F * log 1728 := by
  have h1728 : (1728 : F) ≠ 0 := by norm_num
  have height_bound_prod := FinitePlace.prod_eq_inv_abs_norm h1728
  have hnorm : Algebra.norm ℚ (1728 : F) = 1728 ^ finrank ℚ F := by
    rw [show (1728 : F) = algebraMap ℚ F 1728 by norm_num, Algebra.norm_algebraMap]
  rw [hnorm] at height_bound_prod
  have exh_100 := congrArg Real.log height_bound_prod
  rw [Real.log_finprod (f := fun w : FinitePlace F ↦ w (1728 : F))
    fun w ↦ FinitePlace.pos_iff.2 h1728] at exh_100
  have h1 : ∑ᶠ v : HeightOneSpectrum (𝓞 F), log (FinitePlace.mk v (1728 : F)) =
      ∑ᶠ w : FinitePlace F, log (w (1728 : F)) :=
    finsum_comp_equiv FinitePlace.equivHeightOneSpectrum.symm (f := fun w ↦ log (w (1728 : F)))
  rw [← h1] at exh_100
  have h2 : ∀ v : HeightOneSpectrum (𝓞 F), (finite_place_order v (1728 : F) : ℝ) *
      log (Ideal.absNorm v.asIdeal) = -log (FinitePlace.mk v (1728 : F)) := by
    intro v
    rw [log_finite_place_1 v h1728]
    ring
  simp_rw [h2]
  rw [finsum_neg_distrib, exh_100]
  push_cast
  rw [abs_of_pos (by positivity), Real.log_inv, Real.log_pow]
  ring

end Finite

private lemma sum_embeddings_eq_sum_infinite_places (f : ℝ → ℝ) (y : F) :
    ∑ σ : F →+* ℂ, f ‖σ y‖ = ∑ w : InfinitePlace F, (w.mult : ℝ) * f (w y) := by
  classical
  rw [← Finset.univ.sum_fiberwise (fun φ ↦ InfinitePlace.mk φ)]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [Finset.sum_congr rfl (g := fun _ ↦ f (w y)), Finset.sum_const,
    InfinitePlace.card_filter_mk_eq, nsmul_eq_mul]
  intro φ hφ
  obtain rfl := (Finset.mem_filter.1 hφ).2
  rfl

private lemma sum_log_j_le_infinite_places (W : WeierstrassCurve F) :
    ∑ σ : F →+* ℂ, log (max 1 ‖σ (jInv_1 W)‖) ≤
      ∑ w : InfinitePlace F, (w.mult : ℝ) * posLog (w (jInv_1 W / 1728)) +
        finrank ℚ F * log 1728 := by
  rw [← sum_embeddings_eq_sum_infinite_places (fun t ↦ posLog t)]
  have h : ∀ σ : F →+* ℂ, log (max 1 ‖σ (jInv_1 W)‖) ≤ log 1728 + posLog ‖σ (jInv_1 W / 1728)‖ := by
    intro σ
    have e : jInv_1 W = 1728 * (jInv_1 W / 1728) := by
      rw [mul_div_cancel₀ _ (by norm_num)]
    rw [← Real.posLog_eq_log_max_one (norm_nonneg _), e, map_mul, norm_mul, map_ofNat,
      mul_div_cancel_left₀ _ (by norm_num : (1728 : F) ≠ 0)]
    calc posLog (‖(1728 : ℂ)‖ * ‖σ (jInv_1 W / 1728)‖)
        ≤ posLog ‖(1728 : ℂ)‖ + posLog ‖σ (jInv_1 W / 1728)‖ := Real.posLog_mul
      _ = log 1728 + posLog ‖σ (jInv_1 W / 1728)‖ := by
        rw [Real.posLog_eq_log (by norm_num)]
        norm_num
  calc ∑ σ : F →+* ℂ, log (max 1 ‖σ (jInv_1 W)‖)
      ≤ ∑ σ : F →+* ℂ, (log 1728 + posLog ‖σ (jInv_1 W / 1728)‖) := Finset.sum_le_sum fun σ _ ↦ h σ
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Embeddings.card,
        nsmul_eq_mul]
      ring

theorem sharp_szpiro_estimate_holds : naive_curve_height_bound_via_j := by
  intro F _ _ W hΔ hlo_110 h_loc_21023
  set x := jInv_1 W / 1728 with hx
  have hd : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.2 Module.finrank_pos
  have hS := exceptional_places_finite hΔ hlo_110 h_loc_21023
  have hsub : ∀ f : HeightOneSpectrum (𝓞 F) → ℝ, (∀ v, v ∉ tuple_exceptional_places W → f v = 0) →
      (Function.support f).Finite := fun f hf ↦
    hS.subset fun v wed_100 ↦ by_contra fun h ↦ wed_100 (hf v h)
  have exists_uniform_group_bound :
      (Function.support fun v ↦ (minDiscOrd_1 v W : ℝ) * log (Ideal.absNorm v.asIdeal)).Finite :=
    hsub _ fun v wed_100 ↦ by simp [(good_reduction_off_exceptional hΔ hlo_110 h_loc_21023 wed_100).1]
  have scaled_error_le_neg_pow :
      (Function.support fun v ↦ (finite_place_order v (1728 : F) : ℝ) * log (Ideal.absNorm v.asIdeal)).Finite :=
    hsub _ fun v wed_100 ↦ by simp [(good_reduction_off_exceptional hΔ hlo_110 h_loc_21023 wed_100).2.1]
  have h_loc_20500 :
      (Function.support fun v ↦ (local_conductor_exponent v W : ℝ) * log (Ideal.absNorm v.asIdeal)).Finite :=
    hsub _ fun v wed_100 ↦ by simp [(good_reduction_off_exceptional hΔ hlo_110 h_loc_21023 wed_100).2.2]
  have finite_dimensional_over_coordinate_field := finite_support_finite_place_pos_log x
  have hloc : ∀ v, (minDiscOrd_1 v W : ℝ) * log (Ideal.absNorm v.asIdeal) +
      (finite_place_order v (1728 : F) : ℝ) * log (Ideal.absNorm v.asIdeal) ≤
      posLog (FinitePlace.mk v x) + (local_conductor_exponent v W : ℝ) * log (Ideal.absNorm v.asIdeal) := by
    intro v
    have hx0 : x ≠ 0 := div_ne_zero (div_ne_zero (pow_ne_zero 3 hlo_110) hΔ) (by norm_num)
    rw [pos_log_eq_neg_order_mul_log_norm v hx0]
    have h := min_disc_order_le_conductor_add_pole v hΔ hlo_110 h_loc_21023
    have h_loc_24748 := log_abs_norm_pos_1 v
    have h' : (minDiscOrd_1 v W : ℝ) + (finite_place_order v (1728 : F) : ℝ) ≤
        ((max 0 (-finite_place_order v x) : ℤ) : ℝ) + (local_conductor_exponent v W : ℝ) := by
      exact_mod_cast h
    have key := mul_le_mul_of_nonneg_right h' h_loc_24748.le
    linarith [key]
  have hfin : ∑ᶠ v, (minDiscOrd_1 v W : ℝ) * log (Ideal.absNorm v.asIdeal) +
      ∑ᶠ v, (finite_place_order v (1728 : F) : ℝ) * log (Ideal.absNorm v.asIdeal) ≤
      ∑ᶠ v, posLog (FinitePlace.mk v x) +
        ∑ᶠ v, (local_conductor_exponent v W : ℝ) * log (Ideal.absNorm v.asIdeal) := by
    rw [← finsum_add_distrib exists_uniform_group_bound scaled_error_le_neg_pow, ← finsum_add_distrib finite_dimensional_over_coordinate_field h_loc_20500]
    exact finsum_le_finsum (exists_uniform_group_bound.union scaled_error_le_neg_pow |>.subset (Function.support_add _ _))
      (finite_dimensional_over_coordinate_field.union h_loc_20500 |>.subset (Function.support_add _ _)) hloc
  have h1728 : ∑ᶠ v, (finite_place_order v (1728 : F) : ℝ) * log (Ideal.absNorm v.asIdeal) =
      finrank ℚ F * log 1728 :=
    sum_order_log_norm_of_j_constant
  have h_loc_19600 : logHeight₁ x = ∑ w : InfinitePlace F, (w.mult : ℝ) * posLog (w x) +
      ∑ᶠ v : HeightOneSpectrum (𝓞 F), posLog (FinitePlace.mk v x) := by
    rw [NumberField.logHeight₁_eq]
    congr 1
    exact (finsum_comp_equiv FinitePlace.equivHeightOneSpectrum.symm
      (f := fun w ↦ posLog (w x))).symm
  have h_loc_1904 := sum_log_j_le_infinite_places W
  rw [← hx] at h_loc_1904
  unfold naiveCurveHeight_1 logMinDisc_1 ht
  rw [← add_div, ← add_div]
  refine div_le_div_of_nonneg_right ?_ hd.le
  rw [h_loc_19600]
  linarith

end Corollaries_1
