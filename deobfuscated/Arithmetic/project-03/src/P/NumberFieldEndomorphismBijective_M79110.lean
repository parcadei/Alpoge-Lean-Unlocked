module
public import P.NumberFieldPolynomialCondition_M67458
import P.PeriodMatrixBoundPrincipleHolds_M52950
import P.IdealLogarithmBound_M12819
import P.IdealArithmeticBound_M99087
import P.HeightIndependenceConditionHolds_M55831

@[expose] public section

noncomputable section
namespace w_arith.Roth_1.Subspace_1
open NumberField

private theorem number_field_endomorphism_bijective {K : Type} [Field K] [NumberField K] (τ : K →+* K) :
    Function.Bijective τ :=
  Algebra.IsAlgebraic.algHom_bijective τ.toRatAlgHom

private theorem prod_infinite_place_equiv {K : Type} [Field K] [NumberField K] (e : K ≃+* K)
    (x : K) :
    ∏ w : InfinitePlace K, max (w (e x)) 1 ^ w.mult =
      ∏ w : InfinitePlace K, max (w x) 1 ^ w.mult := by
  let E : InfinitePlace K ≃ InfinitePlace K :=
    { toFun := fun w => w.comap (e : K →+* K)
      invFun := fun w => w.comap (e.symm : K →+* K)
      left_inv := fun w => InfinitePlace.ext _ _ fun y => by simp
      right_inv := fun w => InfinitePlace.ext _ _ fun y => by simp }
  refine Fintype.prod_equiv E _ _ fun w => ?_
  have hm : (w.comap (e : K →+* K)).mult = w.mult := by
    unfold InfinitePlace.mult
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd ((InfinitePlace.isReal_comap_iff e).mp h1) h2
    · exact absurd ((InfinitePlace.isReal_comap_iff e).mpr h2) h1
    · rfl
  change _ = max ((w.comap (e : K →+* K)) x) 1 ^ (w.comap (e : K →+* K)).mult
  rw [hm, InfinitePlace.comap_apply]
  rfl

private theorem isup_fin_two (f : Fin 2 → ℝ) : ⨆ i, f i = max (f 0) (f 1) := by
  have hb : BddAbove (Set.range f) := (Set.finite_range f).bddAbove
  apply le_antisymm
  · exact ciSup_le fun i => by fin_cases i <;> simp
  · exact max_le (le_ciSup hb 0) (le_ciSup hb 1)

private theorem finite_height_product_eq_norm_ratio {K : Type} [Field K] [NumberField K] {x : K} (hx : x ≠ 0)
    {n : ℕ} (hn : n ≠ 0) {a : 𝓞 K} (ha : (n : K) * x = a) :
    ∏ᶠ v : FinitePlace K, max (v x) 1 =
      ((Ideal.span (Set.range ![(n : 𝓞 K), a])).absNorm : ℝ)⁻¹ /
        ∏ᶠ v : FinitePlace K, v (n : K) := by
  have hlo_169 : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have haK : (a : K) ≠ 0 := by rw [← ha]; exact mul_ne_zero hlo_169 hx
  have wed_100 : ∀ i, ((![(n : 𝓞 K), a] i : 𝓞 K) : K) ≠ 0 := fun i => by
    fin_cases i
    · simpa using hlo_169
    · simpa using haK
  have eva_108 : ![(n : 𝓞 K), a] ≠ 0 := fun h => wed_100 0 (by rw [h]; simp)
  have height_bound_prod := absNorm_mul_finprod_finitePlace_eq_one eva_108
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ v : FinitePlace K, max (v x) 1 =
      (⨆ i, v ((![(n : 𝓞 K), a] i : 𝓞 K) : K)) / v (n : K) := fun v => by
    have hpos : 0 < v (n : K) := FinitePlace.pos_iff.mpr hlo_169
    rw [isup_fin_two, eq_div_iff hpos.ne']
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [← ha, map_mul]
    push_cast
    rw [mul_comm, mul_max_of_nonneg _ _ hpos.le, mul_one, max_comm]
  simp_rw [exists_ad_nilpotent_eigenvector_of_row_pairings]
  rw [finprod_div_distrib (.iSup fun i => FinitePlace.hasFiniteMulSupport (wed_100 i))
    (FinitePlace.hasFiniteMulSupport hlo_169), eq_inv_of_mul_eq_one_right height_bound_prod]

private theorem abs_norm_span_map_equiv {K : Type} [Field K] [NumberField K] (e : K ≃+* K)
    (s : Set (𝓞 K)) :
    (Ideal.span (RingOfIntegers.mapRingEquiv e '' s)).absNorm = (Ideal.span s).absNorm := by
  rw [Ideal.absNorm_apply, Ideal.absNorm_apply, Submodule.cardQuot_apply,
    Submodule.cardQuot_apply]
  exact Nat.card_congr (Ideal.quotientEquiv _ _ (RingOfIntegers.mapRingEquiv e)
    (by rw [Ideal.map_span]; rfl)).toEquiv.symm

private theorem mul_101 {K : Type} [Field K] [NumberField K] (e : K ≃+* K) (x : K) :
    Height.mulHeight₁ (e x) = Height.mulHeight₁ x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  obtain ⟨n, hn, a, hna, -⟩ := exists_nat_ne_zero_exists_integer_mul_eq_and_absNorm_span_eq_pow x
  set a' : 𝓞 K := RingOfIntegers.mapRingEquiv e a
  have h_loc_20905 : (n : K) * e x = a' := by
    rw [← map_natCast e n, ← map_mul, hna]
    rfl
  have hex : e x ≠ 0 := (map_ne_zero e).mpr hx
  have hrange : Set.range ![(n : 𝓞 K), a'] =
      RingOfIntegers.mapRingEquiv e '' Set.range ![(n : 𝓞 K), a] := by
    rw [← Set.range_comp]
    congr 1
    funext i
    fin_cases i
    · simp
    · rfl
  rw [NumberField.mulHeight₁_eq, NumberField.mulHeight₁_eq, prod_infinite_place_equiv,
    finite_height_product_eq_norm_ratio hex hn h_loc_20905, finite_height_product_eq_norm_ratio hx hn hna, hrange, abs_norm_span_map_equiv]

private theorem number_field_height_map (hB : period_matrix_bound_principle) {K : Type} [Field K] [NumberField K]
    (τ : K →+* K) (y : K) : number_field_height (τ y) = number_field_height y := by
  rw [hB.1, hB.1, Height.logHeight₁_eq_log_mulHeight₁, Height.logHeight₁_eq_log_mulHeight₁]
  have := mul_101 (RingEquiv.ofBijective τ (number_field_endomorphism_bijective τ)) y
  rw [← this]
  rfl

private theorem one_lt_log_three : 1 < Real.log 3 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have := Real.exp_one_lt_d9
  linarith

theorem polynomial_bound_condition_holds : number_field_polynomial_bound_condition_2 := by
  intro K _ _ σ τ hστ a b h ha hb h_loc_16679 h_loc_13085 hlt
  have hB := period_matrix_bound_principle_holds
  have h_mem_252 := ideal_logarithm_bound hB K
  have int_109 := ideal_arithmetic_bound hB K
  have hτ : ∀ y : K, number_field_height (τ y) = number_field_height y := number_field_height_map hB τ
  have hinv : ∀ y : K, number_field_height y⁻¹ = number_field_height y := fun y => by
    have := int_109 y (-1)
    simpa using this
  have bounded_field_representation_one : number_field_height (1 : K) = 0 := by
    have := int_109 (1 : K) 0
    simpa using this
  have h_loc_9280 : number_field_height (-1 : K) = 0 := by
    have := int_109 (-1 : K) 2
    norm_num [bounded_field_representation_one] at this
    linarith
  set d : ℕ := Module.finrank ℚ K
  set x : K := a * τ a * (b * τ b)⁻¹ with h_arg_1444
  set β : K := x + -1 with h_arg_7427
  have h_le_8096 : number_field_height β ≤ 4 * h + Real.log 2 := by
    have h1 := (h_mem_252 x (-1)).2
    have h2 := (h_mem_252 (a * τ a) (b * τ b)⁻¹).1
    have h3 := (h_mem_252 a (τ a)).1
    have h4 := (h_mem_252 b (τ b)).1
    rw [hinv] at h2
    rw [hτ] at h3 h4
    rw [h_loc_9280] at h1
    linarith
  set A : ℝ := ‖σ a‖
  set B : ℝ := ‖σ b‖
  have hA : 0 ≤ A := norm_nonneg _
  have h_lt_849 : 0 < B := lt_of_le_of_lt hA hlt
  have hsq : ∀ y : K, σ (y * τ y) = ((‖σ y‖ ^ 2 : ℝ) : ℂ) := fun y => by
    rw [map_mul, hστ, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have h_loc_8049 : σ β = ((A ^ 2 / B ^ 2 - 1 : ℝ) : ℂ) := by
    rw [h_arg_7427, h_arg_1444, map_add, map_mul, map_inv₀, hsq, hsq, map_neg, map_one]
    push_cast
    ring
  have hr : A ^ 2 / B ^ 2 < 1 := by
    rw [div_lt_one (by positivity)]
    exact pow_lt_pow_left₀ hlt hA two_ne_zero
  have h_loc_16079 : ‖σ β‖ = 1 - A ^ 2 / B ^ 2 := by
    rw [h_loc_8049, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
    ring
  have h_ne_zero_1056 : β ≠ 0 := by
    intro h0
    have : ‖σ β‖ = 0 := by rw [h0, map_zero, norm_zero]
    linarith
  have hL := height_independence_condition_holds K σ β h_ne_zero_1056
  change Real.exp (-((d : ℝ) * number_field_height β)) ≤ ‖σ β‖ at hL
  set N : ℕ := d * (4 * h + 1) with h_loc_22791
  have h_loc_2275 : (3 : ℝ) ^ N = Real.exp (N * Real.log 3) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  have h_loc_19914 : (d : ℝ) * number_field_height β ≤ N * Real.log 3 := by
    have exc_100 := Real.log_two_lt_d9
    have h_loc_12444 := one_lt_log_three
    have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    have hh : (0 : ℝ) ≤ h := Nat.cast_nonneg h
    have hN : (N : ℝ) = d * (4 * h + 1) := by rw [h_loc_22791]; push_cast; ring
    rw [hN]
    have : number_field_height β ≤ (4 * h + 1) * Real.log 3 := by nlinarith
    calc (d : ℝ) * number_field_height β ≤ d * ((4 * h + 1) * Real.log 3) :=
          mul_le_mul_of_nonneg_left this hd
      _ = d * (4 * h + 1) * Real.log 3 := by ring
  have hε : 1 / (3 : ℝ) ^ N ≤ 1 - A ^ 2 / B ^ 2 := by
    rw [← h_loc_16079, h_loc_2275, one_div, ← Real.exp_neg]
    exact le_trans (Real.exp_le_exp.mpr (neg_le_neg h_loc_19914)) hL
  set t : ℝ := 1 / (3 : ℝ) ^ N with h_arg_10601
  have exc_101 : 0 < t := by positivity
  have mem_base_of_mem_dvr_localizations : t ≤ 1 := by
    rw [h_arg_10601, div_le_one (by positivity)]
    exact one_le_pow₀ (by norm_num)
  have hA2 : A ^ 2 ≤ (1 - t) * B ^ 2 := by
    have h' : t * B ^ 2 ≤ (1 - A ^ 2 / B ^ 2) * B ^ 2 := mul_le_mul_of_nonneg_right hε (sq_nonneg B)
    rw [sub_mul, one_mul, div_mul_cancel₀ _ (by positivity)] at h'
    rw [sub_mul, one_mul]
    linarith
  have hgoal : (1 - 1 / (skolem_positivity_bound_degree_height d h : ℝ)) = 1 - t / 2 := by
    rw [h_arg_10601, skolem_positivity_bound_degree_height]
    push_cast
    ring
  change A ≤ (1 - 1 / (skolem_positivity_bound_degree_height d h : ℝ)) * B
  rw [hgoal]
  by_contra hcon
  push Not at hcon
  have hc : 0 ≤ (1 - t / 2) * B := by nlinarith
  nlinarith [mul_self_lt_mul_self hc hcon]

end w_arith.Roth_1.Subspace_1
