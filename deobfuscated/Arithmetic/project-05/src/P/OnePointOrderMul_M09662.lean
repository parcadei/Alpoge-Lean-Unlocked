module
public import P.TwoCubic_M22568
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

public section

namespace Corollaries_1

open AbcStatement_1 IsDedekindDomain NumberField Real Module

section Local

variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))

private lemma valuation_eq_exp_neg_of_order_eq {x : F} (hx : x ≠ 0) :
    v.valuation F x = WithZero.exp (-finite_place_order v x) := by
  rw [finite_place_order, neg_neg, WithZero.exp_log ((Valuation.ne_zero_iff _).2 hx)]

private lemma div_at_iff_le_order {x : F} (hx : x ≠ 0) (n : ℕ) : DivAt_1 v x n ↔ (n : ℤ) ≤ finite_place_order v x := by
  rw [DivAt_1, valuation_eq_exp_neg_of_order_eq v hx, WithZero.exp_le_exp, neg_le_neg_iff]

private lemma one_point_order_mul {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    finite_place_order v (x * y) = finite_place_order v x + finite_place_order v y := by
  simp only [finite_place_order, map_mul]
  rw [WithZero.log_mul ((Valuation.ne_zero_iff _).2 hx) ((Valuation.ne_zero_iff _).2 hy)]
  ring

private lemma finite_place_order_pow_3 (x : F) (k : ℕ) : finite_place_order v (x ^ k) = k * finite_place_order v x := by
  simp only [finite_place_order, map_pow, WithZero.log_pow, nsmul_eq_mul]
  ring

private lemma finite_place_order_nonneg_of_div_at {x : F} (hx : x ≠ 0) (h : DivAt_1 v x 0) : 0 ≤ finite_place_order v x := by
  simpa using (div_at_iff_le_order v hx 0).1 h

private lemma finite_place_order_nat_cast_nonneg (k : ℕ) (hk : (k : F) ≠ 0) : 0 ≤ finite_place_order v (k : F) := by
  refine finite_place_order_nonneg_of_div_at v hk ?_
  have h := v.valuation_le_one (K := F) (k : 𝓞 F)
  simpa [DivAt_1] using h

private lemma div_at_zero_iff_integral (x : F) : DivAt_1 v x 0 ↔ x ∈ (v.valuation F).integer := by
  simp [DivAt_1, Valuation.mem_integer_iff]

private lemma integral_weierstrass_invariants {W : WeierstrassCurve F} (h : IntegralAt_1 v W) :
    DivAt_1 v W.c₄ 0 ∧ DivAt_1 v W.c₆ 0 ∧ DivAt_1 v W.Δ 0 := by
  obtain ⟨h₁, h₂, h₃, h₄, h₆⟩ := h
  rw [div_at_zero_iff_integral] at h₁ h₂ h₃ h₄ h₆
  rw [div_at_zero_iff_integral, div_at_zero_iff_integral, div_at_zero_iff_integral]
  let W₀ : WeierstrassCurve (v.valuation F).integer := ⟨⟨_, h₁⟩, ⟨_, h₂⟩, ⟨_, h₃⟩, ⟨_, h₄⟩, ⟨_, h₆⟩⟩
  have hW : W₀.map (v.valuation F).integer.subtype = W := by
    ext <;> rfl
  rw [← hW, WeierstrassCurve.map_c₄, WeierstrassCurve.map_c₆, WeierstrassCurve.map_Δ]
  exact ⟨W₀.c₄.2, W₀.c₆.2, W₀.Δ.2⟩

private lemma exists_local_uniform_crt (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0) :
    ∃ n : ℕ, ∃ W', IsModelAt_1 v W W' ∧ ¬ DivAt_1 v W'.Δ (n + 1) := by
  obtain ⟨ϖ, hϖ⟩ := v.valuation_exists_uniformizer F
  have h_ne_zero_1094 : ϖ ≠ 0 := by
    intro h
    rw [h, map_zero] at hϖ
    exact WithZero.exp_ne_zero hϖ.symm
  have h_loc_19816 : finite_place_order v ϖ = 1 := by simp [finite_place_order, hϖ]
  set N : ℕ := (finite_place_order v W.a₁).natAbs + (finite_place_order v W.a₂).natAbs + (finite_place_order v W.a₃).natAbs +
    (finite_place_order v W.a₄).natAbs + (finite_place_order v W.a₆).natAbs with hN
  have hc : ϖ ^ N ≠ 0 := pow_ne_zero _ h_ne_zero_1094
  have key : ∀ (k : ℕ) (y : F), 1 ≤ k → -(N : ℤ) ≤ finite_place_order v y → DivAt_1 v ((ϖ ^ N) ^ k * y) 0 := by
    intro k y hk hy
    by_cases hy0 : y = 0
    · simp [DivAt_1, hy0]
    rw [div_at_iff_le_order v (mul_ne_zero (pow_ne_zero _ hc) hy0), one_point_order_mul v (pow_ne_zero _ hc) hy0,
      finite_place_order_pow_3, finite_place_order_pow_3, h_loc_19816]
    have : (N : ℤ) ≤ (k : ℤ) * ((N : ℤ) * 1) := by nlinarith
    push_cast
    omega
  let C : WeierstrassCurve.VariableChange F := ⟨(Units.mk0 _ hc)⁻¹, 0, 0, 0⟩
  have h_loc_20016 : ((C.u⁻¹ : Fˣ) : F) = ϖ ^ N := by simp [C]
  refine ⟨(finite_place_order v (C • W).Δ).toNat, C • W, ⟨⟨C, rfl⟩, ?_⟩, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · have := key 1 W.a₁ le_rfl (by omega)
      simpa [WeierstrassCurve.variableChange_a₁, h_loc_20016, C] using this
    · have := key 2 W.a₂ (by norm_num) (by omega)
      simpa [WeierstrassCurve.variableChange_a₂, h_loc_20016, C] using this
    · have := key 3 W.a₃ (by norm_num) (by omega)
      simpa [WeierstrassCurve.variableChange_a₃, h_loc_20016, C] using this
    · have := key 4 W.a₄ (by norm_num) (by omega)
      simpa [WeierstrassCurve.variableChange_a₄, h_loc_20016, C] using this
    · have := key 6 W.a₆ (by norm_num) (by omega)
      simpa [WeierstrassCurve.variableChange_a₆, h_loc_20016, C] using this
  · have h_loc_21985 : (C • W).Δ ≠ 0 := by
      rw [WeierstrassCurve.variableChange_Δ]
      exact mul_ne_zero (pow_ne_zero _ (Units.ne_zero _)) hΔ
    rw [div_at_iff_le_order v h_loc_21985]
    omega

private lemma minimal_discriminant_order_formula {W W' : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) (hc₄ : W.c₄ ≠ 0)
    (h_loc_21644 : W.c₆ ≠ 0) (hW' : IsModelAt_1 v W W') (stable_subspace_of_commuting_span : ¬ DivAt_1 v W'.Δ (minDiscOrd_1 v W + 1)) :
    0 ≤ local_discriminant_order v W ∧ 0 ≤ local_szpiro_exponent v W := by
  obtain ⟨⟨C, rfl⟩, hint⟩ := hW'
  have hu : ((C.u⁻¹ : Fˣ) : F) ≠ 0 := Units.ne_zero _
  have h_loc_21985 : (C • W).Δ ≠ 0 := by
    rw [WeierstrassCurve.variableChange_Δ]
    exact mul_ne_zero (pow_ne_zero _ hu) hΔ
  have h_ne_zero_64 : (C • W).c₄ ≠ 0 := by
    rw [WeierstrassCurve.variableChange_c₄]
    exact mul_ne_zero (pow_ne_zero _ hu) hc₄
  have h_ne_zero_656 : (C • W).c₆ ≠ 0 := by
    rw [WeierstrassCurve.variableChange_c₆]
    exact mul_ne_zero (pow_ne_zero _ hu) h_loc_21644
  obtain ⟨i₄, i₆, h_arg_3283⟩ := integral_weierstrass_invariants v hint
  have h_loc_16831 := finite_place_order_nonneg_of_div_at v h_ne_zero_64 i₄
  have h_loc_5554 := finite_place_order_nonneg_of_div_at v h_ne_zero_656 i₆
  have h_loc_13886 := finite_place_order_nonneg_of_div_at v h_loc_21985 h_arg_3283
  have hle : finite_place_order v (C • W).Δ ≤ minDiscOrd_1 v W := by
    rw [div_at_iff_le_order v h_loc_21985] at stable_subspace_of_commuting_span
    push_cast at stable_subspace_of_commuting_span
    omega
  have has_independent_restrictions : (minDiscOrd_1 v W : ℤ) ≤ finite_place_order v (C • W).Δ := by
    have hmem : (finite_place_order v (C • W).Δ).toNat ∈
        {n : ℕ | ∃ W', IsModelAt_1 v W W' ∧ ¬ DivAt_1 v W'.Δ (n + 1)} := by
      refine ⟨C • W, ⟨⟨C, rfl⟩, hint⟩, ?_⟩
      rw [div_at_iff_le_order v h_loc_21985]
      omega
    have := Nat.sInf_le hmem
    rw [← minDiscOrd_1] at this
    omega
  have h_loc_13579 := congrArg (finite_place_order v) (WeierstrassCurve.variableChange_Δ W C)
  have e₄ := congrArg (finite_place_order v) (WeierstrassCurve.variableChange_c₄ W C)
  have e₆ := congrArg (finite_place_order v) (WeierstrassCurve.variableChange_c₆ W C)
  rw [one_point_order_mul v (pow_ne_zero _ hu) hΔ, finite_place_order_pow_3] at h_loc_13579
  rw [one_point_order_mul v (pow_ne_zero _ hu) hc₄, finite_place_order_pow_3] at e₄
  rw [one_point_order_mul v (pow_ne_zero _ hu) h_loc_21644, finite_place_order_pow_3] at e₆
  push_cast at h_loc_13579 e₄ e₆
  have hs : local_discriminant_order_1 v W = -finite_place_order v ((C.u : F))⁻¹ := by
    unfold local_discriminant_order_1
    omega
  simp only [local_discriminant_order, local_szpiro_exponent, hs]
  exact ⟨by omega, by omega⟩

private lemma local_conductor_exponent_nonneg {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) (hc₄ : W.c₄ ≠ 0)
    (h_loc_21644 : W.c₆ ≠ 0) : 0 ≤ local_conductor_exponent v W := by
  obtain ⟨W₀, h_loc_19809, stable_subspace_of_commuting_span⟩ : ∃ W', IsModelAt_1 v W W' ∧ ¬ DivAt_1 v W'.Δ (minDiscOrd_1 v W + 1) :=
    Nat.sInf_mem (exists_local_uniform_crt v W hΔ)
  obtain ⟨ha0, analytic_polynomial_condition_of_special_linear⟩ := minimal_discriminant_order_formula v hΔ hc₄ h_loc_21644 h_loc_19809 stable_subspace_of_commuting_span
  have h1728 := finite_place_order_nat_cast_nonneg v 1728 (by norm_num)
  push_cast at h1728
  unfold local_conductor_exponent
  omega

private lemma local_invariants_eq_zero {W : WeierstrassCurve F} (hint : IntegralAt_1 v W)
    (hΔ : v.valuation F W.Δ = 1) (h₄ : v.valuation F W.c₄ = 1) (h₆ : v.valuation F W.c₆ = 1)
    (h1728 : v.valuation F (1728 : F) = 1) :
    condExp_1 v W = 0 ∧ local_discriminant_order v W = 0 ∧ local_szpiro_exponent v W = 0 ∧ local_conductor_exponent v W = 0 := by
  have ho : ∀ y : F, v.valuation F y = 1 → finite_place_order v y = 0 := fun y h => by simp [finite_place_order, h]
  have hn : minDiscOrd_1 v W = 0 := by
    unfold minDiscOrd_1
    refine Nat.sInf_eq_zero.2 (Or.inl ⟨W, ⟨⟨1, (one_smul _ W).symm⟩, hint⟩, ?_⟩)
    rw [DivAt_1, hΔ, ← WithZero.exp_zero, WithZero.exp_le_exp]
    norm_num
  have hs : local_discriminant_order_1 v W = 0 := by simp [local_discriminant_order_1, ho _ hΔ, hn]
  refine ⟨by simp [condExp_1, hn], ?_, ?_, ?_⟩
  · simp [local_discriminant_order, hs, ho _ h₄]
  · simp [local_szpiro_exponent, hs, ho _ h₆]
  · simp [local_conductor_exponent, local_discriminant_order, local_szpiro_exponent, hs, ho _ h₄, ho _ h₆, ho _ h1728, hn]

end Local

variable {F : Type} [Field F] [NumberField F]

private lemma finite_valuation_ne_one_3 {y : F} (hy : y ≠ 0) :
    {v : HeightOneSpectrum (𝓞 F) | v.valuation F y ≠ 1}.Finite := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 F) y
  have analytic_polynomial_condition_of_special_linear : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have ha0 : a ≠ 0 := by
    rintro rfl
    simp at hy
  have hfin : ∀ c : 𝓞 F, c ≠ 0 → {v : HeightOneSpectrum (𝓞 F) | c ∈ v.asIdeal}.Finite :=
    fun c hc => (Ideal.finite_factors (I := Ideal.span {c}) (by simpa using hc)).subset
      fun v wed_100 => Ideal.dvd_span_singleton.2 wed_100
  have bounded_field_representation_one : ∀ (v : HeightOneSpectrum (𝓞 F)) (c : 𝓞 F), c ∉ v.asIdeal →
      v.valuation F (algebraMap (𝓞 F) F c) = 1 := fun v c hc =>
    le_antisymm (v.valuation_le_one c) (not_lt.1 fun h => hc ((v.valuation_lt_one_iff_mem c).1 h))
  refine ((hfin a ha0).union (hfin b analytic_polynomial_condition_of_special_linear)).subset fun v wed_100 => ?_
  by_contra h
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or] at h
  exact wed_100 (by rw [map_div₀, bounded_field_representation_one v a h.1, bounded_field_representation_one v b h.2, div_one])

private lemma sum_order_mul_log_norm_six_1 (T : Finset (HeightOneSpectrum (𝓞 F)))
    (hT : ∀ v ∉ T, v.valuation F (6 : F) = 1) :
    ∑ v ∈ T, (finite_place_order v (6 : F) : ℝ) * log (Ideal.absNorm v.asIdeal) = finrank ℚ F * log 6 := by
  have abv_100 : (6 : F) ≠ 0 := by norm_num
  have hpos : ∀ v : HeightOneSpectrum (𝓞 F), (0 : ℝ) < Ideal.absNorm v.asIdeal := fun v =>
    Nat.cast_pos.2 (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.1 v.ne_bot))
  have hnorm : ∀ v : HeightOneSpectrum (𝓞 F), ‖FinitePlace.embedding v (6 : F)‖ =
      (Ideal.absNorm v.asIdeal : ℝ) ^ (-finite_place_order v (6 : F)) := by
    intro v
    rw [FinitePlace.norm_embedding', valuation_eq_exp_neg_of_order_eq v abv_100,
      WithZeroMulInt.toNNReal_neg_apply _ WithZero.exp_ne_zero]
    have key : ∀ (k : ℤ) (h : WithZero.exp k ≠ 0), Multiplicative.toAdd (WithZero.unzero h) = k :=
      fun k h => rfl
    simp [key]
  have hp := FinitePlace.prod_eq_inv_abs_norm abv_100
  simp only [← finprod_comp_equiv FinitePlace.equivHeightOneSpectrum.symm,
    FinitePlace.equivHeightOneSpectrum_symm_apply] at hp
  rw [finprod_eq_prod_of_mulSupport_subset _ (s := T) fun v wed_100 => by
      by_contra h
      exact (Function.mem_mulSupport.1 wed_100) (by rw [hnorm]; simp [finite_place_order, hT v h])] at hp
  have hn : Algebra.norm ℚ (6 : F) = 6 ^ finrank ℚ F := by
    rw [show (6 : F) = algebraMap ℚ F 6 by simp, Algebra.norm_algebraMap]
  rw [hn] at hp
  have exh_100 := congrArg Real.log hp
  rw [Real.log_prod fun v _ => by rw [hnorm]; exact (zpow_pos (hpos v) _).ne'] at exh_100
  simp only [hnorm, Real.log_zpow] at exh_100
  push_cast at exh_100
  rw [abs_of_nonneg (by positivity), Real.log_inv, Real.log_pow] at exh_100
  have e : ∑ v ∈ T, (finite_place_order v (6 : F) : ℝ) * log (Ideal.absNorm v.asIdeal) =
      -∑ v ∈ T, (-(finite_place_order v (6 : F) : ℝ)) * log (Ideal.absNorm v.asIdeal) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [e, exh_100]
  ring

private lemma radical_j_bound (hloc : local_conductor_szpiro_inequality) {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0)
    (hc₄ : W.c₄ ≠ 0) (h_loc_21644 : W.c₆ ≠ 0) :
    (∑ᶠ v : HeightOneSpectrum (𝓞 F), (local_conductor_exponent v W : ℝ) * log (Ideal.absNorm v.asIdeal)) /
        finrank ℚ F + logarithmicRadical_1 (jInv_1 W / 1728) ≤
      (∑ᶠ v : HeightOneSpectrum (𝓞 F), (local_discriminant_order v W : ℝ) * log (Ideal.absNorm v.asIdeal)) /
        finrank ℚ F +
      (∑ᶠ v : HeightOneSpectrum (𝓞 F), (local_szpiro_exponent v W : ℝ) * log (Ideal.absNorm v.asIdeal)) /
        finrank ℚ F + logTameCond_1 W + 4 * log 6 := by
  classical
  have h1728 : (1728 : F) ≠ 0 := by norm_num
  have hx0 : jInv_1 W / 1728 ≠ 0 :=
    div_ne_zero (div_ne_zero (pow_ne_zero _ hc₄) hΔ) h1728
  have hx1 : jInv_1 W / 1728 - 1 = W.c₆ ^ 2 / (1728 * W.Δ) := by
    rw [jInv_1]
    field_simp
    linear_combination (-1 : F) * W.c_relation
  have h_ne_zero_906 : jInv_1 W / 1728 - 1 ≠ 0 := by
    rw [hx1]
    exact div_ne_zero (pow_ne_zero _ h_loc_21644) (mul_ne_zero h1728 hΔ)
  set x := jInv_1 W / 1728 with hx
  let L : List F := [W.a₁, W.a₂, W.a₃, W.a₄, W.a₆, W.Δ, W.c₄, W.c₆, 6, 1728, x, x - 1]
  have hS : (⋃ y ∈ {y | y ∈ L},
      {v : HeightOneSpectrum (𝓞 F) | y ≠ 0 ∧ v.valuation F y ≠ 1}).Finite :=
    Set.Finite.biUnion (List.finite_toSet L) fun y _ => by
      by_cases hy : y = 0
      · simp [hy]
      · exact (finite_valuation_ne_one_3 hy).subset fun v wed_100 => wed_100.2
  set T := hS.toFinset
  have good : ∀ v ∉ T, ∀ y ∈ L, y ≠ 0 → v.valuation F y = 1 := by
    intro v wed_100 y hy hy0
    by_contra h
    exact wed_100 (hS.mem_toFinset.2 (Set.mem_biUnion hy ⟨hy0, h⟩))
  have hint : ∀ v ∉ T, IntegralAt_1 v W := by
    intro v wed_100
    have hd : ∀ y ∈ L, DivAt_1 v y 0 := by
      intro y hy
      by_cases hy0 : y = 0
      · simp [DivAt_1, hy0]
      · simp [DivAt_1, good v wed_100 y hy hy0]
    exact ⟨hd _ (by simp [L]), hd _ (by simp [L]), hd _ (by simp [L]), hd _ (by simp [L]),
      hd _ (by simp [L])⟩
  have house_zero_2 : ∀ v ∉ T, condExp_1 v W = 0 ∧ local_discriminant_order v W = 0 ∧ local_szpiro_exponent v W = 0 ∧
      local_conductor_exponent v W = 0 := fun v wed_100 =>
    local_invariants_eq_zero v (hint v wed_100) (good v wed_100 _ (by simp [L]) hΔ) (good v wed_100 _ (by simp [L]) hc₄)
      (good v wed_100 _ (by simp [L]) h_loc_21644) (good v wed_100 _ (by simp [L]) h1728)
  have h_loc_17930 : ∀ v ∉ T, v.valuation F (6 : F) = 1 := fun v wed_100 =>
    good v wed_100 _ (by simp [L]) (by norm_num)
  have h_loc_9509 : ∀ v ∉ T, ¬ (v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1) := fun v wed_100 => by
    rw [not_or, not_not, not_not]
    exact ⟨good v wed_100 _ (by simp [L]) hx0, good v wed_100 _ (by simp [L]) h_ne_zero_906⟩
  have hsupp : ∀ φ : HeightOneSpectrum (𝓞 F) → ℝ, (∀ v ∉ T, φ v = 0) →
      ∑ᶠ v, φ v * log (Ideal.absNorm v.asIdeal) = ∑ v ∈ T, φ v * log (Ideal.absNorm v.asIdeal) := by
    intro φ hφ
    refine finsum_eq_sum_of_support_subset _ fun v wed_100 => ?_
    by_contra h
    exact (Function.mem_support.1 wed_100) (by simp [hφ v h])
  have h_loc_16674 := hsupp (fun v => (local_conductor_exponent v W : ℝ)) fun v wed_100 => by simp [(house_zero_2 v wed_100).2.2.2]
  have eA := hsupp (fun v => (local_discriminant_order v W : ℝ)) fun v wed_100 => by simp [(house_zero_2 v wed_100).2.1]
  have eB := hsupp (fun v => (local_szpiro_exponent v W : ℝ)) fun v wed_100 => by simp [(house_zero_2 v wed_100).2.2.1]
  have upper_half_plane_twist := hsupp (fun v => (condExp_1 v W : ℝ)) fun v wed_100 => by simp [(house_zero_2 v wed_100).1]
  have lie_adjoint_matrix : logarithmicRadical_1 x = (∑ v ∈ T, if (v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1) then
      log (Ideal.absNorm v.asIdeal : ℝ) else 0) / finrank ℚ F := by
    rw [logarithmicRadical_1]
    congr 1
    rw [finsum_congr fun v => finsum_eq_if]
    refine finsum_eq_sum_of_support_subset _ fun v wed_100 => ?_
    by_contra h
    exact (Function.mem_support.1 wed_100) (ite_eq_right (h_loc_9509 v h))
  rw [h_loc_16674, eA, eB, lie_adjoint_matrix, logTameCond_1, upper_half_plane_twist]
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ v ∈ T, (local_conductor_exponent v W : ℝ) * log (Ideal.absNorm v.asIdeal) +
      (if (v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1) then
        log (Ideal.absNorm v.asIdeal : ℝ) else 0) ≤
      (local_discriminant_order v W : ℝ) * log (Ideal.absNorm v.asIdeal) +
        (local_szpiro_exponent v W : ℝ) * log (Ideal.absNorm v.asIdeal) +
        (condExp_1 v W : ℝ) * log (Ideal.absNorm v.asIdeal) +
        4 * ((finite_place_order v (6 : F) : ℝ) * log (Ideal.absNorm v.asIdeal)) := by
    intro v _
    have h := hloc F v W hΔ hc₄ h_loc_21644
    rw [← hx] at h
    have hw : 0 ≤ log (Ideal.absNorm v.asIdeal : ℝ) := Real.log_natCast_nonneg _
    split_ifs at h ⊢
    · have h' : (local_conductor_exponent v W : ℝ) + 1 ≤
          (local_discriminant_order v W : ℝ) + local_szpiro_exponent v W + condExp_1 v W + 4 * finite_place_order v (6 : F) := by
        exact_mod_cast h
      nlinarith
    · have h' : (local_conductor_exponent v W : ℝ) + 0 ≤
          (local_discriminant_order v W : ℝ) + local_szpiro_exponent v W + condExp_1 v W + 4 * finite_place_order v (6 : F) := by
        exact_mod_cast h
      nlinarith
  have hsum := Finset.sum_le_sum exists_ad_nilpotent_eigenvector_of_row_pairings
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  rw [sum_order_mul_log_norm_six_1 T h_loc_17930] at hsum
  have hd : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.2 finrank_pos
  have h4 : 4 * log 6 = 4 * ((finrank ℚ F : ℝ) * log 6) / finrank ℚ F := by
    field_simp
  rw [h4, ← add_div, ← add_div, ← add_div, ← add_div]
  exact div_le_div_of_nonneg_right (by linarith) hd.le

theorem dedekind_weierstrass_theorem_1 : sharp_szpiro_of_height_and_discriminant_bounds := by
  intro hloc h_loc_8650 h_loc_12924 hgcd F _ _ W ε B hΔ hε h_le_8804 hB habc
  have exc_100 : log 2 < 1 := by
    have := Real.log_two_lt_d9
    norm_num at this
    linarith
  have he := Real.exp_one_gt_d9
  have h_le_5368 : log 6 < 2 := by
    have h2 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [Real.exp_one_pow]; norm_num
    rw [Real.log_lt_iff_lt_exp (by norm_num), h2]
    nlinarith
  have h_lt_507 : log 1728 < 9 := by
    have h_loc_102 : Real.exp 9 = Real.exp 1 ^ 9 := by rw [Real.exp_one_pow]; norm_num
    rw [Real.log_lt_iff_lt_exp (by norm_num), h_loc_102]
    have h_loc_8971 : (2.7 : ℝ) ^ 9 < Real.exp 1 ^ 9 :=
      pow_lt_pow_left₀ (by linarith) (by norm_num) (by norm_num)
    norm_num at h_loc_8971 ⊢
    linarith
  have h_le_6648 : 0 ≤ log 6 := Real.log_nonneg (by norm_num)
  have h_le_4854 : 0 ≤ log 1728 := Real.log_nonneg (by norm_num)
  have hf : 0 ≤ logTameCond_1 W := div_nonneg (finsum_nonneg fun v =>
    mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)) (Nat.cast_nonneg _)
  have h_loc_16179 : 0 ≤ (1 - 5 * ε) / 6 := by linarith
  by_cases hc : W.c₄ ≠ 0 ∧ W.c₆ ≠ 0
  · obtain ⟨hc₄, h_loc_21644⟩ := hc
    have h_loc_19600 := habc hc₄ h_loc_21644
    obtain ⟨-, h3, h2⟩ := h_loc_8650 F W hΔ hc₄ h_loc_21644
    have hn := hgcd F W hΔ hc₄ h_loc_21644
    have hl := radical_j_bound hloc hΔ hc₄ h_loc_21644
    have hG : 0 ≤ (∑ᶠ v : HeightOneSpectrum (𝓞 F), (local_conductor_exponent v W : ℝ) *
        log (Ideal.absNorm v.asIdeal)) / finrank ℚ F :=
      div_nonneg (finsum_nonneg fun v => mul_nonneg (by exact_mod_cast local_conductor_exponent_nonneg v hΔ hc₄ h_loc_21644)
        (Real.log_natCast_nonneg _)) (Nat.cast_nonneg _)
    generalize (∑ᶠ v : HeightOneSpectrum (𝓞 F), (local_conductor_exponent v W : ℝ) *
        log (Ideal.absNorm v.asIdeal)) / finrank ℚ F = G at hl hG h3 h2 hn
    generalize (∑ᶠ v : HeightOneSpectrum (𝓞 F), (local_discriminant_order v W : ℝ) *
        log (Ideal.absNorm v.asIdeal)) / finrank ℚ F = A at hl h3
    generalize (∑ᶠ v : HeightOneSpectrum (𝓞 F), (local_szpiro_exponent v W : ℝ) *
        log (Ideal.absNorm v.asIdeal)) / finrank ℚ F = block_fractional_action at hl h2
    generalize logarithmicRadical_1 (jInv_1 W / 1728) = N at hl h_loc_19600
    generalize ht (jInv_1 W / 1728) = h at h_loc_19600 h3 h2 hn
    generalize logTameCond_1 W = f at hl hf ⊢
    generalize naiveCurveHeight_1 W = n at hn ⊢
    have e1 : N ≤ (h + G) / 3 + (h + G + log 2) / 2 + f + 4 * log 6 - G := by linarith
    have e2 := mul_le_mul_of_nonneg_left e1 (by linarith : (0 : ℝ) ≤ 1 + ε)
    have spe_100 : 0 ≤ ε * G := mul_nonneg hε.le hG
    have finite_prime_condition_of_max_valuation_diff := mul_le_mul_of_nonneg_left hn h_loc_16179
    nlinarith
  · have hc' : W.c₄ = 0 ∨ W.c₆ = 0 := by tauto
    have hs := h_loc_12924 F W hΔ hc'
    have h_loc_5629 : ∀ σ : F →+* ℂ, log (max 1 ‖σ (jInv_1 W)‖) ≤ log 1728 := by
      intro σ
      rcases hc' with h | h
      · simp [jInv_1, h, h_le_4854]
      · have hj : jInv_1 W = 1728 := by
          rw [jInv_1, div_eq_iff hΔ]
          linear_combination (-1 : F) * W.c_relation + W.c₆ * h
        rw [hj, map_ofNat]
        norm_num
    have h_loc_1904 : (∑ σ : F →+* ℂ, log (max 1 ‖σ (jInv_1 W)‖)) / finrank ℚ F ≤ log 1728 := by
      have hd : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.2 finrank_pos
      rw [div_le_iff₀ hd]
      calc ∑ σ : F →+* ℂ, log (max 1 ‖σ (jInv_1 W)‖) ≤ ∑ _σ : F →+* ℂ, log 1728 :=
            Finset.sum_le_sum fun σ _ => h_loc_5629 σ
        _ = log 1728 * finrank ℚ F := by
            rw [Finset.sum_const, Finset.card_univ, NumberField.Embeddings.card, nsmul_eq_mul]
            ring
    have h_loc_21909 : naiveCurveHeight_1 W ≤ 5 * logTameCond_1 W + 12 * log 6 + log 1728 := by
      rw [naiveCurveHeight_1]
      linarith
    generalize logTameCond_1 W = f at hf h_loc_21909 ⊢
    generalize naiveCurveHeight_1 W = n at h_loc_21909 ⊢
    have finite_prime_condition_of_max_valuation_diff := mul_le_mul_of_nonneg_left h_loc_21909 h_loc_16179
    have integral_polynomial_hypothesis_of_aux_conditions : 0 ≤ ε * (5 * f + 12 * log 6 + log 1728) := mul_nonneg hε.le (by linarith)
    have eval_zero_combination_eq_sq : 0 ≤ ε * (f + 9 - log 2) := mul_nonneg hε.le (by linarith)
    nlinarith

end Corollaries_1
