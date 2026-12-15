module

public import P.WeierstrassRepresentationSpace_M92196

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 IsDedekindDomain NumberField Real Module WeierstrassCurve

variable {F : Type} [Field F] [NumberField F]

private lemma one_le_of_exp_neg_one_lt {x : WithZero (Multiplicative ℤ)}
    (h : WithZero.exp (-1) < x) : 1 ≤ x := by
  have hx : x ≠ 0 := ne_zero_of_lt h
  rw [← WithZero.exp_zero, ← WithZero.le_log_iff_exp_le hx]
  have := (WithZero.lt_log_iff_exp_lt hx).2 h
  omega

private lemma log_abs_norm_nonneg (v : HeightOneSpectrum (𝓞 F)) :
    0 ≤ log (Ideal.absNorm v.asIdeal : ℝ) :=
  Real.log_natCast_nonneg _

private lemma integral_model_conductor_bound (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F)
    (hΔ : W.Δ ≠ 0) (h₁ : v.valuation F W.a₁ ≤ 1) (h₂ : v.valuation F W.a₂ ≤ 1)
    (h₃ : v.valuation F W.a₃ ≤ 1) (h₄ : v.valuation F W.a₄ ≤ 1) (h₆ : v.valuation F W.a₆ ≤ 1)
    (hinv : v.valuation F W.Δ⁻¹ ≤ 1) : condExp_1 v W = 0 := by
  have stable_subspace_of_commuting_span : minDiscOrd_1 v W = 0 := by
    refine Nat.sInf_eq_zero.2 (Or.inl ⟨W, ⟨⟨1, (one_smul _ _).symm⟩, ?_⟩, ?_⟩)
    · simp only [IntegralAt_1, DivAt_1, Nat.cast_zero, neg_zero, WithZero.exp_zero]
      exact ⟨h₁, h₂, h₃, h₄, h₆⟩
    · have hpos : 0 < v.valuation F W.Δ := by
        rw [pos_iff_ne_zero, Valuation.ne_zero_iff]
        exact hΔ
      rw [map_inv₀, inv_le_one₀ hpos] at hinv
      simp only [DivAt_1, not_le]
      exact lt_of_lt_of_le (by simp) hinv
  simp [condExp_1, stable_subspace_of_commuting_span]

private lemma one_lt_j_valuation_of_conductor_one (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F)
    (hΔ : W.Δ ≠ 0) (h : condExp_1 v W = 1) : 1 < v.valuation F (jInv_1 W) := by
  have stable_subspace_of_commuting_span : minDiscOrd_1 v W ≠ 0 := by
    intro h0
    simp [condExp_1, h0] at h
  obtain ⟨W', ⟨⟨C, rfl⟩, hint⟩, -, hc₄⟩ : ∃ W', IsModelAt_1 v W W' ∧
      ¬ DivAt_1 v W'.Δ (minDiscOrd_1 v W + 1) ∧ ¬ DivAt_1 v W'.c₄ 1 := by
    by_contra eva_108
    simp [condExp_1, stable_subspace_of_commuting_span, eva_108] at h
  have height_ratio_le : DivAt_1 v (C • W).Δ 1 := by
    by_contra hnd
    exact stable_subspace_of_commuting_span (Nat.sInf_eq_zero.2 (Or.inl ⟨C • W, ⟨⟨C, rfl⟩, hint⟩, by simpa using hnd⟩))
  have h_loc_21985 : (C • W).Δ ≠ 0 := by
    rw [variableChange_Δ]
    exact mul_ne_zero (by simp) hΔ
  have hj : jInv_1 W = (C • W).c₄ ^ 3 / (C • W).Δ := by
    rw [jInv_1, variableChange_c₄, variableChange_Δ]
    field_simp
  have hc : 1 ≤ v.valuation F (C • W).c₄ :=
    one_le_of_exp_neg_one_lt (by simpa [DivAt_1] using hc₄)
  rw [hj, map_div₀, map_pow, lt_div_iff₀ ((Valuation.pos_iff _).2 h_loc_21985), one_mul]
  calc v.valuation F (C • W).Δ ≤ WithZero.exp (-1) := by simpa [DivAt_1] using height_ratio_le
    _ < 1 := by simp
    _ ≤ v.valuation F (C • W).c₄ ^ 3 := one_le_pow₀ hc

private lemma conductor_exponent_le_indicators (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0) :
    (condExp_1 v W : ℝ) ≤ (if 1 < v.valuation F (jInv_1 W) then 1 else 0) +
      2 * (if condExp_1 v W = 2 then 1 else 0) := by
  have hle : condExp_1 v W ≤ 2 := by
    unfold condExp_1
    split_ifs <;> omega
  rcases (by omega : condExp_1 v W = 0 ∨ condExp_1 v W = 1 ∨ condExp_1 v W = 2) with h | h | h
  · rw [h]
    split_ifs <;> norm_num
  · simp only [h, one_lt_j_valuation_of_conductor_one v W hΔ h, ↓reduceIte]
    norm_num
  · simp only [h, ↓reduceIte]
    split_ifs <;> norm_num

theorem weierstrass_arithmetic_bound_3 : log_tame_conductor_le_and_height_nonneg := by
  intro F _ _ W hΔ
  set L : HeightOneSpectrum (𝓞 F) → ℝ := fun v => log (Ideal.absNorm v.asIdeal)
  have hL : ∀ v, 0 ≤ L v := fun v => log_abs_norm_nonneg v
  have log_height_add_le_of_finrank_le : 0 ≤ elliptic_curve_height W :=
    div_nonneg (finsum_nonneg fun v => finsum_nonneg fun _ => hL v) (Nat.cast_nonneg _)
  refine ⟨?_, log_height_add_le_of_finrank_le⟩
  let S : Set (HeightOneSpectrum (𝓞 F)) :=
    HeightOneSpectrum.Support (𝓞 F) W.a₁ ∪ HeightOneSpectrum.Support (𝓞 F) W.a₂ ∪
      HeightOneSpectrum.Support (𝓞 F) W.a₃ ∪ HeightOneSpectrum.Support (𝓞 F) W.a₄ ∪
      HeightOneSpectrum.Support (𝓞 F) W.a₆ ∪ HeightOneSpectrum.Support (𝓞 F) W.Δ⁻¹ ∪
      HeightOneSpectrum.Support (𝓞 F) (jInv_1 W)
  have hS : S.Finite := by
    simp only [S]
    repeat' apply Set.Finite.union
    all_goals exact HeightOneSpectrum.Support.finite _ _
  have h_exists_120 : ∀ v ∉ S, condExp_1 v W = 0 := by
    intro v wed_100
    simp only [S, Set.mem_union, HeightOneSpectrum.Support, Set.mem_ofPred_eq, not_or,
      not_lt] at wed_100
    obtain ⟨⟨⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, h₆⟩, hinv⟩, -⟩ := wed_100
    exact integral_model_conductor_bound v W hΔ h₁ h₂ h₃ h₄ h₆ hinv
  have h_loc_23654 : ∀ v ∉ S, ¬ 1 < v.valuation F (jInv_1 W) := fun v wed_100 h =>
    wed_100 (Set.mem_union_right _ h)
  have e₁ : ∑ᶠ v, (condExp_1 v W : ℝ) * L v = ∑ v ∈ hS.toFinset, (condExp_1 v W : ℝ) * L v := by
    refine finsum_eq_sum_of_support_subset _ fun v wed_100 => ?_
    rw [Set.Finite.coe_toFinset]
    by_contra h
    simp [h_exists_120 v h] at wed_100
  have e₂ : ∑ᶠ (v) (_ : 1 < v.valuation F (jInv_1 W)), L v =
      ∑ v ∈ hS.toFinset, if 1 < v.valuation F (jInv_1 W) then L v else 0 := by
    simp only [finsum_eq_if]
    refine finsum_eq_sum_of_support_subset _ fun v wed_100 => ?_
    rw [Set.Finite.coe_toFinset]
    by_contra h
    simp [h_loc_23654 v h] at wed_100
  have e₃ : ∑ᶠ (v) (_ : condExp_1 v W = 2), L v =
      ∑ v ∈ hS.toFinset, if condExp_1 v W = 2 then L v else 0 := by
    simp only [finsum_eq_if]
    refine finsum_eq_sum_of_support_subset _ fun v wed_100 => ?_
    rw [Set.Finite.coe_toFinset]
    by_contra h
    simp [h_exists_120 v h] at wed_100
  simp only [logTameCond_1, arithmetic_height, elliptic_curve_height]
  rw [e₁, e₂, e₃, mul_div_assoc', ← add_div, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun v _ => ?_) (Nat.cast_nonneg _)
  calc (condExp_1 v W : ℝ) * L v ≤ ((if 1 < v.valuation F (jInv_1 W) then 1 else 0) +
      2 * (if condExp_1 v W = 2 then 1 else 0)) * L v :=
        mul_le_mul_of_nonneg_right (conductor_exponent_le_indicators v W hΔ) (hL v)
    _ = _ := by split_ifs <;> ring

end Corollaries_1
