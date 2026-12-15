module
public import P.FinitePlaceOrder_M44073
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

public section

namespace Corollaries_1

open AbcStatement_1 IsDedekindDomain NumberField Real Module Height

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

private lemma finite_place_order_inv_1 (x : F) : finite_place_order v x⁻¹ = -finite_place_order v x := by
  simp only [finite_place_order, map_inv₀, WithZero.log_inv]

private lemma finite_place_order_neg (x : F) : finite_place_order v (-x) = finite_place_order v x := by
  simp only [finite_place_order, Valuation.map_neg]

private lemma reduced_evaluation_eq_one_iff {x : F} (hx : x ≠ 0) :
    v.valuation F x = 1 ↔ finite_place_order v x = 0 := by
  rw [valuation_eq_exp_neg_of_order_eq v hx, ← WithZero.exp_zero, WithZero.exp_inj, neg_eq_zero]

private lemma finite_place_order_nonneg_of_div_at {x : F} (hx : x ≠ 0) (h : DivAt_1 v x 0) : 0 ≤ finite_place_order v x := by
  simpa using (div_at_iff_le_order v hx 0).1 h

private lemma finite_place_order_nat_cast_nonneg (k : ℕ) (hk : (k : F) ≠ 0) : 0 ≤ finite_place_order v (k : F) := by
  refine finite_place_order_nonneg_of_div_at v hk ?_
  have h := v.valuation_le_one (K := F) (k : 𝓞 F)
  simpa [DivAt_1] using h

private lemma min_order_le_order_sub {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x - y ≠ 0) :
    min (finite_place_order v x) (finite_place_order v y) ≤ finite_place_order v (x - y) := by
  have h := Valuation.map_sub (v.valuation F) x y
  rw [valuation_eq_exp_neg_of_order_eq v hx, valuation_eq_exp_neg_of_order_eq v hy, valuation_eq_exp_neg_of_order_eq v hxy] at h
  rcases le_max_iff.1 h with h | h <;> rw [WithZero.exp_le_exp] at h <;> omega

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

private lemma discriminant_order_eq_minimal_add {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) :
    finite_place_order v W.Δ = minDiscOrd_1 v W + 12 * local_discriminant_order_1 v W := by
  obtain ⟨W', hW', stable_subspace_of_commuting_span⟩ : ∃ W', IsModelAt_1 v W W' ∧ ¬ DivAt_1 v W'.Δ (minDiscOrd_1 v W + 1) :=
    Nat.sInf_mem (exists_local_uniform_crt v W hΔ)
  obtain ⟨⟨C, rfl⟩, hint⟩ := hW'
  have hu : ((C.u⁻¹ : Fˣ) : F) ≠ 0 := Units.ne_zero _
  have h_loc_21985 : (C • W).Δ ≠ 0 := by
    rw [WeierstrassCurve.variableChange_Δ]
    exact mul_ne_zero (pow_ne_zero _ hu) hΔ
  have h_loc_13886 : 0 ≤ finite_place_order v (C • W).Δ := by
    refine finite_place_order_nonneg_of_div_at v h_loc_21985 ?_
    obtain ⟨h₁, h₂, h₃, h₄, h₆⟩ := hint
    have hmem : ∀ y : F, DivAt_1 v y 0 → y ∈ (v.valuation F).integer := fun y h => by
      simpa [DivAt_1, Valuation.mem_integer_iff] using h
    let W₀ : WeierstrassCurve (v.valuation F).integer :=
      ⟨⟨_, hmem _ h₁⟩, ⟨_, hmem _ h₂⟩, ⟨_, hmem _ h₃⟩, ⟨_, hmem _ h₄⟩, ⟨_, hmem _ h₆⟩⟩
    have hW : W₀.map (v.valuation F).integer.subtype = C • W := by
      ext <;> rfl
    have := W₀.Δ.2
    rw [Valuation.mem_integer_iff] at this
    simpa [DivAt_1, ← hW, WeierstrassCurve.map_Δ] using this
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
  rw [one_point_order_mul v (pow_ne_zero _ hu) hΔ, finite_place_order_pow_3] at h_loc_13579
  push_cast at h_loc_13579
  unfold local_discriminant_order_1
  omega

private lemma order_j_invariant_constant_nonneg : 0 ≤ finite_place_order v (1728 : F) := by
  exact_mod_cast finite_place_order_nat_cast_nonneg v 1728 (by norm_num)

private lemma order_normalized_j_invariant {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) (hc₄ : W.c₄ ≠ 0)
    (h_loc_21644 : W.c₆ ≠ 0) :
    finite_place_order v (jInv_1 W / 1728) = 3 * finite_place_order v W.c₄ - finite_place_order v W.Δ - finite_place_order v (1728 : F) ∧
      finite_place_order v (jInv_1 W / 1728 - 1) = 2 * finite_place_order v W.c₆ - finite_place_order v W.Δ - finite_place_order v (1728 : F) := by
  have h1728 : (1728 : F) ≠ 0 := by norm_num
  have hx : jInv_1 W / 1728 = W.c₄ ^ 3 * W.Δ⁻¹ * (1728 : F)⁻¹ := by
    rw [jInv_1]
    ring
  have hx1 : jInv_1 W / 1728 - 1 = W.c₆ ^ 2 * W.Δ⁻¹ * (1728 : F)⁻¹ := by
    rw [jInv_1]
    field_simp
    linear_combination -W.c_relation
  constructor
  · rw [hx, one_point_order_mul v (mul_ne_zero (pow_ne_zero _ hc₄) (inv_ne_zero hΔ)) (inv_ne_zero h1728),
      one_point_order_mul v (pow_ne_zero _ hc₄) (inv_ne_zero hΔ), finite_place_order_pow_3, finite_place_order_inv_1, finite_place_order_inv_1]
    push_cast
    ring
  · rw [hx1, one_point_order_mul v (mul_ne_zero (pow_ne_zero _ h_loc_21644) (inv_ne_zero hΔ)) (inv_ne_zero h1728),
      one_point_order_mul v (pow_ne_zero _ h_loc_21644) (inv_ne_zero hΔ), finite_place_order_pow_3, finite_place_order_inv_1, finite_place_order_inv_1]
    push_cast
    ring

private lemma discriminant_order_le_conductor_bound {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) (hc₄ : W.c₄ ≠ 0)
    (h_loc_21644 : W.c₆ ≠ 0) :
    (minDiscOrd_1 v W : ℤ) ≤ max 0 (-finite_place_order v (jInv_1 W / 1728)) + local_conductor_exponent v W ∧
      3 * local_discriminant_order v W ≤ max 0 (finite_place_order v (jInv_1 W / 1728)) + local_conductor_exponent v W ∧
      2 * local_szpiro_exponent v W ≤ max 0 (finite_place_order v (jInv_1 W / 1728 - 1)) + local_conductor_exponent v W := by
  have hshift := discriminant_order_eq_minimal_add v hΔ
  have o := order_j_invariant_constant_nonneg v
  obtain ⟨h_loc_3758, h_loc_3005⟩ := order_normalized_j_invariant v hΔ hc₄ h_loc_21644
  have h1728 : (1728 : F) ≠ 0 := by norm_num
  have hk : (1728 : F) * W.Δ ≠ 0 := mul_ne_zero h1728 hΔ
  have e₁ := W.c_relation
  have u₁ := min_order_le_order_sub v (pow_ne_zero 3 hc₄) (pow_ne_zero 2 h_loc_21644) (e₁ ▸ hk)
  rw [← e₁, one_point_order_mul v h1728 hΔ, finite_place_order_pow_3, finite_place_order_pow_3] at u₁
  have e₂ : W.c₄ ^ 3 - 1728 * W.Δ = W.c₆ ^ 2 := by linear_combination -e₁
  have finite_index_system_data := min_order_le_order_sub v (pow_ne_zero 3 hc₄) hk (e₂ ▸ pow_ne_zero 2 h_loc_21644)
  rw [e₂, one_point_order_mul v h1728 hΔ, finite_place_order_pow_3, finite_place_order_pow_3] at finite_index_system_data
  have e₃ : W.c₆ ^ 2 - -(1728 * W.Δ) = W.c₄ ^ 3 := by linear_combination e₁
  have u₃ := min_order_le_order_sub v (pow_ne_zero 2 h_loc_21644) (neg_ne_zero.2 hk)
    (e₃ ▸ pow_ne_zero 3 hc₄)
  rw [e₃, finite_place_order_neg, one_point_order_mul v h1728 hΔ, finite_place_order_pow_3, finite_place_order_pow_3] at u₃
  unfold local_conductor_exponent local_discriminant_order local_szpiro_exponent
  rw [h_loc_3758, h_loc_3005]
  push_cast at u₁ finite_index_system_data u₃ ⊢
  omega

private lemma log_abs_norm_nonneg : 0 ≤ log (Ideal.absNorm v.asIdeal : ℝ) :=
  Real.log_nonneg (by exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v).le)

private lemma pos_log_eq_neg_order_mul_log_norm {y : F} (hy : y ≠ 0) :
    log⁺ (FinitePlace.equivHeightOneSpectrum.symm v y) =
      ((max 0 (-finite_place_order v y) : ℤ) : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ) := by
  rw [FinitePlace.equivHeightOneSpectrum_symm_apply, FinitePlace.norm_embedding',
    valuation_eq_exp_neg_of_order_eq v hy, WithZero.exp_eq_coe_ofAdd,
    WithZeroMulInt.toNNReal_neg_apply _ WithZero.coe_ne_zero]
  simp only [WithZero.unzero_coe, toAdd_ofAdd, NNReal.coe_zpow, NNReal.coe_natCast]
  rw [show ∀ r : ℝ, log⁺ r = max 0 (log r) from fun r => rfl, Real.log_zpow, Int.cast_max,
    Int.cast_zero, max_mul_of_nonneg _ _ (log_abs_norm_nonneg v), zero_mul]

end Local

section absolute_value_sum_dedekind_condition

variable {F : Type} [Field F] [NumberField F]

private lemma finite_pole_sum_le_log_height {y : F} (hy : y ≠ 0) :
    ∑ᶠ v : HeightOneSpectrum (𝓞 F),
        ((max 0 (-finite_place_order v y) : ℤ) : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ) ≤ logHeight₁ y := by
  rw [NumberField.logHeight₁_eq]
  have hinf : 0 ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) * log⁺ (w y) :=
    Finset.sum_nonneg fun w _ => mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg
  have hfin : ∑ᶠ w : FinitePlace F, log⁺ (w y) = ∑ᶠ v : HeightOneSpectrum (𝓞 F),
      ((max 0 (-finite_place_order v y) : ℤ) : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ) := by
    rw [← finsum_comp_equiv FinitePlace.equivHeightOneSpectrum.symm]
    exact finsum_congr fun v => pos_log_eq_neg_order_mul_log_norm v hy
  linarith

private lemma sum_pos_order_log_norm_le_log_height {y : F} (hy : y ≠ 0) :
    ∑ᶠ v : HeightOneSpectrum (𝓞 F),
        ((max 0 (finite_place_order v y) : ℤ) : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ) ≤ logHeight₁ y := by
  have h := finite_pole_sum_le_log_height (inv_ne_zero hy)
  simp only [finite_place_order_inv_1, neg_neg] at h
  rwa [Height.logHeight₁_inv] at h

private lemma finite_valuation_ne_one_3 {y : F} (hy : y ≠ 0) :
    {v : HeightOneSpectrum (𝓞 F) | v.valuation F y ≠ 1}.Finite := by
  have h : (Function.mulSupport fun w : FinitePlace F => w y).Finite :=
    FinitePlace.hasFiniteMulSupport hy
  refine (h.preimage FinitePlace.equivHeightOneSpectrum.symm.injective.injOn).subset ?_
  intro v wed_100
  simp only [Set.mem_preimage, Function.mem_mulSupport, Set.mem_ofPred_eq] at wed_100 ⊢
  rw [FinitePlace.equivHeightOneSpectrum_symm_apply, FinitePlace.norm_embedding', ne_eq,
    NNReal.coe_eq_one, WithZeroMulInt.toNNReal_eq_one_iff _ _
      (ne_of_gt (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v))]
  exact wed_100

private lemma finite_nonintegral_places (y : F) :
    {v : HeightOneSpectrum (𝓞 F) | ¬ DivAt_1 v y 0}.Finite := by
  by_cases hy : y = 0
  · simp [DivAt_1, hy]
  refine (finite_valuation_ne_one_3 hy).subset fun v wed_100 => ?_
  simp only [Set.mem_ofPred_eq] at wed_100 ⊢
  intro h
  exact wed_100 (by simp [DivAt_1, h])

private lemma weighted_log_norm_sum_le {S : Set (HeightOneSpectrum (𝓞 F))} (hS : S.Finite)
    {f g h : HeightOneSpectrum (𝓞 F) → ℤ} (hf : ∀ v ∉ S, f v = 0) (hg : ∀ v ∉ S, g v = 0)
    (hh : ∀ v ∉ S, h v = 0) (hle : ∀ v, f v ≤ g v + h v) :
    ∑ᶠ v, (f v : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ) ≤
      ∑ᶠ v, (g v : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ) +
        ∑ᶠ v, (h v : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ) := by
  have fin : ∀ k : HeightOneSpectrum (𝓞 F) → ℤ, (∀ v ∉ S, k v = 0) →
      (Function.support fun v => (k v : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ)).Finite :=
    fun k hk => hS.subset fun v wed_100 => by
      by_contra h_mem_1658
      exact wed_100 (by simp [hk v h_mem_1658])
  rw [← finsum_add_distrib (fin g hg) (fin h hh)]
  refine finsum_le_finsum (fin f hf) ?_ fun v => ?_
  · refine (fin (g + h) fun v wed_100 => by simp [hg v wed_100, hh v wed_100]).subset fun v wed_100 => ?_
    simp only [Function.mem_support, Pi.add_apply, Int.cast_add] at wed_100 ⊢
    rwa [← add_mul] at wed_100
  · rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (by rw [← Int.cast_add]; exact Int.cast_le.2 (hle v))
      (log_abs_norm_nonneg v)

end absolute_value_sum_dedekind_condition

theorem weierstrass_field_condition_holds_1 : szpiro_height_bound := by
  intro F _ _ W hΔ hc₄ h_loc_21644
  set x := jInv_1 W / 1728 with h_arg_1444
  have h1728 : (1728 : F) ≠ 0 := by norm_num
  have hx0 : x ≠ 0 := by
    rw [h_arg_1444, jInv_1]
    exact div_ne_zero (div_ne_zero (pow_ne_zero _ hc₄) hΔ) h1728
  have h_ne_zero_906 : x - 1 ≠ 0 := by
    rw [h_arg_1444, jInv_1, sub_ne_zero]
    intro h
    rw [div_div, div_eq_one_iff_eq (mul_ne_zero hΔ h1728)] at h
    apply h_loc_21644
    have := W.c_relation
    have h2 : W.c₆ ^ 2 = 0 := by linear_combination h + this
    exact pow_eq_zero_iff (two_ne_zero) |>.1 h2
  set S : Set (HeightOneSpectrum (𝓞 F)) :=
    {v | ¬ DivAt_1 v W.a₁ 0} ∪ {v | ¬ DivAt_1 v W.a₂ 0} ∪ {v | ¬ DivAt_1 v W.a₃ 0} ∪
      {v | ¬ DivAt_1 v W.a₄ 0} ∪ {v | ¬ DivAt_1 v W.a₆ 0} ∪ {v | v.valuation F W.Δ ≠ 1} ∪
      {v | v.valuation F W.c₄ ≠ 1} ∪ {v | v.valuation F W.c₆ ≠ 1} ∪
      {v | v.valuation F (1728 : F) ≠ 1} with h_loc_17124
  have hS : S.Finite := by
    simp only [h_loc_17124]
    exact ((((((((finite_nonintegral_places _).union (finite_nonintegral_places _)).union
      (finite_nonintegral_places _)).union (finite_nonintegral_places _)).union (finite_nonintegral_places _)).union
      (finite_valuation_ne_one_3 hΔ)).union (finite_valuation_ne_one_3 hc₄)).union
      (finite_valuation_ne_one_3 h_loc_21644)).union (finite_valuation_ne_one_3 h1728)
  have out : ∀ v ∉ S, minDiscOrd_1 v W = 0 ∧ local_discriminant_order v W = 0 ∧ local_szpiro_exponent v W = 0 ∧
      local_conductor_exponent v W = 0 ∧ finite_place_order v x = 0 ∧ finite_place_order v (x - 1) = 0 := by
    intro v wed_100
    simp only [h_loc_17124, Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at wed_100
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, h₆⟩, h_loc_17330⟩, h_arg_1011⟩, h_arg_10536⟩, h_loc_4887⟩ := wed_100
    rw [reduced_evaluation_eq_one_iff v hΔ] at h_loc_17330
    rw [reduced_evaluation_eq_one_iff v hc₄] at h_arg_1011
    rw [reduced_evaluation_eq_one_iff v h_loc_21644] at h_arg_10536
    rw [reduced_evaluation_eq_one_iff v h1728] at h_loc_4887
    have hn : minDiscOrd_1 v W = 0 := by
      refine Nat.le_zero.1 (Nat.sInf_le ⟨W, ⟨⟨1, (one_smul _ _).symm⟩, h₁, h₂, h₃, h₄, h₆⟩, ?_⟩)
      rw [div_at_iff_le_order v hΔ]
      omega
    have hs : local_discriminant_order_1 v W = 0 := by
      simp [local_discriminant_order_1, hn, h_loc_17330]
    obtain ⟨h_loc_3758, h_loc_3005⟩ := order_normalized_j_invariant v hΔ hc₄ h_loc_21644
    refine ⟨hn, ?_, ?_, ?_, ?_, ?_⟩
    · simp [local_discriminant_order, hs, h_arg_1011]
    · simp [local_szpiro_exponent, hs, h_arg_10536]
    · simp [local_conductor_exponent, local_discriminant_order, local_szpiro_exponent, hs, h_arg_1011, h_arg_10536, hn, h_loc_4887]
    · rw [h_loc_3758]
      omega
    · rw [h_loc_3005]
      omega
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hH : ht x = logHeight₁ x / finrank ℚ F := rfl
  rw [hH]
  set G := ∑ᶠ v : HeightOneSpectrum (𝓞 F), (local_conductor_exponent v W : ℝ) * log (Ideal.absNorm v.asIdeal)
  refine ⟨?_, ?_, ?_⟩
  · have key := weighted_log_norm_sum_le hS (f := fun v => (minDiscOrd_1 v W : ℤ))
      (g := fun v => max 0 (-finite_place_order v x)) (h := fun v => local_conductor_exponent v W)
      (fun v wed_100 => by simp [(out v wed_100).1]) (fun v wed_100 => by simp [(out v wed_100).2.2.2.2.1])
      (fun v wed_100 => (out v wed_100).2.2.2.1) (fun v => (discriminant_order_le_conductor_bound v hΔ hc₄ h_loc_21644).1)
    have hp := finite_pole_sum_le_log_height (F := F) hx0
    simp only [Int.cast_natCast] at key
    rw [logMinDisc_1, ← add_div]
    exact div_le_div_of_nonneg_right (by linarith) hd.le
  · have key := weighted_log_norm_sum_le hS (f := fun v => 3 * local_discriminant_order v W)
      (g := fun v => max 0 (finite_place_order v x)) (h := fun v => local_conductor_exponent v W)
      (fun v wed_100 => by simp [(out v wed_100).2.1]) (fun v wed_100 => by simp [(out v wed_100).2.2.2.2.1])
      (fun v wed_100 => (out v wed_100).2.2.2.1) (fun v => (discriminant_order_le_conductor_bound v hΔ hc₄ h_loc_21644).2.1)
    have hz := sum_pos_order_log_norm_le_log_height (F := F) hx0
    rw [mul_div_assoc', mul_finsum, ← add_div]
    refine div_le_div_of_nonneg_right ?_ hd.le
    simp only [Int.cast_mul, Int.cast_ofNat, mul_assoc] at key
    linarith
  · have key := weighted_log_norm_sum_le hS (f := fun v => 2 * local_szpiro_exponent v W)
      (g := fun v => max 0 (finite_place_order v (x - 1))) (h := fun v => local_conductor_exponent v W)
      (fun v wed_100 => by simp [(out v wed_100).2.2.1]) (fun v wed_100 => by simp [(out v wed_100).2.2.2.2.2])
      (fun v wed_100 => (out v wed_100).2.2.2.1) (fun v => (discriminant_order_le_conductor_bound v hΔ hc₄ h_loc_21644).2.2)
    have hz := sum_pos_order_log_norm_le_log_height (F := F) h_ne_zero_906
    have hsub := Height.logHeight₁_sub_le x (1 : F)
    rw [Height.logHeight₁_one, NumberField.totalWeight_eq_finrank] at hsub
    simp only [Int.cast_mul, Int.cast_ofNat, mul_assoc] at key
    rw [mul_div_assoc', mul_finsum, ← add_div,
      show log 2 = (finrank ℚ F : ℝ) * log 2 / finrank ℚ F by field_simp, ← add_div]
    refine div_le_div_of_nonneg_right ?_ hd.le
    linarith

end Corollaries_1
