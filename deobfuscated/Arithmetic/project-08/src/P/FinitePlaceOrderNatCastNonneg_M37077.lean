module

public import P.FinitePlaceOrder_M44073
import Mathlib.AlgebraicGeometry.EllipticCurve.NormalForms
import Mathlib.NumberTheory.NumberField.ProductFormula

public section

namespace Corollaries_1

open IsDedekindDomain NumberField Real Module WeierstrassCurve

section Local

variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))

private lemma valuation_eq_exp_neg_finite_place_order {x : F} (hx : x ≠ 0) :
    v.valuation F x = WithZero.exp (-finite_place_order v x) := by
  rw [finite_place_order, neg_neg, WithZero.exp_log ((Valuation.ne_zero_iff _).2 hx)]

private lemma div_at_iff_le_order_1 {x : F} (hx : x ≠ 0) (n : ℕ) :
    DivAt_1 v x n ↔ (n : ℤ) ≤ finite_place_order v x := by
  rw [DivAt_1, valuation_eq_exp_neg_finite_place_order v hx, WithZero.exp_le_exp, neg_le_neg_iff]

private lemma finite_place_order_mul_of_ne_zero {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    finite_place_order v (x * y) = finite_place_order v x + finite_place_order v y := by
  simp only [finite_place_order, map_mul]
  rw [WithZero.log_mul ((Valuation.ne_zero_iff _).2 hx) ((Valuation.ne_zero_iff _).2 hy)]
  ring

private lemma finite_place_order_pow_2 (x : F) (k : ℕ) : finite_place_order v (x ^ k) = k * finite_place_order v x := by
  simp only [finite_place_order, map_pow, WithZero.log_pow, nsmul_eq_mul]
  ring

private lemma finite_place_order_zpow_1 (x : F) (k : ℤ) : finite_place_order v (x ^ k) = k * finite_place_order v x := by
  simp only [finite_place_order, map_zpow₀, WithZero.log_zpow, smul_eq_mul]
  ring

private lemma finite_place_order_inv_2 (x : F) : finite_place_order v x⁻¹ = -finite_place_order v x := by
  simp only [finite_place_order, map_inv₀, WithZero.log_inv]

private lemma finite_place_order_neg_1 (x : F) : finite_place_order v (-x) = finite_place_order v x := by
  simp only [finite_place_order, Valuation.map_neg]

private lemma finite_place_order_nat_cast_nonneg (k : ℕ) (hk : (k : F) ≠ 0) : 0 ≤ finite_place_order v (k : F) := by
  have h : v.valuation F (k : F) ≤ 1 := by
    simpa using v.valuation_le_one (K := F) (k : 𝓞 F)
  rw [valuation_eq_exp_neg_finite_place_order v hk, ← WithZero.exp_zero, WithZero.exp_le_exp] at h
  omega

private lemma finite_place_order_six_nonneg : 0 ≤ finite_place_order v (6 : F) := by
  simpa using finite_place_order_nat_cast_nonneg v 6 (by norm_num)

private lemma order_divisor_six_power_le (k m : ℕ) (h : (k : F) * m = 6 ^ 12) :
    finite_place_order v (k : F) ≤ 12 * finite_place_order v (6 : F) := by
  have abv_100 : (6 : F) ^ 12 ≠ 0 := by norm_num
  rw [← h] at abv_100
  have hk : (k : F) ≠ 0 := left_ne_zero_of_mul abv_100
  have hm : (m : F) ≠ 0 := right_ne_zero_of_mul abv_100
  have e := congrArg (finite_place_order v) h
  rw [finite_place_order_mul_of_ne_zero v hk hm, finite_place_order_pow_2] at e
  have := finite_place_order_nat_cast_nonneg v m hm
  push_cast at e
  linarith

private lemma div_at_zero_iff_mem_integers (x : F) : DivAt_1 v x 0 ↔ x ∈ (v.valuation F).integer := by
  simp [DivAt_1, Valuation.mem_integer_iff]

private lemma invariants_integral_at_place {W : WeierstrassCurve F} (h : IntegralAt_1 v W) :
    DivAt_1 v W.c₄ 0 ∧ DivAt_1 v W.Δ 0 := by
  obtain ⟨h₁, h₂, h₃, h₄, h₆⟩ := h
  rw [div_at_zero_iff_mem_integers] at h₁ h₂ h₃ h₄ h₆
  rw [div_at_zero_iff_mem_integers, div_at_zero_iff_mem_integers]
  let W₀ : WeierstrassCurve (v.valuation F).integer :=
    ⟨⟨_, h₁⟩, ⟨_, h₂⟩, ⟨_, h₃⟩, ⟨_, h₄⟩, ⟨_, h₆⟩⟩
  have hW : W₀.map (v.valuation F).integer.subtype = W := by
    ext <;> rfl
  rw [← hW, WeierstrassCurve.map_c₄, WeierstrassCurve.map_Δ]
  exact ⟨W₀.c₄.2, W₀.Δ.2⟩

private lemma minimal_discriminant_order_le {W W' : WeierstrassCurve F} (hW' : IsModelAt_1 v W W')
    (h_loc_21985 : W'.Δ ≠ 0) (h0 : 0 ≤ finite_place_order v W'.Δ) : (minDiscOrd_1 v W : ℤ) ≤ finite_place_order v W'.Δ := by
  have hmem : (finite_place_order v W'.Δ).toNat ∈
      {n : ℕ | ∃ W'', IsModelAt_1 v W W'' ∧ ¬ DivAt_1 v W''.Δ (n + 1)} := by
    refine ⟨W', hW', ?_⟩
    rw [div_at_iff_le_order_1 v h_loc_21985]
    omega
  have := Nat.sInf_le hmem
  rw [← minDiscOrd_1] at this
  omega

end Local


private lemma short_model_variable_change {K : Type*} [Field K] (W : WeierstrassCurve K) (h₁ : W.a₁ = 0)
    (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0) {c : K} (hc : c ≠ 0) :
    let C : VariableChange K := ⟨(Units.mk0 c hc)⁻¹, 0, 0, 0⟩
    (C • W).a₁ = 0 ∧ (C • W).a₂ = 0 ∧ (C • W).a₃ = 0 ∧ (C • W).a₄ = c ^ 4 * W.a₄ ∧
      (C • W).a₆ = c ^ 6 * W.a₆ ∧ (C • W).Δ = c ^ 12 * W.Δ := by
  intro C
  simp [C, variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄,
    variableChange_a₆, variableChange_Δ, h₁, h₂, h₃]

section Model

variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))

private lemma exists_model_discriminant_order_le (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0)
    (hj : W.c₄ = 0 ∨ W.c₆ = 0) :
    ∃ W', IsModelAt_1 v W W' ∧ W'.Δ ≠ 0 ∧ 0 ≤ finite_place_order v W'.Δ ∧
      finite_place_order v W'.Δ ≤ 10 + 12 * finite_place_order v (6 : F) := by
  let _ : Invertible (2 : F) := invertibleOfNonzero two_ne_zero
  let _ : Invertible (3 : F) := invertibleOfNonzero three_ne_zero
  obtain ⟨C₀, hC₀⟩ := W.exists_variableChange_isShortNF
  obtain ⟨ϖ, hϖ⟩ := v.valuation_exists_uniformizer F
  have h_ne_zero_1094 : ϖ ≠ 0 := by
    intro h
    rw [h, map_zero] at hϖ
    exact WithZero.exp_ne_zero hϖ.symm
  have h_loc_19816 : finite_place_order v ϖ = 1 := by simp [finite_place_order, hϖ]
  have h_mem_1062 : ((C₀.u⁻¹ : Fˣ) : F) ≠ 0 := Units.ne_zero _
  have h_loc_20836 : (C₀ • W).Δ ≠ 0 := by
    rw [variableChange_Δ]
    exact mul_ne_zero (pow_ne_zero _ h_mem_1062) hΔ
  have e₄ : (C₀ • W).c₄ = -48 * (C₀ • W).a₄ := c₄_of_isShortNF (W := C₀ • W)
  have e₆ : (C₀ • W).c₆ = -864 * (C₀ • W).a₆ := c₆_of_isShortNF (W := C₀ • W)
  have h_loc_13579 : (C₀ • W).Δ = -16 * (4 * (C₀ • W).a₄ ^ 3 + 27 * (C₀ • W).a₆ ^ 2) :=
    Δ_of_isShortNF (W := C₀ • W)
  have f₄ : (C₀ • W).c₄ = ((C₀.u⁻¹ : Fˣ) : F) ^ 4 * W.c₄ := variableChange_c₄ W C₀
  have f₆ : (C₀ • W).c₆ = ((C₀.u⁻¹ : Fˣ) : F) ^ 6 * W.c₆ := variableChange_c₆ W C₀
  obtain ⟨h₁, h₂, h₃⟩ := hC₀
  have hc : ∀ m : ℤ, (ϖ ^ m)⁻¹ ≠ 0 := fun m => inv_ne_zero (zpow_ne_zero m h_ne_zero_1094)
  have h_loc_20787 : ∀ m : ℤ, finite_place_order v (ϖ ^ m)⁻¹ = -m := by
    intro m
    rw [finite_place_order_inv_2, finite_place_order_zpow_1, h_loc_19816, mul_one]
  have h_loc_3054 : ∀ m : ℤ, IsModelAt_1 v W
      ((⟨(Units.mk0 _ (hc m))⁻¹, 0, 0, 0⟩ : VariableChange F) • C₀ • W) ↔
      IntegralAt_1 v ((⟨(Units.mk0 _ (hc m))⁻¹, 0, 0, 0⟩ : VariableChange F) • C₀ • W) := by
    intro m
    exact ⟨fun h => h.2, fun h => ⟨⟨_, (mul_smul _ _ _).symm⟩, h⟩⟩
  rcases hj with h4 | abv_100
  · have h_loc_8915 : (C₀ • W).a₄ = 0 := by
      have : (-48 : F) * (C₀ • W).a₄ = 0 := by rw [← e₄, f₄, h4, mul_zero]
      simpa using this
    have h_ne_zero_923 : (C₀ • W).a₆ ≠ 0 := by
      intro h
      apply h_loc_20836
      rw [h_loc_13579, h_loc_8915, h]
      ring
    set m : ℤ := finite_place_order v (C₀ • W).a₆ / 6
    obtain ⟨s₁, s₂, s₃, s₄, s₆, h_arg_6721⟩ := short_model_variable_change (C₀ • W) h₁ h₂ h₃ (hc m)
    set W' := (⟨(Units.mk0 _ (hc m))⁻¹, 0, 0, 0⟩ : VariableChange F) • C₀ • W
    have h_ne_zero_575 : W'.a₆ ≠ 0 := by
      rw [s₆]
      exact mul_ne_zero (pow_ne_zero _ (hc m)) h_ne_zero_923
    have order_dvd_two_pow : finite_place_order v W'.a₆ = -6 * m + finite_place_order v (C₀ • W).a₆ := by
      rw [s₆, finite_place_order_mul_of_ne_zero v (pow_ne_zero _ (hc m)) h_ne_zero_923, finite_place_order_pow_2, h_loc_20787]
      push_cast
      ring
    have h_loc_17061 : W'.Δ = -(((432 : ℕ) : F) * W'.a₆ ^ 2) := by
      rw [h_arg_6721, s₆, h_loc_13579, h_loc_8915]
      push_cast
      ring
    have h_loc_21985 : W'.Δ ≠ 0 := by
      rw [h_loc_17061]
      exact neg_ne_zero.2 (mul_ne_zero (by norm_num) (pow_ne_zero _ h_ne_zero_575))
    have h_loc_13886 : finite_place_order v W'.Δ = finite_place_order v ((432 : ℕ) : F) + 2 * finite_place_order v W'.a₆ := by
      rw [h_loc_17061, finite_place_order_neg_1, finite_place_order_mul_of_ne_zero v (by norm_num) (pow_ne_zero _ h_ne_zero_575),
        finite_place_order_pow_2]
      push_cast
      ring
    have h_loc_8555 := order_divisor_six_power_le v 432 5038848 (by norm_num)
    have h_loc_3594 := finite_place_order_nat_cast_nonneg v 432 (by norm_num)
    refine ⟨W', (h_loc_3054 m).2 ⟨?_, ?_, ?_, ?_, ?_⟩, h_loc_21985, by omega, by omega⟩
    · rw [s₁]; simp [DivAt_1]
    · rw [s₂]; simp [DivAt_1]
    · rw [s₃]; simp [DivAt_1]
    · rw [s₄, h_loc_8915, mul_zero]; simp [DivAt_1]
    · rw [div_at_iff_le_order_1 v h_ne_zero_575]
      omega
  · have h_ne_zero_923 : (C₀ • W).a₆ = 0 := by
      have : (-864 : F) * (C₀ • W).a₆ = 0 := by rw [← e₆, f₆, abv_100, mul_zero]
      simpa using this
    have h_loc_8915 : (C₀ • W).a₄ ≠ 0 := by
      intro h
      apply h_loc_20836
      rw [h_loc_13579, h_ne_zero_923, h]
      ring
    set m : ℤ := finite_place_order v (C₀ • W).a₄ / 4
    obtain ⟨s₁, s₂, s₃, s₄, s₆, h_arg_6721⟩ := short_model_variable_change (C₀ • W) h₁ h₂ h₃ (hc m)
    set W' := (⟨(Units.mk0 _ (hc m))⁻¹, 0, 0, 0⟩ : VariableChange F) • C₀ • W
    have h_loc_2751 : W'.a₄ ≠ 0 := by
      rw [s₄]
      exact mul_ne_zero (pow_ne_zero _ (hc m)) h_loc_8915
    have parameter_product_le_1 : finite_place_order v W'.a₄ = -4 * m + finite_place_order v (C₀ • W).a₄ := by
      rw [s₄, finite_place_order_mul_of_ne_zero v (pow_ne_zero _ (hc m)) h_loc_8915, finite_place_order_pow_2, h_loc_20787]
      push_cast
      ring
    have h_loc_17061 : W'.Δ = -(((64 : ℕ) : F) * W'.a₄ ^ 3) := by
      rw [h_arg_6721, s₄, h_loc_13579, h_ne_zero_923]
      push_cast
      ring
    have h_loc_21985 : W'.Δ ≠ 0 := by
      rw [h_loc_17061]
      exact neg_ne_zero.2 (mul_ne_zero (by norm_num) (pow_ne_zero _ h_loc_2751))
    have h_loc_13886 : finite_place_order v W'.Δ = finite_place_order v ((64 : ℕ) : F) + 3 * finite_place_order v W'.a₄ := by
      rw [h_loc_17061, finite_place_order_neg_1, finite_place_order_mul_of_ne_zero v (by norm_num) (pow_ne_zero _ h_loc_2751),
        finite_place_order_pow_2]
      push_cast
      ring
    have h_loc_1350 := order_divisor_six_power_le v 64 34012224 (by norm_num)
    have h_loc_17944 := finite_place_order_nat_cast_nonneg v 64 (by norm_num)
    refine ⟨W', (h_loc_3054 m).2 ⟨?_, ?_, ?_, ?_, ?_⟩, h_loc_21985, by omega, by omega⟩
    · rw [s₁]; simp [DivAt_1]
    · rw [s₂]; simp [DivAt_1]
    · rw [s₃]; simp [DivAt_1]
    · rw [div_at_iff_le_order_1 v h_loc_2751]
      omega
    · rw [s₆, h_ne_zero_923, mul_zero]; simp [DivAt_1]

end Model

section Conductor

variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))

private lemma conductor_exponent_eq_two (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0)
    (hj : W.c₄ = 0 ∨ W.c₆ = 0) (h0 : minDiscOrd_1 v W ≠ 0) : condExp_1 v W = 2 := by
  unfold condExp_1
  split_ifs with h1 h2
  · exact absurd h1 h0
  swap
  · rfl
  exfalso
  obtain ⟨W', ⟨⟨C, rfl⟩, hint⟩, -, hnc⟩ := h2
  have hu : ((C.u⁻¹ : Fˣ) : F) ≠ 0 := Units.ne_zero _
  rcases hj with h4 | abv_100
  · apply hnc
    rw [variableChange_c₄, h4, mul_zero]
    simp [DivAt_1]
  · have h_ne_zero_575 : (C • W).c₆ = 0 := by rw [variableChange_c₆, abv_100, mul_zero]
    have h_loc_21985 : (C • W).Δ ≠ 0 := by
      rw [variableChange_Δ]
      exact mul_ne_zero (pow_ne_zero     _ hu) hΔ
    have h_ne_zero_64 : (C • W).c₄ ≠ 0 := by
      intro h
      apply hnc
      rw [h]
      simp [DivAt_1]
    obtain ⟨i₄, h_arg_3283⟩ := invariants_integral_at_place      v hint
    rw [div_at_iff_le_order_1 v h_ne_zero_64] at            i₄ hnc
    rw [div_at_iff_le_order_1 v h_loc_21985] at            h_arg_3283
    have rel : (1728 : F) * (C • W).Δ    = (C • W).c₄ ^ 3 := by
      rw [c_relation, h_ne_zero_575]
      ring
    have e := congrArg (finite_place_order v) rel
    rw [finite_place_order_mul_of_ne_zero v (by norm_num)          h_loc_21985, finite_place_order_pow_2] at e
    have h_loc_8126 : 0 ≤ finite_place_order v (1728 : F) := by
      simpa using finite_place_order_nat_cast_nonneg                v 1728 (by norm_num)
    have hle := minimal_discriminant_order_le v                ⟨⟨C, rfl⟩, hint⟩ h_loc_21985 (by simpa using h_arg_3283)
    push_cast at i₄ hnc h_arg_3283 e
    omega

private lemma minimal_discriminant_order_le_1 (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0)
    (hj : W.c₄ = 0 ∨ W.c₆ = 0) :
    (minDiscOrd_1 v W : ℤ) ≤ 5 * condExp_1 v W + 12 * finite_place_order v (6 : F) := by
  have abv_100 := finite_place_order_six_nonneg v
  by_cases h0 : minDiscOrd_1 v W = 0
  · rw [h0]
    push_cast
    omega
  · rw [conductor_exponent_eq_two v W hΔ hj h0]
    obtain ⟨W', hW', h_loc_21985, hpos, hle⟩ := exists_model_discriminant_order_le v W hΔ hj
    have := minimal_discriminant_order_le v hW' h_loc_21985 hpos
    push_cast
    omega

end Conductor

section ProductFormula

variable {F : Type} [Field F] [NumberField F]

private lemma unzero_to_add_eq_log_1 {x : WithZero (Multiplicative ℤ)} (hx : x ≠ 0) :
    (WithZero.unzero hx).toAdd = WithZero.log x := by
  cases x with
  | zero => exact absurd rfl hx
  | coe a => rfl

private lemma log_norm_eq_neg_order_mul_log_norm (v : HeightOneSpectrum (𝓞 F)) {x : F} (hx : x ≠ 0) :
    Real.log ‖FinitePlace.embedding v x‖ =
      -((finite_place_order v x : ℝ) * Real.log (Ideal.absNorm v.asIdeal)) := by
  have wed_100 : v.valuation F x ≠ 0 := (v.valuation F).ne_zero_iff.mpr hx
  rw [FinitePlace.norm_embedding', WithZeroMulInt.toNNReal_neg_apply _ wed_100, NNReal.coe_zpow,
    Real.log_zpow, unzero_to_add_eq_log_1 wed_100, finite_place_order]
  push_cast
  ring

private lemma sum_order_mul_log_norm_six :
    ∑ᶠ v : HeightOneSpectrum (𝓞 F), (finite_place_order v (6 : F) : ℝ) * Real.log (Ideal.absNorm v.asIdeal) =
      finrank ℚ F * Real.log 6 := by
  have abv_100 : (6 : F) ≠ 0 := by norm_num
  have h_loc_24996 : (fun v : HeightOneSpectrum (𝓞 F) =>
      (finite_place_order v (6 : F) : ℝ) * Real.log (Ideal.absNorm v.asIdeal)) =
      fun v => -Real.log ‖FinitePlace.embedding v (6 : F)‖ := by
    funext v
    rw [log_norm_eq_neg_order_mul_log_norm v abv_100, neg_neg]
  have height_bound_prod : ∏ᶠ v : HeightOneSpectrum (𝓞 F), ‖FinitePlace.embedding v (6 : F)‖ =
      |(Algebra.norm ℚ (6 : F) : ℝ)|⁻¹ := by
    have h := finprod_comp_equiv FinitePlace.equivHeightOneSpectrum.symm
      (f := fun w : FinitePlace F => w (6 : F))
    rw [FinitePlace.prod_eq_inv_abs_norm abv_100] at h
    push_cast at h
    rw [← h]
    exact finprod_congr fun v => FinitePlace.equivHeightOneSpectrum_symm_apply v (6 : F)
  have hnorm : Algebra.norm ℚ (6 : F) = 6 ^ finrank ℚ F := by
    rw [show (6 : F) = algebraMap ℚ F 6 by simp, Algebra.norm_algebraMap]
  rw [h_loc_24996, finsum_neg_distrib, ← Real.log_finprod fun v =>
    norm_pos_iff.mpr ((map_ne_zero _).mpr abv_100), height_bound_prod, hnorm, Real.log_inv, neg_neg]
  push_cast
  rw [abs_of_pos (by positivity), Real.log_pow]

end ProductFormula

theorem weierstrass_field_bound_holds : szpiro_discriminant_bound_1 := by
  intro F _ _ W hΔ hj
  classical
  set L : HeightOneSpectrum (𝓞 F) → ℝ := fun v => Real.log (Ideal.absNorm v.asIdeal)
  set n : HeightOneSpectrum (𝓞 F) → ℝ := fun v => (minDiscOrd_1 v W : ℝ) * L v with hn
  set f : HeightOneSpectrum (𝓞 F) → ℝ := fun v => (condExp_1 v W : ℝ) * L v with hf
  set o : HeightOneSpectrum (𝓞 F) → ℝ := fun v => (finite_place_order v (6 : F) : ℝ) * L v with ho
  have hd : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.2 finrank_pos
  have h_lt_325 : ∀ v, 0 ≤ L v := fun v => Real.log_natCast_nonneg _
  have eq_zero_of_rat_mul_integral : ∀ v, 0 ≤ f v := fun v => mul_nonneg (Nat.cast_nonneg _) (h_lt_325 v)
  have h_le_1001 : ∀ v, 0 ≤ o v := fun v =>
    mul_nonneg (Int.cast_nonneg (finite_place_order_six_nonneg v)) (h_lt_325 v)
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ v, n v ≤ 5 * f v + 12 * o v := by
    intro v
    have h := minimal_discriminant_order_le_1 v W hΔ hj
    have h' : (minDiscOrd_1 v W : ℝ) ≤ 5 * (condExp_1 v W : ℝ) + 12 * (finite_place_order v (6 : F) : ℝ) := by
      exact_mod_cast h
    simp only [hn, hf, ho]
    nlinarith [h_lt_325 v]
  have hO : ∑ᶠ v, o v = finrank ℚ F * Real.log 6 := sum_order_mul_log_norm_six
  have h_loc_3459 : 0 < Real.log 6 := Real.log_pos (by norm_num)
  have key : ∑ᶠ v, n v ≤ 5 * ∑ᶠ v, f v + 12 * (finrank ℚ F * Real.log 6) := by
    by_cases hfin : (Function.support n).Finite
    · have h_finite_66 : (Function.support o).Finite := by
        by_contra h
        rw [finsum_of_infinite_support h] at hO
        exact (mul_pos hd h_loc_3459).ne' hO.symm
      have hsub : Function.support f ⊆ Function.support n := by
        intro v wed_100
        simp only [Function.mem_support, hf, hn, ne_eq, mul_eq_zero, not_or] at wed_100 ⊢
        refine ⟨fun h => wed_100.1 ?_, wed_100.2⟩
        have h0 : minDiscOrd_1 v W = 0 := by exact_mod_cast h
        simp [condExp_1, h0]
      set s := hfin.toFinset ∪ h_finite_66.toFinset
      have en : ∑ᶠ v, n v = ∑ v ∈ s, n v :=
        finsum_eq_sum_of_support_subset n (by simp [s])
      have lie_generators_eq_smul : ∑ᶠ v, f v = ∑ v ∈ s, f v :=
        finsum_eq_sum_of_support_subset f (fun v wed_100 => by simpa [s] using Or.inl (hsub wed_100))
      have sum_range_double_even_odd : ∑ᶠ v, o v = ∑ v ∈ s, o v :=
        finsum_eq_sum_of_support_subset o (by simp [s])
      rw [en, lie_generators_eq_smul, ← hO, sum_range_double_even_odd, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun v _ => exists_ad_nilpotent_eigenvector_of_row_pairings v
    · rw [finsum_of_infinite_support hfin]
      have := finsum_nonneg eq_zero_of_rat_mul_integral
      positivity
  unfold logMinDisc_1 logTameCond_1
  rw [div_le_iff₀ hd]
  calc ∑ᶠ v, n v ≤ 5 * ∑ᶠ v, f v + 12 * (finrank ℚ F * Real.log 6) := key
    _ = (5 * ((∑ᶠ v, f v) / finrank ℚ F) + 12 * Real.log 6) * finrank ℚ F := by
      field_simp

end Corollaries_1
