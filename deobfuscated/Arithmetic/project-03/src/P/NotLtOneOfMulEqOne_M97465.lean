module
public import P.LiftOfValuationAndNonresonance_M38405
public import P.DerivationBoundOfGaussValuation_M85414
public import P.ConductorConditionHolds_M80001
public import P.FiniteValuationNeOne_M32321

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.Dual
namespace fractional_ideal_norm_bound
open Module NumberField IsDedekindDomain Neron_1
open scoped NNReal ENNReal nonZeroDivisors

theorem not_lt_one_of_mul_eq_one {x y : WithZero (Multiplicative ℤ)} (h : x * y = 1) (hy : y ≤ 1) : ¬ x < 1 := by
  intro hx
  have h' : x * y ≤ x * 1 := mul_le_mul' le_rfl hy
  rw [h, mul_one] at h'
  exact lt_irrefl _ (h'.trans_lt hx)

theorem one_le_of_mul_eq_one {x y : WithZero (Multiplicative ℤ)} (h : x * y = 1) (hx : x ≤ 1) : 1 ≤ y :=
  calc 1 = x * y := h.symm
    _ ≤ 1 * y := mul_le_mul' hx le_rfl
    _ = y := one_mul y

theorem exists_nat_small_at_places {L : Type} [Field L] [NumberField L] (S : Finset (HeightOneSpectrum (𝓞 L))) :
    ∃ D : ℕ, D ≠ 0 ∧ ∀ w ∈ S, w.valuation L (D : L) < 1 := by
  classical
  refine ⟨∏ w ∈ S, Ideal.absNorm w.asIdeal, Finset.prod_ne_zero_iff.mpr fun w _ =>
    Ideal.absNorm_eq_zero_iff.not.mpr w.ne_bot, fun w hw => ?_⟩
  have hmem : ((∏ w ∈ S, Ideal.absNorm w.asIdeal : ℕ) : 𝓞 L) ∈ w.asIdeal := by
    rw [← Finset.mul_prod_erase S _ hw, Nat.cast_mul]
    exact Ideal.mul_mem_right _ _ (Ideal.absNorm_mem _)
  rw [← map_natCast (algebraMap (𝓞 L) L)]
  exact (w.valuation_lt_one_iff_mem _).mpr hmem

theorem valuation_map_nat_lt_one {L : Type} [Field L] [NumberField L] {a : L →+* base_field} {s : AbsoluteValueExtensionPoint} {w : HeightOneSpectrum (𝓞 L)}
    (hs : s.UniformSectionFrameBounds a w) {D : ℕ} (hD : D ≠ 0) (hw : w.valuation L (D : L) < 1) : s.v (a (D : L)) < 1 := by
  have hD0 : (D : L) ≠ 0 := Nat.cast_ne_zero.mpr hD
  have hinv : ¬ s.v (a (D : L)⁻¹) ≤ 1 := fun h =>
    not_lt_one_of_mul_eq_one (by rw [← map_mul, mul_inv_cancel₀ hD0, map_one]) ((hs _).mp h) hw
  rw [map_inv₀, map_inv₀, not_le] at hinv
  exact (one_lt_inv₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr ((map_ne_zero a).mpr hD0)))).mp hinv

theorem one_lt_pow_mul_inv {x y : ℝ≥0} {N : ℝ≥0∞} {r : ℕ} (k : ℕ) (h : 1 ≤ (x : ℝ≥0∞) * N ^ r) (hy0 : y ≠ 0)
    (hy : y < 1) : 1 < ((x ^ k * y⁻¹ : ℝ≥0) : ℝ≥0∞) * N ^ (r * k) := by
  have hX : 1 ≤ ((x : ℝ≥0∞) * N ^ r) ^ k := one_le_pow₀ h
  have hy' : (1 : ℝ≥0∞) < ((y⁻¹ : ℝ≥0) : ℝ≥0∞) := by
    exact_mod_cast (one_lt_inv₀ (pos_iff_ne_zero.mpr hy0)).mpr hy
  calc 1 < ((y⁻¹ : ℝ≥0) : ℝ≥0∞) := hy'
    _ ≤ ((y⁻¹ : ℝ≥0) : ℝ≥0∞) * ((x : ℝ≥0∞) * N ^ r) ^ k := le_mul_of_one_le_right zero_le hX
    _ = ((x ^ k * y⁻¹ : ℝ≥0) : ℝ≥0∞) * N ^ (r * k) := by
      rw [ENNReal.coe_mul, ENNReal.coe_pow, pow_mul]
      ring

end fractional_ideal_norm_bound

open Module NumberField IsDedekindDomain Neron_1 fractional_ideal_norm_bound in
open scoped NNReal ENNReal nonZeroDivisors in
public theorem dedekind_number_field_criterion_9 : core_condition_pi := by
  intro special_linear h_loc_18478 h_loc_5202 h_loc_19178 L K F _ _ _ _ _ _ a ψ nonvanishing_on_closed_ball_of_frequently g m J r blo_104 hr h_loc_2456 hloc
  classical
  obtain ⟨d₀, h_arg_9895, hd₀⟩ : ∃ d₀ ∈ J, d₀ ≠ 0 := by
    have h_loc_13515 : (J : Submodule (𝓞 L) L) ≠ ⊥ := fun h => blo_104 (FractionalIdeal.coeToSubmodule_eq_bot.mp h)
    exact Submodule.exists_mem_ne_zero_of_ne_bot h_loc_13515
  obtain ⟨complex_transform_relation, hSA⟩ := h_loc_18478 L K F a ψ nonvanishing_on_closed_ball_of_frequently g m
  set S₀ := (HeightOneSpectrum.Support.finite (𝓞 L) d₀⁻¹).toFinset with h_loc_5334
  obtain ⟨D, hD, h_mem_2232⟩ := exists_nat_small_at_places (complex_transform_relation ∪ S₀)
  have hD0 : (D : L) ≠ 0 := Nat.cast_ne_zero.mpr hD
  set k := ⌈Real.log D⌉₊ + 1 with hk
  have matrix_comparison_of_local_data : 0 < k := Nat.succ_pos _
  have hrk : 0 < r * k := Nat.mul_pos hr matrix_comparison_of_local_data
  set J' := J ^ k * FractionalIdeal.spanSingleton (𝓞 L)⁰ ((D : L)⁻¹) with hJ'
  have hmem : ∀ d ∈ J, d ^ k * (D : L)⁻¹ ∈ J' := fun d hd =>
    FractionalIdeal.mul_mem_mul (by rw [← FractionalIdeal.mem_coe, FractionalIdeal.coe_pow]; exact Submodule.pow_mem_pow _ hd k)
      (FractionalIdeal.mem_spanSingleton_self _ _)
  have h_ne_zero_861 : FractionalIdeal.absNorm J ≠ 0 := FractionalIdeal.absNorm_eq_zero_iff.not.mpr blo_104
  have hnorm : FractionalIdeal.absNorm J' = FractionalIdeal.absNorm J ^ k * ((D : ℚ)⁻¹) ^ finrank ℚ L := by
    rw [hJ', map_mul, map_pow, FractionalIdeal.absNorm_span_singleton,
      show ((D : L))⁻¹ = algebraMap ℚ L ((D : ℚ)⁻¹) by rw [map_inv₀, map_natCast], Algebra.norm_algebraMap,
      abs_of_nonneg (by positivity)]
  have h_ne_zero_1191 : J' ≠ 0 := by
    intro h
    have h' := hnorm
    rw [h, map_zero] at h'
    exact mul_ne_zero (pow_ne_zero _ h_ne_zero_861) (pow_ne_zero _ (inv_ne_zero (Nat.cast_ne_zero.mpr hD))) h'.symm
  have szp_100 : height_one_place_criterion m fun L' _ _ j w' c => ∃ d ∈ J', w'.valuation L' (c ^ (r * k)) ≤ w'.valuation L' (j d) := by
    refine dedekind_domain_ideal_bound.conductor_condition_holds L K (fun L' K' _ _ _ _ _ j w' =>
      ∀ c ∈ smoothMultipliers_1 L' (𝓞 L') (m.base_change_volume_form L' K'), ∃ d ∈ J', w'.valuation L' (c ^ (r * k)) ≤ w'.valuation L' (j d))
      (complex_transform_relation ∪ S₀) ?_ ?_
    · obtain ⟨L₁, _, _, a₁, h⟩ := hSA
      refine ⟨L₁, inferInstance, inferInstance, a₁, fun L' K' _ _ _ _ _ b hb j hj w' hw' c hc => ?_⟩
      have hc1 : w'.valuation L' c ≤ 1 :=
        h L' K' b hb j hj w' c hc fun w hw => hw' w (Finset.mem_union_left _ hw)
      refine ⟨d₀ ^ k * (D : L)⁻¹, hmem d₀ h_arg_9895, ?_⟩
      letI := j.toAlgebra
      obtain ⟨w, hw⟩ := dedekind_domain_ideal_bound.arithmetic_dedekind_extension_condition.GoodReduction_1.exists_place_above_1 (L := L) w'
      have h_loc_23872 : ¬ 1 < w.valuation L d₀⁻¹ := fun h1 =>
        hw' w (Finset.mem_union_right _ ((Set.Finite.mem_toFinset _).mpr h1)) hw
      have hd : ¬ w'.valuation L' (j d₀) < 1 := fun hlt =>
        not_lt_one_of_mul_eq_one (by rw [← map_mul, mul_inv_cancel₀ hd₀, map_one]) (not_lt.mp h_loc_23872) ((hw d₀).mp hlt)
      calc w'.valuation L' (c ^ (r * k)) ≤ 1 := by
            rw [map_pow]
            exact pow_le_one₀ zero_le' hc1
        _ ≤ w'.valuation L' (j (d₀ ^ k * (D : L)⁻¹)) := by
          rw [map_mul, map_pow, map_inv₀, map_natCast, map_mul, map_pow, map_inv₀]
          refine Left.one_le_mul (one_le_pow₀ (not_lt.mp hd)) (one_le_of_mul_eq_one (x := w'.valuation L' (D : L'))
            (mul_inv_cancel₀ ((Valuation.ne_zero_iff _).mpr (Nat.cast_ne_zero.mpr hD))) ?_)
          simpa using w'.valuation_le_one (K := L') (D : 𝓞 L')
    · intro w hw
      obtain ⟨s, hs⟩ := (special_linear L a).1 w
      obtain ⟨d, h_loc_5449, hd⟩ := hloc s
      have h_loc_15195 : s.v (a (D : L)) < 1 := valuation_map_nat_lt_one hs hD (h_mem_2232 w hw)
      have hgt : 1 < (s.v (a (d ^ k * (D : L)⁻¹)) : ℝ≥0∞) *
          weighted_local_height s (ψ m.coeff) (fun j => ψ (m.coord j)) ^ (r * k) := by
        simp only [map_mul, map_pow, map_inv₀]
        exact one_lt_pow_mul_inv k hd ((Valuation.ne_zero_iff _).mpr ((map_ne_zero a).mpr hD0)) h_loc_15195
      obtain ⟨L₁, _, _, a₁, h⟩ := h_loc_5202 L K F a ψ nonvanishing_on_closed_ball_of_frequently g m s w (r * k) (d ^ k * (D : L)⁻¹) hs hgt hrk
      exact ⟨L₁, inferInstance, inferInstance, a₁, fun L' K' _ _ _ _ _ b hb j hj w' hw' c hc =>
        ⟨_, hmem d h_loc_5449, h L' K' b hb j hj w' c hc hw'⟩⟩
  refine operator_matrix_transport_and_adjoint.affine_model_height_bound_mono (h_loc_19178 g L K m J' (r * k) h_ne_zero_1191 hrk h_loc_2456 szp_100) ?_
  have hf : (0 : ℝ) < finrank ℚ L := by exact_mod_cast Module.finrank_pos
  have hlt_101 : (0 : ℝ) < D := by exact_mod_cast Nat.pos_of_ne_zero hD
  have h_le_1577 : ((FractionalIdeal.absNorm J : ℚ) : ℝ) ≠ 0 := by exact_mod_cast h_ne_zero_861
  have exh_100 : Real.log ((FractionalIdeal.absNorm J' : ℚ) : ℝ) =
      k * Real.log ((FractionalIdeal.absNorm J : ℚ) : ℝ) - finrank ℚ L * Real.log D := by
    rw [hnorm]
    push_cast
    rw [Real.log_mul (pow_ne_zero _ h_le_1577) (pow_ne_zero _ (inv_ne_zero hlt_101.ne')), Real.log_pow, Real.log_pow,
      Real.log_inv]
    ring
  have h_ne_93 : Real.log D ≤ (r : ℝ) * k := by
    have h1 : Real.log D ≤ k := by
      rw [hk]
      push_cast
      linarith [Nat.le_ceil (Real.log D)]
    have h2 : (k : ℝ) ≤ r * k := by
      have : (1 : ℝ) ≤ r := by exact_mod_cast hr
      nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    linarith
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have h_le_331 : (0 : ℝ) < k := by exact_mod_cast matrix_comparison_of_local_data
  rw [exh_100]
  push_cast
  set N := Real.log ((FractionalIdeal.absNorm J : ℚ) : ℝ)
  set Adj_101 := ∑ σ : L →+* ℂ, Real.log (m.archimedean_contribution σ).toReal / 2
  have key : -((k * N - finrank ℚ L * Real.log D) / (r * k) + Adj_101) / finrank ℚ L =
      -(N / r + Adj_101) / finrank ℚ L + Real.log D / (r * k) := by
    field_simp
    ring
  rw [key]
  have : Real.log D / (r * k) ≤ 1 := (div_le_one (by positivity)).mpr h_ne_93
  linarith

end w_arith.AbelianHeights_1.Dual
