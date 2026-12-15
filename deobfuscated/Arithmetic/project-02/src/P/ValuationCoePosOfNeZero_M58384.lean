import P.LaurentSeriesSmulEqMul_M45309
import P.ModelLiftingPrinciples_M95348

noncomputable section

namespace w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility.germ_derivation_compatibility

open Genus_1.PowerSeriesIntegralModel
open Genus_1.PowerSeriesIntegralModel Set Cone Genus_1
open scoped LaurentSeries

open Filter Topology Metric

namespace submodule_valuation_property

section Maps

variable {R R' : Type} [CommRing R] [CommRing R'] {g n : ℕ}

theorem coordinate_factor_map (M : CyclicInvariantDivisor R g n) (ρ : R →+* R') : (M.map ρ).eval2_pderiv_sum_smul_map = ρ ∘ M.eval2_pderiv_sum_smul_map := by
  funext p
  cases p <;> rfl

theorem is_form_map {S₀ : Finset ℕ} {C : FixedPairDecomposition R g} (hC : C.IsForm_1 S₀) (ρ : R →+* R')
    (hV : (C.map ρ).theta_value_entry_nonvanishing) : (C.map ρ).IsForm_1 S₀ := by
  refine ⟨hV, ?_, ⟨?_, ?_⟩, hC.2.2.2⟩
  · intro j w hw
    show ρ (C.c j w) = 0
    rw [hC.2.1 j w hw, map_zero]
  · ext n
    show ρ ((C.f (2 * g)).coeff n) = _
    rw [hC.2.2.1.1, HahnSeries.coeff_single, HahnSeries.coeff_single]
    split_ifs <;> simp
  · intro h hh hgp
    show ρ ((C.f (C.top + 2 * g - h)).coeff (-(C.top : ℤ))) = 0
    rw [hC.2.2.1.2 h hh hgp, map_zero]

end Maps

theorem is_unit_small {K : Type} [Field K] [CharZero K] (g : ℕ) : IsUnit (small g : K) :=
  isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))

theorem small_is_unit {R : Type} [CommRing R] [Algebra ℚ R] (g : ℕ) :
    IsUnit (small g : R) := by
  have h := (is_unit_small (K := ℚ) g).map (algebraMap ℚ R)
  rwa [map_natCast] at h

section Values

variable {K : Type} [Field K] (O : ValuationSubring K) (s : Kˣ)

theorem zpow_mem_and_val (n : ℤ) : O.valuation ((s ^ n : Kˣ) : K) = O.valuation (s : K) ^ n := by
  rw [Units.val_zpow_eq_zpow_val, map_zpow₀]

theorem valuation_coe_pos_of_ne_zero : 0 < O.valuation (s : K) :=
  zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 s.ne_zero)

variable {O s}

theorem zpow_le_iff_exponent_ge (hs : O.valuation (s : K) < 1) (a b : ℤ) :
    O.valuation (s : K) ^ a ≤ O.valuation (s : K) ^ b ↔ b ≤ a :=
  zpow_le_zpow_iff_right_of_lt_one₀ (valuation_coe_pos_of_ne_zero O s) hs

theorem valuation_zpow_injective (hs : O.valuation (s : K) < 1) {a b : ℤ}
    (h : O.valuation (s : K) ^ a = O.valuation (s : K) ^ b) : a = b :=
  le_antisymm ((zpow_le_iff_exponent_ge hs b a).1 h.ge) ((zpow_le_iff_exponent_ge hs a b).1 h.le)

theorem index_le_of_valuation_domination (hs : O.valuation (s : K) < 1) {ι ι' : Type} {a : ι → K} {b : ι' → K}
    {n n' : ℤ} (ha : valuation_subring_family_level_condition O s a n) (hb : valuation_subring_family_level_condition O s b n')
    (h : ∀ l, ∃ l', O.valuation (a l) ≤ O.valuation (b l')) : n' ≤ n := by
  obtain ⟨l, hl⟩ := ha.2
  obtain ⟨l', hl'⟩ := h l
  have h1 := (hl.symm.le.trans hl').trans (hb.1 l')
  rw [zpow_mem_and_val, zpow_mem_and_val] at h1
  exact (zpow_le_iff_exponent_ge hs n n').1 h1

theorem valuation_comparison_of_scaled_families (hs : O.valuation (s : K) < 1) {ι₀ ι₁ : Type} {a₀ : ι₀ → K} {a₁ : ι₁ → K}
    {n₀ n₁ : ℤ} (h₀ : valuation_subring_family_level_condition O s a₀ n₀) (h₁ : valuation_subring_family_level_condition O s a₁ n₁) (j : ℤ) (m : ℕ) :
    (∀ l', ∃ l, O.valuation (((s ^ j : Kˣ) : K) ^ m * a₁ l') ≤ O.valuation (a₀ l)) ↔
      n₀ ≤ j * m + n₁ := by
  have wed_100 : ∀ x, O.valuation (((s ^ j : Kˣ) : K) ^ m * x) =
      O.valuation (s : K) ^ (j * m) * O.valuation x := by
    intro x
    rw [map_mul, map_pow, zpow_mem_and_val, ← zpow_natCast, ← zpow_mul]
  rw [← zpow_le_iff_exponent_ge hs (j * m + n₁) n₀, zpow_add₀ (valuation_coe_pos_of_ne_zero O s).ne']
  constructor
  · intro h
    obtain ⟨l', hl'⟩ := h₁.2
    obtain ⟨l, hl⟩ := h l'
    rw [wed_100, hl', zpow_mem_and_val] at hl
    exact hl.trans ((h₀.1 l).trans_eq (zpow_mem_and_val O s n₀))
  · intro h l'
    obtain ⟨l, hl⟩ := h₀.2
    refine ⟨l, ?_⟩
    rw [wed_100, hl, zpow_mem_and_val]
    refine le_trans ?_ h
    have h2 := h₁.1 l'
    rw [zpow_mem_and_val] at h2
    exact mul_le_mul_right h2 _

theorem valuation_exponent_map_family (hs : O.valuation (s : K) < 1) {τ : K →+* K} {M : ℕ}
    (hτ : ∀ a, O.valuation (τ a) = O.valuation a ^ M)
    (hd : ∀ a ≠ (0 : K), ∃ n : ℤ, O.valuation a = O.valuation ((s ^ n : Kˣ) : K))
    {ι : Type} {b : ι → K} {n : ℤ} (h : valuation_subring_family_level_condition O s (τ ∘ b) n) : (M : ℤ) ∣ n := by
  obtain ⟨l, hl⟩ := h.2
  simp only [Function.comp_apply] at hl
  have hb : b l ≠ 0 := by
    intro h0
    rw [h0, map_zero, map_zero, zpow_mem_and_val] at hl
    exact (zpow_ne_zero n (valuation_coe_pos_of_ne_zero O s).ne') hl.symm
  obtain ⟨k, hk⟩ := hd (b l) hb
  rw [hτ, hk, zpow_mem_and_val, zpow_mem_and_val, ← zpow_natCast, ← zpow_mul] at hl
  exact ⟨k, by rw [← valuation_zpow_injective hs hl]; ring⟩

theorem exists_valuation_zpow_map {τ : K →+* K} {m q : ℕ} (hτ : ∀ a, O.valuation (τ a) = O.valuation a ^ (m * q))
    (hd : ∀ a ≠ (0 : K), ∃ n : ℤ, O.valuation a = O.valuation ((s ^ n : Kˣ) : K))
    (c : K) (hc : τ c ≠ 0) :
    ∃ n : ℤ, O.valuation (τ c) = O.valuation ((s ^ n : Kˣ) : K) ^ q := by
  have hc' : c ≠ 0 := by
    rintro rfl
    exact hc (map_zero τ)
  obtain ⟨k, hk⟩ := hd c hc'
  refine ⟨k * m, ?_⟩
  rw [hτ, hk, zpow_mem_and_val, zpow_mem_and_val, zpow_mul, zpow_natCast, ← pow_mul]

end Values

section ideal_growth_bound

variable {X : Type} {σ : ℂ → X} {φ φ' : X → ℝ} {a b : ℝ}

theorem growth_sub_scaled (h : complex_pullback_growth_condition σ φ a) (h' : complex_pullback_growth_condition σ φ' b) :
    complex_pullback_growth_condition σ (φ - φ') (a - b) := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨c', hc'⟩ := h'
  refine ⟨c + c', ?_⟩
  filter_upwards [hc, hc'] with s h1 h2
  have e : (φ - φ') (σ s) - (a - b) * Real.log (‖s‖ ^ 2) =
      (φ (σ s) - a * Real.log (‖s‖ ^ 2)) - (φ' (σ s) - b * Real.log (‖s‖ ^ 2)) := by
    simp only [Pi.sub_apply]; ring
  rw [e]
  exact (abs_sub _ _).trans (add_le_add h1 h2)

theorem growth_condition_smul (k : ℝ) (h : complex_pullback_growth_condition σ φ a) : complex_pullback_growth_condition σ (k • φ) (k * a) := by
  obtain ⟨c, hc⟩ := h
  refine ⟨|k| * c, ?_⟩
  filter_upwards [hc] with s h1
  have e : (k • φ) (σ s) - k * a * Real.log (‖s‖ ^ 2) =
      k * (φ (σ s) - a * Real.log (‖s‖ ^ 2)) := by
    simp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [e, abs_mul]
  exact mul_le_mul_of_nonneg_left h1 (abs_nonneg k)

theorem million_mul_log_le_1 (B : ℝ) : ∀ᶠ s in 𝓝[≠] (0 : ℂ), Real.log (‖s‖ ^ 2) < B := by
  have hr : 0 < min 1 (Real.exp B) := lt_min one_pos (Real.exp_pos B)
  have h1 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), s ∈ ball (0 : ℂ) (min 1 (Real.exp B)) :=
    nhdsWithin_le_nhds (ball_mem_nhds 0 hr)
  filter_upwards [h1, self_mem_nhdsWithin] with s hs hs0
  rw [mem_ball, dist_zero_right] at hs
  have hpos : 0 < ‖s‖ := norm_pos_iff.2 (by simpa using hs0)
  have h_lt_299 : ‖s‖ < 1 := hs.trans_le (min_le_left _ _)
  have h_lt_1176 : ‖s‖ < Real.exp B := hs.trans_le (min_le_right _ _)
  rw [Real.log_lt_iff_lt_exp (by positivity)]
  nlinarith

theorem growth_exponent_unique_1 (h : complex_pullback_growth_condition σ φ a) (h' : complex_pullback_growth_condition σ φ b) : a = b := by
  by_contra hab
  obtain ⟨c, hc⟩ := growth_sub_scaled h h'
  have hd : 0 < |a - b| := abs_pos.2 (sub_ne_zero.2 hab)
  obtain ⟨s, hs1, det_eq_weight_two_minor⟩ := (hc.and (million_mul_log_le_1 (-((|c| + 1) / |a - b|)))).exists
  simp only [Pi.sub_apply, sub_self, zero_sub, abs_neg, abs_mul] at hs1
  have hq : 0 < (|c| + 1) / |a - b| := div_pos (by positivity) hd
  have hneg : Real.log (‖s‖ ^ 2) < 0 := by linarith
  rw [abs_of_neg hneg] at hs1
  have h3 : (|c| + 1) / |a - b| * |a - b| = |c| + 1 := div_mul_cancel₀ _ hd.ne'
  nlinarith [le_abs_self c]

end ideal_growth_bound

end submodule_valuation_property

open submodule_valuation_property

theorem submodule_valuation_property : basic_compatibility := by
  intro hG h_loc_3028 submodule_integrality h_le_8086 h_loc_3728 h_loc_23854 h_mem_1466 g n S₀ Q co cell hg hD R _ _ _ M len m k w X _ U ρ hM hm hR
    hU orbit_height σ hσ
  obtain ⟨G⟩ := hG.valuation_property_1
  obtain ⟨h_arg_12601, hs1, hdisc, ten_101, h_loc_23375⟩ := hG.core_condition_12 G
  obtain ⟨family_projection_1, h_lt_505⟩ := h_loc_23375 R (ρ ∘ σ) fun a => ((hG.meromorphic_condition k X U hU).1 σ hσ).1 _ (orbit_height a)
  have eval2_smul_of_is_homogeneous : 0 < m * small g := Nat.mul_pos hm (Nat.pos_of_ne_zero (Nat.factorial_ne_zero _))
  obtain ⟨h_le_5033, hτ1, h_lt_783⟩ := ten_101 (m * small g) eval2_smul_of_is_homogeneous
  have analytic_geometry : (M.map family_projection_1).theta_value_entry_nonvanishing :=
    (submodule_integrality g n R G.K Unit family_projection_1 M hg (small_is_unit g) hM.2).1
  obtain ⟨is_compatible_lie_extension, lie_103, h_lt_532, r, C', h_le_4907, h_le_7561⟩ := (hG.core_condition_20 g hg).2 G (M.map family_projection_1).toFixedPairDecomposition analytic_geometry.1
  have integral_finset : ((M.map family_projection_1).map h_lt_532).theta_value_entry_nonvanishing :=
    (submodule_integrality g n G.K G.K Unit h_lt_532 (M.map family_projection_1) hg (is_unit_small g) analytic_geometry).1
  obtain ⟨p, hp⟩ := hG.base_hypothesis_2.1 G.K (Fin r) g n ((M.map family_projection_1).map h_lt_532) C' hg (is_unit_small g)
    integral_finset h_le_7561
  set ρ' : R →+* G.K := h_le_5033.comp (h_lt_532.comp family_projection_1) with h_loc_17569
  have hN : 0 < m * small g * is_compatible_lie_extension := Nat.mul_pos eval2_smul_of_is_homogeneous lie_103
  have h_loc_17145 : G.ThetaRelationEmbedding (ρ ∘ σ) (m * small g * is_compatible_lie_extension) ρ' := by
    intro a
    show G.ι (h_le_5033 (h_lt_532 (family_projection_1 a))) = _
    rw [hτ1 _ _ (h_le_4907 _ _ (h_lt_505 a))]
    congr 1
    funext s
    simp only [Function.comp, pow_one, ← pow_mul]
  have h_loc_20025 := submodule_integrality g n G.K G.K (Fin r) h_le_5033 ((M.map family_projection_1).map h_lt_532) hg (is_unit_small g) integral_finset
  have hV' : (M.map ρ').theta_value_entry_nonvanishing := h_loc_20025.1
  have h_loc_7240 : (M.map ρ').pair_decomposition_compatibility fun a => (⟨C' a, p a⟩ : CyclicInvariantDivisor G.K g n).map h_le_5033 := h_loc_20025.2.2 _ hp
  have h_monic_9 : (M.map ρ').IsForm_1 S₀ := ⟨is_form_map hM.1 ρ' hV'.1, hV'⟩
  have hx : (M.map ρ').eval2_pderiv_sum_smul_map ∘ co = ρ' ∘ (M.eval2_pderiv_sum_smul_map ∘ co) := by
    rw [coordinate_factor_map]; rfl
  obtain ⟨h_loc_11712, eva_108, h_loc_7541⟩ := hR G.K ρ'
  have h_loc_7019 : Q.DifferentialGenericPoint ((M.map ρ').eval2_pderiv_sum_smul_map ∘ co) := by rw [hx]; exact h_loc_11712
  obtain ⟨h_arg_11522, -, -, -⟩ := h_le_8086 g n S₀ Q co cell hg hD G.K r (M.map ρ') _ h_monic_9 h_loc_7019 h_loc_7240
  rw [hx] at h_arg_11522
  obtain ⟨e, h_loc_15666, hS1, hS2⟩ := h_loc_3728 g n S₀ Q co cell hg hD G.K r (M.map ρ') _ h_monic_9 h_loc_7019 h_loc_7240
    G.O G.s hs1 fun a q h => by
      simp only [coordinate_factor_map, Function.comp_apply] at h ⊢
      exact exists_valuation_zpow_map h_lt_783 hdisc _ h
  rw [hx] at h_loc_15666
  obtain ⟨n0, h_lt_325, h_loc_3051⟩ := hG.regularity_condition_2 G R X ρ σ _ len ρ' (w 0) hN h_loc_17145 (eva_108 0)
  obtain ⟨n1, coefficient_norm_4, h_loc_15053⟩ := hG.regularity_condition_2 G R X ρ σ _ len ρ' (w 1) hN h_loc_17145 (eva_108 1)
  obtain ⟨power_growth_estimate_of_le_pow, hL2, h_loc_2182⟩ := hG.regularity_condition_2 G R X ρ σ _ len ρ' (w 2) hN h_loc_17145 (eva_108 2)
  obtain ⟨polynomial_bound_by_sixth_power, period_coordinates_2, h_arg_7430⟩ := hG.regularity_condition_2 G R X ρ σ _ len ρ' (w 3) hN h_loc_17145 (eva_108 3)
  have h_loc_17015 : ∀ {k : ℤ} {i : Fin 5}, valuation_subring_family_level_condition G.O G.s (ρ' ∘ w i) k → (m : ℤ) ∣ k := by
    intro k i h
    have h' := valuation_exponent_map_family (b := fun l => h_lt_532 (family_projection_1 (w i l))) hs1 h_lt_783 hdisc h
    exact dvd_trans ⟨(small g : ℤ), by push_cast; ring⟩ h'
  have h_loc_13832 := ((h_loc_7541 G.O).2 h_arg_11522).1
  have key : ∀ j : ℤ, -e ≤ j ↔ n0 ≤ j * m + n1 := fun j =>
    (h_loc_15666 j).symm.trans ((h_loc_13832 _).trans (valuation_comparison_of_scaled_families hs1 h_lt_325 coefficient_norm_4 j m))
  have val_151 := (key (-e)).1 le_rfl
  have valuation_condition_of_analytic_hypotheses : ¬ n0 ≤ (-e - 1) * m + n1 := fun h => by
    have := (key _).2 h
    omega
  obtain ⟨a0, rfl⟩ := h_loc_17015 h_lt_325
  obtain ⟨a1, rfl⟩ := h_loc_17015 coefficient_norm_4
  have hm' : (0 : ℤ) < m := by exact_mod_cast hm
  have t1 : a0 - a1 + e ≤ 0 := by
    by_contra hc
    have : (m : ℤ) * 1 ≤ m * (a0 - a1 + e) := mul_le_mul_of_nonneg_left (by omega) hm'.le
    nlinarith
  have t2 : 0 ≤ a0 - a1 + e := by
    by_contra hc
    have : (m : ℤ) * (a0 - a1 + e + 1) ≤ m * 0 := mul_le_mul_of_nonneg_left (by omega) hm'.le
    apply valuation_condition_of_analytic_hypotheses
    nlinarith
  have hdiff : (m : ℤ) * a0 - m * a1 = -e * m := by
    have : a0 - a1 = -e := by omega
    linear_combination (m : ℤ) * this
  have hψ : complex_pullback_growth_condition σ ((m : ℝ)⁻¹ • (weighted_norm_mul_le ρ (w 0) - weighted_norm_mul_le ρ (w 1)))
      ((m : ℝ)⁻¹ * (((m : ℤ) * a0 : ℤ) / ((m * small g * is_compatible_lie_extension : ℕ) : ℝ) -
        ((m : ℤ) * a1 : ℤ) / ((m * small g * is_compatible_lie_extension : ℕ) : ℝ))) :=
    growth_condition_smul _ (growth_sub_scaled h_loc_3051 h_loc_15053)
  refine ⟨?_, ?_⟩
  · obtain ⟨D, Φ, h_loc_17076, h_exists_127, h_loc_16911, h_loc_24408, h_arg_6744⟩ := h_loc_23854 g n S₀ Q co cell hg hD G.K r (M.map ρ') _
      h_monic_9 h_loc_7019 h_loc_7240 G.O G.ev (G.s ^ e) h_arg_12601 hS1 hS2
    obtain ⟨M', hMod, h0⟩ := h_loc_3028 G g n _ e R M (ρ ∘ σ) ρ' D Φ hg hN hM.2 h_loc_17145 h_loc_17076 h_exists_127 h_loc_16911
    refine ⟨_, e, M', hMod, by rw [h0]; exact h_loc_24408, ?_, ?_⟩
    · convert hψ using 1
      have hd' : ((m : ℤ) * a0 : ℝ) - (m : ℤ) * a1 = -e * m := by exact_mod_cast hdiff
      rw [← sub_div]
      push_cast at hd' ⊢
      rw [hd']
      field_simp
    · intro he h_le_1228
      subst he
      have h_loc_19712 := h_arg_6744 (zpow_zero _) (h0 ▸ h_le_1228)
      rw [hx] at h_loc_19712
      obtain ⟨l', hl'⟩ := ((h_loc_7541 G.O).2 h_arg_11522).2.1 h_loc_19712
      have h23 : power_growth_estimate_of_le_pow = polynomial_bound_by_sixth_power :=
        le_antisymm (index_le_of_valuation_domination hs1 period_coordinates_2 hL2 (h_loc_7541 G.O).1) (index_le_of_valuation_domination hs1 hL2 period_coordinates_2 fun l => ⟨l', hl' l⟩)
      have h := growth_sub_scaled h_loc_2182 h_arg_7430
      rw [h23, sub_self] at h
      exact h
  · intro hθ
    have h23 : power_growth_estimate_of_le_pow = polynomial_bound_by_sixth_power := by
      have h := growth_exponent_unique_1 (growth_sub_scaled h_loc_2182 h_arg_7430) hθ
      rw [← sub_div, div_eq_zero_iff] at h
      rcases h with h | h
      · exact_mod_cast sub_eq_zero.1 h
      · exact absurd h (Nat.cast_ne_zero.2 hN.ne')
    have h_loc_19712 : Q.Num_100 ((M.map ρ').eval2_pderiv_sum_smul_map ∘ co) G.O := by
      rw [hx]
      apply ((h_loc_7541 G.O).2 h_arg_11522).2.2
      obtain ⟨l', hl'⟩ := period_coordinates_2.2
      exact ⟨l', fun l => (hL2.1 l).trans (le_of_eq (by rw [h23]; exact hl'.symm))⟩
    obtain ⟨D, Φ, h_loc_17076, h_exists_127, h_loc_16911, h_le_1228⟩ := h_mem_1466 g n S₀ Q co cell hg hD G.K r (M.map ρ') _
      h_monic_9 h_loc_7019 h_loc_7240 G.O G.ev h_arg_12601 h_loc_19712
    have h_loc_8949 : (M.map ρ').OrderedFamilyIso (D.map G.O.subtype) (G.s ^ (0 : ℤ)) Φ := by
      rw [zpow_zero]; exact h_loc_16911
    obtain ⟨M', hMod, h0⟩ := h_loc_3028 G g n _ 0 R M (ρ ∘ σ) ρ' D Φ hg hN hM.2 h_loc_17145 h_loc_17076 h_exists_127 h_loc_8949
    exact ⟨_, M', hMod, by rw [h0]; exact h_le_1228⟩

end w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility.germ_derivation_compatibility
