module

public import P.CommuteOrBoundedCommonMultiple_M97925
public import P.ResidueDerivationData_M92805
public import P.ExistsWittCoefficientsOfSupportBound_M87997
public import P.ConcatenateIntervalsLeOne_M68878
public import P.ConcatenateIntervalsLeOne_M49501
public import P.LogTermsLeFractionalPowers_M92873
public import P.RankLevelSizeBounds_M49191
public import P.ResidueDerivationScaleTransfer_M59431

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace ExtendedRiemannHypothesis_1.DiscreteScaleBounds

open com_125 com_125.Field com_125.Field.Quantitative_1 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def quartic_coordinate (A x : ℝ) : ℕ := ⌈(2 * A + 7) * Real.logb 2 x⌉₊ + 10

def smooth_mollifier_commutator_deriv_bound (w₀ : FlatUltrafilterModel L) (ϖ : 𝓞 L) : ℝ := 100 * Real.log (max (algebraic_integer_scale w₀ ϖ) 4) + 1

theorem LogarithmicAsymptotics.residue_derivation_data_antitone {c c' : ℕ} {B x : ℝ} {sc : RationalUltrascale} {h : ℝ} (hs : ResidueDerivationData c B x sc h) (hx : 1 ≤ x)
    (hc : c' ≤ c) : ResidueDerivationData c' B x sc h := by
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_thirtieth_power]
  have h_le_3732 : (1 : ℝ) ≤ h := (one_le_pow₀ pol_110).trans hs.scale_pow_le_2
  have h_loc_16353 : (1 : ℝ) ≤ h * sc.T := one_le_mul_of_one_le_of_one_le h_le_3732 pol_110
  have continuous_matrix_eq : (1 : ℝ) ≤ sc.G := pol_110.trans sc.cubic_splitting_bound
  have hme_102 : sc.T ^ c' ≤ sc.T ^ c := pow_le_pow_right₀ pol_110 hc
  have h_le_5299 : (h * sc.T) ^ c' ≤ (h * sc.T) ^ c := pow_le_pow_right₀ h_loc_16353 hc
  have hinv : (sc.T ^ c)⁻¹ ≤ (sc.T ^ c')⁻¹ := inv_anti₀ (by positivity) hme_102
  refine ⟨(pow_le_pow_right₀ hx hc).trans hs.hundred_le_thirtieth_power, hs.n_eq, hs.linear_count_le_log_cube.trans hinv, hs.prime_estimate_identity, hs.galois_factor_ne_zero,
    hme_102.trans hs.scale_pow_le_2, h_le_5299.trans hs.lower_scale_ge, h_le_5299.trans hs.bound_trans_eq, hs.valuation_identity, fun P hP => ?_, hs.scale_bounds_1,
    hs.log_scale_le_3, h_le_5299.trans hs.bound_eq_trans, (pow_le_pow_right₀ continuous_matrix_eq hc).trans hs.growth_pow_le_lambda⟩
  exact ⟨(hs.thin P hP).1, (hs.thin P hP).2.trans
    (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))⟩

theorem LogarithmicAsymptotics.exists_refined_residue_scale {c differential_coefficient_eval : ℕ} {B x : ℝ} {sc : RationalUltrascale} {h : ℝ} (hs : ResidueDerivationData c B x sc h) (hx : 1 ≤ x)
    (hc : 20 * (differential_coefficient_eval + 2) ≤ c) : ∃ sc' : RationalUltrascale, sc'.ω = sc.ω ∧ sc'.n = sc.n ∧ sc'.T = sc.T ∧
      sc'.e = (sc.T ^ (differential_coefficient_eval + 1))⁻¹ ∧ sc'.τ = sc.τ ∧ sc'.G = sc.G ∧ sc'.lo = sc.lo ∧ sc'.Y = sc.Y ∧
      ResidueDerivationData differential_coefficient_eval B x sc' h := by
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_thirtieth_power]
  have adj_101 : (0 : ℝ) < sc.T := by linarith
  have continuous_matrix_eq : (1 : ℝ) ≤ sc.G := pol_110.trans sc.cubic_splitting_bound
  have h0 : 0 < (sc.T ^ (differential_coefficient_eval + 1))⁻¹ := by positivity
  have h1 : (sc.T ^ (differential_coefficient_eval + 1))⁻¹ ≤ 1 / sc.T := by
    rw [one_div]; exact inv_anti₀ adj_101 (le_self_pow₀ pol_110 (Nat.succ_ne_zero _))
  have hee : sc.e ≤ (sc.T ^ (differential_coefficient_eval + 1))⁻¹ :=
    hs.linear_count_le_log_cube.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ pol_110 (by omega)))
  have h2 : sc.τ ≤ ((sc.T ^ (differential_coefficient_eval + 1))⁻¹ / sc.T) ^ 4 :=
    sc.tau_eq_1.trans (pow_le_pow_left₀ (div_nonneg sc.ramification_index_pos.le adj_101.le) (div_le_div_of_nonneg_right hee adj_101.le) 4)
  have h3 : (sc.G / (sc.T ^ (differential_coefficient_eval + 1))⁻¹) ^ 20 ≤ sc.ω.Λ := by
    rw [div_inv_eq_mul]
    calc (sc.G * sc.T ^ (differential_coefficient_eval + 1)) ^ 20 ≤ (sc.G * sc.G ^ (differential_coefficient_eval + 1)) ^ 20 := by
          gcongr; exact sc.cubic_splitting_bound
      _ = sc.G ^ (20 * (differential_coefficient_eval + 2)) := by rw [← pow_succ', ← pow_mul]; ring_nf
      _ ≤ sc.G ^ c := pow_le_pow_right₀ continuous_matrix_eq hc
      _ ≤ sc.ω.Λ := hs.growth_pow_le_lambda
  refine ⟨sc.residue_derivation_of_scale_bounds _ h0 h1 h2 h3, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    (LogarithmicAsymptotics.residue_derivation_data_antitone hs hx (by omega)).residue_derivation_of_scale_bounds _ h0 h1 h2 h3 ?_⟩
  exact inv_anti₀ (by positivity) (pow_le_pow_right₀ pol_110 (Nat.le_succ _))

theorem LogarithmicAsymptotics.interfield_weight_nonneg (w₀ : FlatUltrafilterModel L) (ϖ : 𝓞 L) : 0 ≤ algebraic_integer_scale w₀ ϖ := by
  unfold algebraic_integer_scale
  split_ifs with hϖ
  · exact (Classical.choose_spec (modular_scale_induction w₀ hϖ.1 hϖ.2)).1.le
  · exact le_rfl

open Classical in
set_option maxHeartbeats 800000 in
theorem primitive_generator_conjugate_bound (w₀ : FlatUltrafilterModel L) {ϖ : 𝓞 L} (hgen : IntermediateField.adjoin ℚ {((ϖ : 𝓞 L) : L)} = ⊤)
    (hconj : ∀ τ τ' : L ≃ₐ[ℚ] L, τ ≠ τ' → τ • ϖ ≠ τ' • ϖ)
    (ind_103 : ∀ (τ : L ≃ₐ[ℚ] L) (v : ℤ), 1 ≤ v → v ≤ 3 → τ • ϖ ≠ (v : 𝓞 L)) {β₀ : ℝ} (hβ₀ : 0 < β₀)
    (h_loc_4690 : β₀ ≤ 1 / 100) :
    ∀ A a aQ h_arg_6506 : ℝ, 0 ≤ A → ∃ c₀ : ℝ, h_arg_6506 ≤ c₀ ∧ 0 < c₀ ∧ ∀ differential_coefficient_eval : ℕ, ∃ c : ℕ, differential_coefficient_eval ≤ c ∧ ∀ B : ℝ, ∃ x₁ : ℝ, ∀ x : ℝ, x₁ ≤ x →
    ∀ η : ℝ, x ^ (-a) ≤ η → η ≤ x ^ (-(2 * A + 8)) → ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ x ^ (0.9 : ℝ) →
    ∀ (N M : ℕ) (f : Fin N → ℤ → ℕ), 1 ≤ N → 1 ≤ M → ((N * n * M : ℕ) : ℝ) ≤ x ^ aQ →
    (∀ t, integer_count_condition β₀ η n (f t)) →
    ∀ w : FlatUltrafilterModel L, w.toMaskedCoefficientBounds = w₀.toMaskedCoefficientBounds → ∀ (sc : RationalUltrascale) (h : ℝ), GaloisScaleEstimate w c B x sc h →
    ∀ (q : ℕ) [NeZero q], x ^ 2 ≤ Real.log q → Real.log q ≤ 2 * x ^ 2 →
    ∃ (G m ν : ℝ) (sc' : RationalUltrascale) (_ : NeZero (auxiliary_dimension_bound_1 q (quartic_coordinate A x) (x ^ c₀) m)),
      ArithmeticScaleConditions w sc h n N M f β₀ η q (quartic_coordinate A x) (x ^ c₀) G w₀ ϖ m ∧ h ^ 2 * x ^ (100 * c₀) ≤ G ∧
      (x ^ c₀) ^ 50 ≤ h ∧
      sc'.ω = sc.ω ∧ sc'.n = sc.n ∧ x ^ c₀ ≤ sc'.T ∧ sc'.e ≤ (x ^ c₀)⁻¹ ^ 14 ∧ sc'.τ ≤ local_component_lifting (x ^ c₀) ∧
      ResidueDerivationData differential_coefficient_eval B x sc' h ∧
      x ^ 2 ≤ Real.log (auxiliary_dimension_bound_1 q (quartic_coordinate A x) (x ^ c₀) m) ∧ Real.log (auxiliary_dimension_bound_1 q (quartic_coordinate A x) (x ^ c₀) m) ≤ x ^ 3 ∧
      Real.log (auxiliary_dimension_bound_1 q (quartic_coordinate A x) (x ^ c₀) m) ≤ Real.log q + smooth_mollifier_commutator_deriv_bound w₀ ϖ * n + Real.log x ^ 3 ∧
      Nonempty (∀ α : Fin N × Fin n × Fin M, w.exists_derivation_over_algebraic_extension.InvariantPairApproximation sc' (auxiliary_dimension_bound_1 q (quartic_coordinate A x) (x ^ c₀) m)
        (RootEnumerationCertificate.concatenate_intervals (RootEnumerationCertificate.exists_refined_invariant_approximation fun k => f α.1 k - α.2.1) h η)) ∧
      x ^ aQ ≤ (x ^ c₀) ^ 7 ∧ 0 ≤ ν ∧ ν ^ 2 ≤ 2000 * Fintype.card (L ≃ₐ[ℚ] L) * (n : ℝ) ^ 4 ∧ sc.n = ⌈x⌉₊ ∧
      ∀ P ∈ sc.ω.S, ∀ (s : ZMod ((P : ℕ) ^ sc.n))
        (E : ((Fin N × Fin n × Fin M) × Fin (commute_or_bounded_common_multiple n + 1)) × (L ≃ₐ[ℚ] L) → characteristic_locus → ZMod ((P : ℕ) ^ sc.n)),
        siegel_uniformization_1 (fun o i => E i o) →
          isi_100 (galois_residue_profile w P sc.n (fun β i => eventual_branched_fiber_bound N n M • local_section_transform_1 (n := n) f h η (commute_or_bounded_common_multiple n) β i) (fun _ => s) E) ≤ ν := by
  intro A a aQ h_arg_6506 hA
  have h_le_1259 : 0 ≤ algebraic_integer_scale w₀ ϖ := LogarithmicAsymptotics.interfield_weight_nonneg w₀ ϖ
  obtain ⟨c₀, h_arg_1506, hc₀, hc⟩ := LogarithmicAsymptotics.deg_101 A a aQ h_arg_6506 (max (ultrafilter_element_weight w₀ ϖ) (algebraic_integer_scale w₀ ϖ))
    (algebraic_integer_scale w₀ ϖ) (Fintype.card (L ≃ₐ[ℚ] L)) (Fintype.card w₀.D) hA h_le_1259
  refine ⟨c₀, h_arg_1506, hc₀, fun differential_coefficient_eval => ?_⟩
  obtain ⟨relation_idempotent_presentation, blo_104⟩ := LogarithmicAsymptotics.residue_derivation_scale_transfer
  obtain ⟨c, h_loc_16318, h_loc_7048, h_loc_14917, h_arg_5843, h_le_4651, hx⟩ := hc differential_coefficient_eval relation_idempotent_presentation
  refine ⟨c, h_loc_16318, fun B => ?_⟩
  obtain ⟨x₁, hx₁⟩ := hx B
  refine ⟨x₁, fun x hxx η h_le_3447 h_loc_13417 n hn1 hnx N M f hN hM h_loc_14930 h_mem_156 w hw sc h hs q _ tangent_size_one_of_height_axioms rat_norm_inv_two_le_one => ?_⟩
  have K : LogarithmicAsymptotics.RankLevelSizeBounds A a aQ c₀ c differential_coefficient_eval relation_idempotent_presentation B (max (ultrafilter_element_weight w₀ ϖ) (algebraic_integer_scale w₀ ϖ)) (algebraic_integer_scale w₀ ϖ)
      (Fintype.card (L ≃ₐ[ℚ] L)) (Fintype.card w₀.D) (quartic_coordinate A x) x := hx₁ x hxx
  have hx2 : (2 : ℝ) ≤ x := K.two
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hx0 : (0 : ℝ) < x := by linarith
  have h_le_2154 : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hc1 : 1 ≤ c := by omega
  have h_loc_22210 : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith
  have adj_101 : (0 : ℝ) < sc.T := by linarith
  have hme_102 : sc.T ≤ sc.T ^ c := le_self_pow₀ pol_110 (by omega)
  have h_le_5302 : x ^ c ≤ sc.T := hs.hundred_le_thirtieth_power
  have h_loc_6446 : x ≤ sc.T := (le_self_pow₀ hx1 (by omega)).trans h_le_5302
  have h_loc_16353 : sc.T ^ c ≤ h := hs.scale_pow_le_2
  have h_le_3732 : (1 : ℝ) ≤ h := (one_le_pow₀ pol_110).trans h_loc_16353
  have log_height_linear_family : (0 : ℝ) < h := by linarith
  have h_loc_7722 : (1 : ℝ) ≤ h * sc.T := one_le_mul_of_one_le_of_one_le h_le_3732 pol_110
  have h_le_5299 : h * sc.T ≤ (h * sc.T) ^ c := le_self_pow₀ h_loc_7722 (by omega)
  have hlo : (h * sc.T) ^ c ≤ sc.lo := hs.lower_scale_ge
  have h_le_3913 : sc.T ≤ h * sc.T := le_mul_of_one_le_left adj_101.le h_le_3732
  obtain ⟨P₀, hP₀⟩ : sc.ω.S.Nonempty :=
    Finset.nonempty_of_sum_ne_zero (by rw [sc.ω.sum_fiber_eq_sum_sigma]; exact one_ne_zero)
  have hY : (h * sc.T) ^ c ≤ sc.Y := hlo.trans ((sc.exists_computable_growth_exponent P₀ hP₀).1.trans (sc.exists_computable_growth_exponent P₀ hP₀).2)
  have h_mem_1528 : 0 < sc.Y := by linarith
  have h_loc_2689 : Real.log sc.Y ≤ B * Real.log x := hs.log_scale_le_3
  have h_le_2736 : Real.log (h * sc.T) ≤ B * Real.log x :=
    calc Real.log (h * sc.T) ≤ Real.log ((h * sc.T) ^ c) := Real.log_le_log (by positivity) h_le_5299
      _ ≤ Real.log sc.Y := Real.log_le_log (by positivity) hY
      _ ≤ _ := h_loc_2689
  have h_loc_19172 := Real.log_mul log_height_linear_family.ne' adj_101.ne'
  have h_ne_zero_849 := Real.log_nonneg pol_110
  have h_loc_1131 := Real.log_nonneg h_le_3732
  have hlh : Real.log h ≤ B * Real.log x := by linarith
  have h_loc_4601 : Real.log sc.T ≤ B * Real.log x := by linarith
  have h_lt_244 : ∀ P ∈ sc.ω.S, sc.lo < ((P : ℕ) : ℝ) := fun P hP => by
    rw [hs.valuation_identity]; exact_mod_cast (hs.thin P hP).1
  have h_loc_19448 : ∀ P ∈ sc.ω.S, ((P : ℕ) : ℝ) ≤ sc.Y := fun P hP => (sc.exists_computable_growth_exponent P hP).2
  have hPx : ∀ P ∈ sc.ω.S, x < ((P : ℕ) : ℝ) := fun P hP => by
    linarith [h_lt_244 P hP, h_le_5299, hlo, h_le_3913]
  have h_loc_2675 : (sc.n : ℝ) ≤ x + 1 := by rw [hs.n_eq]; exact (Nat.ceil_lt_add_one hx0.le).le
  have h_loc_20628 : x ^ (0.9 : ℝ) ≤ x := by linarith [K.sublinear_term_add_one_le, Real.rpow_nonneg hx0.le (0.9 : ℝ)]
  have h_le_3635 : n ≤ sc.n := by
    rw [hs.n_eq]; exact_mod_cast (hnx.trans h_loc_20628).trans (Nat.le_ceil x)
  have hlt_103 : 0 < η := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) h_le_3447
  have tan_101 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hS1 : (1 : ℝ) ≤ x ^ c₀ := Real.one_le_rpow hx1 hc₀.le
  have h_loc_10399 : ∀ k : ℕ, (k : ℝ) * c₀ ≤ c → (x ^ c₀) ^ k ≤ sc.T := fun k hk => by
    rw [← Real.rpow_mul_natCast hx0.le]
    calc x ^ (c₀ * k) ≤ x ^ (c : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
      _ = x ^ c := Real.rpow_natCast x c
      _ ≤ sc.T := h_le_5302
  have hST : x ^ c₀ ≤ sc.T := by
    simpa using h_loc_10399 1 (by push_cast; linarith)
  have h_le_4965 : (x ^ c₀) ^ 14 ≤ sc.T := h_loc_10399 14 (by push_cast; linarith)
  have h_loc_6700 : (x ^ c₀) ^ 20 ≤ sc.T := h_loc_10399 20 (by push_cast; linarith)
  have h_lt_867 : (x ^ c₀) ^ 50 ≤ h := (h_loc_10399 50 (by push_cast; linarith)).trans (hme_102.trans h_loc_16353)
  have he1 : sc.e ≤ sc.T⁻¹ := hs.linear_count_le_log_cube.trans (inv_anti₀ adj_101 hme_102)
  have h_lt_141 : sc.e ≤ (x ^ c₀)⁻¹ ^ 14 := by
    rw [inv_pow]; exact he1.trans (inv_anti₀ (by positivity) h_le_4965)
  have h_le_5070 : sc.τ ≤ local_component_lifting (x ^ c₀) := by
    show sc.τ ≤ (x ^ c₀)⁻¹ ^ 20
    have h_le_8340 : 0 ≤ sc.e / sc.T := div_nonneg sc.ramification_index_pos.le adj_101.le
    have h_le_4145 : sc.e / sc.T ≤ 1 := by
      rw [div_le_one adj_101]; linarith [sc.linear_count_le_log_cube, div_le_one_of_le₀ pol_110 adj_101.le, one_div sc.T]
    calc sc.τ ≤ (sc.e / sc.T) ^ 4 := sc.tau_eq_1
      _ ≤ sc.e / sc.T := pow_le_of_le_one h_le_8340 h_le_4145 (by norm_num)
      _ ≤ sc.e := div_le_self sc.ramification_index_pos.le pol_110
      _ ≤ (x ^ c₀)⁻¹ ^ 20 := by rw [inv_pow]; exact he1.trans (inv_anti₀ (by positivity) h_loc_6700)
  have h_loc_19108 : (1 : ℝ) ≤ x ^ (100 * c₀) := Real.one_le_rpow hx1 (by linarith)
  have h_loc_12741 : h ≤ h ^ 2 := by nlinarith
  have h_le_6322 : (x ^ c₀) ^ 50 ≤ h ^ 2 * x ^ (100 * c₀) :=
    h_lt_867.trans (h_loc_12741.trans (le_mul_of_one_le_right (by positivity) h_loc_19108))
  have h_le_7296 : Real.log (h ^ 2 * x ^ (100 * c₀)) ≤ x ^ c₀ := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_rpow hx0]
    have := K.add_log_le_rpow _ hlh; push_cast; linarith
  have h_le_4697 : (h ^ 2 * x ^ (100 * c₀)) ^ 1000 ≤ sc.ω.Λ := by
    set k := ⌈100 * c₀⌉₊ with hk
    have hxk : x ^ (100 * c₀) ≤ sc.T ^ k :=
      calc x ^ (100 * c₀) ≤ x ^ (k : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (Nat.le_ceil _)
        _ = x ^ k := Real.rpow_natCast x k
        _ ≤ sc.T ^ k := pow_le_pow_left₀ hx0.le h_loc_6446 k
    have h_loc_16545 : h ^ 2 * x ^ (100 * c₀) ≤ (h * sc.T) ^ (k + 2) := by
      rw [mul_pow]
      exact mul_le_mul (pow_le_pow_right₀ h_le_3732 (by omega))
        (hxk.trans (pow_le_pow_right₀ pol_110 (by omega))) (by positivity) (by positivity)
    calc (h ^ 2 * x ^ (100 * c₀)) ^ 1000 ≤ ((h * sc.T) ^ (k + 2)) ^ 1000 :=
          pow_le_pow_left₀ (by positivity) h_loc_16545 1000
      _ = (h * sc.T) ^ (1000 * (k + 2)) := by rw [← pow_mul, Nat.mul_comm (k + 2) 1000]
      _ ≤ (h * sc.T) ^ c := pow_le_pow_right₀ h_loc_7722 h_le_4651
      _ ≤ sc.ω.Λ := hs.bound_trans_eq
  have h_lt_1085 : w.extension_set_of_finset ≤ sc.T := by
    by_cases extension_size_le : w.extension_set_of_finset ≤ 1
    · linarith
    · push_neg at extension_size_le
      have := Real.log_le_sub_one_of_pos hx0
      linarith [le_self_pow₀ extension_size_le.le (by norm_num : (10 : ℕ) ≠ 0), hs.extension_set_le]
  have h_loc_12586 : h / (eventual_branched_fiber_bound N n M : ℝ) ≤ h ^ 2 * x ^ (100 * c₀) := by
    have hK0 : (0 : ℝ) ≤ ((N * n * M : ℕ) : ℝ) := Nat.cast_nonneg _
    have ha : (eventual_branched_fiber_bound N n M : ℝ) = ((N * n * M : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) :=
      Real.coe_toNNReal _ (Real.rpow_nonneg hK0 _)
    rw [ha, Real.rpow_neg hK0, div_inv_eq_mul, ← Real.sqrt_eq_rpow]
    calc h * Real.sqrt ((N * n * M : ℕ) : ℝ) ≤ h * x ^ (100 * c₀) :=
          mul_le_mul_of_nonneg_left ((Real.sqrt_le_sqrt h_loc_14930).trans K.sqrt_rpow_le_rpow) log_height_linear_family.le
      _ ≤ h ^ 2 * x ^ (100 * c₀) := mul_le_mul_of_nonneg_right h_loc_12741 (by positivity)
  set m : ℝ := max (algebraic_integer_scale w₀ ϖ) 4 ^ (50 * n) * (x ^ c₀) ^ 30 with hm
  have h4 : (0 : ℝ) < max (algebraic_integer_scale w₀ ϖ) 4 := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hm0 : 0 < m := mul_pos (pow_pos h4 _) (by positivity)
  have h_lt_212 : 0 < ⌈(x ^ c₀) ^ 20⌉₊ := Nat.ceil_pos.mpr (by positivity)
  have h_lt_755 : 0 < ⌈m⌉₊ := Nat.ceil_pos.mpr hm0
  haveI h_loc_11407 : NeZero (auxiliary_dimension_bound_1 q (quartic_coordinate A x) (x ^ c₀) m) :=
    ⟨by unfold auxiliary_dimension_bound_1 field_degree_cutoff; exact Nat.mul_ne_zero (Nat.mul_ne_zero (Nat.mul_ne_zero (NeZero.ne q)
      (pow_ne_zero _ h_lt_212.ne')) h_lt_755.ne') h_lt_755.ne'⟩
  have h_loc_23975 : (0 : ℝ) < (⌈(x ^ c₀) ^ 20⌉₊ : ℝ) := by exact_mod_cast h_lt_212
  have h_loc_8384 : (0 : ℝ) < (⌈m⌉₊ : ℝ) := by exact_mod_cast h_lt_755
  have hq3 : Real.log (auxiliary_dimension_bound_1 q (quartic_coordinate A x) (x ^ c₀) m : ℝ) = Real.log q +
      (2 * (quartic_coordinate A x : ℝ) * Real.log (⌈(x ^ c₀) ^ 20⌉₊ : ℝ) + 2 * Real.log (⌈m⌉₊ : ℝ)) := by
    unfold auxiliary_dimension_bound_1 field_degree_cutoff
    push_cast
    rw [Real.log_mul (by positivity) h_loc_8384.ne', Real.log_mul (by positivity) h_loc_8384.ne',
      Real.log_mul tan_101.ne' (by positivity), Real.log_pow]
    push_cast; ring
  have h_le_6615 : 0 ≤ 2 * (quartic_coordinate A x : ℝ) * Real.log (⌈(x ^ c₀) ^ 20⌉₊ : ℝ) + 2 * Real.log (⌈m⌉₊ : ℝ) := by
    have := Real.log_natCast_nonneg ⌈(x ^ c₀) ^ 20⌉₊
    have := Real.log_natCast_nonneg ⌈m⌉₊
    positivity
  have orbit_height := K.mod n hn1 hnx (Real.log q) rat_norm_inv_two_le_one
  have h_loc_18072 : Real.log (auxiliary_dimension_bound_1 q (quartic_coordinate A x) (x ^ c₀) m : ℝ) ≤ x ^ 3 := by rw [hq3]; exact orbit_height.1
  have h_loc_22905 : (0 : ℝ) < (auxiliary_dimension_bound_1 q (quartic_coordinate A x) (x ^ c₀) m : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have h_le_7380 : Real.log q ≤ Real.log (auxiliary_dimension_bound_1 q (quartic_coordinate A x) (x ^ c₀) m : ℝ) := by rw [hq3]; linarith
  obtain ⟨sc', h_loc_10146, hn', hT', lie_bracket_eq_zero_of_ne, hτ', hG', h_loc_22453, hY', h_le_313⟩ :=
    LogarithmicAsymptotics.exists_refined_residue_scale hs.toResidueDerivationData hx1 h_loc_14917
  have h_loc_18428 : ((integer_scale_cutoff β₀ η : ℤ) : ℝ) ≤ sc.T := by
    unfold integer_scale_cutoff
    have h_loc_2176 : 1 / η ≤ x ^ a := by
      have := one_div_le_one_div_of_le (Real.rpow_pos_of_pos hx0 _) h_le_3447
      rw [Real.rpow_neg hx0.le, one_div (x ^ a)⁻¹, inv_inv] at this; exact this
    have h_le_1363 : β₀ / η ≤ 1 / η := div_le_div_of_nonneg_right (by linarith) hlt_103.le
    have := Int.ceil_lt_add_one (β₀ / η)
    have := K.tendsto_centered_value_log
    linarith
  have h_loc_4191 : sc.Y ^ sc.n * (h * sc.T ^ (differential_coefficient_eval + 1)) ^ relation_idempotent_presentation ≤ (auxiliary_dimension_bound_1 q (quartic_coordinate A x) (x ^ c₀) m : ℝ) := by
    rw [← Real.log_le_log_iff (by positivity) h_loc_22905, Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_mul log_height_linear_family.ne' (by positivity), Real.log_pow]
    have := K.exists_nonsingular_derivative_matrix _ _ _ h_loc_2689 hlh h_loc_4601 sc.n h_loc_2675
    push_cast
    linarith
  have h_loc_5649 : (auxiliary_dimension_bound_1 q (quartic_coordinate A x) (x ^ c₀) m : ℝ) ≤ Real.exp sc.T := by
    calc (auxiliary_dimension_bound_1 q (quartic_coordinate A x) (x ^ c₀) m : ℝ) = Real.exp (Real.log (auxiliary_dimension_bound_1 q (quartic_coordinate A x) (x ^ c₀) m : ℝ)) :=
          (Real.exp_log h_loc_22905).symm
      _ ≤ Real.exp sc.T := Real.exp_le_exp.mpr (by linarith [K.cubic_parameter_bound])
  have h_cont_47 := blo_104 (M := M) differential_coefficient_eval c h_loc_7048 h_loc_14917 w.exists_derivation_over_algebraic_extension hs.toResidueDerivationData h_loc_10146 hn' hT' lie_bracket_eq_zero_of_ne hτ' hG' h_loc_22453 hY' f hβ₀ h_loc_4690 hlt_103
    (h_loc_13417.trans K.rpow_neg_le_fiftieth) h_loc_18428 h_mem_156 h_le_3635 (auxiliary_dimension_bound_1 q (quartic_coordinate A x) (x ^ c₀) m) h_loc_4191 h_loc_5649
  have h_loc_17340 : NumberFieldApproximationData sc.ω sc.n n f β₀ h η :=
    ⟨log_height_linear_family, hlt_103, sc.one_le_parameter, h_le_3635, h_mem_156, h_loc_4690, h_le_3732, fun P hP => by
      linarith [h_lt_244 P hP, h_le_5299, hlo, h_le_3913, h_loc_22210, mul_le_mul_of_nonneg_left h_loc_22210 log_height_linear_family.le]⟩
  have hD : Fintype.card w.toMaskedCoefficientBounds.D = Fintype.card w₀.toMaskedCoefficientBounds.D := by rw [hw]
  refine ⟨h ^ 2 * x ^ (100 * c₀), m, Real.sqrt (2000 * Fintype.card (L ≃ₐ[ℚ] L) * (n : ℝ) ^ 4), sc', h_loc_11407,
    ?_, le_rfl, h_lt_867, h_loc_10146, hn', hT' ▸ hST, ?_, hτ' ▸ h_le_5070, h_le_313,
    tangent_size_one_of_height_axioms.trans h_le_7380, h_loc_18072, ?_, h_cont_47, K.rpow_le_seventh_pow, Real.sqrt_nonneg _, (Real.sq_sqrt (by positivity)).le,
    hs.n_eq, fun P hP s E hE => (le_abs_self _).trans
      (Real.abs_le_sqrt (number_field_residue_approximation w sc f β₀ h η h_loc_17340 hN hM P hP s E hE))⟩
  · exact
      { host := hw
        reg := ⟨⟨K.hundred_le_scale, h_le_6322, h_le_7296, h_le_4697⟩, hs.index_condition_1.2.1, hs.extension_set_le.trans K.log_le_rpow⟩
        ST := hST
        polynomial_filtration_condition_holds := h_lt_141
        bound_proof_eq := h_le_5070
        strict_bound := h_lt_1085
        exists_group_factorization := h_loc_17340
        hS := (pow_le_pow_right₀ hS1 (by norm_num)).trans h_lt_867
        hG := h_loc_12586
        card := K.card n (N * n * M) hn1 hnx (Nat.mul_pos (Nat.mul_pos hN hn1) hM) h_loc_14930
        image_mem_span := K.image_mem_span
        le_add_left_1 := Nat.le_add_left _ _
        extension_eq := h_loc_13417.trans K.extension_eq
        exi_138 := fun P hP => by
          have h_le_1176 : (7 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast sc.ω.seven_le_mem P hP
          have h_loc_11775 : Real.log ((P : ℕ) : ℝ) ≤ B * Real.log x :=
            (Real.log_le_log (by linarith) (h_loc_19448 P hP)).trans h_loc_2689
          have := K.exi_138 _ h_loc_11775 sc.n h_loc_2675
          rw [← Real.log_le_log_iff (by positivity) tan_101, Real.log_mul (by positivity) (by positivity),
            Real.log_pow, Real.log_pow, Real.log_rpow hx0]
          push_cast
          linarith
        polynomial_condition_5 := fun P hP => by
          show (Fintype.card w.toMaskedCoefficientBounds.D : ℝ) * _ ≤ _
          rw [hD]
          exact (mul_le_mul_of_nonneg_left h_loc_18072 (Nat.cast_nonneg _)).trans K.lie_representation_subquotient
        polynomial_compatibility_8 := fun P hP => by
          refine ⟨K.BoundedCoefficientFamily.trans (hPx P hP).le, ?_⟩
          have h_le_4474 : ((50 * n : ℕ) : ℝ) < ((P : ℕ) : ℝ) := by
            push_cast; linarith [hPx P hP, K.sublinear_term_add_one_le, hnx]
          exact_mod_cast h_le_4474
        paired_bounds_eq := ⟨mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h_le_1259 (le_max_left _ _) _) (by positivity),
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (le_max_right _ _) _) (by positivity)⟩
        gen := hgen
        conj := hconj
        node := ind_103 }
  · rw [lie_bracket_eq_zero_of_ne, inv_pow]
    exact inv_anti₀ (by positivity) (h_le_4965.trans (le_self_pow₀ pol_110 (Nat.succ_ne_zero _)))
  · rw [hq3]; unfold smooth_mollifier_commutator_deriv_bound; linarith [orbit_height.2]

end ExtendedRiemannHypothesis_1.DiscreteScaleBounds
