module
public import P.UltrascaleParameterBounds_M71440
public import P.ResidueDerivationData_M92805
public import P.UltrascalePowerBounds_M06661
public import P.GaloisFieldMeasure_M55327
public import P.NumberFieldApproximationData_M04769
public import P.ExistsUniformModulusConstants_M39481
public import P.WeightedProductBound_M66799
public import P.WtNonneg_M99748
public import P.RootScaleBoundsEstimate_M35155

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.LogarithmicWeights

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.matrix_sequence_bound_1

open Classical

private theorem residue_family_support {σ₀ : Type} {η : ℝ} {m : ℕ} {g : σ₀ → ℤ → ℕ} (hη : 0 < η) (hD : residue_family_bound η m g)
    (a : σ₀) : ∀ k, g a k ≠ 0 → 0 ≤ k ∧ k < integer_scale η := by
  intro k hk
  obtain ⟨h1, h2⟩ := hD.2 a k hk
  constructor
  · by_contra hneg
    have val_151 : k ≤ -1 := by omega
    have valuation_condition_of_analytic_hypotheses : (k : ℝ) ≤ -1 := by exact_mod_cast val_151
    have prime_measure_eq_4 : (k : ℝ) * η < 0 := by nlinarith
    have h_le_8537 := Real.exp_lt_exp.mpr prime_measure_eq_4
    rw [Real.exp_zero] at h_le_8537
    norm_num at h1
    linarith
  · have hl := Real.log_le_log (Real.exp_pos _) h2
    rw [Real.log_exp] at hl
    have h_le_5742 : Real.log 1.47 < Real.log 1.8 := Real.log_lt_log (by norm_num) (by norm_num)
    have h3 : (k : ℝ) + 1 < Real.log 1.8 / η := by
      rw [lt_div_iff₀ hη]
      linarith
    have h4 : Real.log 1.8 / η ≤ (integer_scale η : ℝ) := by
      unfold integer_scale
      exact Int.le_ceil _
    have h5 : ((k + 1 : ℤ) : ℝ) < ((integer_scale η : ℤ) : ℝ) := by
      push_cast
      linarith
    have abv_100 : k + 1 < integer_scale η := by exact_mod_cast h5
    omega

private theorem sum_repeated_coordinates {σ₀ : Type} [Fintype σ₀] {r : ℕ} (f : σ₀ × Fin (r + 1) → ℝ) (N : ℕ) :
    ∑ α : (σ₀ × Fin N) × Fin (r + 1), f (α.1.1, α.2) = (N : ℝ) * ∑ α : σ₀ × Fin (r + 1), f α := by
  simp only [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Finset.mul_sum]

private theorem ultrascale_power_bounds_mono {ce c c' : ℕ} {B x : ℝ} {sc : RationalUltrascale} {h : ℝ} (hx : 1 ≤ x) (hc : c ≤ c')
    (hs : FiniteEntropy_1.UltrascalePowerBounds ce c' B x sc h) : FiniteEntropy_1.UltrascalePowerBounds ce c B x sc h := by
  have hT : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.hundred_le_thirtieth_power
  have hG : (1 : ℝ) ≤ sc.G := hT.trans sc.cubic_splitting_bound
  have hh : (1 : ℝ) ≤ h := (one_le_pow₀ hT).trans hs.scale_pow_le_2
  have h_loc_16353 : (1 : ℝ) ≤ h * sc.T := by nlinarith
  refine ⟨(pow_le_pow_right₀ hx hc).trans hs.hundred_le_thirtieth_power, hs.scale_error_le_fourth_pow, hs.prime_estimate_identity, (pow_le_pow_right₀ hT hc).trans hs.scale_pow_le_2,
    (pow_le_pow_right₀ h_loc_16353 hc).trans hs.lower_scale_ge, (pow_le_pow_right₀ h_loc_16353 hc).trans hs.bound_trans_eq, hs.valuation_identity, ?_, hs.scale_bounds_1,
    hs.log_scale_le_3, (pow_le_pow_right₀ h_loc_16353 hc).trans hs.bound_eq_trans, (pow_le_pow_right₀ hG hc).trans hs.growth_pow_le_lambda, hs.eval_fderiv_eq_sum, hs.scale_mul_inv_le_tau⟩
  have hz : (sc.T ^ c')⁻¹ ≤ (sc.T ^ c)⁻¹ :=
    inv_anti₀ (pow_pos (by linarith) _) (pow_le_pow_right₀ hT hc)
  intro P hP
  obtain ⟨h1, h2⟩ := hs.thin P hP
  refine ⟨h1, h2.trans ?_⟩
  have : (0 : ℝ) ≤ (⌊sc.lo⌋₊ : ℝ) := Nat.cast_nonneg _
  nlinarith

private theorem weighted_linear_error_bound {P K Wo L h X D relation_witness_compatible LocalModelCompatibility C C₇ : ℝ} (hP : 1 ≤ P) (hK : 1 ≤ K) (hh : 0 ≤ h)
    (hX : 0 ≤ X) (h_arg_13240 : 1 ≤ C₇) (hC : 10 * C₇ + 200 ≤ C) (hD : D ≤ h * Wo * L + h * K * X) (hme_102 : relation_witness_compatible ≤ h)
    (h_iff_20 : LocalModelCompatibility ≤ 2 * h) :
    P * (10 * (D + relation_witness_compatible)) + LocalModelCompatibility ≤ h * (P * (10 * Wo)) * L + C * h * (P * K) * (X + 1) := by
  have hP0 : 0 ≤ P := by linarith
  have a1 : P * D ≤ P * (h * Wo * L + h * K * X) := mul_le_mul_of_nonneg_left hD hP0
  have a2 : P * relation_witness_compatible ≤ P * h := mul_le_mul_of_nonneg_left hme_102 hP0
  have le_one_sub_inv_mul : 1 ≤ P * K := one_le_mul_of_one_le_of_one_le hP hK
  have hPK : 0 ≤ h * (P * K) := mul_nonneg hh (by linarith)
  have iterate_two_pow_le_ack : h ≤ h * (P * K) := le_mul_of_one_le_right hh le_one_sub_inv_mul
  have iterate_ack_le_higher_ack : P * h ≤ h * (P * K) := by
    have := mul_le_mul_of_nonneg_left hK (mul_nonneg hP0 hh)
    nlinarith [this]
  have a7 : 0 ≤ (C - 12) * (h * (P * K) * (X + 1)) :=
    mul_nonneg (by linarith) (mul_nonneg hPK (by linarith))
  have iterate_ack_six_le_ack_eight : 0 ≤ 2 * (h * (P * K) * X) := mul_nonneg (by norm_num) (mul_nonneg hPK hX)
  nlinarith [a1, a2, iterate_two_pow_le_ack, iterate_ack_le_higher_ack, a7, iterate_ack_six_le_ack_eight]

set_option maxHeartbeats 800000 in
theorem exists_uniform_scale_constant (hH : galois_field_measure_condition) : ∃ h_arg_3977 : ℕ, ∀ ce : ℕ, h_arg_3977 ≤ ce → ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ C : ℝ, C₀ ≤ C → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : FlatUltrafilterModel) (sc : RationalUltrascale) (h η β : ℝ) (m r : ℕ) (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀]
      (g : σ₀ → ℤ → ℕ) (N'' eq₂ e₃ : ℕ) (k₀ : ℤ) (D R o ν e U δ δ₁ h_arg_11968 em X : ℝ),
    FiniteEntropy_1.UltrascalePowerBounds ce c B x sc h → 1 ≤ x → UltrascaleParameterBounds c Θ sc h η (Fintype.card (σ₀ × Fin (r + 1))) →
    c * Real.log (h * sc.T) ≤ sc.n / 100 →
    0 < β → β ≤ 1 / 500 → 1 ≤ r → r ≤ m → (m : ℝ) ≤ sc.n → residue_family_bound η m g →
    (∀ α k, scale_index_condition η β k → r ≤ g α k) → Nonempty σ₀ → k₀ ≤ 0 → Real.exp (-(k₀ * η)) ≤ Θ →
    (2 : ℝ) ^ e₃ * sc.T ^ 10 ≤ 2 ^ eq₂ → sc.Y ^ sc.n * (h * sc.T) ^ c ≤ 2 ^ e₃ → eq₂ * Real.log 2 ≤ Θ →
    1 ≤ R → R ≤ Θ → 0 ≤ D → D ≤ h * sc.T → 0 ≤ X →
    D ≤ h * (∑ α : σ₀ × Fin (r + 1), RootEnumerationCertificate.wt (root_certificate_sub_const (root_enumeration_certificate_of_multiplicities r (g α.1) α.2) (1 / 2)) η m 0 (integer_scale η)) *
        (eq₂ * Real.log 2) + h * Fintype.card (σ₀ × Fin (r + 1)) * X →
    (10 * R + Θ ^ C) ^ 2 ≤ N'' → (N'' : ℝ) ≤ sc.T → N'' * (10 * (D + sc.T ^ c)) ≤ h * sc.T ^ 2 / 10 ^ 9 →
    0 ≤ o → o ≤ sc.T ^ (-(6 / 10 : ℝ)) → 0 ≤ e → e ≤ 1 → 0 ≤ δ →
    sc.T ^ (1 / 1000 : ℝ) / 10 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 →
    0 ≤ δ₁ → 0 ≤ em → 0 ≤ h_arg_11968 → h_arg_11968 ≤ sc.T ^ (1 / 100 : ℝ) →
    RationalBoxApproximation_1 w sc h η (σ₀ × Fin (r + 1)) (2 ^ eq₂) (2 ^ e₃) (fun α => root_certificate_sub_const (root_enumeration_certificate_of_multiplicities r (g α.1) α.2) (1 / 2))
      (fun α => root_enumeration_1 r η k₀ α.2) 0 (1 / 2) D R o ν e (3 * sc.n * Real.log sc.Y) U δ δ₁
      (sc.T ^ (1 / 1000 : ℝ)) h_arg_11968 em →
    ∃ S : RootScaleBounds w sc h η β r (σ₀ × Fin N'') (2 ^ eq₂) (2 ^ e₃) (fun α => root_enumeration r (g α.1.1) α.2) k₀
        (h * (∑ α : (σ₀ × Fin N'') × Fin (r + 1), RootEnumerationCertificate.wt (root_enumeration r (g α.1.1) α.2) η r 0
            ⌈Real.log 1.9 / η⌉) * (eq₂ * Real.log 2) +
          C * h * Fintype.card ((σ₀ × Fin N'') × Fin (r + 1)) * (X + 1))
        (C * Real.sqrt ((r + 1) * Fintype.card ((σ₀ × Fin N'') × Fin (r + 1))) * Real.log sc.T)
        (10 * Real.sqrt N'' * (o + sc.T ^ (-(9 / 10 : ℝ))))
        (C * Real.sqrt ((r + 1) * Fintype.card ((σ₀ × Fin N'') × Fin (r + 1))))
        (3 * sc.n * Real.log sc.Y) (U - C * r - c * Real.log sc.T) (10 * δ + prime_power_residue_family_condition.neg_mul_error_bound sc 9)
        (C * δ₁ + C * em + prime_power_residue_family_condition.neg_mul_error_bound sc 9) (sc.T ^ (1 / 1000 : ℝ)) (N'' * (10 * h_arg_11968 + 300)) (10 * N'' * em),
      ∃ ζ : ∀ α : (σ₀ × Fin N'') × Fin (r + 1), ResidueCellEstimate w sc (2 ^ eq₂) ((root_enumeration r (g α.1.1) α.2).concatenate_intervals h η),
        (∀ α, prime_power_residue_family_condition.ResidueMomentBounds (ζ α)) ∧
        SquareCornerBounds S.y (Inv_100.wei_100 fun α => (ζ α).toInv_100)
          ((10 * e + prime_power_residue_family_condition.neg_mul_error_bound sc 9) * Real.sqrt (Fintype.card ((σ₀ × Fin N'') × Fin (r + 1)))) := by
  obtain ⟨h_arg_3977, C₇, h_arg_13240, h_le_6078⟩ := exists_uniform_modulus_constants_1 hH
  refine ⟨h_arg_3977, fun ce hce => ?_⟩
  obtain ⟨h_loc_2858, h_le_340⟩ := h_le_6078 ce hce
  refine ⟨10 * C₇ + 200, by linarith, fun C h_loc_12429 => ?_⟩
  refine ⟨max (max (h_loc_2858 + 1) 300) (⌈C₇⌉₊ + 2), fun cc hcc => ?_⟩
  have h_le_1911 : h_loc_2858 + 1 ≤ cc := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hcc
  have h_le_2221 : 300 ≤ cc := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hcc
  have h_le_2967 : ⌈C₇⌉₊ + 2 ≤ cc := le_trans (le_max_right _ _) hcc
  intro Θ B x w sc h η β m r σ₀ _ _ g N'' eq₂ e₃ k₀ D R o ν e U δ δ₁ h_arg_11968 em X
    hS hx hSt uniform_point_valuation_bound h_ne_zero_1056 h_le_1699 hr1 hrm hmn hlo_138 h_mem_156 eva_108 hk₀ h_arg_13175 hq hq₁ heq maximal_valuation_difference h_arg_12174 padic_field_derivation h_arg_404 first_variable_not_mem_ideal h_loc_9617 h_loc_21775 h_arg_5542 h_loc_9999
    zero_dependent_over_transport h_loc_20641 e0 e1 δ0 dedekind_valuation_condition_1 matrix_inv_and_det_derivative_formulas h_arg_11684 matrix_regularity_of_small_parameter h_arg_11577 h_arg_1682 hUp
  have h_le_4226 : h_loc_2858 ≤ cc := by omega
  have h_loc_22210 : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith
  have h_loc_18580 : (0 : ℝ) < sc.T := by linarith
  have hΘ : (100 : ℝ) ≤ Θ := hSt.ge
  have h_le_5806 : (1 : ℝ) ≤ Θ := by linarith
  have h_le_419 : ∀ k, k ≤ cc → Θ ^ k ≤ sc.T := fun k hk => (pow_le_pow_right₀ h_le_5806 hk).trans hSt.pow_le
  have theta_pow_le_scale_1 : Θ ≤ sc.T := by simpa using h_le_419 1 (by omega)
  have h_loc_7910 : ∀ k, k ≤ cc → sc.T ^ k ≤ h := fun k hk => (pow_le_pow_right₀ pol_110 hk).trans hS.scale_pow_le_2
  have h_le_3732 : (1 : ℝ) ≤ h := by simpa using h_loc_7910 0 (by omega)
  have h_le_1161 : (0 : ℝ) < h := by linarith
  have h_loc_7722 : (1 : ℝ) ≤ h * sc.T := one_le_mul_of_one_le_of_one_le h_le_3732 pol_110
  have hlt_103 := hSt.coeff_gap_sub_one
  have h_loc_3903 : 0 ≤ Real.log sc.T := Real.log_nonneg pol_110
  have hlo_101 : 0 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 9 := by
    unfold prime_power_residue_family_condition.neg_mul_error_bound
    exact Real.rpow_nonneg h_loc_18580.le _
  set K : ℝ := (Fintype.card (σ₀ × Fin (r + 1)) : ℝ) with hK
  have hK1 : (1 : ℝ) ≤ K := by
    have : 0 < Fintype.card (σ₀ × Fin (r + 1)) := Fintype.card_pos
    rw [hK]
    exact_mod_cast this
  have hcard : ((Fintype.card ((σ₀ × Fin N'') × Fin (r + 1)) : ℕ) : ℝ) = N'' * K := by
    rw [hK]
    simp only [Fintype.card_prod, Fintype.card_fin]
    push_cast
    ring
  set a : ℝ := ((r : ℝ) + 1) * K with ha
  have harnack_imaginary_part : (1 : ℝ) ≤ a := by
    have : (1 : ℝ) ≤ (r : ℝ) + 1 := by linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
    exact one_le_mul_of_one_le_of_one_le this hK1
  have hsa : 1 ≤ Real.sqrt a := Real.one_le_sqrt.mpr harnack_imaginary_part
  have h_loc_2888 := ultrascale_power_bounds_mono hx h_le_4226 hS
  have h_loc_10703 : UltrascaleParameterBounds h_loc_2858 Θ sc h η (Fintype.card (σ₀ × Fin (r + 1))) :=
    { hSt with pow_le := (pow_le_pow_right₀ h_le_5806 h_le_4226).trans hSt.pow_le }
  have hq' : ((2 ^ e₃ : ℕ) : ℝ) * sc.T ^ 10 ≤ ((2 ^ eq₂ : ℕ) : ℝ) := by
    push_cast
    exact hq
  have h_mem_1130 : sc.Y ^ sc.n * (h * sc.T) ^ h_loc_2858 ≤ ((2 ^ e₃ : ℕ) : ℝ) := by
    push_cast
    rcases le_or_gt 0 (sc.Y ^ sc.n) with hY | hY
    · exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h_loc_7722 h_le_4226) hY).trans hq₁
    · have h1 : sc.Y ^ sc.n * (h * sc.T) ^ h_loc_2858 < 0 := mul_neg_of_neg_of_pos hY (pow_pos (by linarith) _)
      have h2 : (0 : ℝ) ≤ 2 ^ e₃ := by positivity
      linarith
  have h_loc_3603 : Real.log ((2 ^ eq₂ : ℕ) : ℝ) ≤ Θ := by
    push_cast
    rw [Real.log_pow]
    exact heq
  have hrn : (r : ℝ) ≤ sc.n := le_trans (by exact_mod_cast hrm) hmn
  obtain ⟨h_arg_8965, ζ, hζ, h_loc_19040⟩ := h_le_340 Θ B x w sc h η β m r σ₀ g (2 ^ eq₂) (2 ^ e₃) k₀ D R o ν e U δ δ₁
    (sc.T ^ (1 / 1000 : ℝ)) h_arg_11968 em h_loc_2888 h_loc_10703 h_ne_zero_1056 h_le_1699 hlt_103 hSt.error_le_inv_two_pow hr1 hlo_138 h_mem_156 hk₀ hmn h_arg_13175 hq' h_mem_1130 h_loc_3603
    maximal_valuation_difference h_arg_12174 eva_108 hrn rfl padic_field_derivation h_arg_404 zero_dependent_over_transport h_loc_20641 δ0 dedekind_valuation_condition_1 matrix_inv_and_det_derivative_formulas h_arg_11684 matrix_regularity_of_small_parameter h_arg_11577 e0 e1 h_arg_1682 hUp
  have h_loc_15806 : (1 : ℝ) ≤ N'' := by
    have h1 : (0 : ℝ) ≤ Θ ^ C := Real.rpow_nonneg (by linarith) _
    exact (one_le_pow₀ (by linarith)).trans h_loc_21775
  have hN1 : 1 ≤ N'' := by exact_mod_cast h_loc_15806
  have hsN : 1 ≤ Real.sqrt N'' := Real.one_le_sqrt.mpr h_loc_15806
  have h_loc_24654 : Real.sqrt ((r + 1) * ((Fintype.card ((σ₀ × Fin N'') × Fin (r + 1)) : ℕ) : ℝ)) =
      Real.sqrt N'' * Real.sqrt a := by
    rw [hcard, ← Real.sqrt_mul (Nat.cast_nonneg _)]
    congr 1
    rw [ha]
    ring
  have h_loc_4634 : SeparatedScaleBounds (h * sc.T ^ 2) sc.T (1 / sc.T) := by
    have matrix_submodule_eq : sc.T ^ 6 ≤ h := h_loc_7910 6 (by omega)
    have continuous_matrix_eq_2 : (100 : ℝ) ^ 5 ≤ sc.T :=
      (pow_le_pow_left₀ (by norm_num) hΘ 5).trans (h_le_419 5 (by omega))
    have h_le_629 : sc.T ≤ sc.T ^ 2 := le_self_pow₀ pol_110 (by norm_num)
    have h_le_4642 : sc.T ^ 2 ≤ h * sc.T ^ 2 := le_mul_of_one_le_left (pow_nonneg h_loc_18580.le 2) h_le_3732
    refine ⟨by linarith, by norm_num at continuous_matrix_eq_2 ⊢; linarith, by linarith, ?_, le_refl _, ?_, ⟨sc.ω, ?_⟩⟩
    · have differential_control_of_integrality : sc.T ^ 8 = sc.T ^ 6 * sc.T ^ 2 := by ring
      rw [differential_control_of_integrality]
      exact mul_le_mul_of_nonneg_right matrix_submodule_eq (by positivity)
    · rw [div_le_one h_loc_18580]
      exact pol_110
    · have e1 : h * sc.T ^ 2 ≤ (h * sc.T) ^ 2 := by
        calc h * sc.T ^ 2 ≤ h * (h * sc.T ^ 2) :=
              le_mul_of_one_le_left (mul_nonneg h_le_1161.le (pow_nonneg h_loc_18580.le 2)) h_le_3732
          _ = (h * sc.T) ^ 2 := by ring
      calc (h * sc.T ^ 2) ^ 140 ≤ ((h * sc.T) ^ 2) ^ 140 :=
            pow_le_pow_left₀ (mul_nonneg h_le_1161.le (pow_nonneg h_loc_18580.le 2)) e1 _
        _ = (h * sc.T) ^ 280 := by rw [← pow_mul]
        _ ≤ (h * sc.T) ^ cc := pow_le_pow_right₀ h_loc_7722 (by omega)
        _ ≤ sc.ω.Λ := hS.bound_trans_eq
  have h_le_953 : 10 * R + Θ ^ C₇ ≤ sc.T := by
    set k := ⌈C₇⌉₊ with hk
    have val_151 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (by
      rw [hk]
      exact (Nat.ceil_pos.mpr (by linarith)).ne')
    have p1 : Θ ^ C₇ ≤ Θ ^ (k + 1) := by
      calc Θ ^ C₇ ≤ Θ ^ ((k + 1 : ℕ) : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le h_le_5806 (by push_cast; linarith [Nat.le_ceil C₇])
        _ = Θ ^ (k + 1) := Real.rpow_natCast _ _
    have p2 : Θ ^ 2 ≤ Θ ^ (k + 1) := pow_le_pow_right₀ h_le_5806 (by omega)
    have projection_eq_of_bracket_eq_zero : Θ ^ (k + 2) = Θ * Θ ^ (k + 1) := by ring
    have transpose_mul_form_eq_form_mul : Θ ^ (k + 2) ≤ sc.T := h_le_419 _ (by omega)
    have closed_pair_orbit_bound : 0 ≤ Θ ^ (k + 1) := by positivity
    have mul_vec_mem : 100 * Θ ≤ Θ ^ 2 := by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right hΘ (by linarith)
    have meromorphic_data : 2 * Θ ^ (k + 1) ≤ Θ * Θ ^ (k + 1) := mul_le_mul_of_nonneg_right (by linarith) closed_pair_orbit_bound
    linarith
  have h_mem_710 : (10 * R + Θ ^ C₇) ^ 2 ≤ N'' := by
    have h1 : Θ ^ C₇ ≤ Θ ^ C := Real.rpow_le_rpow_of_exponent_le h_le_5806 (by linarith)
    have h2 : 0 ≤ 10 * R + Θ ^ C₇ := by
      have := Real.rpow_nonneg (show (0 : ℝ) ≤ Θ by linarith) C₇
      linarith
    exact (pow_le_pow_left₀ h2 (by linarith) 2).trans h_loc_21775
  have h_loc_24722 : (N'' : ℝ) * (10 * (D + sc.T ^ h_loc_2858)) ≤ h * sc.T ^ 2 / 10 ^ 9 := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)) h_loc_9999
    have := pow_le_pow_right₀ pol_110 h_le_4226
    linarith
  have h_le_889 : 0 ≤ sc.T ^ (-(9 / 10 : ℝ)) := Real.rpow_nonneg h_loc_18580.le _
  have h_loc_18971 : sc.T ^ (-(9 / 10 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos pol_110 (by norm_num)
  have h_le_1058 : o ≤ 1 := h_loc_20641.trans (Real.rpow_le_one_of_one_le_of_nonpos pol_110 (by norm_num))
  have h_le_3763 : 1 ≤ C₇ * Real.sqrt ((r + 1) * (Fintype.card (σ₀ × Fin (r + 1)) : ℝ)) +
      (10 * o + sc.T ^ (-(9 / 10 : ℝ))) := by
    have : C₇ * Real.sqrt a ≥ 1 := one_le_mul_of_one_le_of_one_le h_arg_13240 hsa
    rw [ha, hK] at this
    linarith
  have h_le_5379 : 0 ≤ 10 * δ + prime_power_residue_family_condition.neg_mul_error_bound sc 9 := by linarith
  have h_le_7707 : 0 ≤ C₇ * δ₁ + C₇ * em + prime_power_residue_family_condition.neg_mul_error_bound sc 9 := by
    have := mul_nonneg (by linarith : (0 : ℝ) ≤ C₇) h_arg_11684
    have := mul_nonneg (by linarith : (0 : ℝ) ≤ C₇) matrix_regularity_of_small_parameter
    linarith
  obtain ⟨I', hI'⟩ := RootScaleBounds.weighted_product_bound_2 h_loc_4634 N'' hN1 h_le_953 h_arg_5542 h_loc_24722 h_mem_710 h_le_3763 h_le_5379 h_le_7707 h_arg_8965
  have hW : 10 * (∑ α : σ₀ × Fin (r + 1), RootEnumerationCertificate.wt (root_certificate_sub_const (root_enumeration_certificate_of_multiplicities r (g α.1) α.2) (1 / 2)) η m 0 (integer_scale η)) =
      ∑ α : σ₀ × Fin (r + 1), RootEnumerationCertificate.wt (root_enumeration r (g α.1) α.2) η r 0 ⌈Real.log 1.9 / η⌉ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    exact half_certificate_weight hlt_103 hr1 hrm (fun k => hlo_138.1 α.1 k) (residue_family_support hlt_103 hlo_138 α.1)
      (Nat.lt_succ_iff.mp α.2.isLt)
  have hsum : (∑ α : (σ₀ × Fin N'') × Fin (r + 1), RootEnumerationCertificate.wt (root_enumeration r (g α.1.1) α.2) η r 0 ⌈Real.log 1.9 / η⌉) =
      N'' * ∑ α : σ₀ × Fin (r + 1), RootEnumerationCertificate.wt (root_enumeration r (g α.1) α.2) η r 0 ⌈Real.log 1.9 / η⌉ :=
    sum_repeated_coordinates (fun α => RootEnumerationCertificate.wt (root_enumeration r (g α.1) α.2) η r 0 ⌈Real.log 1.9 / η⌉) N''
  set Wo := ∑ α : σ₀ × Fin (r + 1), RootEnumerationCertificate.wt (root_certificate_sub_const (root_enumeration_certificate_of_multiplicities r (g α.1) α.2) (1 / 2)) η m 0 (integer_scale η) with h_loc_22970
  have h_le_2791 : sc.T ^ 5 * Real.log (h * sc.T ^ 2) ≤ 2 * h := by
    have e1 : h * sc.T ^ 2 = (h * sc.T) * sc.T := by ring
    have e2 : Real.log (h * sc.T ^ 2) = Real.log (h * sc.T) + Real.log sc.T := by
      rw [e1, Real.log_mul (by positivity) (by positivity)]
    have spe_100 : Real.log sc.T ≤ sc.T := by
      have := Real.log_le_sub_one_of_pos h_loc_18580
      linarith
    have finite_prime_condition_of_max_valuation_diff : Real.log (h * sc.T ^ 2) ≤ 2 * sc.T := by
      rw [e2]
      linarith [hSt.hT]
    have integral_polynomial_hypothesis_of_aux_conditions : sc.T ^ 6 ≤ h := h_loc_7910 6 (by omega)
    calc sc.T ^ 5 * Real.log (h * sc.T ^ 2) ≤ sc.T ^ 5 * (2 * sc.T) :=
          mul_le_mul_of_nonneg_left finite_prime_condition_of_max_valuation_diff (by positivity)
      _ = 2 * sc.T ^ 6 := by ring
      _ ≤ 2 * h := by linarith
  have hD' : (N'' : ℝ) * (10 * (D + sc.T ^ h_loc_2858)) + sc.T ^ 5 * Real.log (h * sc.T ^ 2) ≤
      h * (∑ α : (σ₀ × Fin N'') × Fin (r + 1), RootEnumerationCertificate.wt (root_enumeration r (g α.1.1) α.2) η r 0
          ⌈Real.log 1.9 / η⌉) * (eq₂ * Real.log 2) +
        C * h * Fintype.card ((σ₀ × Fin N'') × Fin (r + 1)) * (X + 1) := by
    rw [hsum, hcard, ← hW]
    exact weighted_linear_error_bound h_loc_15806 hK1 h_le_1161.le first_variable_not_mem_ideal h_arg_13240 h_loc_12429 h_loc_9617 (h_loc_7910 h_loc_2858 (by omega)) h_le_2791
  have h_loc_7742 : 10 * Real.sqrt N'' * (C₇ * Real.sqrt ((r + 1) * (Fintype.card (σ₀ × Fin (r + 1)) : ℝ)) +
      (10 * o + sc.T ^ (-(9 / 10 : ℝ))) + 1) * Real.log sc.T ≤
      C * Real.sqrt ((r + 1) * Fintype.card ((σ₀ × Fin N'') × Fin (r + 1))) * Real.log sc.T := by
    rw [h_loc_24654]
    have e0 : Real.sqrt ((r + 1) * (Fintype.card (σ₀ × Fin (r + 1)) : ℝ)) = Real.sqrt a := by rw [ha, hK]
    rw [e0]
    have inner : C₇ * Real.sqrt a + (10 * o + sc.T ^ (-(9 / 10 : ℝ))) + 1 ≤ C₇ * Real.sqrt a + 20 * Real.sqrt a := by
      linarith
    have h_le_7155 : 0 ≤ Real.sqrt N'' := Real.sqrt_nonneg _
    calc 10 * Real.sqrt N'' * (C₇ * Real.sqrt a + (10 * o + sc.T ^ (-(9 / 10 : ℝ))) + 1) * Real.log sc.T
        ≤ 10 * Real.sqrt N'' * (C₇ * Real.sqrt a + 20 * Real.sqrt a) * Real.log sc.T := by
          apply mul_le_mul_of_nonneg_right _ h_loc_3903
          exact mul_le_mul_of_nonneg_left inner (by linarith)
      _ = (10 * C₇ + 200) * (Real.sqrt N'' * Real.sqrt a) * Real.log sc.T := by ring
      _ ≤ C * (Real.sqrt N'' * Real.sqrt a) * Real.log sc.T :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h_loc_12429 (by positivity)) h_loc_3903
  have h_loc_19803 : Real.sqrt N'' * (10 * o + sc.T ^ (-(9 / 10 : ℝ))) + 1 / sc.T ≤
      10 * Real.sqrt N'' * (o + sc.T ^ (-(9 / 10 : ℝ))) := by
    have shifted_commutator_sandwich_eq_zero : sc.T ^ (-1 : ℝ) ≤ sc.T ^ (-(9 / 10 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
    have mul_106 : 1 / sc.T = sc.T ^ (-1 : ℝ) := by rw [Real.rpow_neg_one, one_div]
    have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : sc.T ^ (-(9 / 10 : ℝ)) ≤ Real.sqrt N'' * sc.T ^ (-(9 / 10 : ℝ)) := le_mul_of_one_le_left h_le_889 hsN
    have e1 : Real.sqrt N'' * (10 * o + sc.T ^ (-(9 / 10 : ℝ))) =
        10 * (Real.sqrt N'' * o) + Real.sqrt N'' * sc.T ^ (-(9 / 10 : ℝ)) := by ring
    have e2 : 10 * Real.sqrt N'' * (o + sc.T ^ (-(9 / 10 : ℝ))) =
        10 * (Real.sqrt N'' * o) + 10 * (Real.sqrt N'' * sc.T ^ (-(9 / 10 : ℝ))) := by ring
    rw [e1, e2, mul_106]
    linarith
  have h_le_616 : Real.sqrt N'' * (C₇ * Real.sqrt ((r + 1) * (Fintype.card (σ₀ × Fin (r + 1)) : ℝ))) ≤
      C * Real.sqrt ((r + 1) * Fintype.card ((σ₀ × Fin N'') × Fin (r + 1))) := by
    rw [h_loc_24654]
    have e0 : Real.sqrt ((r + 1) * (Fintype.card (σ₀ × Fin (r + 1)) : ℝ)) = Real.sqrt a := by rw [ha, hK]
    rw [e0]
    have h0 : 0 ≤ Real.sqrt N'' * Real.sqrt a := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have h1 := mul_le_mul_of_nonneg_right (show C₇ ≤ C by linarith) h0
    linarith
  have hUt : U - C * r - cc * Real.log sc.T ≤ U - C₇ * r - h_loc_2858 * Real.log sc.T := by
    have h1 : C₇ * r ≤ C * r :=
      mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
    have h2 : (h_loc_2858 : ℝ) * Real.log sc.T ≤ cc * Real.log sc.T :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast h_le_4226) h_loc_3903
    linarith
  have h_le_403 : C₇ * δ₁ + C₇ * em + prime_power_residue_family_condition.neg_mul_error_bound sc 9 ≤ C * δ₁ + C * em + prime_power_residue_family_condition.neg_mul_error_bound sc 9 := by
    have h1 : C₇ * δ₁ ≤ C * δ₁ := mul_le_mul_of_nonneg_right (by linarith) h_arg_11684
    have h2 : C₇ * em ≤ C * em := mul_le_mul_of_nonneg_right (by linarith) matrix_regularity_of_small_parameter
    linarith
  have h_loc_718 : (N'' : ℝ) * (10 * em) ≤ 10 * N'' * em := le_of_eq (by ring)
  obtain ⟨I'', h_ne_zero_1233⟩ := root_scale_bounds_estimate I' hD' h_loc_7742 h_loc_19803 h_le_616 hUt (le_refl _) h_le_403 (le_refl _) h_loc_718
  refine ⟨I'', fun α => ζ (α.1.1, α.2), fun α => hζ _, ?_⟩
  rw [h_ne_zero_1233]
  have h_ne_zero_207 : 0 ≤ (10 * e + prime_power_residue_family_condition.neg_mul_error_bound sc 9) * Real.sqrt (Fintype.card (σ₀ × Fin (r + 1))) :=
    mul_nonneg (by linarith) (Real.sqrt_nonneg _)
  have hfin := hI' ζ _ h_ne_zero_207 h_loc_19040
  convert hfin using 1
  rw [hcard, Real.sqrt_mul (Nat.cast_nonneg _), hK]
  ring

end ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.LogarithmicWeights
