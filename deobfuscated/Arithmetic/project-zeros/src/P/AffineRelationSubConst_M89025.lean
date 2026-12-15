module
public import P.ExistsNonnegUniformBound_M14122

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.FiniteEntropy_1.ModularMeasureBounds_1
open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.matrix_sequence_bound_1 ExtendedRiemannHypothesis_1.FiniteEntropy_1

theorem affine_relation_sub_const (f : ℤ → ℕ) (k' m : ℕ) (k₀ k₁ : ℤ) (hm : ∀ k, f k ≤ m)
    (hs : ∀ k, f k ≠ 0 → k₀ ≤ k ∧ k < k₁) : (RootEnumerationCertificate.exists_refined_invariant_approximation fun k => f k - k').AffineRelationSystem m k₀ k₁ := by
  refine ⟨fun k a b hab => ?_, fun j k => ?_, fun j k hj => ?_, fun j k hj => ?_⟩
  · simp only [RootEnumerationCertificate.exists_refined_invariant_approximation]
    split_ifs <;> (simp; try omega)
  · simp only [RootEnumerationCertificate.exists_refined_invariant_approximation]
    split_ifs <;> simp
  · have := hm k
    simp only [RootEnumerationCertificate.exists_refined_invariant_approximation]
    split_ifs with h1
    · omega
    · rfl
  · apply hs k
    intro h0
    apply hj
    simp [RootEnumerationCertificate.exists_refined_invariant_approximation, h0]

theorem index_bounds_of_approx_ne_zero {η : ℝ} (hη : 0 < η) {Λ : Type} {f : Λ → ℤ → ℕ} (hW : NumberFieldApproximationData η f) (t : Λ)
    (k : ℤ) (hk : f t k ≠ 0) : 0 ≤ k ∧ k < integer_scale η := by
  obtain ⟨h0, h1⟩ := hW t k hk
  refine ⟨h0, ?_⟩
  have h2 : ((k : ℝ) + 1) * η ≤ Real.log 1.8 := by
    rw [← Real.exp_le_exp, Real.exp_log (by norm_num)]
    exact h1
  have h3 : (k : ℝ) + 1 ≤ Real.log 1.8 / η := by
    rw [le_div_iff₀ hη]
    exact h2
  have h4 : ((k + 1 : ℤ) : ℝ) ≤ ((⌈Real.log 1.8 / η⌉ : ℤ) : ℝ) := by
    push_cast
    exact h3.trans (Int.le_ceil _)
  have h5 := Int.cast_le.mp h4
  show k < ⌈Real.log 1.8 / η⌉
  omega

theorem lo_le_y (sc : RationalUltrascale) : sc.lo ≤ sc.Y := by
  have eva_108 : sc.ω.S.Nonempty := by
    by_contra hS
    rw [Finset.not_nonempty_iff_eq_empty] at hS
    have h1 := sc.ω.sum_fiber_eq_sum_sigma
    rw [hS, Finset.sum_empty] at h1
    exact zero_ne_one h1
  obtain ⟨P, hP⟩ := eva_108
  exact (sc.exists_computable_growth_exponent P hP).1.trans (sc.exists_computable_growth_exponent P hP).2

theorem log_le_two_mul_sqrt_1 {x : ℝ} (hx : 0 < x) : Real.log x ≤ 2 * Real.sqrt x := by
  have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hx)
  have h2 : Real.log x = 2 * Real.log (Real.sqrt x) := by
    rw [Real.log_sqrt hx.le]
    ring
  linarith

theorem mul_log_le_sq {x b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (hx1 : 1 ≤ x) (hx2 : 2 + c ≤ x)
    (hx3 : 16 * (b + 2) ^ 2 ≤ x) : (x + 2 + c) * (b + 2) * Real.log x ≤ x ^ 2 := by
  have hx0 : 0 < x := by linarith
  have hl := log_le_two_mul_sqrt_1 hx0
  have hlo_200 : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hs : 4 * (b + 2) ≤ Real.sqrt x := by
    have h1 : (4 * (b + 2)) ^ 2 ≤ x := by nlinarith
    have h2 := Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_sq (by positivity)] at h2
  have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx0.le
  calc (x + 2 + c) * (b + 2) * Real.log x ≤ (2 * x) * (b + 2) * (2 * Real.sqrt x) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) (by linarith)) hl hlo_200 (by positivity)
    _ = x * (4 * (b + 2)) * Real.sqrt x := by ring
    _ ≤ x * Real.sqrt x * Real.sqrt x := by
        apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
        exact mul_le_mul_of_nonneg_left hs hx0.le
    _ = x ^ 2 := by rw [mul_assoc, hsq]; ring

theorem eventually_scale_bounds_4 {x T : ℝ} (hx : 100 ≤ x) (hT : x ^ 6000 ≤ T) :
    x ^ 3 ≤ T ^ (1 / 1000 : ℝ) / 2 ∧ Real.log 2 + 10 * Real.log T ≤ T ^ (1 / 1000 : ℝ) / 2 ∧
      T ^ (1 / 1000 : ℝ) ≤ T / 4 := by
  have hx0 : 0 < x := by linarith
  have h_mem_894 : 0 < T := lt_of_lt_of_le (by positivity) hT
  have hu0 : 0 ≤ T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg h_mem_894.le _
  have h_loc_23 : T = (T ^ (1 / 1000 : ℝ)) ^ 1000 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h_mem_894.le]
    norm_num
  set u := T ^ (1 / 1000 : ℝ) with hu
  have h_le_2389 : x ^ 6 ≤ u := by
    have h1 : (x ^ 6) ^ 1000 ≤ u ^ 1000 := by
      rw [← pow_mul, ← h_loc_23]
      exact hT
    exact (pow_le_pow_iff_left₀ (by positivity) hu0 (by norm_num)).mp h1
  have hx3 : (10 : ℝ) ^ 6 ≤ x ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num) hx 3
    norm_num at this ⊢
    linarith
  have h_loc_19193 : x ^ 6 = x ^ 3 * x ^ 3 := by ring
  have shifted_commutator_sandwich_eq_zero : x ^ 3 ≤ u / 2 := by nlinarith
  have h_lt_332 : 4 ≤ u := by nlinarith
  refine ⟨shifted_commutator_sandwich_eq_zero, ?_, ?_⟩
  · have wed_100 : x ^ 3 ≤ Real.sqrt u := by
      have h0 : (x ^ 3) ^ 2 ≤ u := by nlinarith
      have h1 := Real.sqrt_le_sqrt h0
      rwa [Real.sqrt_sq (by positivity)] at h1
    have hlu := log_le_two_mul_sqrt_1 (by linarith : (0 : ℝ) < u)
    have h_loc_4601 : Real.log T = 1000 * Real.log u := by
      conv_lhs => rw [h_loc_23]
      rw [Real.log_pow]
      norm_num
    have hsq : Real.sqrt u * Real.sqrt u = u := Real.mul_self_sqrt hu0
    have exc_100 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    rw [h_loc_4601]
    nlinarith
  · have h1 : u ^ 2 ≤ u ^ 1000 := pow_le_pow_right₀ (by linarith) (by norm_num)
    rw [← h_loc_23] at h1
    nlinarith

theorem log_five_le_two : Real.log 5 ≤ 2 := by
  have h_loc_21054 : (5 : ℝ) ≤ Real.exp 2 := by
    have h1 := Real.exp_one_gt_d9
    have e : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    rw [e]
    nlinarith
  calc Real.log 5 ≤ Real.log (Real.exp 2) := Real.log_le_log (by norm_num) h_loc_21054
    _ = 2 := Real.log_exp 2

theorem bounded_concatenate_intervals {P : RootEnumerationCertificate} {m : ℕ} {k₀ k₁ : ℤ} (hP : P.AffineRelationSystem m k₀ k₁) (h η : ℝ) :
    nonnegative_function_family_bound m (P.concatenate_intervals h η) := by
  obtain ⟨hA, h1, hz, -⟩ := hP
  refine ⟨fun j => ?_, ⟨1, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · unfold RootEnumerationCertificate.concatenate_intervals
    refine Measurable.ite measurableSet_Ioi ?_ measurable_const
    have hc : Measurable fun μ : ℝ => ⌈Real.log (μ / h) / η⌉ :=
      Int.measurable_ceil.comp ((Real.measurable_log.comp (measurable_id.div_const h)).div_const η)
    exact (Measurable.of_discrete (f := fun k : ℤ => P j (k - 1))).comp hc
  · unfold RootEnumerationCertificate.concatenate_intervals
    split_ifs
    · exact h1 _ _
    · exact zero_le_one
  · unfold RootEnumerationCertificate.concatenate_intervals
    split_ifs
    · exact hA _ (Nat.le_succ j)
    · exact le_rfl
  · funext μ
    unfold RootEnumerationCertificate.concatenate_intervals
    split_ifs
    · exact hz _ _ hj
    · rfl

def finite_set_measure_condition : Prop := ∃ c₀ : ℕ, ∀ c₄ : ℕ, c₀ ≤ c₄ → ∀ (A a₄ : ℝ) (ce cS differential_coefficient_eval : ℕ), c₄ ≤ ce →
    c₄ * (⌈A⌉₊ + ⌈a₄⌉₊ + ce + cS + 1) ≤ differential_coefficient_eval → ∀ B : ℝ, ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
    ∀ η : ℝ, 0 < η → η ≤ 1 / 100 → ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ x ^ (0.95 : ℝ) →
    ∀ (w : FlatUltrafilterModel) (sc sc' : RationalUltrascale) (h : ℝ) (k₀ : ℤ), ResidueDerivationData differential_coefficient_eval B x sc h → 0 ≤ k₀ → |(k₀ : ℝ) * η| ≤ 1 →
      sc'.n = n → sc'.T = sc.T → sc'.Y = sc.Y → sc'.e = (sc.T ^ ce)⁻¹ → prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc' →
      UltrascalePowerBounds ce c₄ B x sc' (h * Real.exp (-(k₀ * η))) → ultrascale_measure_condition w sc' (h * Real.exp (-(k₀ * η))) η cS →
    ∀ (q : ℕ) [NeZero q], x ^ 2 ≤ Real.log q → Real.log q ≤ x ^ 3 →
    ∀ (r N M' : ℕ) (g : Fin N → ℤ → ℕ) (e₀ adjoin_complex_parameters cF : ℕ) (E ρ o ε D R : ℝ), 1 ≤ r → r ≤ n → 1 ≤ N → 1 ≤ M' → (e₀ : ℝ) ≤ x ^ 2 →
      ((N * M' : ℕ) : ℝ) ≤ x ^ a₄ → NumberFieldApproximationData η g → (∀ t k, g t k ≤ r) →
      (r + 1) * Real.log 5 + ((cF + cS : ℕ) : ℝ) * Real.log sc.T ≤ ((e₀ : ℝ) - 1) * Real.log 2 →
      (q : ℝ) * sc.T ^ 10 ≤ 2 ^ adjoin_complex_parameters → (2 : ℝ) ^ adjoin_complex_parameters ≤ 2 * q * sc.T ^ 10 →
      0 ≤ E → E ≤ x ^ 6 → 0 ≤ ρ → ρ ≤ x ^ a₄ → 0 ≤ o → o ≤ sc.T ^ (-(1 / 2 : ℝ)) → 0 ≤ ε →
      ε ≤ x ^ (-(A + 1)) →
      weighted_count_estimate (h * Real.exp (-(k₀ * η))) η r (fun α : Fin N × Fin M' => g α.1) (level_sequence e₀ adjoin_complex_parameters) E + h ≤ D →
      x ^ (3 * a₄ + 10) ≤ R →
      ultrascale_encoding w sc' (h * Real.exp (-(k₀ * η))) η r (Λ := Fin N × Fin M') (fun α => g α.1) (level_sequence e₀ adjoin_complex_parameters) E ρ o ε →
        (Real.log q ≤ sc'.T ^ (1 / 1000 : ℝ)) ∧
      (∀ α : Fin N × Fin n × Fin M', nonnegative_function_family_bound n ((RootEnumerationCertificate.exists_refined_invariant_approximation fun k => g α.1 (k + k₀) - α.2.1).concatenate_intervals h η)) ∧
      (∀ α : Fin N × Fin n × Fin M', ∃ Q : ℕ, ∃ _ : NeZero Q, (q : ℝ) * sc'.T ^ 10 ≤ Q ∧
        Real.log Q ≤ sc'.T ^ (1 / 1000 : ℝ) ∧
        Nonempty (w.InvariantPairApproximation sc' Q ((RootEnumerationCertificate.exists_refined_invariant_approximation fun k => g α.1 k - α.2.1).concatenate_intervals (h * Real.exp (-(k₀ * η))) η))) ∧
      (∀ α : Fin N × Fin n × Fin M', r ≤ (α.2.1 : ℕ) →
        ∃ ζ : ResidueCellEstimate w sc' q ((RootEnumerationCertificate.exists_refined_invariant_approximation fun k => g α.1 k - α.2.1).concatenate_intervals (h * Real.exp (-(k₀ * η))) η),
          prime_power_residue_family_condition.ResidueMomentBounds ζ)

theorem logarithmic_growth_condition_holds : finite_set_measure_condition := by
  refine ⟨6000, fun c₄ hc₄ A a₄ ce cS differential_coefficient_eval hce h_loc_16318 B => ?_⟩
  refine ⟨max (max 100 (2 + (cS : ℝ))) (16 * (max B 0 + 2) ^ 2), ?_⟩
  intro x hx η hη complex_coordinates n hn hnx w sc sc' h k₀ h_loc_24702 hk₀ h_arg_4797 hn' hT' hY' lie_bracket_eq_zero_of_ne h_loc_22471 hSE hSup q _ tangent_size_one_of_height_axioms rat_norm_inv_two_le_one
    r N M' g e₀ adjoin_complex_parameters cF E ρ o ε D R hr1 hr hN hM' he₀ hNM h_loc_17340 hg exh_100 h_arg_3230 h_arg_9074 h_loc_1940 number_field_polynomial_4 h_lt_505 h_le_5827 h_le_1001 h_le_1058 hε0 congruent_one_pow
    hD hR st
  have h_loc_2944 : (100 : ℝ) ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hxc : 2 + (cS : ℝ) ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hxb : 16 * (max B 0 + 2) ^ 2 ≤ x := le_trans (le_max_right _ _) hx
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hx0 : (0 : ℝ) < x := by linarith
  have h_le_5003 : 6000 ≤ differential_coefficient_eval := by
    have : c₄ ≤ c₄ * (⌈A⌉₊ + ⌈a₄⌉₊ + ce + cS + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    omega
  have matrix_submodule_eq : x ^ 6000 ≤ sc.T := (pow_le_pow_right₀ hx1 h_le_5003).trans h_loc_24702.hundred_le_thirtieth_power
  obtain ⟨shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩ := eventually_scale_bounds_4 h_loc_2944 matrix_submodule_eq
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_thirtieth_power]
  have h_loc_18580 : 0 < sc.T := by linarith
  have h_le_5037 : 0 ≤ Real.log sc.T := Real.log_nonneg pol_110
  have hu0 : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg h_loc_18580.le _
  have tan_101 : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  have hTY : sc.T ≤ sc.Y := by
    have h_le_3732 : (1 : ℝ) ≤ h := (one_le_pow₀ pol_110).trans h_loc_24702.scale_pow_le_2
    have h_loc_16353 : sc.T ≤ h * sc.T := le_mul_of_one_le_left h_loc_18580.le h_le_3732
    have h_loc_7722 : (1 : ℝ) ≤ h * sc.T := pol_110.trans h_loc_16353
    calc sc.T ≤ h * sc.T := h_loc_16353
      _ ≤ (h * sc.T) ^ differential_coefficient_eval := le_self_pow₀ h_loc_7722 (by omega)
      _ ≤ sc.lo := h_loc_24702.lower_scale_ge
      _ ≤ sc.Y := lo_le_y sc
  have h_le_8421 : Real.log sc.T ≤ Real.log sc.Y := Real.log_le_log h_loc_18580 hTY
  have h_le_7183 : 0 ≤ Real.log x := Real.log_nonneg hx1
  have h_le_7757 : 1 ≤ Real.log x := by
    have he : Real.exp 1 ≤ x := by linarith [Real.exp_one_lt_d9]
    have := Real.log_le_log (Real.exp_pos 1) he
    rwa [Real.log_exp] at this
  have h_loc_19980 : 0 ≤ max B 0 := le_max_right _ _
  have h_le_6092 : Real.log sc.Y ≤ max B 0 * Real.log x :=
    h_loc_24702.log_scale_le_3.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) h_le_7183)
  have h_le_6189 : 0 ≤ Real.log sc.Y := h_le_5037.trans h_le_8421
  have h_loc_18170 : (n : ℝ) ≤ x := by
    have h1 : x ^ (0.95 : ℝ) ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
    rw [Real.rpow_one] at h1
    exact hnx.trans h1
  have hrx : (r : ℝ) ≤ x := (Nat.cast_le.mpr hr).trans h_loc_18170
  have hP := mul_log_le_sq h_loc_19980 (Nat.cast_nonneg cS) hx1 hxc hxb
  have h_loc_6340 : (cS : ℝ) * Real.log sc.T ≤ cS * (max B 0 * Real.log x) :=
    mul_le_mul_of_nonneg_left (h_le_8421.trans h_le_6092) (Nat.cast_nonneg _)
  have h_loc_12207 : 0 ≤ max B 0 * Real.log x := mul_nonneg h_loc_19980 h_le_7183
  have h_mem_1470 : ((n : ℝ) + 2) * Real.log sc.Y + cS * Real.log sc.T ≤ x ^ 2 := by
    have h1 : ((n : ℝ) + 2) * Real.log sc.Y ≤ (x + 2) * (max B 0 * Real.log x) :=
      mul_le_mul (by linarith) h_le_6092 h_le_6189 (by linarith)
    have e : (x + 2 + cS) * (max B 0 + 2) * Real.log x =
        (x + 2) * (max B 0 * Real.log x) + cS * (max B 0 * Real.log x) + 2 * ((x + 2 + cS) * Real.log x) := by ring
    have h2 : 0 ≤ (x + 2 + cS) * Real.log x := mul_nonneg (by linarith) h_le_7183
    linarith
  have h5 := log_five_le_two
  have polynomial_differential_identity_impossible : (r : ℝ) * Real.log 5 + cS * Real.log sc.T ≤ x ^ 2 := by
    have h1 : (r : ℝ) * Real.log 5 ≤ x * 2 :=
      mul_le_mul hrx h5 (Real.log_nonneg (by norm_num)) hx0.le
    have h2 : x * 2 * 1 ≤ x * 2 * Real.log x := mul_le_mul_of_nonneg_left h_le_7757 (by linarith)
    have e : (x + 2 + cS) * (max B 0 + 2) * Real.log x =
        (x + 2) * (max B 0 * Real.log x) + cS * (max B 0 * Real.log x) + x * 2 * Real.log x +
          2 * ((2 + cS) * Real.log x) := by ring
    have h3 : 0 ≤ (x + 2) * (max B 0 * Real.log x) := mul_nonneg (by linarith) h_loc_12207
    have h4 : 0 ≤ (2 + cS) * Real.log x := mul_nonneg (by linarith) h_le_7183
    linarith
  have hrn : r ≤ sc'.n := hn' ▸ hr
  have h_loc_15068 := hSup r hrn (((n : ℝ) + 2) * Real.log sc.Y + cS * Real.log sc.T) (sc.T / 4)
    (by rw [hn', hY', hT']) (by rw [hT'])
  have h_loc_852 : ∀ α : Fin N × Fin n × Fin M',
      (RootEnumerationCertificate.exists_refined_invariant_approximation fun k => g α.1 k - α.2.1).AffineRelationSystem r 0 (integer_scale η) := fun α =>
    affine_relation_sub_const (g α.1) α.2.1 r 0 (integer_scale η) (hg α.1) (index_bounds_of_approx_ne_zero hη h_loc_17340 α.1)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hT']
    linarith
  · intro α
    have h_loc_3521 : (RootEnumerationCertificate.exists_refined_invariant_approximation fun k => g α.1 (k + k₀) - α.2.1).AffineRelationSystem n (-k₀) (integer_scale η - k₀) :=
      affine_relation_sub_const (fun k => g α.1 (k + k₀)) α.2.1 n (-k₀) (integer_scale η - k₀)
        (fun k => (hg α.1 _).trans hr) (fun k hk => by
          have := index_bounds_of_approx_ne_zero hη h_loc_17340 α.1 (k + k₀) hk
          omega)
    exact bounded_concatenate_intervals h_loc_3521 h η
  · intro α
    have hQ : NeZero (2 ^ adjoin_complex_parameters) := ⟨pow_ne_zero _ two_ne_zero⟩
    have one_sub_commutes_ad : ((2 ^ adjoin_complex_parameters : ℕ) : ℝ) = (2 : ℝ) ^ adjoin_complex_parameters := by push_cast; ring
    have h_ne_zero_368 : (0 : ℝ) < (2 : ℝ) ^ adjoin_complex_parameters := by positivity
    have h_ne_zero_1243 : (0 : ℝ) < sc.T ^ 10 := by positivity
    have hei_109 : Real.log q + 10 * Real.log sc.T ≤ Real.log ((2 ^ adjoin_complex_parameters : ℕ) : ℝ) := by
      rw [one_sub_commutes_ad]
      have h1 := Real.log_le_log (mul_pos tan_101 h_ne_zero_1243) h_arg_3230
      rw [Real.log_mul tan_101.ne' h_ne_zero_1243.ne', Real.log_pow sc.T 10] at h1
      push_cast at h1
      linarith
    have height_linear_forms_le : Real.log ((2 ^ adjoin_complex_parameters : ℕ) : ℝ) ≤ Real.log 2 + Real.log q + 10 * Real.log sc.T := by
      rw [one_sub_commutes_ad]
      have h1 := Real.log_le_log h_ne_zero_368 h_arg_9074
      rw [Real.log_mul (by positivity) h_ne_zero_1243.ne', Real.log_mul (by norm_num) tan_101.ne', Real.log_pow sc.T 10] at h1
      push_cast at h1
      linarith
    have h_loc_13815 : Real.log ((2 ^ adjoin_complex_parameters : ℕ) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
    refine ⟨2 ^ adjoin_complex_parameters, hQ, ?_, ?_, ?_⟩
    · rw [hT', one_sub_commutes_ad]
      exact h_arg_3230
    · rw [hT']
      exact h_loc_13815
    · refine (h_loc_15068 _ (h_loc_852 α)).1 (2 ^ adjoin_complex_parameters) ?_ ?_
      · linarith
      · exact h_loc_13815.trans ad_mul_vec_eq_inclusion_mul_ad_mul_projection
  · intro α _
    refine (h_loc_15068 _ (h_loc_852 α)).2 q ?_ ?_
    · rw [hT']
      exact polynomial_differential_identity_impossible.trans tangent_size_one_of_height_axioms
    · linarith

end ExtendedRiemannHypothesis_1.FiniteEntropy_1.ModularMeasureBounds_1
