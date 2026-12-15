module

public import P.ResidueDerivationData_M92805
public import P.LocalExponentSumSubCorrection_M52190
public import P.ModulusSplitFst_M10655
public import P.NonnegativeFamilyBoundMono_M11071
public import P.EventuallyAndOfFieldExtensions_M51302

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1

open com_125 Ari_102.PrimeLocalAnalysis

def _root_.com_125.RationalUltrascale.rescale_ultrascale_1 (sc : RationalUltrascale) : RationalUltrascale where
  ω := sc.ω
  n := sc.n
  T := sc.T
  e := sc.e
  τ := sc.τ / 2
  G := sc.G
  lo := sc.lo
  Y := sc.Y
  exists_computable_growth_exponent := sc.exists_computable_growth_exponent
  one_le_parameter := sc.one_le_parameter
  log_bound_eq := sc.log_bound_eq
  hundred_le_thirtieth_power := sc.hundred_le_thirtieth_power
  cubic_splitting_bound := sc.cubic_splitting_bound
  ramification_index_pos := sc.ramification_index_pos
  linear_count_le_log_cube := sc.linear_count_le_log_cube
  tau_pos := by have := sc.tau_pos; positivity
  tau_eq_1 := by have := sc.tau_pos; have := sc.tau_eq_1; linarith
  bound_trans_eq := sc.bound_trans_eq

def _root_.com_125.RationalUltrascale.rescaled_ultrascale_2 (sc : RationalUltrascale) : RationalUltrascale := sc.rescale_ultrascale_1.rescale_ultrascale_1

theorem RationalScaleBounds.log_terms_le_fractional_powers {c : ℕ} {B x : ℝ} {sc : RationalUltrascale} {h : ℝ} (hs : RationalScaleBounds c B x sc h) (g : FiniteSetWithZeroAndFinset)
    (hβ : g.β = h) (hK : (g.K : ℝ) ≤ sc.T) (h_loc_12435 : Real.exp (g.K * g.η) ≤ sc.T) (m : ℕ) (h1 : 1 ≤ m)
    (hm : m ≤ sc.n) : FiniteMeasureScaleBounds c (sc.truncate_ultrascale m h1 hm) g := by
  subst hβ
  exact ⟨⟨hs.linear_count_le_log_cube, hs.prime_estimate_identity⟩, hK, h_loc_12435, hs.scale_pow_le_2, hs.lower_scale_ge, hs.bound_trans_eq, hs.valuation_identity, hs.thin, hs.scale_bounds_1⟩

theorem _root_.com_125.FlatUltrafilterModel.InvariantPairApproximation.invariant_pair_rescale (w : FlatUltrafilterModel) {sc : RationalUltrascale} {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0}
    (J : w.InvariantPairApproximation sc q a) (m : ℕ) (h1 : 1 ≤ m) (hm : m < sc.n) (ha : nonnegative_function_family_bound m a) (hY : 4 ≤ sc.Y) :
    ∃ J' : w.InvariantPairApproximation (sc.truncate_ultrascale m h1 hm.le).rescaled_ultrascale_2 q a, J'.Y = J.Y := by
  have hτ := sc.tau_pos
  have h_mem_1528 : (0 : ℝ) ≤ sc.Y := by linarith
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have height_bound_scaled_monomial : 10 * sc.Y ^ sc.n ≤ sc.τ * q := J.hat
  have h_le_3943 : 4 * sc.Y ^ m ≤ sc.Y ^ sc.n := by
    obtain ⟨d, hd⟩ : ∃ d, sc.n = m + 1 + d := ⟨sc.n - m - 1, by omega⟩
    rw [hd, pow_add, pow_succ]
    have h1 : 1 ≤ sc.Y ^ d := one_le_pow₀ (by linarith)
    have h2 : 0 ≤ sc.Y ^ m := pow_nonneg h_mem_1528 m
    have h3 : 4 * sc.Y ^ m ≤ sc.Y ^ m * sc.Y := by nlinarith
    have h4 : sc.Y ^ m * sc.Y ≤ sc.Y ^ m * sc.Y * sc.Y ^ d := le_mul_of_one_le_right (mul_nonneg h2 h_mem_1528) h1
    linarith
  refine ⟨⟨⟨J.Y, J.eqv, J.mean, J.fix, fun X hX => J.approx X hX, fun X hX => ?_⟩, ha, J.le_one, J.supp, ?_,
    J.measure_eq_1⟩, rfl⟩
  · have h := J.names X hX
    refine indexed_polynomial_family_parameter_condition.hol_101.mono sc.ω h le_rfl fun P hP hQ E hE => ?_
    obtain ⟨E', hle_121, h_loc_10644⟩ := ExtendedRiemannHypothesis_1.PrimeReduction_2.exists_modular_event_approximation hX P hm.le hE
    have h_loc_19448 : (P : ℝ) ≤ sc.Y := (sc.exists_computable_growth_exponent P hP).2
    have h_mem_1963 : (((P : ℕ) ^ sc.n : ℕ) : ℝ) ≤ sc.Y ^ sc.n := by
      push_cast
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) h_loc_19448 _
    have hlo_101 : 2 * (sc.τ / 2 / 2) + 3 * (((P : ℕ) ^ sc.n : ℕ) : ℝ) / q ≤ sc.τ := by
      have h3 : 3 * (((P : ℕ) ^ sc.n : ℕ) : ℝ) / q ≤ 3 * sc.τ / 10 := by
        rw [div_le_iff₀ hq]
        nlinarith
      linarith
    have h_loc_129 : modular_event_bound sc.τ E' (exists_uniform_adjoint_residual_bound X) := hle_121.mono hlo_101
    have hd := hQ E' h_loc_129
    have hcone : w.con_100 P sc.n a E' = w.con_100 P m a E := by
      unfold FlatUltrafilterModel.con_100
      split_ifs with h7
      · rw [(Cone.filtration_sum_descends (w.sys P h7) ha hm.le h_loc_129.eventually_norm_sub_fderiv_le_second_variable).2]
        rw [show (dist_le_of_rare_residue_error (P : ℕ) m ∘ E') = E from funext h_loc_10644]
      · rfl
    rw [hcone] at hd
    exact hd
  · show 10 * sc.Y ^ m ≤ sc.τ / 2 / 2 * q
    nlinarith

theorem _root_.com_125.FlatUltrafilterModel.InvariantPairApproximation.exists_refined_invariant_approximation (w : FlatUltrafilterModel) {sc : RationalUltrascale} {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0}
    (m : ℕ) (h1 : 1 ≤ m) (hm : m ≤ sc.n) (J : w.InvariantPairApproximation (sc.truncate_ultrascale m h1 hm) q a) (ha : nonnegative_function_family_bound m a)
    (height_bound_scaled_monomial : 10 * sc.Y ^ sc.n ≤ sc.τ / 2 * q) : ∃ J' : w.InvariantPairApproximation sc.rescale_ultrascale_1 q a, J'.Y = J.Y := by
  have hτ := sc.tau_pos
  refine ⟨⟨⟨J.Y, J.eqv, J.mean, J.fix, fun X hX => J.approx X hX, fun X hX => ?_⟩,
    Cone.PrimeMeasures.nonnegative_family_bound_mono ha hm, J.le_one, J.supp, height_bound_scaled_monomial, J.measure_eq_1⟩, rfl⟩
  have h := J.names X hX
  refine indexed_polynomial_family_parameter_condition.hol_101.mono sc.ω h le_rfl fun P hP hQ E hE => ?_
  have h_loc_16118 : modular_event_bound sc.τ (fun ω => dist_le_of_rare_residue_error (P : ℕ) m (E ω)) (exists_uniform_adjoint_residual_bound X) := by
    refine ⟨weighted_witt_coordinate_set_inclusion.uniform_reduce_prime_power hm hE.eventually_norm_sub_fderiv_le_second_variable, le_trans (ResidueSums.event_functional_mono ?_) (le_trans hE.2 (by show sc.τ / 2 ≤ sc.τ; linarith))⟩
    intro ω eva_108 heq
    apply eva_108
    simp only [derivation_residue_set] at heq ⊢
    rw [heq]
    exact reduce_nat_cast_prime_power hm _
  have hd := hQ _ h_loc_16118
  have hcone : w.con_100 P sc.n a E = w.con_100 P m a (fun ω => dist_le_of_rare_residue_error (P : ℕ) m (E ω)) := by
    unfold FlatUltrafilterModel.con_100
    split_ifs with h7
    · rw [(Cone.filtration_sum_descends (w.sys P h7) ha hm hE.eventually_norm_sub_fderiv_le_second_variable).2]
      rfl
    · rfl
  show dist (w.A.map_105 P (J.Y X)) (w.con_100 P sc.n a E) ≤ sc.e
  rw [hcone]
  exact hd


theorem ResidueDerivationData.value_direct_sum_ge_log_card {c : ℕ} {B x : ℝ} {sc : RationalUltrascale} {h h' : ℝ} (hs : ResidueDerivationData (c + 1) B x sc h) (hx : 1 ≤ x)
    (h_le_3732 : h / 3 ≤ h') (h_loc_110 : h' ≤ h) (m : ℕ) (h1 : 1 ≤ m) (hm : m ≤ sc.n) :
    RationalScaleBounds c B x (sc.truncate_ultrascale m h1 hm).rescaled_ultrascale_2 h' := by
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith
  have hme_102 : sc.T ^ c ≤ sc.T ^ (c + 1) := pow_le_pow_right₀ pol_110 (Nat.le_succ c)
  have h_loc_18580 : 0 < sc.T ^ c := by positivity
  have hh : sc.T ^ (c + 1) ≤ h := hs.scale_pow_le_2
  have h_loc_1756 : (1 : ℝ) ≤ sc.T ^ (c + 1) := one_le_pow₀ pol_110
  have h_le_1161 : 0 < h := by linarith
  have h_lt_1174 : 0 < h' := by linarith
  have h_loc_16353 : (1 : ℝ) ≤ h * sc.T := one_le_mul_of_one_le_of_one_le (by linarith) pol_110
  have hmono : (h' * sc.T) ^ c ≤ (h * sc.T) ^ (c + 1) :=
    (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right h_loc_110 (by linarith)) c).trans
      (pow_le_pow_right₀ h_loc_16353 (Nat.le_succ c))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show x ^ c ≤ sc.T
    exact (pow_le_pow_right₀ hx (Nat.le_succ c)).trans hs.hundred_le_thirtieth_power
  · show m ≤ ⌈x⌉₊
    exact hm.trans hs.n_eq.le
  · show sc.e ≤ (sc.T ^ c)⁻¹
    exact hs.linear_count_le_log_cube.trans (inv_anti₀ h_loc_18580 hme_102)
  · show h'⁻¹ ≤ sc.τ / 2 / 2
    have h3 : h'⁻¹ ≤ (h / 3)⁻¹ := inv_anti₀ (by positivity) h_le_3732
    have h4 : (h / 3)⁻¹ = 3 * h⁻¹ := by field_simp
    have h5 : 0 < h⁻¹ := inv_pos.mpr h_le_1161
    have abv_100 := hs.galois_factor_ne_zero
    have h7 : 100 * h⁻¹ ≤ 100 * sc.T * h⁻¹ := by nlinarith
    linarith
  · show sc.T ^ c ≤ h'
    have h7 : sc.T ^ (c + 1) = sc.T ^ c * sc.T := pow_succ _ _
    nlinarith
  · show (h' * sc.T) ^ c ≤ sc.lo
    exact hmono.trans hs.lower_scale_ge
  · show (h' * sc.T) ^ c ≤ sc.ω.Λ
    exact hmono.trans hs.bound_trans_eq
  · exact hs.valuation_identity
  · show sc.ω.complex_realization_condition ⌊sc.lo⌋₊ (sc.T ^ c)⁻¹
    intro P hP
    obtain ⟨ha, hb⟩ := hs.thin P hP
    refine ⟨ha, hb.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))⟩
    linarith [inv_anti₀ h_loc_18580 hme_102]
  · exact hs.scale_bounds_1
  · exact hs.log_scale_le_3
  · show (h' * sc.T) ^ c ≤ sc.G
    exact hmono.trans hs.bound_eq_trans
  · show sc.G ^ c ≤ sc.ω.Λ
    have hG : (1 : ℝ) ≤ sc.G := by linarith [sc.cubic_splitting_bound]
    exact (pow_le_pow_right₀ hG (Nat.le_succ c)).trans hs.growth_pow_le_lambda


theorem ResidueDerivationData.scale_mul_inv_le_quarter {c : ℕ} {B x : ℝ} {sc : RationalUltrascale} {h h' : ℝ} (hs : ResidueDerivationData (c + 1) B x sc h)
    (h_le_3732 : h / 3 ≤ h') : sc.T * h'⁻¹ ≤ sc.τ / 2 / 2 := by
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith
  have h_loc_1756 : (1 : ℝ) ≤ sc.T ^ (c + 1) := one_le_pow₀ pol_110
  have h_le_1161 : 0 < h := by linarith [hs.scale_pow_le_2]
  have h3 : h'⁻¹ ≤ (h / 3)⁻¹ := inv_anti₀ (by positivity) h_le_3732
  have h4 : (h / 3)⁻¹ = 3 * h⁻¹ := by field_simp
  have h5 : 0 < h⁻¹ := inv_pos.mpr h_le_1161
  have abv_100 := hs.galois_factor_ne_zero
  have h_loc_9582 : sc.T * h'⁻¹ ≤ sc.T * (3 * h⁻¹) := by rw [← h4]; exact mul_le_mul_of_nonneg_left h3 (by linarith)
  nlinarith

def _root_.com_125.RationalUltrascale.residue_derivation_of_scale_bounds (sc : RationalUltrascale) (e' : ℝ) (h0 : 0 < e') (h1 : e' ≤ 1 / sc.T)
    (h2 : sc.τ ≤ (e' / sc.T) ^ 4) (h3 : (sc.G / e') ^ 20 ≤ sc.ω.Λ) : RationalUltrascale where
  ω := sc.ω
  n := sc.n
  T := sc.T
  e := e'
  τ := sc.τ
  G := sc.G
  lo := sc.lo
  Y := sc.Y
  exists_computable_growth_exponent := sc.exists_computable_growth_exponent
  one_le_parameter := sc.one_le_parameter
  log_bound_eq := sc.log_bound_eq
  hundred_le_thirtieth_power := sc.hundred_le_thirtieth_power
  cubic_splitting_bound := sc.cubic_splitting_bound
  ramification_index_pos := h0
  linear_count_le_log_cube := h1
  tau_pos := sc.tau_pos
  tau_eq_1 := h2
  bound_trans_eq := h3

theorem ResidueDerivationData.residue_derivation_of_scale_bounds {c : ℕ} {B x : ℝ} {sc : RationalUltrascale} {h : ℝ} (hs : ResidueDerivationData c B x sc h) (e' : ℝ) (h0 : 0 < e')
    (h1 : e' ≤ 1 / sc.T) (h2 : sc.τ ≤ (e' / sc.T) ^ 4) (h3 : (sc.G / e') ^ 20 ≤ sc.ω.Λ)
    (he : e' ≤ (sc.T ^ c)⁻¹) : ResidueDerivationData c B x (sc.residue_derivation_of_scale_bounds e' h0 h1 h2 h3) h :=
  ⟨hs.hundred_le_thirtieth_power, hs.n_eq, he, hs.prime_estimate_identity, hs.galois_factor_ne_zero, hs.scale_pow_le_2, hs.lower_scale_ge, hs.bound_trans_eq, hs.valuation_identity, hs.thin, hs.scale_bounds_1,
    hs.log_scale_le_3, hs.bound_eq_trans, hs.growth_pow_le_lambda⟩

end ExtendedRiemannHypothesis_1
