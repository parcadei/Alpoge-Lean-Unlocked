module
public import P.ExistsResidueBasisLifts_M87870
public import P.LargeScaleUniformEstimate_M53687
public import P.SumFiltrationIncrementsCongr_M18305
public import P.SqMulInnerProductBound_M29562
public import P.PairCoordinateInjective_M82874
public import P.ExistsFilteredSectionOfDegreeZero_M43283
public import P.ExistsUniformWeightPowerBound_M38826
public import P.SiegelUniformizationCoordinate_M48199

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.ModularBlockMeasures

open com_125 com_125.Cone Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Had_100 weighted_atlas_transform ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.BlockNormalForm

section Depth

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D) {n : ℕ}
  {E₁ E₂ : characteristic_locus → ZMod (p ^ n)}

private theorem nonnegative_family_bound_const_smul {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : nonnegative_function_family_bound n a) (t : ℝ≥0) : nonnegative_function_family_bound n (t • a) := by
  obtain ⟨hmeas, ⟨B, hB⟩, h_mem_1416, house_zero_2⟩ := ha
  refine ⟨fun m => (hmeas m).const_smul t, ⟨t * B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hB m μ) t.2
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (h_mem_1416 m μ) t.2
  · rw [Pi.smul_apply, house_zero_2 m hm, _root_.smul_zero]

private theorem inner_product_smul_self (σ : ℝ≥0) (a : ℕ → ℝ → ℝ≥0) :
    sum_100 p n (σ • a) (σ • a) = (σ : ℝ) ^ 2 * sum_100 p n a a := by
  simp only [sum_100, Finset.mul_sum, pri_101]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← integral_const_mul]
  congr 1
  funext μ
  simp only [com_125.mat_100]
  by_cases hμ : μ ∈ ima_100 p
  · simp only [Set.indicator_of_mem hμ, Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
    ring
  · simp [Set.indicator_of_notMem hμ]

private theorem prime_power_comparison_smul (σ : ℝ≥0) (a c : ℕ → ℝ → ℝ≥0) :
    prime_power_comparison p n (σ • a) (σ • c) = (σ : ℝ) ^ 2 * prime_power_comparison p n a c := by
  simp only [prime_power_comparison, inner_product_smul_self, mul_add]

private theorem prime_power_weight_smul (σ : ℝ≥0) (a c : ℕ → ℝ → ℝ≥0) :
    prime_power_weight_bound_1 p n (σ • a) (σ • c) = (σ : ℝ) * prime_power_weight_bound_1 p n a c := by
  simp only [prime_power_weight_bound_1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← integral_const_mul]
  congr 1
  funext μ
  simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
  ring

private theorem combined_scale_inner_product {m : ℕ} (hmn : m ≤ n) {a c : ℕ → ℝ → ℝ≥0} (ha : nonnegative_function_family_bound m a)
    (hc : nonnegative_function_family_bound m c) (k : ℕ) :
    sum_100 p n (combined_scale_bound k a c) (combined_scale_bound k a c) = sum_100 p m (combined_scale_bound k a c) (combined_scale_bound k a c) := by
  obtain ⟨-, -, -, hza⟩ := ha
  obtain ⟨-, -, -, bounded_integral_weighted_coeff⟩ := hc
  unfold sum_100
  symm
  refine Finset.sum_subset (Finset.range_mono hmn) fun i _ hi => ?_
  have has_fderiv_at_im_of_has_deriv_at : m ≤ i := by simpa using hi
  have h0 : combined_scale_bound k a c i = 0 := by
    funext μ
    simp [combined_scale_bound, hza i has_fderiv_at_im_of_has_deriv_at, bounded_integral_weighted_coeff i has_fderiv_at_im_of_has_deriv_at]
  simp [h0, com_125.mat_100, pri_101]

private theorem prime_comparison_of_interlacing (hW : pri_102) {a c : ℕ → ℝ → ℝ≥0} (ha : nonnegative_function_family_bound n a) (hc : nonnegative_function_family_bound n c)
    {m : ℕ} (hmn : m ≤ n) (ham : nonnegative_function_family_bound m a) (commute_adjoin_of_commute_pow : nonnegative_function_family_bound m c)
    (hac : ∀ m, ∀ μ ∈ ima_100 p, c m μ ≤ a m μ ∧ a (m + 1) μ ≤ c m μ) (harnack_imaginary_part : ∀ m μ, a m μ ≤ 1)
    {lo hi : ℝ≥0} (hlo : 1 ≤ lo) (hhi : (hi : ℝ) ≤ 19 / 10 * lo)
    (hsupp : ∀ m μ, a m μ ≠ 0 → (lo : ℝ) ≤ μ ∧ μ ≤ hi) (hE : siegel_uniformization_1 (exi_114 E₁ E₂))
    (N : Finset (OnePoint (ZMod p))) (hk : 3 ≤ N.card)
    {σ : ℝ≥0} (hσ : σ ≤ lo)
    (weight_difference_bound : ∀ m μ, a m μ = c m μ ∨ 1 / 2 ≤ (a m μ : ℝ) - c m μ) (h_loc_7430 : 4 * hi ≤ N.card * σ)
    (s : OnePoint (ZMod p)) :
    isi_100 (real_place_factor p N (fun v => projective_residue_weight S n (σ • a) (σ • c) E₁ E₂ v) s) ^ 2 ≤
      (N.card : ℝ) ^ 2 * σ ^ 2 * prime_power_comparison p n a c - 2 * N.card * σ * prime_power_weight_bound_1 p n a c +
        2 * m * hi ^ 2 * Real.log 2 := by
  have h_loc_16077 := nonnegative_family_bound_const_smul ha σ
  have h_cont_80 := nonnegative_family_bound_const_smul hc σ
  have matrix_comparison_of_local_data : (0 : ℝ) < N.card := by exact_mod_cast (show 0 < N.card by omega)
  have h_le_1989 : ∀ m, ∀ μ ∈ ima_100 p, (σ • c) m μ ≤ (σ • a) m μ ∧ (σ • a) (m + 1) μ ≤ (σ • c) m μ :=
    fun m μ hμ => by
      simp only [Pi.smul_apply, smul_eq_mul]
      exact ⟨mul_le_mul_of_nonneg_left (hac m μ hμ).1 σ.2, mul_le_mul_of_nonneg_left (hac m μ hμ).2 σ.2⟩
  have hd : ∀ m, ∀ μ ∈ ima_100 p, (σ • a) m μ = (σ • c) m μ ∨
      (2 * μ / N.card ≤ ((σ • a) m μ : ℝ) - (σ • c) m μ ∧ ((σ • a) m μ : ℝ) - (σ • c) m μ ≤ μ) := by
    intro m μ _
    rcases weight_difference_bound m μ with h | h
    · left
      simp only [Pi.smul_apply, h]
    · right
      have ha0 : a m μ ≠ 0 := by
        intro h0
        rw [h0, NNReal.coe_zero] at h
        have hc0 : (0 : ℝ) ≤ c m μ := NNReal.coe_nonneg _
        linarith
      obtain ⟨h_loc_14564, h_loc_12434⟩ := hsupp m μ ha0
      have h_le_3927 : (a m μ : ℝ) ≤ 1 := by exact_mod_cast harnack_imaginary_part m μ
      have hc0 : (0 : ℝ) ≤ c m μ := NNReal.coe_nonneg _
      have h_le_6533 : (0 : ℝ) ≤ σ := NNReal.coe_nonneg _
      have h_loc_18522 : (σ : ℝ) ≤ lo := by exact_mod_cast hσ
      have h_loc_3789 : 4 * (hi : ℝ) ≤ N.card * σ := by exact_mod_cast h_loc_7430
      have e : ((σ • a) m μ : ℝ) - (σ • c) m μ = σ * ((a m μ : ℝ) - c m μ) := by
        simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
        ring
      rw [e]
      constructor
      · rw [div_le_iff₀ matrix_comparison_of_local_data]
        nlinarith
      · nlinarith
  have h_loc_24556 : ∀ m μ, (σ • a) m μ ≠ 0 → (lo : ℝ) ≤ μ ∧ μ ≤ hi := fun m μ h => by
    refine hsupp m μ fun h0 => h ?_
    simp only [Pi.smul_apply, smul_eq_mul, h0, mul_zero]
  have h_loc_20222 := LogIntegrability.sq_mul_inner_product_bound (p := p) (n := m) (fun m μ hμ => (h_le_1989 m μ hμ).1) hlo hhi h_loc_24556
    (k := N.card) (by omega)
  rw [ModularIntegrability.projective_prime_weight_estimate S hW h_loc_16077 h_cont_80 h_le_1989 N hk hd hE s, prime_power_comparison_smul, prime_power_weight_smul,
    combined_scale_inner_product hmn (nonnegative_family_bound_const_smul ham σ) (nonnegative_family_bound_const_smul commute_adjoin_of_commute_pow σ)]
  nlinarith

end Depth

section Rat

variable {p : ℕ} [Fact p.Prime]

private theorem integrable_on_of_bounded_support {a : ℕ → ℝ → ℝ≥0} (ham : ∀ m, Measurable (a m)) (harnack_imaginary_part : ∀ m μ, a m μ ≤ 1)
    {lo : ℝ} (is_unit_of_invertible_change : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < lo) (m : ℕ) :
    IntegrableOn (fun μ => (a m μ : ℝ)) (Set.Ioi 0) := by
  have hI : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.Ioo 1 lo) :=
    integrableOn_const measure_Ioo_lt_top.ne
  have h1 : IntegrableOn (fun μ => (a m μ : ℝ)) (Set.Ioo 1 lo) :=
    Integrable.mono' hI (ham m).coe_nnreal_real.aestronglyMeasurable
      (Filter.Eventually.of_forall fun μ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (NNReal.coe_nonneg _)]
        exact_mod_cast harnack_imaginary_part m μ)
  refine h1.of_forall_sdiff_eq_zero measurableSet_Ioi fun μ hμ => ?_
  by_contra h
  exact hμ.2 (is_unit_of_invertible_change m μ (fun h0 => h (by simp [h0])))

private theorem prime_power_comparison_eq_add (hW : pri_102) {lo : ℝ} (hlo : lo ≤ p) {n : ℕ} {a c : ℕ → ℝ → ℝ≥0}
    (is_unit_of_invertible_change : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < lo) (hcs : ∀ m μ, c m μ ≠ 0 → 1 < μ ∧ μ < lo) :
    prime_power_comparison p n a c = profile_comparison n a a + profile_comparison n c c := by
  unfold prime_power_comparison
  rw [inner_product_eq_profile_comparison hW hlo is_unit_of_invertible_change is_unit_of_invertible_change, inner_product_eq_profile_comparison hW hlo hcs hcs]

private theorem measurable_family_integral_comparison (hW : pri_102) {lo : ℝ} (hlo : lo ≤ p) {n : ℕ} {a c : ℕ → ℝ → ℝ≥0}
    (ham : ∀ m, Measurable (a m)) (commute_adjoin_of_commute_pow : ∀ m, Measurable (c m)) (harnack_imaginary_part : ∀ m μ, a m μ ≤ 1)
    (hc1 : ∀ m μ, c m μ ≤ 1) (is_unit_of_invertible_change : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < lo)
    (hcs : ∀ m μ, c m μ ≠ 0 → 1 < μ ∧ μ < lo) :
    prime_power_weight_bound_1 p n a c = family_mass n a - family_mass n c := by
  unfold prime_power_weight_bound_1 family_mass
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  have h_loc_18809 : ima_100 p = Set.Ioo 1 (p : ℝ) := hW.1 p
  have hmeas : MeasurableSet (ima_100 p) := h_loc_18809 ▸ measurableSet_Ioo
  rw [← integral_indicator hmeas, integral_real_line_eq_mellin (p := p)]
  · rw [← integral_sub (integrable_on_of_bounded_support ham harnack_imaginary_part is_unit_of_invertible_change m) (integrable_on_of_bounded_support commute_adjoin_of_commute_pow hc1 hcs m)]
    refine setIntegral_congr_fun measurableSet_Ioi fun μ hμ => ?_
    have hμ0 : (0 : ℝ) < μ := hμ
    by_cases h : μ ∈ ima_100 p
    · simp only [Set.indicator_of_mem h]
      field_simp
    · rw [Set.indicator_of_notMem h, zero_div]
      have ha0 : a m μ = 0 := by
        by_contra h'
        exact h (h_loc_18809 ▸ ⟨(is_unit_of_invertible_change m μ h').1, lt_of_lt_of_le (is_unit_of_invertible_change m μ h').2 hlo⟩)
      have hc0 : c m μ = 0 := by
        by_contra h'
        exact h (h_loc_18809 ▸ ⟨(hcs m μ h').1, lt_of_lt_of_le (hcs m μ h').2 hlo⟩)
      simp [ha0, hc0]
  · intro μ hμ
    have h := Set.mem_of_indicator_ne_zero hμ
    rw [h_loc_18809] at h
    exact h

end Rat

theorem exists_single_pair_threshold (hS : galois_field_measure_condition) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : com_125.FlatUltrafilterModel) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset), FiniteMeasureScaleBounds c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (e : endpoint_order_condition Unit Empty σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      PrimeUltrascaleBounds c sc g e st m l L q₀ N Q H →
    ∀ (lo hi : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) → hi ≤ 19 / 10 * lo → lo ≤ hi →
    ∀ (J : ∀ α, w.InvariantPairApproximation sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ) (hν : Function.Injective ν), 3 ≤ k →
      (k : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100) →
      (∀ v, (|ν v| : ℝ) ≤ H) → ∀ (σ' : ℝ≥0), 1 ≤ σ' → (σ' : ℝ) ≤ lo → 4 * hi ≤ k * σ' →
      ((σ' : ℝ) * sc.G * sc.T) ^ c ≤ sc.ω.Λ →
    ∀ R : ℕ, (σ' : ℝ) * sc.G ^ 5 + 2 ≤ R → (R : ℝ) ≤ sc.G ^ 7 →
    ∀ s : ℤ, FiniteIndexData.lattice_point_condition ν (s, 1) → (|s| : ℝ) ≤ H →
    ∀ B : characteristic_locus → Box Q, siegel_uniformization_1 B →
      ∃ h : ℝ, 0 ≤ h ∧
        h ^ 2 ≤ stage_measure_bound sc.n st - 2 * aggregate_weight e sc.n st / (k * σ') + 2 * m * hi ^ 2 * Real.log 2 / (k * σ') ^ 2 ∧
        isi_100 ((FiniteIndexData.has_100 hν (s, 1) σ' R fun v => siegel_family_product e (fun α => (J α).toEquivariantApproximation.toInv_100) (ν v)).Y B) ≤
          h + (sc.T ^ c₁)⁻¹ + 20 / σ' := by
  obtain ⟨h_arg_2297, h_arg_6810⟩ := exists_residue_basis_lifts c₁
  refine ⟨max h_arg_2297 1, fun c hc w sc g h_le_8075 hG σ _ _ e st m l L q₀ N Q _ _ H hC lo hi hs hhi hlh J k ν hν hk h_mem_1543 h_arg_2908
    σ' hσ1 h_loc_18522 h_loc_7430 hΛ R hR1 h_le_389 s hs1 h_le_8393 B hB => ?_⟩
  have h_mem_621 : h_arg_2297 ≤ c := le_trans (le_max_left _ _) hc
  have hc1 : 1 ≤ c := le_trans (le_max_right _ _) hc
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith
  have h_loc_22088 : sc.T ^ c ≤ g.β := h_le_8075.2.2.2.1
  have h_le_1699 : 1 ≤ g.β := le_trans (one_le_pow₀ pol_110) h_loc_22088
  have hme_102 : sc.T ^ c ≤ (g.β * sc.T) ^ c :=
    pow_le_pow_left₀ (by linarith) (by nlinarith) c
  have weight_difference_bound : H * sc.T ^ c * Q (e.lo ()) ≤ Q (e.up ()) := by
    have h := hC.mul_weight_bound ()
    have hH : 0 ≤ H := by linarith [hC.one_le_height_3]
    have hQ : (0 : ℝ) ≤ Q (e.lo ()) := Nat.cast_nonneg _
    calc H * sc.T ^ c * Q (e.lo ()) ≤ H * (g.β * sc.T) ^ c * 1 * Q (e.lo ()) := by
          rw [mul_one]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hme_102 hH) hQ
      _ ≤ _ := h
  have h_loc_20222 := h_arg_6810 c h_mem_621 e J hν hk h_mem_1543 hC.one_le_height_3 h_arg_2908 hC.finite_measure_eq weight_difference_bound σ' hσ1 hΛ R hR1 h_le_389 s hs1 h_le_8393 h_le_8075.1.1 B hB
  have hgp := PrimeMass_7.finite_ball_log_height_estimate c hc1 sc g h_le_8075 ν hν h_mem_1543 hC.one_le_height_3 hC.finite_measure_eq h_arg_2908 s hs1 h_le_8393
  obtain ⟨P, h_loc_14536, ⟨h7, hinj, hsne⟩, h_arg_998⟩ := indexed_polynomial_family_parameter_condition.hol_101.exists sc.ω (indexed_polynomial_family_parameter_condition.hol_101.eve_100 sc.ω hgp h_loc_20222)
    (by norm_num)
  have : Fact (P : ℕ).Prime := ⟨P.prop⟩
  have : NeZero (P : ℕ) := ⟨P.prop.ne_zero⟩
  have h_loc_19448 := sc.exists_computable_growth_exponent P h_loc_14536
  have hP0 : (0 : ℝ) ≤ (P : ℕ) := Nat.cast_nonneg _
  have h_loc_8098 : 1 ≤ g.β * sc.T := by nlinarith
  have h_le_6887 : g.β ≤ (g.β * sc.T) ^ c :=
    le_trans (by nlinarith : g.β ≤ g.β * sc.T) (le_self_pow₀ h_loc_8098 (by omega))
  have hQP : ∀ α, ((P : ℕ) : ℝ) ^ sc.n * (g.β * sc.T) ^ c ≤ Q α := fun α =>
    le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hP0 h_loc_19448.2 _) (by positivity)) (hC.measure_family α)
  have hPQ : ∀ α, (P : ℕ) ^ sc.n ≤ Q α := fun α => by
    have h := hQP α
    have h1 : ((P : ℕ) : ℝ) ^ sc.n ≤ ((P : ℕ) : ℝ) ^ sc.n * (g.β * sc.T) ^ c :=
      le_mul_of_one_le_right (by positivity) (one_le_pow₀ h_loc_8098)
    exact_mod_cast h1.trans h
  obtain ⟨E, h_loc_22855, h_arg_6789⟩ := com_125.uniform_coordinates_at_good_prime (X := fun α o => B o α) hB hPQ
  have h_loc_16300 : prime_power_residue_condition_1 sc.τ E (fun α => exists_uniform_adjoint_residual_bound fun o => B o α) := by
    refine ⟨h_loc_22855, fun α => (h_arg_6789 α).trans ?_⟩
    have h_lt_421 : (0 : ℝ) < Q α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Q α))
    have h_lt_1188 : (0 : ℝ) < (g.β * sc.T) ^ c := by positivity
    push_cast
    rw [div_le_iff₀ h_lt_421]
    calc ((P : ℕ) : ℝ) ^ sc.n ≤ g.β⁻¹ * (((P : ℕ) : ℝ) ^ sc.n * (g.β * sc.T) ^ c) := by
          rw [← mul_assoc, mul_comm g.β⁻¹, mul_assoc]
          refine le_mul_of_one_le_right (by positivity) ?_
          rw [le_inv_mul_iff₀ (by linarith)]
          simpa using h_le_6887
      _ ≤ sc.τ * Q α := mul_le_mul h_le_8075.1.2 (hQP α) (by positivity) (le_trans (by positivity) h_le_8075.1.2)
  have h_inj_110 : Function.Injective fun v => ((ν v : ℤ) : prime_field_alg_closure P) := by
    intro v v' h
    refine hinj ((algebraMap (ZMod (P : ℕ)) (prime_field_alg_closure P)).injective ?_)
    simp only [map_intCast]
    exact h
  have hsK : ∀ v, (((s - ν v : ℤ)) : prime_field_alg_closure P) ≠ 0 := by
    intro v h
    refine hsne v ?_
    have h2 : ((s - ν v : ℤ) : ZMod (P : ℕ)) = 0 :=
      (algebraMap (ZMod (P : ℕ)) (prime_field_alg_closure P)).injective (by rw [map_intCast, map_zero]; exact h)
    rw [Int.cast_sub, sub_eq_zero] at h2
    exact h2
  have h_loc_19016 := PrimeMass_7.exists_filtered_section_of_degree_zero w P h7 e (fun α => (J α).concatenate_intervals) hC.energy_gap_le_perturbed_norm_sq ν σ' s h_loc_22855
  have hd := h_arg_998 E h_loc_16300 h_inj_110 hsK _ h_loc_19016.1
  rw [h_loc_19016.2] at hd
  set X := isi_100 (real_place_factor (P : ℕ) (Ari_102.PrimeLocalAnalysis.ScaledFiltrationCompatibility.filtration_data_of_injective_cast P ν) (PrimeMass_7.prime_power_place_element w P h7 sc.n e st σ' E)
    (Ari_102.PrimeLocalAnalysis.ScaledFiltrationCompatibility.prime_ideal_extension_step P s)) with hX
  have hK : (0 : ℝ) < (k : ℝ) * σ' := by
    have : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    have : (0 : ℝ) < (σ' : ℝ) := by exact_mod_cast lt_of_lt_of_le zero_lt_one hσ1
    positivity
  have h_loc_24386 : 0 ≤ X := by rw [hX]; exact dist_nonneg
  refine ⟨((k : ℝ) * σ')⁻¹ * X, by positivity, ?_, ?_⟩
  · have hle_130 : (0 : ℝ) ≤ lo := by linarith [hσ1, (show (1 : ℝ) ≤ σ' by exact_mod_cast hσ1)]
    have hlt_200 : (0 : ℝ) ≤ hi := by linarith
    have h_loc_9612 : ((lo.toNNReal : ℝ≥0) : ℝ) = lo := Real.coe_toNNReal lo hle_130
    have h_loc_19977 : ((hi.toNNReal : ℝ≥0) : ℝ) = hi := Real.coe_toNNReal hi hlt_200
    have hcard : (Ari_102.PrimeLocalAnalysis.ScaledFiltrationCompatibility.filtration_data_of_injective_cast (P : ℕ) ν).card = k := Ari_102.PrimeLocalAnalysis.ScaledFiltrationCompatibility.card_one_point_triple hinj
    have hwit := prime_comparison_of_interlacing (w.sys        P h7) w.exists_int_of_linear_tests (a := st (e.up ())) (c := st (e.lo ()))
      (J _).concatenate_intervals (J _).concatenate_intervals hC.depth (hC.concatenate_intervals _) (hC.concatenate_intervals _)
      (fun j μ _ => ⟨(hC.energy_gap_le_perturbed_norm_sq () j  μ).1, (hC.energy_gap_le_perturbed_norm_sq () j μ).2.1⟩) (J _).le_one
      (lo := lo.toNNReal) (hi := hi.toNNReal)
      (NNReal.coe_le_coe.mp (by
        rw [NNReal.coe_one, h_loc_9612]
        exact le_trans (by exact_mod_cast hσ1) h_loc_18522))
      (by rw [h_loc_19977, h_loc_9612]; exact hhi)
      (fun j μ h => by rw [h_loc_9612, h_loc_19977]; exact hs _ j μ h)
      (PrimeMass_7.uniform_coordinate_pair                 h_loc_22855 (PrimeMass_7.up_ne_lo e))
      (Ari_102.PrimeLocalAnalysis.ScaledFiltrationCompatibility.filtration_data_of_injective_cast (P : ℕ) ν) (by rw [hcard]; exact hk)
      (σ := σ') (NNReal.coe_le_coe.mp  (by rw [h_loc_9612]; exact h_loc_18522))
      (fun j μ => (hC.energy_gap_le_perturbed_norm_sq () j μ).2.2.2)
      (NNReal.coe_le_coe.mp (by
        simp only [NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_natCast, h_loc_19977, hcard]
        exact h_loc_7430))
      (Ari_102.PrimeLocalAnalysis.ScaledFiltrationCompatibility.prime_ideal_extension_step (P : ℕ) s)
    have h_le_62 : sc.lo ≤ ((P : ℕ) : ℝ) := h_loc_19448.1
    rw [prime_power_comparison_eq_add w.exists_int_of_linear_tests h_le_62 (J _).supp (J _).supp,
      measurable_family_integral_comparison w.exists_int_of_linear_tests h_le_62 (J _).concatenate_intervals.1 (J _).concatenate_intervals.1 (J _).le_one (J _).le_one (J _).supp (J _).supp,
      hcard] at hwit
    rw [h_loc_19977] at hwit
    have hsq : stage_measure_bound sc.n st = profile_comparison sc.n (st (e.up ())) (st (e.up ())) +
        profile_comparison sc.n (st (e.lo ()))    (st (e.lo ())) := by
      unfold stage_measure_bound
      rw [(PrimeMass_7.univ_eq_pair_of_unit_decomposition e).1,       Finset.sum_pair (PrimeMass_7.univ_eq_pair_of_unit_decomposition e).2]
    have con_105 : aggregate_weight e sc.n st = family_mass sc.n (st (e.up ())) - family_mass sc.n (st (e.lo ())) := by
      unfold aggregate_weight
      rw [Fintype.sum_unique]
    have h_loc_6197 : X ^ 2 ≤ ((k : ℝ) * σ') ^ 2 * stage_measure_bound sc.n st - 2 * ((k : ℝ) * σ') * aggregate_weight e sc.n st +
        2 * m * hi ^ 2 * Real.log 2    := by
      rw [hsq, con_105]
      have : X ^ 2 = isi_100 (real_place_factor (P : ℕ) (Ari_102.PrimeLocalAnalysis.ScaledFiltrationCompatibility.filtration_data_of_injective_cast P ν)
          (fun v => projective_residue_weight (w.sys P   h7) sc.n (σ' • st (e.up ())) (σ' • st (e.lo ())) (E (e.up ())) (E (e.lo ())) v)
          (Ari_102.PrimeLocalAnalysis.ScaledFiltrationCompatibility.prime_ideal_extension_step P s)) ^ 2 := rfl
      rw [this]
      refine hwit.trans (le_of_eq ?_)
      ring
    calc (((k : ℝ) * σ')⁻¹ * X) ^ 2    = X ^ 2 / ((k : ℝ) * σ') ^ 2 := by
          rw [mul_pow, inv_pow, inv_mul_eq_div]
      _ ≤ (((k : ℝ) * σ') ^ 2 * stage_measure_bound sc.n st - 2 * ((k : ℝ) * σ') * aggregate_weight e sc.n st +
            2 * m * hi ^ 2 * Real.log  2) / ((k : ℝ) * σ') ^ 2 :=
          div_le_div_of_nonneg_right   h_loc_6197 (by positivity)
      _ = _ := by
          field_simp
  · have h2 : isi_100 ((((k : ℝ≥0) * σ')⁻¹) • (w.core P).exi_102 (real_place_factor (P : ℕ) (Ari_102.PrimeLocalAnalysis.ScaledFiltrationCompatibility.filtration_data_of_injective_cast P ν)
        (PrimeMass_7.prime_power_place_element w P h7 sc.n e st σ' E) (Ari_102.PrimeLocalAnalysis.ScaledFiltrationCompatibility.prime_ideal_extension_step P s))) = ((k : ℝ) * σ')⁻¹ * X := by
      rw [MetricCone.gauss_valuation_smul, ((w.core P).preserves_pairing_and_invariant _ 0).2]
      push_cast
      rfl
    have h1 : isi_100 ((FiniteIndexData.has_100 hν (s, 1) σ' R fun v => siegel_family_product e (fun α => (J α).toEquivariantApproximation.toInv_100) (ν v)).Y B) =
        isi_100 (w.A.map_105 P ((FiniteIndexData.has_100 hν (s, 1) σ' R fun v => siegel_family_product e (fun α => (J α).toEquivariantApproximation.toInv_100) (ν v)).Y B)) :=
      (DenseRationalPlaceSystem.integrality_test_map_residue P _).symm
    rw [h1]
    have h3 := dist_triangle (w.A.map_105 P ((FiniteIndexData.has_100 hν (s, 1) σ' R fun v =>
      siegel_family_product e (fun α => (J α).toEquivariantApproximation.toInv_100) (ν v)).Y B))
      ((((k : ℝ≥0) * σ')⁻¹) • (w.core P).exi_102 (real_place_factor (P : ℕ) (Ari_102.PrimeLocalAnalysis.ScaledFiltrationCompatibility.filtration_data_of_injective_cast P ν)
        (PrimeMass_7.prime_power_place_element w P h7 sc.n e st σ' E) (Ari_102.PrimeLocalAnalysis.ScaledFiltrationCompatibility.prime_ideal_extension_step P s))) 0
    change dist _ 0 ≤ _
    change _ ≤ _ + isi_100 _ at h3
    rw [h2] at h3
    linarith

end ExtendedRiemannHypothesis_1.ModularBlockMeasures
