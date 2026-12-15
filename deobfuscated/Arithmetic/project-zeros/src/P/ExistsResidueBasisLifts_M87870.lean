module
public import P.CombineResidueCoordinatesSpec_M58629
public import P.LocalComponentLifting_M51577
public import P.SiegelUniformizationCoord_M23720
public import P.LogHeightCoordinateBound_M77814

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.BlockNormalForm

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.FiniteIndexData

theorem scale_growth_estimate {s G T R₁ D₁ L : ℝ} {c₁ c : ℕ} (hs1 : 1 ≤ s) (hG : 100 ≤ G) (pol_110 : 1 ≤ T)
    (h_le_2266 : R₁ ≤ G ^ 7) (h_le_6526 : D₁ = 10 ^ 6 * (((c₁ + 2 : ℕ) : ℝ) + 3) * G ^ 2) (h_le_6209 : 0 ≤ R₁)
    (hc : 100 * (c₁ + 15) ≤ c) (hΛ : (s * G * T) ^ c ≤ L) : (s * (R₁ + D₁ + 1) * T) ^ 100 ≤ L := by
  have continuous_matrix_eq : (1 : ℝ) ≤ G := by linarith
  obtain ⟨Y, h_arg_7064⟩ : ∃ Y : ℝ, Y = s * G * T := ⟨_, rfl⟩
  rw [← h_arg_7064] at hΛ
  have hsG : G ≤ s * G := le_mul_of_one_le_left (by positivity) hs1
  have h_le_2951 : s * G ≤ s * G * T := le_mul_of_one_le_right (by positivity) pol_110
  have h_le_6454 : (100 : ℝ) ≤ Y := by rw [h_arg_7064]; linarith
  have h_mem_1528 : (1 : ℝ) ≤ Y := by linarith
  obtain ⟨M, h_arg_10869⟩ : ∃ M : ℝ, M = 10 ^ 6 * (((c₁ + 2 : ℕ) : ℝ) + 3) + 2 := ⟨_, rfl⟩
  have h_loc_20832 : G ^ 2 ≤ G ^ 7 := pow_le_pow_right₀ continuous_matrix_eq (by norm_num)
  have h_loc_19106 : (1 : ℝ) ≤ G ^ 7 := one_le_pow₀ continuous_matrix_eq
  have hc0 : (0 : ℝ) ≤ ((c₁ + 2 : ℕ) : ℝ) + 3 := by positivity
  have first_period_eq : 0 ≤ M := by rw [h_arg_10869]; positivity
  have h1 : R₁ + D₁ + 1 ≤ M * G ^ 7 := by
    have hD : D₁ ≤ 10 ^ 6 * (((c₁ + 2 : ℕ) : ℝ) + 3) * G ^ 7 := by
      rw [h_le_6526]; gcongr
    have e1 : M * G ^ 7 = 10 ^ 6 * (((c₁ + 2 : ℕ) : ℝ) + 3) * G ^ 7 + 2 * G ^ 7 := by rw [h_arg_10869]; ring
    rw [e1]; linarith
  have h_loc_18164 : s ≤ s ^ 7 := le_self_pow₀ hs1 (by norm_num)
  have h_le_1057 : T ≤ T ^ 7 := le_self_pow₀ pol_110 (by norm_num)
  have h2 : s * (R₁ + D₁ + 1) * T ≤ M * Y ^ 7 := by
    have e1 : Y ^ 7 = s ^ 7 * G ^ 7 * T ^ 7 := by rw [h_arg_7064]; ring
    rw [e1]
    have hs0 : 0 ≤ s := by linarith
    have adj_101 : 0 ≤ T := by linarith
    calc s * (R₁ + D₁ + 1) * T ≤ s * (M * G ^ 7) * T := by gcongr
      _ = M * (s * G ^ 7 * T) := by ring
      _ ≤ M * (s ^ 7 * G ^ 7 * T ^ 7) := by gcongr
  have h3 : M ≤ Y ^ (c₁ + 8) := by
    have hb := one_add_mul_le_pow (a := (99 : ℝ)) (by norm_num) (c₁ + 5)
    have e2 : (1 + 99 : ℝ) = 100 := by norm_num
    rw [e2] at hb
    have h_loc_18083 : (100 : ℝ) ^ (c₁ + 8) = 100 ^ 3 * 100 ^ (c₁ + 5) := by ring
    have h_le_1736 : (100 : ℝ) ^ (c₁ + 8) ≤ Y ^ (c₁ + 8) := pow_le_pow_left₀ (by norm_num) h_le_6454 _
    have h4 : M ≤ (100 : ℝ) ^ (c₁ + 8) := by
      rw [h_loc_18083, h_arg_10869]; push_cast at hb ⊢; linarith
    linarith
  have h_loc_24386 : 0 ≤ s * (R₁ + D₁ + 1) * T := by
    have : 0 ≤ D₁ := by rw [h_le_6526]; positivity
    have hs0 : 0 ≤ s := by linarith
    have adj_101 : 0 ≤ T := by linarith
    positivity
  have h4 : s * (R₁ + D₁ + 1) * T ≤ Y ^ (c₁ + 15) := by
    have h_lt_228 : (0 : ℝ) ≤ Y ^ 7 := by positivity
    calc s * (R₁ + D₁ + 1) * T ≤ M * Y ^ 7 := h2
      _ ≤ Y ^ (c₁ + 8) * Y ^ 7 := by gcongr
      _ = Y ^ (c₁ + 15) := by rw [← pow_add]
  calc (s * (R₁ + D₁ + 1) * T) ^ 100 ≤ (Y ^ (c₁ + 15)) ^ 100 := by gcongr
    _ = Y ^ (100 * (c₁ + 15)) := by rw [← pow_mul, mul_comm]
    _ ≤ Y ^ c := pow_le_pow_right₀ h_mem_1528 hc
    _ ≤ L := hΛ

open Classical in
theorem exists_residue_basis_lifts (c₁ : ℕ) : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ {σ : Type} [Fintype σ] [DecidableEq σ]
    {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} (e : endpoint_order_condition Unit Empty σ) {Q : σ → ℕ}
    [∀ α, NeZero (Q α)] {st : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.InvariantPairApproximation sc (Q α) (st α))
    {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν), 3 ≤ k → (k : ℝ) ≤ sc.T ^ (1 / 100 : ℝ) →
    ∀ {H : ℝ}, 1 ≤ H → (∀ v, (|ν v| : ℝ) ≤ H) → Real.log H ≤ sc.T ^ (1 / 100 : ℝ) →
    H * sc.T ^ c * Q (e.lo ()) ≤ Q (e.up ()) →
    ∀ σ' : ℝ≥0, 1 ≤ σ' → ((σ' : ℝ) * sc.G * sc.T) ^ c ≤ sc.ω.Λ →
    ∀ R : ℕ, (σ' : ℝ) * sc.G ^ 5 + 2 ≤ R → (R : ℝ) ≤ sc.G ^ 7 →
    ∀ s : ℤ, lattice_point_condition ν (s, 1) → (|s| : ℝ) ≤ H → sc.e ≤ (sc.T ^ c)⁻¹ →
    ∀ B : characteristic_locus → Box Q, siegel_uniformization_1 B →
      sc.ω.hol_101 (1 / 8) (fun P =>
        ∀ E : σ → characteristic_locus → ZMod ((P : ℕ) ^ sc.n), prime_power_residue_condition_1 sc.τ E (fun α => exists_uniform_adjoint_residual_bound fun o => B o α) →
          (Function.Injective fun v => ((ν v : ℤ) : prime_field_alg_closure P)) → (∀ v, (((s - ν v : ℤ)) : prime_field_alg_closure P) ≠ 0) →
          ∀ z : OnePoint (prime_field_alg_closure P) → (w.A.res P).M.F,
            (∀ v, z (((ν v : ℤ) : prime_field_alg_closure P) : OnePoint (prime_field_alg_closure P)) =
              σ' • (w.con_100 P sc.n (st (e.up ())) (fun ω => E (e.up ()) ω +
                  ((ν v : ℤ) : ZMod ((P : ℕ) ^ sc.n)) * E (e.lo ()) ω) ⊞₂
                w.con_100 P sc.n (st (e.lo ())) (E (e.lo ())))) →
            dist (w.A.map_105 P ((has_100 hν (s, 1) σ' R fun v =>
                siegel_family_product e (fun α => (J α).toEquivariantApproximation.toInv_100) (ν v)).Y B))
              (((k : ℝ≥0) * σ')⁻¹ • finite_point_modification (P : ℕ)
                (Finset.univ.image fun v => (((ν v : ℤ) : prime_field_alg_closure P) : OnePoint (prime_field_alg_closure P))) z
                (((s : ℤ) : prime_field_alg_closure P) : OnePoint (prime_field_alg_closure P))) ≤
              (sc.T ^ c₁)⁻¹ + 20 / σ') := by
  classical
  obtain ⟨isa_101, hA⟩ := PrimeBlockMeasure.residue_error_measure_bound (c₁ + 2)
  refine ⟨max isa_101 (100 * (c₁ + 30)), ?_⟩
  intro c hc σ _ _ w sc e Q _ st J k ν hν prime_measure_eq_4 h_mem_1543 H hH h_arg_2908 h_le_6254 hQ σ' hσ' hΛ R hR1 h_le_389 s hs h_le_8393 he B hB
  have h_loc_24499 : isa_101 ≤ c := le_trans (le_max_left _ _) hc
  have h_le_7788 : 100 * (c₁ + 30) ≤ c := le_trans (le_max_right _ _) hc
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have hle_120 : sc.T ≤ sc.G := sc.cubic_splitting_bound
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith
  have continuous_matrix_eq : (1 : ℝ) ≤ sc.G := by linarith
  have hs1 : (1 : ℝ) ≤ (σ' : ℝ) := by exact_mod_cast hσ'
  have hs0 : (0 : ℝ) < (σ' : ℝ) := by linarith
  have h_loc_8922 : sc.T ^ (1 / 100 : ℝ) ≤ sc.T := by
    calc sc.T ^ (1 / 100 : ℝ) ≤ sc.T ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
      _ = sc.T := Real.rpow_one _
  set o : ℝ := (sc.T ^ (c₁ + 2))⁻¹ with h_arg_12447
  have polynomial_relation_iff : (10000 : ℝ) ≤ sc.T ^ 2 := by nlinarith
  have h_le_7213 : sc.T ^ 2 ≤ sc.T ^ (c₁ + 2) := pow_le_pow_right₀ pol_110 (by omega)
  have h_le_6305 : (1 : ℝ) ≤ sc.T ^ c₁ := one_le_pow₀ pol_110
  have h_le_1001 : 0 ≤ o := by positivity
  have h_le_446 : o ≤ (sc.T ^ 2)⁻¹ := inv_anti₀ (by positivity) h_le_7213
  have h_loc_2219 : (sc.T ^ 2)⁻¹ ≤ 1 / 10000 := by rw [one_div]; exact inv_anti₀ (by norm_num) polynomial_relation_iff
  have h_le_1058 : o ≤ 1 := by linarith
  have h_loc_4842 : 4 * o ≤ (sc.T ^ c₁)⁻¹ := by
    have h1 : o = (sc.T ^ c₁)⁻¹ * (sc.T ^ 2)⁻¹ := by rw [h_arg_12447, pow_add, mul_inv]
    have h2 : 0 ≤ (sc.T ^ c₁)⁻¹ := by positivity
    rw [h1]; nlinarith
  have hA' := fun v => hA c h_loc_24499 e J (u := ν v) hH (h_arg_2908 v) hQ he B hB
  set R₁ : ℝ := ((R : ℝ) - 4) / σ' - o with h_arg_8098
  set D₁ : ℝ := 10 ^ 6 * (((c₁ + 2 : ℕ) : ℝ) + 3) * sc.G ^ 2 with h_arg_11923
  have h_mem_156 : (σ' : ℝ) * (R₁ + o) = R - 4 := by
    rw [show R₁ + o = ((R : ℝ) - 4) / σ' by rw [h_arg_8098]; ring]; field_simp
  have integral_extension_eq : sc.G ≤ sc.G ^ 4 := le_self_pow₀ continuous_matrix_eq (by norm_num)
  have real_log_identity : sc.G ^ 5 = sc.G * sc.G ^ 4 := by ring
  have h_loc_20317 : sc.G ^ 5 - 2 ≤ ((R : ℝ) - 4) / σ' := by
    rw [le_div_iff₀ hs0]; nlinarith
  have h_le_7897 : 2 * sc.G + 1 ≤ R₁ := by
    have : 100 * sc.G ≤ sc.G ^ 5 := by nlinarith
    rw [h_arg_8098]; nlinarith
  have h_le_6925 : 1 ≤ R₁ := by linarith
  have h_le_7410 : 0 ≤ D₁ := by positivity
  have h_le_7490 : (0 : ℝ) ≤ (R : ℝ) - 4 := by
    have hsG : sc.G ^ 5 ≤ (σ' : ℝ) * sc.G ^ 5 := le_mul_of_one_le_left (by positivity) hs1
    have h5 : sc.G ≤ sc.G ^ 5 := le_self_pow₀ continuous_matrix_eq (by norm_num)
    linarith
  have h_le_2266 : R₁ ≤ sc.G ^ 7 := by
    have : ((R : ℝ) - 4) / σ' ≤ (R : ℝ) - 4 := div_le_self h_le_7490 hs1
    rw [h_arg_8098]; linarith
  have h_loc_19041 : (k : ℝ) ≤ sc.T := h_mem_1543.trans h_loc_8922
  have h_le_7517 : Real.log H ≤ sc.T := h_le_6254.trans h_loc_8922
  have h_loc_10709 : (σ' : ℝ) * (R₁ + o) + 4 ≤ R := by linarith
  have h_loc_14211 : (R : ℝ) ≤ σ' * (R₁ + o) + 5 := by linarith
  have h_le_6209 : 0 ≤ R₁ := by linarith
  obtain ⟨r, -, hr1, rea_104⟩ := ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.PrimeConfiguration.log_height_coordinate_bound (w := w) (sc := sc) (Γ := Box Q)
    (by omega : 0 < k) h_loc_19041 hν hH h_arg_2908 h_le_7517 hs ⟨by simpa using h_le_8393, by simpa using hH⟩ hσ' h_le_6925 h_le_7410 h_le_1001 h_le_1058
    h_loc_10709 h_loc_14211 (scale_growth_estimate hs1 (hT.trans hle_120) pol_110 h_le_2266 h_arg_11923 h_le_6209 (by omega) hΛ) (fun v => siegel_family_product e (fun α => (J α).toEquivariantApproximation.toInv_100) (ν v)) B hB
    (fun v => (hA' v).1 R₁ D₁ h_le_7897 (by rw [h_arg_11923]))
  have hM := sc.ω.holds_outside_small_exception_finset Finset.univ (fun _ => o) _ (fun v _ => (hA' v).2)
  refine indexed_polynomial_family_parameter_condition.hol_101.mono sc.ω (indexed_polynomial_family_parameter_condition.hol_101.eve_100 sc.ω rea_104 hM) ?_ ?_
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h_loc_19498 : (k : ℝ) * o ≤ 1 / 100 := by
      have h1 : (k : ℝ) * o ≤ sc.T * (sc.T ^ 2)⁻¹ := by
        have : (0 : ℝ) ≤ k := by positivity
        calc (k : ℝ) * o ≤ sc.T * o := by gcongr
          _ ≤ sc.T * (sc.T ^ 2)⁻¹ := by gcongr
      have h2 : sc.T * (sc.T ^ 2)⁻¹ = sc.T⁻¹ := by
        field_simp
      have h3 : sc.T⁻¹ ≤ 1 / 100 := by rw [one_div]; exact inv_anti₀ (by norm_num) hT
      linarith
    have h_loc_24037 : 1 / sc.T ≤ 1 / 100 := by
      rw [one_div, one_div]; exact inv_anti₀ (by norm_num) hT
    linarith
  · intro P _ hP E hE hinj h_le_951 z hz
    obtain ⟨hP1, hP2⟩ := hP
    have hsn : ∀ v, ((s : ℤ) : prime_field_alg_closure P) ≠ ((ν v : ℤ) : prime_field_alg_closure P) := by
      intro v h
      apply h_le_951 v
      push_cast
      rw [h, sub_self]
    have h_loc_3471 := hP1 hinj ((s : ℤ) : prime_field_alg_closure P) hsn (by simp) _ z hz
    have wed_100 : ∀ v, dist (w.A.map_105 P ((siegel_family_product e (fun α => (J α).toEquivariantApproximation.toInv_100) (ν v)).Y B))
          (w.con_100 P sc.n (st (e.up ())) (fun ω => E (e.up ()) ω + ((ν v : ℤ) : ZMod ((P : ℕ) ^ sc.n)) *
            E (e.lo ()) ω) ⊞₂ w.con_100 P sc.n (st (e.lo ())) (E (e.lo ()))) +
          |(w.con_100 P sc.n (st (e.up ())) (fun ω => E (e.up ()) ω + ((ν v : ℤ) : ZMod ((P : ℕ) ^ sc.n)) *
            E (e.lo ()) ω) ⊞₂ w.con_100 P sc.n (st (e.lo ())) (E (e.lo ()))).mul_volume_ball_le_lintegral_of_circle_average| ≤ 2 * o := by
      intro v
      obtain ⟨h1, h2⟩ := hP2 v (Finset.mem_univ _) E hE
      linarith
    have matrix_comparison_of_local_data : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have h_loc_3284 := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => wed_100 v
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h_loc_3284
    have h_loc_22383 := div_le_div_of_nonneg_right h_loc_3284 matrix_comparison_of_local_data.le
    rw [mul_div_cancel_left₀ _ matrix_comparison_of_local_data.ne'] at h_loc_22383
    have hlip : dist (w.A.map_105 P ((has_100 hν (s, 1) σ' R fun v =>
        siegel_family_product e (fun α => (J α).toEquivariantApproximation.toInv_100) (ν v)).Y B)) (w.A.map_105 P r) ≤ o + 10 / σ' := by
      have := (DenseRationalPlaceSystem.dist_map_to_residue_field_le P).dist_le_mul ((has_100 hν (s, 1) σ' R fun v =>
        siegel_family_product e (fun α => (J α).toEquivariantApproximation.toInv_100) (ν v)).Y B) r
      rw [NNReal.coe_one, one_mul] at this
      exact this.trans ((dist_comm _ _).le.trans hr1)
    calc _ ≤ _ := dist_triangle _ (w.A.map_105 P r) _
      _ ≤ (o + 10 / σ') + ((2 * o) + o + 10 / σ') := by gcongr; exact h_loc_3471.trans (by gcongr)
      _ ≤ (sc.T ^ c₁)⁻¹ + 20 / σ' := by
        have : (20 : ℝ) / σ' = 10 / σ' + 10 / σ' := by ring
        linarith

end ExtendedRiemannHypothesis_1.BlockNormalForm
