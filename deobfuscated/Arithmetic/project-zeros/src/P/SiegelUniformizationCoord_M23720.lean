module

public import P.CombineResidueCoordinatesSpec_M58629
public import P.LocalComponentLifting_M51577
public import P.LocusMeasureMono_M58155
public import P.WeightedFiberEstimateAdd_M61051
public import P.IndexedPresentationEstimate_M11065
public import P.UniformBoundOfGeneratedAlgebra_M34049
public import P.PairingSingletonEqIntegral_M94734
public import P.ExistsUniformWeightPowerBound_M00188
public import P.FiltrationSumProjection_M65838
public import P.ExistsMaximalIdealOfValuation_M89781

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.BlockNormalForm.PrimeBlockMeasure

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.FiniteIndexData

private theorem event_measure_le_of_imp {A B : characteristic_locus → Prop} (h : ∀ ω, A ω → B ω) : thi_100 A ≤ thi_100 B := by
  unfold thi_100
  exact measureReal_mono (fun ω hω => h ω hω)

private theorem frame_matrix_apply_add (A B : characteristic_locus → Prop) : thi_100 (fun ω => A ω ∨ B ω) ≤ thi_100 A + thi_100 B := by
  unfold thi_100
  exact measureReal_union_le _ _

private theorem siegel_uniformization_coord {τ : Type} [Fintype τ] [DecidableEq τ] {q : τ → ℕ} [∀ α, NeZero (q α)]
    {Z : characteristic_locus → ∀ α, ZMod (q α)} (int_109 : siegel_uniformization_1 Z) (α : τ) : siegel_uniformization_1 fun o => Z o α := by
  have hb : padic_coefficient_condition (Pi.evalAddMonoidHom (fun β => ZMod (q β)) α) :=
    prime_condition_of_surjective _ (fun y => ⟨Function.update 0 α y, by simp⟩)
  exact int_109.comp hb

private theorem event_measure_le_card_div {n : ℕ} [NeZero n] {P : ZMod n → Prop} (s : Finset ℕ)
    (h : ∀ y, P y → y.val ∈ s) : complex_function_condition_2.thi_100 P ≤ (s.card : ℝ) / n := by
  classical
  unfold complex_function_condition_2.thi_100
  rw [ZMod.card]
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  apply div_le_div_of_nonneg_right _ hn.le
  exact_mod_cast Finset.card_le_card_of_injOn (fun y : ZMod n => y.val)
    (fun y hy => h y (Finset.mem_filter.mp hy).2)
    (fun y _ z _ hyz => ZMod.val_injective n hyz)

private theorem inverse_quartic_error_le {T M : ℝ} (hT : 100 ≤ T) (hM : T ≤ M) :
    int_to_lex_product (2 * (3 * (M ^ 4)⁻¹)) T ≤ M⁻¹ / 2 := by
  have first_period_eq : 0 < M := by linarith
  unfold int_to_lex_product
  have r : (2 * (3 * (M ^ 4)⁻¹)) ^ ((3 : ℝ) / 4) ≤ 6 * (M ^ 3)⁻¹ := by
    rw [show 2 * (3 * (M ^ 4)⁻¹) = 6 * (M ^ 4)⁻¹ by ring, Real.mul_rpow (by norm_num) (by positivity)]
    have e1 : (6 : ℝ) ^ ((3 : ℝ) / 4) ≤ 6 := by
      calc (6 : ℝ) ^ ((3 : ℝ) / 4) ≤ 6 ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 6 := Real.rpow_one 6
    have e2 : ((M ^ 4)⁻¹) ^ ((3 : ℝ) / 4) = (M ^ 3)⁻¹ := by
      rw [Real.inv_rpow (by positivity), ← Real.rpow_natCast M 4, ← Real.rpow_mul first_period_eq.le]
      norm_num
    rw [e2]; exact mul_le_mul_of_nonneg_right e1 (by positivity)
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have spe_100 : 2 * (3 * (M ^ 4)⁻¹) * T ≤ 6 * (M ^ 3)⁻¹ := by
    have h1 : 2 * (3 * (M ^ 4)⁻¹) * T = 6 * (M ^ 3)⁻¹ * (T / M) := by field_simp; ring
    have h2 : T / M ≤ 1 := by rw [div_le_one first_period_eq]; exact hM
    rw [h1]
    have h3 : 0 ≤ 6 * (M ^ 3)⁻¹ := by positivity
    nlinarith
  have finite_prime_condition_of_max_valuation_diff : (M⁻¹ / 2) ^ 2 = (M ^ 3)⁻¹ * (M / 4) := by field_simp; ring
  rw [finite_prime_condition_of_max_valuation_diff]
  have h3 : 0 < (M ^ 3)⁻¹ := by positivity
  have h4 := mul_le_mul_of_nonneg_left (show (24 : ℝ) ≤ M / 4 by linarith) h3.le
  nlinarith

private theorem box_transform_lower_endpoint {σ : Type} [Fintype σ] [DecidableEq σ] (e : endpoint_order_condition Unit Empty σ) {Q : σ → ℕ}
    (u : ℤ) (X : Box Q) : e.finite_polynomial_system_estimate u X (e.lo ()) = X (e.lo ()) := by
  have exists_bounded_automorphy_factor_1 : e.symm (e.lo ()) = Sum.inl ((), 1) := e.symm_apply_apply _
  simp [endpoint_order_condition.finite_polynomial_system_estimate, endpoint_order_condition.translate_box, exists_bounded_automorphy_factor_1]

private theorem endpoint_box_bound {σ : Type} [Fintype σ] [DecidableEq σ] (e : endpoint_order_condition Unit Empty σ) {Q : σ → ℕ}
    [∀ α, NeZero (Q α)] {u : ℤ} {H K : ℝ} (hK : 0 < K) (hu : (|u| : ℝ) ≤ H)
    (hQ : H * K * Q (e.lo ()) ≤ Q (e.up ())) {B : characteristic_locus → Box Q} (hB : siegel_uniformization_1 B) :
    thi_100 (fun o => ((e.finite_polynomial_system_estimate u (B o) (e.up ())).val : ℤ) ≠
      ((B o (e.up ())).val : ℤ) + u * ((B o (e.lo ())).val : ℤ)) ≤ K⁻¹ := by
  classical
  have h_mem_1021 : siegel_uniformization_1 fun o => B o (e.up ()) := siegel_uniformization_coord hB _
  have h_loc_10071 : (0 : ℝ) < Q (e.up ()) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have hm : ((u.natAbs : ℕ) : ℝ) ≤ H := by rw [Nat.cast_natAbs]; exact_mod_cast hu
  have hfin : ((u.natAbs * Q (e.lo ()) : ℕ) : ℝ) / (Q (e.up ()) : ℕ) ≤ K⁻¹ := by
    push_cast
    have h_loc_3471 : (u.natAbs : ℝ) * Q (e.lo ()) * K ≤ Q (e.up ()) := by
      calc (u.natAbs : ℝ) * Q (e.lo ()) * K ≤ H * Q (e.lo ()) * K := by gcongr
        _ = H * K * Q (e.lo ()) := by ring
        _ ≤ Q (e.up ()) := hQ
    rw [div_le_iff₀ h_loc_10071]
    have := mul_le_mul_of_nonneg_right h_loc_3471 (inv_nonneg.mpr hK.le)
    rw [mul_assoc, mul_inv_cancel₀ hK.ne', mul_one] at this
    nlinarith
  rcases le_or_gt 0 u with h0 | h0
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h0
    have key : ∀ Z : Box Q, ¬ (Q (e.up ()) ≤ (Z (e.up ())).val + m * Q (e.lo ())) →
        ((e.finite_polynomial_system_estimate (m : ℤ) Z (e.up ())).val : ℤ) = ((Z (e.up ())).val : ℤ) + (m : ℤ) * ((Z (e.lo ())).val : ℤ) := by
      intro Z int_109
      rw [not_le] at int_109
      have hxl : (Z (e.lo ())).val < Q (e.lo ()) := ZMod.val_lt _
      have h_le_8669 : m * (Z (e.lo ())).val ≤ m * Q (e.lo ()) := Nat.mul_le_mul_left _ hxl.le
      have hlt : (Z (e.up ())).val + m * (Z (e.lo ())).val < Q (e.up ()) := by linarith
      rw [e.system_estimate_up]
      have hc : Z (e.up ()) + ((((m : ℤ) * ((Z (e.lo ())).val : ℤ) : ℤ)) : ZMod (Q (e.up ()))) =
          (((((Z (e.up ())).val + m * (Z (e.lo ())).val : ℕ) : ℤ)) : ZMod (Q (e.up ()))) := by
        push_cast; simp
      rw [hc, ZMod.val_intCast, Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hlt)]
      push_cast; ring
    calc _ ≤ thi_100 (fun o => Q (e.up ()) ≤ (B o (e.up ())).val + m * Q (e.lo ())) :=
          event_measure_le_of_imp (fun o h => by by_contra h'; exact h (key _ h'))
      _ = complex_function_condition_2.thi_100 (fun y : ZMod (Q (e.up ())) => Q (e.up ()) ≤ y.val + m * Q (e.lo ())) :=
          FiniteMeasureModels.uniform_event_pullback_eq h_mem_1021 (fun y => Q (e.up ()) ≤ y.val + m * Q (e.lo ()))
      _ ≤ ((Finset.Ico (Q (e.up ()) - m * Q (e.lo ())) (Q (e.up ()))).card : ℝ) / (Q (e.up ()) : ℕ) :=
          event_measure_le_card_div _ (fun y hy => Finset.mem_Ico.mpr ⟨Nat.sub_le_iff_le_add.mpr hy, ZMod.val_lt y⟩)
      _ ≤ ((Int.natAbs (m : ℤ) * Q (e.lo ()) : ℕ) : ℝ) / (Q (e.up ()) : ℕ) := by
          rw [Nat.card_Ico, Int.natAbs_natCast]
          gcongr
          exact tsub_tsub_le
      _ ≤ K⁻¹ := hfin
  · obtain ⟨m, hm'⟩ : ∃ m : ℕ, u = -(m : ℤ) := ⟨u.natAbs, by omega⟩
    have key : ∀ Z : Box Q, ¬ ((Z (e.up ())).val < m * Q (e.lo ())) →
        ((e.finite_polynomial_system_estimate u Z (e.up ())).val : ℤ) = ((Z (e.up ())).val : ℤ) + u * ((Z (e.lo ())).val : ℤ) := by
      intro Z int_109
      rw [not_lt] at int_109
      have hxl : (Z (e.lo ())).val < Q (e.lo ()) := ZMod.val_lt _
      have h_le_8669 : m * (Z (e.lo ())).val ≤ m * Q (e.lo ()) := Nat.mul_le_mul_left _ hxl.le
      have polynomial_descent_of_dehomogenization : (Z (e.up ())).val < Q (e.up ()) := ZMod.val_lt _
      rw [e.system_estimate_up]
      have hc : Z (e.up ()) + (((u * ((Z (e.lo ())).val : ℤ) : ℤ)) : ZMod (Q (e.up ()))) =
          (((((Z (e.up ())).val : ℤ) + u * ((Z (e.lo ())).val : ℤ) : ℤ)) : ZMod (Q (e.up ()))) := by
        push_cast; simp
      have hlo : (0 : ℤ) ≤ ((Z (e.up ())).val : ℤ) + u * ((Z (e.lo ())).val : ℤ) := by
        rw [hm']
        have : ((m * (Z (e.lo ())).val : ℕ) : ℤ) ≤ ((Z (e.up ())).val : ℤ) := by exact_mod_cast h_le_8669.trans int_109
        push_cast at this
        linarith
      have hhi : ((Z (e.up ())).val : ℤ) + u * ((Z (e.lo ())).val : ℤ) < (Q (e.up ()) : ℤ) := by
        rw [hm']
        have : (0 : ℤ) ≤ (m : ℤ) * ((Z (e.lo ())).val : ℤ) := by positivity
        have h2 : ((Z (e.up ())).val : ℤ) < (Q (e.up ()) : ℤ) := by exact_mod_cast polynomial_descent_of_dehomogenization
        linarith
      rw [hc, ZMod.val_intCast, Int.emod_eq_of_lt hlo hhi]
    have h_loc_24055 : Int.natAbs u = m := by rw [hm']; simp
    calc _ ≤ thi_100 (fun o => (B o (e.up ())).val < m * Q (e.lo ())) :=
          event_measure_le_of_imp (fun o h => by by_contra h'; exact h (key _ h'))
      _ = complex_function_condition_2.thi_100 (fun y : ZMod (Q (e.up ())) => y.val < m * Q (e.lo ())) :=
          FiniteMeasureModels.uniform_event_pullback_eq h_mem_1021 (fun y => y.val < m * Q (e.lo ()))
      _ ≤ ((Finset.range (m * Q (e.lo ()))).card : ℝ) / (Q (e.up ()) : ℕ) :=
          event_measure_le_card_div _ (fun y hy => Finset.mem_range.mpr hy)
      _ ≤ ((Int.natAbs u * Q (e.lo ()) : ℕ) : ℝ) / (Q (e.up ()) : ℕ) := by
          rw [Finset.card_range, h_loc_24055]
      _ ≤ K⁻¹ := hfin

open Classical in
theorem residue_error_measure_bound (c₁ : ℕ) : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ {σ : Type} [Fintype σ] [DecidableEq σ]
    {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} (e : endpoint_order_condition Unit Empty σ)
    {Q : σ → ℕ} [∀ α, NeZero (Q α)] {st : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.InvariantPairApproximation sc (Q α) (st α)) {u : ℤ} {H : ℝ},
    1 ≤ H → (|u| : ℝ) ≤ H → H * sc.T ^ c * Q (e.lo ()) ≤ Q (e.up ()) → sc.e ≤ (sc.T ^ c)⁻¹ →
    ∀ B : characteristic_locus → Box Q, siegel_uniformization_1 B →
      (∀ R₁ D₁ : ℝ, 2 * sc.G + 1 ≤ R₁ → 10 ^ 6 * ((c₁ : ℝ) + 3) * sc.G ^ 2 ≤ D₁ →
        w.WeightedFiberEstimate ((siegel_family_product e (fun α => (J α).toEquivariantApproximation.toInv_100) u).Y B) R₁ D₁ (sc.T ^ c₁)⁻¹) ∧
      sc.ω.hol_101 (sc.T ^ c₁)⁻¹ (fun P =>
        ∀ E : σ → characteristic_locus → ZMod ((P : ℕ) ^ sc.n), prime_power_residue_condition_1 sc.τ E (fun α => exists_uniform_adjoint_residual_bound fun o => B o α) →
          dist (w.A.map_105 P ((siegel_family_product e (fun α => (J α).toEquivariantApproximation.toInv_100) u).Y B))
              (w.con_100 P sc.n (st (e.up ())) (fun ω => E (e.up ()) ω + ((u : ℤ) : ZMod ((P : ℕ) ^ sc.n)) *
                E (e.lo ()) ω) ⊞₂ w.con_100 P sc.n (st (e.lo ())) (E (e.lo ()))) ≤ (sc.T ^ c₁)⁻¹ ∧
            |(w.con_100 P sc.n (st (e.up ())) (fun ω => E (e.up ()) ω + ((u : ℤ) : ZMod ((P : ℕ) ^ sc.n)) *
                E (e.lo ()) ω) ⊞₂ w.con_100 P sc.n (st (e.lo ())) (E (e.lo ()))).mul_volume_ball_le_lintegral_of_circle_average| ≤ (sc.T ^ c₁)⁻¹) := by
  refine ⟨4 * (c₁ + 2), ?_⟩
  intro c hc σ _ _ w sc e Q _ st J u H hH hu weight_difference_bound he B hB
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have adj_101 : 0 < sc.T := by linarith
  have pol_110 : 1 ≤ sc.T := by linarith
  have h_loc_5913 : sc.T ≤ sc.G := sc.cubic_splitting_bound; have he0 := sc.ramification_index_pos
  set t : ℝ := (sc.T ^ c₁)⁻¹ with ht
  have exc_101 : 0 < t := by positivity
  set M : ℝ := sc.T ^ (c₁ + 2) with h_arg_5284
  have hM1 : sc.T ≤ M := by rw [h_arg_5284]; exact le_self_pow₀ pol_110 (by omega)
  have first_period_eq : 0 < M := by linarith
  have hme_102 : M ^ 4 ≤ sc.T ^ c := by
    rw [h_arg_5284, ← pow_mul]; exact pow_le_pow_right₀ pol_110 (by omega)
  have h_loc_1420 : 0 < sc.T ^ c := by positivity
  have h_mem_1342 : sc.e ≤ (M ^ 4)⁻¹ := he.trans (inv_anti₀ (by positivity) hme_102)
  have h_le_5598 : (M ^ 4)⁻¹ ≤ M⁻¹ / 100 := by
    rw [inv_le_iff_one_le_mul₀ (by positivity)]
    have h3 : 100 ≤ M ^ 3 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) (hT.trans hM1) 3]
    have : M⁻¹ / 100 * M ^ 4 = M ^ 3 / 100 := by field_simp
    rw [this, le_div_iff₀ (by norm_num)]; linarith
  have h_loc_6215 : M⁻¹ ≤ t / 10000 := by
    have h2 : M = sc.T ^ c₁ * sc.T ^ 2 := by rw [h_arg_5284, pow_add]
    have h3 : 10000 ≤ sc.T ^ 2 := by nlinarith
    rw [h2, mul_inv, ht]
    have h4 : (sc.T ^ 2)⁻¹ ≤ 1 / 10000 := by rw [inv_le_comm₀ (by positivity) (by norm_num)]; simpa using h3
    nlinarith [(by positivity : 0 ≤ (sc.T ^ c₁)⁻¹)]
  have h_lt_770 : 0 < M⁻¹ := by positivity
  have h_loc_487 : sc.τ ≤ sc.e := by
    have h1 : sc.e / sc.T ≤ sc.e := div_le_self he0.le pol_110
    have h2 : sc.e / sc.T ≤ 1 := by
      rw [div_le_one adj_101]; linarith [sc.linear_count_le_log_cube, (div_le_one adj_101).mpr (show (1:ℝ) ≤ sc.T from pol_110)]
    have h0 : 0 ≤ sc.e / sc.T := by positivity
    have h3 : (sc.e / sc.T) ^ 4 ≤ sc.e / sc.T := pow_le_of_le_one h0 h2 (by norm_num)
    linarith [sc.tau_eq_1]
  set h_loc_6265 : characteristic_locus → ZMod (Q (e.up ())) := fun o => e.finite_polynomial_system_estimate u (B o) (e.up ()) with h_arg_5177
  set normalization_eq : characteristic_locus → ZMod (Q (e.lo ())) := fun o => B o (e.lo ()) with h_arg_11595
  have hSU : siegel_uniformization_1 fun o => e.finite_polynomial_system_estimate u (B o) := FiniteIndexData.uniformization_comp_1 (e.prime_system_estimate u) _ hB
  have h_loc_20584 : siegel_uniformization_1 h_loc_6265 := siegel_uniformization_coord hSU (e.up ())
  have h_loc_4242 : siegel_uniformization_1 normalization_eq := siegel_uniformization_coord hB (e.lo ())
  have hY : (siegel_family_product e (fun α => (J α).toEquivariantApproximation.toInv_100) u).Y B = (J (e.up ())).Y h_loc_6265 ⊞₂ (J (e.lo ())).Y normalization_eq := by
    have h : (fun o => e.finite_polynomial_system_estimate u (B o) (e.lo ())) = normalization_eq := funext fun o => box_transform_lower_endpoint e u (B o)
    rw [← h]
    exact PrimeConfiguration.coordinatewise_pair_eq e _ _
  obtain ⟨yx, hyx, hdx⟩ := (J (e.up ())).approx h_loc_6265 h_loc_20584
  obtain ⟨analytic_jet_coordinates, h_loc_7969, hdy⟩ := (J (e.lo ())).approx normalization_eq h_loc_4242
  set S : ℝ := sc.G * M with h_loc_17124
  have continuous_matrix_eq : 1 ≤ sc.G := by linarith
  have h_le_6322 : sc.G ≤ S := by rw [h_loc_17124]; nlinarith
  have h_loc_2220 : 100 ≤ S := by linarith
  have hS0 : 0 < S := by linarith
  have hΛ : S ^ 10 ≤ sc.ω.Λ := by
    have h_le_789 : sc.e * M ≤ 1 := by
      have := mul_le_mul_of_nonneg_right (h_mem_1342.trans (h_le_5598.trans (by linarith)) : sc.e ≤ M⁻¹) first_period_eq.le
      rwa [inv_mul_cancel₀ first_period_eq.ne'] at this
    have h1 : S ≤ sc.G / sc.e := by
      rw [le_div_iff₀ he0, h_loc_17124]; nlinarith
    have h_loc_10555 : 1 ≤ sc.G / sc.e := h_le_6322.trans (h1.trans le_rfl) |>.trans' continuous_matrix_eq
    have h2 : S ^ 10 ≤ (sc.G / sc.e) ^ 10 := pow_le_pow_left₀ hS0.le h1 10
    have h3 : (sc.G / sc.e) ^ 10 ≤ (sc.G / sc.e) ^ 20 := pow_le_pow_right₀ h_loc_10555 (by norm_num)
    linarith [sc.bound_trans_eq]
  have hδ1 : 1 / S ≤ 1 := by rw [div_le_one hS0]; linarith
  have hδ : 1 / S ≤ M⁻¹ / 100 := by
    rw [div_le_iff₀ hS0, h_loc_17124]
    have : M⁻¹ * M = 1 := inv_mul_cancel₀ first_period_eq.ne'
    nlinarith
  obtain ⟨z, h_mem_1236, hz, h_loc_22551⟩ := uniform_bound_of_generated_algebra w.exists_bihomogeneous_coordinates sc.ω h_loc_2220 le_rfl hδ1 h_le_6322 h_le_6322 h_le_6322 h_le_6322 hΛ hyx h_loc_7969
  have h_lt_573 : dist z ((J (e.up ())).Y h_loc_6265 ⊞₂ (J (e.lo ())).Y normalization_eq) ≤ sc.e + sc.e + 1 / S := by
    calc dist z ((J (e.up ())).Y h_loc_6265 ⊞₂ (J (e.lo ())).Y normalization_eq) ≤
          dist z (yx ⊞₂ analytic_jet_coordinates) + dist (yx ⊞₂ analytic_jet_coordinates) ((J (e.up ())).Y h_loc_6265 ⊞₂ (J (e.lo ())).Y normalization_eq) := dist_triangle _ _ _
      _ ≤ 1 / S + (dist yx ((J (e.up ())).Y h_loc_6265) + dist analytic_jet_coordinates ((J (e.lo ())).Y normalization_eq)) :=
          add_le_add hz (dist_translate_scaled_sum _ _ _ _)
      _ ≤ sc.e + sc.e + 1 / S := by linarith
  refine ⟨fun R₁ D₁ hR₁ h_le_6526 => ?_, ?_⟩
  · rw [hY]
    refine ⟨z, h_mem_1236.mono ?_ ?_, ?_⟩
    · linarith
    · have h_le_7296 : Real.log sc.G ≤ sc.G := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
      have h_loc_3903 : Real.log sc.T ≤ sc.G := (Real.log_le_sub_one_of_pos adj_101).trans (by linarith)
      have h_le_6265 : Real.log S ≤ ((c₁ : ℝ) + 3) * sc.G := by
        rw [h_loc_17124, Real.log_mul (by linarith) first_period_eq.ne', h_arg_5284, Real.log_pow]
        push_cast
        have h1 : ((c₁ : ℝ) + 2) * Real.log sc.T ≤ ((c₁ : ℝ) + 2) * sc.G :=
          mul_le_mul_of_nonneg_left h_loc_3903 (by positivity)
        linarith
      have hlo_200 : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
      have hc3 : (0 : ℝ) ≤ (c₁ : ℝ) + 3 := by positivity
      have shifted_commutator_sandwich_eq_zero : 10 ^ 4 * (sc.G + sc.G + 1) * Real.log S ≤ 10 ^ 4 * (3 * sc.G) * (((c₁ : ℝ) + 3) * sc.G) := by
        apply mul_le_mul _ h_le_6265 hlo_200 (by positivity)
        linarith
      have mul_106 : sc.G + sc.G ≤ ((c₁ : ℝ) + 3) * sc.G ^ 2 := by
        have h1 : sc.G ≤ sc.G ^ 2 := by nlinarith
        have h2 : 3 * sc.G ^ 2 ≤ ((c₁ : ℝ) + 3) * sc.G ^ 2 :=
          mul_le_mul_of_nonneg_right (by linarith [hc3, (Nat.cast_nonneg c₁ : (0 : ℝ) ≤ c₁)]) (by positivity)
        linarith
      have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : 10 ^ 4 * (3 * sc.G) * (((c₁ : ℝ) + 3) * sc.G) = 3 * 10 ^ 4 * (((c₁ : ℝ) + 3) * sc.G ^ 2) := by ring
      have scaled_product_le_scaled_sq : 10 ^ 6 * ((c₁ : ℝ) + 3) * sc.G ^ 2 = 10 ^ 6 * (((c₁ : ℝ) + 3) * sc.G ^ 2) := by ring
      have connected_invariant_open_comparison : 0 ≤ ((c₁ : ℝ) + 3) * sc.G ^ 2 := by positivity
      linarith
    · linarith
  ·
    set τ' : ℝ := 3 * (M ^ 4)⁻¹ with h_arg_1740
    have hττ' : sc.τ ≤ τ' := by
      rw [h_arg_1740]
      have : 0 ≤ (M ^ 4)⁻¹ := by positivity
      linarith
    have h_le_3925 : M⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    have hτ2 : 2 * τ' ≤ 1 := by rw [h_arg_1740]; linarith
    have hP0 : ∀ P ∈ sc.ω.S, (0 : ℝ) < ((P : ℕ) : ℝ) := fun P _ => by exact_mod_cast P.prop.pos
    have h_loc_19448 : ∀ P ∈ sc.ω.S, ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := fun P hP =>
      pow_le_pow_left₀ (hP0 P hP).le (sc.exists_computable_growth_exponent P hP).2 _
    have hq : ∀ (Q : ℕ) [NeZero Q], 10 * sc.Y ^ sc.n ≤ sc.τ * Q →
        ∀ P ∈ sc.ω.S, ((P : ℕ) : ℝ) ^ sc.n / Q ≤ sc.τ := by
      intro Q _ hQ P hP
      rw [div_le_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q))]
      linarith [h_loc_19448 P hP, pow_nonneg (hP0 P hP).le sc.n]
    have hh : ∀ P ∈ sc.ω.S, (sc.n : ℝ) * Real.log P ≤ sc.T := by
      intro P hP
      have h1 : Real.log ((P : ℕ) : ℝ) ≤ Real.log sc.Y := Real.log_le_log (hP0 P hP) (sc.exists_computable_growth_exponent P hP).2
      exact (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)).trans sc.log_bound_eq
    obtain ⟨h_loc_22690, h_loc_3793⟩ := FlatUltrafilterModel.EquivariantApproximation.indexed_presentation_estimate w (J (e.up ())).toEquivariantApproximation (J (e.up ())).concatenate_intervals (J (e.up ())).le_one
      hττ' hτ2 (hq _ (J (e.up ())).hat) hh
    obtain ⟨monomial_ideal, h_loc_1392⟩ := FlatUltrafilterModel.EquivariantApproximation.indexed_presentation_estimate w (J (e.lo ())).toEquivariantApproximation (J (e.lo ())).concatenate_intervals (J (e.lo ())).le_one
      hττ' hτ2 (hq _ (J (e.lo ())).hat) hh
    have h_le_634 := h_loc_22690.names h_loc_6265 h_loc_20584
    have h_loc_6076 := monomial_ideal.names normalization_eq h_loc_4242
    rw [h_loc_3793] at h_le_634
    rw [h_loc_1392] at h_loc_6076
    have hk := inverse_quartic_error_le hT hM1
    have szp_100 := indexed_polynomial_family_parameter_condition.hol_101.eve_100 sc.ω (indexed_polynomial_family_parameter_condition.hol_101.eve_100 sc.ω h_le_634 h_loc_6076) h_loc_22551
    refine indexed_polynomial_family_parameter_condition.hol_101.mono sc.ω szp_100 (by linarith) ?_
    rintro P - ⟨⟨hx, hy⟩, coordinate_height_bound_one, -⟩ E ⟨h_loc_22855, h_arg_6789⟩
    have : Fact (P : ℕ).Prime := ⟨P.2⟩
    set der_111 : characteristic_locus → ZMod ((P : ℕ) ^ sc.n) := fun ω => E (e.up ()) ω + ((u : ℤ) : ZMod ((P : ℕ) ^ sc.n)) *
      E (e.lo ()) ω with h_arg_12698
    have eva_108 : e.up () ≠ e.lo () := fun h => by simpa using e.injective h
    have h_loc_17676 : siegel_uniformization_1 der_111 := by
      let f : (σ → ZMod ((P : ℕ) ^ sc.n)) →+ ZMod ((P : ℕ) ^ sc.n) :=
        { toFun := fun X => X (e.up ()) + ((u : ℤ) : ZMod ((P : ℕ) ^ sc.n)) * X (e.lo ())
          map_zero' := by simp
          map_add' := fun X X' => by simp only [Pi.add_apply]; ring }
      have hf : padic_coefficient_condition f := prime_condition_of_surjective f (fun y => ⟨Function.update 0 (e.up ()) y, by simp [f, Function.update_of_ne eva_108.symm]⟩)
      exact h_loc_22855.comp hf
    have h_loc_1116 : siegel_uniformization_1 (E (e.lo ())) := siegel_uniformization_coord h_loc_22855 (e.lo ())
    have h_loc_19940 : thi_100 (fun o => der_111 o ≠ derivation_residue_set _ (exists_uniform_adjoint_residual_bound h_loc_6265) o) ≤ τ' := by
      calc thi_100 (fun o => der_111 o ≠ derivation_residue_set _ (exists_uniform_adjoint_residual_bound h_loc_6265) o) ≤
            thi_100 (fun o => (E (e.up ()) o ≠ derivation_residue_set _ (exists_uniform_adjoint_residual_bound fun o => B o (e.up ())) o ∨
              E (e.lo ()) o ≠ derivation_residue_set _ (exists_uniform_adjoint_residual_bound fun o => B o (e.lo ())) o) ∨
              ((e.finite_polynomial_system_estimate u (B o) (e.up ())).val : ℤ) ≠
                ((B o (e.up ())).val : ℤ) + u * ((B o (e.lo ())).val : ℤ)) := by
            refine event_measure_le_of_imp fun o h => ?_
            by_contra hn
            simp only [not_or, not_not] at hn
            obtain ⟨⟨h1, h2⟩, h3⟩ := hn
            apply h
            simp only [h_arg_12698, h_arg_5177, derivation_residue_set, exists_uniform_adjoint_residual_bound] at h1 h2 ⊢
            rw [h1, h2, h3]
            push_cast
            ring
        _ ≤ (sc.τ + sc.τ) + (sc.T ^ c)⁻¹ :=
            (frame_matrix_apply_add _ _).trans (add_le_add ((frame_matrix_apply_add _ _).trans (add_le_add (h_arg_6789 _) (h_arg_6789 _)))
              (endpoint_box_bound e h_loc_1420 hu weight_difference_bound hB))
        _ ≤ τ' := by
            have : (sc.T ^ c)⁻¹ ≤ (M ^ 4)⁻¹ := inv_anti₀ (by positivity) hme_102
            rw [h_arg_1740]; linarith
    have hxE := hx der_111 ⟨h_loc_17676, h_loc_19940⟩
    have definable_irreducible_chart_criterion := hy (E (e.lo ())) ⟨h_loc_1116, (h_arg_6789 (e.lo ())).trans hττ'⟩
    have d1 : dist (w.A.map_105 P ((J (e.up ())).Y h_loc_6265 ⊞₂ (J (e.lo ())).Y normalization_eq)) (w.A.map_105 P z) ≤
        sc.e + sc.e + 1 / S := by
      refine (w.dist_residue_map_le_1 P _ _).trans ?_
      rw [dist_comm]; exact h_lt_573
    have d3 : dist (w.A.map_105 P yx ⊞₂ w.A.map_105 P analytic_jet_coordinates)
        (w.A.map_105 P ((J (e.up ())).Y h_loc_6265) ⊞₂ w.A.map_105 P ((J (e.lo ())).Y normalization_eq)) ≤ sc.e + sc.e :=
      (dist_translate_scaled_sum _ _ _ _).trans (add_le_add ((w.dist_residue_map_le_1 P _ _).trans hdx) ((w.dist_residue_map_le_1 P _ _).trans hdy))
    have analytic_complexity_bound : dist (w.A.map_105 P ((J (e.up ())).Y h_loc_6265) ⊞₂ w.A.map_105 P ((J (e.lo ())).Y normalization_eq))
        (w.con_100 P sc.n (st (e.up ())) der_111 ⊞₂ w.con_100 P sc.n (st (e.lo ())) (E (e.lo ()))) ≤
        (sc.e + 4 * int_to_lex_product (2 * τ') sc.T) + (sc.e + 4 * int_to_lex_product (2 * τ') sc.T) :=
      (dist_translate_scaled_sum _ _ _ _).trans (add_le_add hxE definable_irreducible_chart_criterion)
    have d := dist_triangle4 (w.A.map_105 P ((J (e.up ())).Y h_loc_6265 ⊞₂ (J (e.lo ())).Y normalization_eq)) (w.A.map_105 P z)
      (w.A.map_105 P yx ⊞₂ w.A.map_105 P analytic_jet_coordinates) (w.con_100 P sc.n (st (e.up ())) der_111 ⊞₂ w.con_100 P sc.n (st (e.lo ())) (E (e.lo ())))
    have h_loc_793 := dist_triangle (w.A.map_105 P yx ⊞₂ w.A.map_105 P analytic_jet_coordinates)
      (w.A.map_105 P ((J (e.up ())).Y h_loc_6265) ⊞₂ w.A.map_105 P ((J (e.lo ())).Y normalization_eq))
      (w.con_100 P sc.n (st (e.up ())) der_111 ⊞₂ w.con_100 P sc.n (st (e.lo ())) (E (e.lo ())))
    have h_ne_zero_831 : int_to_lex_product (2 * τ') sc.T ≤ M⁻¹ / 2 := by rw [h_arg_1740]; exact hk
    have hdist : dist (w.A.map_105 P ((J (e.up ())).Y h_loc_6265 ⊞₂ (J (e.lo ())).Y normalization_eq))
        (w.con_100 P sc.n (st (e.up ())) der_111 ⊞₂ w.con_100 P sc.n (st (e.lo ())) (E (e.lo ()))) ≤ t := by
      linarith
    rw [hY]
    refine ⟨hdist, ?_⟩
    have h_loc_3572 : paired_integrals_eq_diagonal ((w.A.res P).M.Sub Unit) = 1 := Ari_102.PrimeLocalAnalysis.SiegelGeneratorStep.pairing_singleton_eq_integral (w.A.res P)
    have hm := Ari_102.Mri_100.abs_sub_le_dist_of_normalized h_loc_3572 (w.A.map_105 P ((J (e.up ())).Y h_loc_6265 ⊞₂ (J (e.lo ())).Y normalization_eq))
      (w.con_100 P sc.n (st (e.up ())) der_111 ⊞₂ w.con_100 P sc.n (st (e.lo ())) (E (e.lo ())))
    rw [(residue_map_preserves_invariants P _).1, Ari_102.Mri_100.filtration_sum_projection, (J (e.up ())).mean h_loc_6265 h_loc_20584, (J (e.lo ())).mean normalization_eq h_loc_4242, add_zero,
      zero_sub, abs_neg] at hm
    exact hm.trans hdist

end ExtendedRiemannHypothesis_1.BlockNormalForm.PrimeBlockMeasure
