module
public import P.ProductBoxFamily_M54296
public import P.LargeScaleUniformEstimate_M53687
public import P.ProfileSelfLe_M68962

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.BlockNormalForm.IntegrableBound

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.BlockNormalForm ExtendedRiemannHypothesis_1.BlockNormalForm.FiniteMeasure_2

theorem prime_projection_profile_comparison {m n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : nonnegative_function_family_bound m a) (h1 : ∀ j μ, a j μ ≤ 1) {lo hi : ℝ}
    (hlo : 0 < lo) (hlh : lo ≤ hi) (hs : ∀ j μ, a j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) :
    profile_comparison n a a ≤ m * Real.log (hi / lo) := by
  have hL : 0 ≤ Real.log (hi / lo) := Real.log_nonneg (by rw [le_div_iff₀ hlo]; linarith)
  have key : ∀ j, ∫ μ in Set.Ioi (0 : ℝ), (a j μ : ℝ) * a j μ / μ ≤ Real.log (hi / lo) := by
    intro j
    have hg : Integrable ((Set.Icc lo hi).indicator fun μ => μ⁻¹) (volume.restrict (Set.Ioi 0)) := by
      refine (IntegrableOn.integrable_indicator ?_ measurableSet_Icc).restrict
      exact (continuousOn_inv₀.mono fun μ (hμ : μ ∈ Set.Icc lo hi) =>
        (ne_of_gt (lt_of_lt_of_le hlo hμ.1))).integrableOn_Icc
    calc ∫ μ in Set.Ioi (0 : ℝ), (a j μ : ℝ) * a j μ / μ
        ≤ ∫ μ in Set.Ioi (0 : ℝ), (Set.Icc lo hi).indicator (fun μ => μ⁻¹) μ := by
          refine integral_mono_of_nonneg ?_ hg ?_
          · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun μ hμ => ?_)
            exact div_nonneg (mul_nonneg (a j μ).2 (a j μ).2) (le_of_lt hμ)
          · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun μ hμ => ?_)
            by_cases h : a j μ = 0
            · simp only [h, NNReal.coe_zero, zero_mul, zero_div]
              exact Set.indicator_nonneg (fun x hx => inv_nonneg.2 (le_trans hlo.le hx.1)) μ
            · dsimp only
              rw [Set.indicator_of_mem (show μ ∈ Set.Icc lo hi from hs j μ h)]
              have hμ0 : (0 : ℝ) < μ := hμ
              have harnack_imaginary_part : (a j μ : ℝ) ≤ 1 := by exact_mod_cast h1 j μ
              rw [div_eq_mul_inv]
              calc (a j μ : ℝ) * a j μ * μ⁻¹ ≤ 1 * 1 * μ⁻¹ := by
                    gcongr
                _ = μ⁻¹ := by ring
      _ = Real.log (hi / lo) := by
          rw [setIntegral_indicator measurableSet_Icc,
            show Set.Ioi (0 : ℝ) ∩ Set.Icc lo hi = Set.Icc lo hi from
              Set.inter_eq_right.mpr fun μ hμ => lt_of_lt_of_le hlo hμ.1, integral_Icc_eq_integral_Ioc,
            ← intervalIntegral.integral_of_le hlh, integral_inv_of_pos hlo (lt_of_lt_of_le hlo hlh)]
  have zero : ∀ j, m ≤ j → ∫ μ in Set.Ioi (0 : ℝ), (a j μ : ℝ) * a j μ / μ = 0 := by
    intro j hj
    simp [ha.2.2.2 j hj]
  unfold profile_comparison
  rcases le_or_gt n m with hnm | hmn
  · calc ∑ j ∈ Finset.range n, ∫ μ in Set.Ioi (0 : ℝ), (a j μ : ℝ) * a j μ / μ
        ≤ ∑ _j ∈ Finset.range n, Real.log (hi / lo) := Finset.sum_le_sum fun j _ => key j
      _ = n * Real.log (hi / lo) := by simp
      _ ≤ m * Real.log (hi / lo) := mul_le_mul_of_nonneg_right (by exact_mod_cast hnm) hL
  · rw [← Finset.sum_subset (Finset.range_mono hmn.le) fun j _ hj => zero j (by simpa using hj)]
    calc ∑ j ∈ Finset.range m, ∫ μ in Set.Ioi (0 : ℝ), (a j μ : ℝ) * a j μ / μ
        ≤ ∑ _j ∈ Finset.range m, Real.log (hi / lo) := Finset.sum_le_sum fun j _ => key j
      _ = m * Real.log (hi / lo) := by simp

theorem invariant_pair_family_bound_2 {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {σ : Type} [Fintype σ] [DecidableEq σ] {Q : σ → ℕ}
    [∀ α, NeZero (Q α)] {st : σ → ℕ → ℝ → ℝ≥0} {m : ℕ} {lo hi : ℝ} (J : ∀ α, w.InvariantPairApproximation sc (Q α) (st α))
    (hst : ∀ α, nonnegative_function_family_bound m (st α)) (h1 : ∀ α j μ, st α j μ ≤ 1)
    (hs : ∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) (hhi : hi ≤ 19 / 10 * lo) (hlo : 0 < lo) (hlh : lo ≤ hi)
    (he : 100 * sc.e * sc.T ≤ 1) (V : characteristic_locus → Box Q) (hV : siegel_uniformization_1 V) :
    isi_100 ((Inv_100.wei_100 fun α => (J α).toEquivariantApproximation.toInv_100).Y V) ^ 2 ≤ Fintype.card σ * ((m : ℝ) + 1) := by
  have hBc := (joint_iff_marginals_and_independence (E := fun α ω => V ω α)).1 hV
  have h_mem_952 : ∀ α, (J α).toEquivariantApproximation.toInv_100.Y (fun o => V o α) ∈ parameter_fiber_set w.A (fun o => V o α) :=
    fun α => ⟨(J α).toEquivariantApproximation.toInv_100.fix _ (hBc.1 α), (J α).toEquivariantApproximation.toInv_100.mean _ (hBc.1 α)⟩
  have P : isi_100 ((Inv_100.wei_100 fun α => (J α).toEquivariantApproximation.toInv_100).Y V) ^ 2 =
      ∑ α, isi_100 ((J α).toEquivariantApproximation.toInv_100.Y fun o => V o α) ^ 2 := by
    rw [← pairing_self_eq_norm_sq]
    simp only [← pairing_self_eq_norm_sq]
    exact prime_power_residue_family_condition.FiniteMeasureSum_3.joint_fiber_pairing hBc.2 h_mem_952 h_mem_952
  have h_loc_19966 : Real.log (hi / lo) ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (div_pos (lt_of_lt_of_le hlo hlh) hlo)
    have h2 : hi / lo ≤ 19 / 10 := by rw [div_le_iff₀ hlo]; linarith
    linarith
  have theta_addition_condition_of_plane_curve : ∀ α, isi_100 ((J α).toEquivariantApproximation.toInv_100.Y fun o => V o α) ^ 2 ≤ (m : ℝ) + 1 := by
    intro α
    have e1 : isi_100 ((J α).toEquivariantApproximation.toInv_100.Y fun o => V o α) ^ 2 - profile_comparison sc.n (st α) (st α) ≤
        100 * sc.e * sc.T := (abs_le.1 (com_125.FlatUltrafilterModel.InvariantPairApproximation.abs_sq_sub_profile_le w (J α) (hBc.1 α))).2
    have e2 := prime_projection_profile_comparison (n := sc.n) (hst α) (h1 α) hlo hlh (hs α)
    have spe_100 : (m : ℝ) * Real.log (hi / lo) ≤ m := by
      have := mul_le_mul_of_nonneg_left h_loc_19966 (Nat.cast_nonneg (α := ℝ) m)
      linarith
    linarith
  rw [P]
  calc ∑ α, isi_100 ((J α).toEquivariantApproximation.toInv_100.Y fun o => V o α) ^ 2 ≤ ∑ _α : σ, ((m : ℝ) + 1) :=
        Finset.sum_le_sum fun α _ => theta_addition_condition_of_plane_curve α
    _ = Fintype.card σ * ((m : ℝ) + 1) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem norm_add_sq_le {X : Type*} [MetricSpace X] [MetricCone X] [Had_100 X] (x y : X) :
    isi_100 (x ⊞₂ y) ^ 2 ≤ 2 * isi_100 x ^ 2 + 2 * isi_100 y ^ 2 := by
  rw [norm_add_sq_1]
  have h := le_abs_self (matrix_family_bilinear_form x y)
  have h' := abs_bilinear_form_le_1 x y
  nlinarith [sq_nonneg (isi_100 x - isi_100 y)]

theorem uniform_entropy_eq_sum_log {σ : Type} [Fintype σ] [DecidableEq σ] {Q : σ → ℕ} [∀ α, NeZero (Q α)] {B : characteristic_locus → Box Q}
    (hB : siegel_uniformization_1 B) : H B = ∑ α, Real.log (Q α) := by
  rw [siegel_uniformization_1.H hB, Fintype.card_pi]
  simp only [ZMod.card]
  push_cast
  exact Real.log_prod fun α _ => Nat.cast_ne_zero.mpr (NeZero.ne (Q α))

theorem exists_uniform_scale_threshold (hS : galois_field_measure_condition) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : com_125.FlatUltrafilterModel) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset), FiniteMeasureScaleBounds c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_arg_11590 σ : Type} [Fintype Pl] [Fintype h_arg_11590] [Fintype σ] [DecidableEq σ] (e : endpoint_order_condition Pl h_arg_11590 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      PrimeUltrascaleBounds c sc g e st m l L q₀ N Q H →
    ∀ (lo hi : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) → hi ≤ 19 / 10 * lo → lo ≤ hi → 1 ≤ lo →
    ∀ Θ : ℝ, (m : ℝ) ≤ Θ → (∀ α, Real.log (Q α) ≤ Θ) →
    ∀ (J : ∀ α, w.InvariantPairApproximation sc (Q α) (st α)) (u : ℤ), (|u| : ℝ) ≤ H →
    ∀ (B' : characteristic_locus → Box Q) (Z : characteristic_locus → Box N), siegel_uniformization_1 (exi_114 B' Z) →
      isi_100 ((siegel_family_product e (fun α => (J α).toEquivariantApproximation.toInv_100) u).Y (fun o => combine_residue_families_1 (B' o) (Z o))) ^ 2 ≤
              4 * Fintype.card σ * (m + Θ + 1) ∧
        isi_100 ((product_box_family e (fun α => (J α).toEquivariantApproximation.toInv_100) u N).Y (exi_114 B' Z)) ^ 2 ≤ 4 * Fintype.card σ * (m + Θ + 1) ∧
        isi_100 (witt_lift_matrix_condition w.A.toNormalizedMeasureAction (reindex_box_coordinates e Z) ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction (reindex_box_coordinates e B')) ^ 2 ≤
          4 * Fintype.card σ * (m + Θ + 1) := by
  refine ⟨2, fun c hc w sc g hR _ => ?_⟩
  intro Pl h_arg_11590 σ _ _ _ _ e st m l L q₀ N Q _ _ H hCS lo hi hsupp hhi hlh h_le_1780 Θ h_loc_10017 h_arg_12993 J u _ B' Z h_mem_481
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have adj_101 : (0 : ℝ) < sc.T := by linarith
  have he : 100 * sc.e * sc.T ≤ 1 := by
    have h1 : sc.e ≤ (sc.T ^ c)⁻¹ := hR.1.1
    have h2 : sc.T ^ 2 ≤ sc.T ^ c := pow_le_pow_right₀ (by linarith) hc
    have h3 : (sc.T ^ c)⁻¹ ≤ (sc.T ^ 2)⁻¹ := inv_anti₀ (by positivity) h2
    have h4 : sc.e * sc.T ≤ sc.T⁻¹ := by
      calc sc.e * sc.T ≤ (sc.T ^ 2)⁻¹ * sc.T := mul_le_mul_of_nonneg_right (h1.trans h3) adj_101.le
        _ = sc.T⁻¹ := by field_simp
    have h5 : sc.T⁻¹ ≤ 1 / 100 := by rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hT
    linarith
  have h_le_6533 : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
  have h_le_3767 : 0 ≤ Θ := le_trans (Nat.cast_nonneg _) h_loc_10017
  have hlo : (0 : ℝ) < lo := by linarith
  have hX1 : siegel_uniformization_1 fun o => combine_residue_families_1 (B' o) (Z o) := siegel_uniformization_1.comp h_mem_481 combine_residue_coordinates_spec
  have hV : siegel_uniformization_1 fun o => e.finite_polynomial_system_estimate u (combine_residue_families_1 (B' o) (Z o)) := siegel_uniformization_1.comp hX1 (e.prime_system_estimate u)
  have h_loc_11213 : isi_100 ((siegel_family_product e (fun α => (J α).toEquivariantApproximation.toInv_100) u).Y (fun o => combine_residue_families_1 (B' o) (Z o))) ^ 2 ≤
      Fintype.card σ * ((m : ℝ) + 1) :=
    invariant_pair_family_bound_2 J hCS.concatenate_intervals hCS.le_one hsupp hhi hlo hlh he _ hV
  have hB' : siegel_uniformization_1 B' := Ari_102.PrimeLocalAnalysis.FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 h_mem_481
  have int_109 : siegel_uniformization_1 Z := Ari_102.PrimeLocalAnalysis.FiniteMeasureModels.uniformization_right h_mem_481
  have hQs : ∑ α, Real.log (Q α) ≤ Fintype.card σ * Θ := by
    calc ∑ α, Real.log (Q α) ≤ ∑ _α : σ, Θ := Finset.sum_le_sum fun α _ => h_arg_12993 α
      _ = Fintype.card σ * Θ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h_loc_1709 : ∀ α, Real.log (N α) ≤ Real.log (Q α) := by
    intro α
    have lie_103 : (0 : ℝ) < N α := Nat.cast_pos.mpr (NeZero.pos _)
    have hme_102 : (1 : ℝ) ≤ sc.T ^ c := one_le_pow₀ (by linarith)
    have := hCS.hundred_le_Q α
    exact Real.log_le_log lie_103 (by nlinarith)
  have h_mem_1729 : ∑ α, Real.log (N α) ≤ Fintype.card σ * Θ :=
    (Finset.sum_le_sum fun α _ => h_loc_1709 α).trans hQs
  have h_loc_22305 : isi_100 (witt_lift_matrix_condition w.A.toNormalizedMeasureAction B') ^ 2 ≤ Fintype.card σ * Θ := by
    rw [local_value_sq_eq hB'.1, uniform_entropy_eq_sum_log hB']
    exact hQs
  have hp1 := mul_nonneg h_le_6533 (Nat.cast_nonneg (α := ℝ) m)
  have hp2 := mul_nonneg h_le_6533 h_le_3767
  refine ⟨?_, ?_, ?_⟩
  · nlinarith
  ·
    have hsum := norm_add_sq_le ((siegel_family_product e (fun α => (J α).toEquivariantApproximation.toInv_100) u).Y (fun o => combine_residue_families_1 (B' o) (Z o)))
      ((1 : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction B')
    rw [one_smul] at hsum
    have hY : (product_box_family e (fun α => (J α).toEquivariantApproximation.toInv_100) u N).Y (exi_114 B' Z) =
        (siegel_family_product e (fun α => (J α).toEquivariantApproximation.toInv_100) u).Y (fun o => combine_residue_families_1 (B' o) (Z o)) ⊞₂
          (1 : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction B' := rfl
    rw [hY, one_smul]
    linarith
  ·
    have h_linIndep_9 : observable_relation (reindex_box_coordinates e Z) Z := fun ω ω' h => by
      funext x
      simp only [reindex_box_coordinates, h]
    have hfB : observable_relation (reindex_box_coordinates e B') B' := fun ω ω' h => by
      funext x
      simp only [reindex_box_coordinates, h]
    have h1 : isi_100 (witt_lift_matrix_condition w.A.toNormalizedMeasureAction (reindex_box_coordinates e Z)) ^ 2 ≤ Fintype.card σ * Θ := by
      rw [local_value_sq_eq (Loc.smooth_curve_pair_function int_109.1 h_linIndep_9)]
      exact (entropy_le_of_observable int_109.1 h_linIndep_9).trans (by rw [uniform_entropy_eq_sum_log int_109]; exact h_mem_1729)
    have h2 : isi_100 (witt_lift_matrix_condition w.A.toNormalizedMeasureAction (reindex_box_coordinates e B')) ^ 2 ≤ Fintype.card σ * Θ := by
      rw [local_value_sq_eq (Loc.smooth_curve_pair_function hB'.1 hfB)]
      exact (entropy_le_of_observable hB'.1 hfB).trans (by rw [uniform_entropy_eq_sum_log hB']; exact hQs)
    have h3 := norm_add_sq_le (witt_lift_matrix_condition w.A.toNormalizedMeasureAction (reindex_box_coordinates e Z)) (witt_lift_matrix_condition w.A.toNormalizedMeasureAction (reindex_box_coordinates e B'))
    linarith

end ExtendedRiemannHypothesis_1.BlockNormalForm.IntegrableBound
