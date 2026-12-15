module

public import P.NormLeLatticeWeightProduct_M63463
public import P.ComplexPairingRealSmul_M63710
public import P.AnalyticOrderPoissonBound_M23278
public import P.SqAddSqPos_M71923
public import P.SeparatedCentersContinuousBound_M03918
public import Mathlib.MeasureTheory.Group.LIntegral
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

namespace ExtendedRiemannHypothesis_1.AnalyticMeasure_2

open Complex MeasureTheory

variable {G : Type*} [Group G] [Fintype G] {sh : G → ℕ → ℝ}

theorem exists_disjoint_peak_radius {γ r : ℝ} (hr : 0 < r) (hγ : γ ≠ 0 → 3 * r ≤ |γ|) :
    ∀ c ∈ ({0, γ, -γ} : Finset ℝ), ∀ c' ∈ ({0, γ, -γ} : Finset ℝ), c ≠ c' → 2 * r < |c - c'| := by
  intro c hc c' hc' eva_108
  simp only [Finset.mem_insert, Finset.mem_singleton] at hc hc'
  rcases eq_or_ne γ 0 with h0 | h0
  · subst h0
    simp only [neg_zero, or_self] at hc hc'
    exact absurd (hc.trans hc'.symm) eva_108
  · have h3 := hγ h0
    have f1 : |0 - γ| = |γ| := by rw [zero_sub, abs_neg]
    have f2 : |0 - -γ| = |γ| := by rw [zero_sub, neg_neg]
    have map_ring_bifiltration_exp_mul_exp : |γ - 0| = |γ| := by rw [sub_zero]
    have lie_bracket_matrix_intertwine : |γ - -γ| = 2 * |γ| := by rw [sub_neg_eq_add, ← two_mul, abs_mul, abs_two]
    have bracket_eq_zero_of_fixed : |-γ - 0| = |γ| := by rw [sub_zero, abs_neg]
    have bracket_map_of_fixed_vector : |-γ - γ| = 2 * |γ| := by
      rw [show -γ - γ = -(2 * γ) by ring, abs_neg, abs_mul, abs_two]
    rcases hc with rfl | rfl | rfl <;> rcases hc' with rfl | rfl | rfl <;>
      first
        | exact absurd rfl eva_108
        | (simp only [f1, f2, map_ring_bifiltration_exp_mul_exp, lie_bracket_matrix_intertwine, bracket_eq_zero_of_fixed, bracket_map_of_fixed_vector]; linarith)

theorem log_two_le_integral_cutoff {u0 T : ℝ} (hu0 : 1 ≤ u0) (hT : u0 ≤ T) :
    Real.log 2 ≤ integral_cutoff u0 T := by
  unfold integral_cutoff
  have hpos : (0 : ℝ) < u0 := by linarith
  have h1 : (2 : ℝ) ≤ 1 + T / u0 := by
    have : 1 ≤ T / u0 := by rw [le_div_iff₀ hpos]; linarith
    linarith
  have h2 : Real.log 2 ≤ Real.log (1 + T / u0) := Real.log_le_log (by norm_num) h1
  have h3 : 0 ≤ Real.log (1 + T / u0) := (Real.log_nonneg (by norm_num)).trans h2
  nlinarith

set_option maxHeartbeats 800000 in
theorem target_integral_le_peak_sum (D : FiniteComplexExpansion sh) (γ : ℝ) {ψ : G → ℂ} (hψ : ∀ τ, ‖ψ τ‖ ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T u0 : ℝ, 1 ≤ u0 → u0 ≤ T →
      (∃ δ0 : ℝ, 0 < δ0 ∧ ∀ δ, 0 < δ → δ ≤ δ0 →
        D.expansion_error T δ (target γ ψ u0 T) ≤
          Real.pi * ∑ c ∈ ({0, γ, -γ} : Finset ℝ),
            (complex_function_pairing (D.exists_aeval_compatible_specialization c) (fun τ => truncated_transform_integrand T (target γ ψ u0 T τ) c)).re +
          C * (integral_cutoff u0 T + 1)) ∧
      ∀ δ, 0 < δ → δ ≤ 1 →
        D.expansion_error_measure T δ (target γ ψ u0 T) ≤ ENNReal.ofReal (C * integral_cutoff u0 T ^ 2) := by
  classical
  set S : Finset ℝ := {0, γ, -γ} with hS
  choose cusp_norm_bounds hrf Mf hMf using fun (k : D.idx) (c : ℝ) => analytic_order_poisson_bound D k c
  set X : ℝ := ∑ k, ∑ c ∈ S, 1 / cusp_norm_bounds k c with hX
  have hinv : ∀ k c, 0 ≤ 1 / cusp_norm_bounds k c := fun k c => (one_div_pos.2 (hrf k c)).le
  have h_loc_24386 : 0 ≤ X := Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun c _ => hinv k c
  set ρ : ℝ := if γ = 0 then 1 else |γ| / 3 with h_arg_4263
  have hρ : 0 < ρ := by
    rw [h_arg_4263]
    split_ifs with h
    · norm_num
    · exact div_pos (abs_pos.2 h) (by norm_num)
  set r : ℝ := min (min 1 ρ) (1 / (1 + X)) with h_arg_1849
  have hr0 : 0 < r := lt_min (lt_min one_pos hρ) (by positivity)
  have hr1 : r ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have h_lt_894 : r ≤ ρ := (min_le_left _ _).trans (min_le_right _ _)
  have h_le_7953 : ∀ k, ∀ c ∈ S, r ≤ cusp_norm_bounds k c := by
    intro k c hc
    have h1 : 1 / cusp_norm_bounds k c ≤ X :=
      (Finset.single_le_sum (f := fun c => 1 / cusp_norm_bounds k c) (fun c _ => hinv k c) hc).trans
        (Finset.single_le_sum (f := fun k => ∑ c ∈ S, 1 / cusp_norm_bounds k c)
          (fun k _ => Finset.sum_nonneg fun c _ => hinv k c) (Finset.mem_univ k))
    have hpos := hrf k c
    have h2 : 1 / (1 + X) ≤ cusp_norm_bounds k c := by
      rw [div_le_iff₀ (by positivity)]
      rw [div_le_iff₀ hpos] at h1
      nlinarith
    exact (min_le_right _ _).trans h2
  set M : ℝ := ∑ k, ∑ c ∈ S, |Mf k c| with h_arg_10869
  have first_period_eq : 0 ≤ M := Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun c _ => abs_nonneg _
  have h_le_8497 : ∀ k, ∀ c ∈ S, Mf k c ≤ M := by
    intro k c hc
    exact (le_abs_self _).trans ((Finset.single_le_sum (f := fun c => |Mf k c|)
      (fun c _ => abs_nonneg _) hc).trans (Finset.single_le_sum
        (f := fun k => ∑ c ∈ S, |Mf k c|) (fun k _ => Finset.sum_nonneg fun c _ => abs_nonneg _)
        (Finset.mem_univ k)))
  have hsep : ∀ c ∈ S, ∀ c' ∈ S, c ≠ c' → 2 * r < |c - c'| := by
    refine exists_disjoint_peak_radius hr0 fun h => ?_
    have : ρ = |γ| / 3 := by rw [h_arg_4263, if_neg h]
    linarith
  obtain ⟨OrthogonalParitySystem, h_arg_14198, h_le_350⟩ := shifted_cauchy_integral_bound D γ
  set n : ℝ := (Fintype.card G : ℝ) with hn
  have form_nonneg_of_mem : 0 ≤ n := Nat.cast_nonneg _
  set A : ℝ := D.complex_expansion_weight with hA
  have h_ne_zero_861 : 0 ≤ A := Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun σ _ => norm_nonneg _
  set K : ℝ := (Fintype.card D.idx : ℝ) with hK
  have hK0 : 0 ≤ K := Nat.cast_nonneg _
  have integral_finset : 0 ≤ A * (72 * n * M + 24 * n * OrthogonalParitySystem / r ^ 2) := by positivity
  have finite_group_eq : 0 ≤ K * (60 * n * OrthogonalParitySystem) := by positivity
  refine ⟨A * (72 * n * M + 24 * n * OrthogonalParitySystem / r ^ 2) + 1 + K * (60 * n * OrthogonalParitySystem), by linarith,
    fun T u0 hu0 hT => ?_⟩
  have h_loc_19033 : 0 < u0 := by linarith
  have adj_101 : 0 ≤ T := by linarith
  set B : ℝ := integral_cutoff u0 T with h_arg_8588
  have h_loc_5694 : Real.log 2 ≤ B := log_two_le_integral_cutoff hu0 hT
  have h_lt_235 : 2 / 3 ≤ B := by linarith [Real.log_two_gt_d9]
  have hB0 : 0 ≤ B := by linarith
  set F : G → ℝ → ℝ := target γ ψ u0 T with h_arg_6082
  have hFc : ∀ τ, Continuous (truncated_transform_integrand T (F τ)) := continuous_target_transform γ ψ h_loc_19033 adj_101
  set N : ℝ → ℝ := fun t => ∑ τ : G, ‖truncated_transform_integrand T (F τ) t‖ ^ 2 with h_arg_2983
  have h_le_2560 : Continuous N := continuous_finset_sum _ fun τ _ => ((hFc τ).norm).pow 2
  have lie_103 : ∀ t, 0 ≤ N t := fun t => Finset.sum_nonneg fun τ _ => sq_nonneg _
  set g : ℝ → ℝ := fun t => 1 / (1 + t ^ 2) + 1 / (1 + (t + γ) ^ 2) + 1 / (1 + (t - γ) ^ 2)
    with h_arg_10410
  have h_loc_19305 : ∀ t, N t ≤ 3 * n * (2 * (B ^ 2 + 4)) * g t := by
    intro t
    refine (frequency_sum_norm_sq_le hψ h_loc_19033 adj_101 t).trans ?_
    have h1 := frequency_kernel_norm_sq_le h_loc_19033 adj_101 t
    have h2 := frequency_kernel_norm_sq_le h_loc_19033 adj_101 (t + γ)
    have h3 := frequency_kernel_norm_sq_le h_loc_19033 adj_101 (t - γ)
    have h_loc_12458 : 0 ≤ 3 * n := by positivity
    calc 3 * n * (‖frequency_kernel u0 T t‖ ^ 2 + ‖frequency_kernel u0 T (t + γ)‖ ^ 2 +
          ‖frequency_kernel u0 T (t - γ)‖ ^ 2) ≤ 3 * n * (2 * (B ^ 2 + 4) / (1 + t ^ 2) +
          2 * (B ^ 2 + 4) / (1 + (t + γ) ^ 2) + 2 * (B ^ 2 + 4) / (1 + (t - γ) ^ 2)) := by
          gcongr
      _ = _ := by simp only [h_arg_10410]; ring
  have h_le_4065 : ∀ t, (∀ c ∈ S, r < |t - c|) → N t ≤ 3 * n * (8 / r ^ 2) * g t := by
    intro t ht
    have h0 := ht 0 (by rw [hS]; simp)
    have h1 := ht (-γ) (by rw [hS]; simp)
    have h2 := ht γ (by rw [hS]; simp)
    rw [sub_zero] at h0
    rw [sub_neg_eq_add] at h1
    refine (frequency_sum_norm_sq_le hψ h_loc_19033 adj_101 t).trans ?_
    have e1 := frequency_kernel_decay_away_from_zero h_loc_19033 adj_101 hr0 hr1 h0.le
    have e2 := frequency_kernel_decay_away_from_zero h_loc_19033 adj_101 hr0 hr1 h1.le
    have spe_100 := frequency_kernel_decay_away_from_zero h_loc_19033 adj_101 hr0 hr1 h2.le
    have h_loc_12458 : 0 ≤ 3 * n := by positivity
    calc 3 * n * (‖frequency_kernel u0 T t‖ ^ 2 + ‖frequency_kernel u0 T (t + γ)‖ ^ 2 +
          ‖frequency_kernel u0 T (t - γ)‖ ^ 2) ≤ 3 * n * (8 / r ^ 2 / (1 + t ^ 2) +
          8 / r ^ 2 / (1 + (t + γ) ^ 2) + 8 / r ^ 2 / (1 + (t - γ) ^ 2)) := by
          gcongr
      _ = _ := by simp only [h_arg_10410]; ring
  have dedekind_bound_of_eliminant : Measurable fun t : ℝ => ENNReal.ofReal (‖frequency_kernel u0 T t‖ ^ 2) :=
    ((continuous_frequency_kernel h_loc_19033 adj_101).norm.pow 2).measurable.ennreal_ofReal
  have h_loc_17631 : ∫⁻ t, ENNReal.ofReal (N t) ≤ ENNReal.ofReal (72 * n * B) := by
    have h_loc_15624 : ∫⁻ t, ENNReal.ofReal (‖frequency_kernel u0 T (t + γ)‖ ^ 2) =
        ∫⁻ t, ENNReal.ofReal (‖frequency_kernel u0 T t‖ ^ 2) :=
      lintegral_add_right_eq_self (fun t => ENNReal.ofReal (‖frequency_kernel u0 T t‖ ^ 2)) γ
    have h_loc_2076 : ∫⁻ t, ENNReal.ofReal (‖frequency_kernel u0 T (t - γ)‖ ^ 2) =
        ∫⁻ t, ENNReal.ofReal (‖frequency_kernel u0 T t‖ ^ 2) :=
      lintegral_sub_right_eq_self (fun t => ENNReal.ofReal (‖frequency_kernel u0 T t‖ ^ 2)) γ
    have h_loc_1308 := lintegral_kernel_sq_le h_loc_19033 adj_101
    calc ∫⁻ t, ENNReal.ofReal (N t) ≤ ∫⁻ t, ENNReal.ofReal (3 * n) *
          (ENNReal.ofReal (‖frequency_kernel u0 T t‖ ^ 2) + ENNReal.ofReal (‖frequency_kernel u0 T (t + γ)‖ ^ 2) +
            ENNReal.ofReal (‖frequency_kernel u0 T (t - γ)‖ ^ 2)) := by
          refine lintegral_mono fun t => ?_
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          exact ENNReal.ofReal_le_ofReal (frequency_sum_norm_sq_le hψ h_loc_19033 adj_101 t)
      _ = ENNReal.ofReal (3 * n) * ((∫⁻ t, ENNReal.ofReal (‖frequency_kernel u0 T t‖ ^ 2)) +
          (∫⁻ t, ENNReal.ofReal (‖frequency_kernel u0 T (t + γ)‖ ^ 2)) +
          ∫⁻ t, ENNReal.ofReal (‖frequency_kernel u0 T (t - γ)‖ ^ 2)) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_add_left (f := fun t => ENNReal.ofReal (‖frequency_kernel u0 T t‖ ^ 2) +
              ENNReal.ofReal (‖frequency_kernel u0 T (t + γ)‖ ^ 2))
              (dedekind_bound_of_eliminant.add (dedekind_bound_of_eliminant.comp (measurable_id.add_const γ))),
            lintegral_add_left dedekind_bound_of_eliminant]
      _ ≤ ENNReal.ofReal (3 * n) * (ENNReal.ofReal (8 * B) + ENNReal.ofReal (8 * B) +
          ENNReal.ofReal (8 * B)) := by
          rw [h_loc_15624, h_loc_2076]
          gcongr
      _ = ENNReal.ofReal (72 * n * B) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          ring
  have h_loc_4672 : ∫⁻ t, ENNReal.ofReal (N t) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h_loc_17631
  have h_loc_14161 : ∀ k δ, 0 < δ → δ ≤ 1 → ∫⁻ t, ENNReal.ofReal (|D.weighted_norm_mul_le k δ t| * N t) ≤
      ENNReal.ofReal (3 * n * (2 * (B ^ 2 + 4)) * OrthogonalParitySystem) := by
    intro k δ hδ hδ1
    calc ∫⁻ t, ENNReal.ofReal (|D.weighted_norm_mul_le k δ t| * N t) ≤ ∫⁻ t,
          ENNReal.ofReal (3 * n * (2 * (B ^ 2 + 4))) *
            ENNReal.ofReal (|D.weighted_norm_mul_le k δ t| * g t) := by
          refine lintegral_mono fun t => ?_
          rw [← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have := mul_le_mul_of_nonneg_left (h_loc_19305 t) (abs_nonneg (D.weighted_norm_mul_le k δ t))
          linarith
      _ = ENNReal.ofReal (3 * n * (2 * (B ^ 2 + 4))) *
          ∫⁻ t, ENNReal.ofReal (|D.weighted_norm_mul_le k δ t| * g t) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (3 * n * (2 * (B ^ 2 + 4))) * ENNReal.ofReal OrthogonalParitySystem := by
          gcongr
          exact h_le_350 k δ hδ hδ1
      _ = _ := (ENNReal.ofReal_mul (by positivity)).symm
  have h_lt_1137 : ∀ k δ, 0 < δ → δ ≤ 1 → ∫⁻ t, {t | ∀ c ∈ S, r < |t - c|}.indicator
      (fun t => ENNReal.ofReal (|D.weighted_norm_mul_le k δ t| * N t)) t ≤
        ENNReal.ofReal (3 * n * (8 / r ^ 2) * OrthogonalParitySystem) := by
    intro k δ hδ hδ1
    calc ∫⁻ t, {t | ∀ c ∈ S, r < |t - c|}.indicator
          (fun t => ENNReal.ofReal (|D.weighted_norm_mul_le k δ t| * N t)) t ≤ ∫⁻ t,
          ENNReal.ofReal (3 * n * (8 / r ^ 2)) * ENNReal.ofReal (|D.weighted_norm_mul_le k δ t| * g t) := by
          refine lintegral_mono fun t => ?_
          rw [Set.indicator_apply]
          split_ifs with ht
          · rw [← ENNReal.ofReal_mul (by positivity)]
            refine ENNReal.ofReal_le_ofReal ?_
            have := mul_le_mul_of_nonneg_left (h_le_4065 t ht) (abs_nonneg (D.weighted_norm_mul_le k δ t))
            linarith
          · exact zero_le
      _ = ENNReal.ofReal (3 * n * (8 / r ^ 2)) *
          ∫⁻ t, ENNReal.ofReal (|D.weighted_norm_mul_le k δ t| * g t) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (3 * n * (8 / r ^ 2)) * ENNReal.ofReal OrthogonalParitySystem := by
          gcongr
          exact h_le_350 k δ hδ hδ1
      _ = _ := (ENNReal.ofReal_mul (by positivity)).symm
  refine ⟨?_, fun δ hδ hδ1 => ?_⟩
  ·
    set q : D.idx → ℝ → ℝ := fun k t => (D.conjugate_dual_list_criterion T k F F t).re with h_arg_8980
    have hqc : ∀ k, Continuous (q k) := fun k =>
      Complex.continuous_re.comp (continuous_dual_list_criterion D T k hFc)
    set m : D.idx → ℝ → ℝ := fun k c => (analyticOrderNatAt (D.fn k) (1 / 2 + c * I) : ℝ)
      with h_loc_5267
    set L : ℝ := ∑ k, ∑ c ∈ S, m k c * (Real.pi * q k (c + 0)) with h_arg_4416
    have hlim : Filter.Tendsto (fun δ : ℝ => ∑ k, ∑ c ∈ S,
        m k c * ∫ s in (-r)..r, δ / (δ ^ 2 + s ^ 2) * q k (c + s))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds L) :=
      tendsto_finset_sum _ fun k _ => tendsto_finset_sum _ fun c _ =>
        (tendsto_poisson_integral_at_zero (h := fun s => q k (c + s))
          ((hqc k).comp (continuous_const.add continuous_id)) hr0).const_mul _
    have exi_115 := hlim.eventually (gt_mem_nhds (show L < L + 1 by linarith))
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at exi_115
    obtain ⟨ε, hε, h_loc_9311⟩ := exi_115
    refine ⟨min r (ε / 2), lt_min hr0 (half_pos hε), fun δ hδ prime_bound_le => ?_⟩
    have hδr : δ ≤ r := prime_bound_le.trans (min_le_left _ _)
    have hδ1 : δ ≤ 1 := hδr.trans hr1
    have h_loc_11568 : dist δ 0 < ε := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hδ]
      linarith [min_le_right r (ε / 2)]
    have hP := h_loc_9311 h_loc_11568 hδ
    set E : ℝ := M * (72 * n * B) + 3 * n * (8 / r ^ 2) * OrthogonalParitySystem with h_arg_13479
    have hk : ∀ k, ∫ t, D.weighted_norm_mul_le k δ t * q k t ≤
        (∑ c ∈ S, m k c * ∫ s in (-r)..r, δ / (δ ^ 2 + s ^ 2) * q k (c + s)) +
          (∑ σ : G, ‖D.coef σ k‖) * E := by
      intro k
      have h_loc_2316 : 0 ≤ ∑ σ : G, ‖D.coef σ k‖ := Finset.sum_nonneg fun σ _ => norm_nonneg _
      refine (separated_centers_continuous_bound (S := S) (m := m k) hr0 hδ hδr first_period_eq h_loc_2316 hsep
        (continuous_weighted_norm D k hδ) (hqc k) h_le_2560 lie_103 (fun t => ?_) (fun c hc s hs => ?_)
        (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (h_loc_14161 k δ hδ hδ1)) h_loc_4672).trans ?_
      · exact (Complex.abs_re_le_norm _).trans (norm_le_lattice_weight_product D T k F t)
      · exact (hMf k c δ s hδ (hδr.trans (h_le_7953 k c hc)) (hs.trans (h_le_7953 k c hc))).trans
          (h_le_8497 k c hc)
      · have t1 := ENNReal.toReal_le_of_le_ofReal (by positivity) h_loc_17631
        have t2 := ENNReal.toReal_le_of_le_ofReal (by positivity) (h_lt_1137 k δ hδ hδ1)
        gcongr
        rw [h_arg_13479]
        gcongr
    have hL : L = Real.pi * ∑ c ∈ S,
        (complex_function_pairing (D.exists_aeval_compatible_specialization c) (fun τ => truncated_transform_integrand T (F τ) c)).re := by
      rw [h_arg_4416, Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [← transform_pairing_real_part D T c F, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [h_loc_5267, h_arg_8980, add_zero]
      ring
    have hsum : D.expansion_error T δ F ≤ (∑ k, ∑ c ∈ S,
        m k c * ∫ s in (-r)..r, δ / (δ ^ 2 + s ^ 2) * q k (c + s)) + A * E := by
      calc D.expansion_error T δ F = ∑ k, ∫ t, D.weighted_norm_mul_le k δ t * q k t := rfl
        _ ≤ ∑ k, ((∑ c ∈ S, m k c * ∫ s in (-r)..r, δ / (δ ^ 2 + s ^ 2) * q k (c + s)) +
            (∑ σ : G, ‖D.coef σ k‖) * E) := Finset.sum_le_sum fun k _ => hk k
        _ = _ := by rw [Finset.sum_add_distrib, ← Finset.sum_mul, hA]; rfl
    have hE : A * E = A * (72 * n * M) * B + A * (24 * n * OrthogonalParitySystem / r ^ 2) := by
      rw [h_arg_13479]
      ring
    have f1 : 0 ≤ A * (24 * n * OrthogonalParitySystem / r ^ 2) * B := by positivity
    have f2 : 0 ≤ A * (72 * n * M) := by positivity
    have map_ring_bifiltration_exp_mul_exp : 0 ≤ K * (60 * n * OrthogonalParitySystem) * (B + 1) := by positivity
    rw [← hL]
    nlinarith
  ·
    have finsupp_identity : B ^ 2 + 4 ≤ 10 * B ^ 2 := by nlinarith only [h_lt_235]
    have h_le_5282 : D.expansion_error_measure T δ F ≤ ∑ _k : D.idx,
        ENNReal.ofReal (3 * n * (2 * (B ^ 2 + 4)) * OrthogonalParitySystem) := by
      unfold FiniteComplexExpansion.expansion_error_measure
      exact Finset.sum_le_sum fun k _ => h_loc_14161 k δ hδ hδ1
    have h_loc_18314 : ∑ _k : D.idx, ENNReal.ofReal (3 * n * (2 * (B ^ 2 + 4)) * OrthogonalParitySystem) =
        ENNReal.ofReal (K * (3 * n * (2 * (B ^ 2 + 4)) * OrthogonalParitySystem)) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ENNReal.ofReal_mul hK0, hK,
        ENNReal.ofReal_natCast]
    have g1 : 0 ≤ (A * (72 * n * M + 24 * n * OrthogonalParitySystem / r ^ 2) + 1) * B ^ 2 :=
      mul_nonneg (by linarith only [integral_finset]) (sq_nonneg B)
    have g2 : 0 ≤ n * OrthogonalParitySystem := mul_nonneg form_nonneg_of_mem h_arg_14198
    have lift_compatibility_of_intertwining : 3 * n * (2 * (B ^ 2 + 4)) * OrthogonalParitySystem ≤ 60 * n * OrthogonalParitySystem * B ^ 2 := by
      have e1 : 3 * n * (2 * (B ^ 2 + 4)) * OrthogonalParitySystem = (n * OrthogonalParitySystem) * (6 * (B ^ 2 + 4)) := by ring
      have e2 : 60 * n * OrthogonalParitySystem * B ^ 2 = (n * OrthogonalParitySystem) * (60 * B ^ 2) := by ring
      rw [e1, e2]
      exact mul_le_mul_of_nonneg_left (by linarith only [finsupp_identity]) g2
    have level_subgroup_of_matrix_and_polynomial := mul_le_mul_of_nonneg_left lift_compatibility_of_intertwining hK0
    have e : (A * (72 * n * M + 24 * n * OrthogonalParitySystem / r ^ 2) + 1 + K * (60 * n * OrthogonalParitySystem)) * B ^ 2 =
        (A * (72 * n * M + 24 * n * OrthogonalParitySystem / r ^ 2) + 1) * B ^ 2 + K * (60 * n * OrthogonalParitySystem * B ^ 2) := by
      ring
    have polynomial_bound_of_joint_filtration : K * (3 * n * (2 * (B ^ 2 + 4)) * OrthogonalParitySystem) ≤
        (A * (72 * n * M + 24 * n * OrthogonalParitySystem / r ^ 2) + 1 + K * (60 * n * OrthogonalParitySystem)) * B ^ 2 := by
      rw [e]
      linarith only [g1, level_subgroup_of_matrix_and_polynomial]
    exact (h_le_5282.trans_eq h_loc_18314).trans (ENNReal.ofReal_le_ofReal polynomial_bound_of_joint_filtration)

end ExtendedRiemannHypothesis_1.AnalyticMeasure_2
