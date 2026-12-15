module
public import P.EndpointWeightEstimate_M27415
public import P.ResidueCancellationEstimate_M24607
public import P.ScaleBoundSmul_M76725

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.BlockNormalForm.LocalIntegration_1

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.BlockNormalForm

set_option maxHeartbeats 800000 in
theorem uniform_coordinate_estimate (hS : galois_field_measure_condition) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : com_125.FlatUltrafilterModel) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset), FiniteMeasureScaleBounds c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_arg_11590 σ : Type} [Fintype Pl] [Fintype h_arg_11590] [Fintype σ] [DecidableEq σ] [Nonempty σ] (e : endpoint_order_condition Pl h_arg_11590 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      PrimeUltrascaleBounds c sc g e st m l L q₀ N Q H →
    ∀ (lo hi : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) → hi ≤ 19 / 10 * lo → lo ≤ hi →
    ∀ Θ : ℝ, (m : ℝ) ≤ Θ → (∀ α, Real.log (Q α) ≤ Θ) → sc.n * Real.log sc.Y ≤ Θ → Real.log (g.β * sc.T) ≤ Θ →
    ∀ (J : ∀ α, w.InvariantPairApproximation sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ), Function.Injective ν → 3 ≤ k →
      (k : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100) → (∀ u, (|ν u| : ℝ) ≤ H) → (∀ u, ν u ≠ 0) →
    ∀ (σ' : ℝ≥0), 1 ≤ σ' → (σ' : ℝ) ≤ lo → 4 * hi ≤ k * σ' → ((σ' : ℝ) * sc.G * sc.T) ^ c ≤ sc.ω.Λ →
    ∀ (Z : characteristic_locus → Box N), siegel_uniformization_1 Z →
    ∀ D : weighted_atlas_transform.Data_1 w.A.M k, (∀ u, D.g u = gal_200 (ν u)) →
      (∀ u, (σ' : ℝ) * sc.G ^ 5 + 2 ≤ D.R u ∧ (D.R u : ℝ) ≤ sc.G ^ 7) →
      (∀ u, dist (D.z u) (σ' • (box_siegel_family_1 e (fun α => (J α).toEquivariantApproximation.toInv_100) (ν u) N).Y Z) ≤ 2 + (σ' : ℝ) / sc.T ^ 2) →
      ∀ p : ℚ × ℚ, p ≠ 0 →
        isi_100 (D.exi_107.exi_113 p) ^ 2 ≤ (k : ℝ) ^ 2 * (σ' : ℝ) ^ 2 * stage_measure_bound sc.n st - 2 * k * σ' * aggregate_weight e sc.n st +
          Θ ^ c * Fintype.card σ * (hi ^ 2 + Fintype.card σ * k ^ 2 * (σ' : ℝ) ^ ((3 : ℝ) / 2) +
            k ^ 2 * (σ' : ℝ) ^ 2 / sc.T) := by
  obtain ⟨h_loc_11205, hU⟩ := exists_uniform_family_exponent hS 1
  obtain ⟨extension_set_of_finset, hL⟩ := ExtendedRiemannHypothesis_1.BlockNormalForm.ResidueAverages.exists_induction_threshold hS 1
  refine ⟨h_loc_11205 + extension_set_of_finset + 20, fun c hc w sc g hR hG Pl h_arg_11590 σ _ _ _ _ _ e st m l L q₀ N Q _ _ H h_loc_4613 lo hi hsupp
    h_loc_23988 hlh Θ h_loc_10017 hQ h_loc_24771 h_mem_2083 J k ν hν prime_measure_eq_4 h_mem_1543 h_arg_2908 h_loc_5653 σ' hσ1 h_loc_18522 h_arg_3638 hΛ Z int_109 D h_loc_2606 h_le_487 hDz p hp => ?_⟩
  have h_loc_22210 : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have adj_101 : (0 : ℝ) < sc.T := by linarith
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith
  have h_loc_6586 : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ1
  have h_le_6533 : (0 : ℝ) < σ' := by linarith
  have h_ne_zero_89 : (0 : ℝ≥0) < σ' := by exact_mod_cast h_le_6533
  have h_loc_11924 : (3 : ℝ) ≤ k := by exact_mod_cast prime_measure_eq_4
  have matrix_comparison_of_local_data : (0 : ℝ) < k := by linarith
  have hlo : 0 < lo := by linarith
  have hlt_200 : 0 ≤ hi := by linarith
  obtain ⟨h_le_1350, h_loc_1916⟩ := MeasureMonotonicity.scale_lower_bounds (c := c) (by omega) hR h_mem_2083 h_loc_24771
  have hM1 : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast Fintype.card_pos
  have hPl : (Fintype.card Pl : ℝ) ≤ Fintype.card σ := by
    have h := Fintype.card_congr e
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at h
    exact_mod_cast (show Fintype.card Pl ≤ Fintype.card σ by omega)
  obtain ⟨-, h_le_5883⟩ := stage_measure_bounds sc.n st hlo hsupp h_loc_23988 h_loc_4613.le_one
  have con_105 := aggregate_weight_lower_bound e sc.n st hlo hlt_200 hsupp h_loc_4613.le_one
  obtain ⟨hR1, h_le_389⟩ := h_le_487 ⟨0, by omega⟩
  set R : ℕ := D.R ⟨0, by omega⟩
  have real_log_identity : sc.G ^ 5 ≤ (R : ℝ) / σ' := by
    rw [le_div_iff₀ h_le_6533]
    linarith [mul_comm (sc.G ^ 5) (σ' : ℝ)]
  set z := fun v : Fin k => box_siegel_family_1 e (fun α => (J α).toEquivariantApproximation.toInv_100) (ν v) N
  have hm : paired_integrals_eq_diagonal (w.A.M.Sub Unit) = 1 := paired_integrals_unit w.A
  have h_loc_25163 : (σ' : ℝ) * (sc.T ^ 1)⁻¹ = σ' / sc.T := by rw [pow_one, div_eq_mul_inv]
  have outside_exceptional_primes : ∀ v, dist (weighted_atlas_transform.filtration_eq_self_of_bounded R (σ' • (z v).Y Z)) (σ' • (z v).Y Z) ≤ 2 * (σ' / sc.T) + 1 := by
    intro v
    obtain ⟨x, hx, hxd⟩ :=
      (hL c (by omega) w sc g hR hG e st m l L q₀ N Q H h_loc_4613 J (ν v) (h_arg_2908 v) _ real_log_identity).2 Z int_109
    have h := MeasureMonotonicity.scaled_filtration_error_le_one h_ne_zero_89 hx hxd
    rw [h_loc_25163] at h
    exact h
  have h_loc_2764 : ∀ v, (σ' • (z v).Y Z).mul_volume_ball_le_lintegral_of_circle_average = 0 := fun v => by
    rw [Mri_100.residue_weight_eq_succ, (z v).mean Z int_109, mul_zero]
  set D' : weighted_atlas_transform.Data_1 w.A.M k := FiniteIndexData.wei_102 hν σ' R z Z with hD'
  have hz' : ∀ v, D'.z v = weighted_atlas_transform.filtration_eq_self_of_bounded R (σ' • (z v).Y Z) := fun v => rfl
  have hg : D.g = D'.g := by
    funext v
    rw [h_loc_2606 v]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hD', FiniteIndexData.wei_102, unimodular_family_construction, FiniteIndexData.projective_point_matrix, gal_200, cast_int_matrix]
  set q0 : ℚ × ℚ := (((0 : ℤ) : ℚ), ((1 : ℤ) : ℚ)) with h_arg_11127
  have tan_101 : q0 ≠ 0 := by simp [h_arg_11127]
  have h_le_2333 : ∀ v, dist (D.z v) (D'.z v) ≤ 3 + σ' / sc.T ^ 2 + 2 * (σ' / sc.T) := by
    intro v
    have h1 : dist (D.z v) (σ' • (z v).Y Z) ≤ 2 + σ' / sc.T ^ 2 := hDz v
    have h2 : dist (σ' • (z v).Y Z) (D'.z v) ≤ 2 * (σ' / sc.T) + 1 := by
      rw [dist_comm, hz' v]
      exact outside_exceptional_primes v
    linarith [dist_triangle (D.z v) (σ' • (z v).Y Z) (D'.z v)]
  have hdist : dist (D.exi_107.exi_113 q0) (D'.exi_107.exi_113 q0) ≤ k * (3 + σ' / sc.T ^ 2 + 2 * (σ' / sc.T)) := by
    calc dist (D.exi_107.exi_113 q0) (D'.exi_107.exi_113 q0) ≤ ∑ v, dist (D.z v) (D'.z v) := weighted_atlas_transform.dist_eval_le_sum_dist D D' hg q0 tan_101
      _ ≤ ∑ _v : Fin k, (3 + (σ' : ℝ) / sc.T ^ 2 + 2 * (σ' / sc.T)) :=
          Finset.sum_le_sum fun v _ => h_le_2333 v
      _ = k * (3 + σ' / sc.T ^ 2 + 2 * (σ' / sc.T)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h_le_5364 : |(D'.exi_107.exi_113 q0).mul_volume_ball_le_lintegral_of_circle_average| ≤ k * (2 * (σ' / sc.T) + 1) := by
    rw [D'.projection_weight_eq_sum_1 tan_101]
    calc |∑ v, (D'.z v).mul_volume_ball_le_lintegral_of_circle_average| ≤ ∑ v, |(D'.z v).mul_volume_ball_le_lintegral_of_circle_average| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _v : Fin k, (2 * ((σ' : ℝ) / sc.T) + 1) := Finset.sum_le_sum fun v _ => by
          have h := Mri_100.abs_sub_le_dist_of_normalized hm (D'.z v) (σ' • (z v).Y Z)
          rw [h_loc_2764 v, sub_zero] at h
          have h2 := outside_exceptional_primes v
          rw [← hz' v] at h2
          linarith
      _ = k * (2 * (σ' / sc.T) + 1) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have exists_ad_nilpotent_eigenvector_of_row_pairings : FiniteIndexData.lattice_point_condition ν (0, 1) := ⟨by simp, fun v => by simpa using h_loc_5653 v⟩
  have hme_108 := hU c (by omega) w sc g hR hG e st m l L q₀ N Q H h_loc_4613 lo hi hsupp h_loc_23988 hlh J ν hν prime_measure_eq_4 h_mem_1543 h_arg_2908
    σ' hσ1 h_loc_18522 h_arg_3638 hΛ R hR1 h_le_389 0 exists_ad_nilpotent_eigenvector_of_row_pairings (by norm_num; linarith [h_loc_4613.one_le_height_3]) Θ hQ Z int_109
  set a := isi_100 ((FiniteIndexData.has_100 hν (0, 1) σ' R z).Y Z) with h_arg_1638
  have ha0 : 0 ≤ a := matrix_norm_nonneg _
  have h_le_331 : (k : ℝ) ≠ 0 := matrix_comparison_of_local_data.ne'
  have h_ne_zero_434 : (σ' : ℝ) ≠ 0 := h_le_6533.ne'
  have h_mem_2130 : isi_100 (D'.exi_107.exi_113 q0).exists_maximal_ideal_of_valuation = (k : ℝ) * σ' * a := by
    have hY : (FiniteIndexData.has_100 hν (0, 1) σ' R z).Y Z = ((k : ℝ≥0) * σ')⁻¹ • (D'.exi_107.exi_113 q0).exists_maximal_ideal_of_valuation := rfl
    rw [h_arg_1638, hY, MetricCone.gauss_valuation_smul]
    push_cast
    field_simp
  set s := √(σ' : ℝ) with h_arg_4937
  have hss : (σ' : ℝ) = s * s := (Real.mul_self_sqrt h_le_6533.le).symm
  have hs1 : 1 ≤ s := by rw [h_arg_4937]; exact Real.one_le_sqrt.mpr h_loc_6586
  have hs0 : 0 < s := by linarith
  have h_le_48 : a ^ 2 ≤ stage_measure_bound sc.n st - 2 * aggregate_weight e sc.n st / (k * σ') +
      2 * Fintype.card Pl * sc.n * hi ^ 2 * Real.log 2 / (k * σ') ^ 2 +
      c * ((Fintype.card σ : ℝ) ^ 2 * Θ + 1) / s + (sc.T ^ 1)⁻¹ := hme_108
  have h_le_8262 : ((k : ℝ) * σ' * a) ^ 2 ≤ (k : ℝ) ^ 2 * (σ' : ℝ) ^ 2 * stage_measure_bound sc.n st - 2 * k * σ' * aggregate_weight e sc.n st +
      2 * Fintype.card Pl * sc.n * hi ^ 2 * Real.log 2 +
      c * ((Fintype.card σ : ℝ) ^ 2 * Θ + 1) * ((k : ℝ) ^ 2 * σ' * s) + (k : ℝ) ^ 2 * σ' * (σ' / sc.T) := by
    have h := mul_le_mul_of_nonneg_left h_le_48 (sq_nonneg ((k : ℝ) * σ'))
    have hE : ((k : ℝ) * σ') ^ 2 * (stage_measure_bound sc.n st - 2 * aggregate_weight e sc.n st / (k * σ') +
        2 * Fintype.card Pl * sc.n * hi ^ 2 * Real.log 2 / (k * σ') ^ 2 +
        c * ((Fintype.card σ : ℝ) ^ 2 * Θ + 1) / s + (sc.T ^ 1)⁻¹) =
        (k : ℝ) ^ 2 * (σ' : ℝ) ^ 2 * stage_measure_bound sc.n st - 2 * k * σ' * aggregate_weight e sc.n st +
        2 * Fintype.card Pl * sc.n * hi ^ 2 * Real.log 2 +
        c * ((Fintype.card σ : ℝ) ^ 2 * Θ + 1) * ((k : ℝ) ^ 2 * σ' * s) + (k : ℝ) ^ 2 * σ' * (σ' / sc.T) := by
      rw [pow_one, hss]
      field_simp
    calc ((k : ℝ) * σ' * a) ^ 2 = ((k : ℝ) * σ') ^ 2 * a ^ 2 := by ring
      _ ≤ _ := h
      _ = _ := hE
  have h_lt_1145 : isi_100 (D.exi_107.exi_113 p) = isi_100 (D.exi_107.exi_113 q0) := by
    rw [D.exi_107.fib_105 hp, D.exi_107.fib_105 tan_101]
  have hA : isi_100 (D'.exi_107.exi_113 q0) ≤ k * σ' * a + k * (2 * (σ' / sc.T) + 1) := by
    have h := Mri_100.centered_norm_sq hm (D'.exi_107.exi_113 q0)
    rw [h_mem_2130] at h
    have h1 : (D'.exi_107.exi_113 q0).mul_volume_ball_le_lintegral_of_circle_average ^ 2 ≤ (k * (2 * (σ' / sc.T) + 1)) ^ 2 :=
      sq_le_sq.mpr (h_le_5364.trans (le_abs_self _))
    have hx : 0 ≤ (k : ℝ) * σ' * a := by positivity
    have hy : 0 ≤ (k : ℝ) * (2 * (σ' / sc.T) + 1) := by positivity
    apply MeasureMonotonicity.le_of_sq_le_sq_of_both_nonneg (by positivity)
    linarith [mul_nonneg hx hy]
  have hF : isi_100 (D.exi_107.exi_113 p) ≤ k * σ' * a + k * (4 + 5 * (σ' / sc.T)) := by
    have h := dist_triangle (D.exi_107.exi_113 q0) (D'.exi_107.exi_113 q0) 0
    have e1 : isi_100 (D.exi_107.exi_113 q0) = dist (D.exi_107.exi_113 q0) 0 := rfl
    have e2 : isi_100 (D'.exi_107.exi_113 q0) = dist (D'.exi_107.exi_113 q0) 0 := rfl
    have h_loc_10516 : (σ' : ℝ) / sc.T ^ 2 ≤ σ' / sc.T :=
      div_le_div_of_nonneg_left h_le_6533.le adj_101 (by nlinarith)
    linarith [mul_le_mul_of_nonneg_left h_loc_10516 matrix_comparison_of_local_data.le]
  have h_lt_325 : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg one_le_two
  have coefficient_norm_4 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg _
  have h_le_5022 : s ≤ (σ' : ℝ) := by rw [hss]; nlinarith
  have hab := MeasureMonotonicity.large_degree_scale_bound h_loc_11924 h_loc_6586 hs0.le h_le_5022 pol_110 hM1 hPl (Nat.cast_nonneg _) h_loc_1916 (Nat.cast_nonneg _) h_le_1350 hc0
    h_lt_325 coefficient_norm_4 h_le_5883 con_105 hlt_200 h_arg_3638 ha0 h_le_8262
  have hfin := MeasureMonotonicity.square_parameter_scale_bound matrix_comparison_of_local_data.le hss hs1 pol_110 hM1 hPl (Nat.cast_nonneg _) h_loc_1916 (Nat.cast_nonneg _) h_le_1350 hc0 h_lt_325 coefficient_norm_4
    rfl (MeasureMonotonicity.linear_mul_le_pow (by omega) h_le_1350) (matrix_norm_nonneg _) hF hab h_le_8262
  have hrp : (σ' : ℝ) ^ ((3 : ℝ) / 2) = σ' * s := by
    rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add h_le_6533, Real.rpow_one, h_arg_4937,
      Real.sqrt_eq_rpow]
  rw [hrp]
  calc isi_100 (D.exi_107.exi_113 p) ^ 2 ≤ _ := hfin
    _ = _ := by ring

end ExtendedRiemannHypothesis_1.BlockNormalForm.LocalIntegration_1
