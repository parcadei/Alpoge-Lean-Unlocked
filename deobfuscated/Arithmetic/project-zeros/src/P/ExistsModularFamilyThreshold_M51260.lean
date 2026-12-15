module
public import P.PairCoordinateInjective_M82874
public import P.FinsetSumMemCone_M91349
public import P.BoundedFamilyComparison_M61656
public import P.ConstantSquareCornerBounds_M88703
public import P.PadicApproximationEstimate_M31082
public import P.PrimeIntervalExponentialBound_M70164
public import P.NonnegOfInvariantApproximation_M63565

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.BlockNormalForm.PrimeMeasure_12

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.ModularAverages

theorem exists_modular_family_threshold_1 (hS : galois_field_measure_condition) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : com_125.FlatUltrafilterModel) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset), FiniteMeasureScaleBounds c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_arg_11590 σ : Type} [Fintype Pl] [Fintype h_arg_11590] [Fintype σ] [DecidableEq σ] (e : endpoint_order_condition Pl h_arg_11590 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      PrimeUltrascaleBounds c sc g e st m l L q₀ N Q H →
    ∀ (lo hi : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) → hi ≤ 19 / 10 * lo → lo ≤ hi →
    ∀ (J : ∀ α, w.InvariantPairApproximation sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ) (hν : Function.Injective ν), 3 ≤ k →
      (k : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100) →
      (∀ v, (|ν v| : ℝ) ≤ H) → ∀ (σ' : ℝ≥0), 1 ≤ σ' → (σ' : ℝ) ≤ lo → 4 * hi ≤ k * σ' →
      ((σ' : ℝ) * sc.G * sc.T) ^ c ≤ sc.ω.Λ →
    ∀ R : ℕ, (σ' : ℝ) * sc.G ^ 5 + 2 ≤ R → (R : ℝ) ≤ sc.G ^ 7 →
    ∀ s : ℤ, FiniteIndexData.lattice_point_condition ν (s, 1) → (|s| : ℝ) ≤ H →
    ∀ (B' : characteristic_locus → Box Q) (Z : characteristic_locus → Box N), siegel_uniformization_1 (exi_114 B' Z) →
      matrix_family_bilinear_form ((FiniteIndexData.has_100 hν (s, 1) σ' R fun v => siegel_family_product e (fun α => (J α).toEquivariantApproximation.toInv_100) (ν v)).Y
               (fun o => combine_residue_families_1 (B' o) (Z o))) (witt_lift_matrix_condition w.A.toNormalizedMeasureAction B') ≤
        ∑ π, matrix_family_bilinear_form ((FiniteIndexData.has_100 hν (s, 1) σ' R fun v =>
              siegel_family_product variable_change_equiv (fun i => (J (pair_coordinate e π i)).toEquivariantApproximation.toInv_100) (ν v)).Y
              (fun o => combine_residue_families_1 (fun i => B' o (pair_coordinate e π i)) (fun i => Z o (pair_coordinate e π i))))
            (witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o i => B' o (pair_coordinate e π i)) +
          (sc.T ^ c₁)⁻¹ + 60 * Fintype.card σ * √(∑ α, Real.log (Q α)) / σ' := by
  classical
  obtain ⟨cf, hcf⟩ := ExtendedRiemannHypothesis_1.OppositeUnipotentFactorization.prime_interval_exponential_bound hS (c₁ + 2)
  refine ⟨max cf (c₁ + 10), ?_⟩
  intro c hc w sc g h_loc_2635 hG Pl h_arg_11590 σ _ _ _ _ e st m l L q₀ N Q _ _ H hC lo hi hst hhi h_loc_12016 J k ν hν prime_measure_eq_4 h_mem_1543
    h_arg_2908 σ' hσ' h_arg_8323 h_loc_7430 hΛ R hR1 h_le_389 s exists_ad_nilpotent_eigenvector_of_row_pairings hs B' Z h_mem_481
  have h_le_2941 : cf ≤ c := le_trans (le_max_left _ _) hc
  have h_le_4750 : c₁ + 10 ≤ c := le_trans (le_max_right _ _) hc
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith
  set J' : ∀ α, Inv_100 w (ZMod (Q α)) := fun α => (J α).toEquivariantApproximation.toInv_100 with hJ'
  set X : characteristic_locus → Box Q := fun o => combine_residue_families_1 (B' o) (Z o) with h_loc_21112
  have hX : siegel_uniformization_1 X := FiniteIndexData.uniformization_comp_1 combine_residue_coordinates_spec (exi_114 B' Z) h_mem_481
  set sequence_index_bound := fun o => split e Q (X o) with h_arg_5818
  have hXs : siegel_uniformization_1 sequence_index_bound := distinct_coordinate_moduli_aux e Q hX
  obtain ⟨h_loc_8456, h_arg_8463⟩ := (joint_iff_marginals_and_independence (E := fun x o => sequence_index_bound o x)).mp hXs

  set t : ℝ≥0 := σ' with h_arg_10601
  have ht : 0 < t := lt_of_lt_of_le one_pos hσ'
  have mem_base_of_mem_dvr_localizations : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast hσ'
  have h_le_1908 : Fintype.card σ = 2 * Fintype.card Pl + Fintype.card h_arg_11590 := by
    rw [← Fintype.card_congr e, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; ring
  have hn : Fintype.card (Pl ⊕ h_arg_11590) = Fintype.card Pl + Fintype.card h_arg_11590 := Fintype.card_sum
  have h_loc_11725 : (Fintype.card σ : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100) := hC.card_le
  have h_loc_22210 : sc.T ^ ((1 : ℝ) / 100) ≤ sc.T := by
    calc sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
      _ = sc.T := Real.rpow_one _
  have h_le_508 : (Fintype.card (Pl ⊕ h_arg_11590) : ℝ) ≤ Fintype.card σ := by
    rw [hn, h_le_1908]; push_cast; linarith [(Nat.cast_nonneg (Fintype.card Pl) : (0 : ℝ) ≤ _)]
  have h_le_4595 : (Fintype.card (Pl ⊕ h_arg_11590) : ℝ) ≤ sc.T := le_trans h_le_508 (le_trans h_loc_11725 h_loc_22210)
  set R' := R / Fintype.card (Pl ⊕ h_arg_11590) with h_arg_9986
  have h_loc_4634 : Fintype.card (Pl ⊕ h_arg_11590) * R' ≤ R := Nat.mul_div_le R _
  have h_le_5007 : R' ≤ R := Nat.div_le_self R _
  have combine_arithmetic_bounds : ∀ v x, FiniteIndexData.wit_102 (commuting_nilpotent_derivation_reduction e J' (ν v) x) (R' / t) (2 * sc.e) := by
    intro v x
    have hn1 : 1 ≤ Fintype.card (Pl ⊕ h_arg_11590) := Fintype.card_pos_iff.mpr ⟨x⟩
    exact nilpotent_reduction_complexity_bound e J (ν v) x ht (div_sample_lower_bound hT sc.cubic_splitting_bound mem_base_of_mem_dvr_localizations hn1 h_le_4595 hR1)
  have matrix_comparison_of_local_data : 0 < k := by omega
  have hpi := FiniteIndexData.invariant_family_product_bound hν exists_ad_nilpotent_eigenvector_of_row_pairings matrix_comparison_of_local_data ht h_loc_4634 (fun v => commuting_nilpotent_derivation_reduction e J' (ν v)) combine_arithmetic_bounds sequence_index_bound hXs
  set cc : Pl ⊕ h_arg_11590 → w.A.M.F := fun x =>
    (FiniteIndexData.has_100 hν (s, 1) t R' fun v => commuting_nilpotent_derivation_reduction e J' (ν v) x).Y fun o => sequence_index_bound o x with hcc
  set exists_continuous_polynomial_divided_difference : Pl ⊕ h_arg_11590 → w.A.M.F := Sum.elim
      (fun π => (FiniteIndexData.has_100 hν (s, 1) t R fun v => commuting_nilpotent_derivation_reduction e J' (ν v) (Sum.inl π)).Y fun o => sequence_index_bound o (Sum.inl π))
      (fun i => (J' (e (Sum.inr i))).Y fun o => sequence_index_bound o (Sum.inr i)) with h_diff_20
  have hcd : ∀ x, dist (cc x) (exists_continuous_polynomial_divided_difference x) ≤
      Sum.elim (fun _ => 4 * (2 * sc.e) + 4 / (t : ℝ)) (fun _ => 2 * (2 * sc.e) + 22 / (t : ℝ)) x := by
    rintro (π | i)
    · exact FiniteIndexData.invariant_family_complexity hν exists_ad_nilpotent_eigenvector_of_row_pairings matrix_comparison_of_local_data ht h_le_5007 (fun v => commuting_nilpotent_derivation_reduction e J' (ν v) (Sum.inl π))
        (fun v => combine_arithmetic_bounds v _) _ (h_loc_8456 (Sum.inl π))
    · exact FiniteIndexData.constant_square_corner_bounds hν exists_ad_nilpotent_eigenvector_of_row_pairings matrix_comparison_of_local_data ht (J' (e (Sum.inr i))) (combine_arithmetic_bounds ⟨0, matrix_comparison_of_local_data⟩ (Sum.inr i)) _
        (h_loc_8456 (Sum.inr i))
  have h_loc_851 : ∀ x, bou_100 (fun o => sequence_index_bound o x) (cc x) ∧ (cc x).mul_volume_ball_le_lintegral_of_circle_average = 0 := fun x =>
    ⟨(FiniteIndexData.has_100 hν (s, 1) t R' fun v => commuting_nilpotent_derivation_reduction e J' (ν v) x).fix _ (h_loc_8456 x),
      (FiniteIndexData.has_100 hν (s, 1) t R' fun v => commuting_nilpotent_derivation_reduction e J' (ν v) x).mean _ (h_loc_8456 x)⟩
  have h_loc_9440 : ∀ x, bou_100 (fun o => sequence_index_bound o x) (exists_continuous_polynomial_divided_difference x) ∧ (exists_continuous_polynomial_divided_difference x).mul_volume_ball_le_lintegral_of_circle_average = 0 := by
    rintro (π | i)
    · exact ⟨(FiniteIndexData.has_100 hν (s, 1) t R fun v => commuting_nilpotent_derivation_reduction e J' (ν v) (Sum.inl π)).fix _ (h_loc_8456 _),
        (FiniteIndexData.has_100 hν (s, 1) t R fun v => commuting_nilpotent_derivation_reduction e J' (ν v) (Sum.inl π)).mean _ (h_loc_8456 _)⟩
    · exact ⟨(J' (e (Sum.inr i))).fix _ (h_loc_8456 (Sum.inr i)), (J' (e (Sum.inr i))).mean _ (h_loc_8456 (Sum.inr i))⟩
  have height_bound_scaled_monomial := bounded_family_comparison h_arg_8463 h_loc_851 h_loc_9440
  have h_loc_11455 := bilinear_form_sum_of_orthogonal e B' Z h_mem_481 exists_continuous_polynomial_divided_difference h_loc_9440
  have hβ : (1 : ℝ) ≤ g.β * sc.T := by
    have h1 : (1 : ℝ) ≤ sc.T ^ c := one_le_pow₀ pol_110
    have h2 : sc.T ^ c ≤ g.β := h_loc_2635.2.2.2.1
    nlinarith
  have h_le_2551 : (g.β * sc.T) ^ cf ≤ sc.G := le_trans (pow_le_pow_right₀ hβ h_le_2941) hG
  have h_loc_21394 : ∀ i : h_arg_11590, matrix_family_bilinear_form (exists_continuous_polynomial_divided_difference (Sum.inr i)) (witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => split e Q (B' o) (Sum.inr i)) ≤
      (sc.T ^ (c₁ + 2))⁻¹ := by
    intro i
    have h_loc_7251 : siegel_uniformization_1 (exi_114 (fun o => B' o (e (Sum.inr i))) (fun o => Z o (e (Sum.inr i)))) := by
      let f : Box Q × Box N →+ ZMod (Q (e (Sum.inr i))) × ZMod (N (e (Sum.inr i))) :=
        (Pi.evalAddMonoidHom (fun β => ZMod (Q β)) (e (Sum.inr i))).prodMap
          (Pi.evalAddMonoidHom (fun β => ZMod (N β)) (e (Sum.inr i)))
      have hf : padic_coefficient_condition f := prime_condition_of_surjective f (by
        rintro ⟨y₁, y₂⟩
        exact ⟨(Function.update 0 (e (Sum.inr i)) y₁, Function.update 0 (e (Sum.inr i)) y₂), by simp [f]⟩)
      exact FiniteIndexData.uniformization_comp_1 hf _ h_mem_481
    have hN' : (q₀ : ℝ) ^ m * sc.T ^ cf ≤ N (e (Sum.inr i)) :=
      le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ pol_110 h_le_2941) (by positivity)) (hC.eight_le_level _)
    have hQ' : (N (e (Sum.inr i)) : ℝ) * sc.T ^ 10 ≤ Q (e (Sum.inr i)) :=
      le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ pol_110 (by omega)) (by positivity)) (hC.hundred_le_Q _)
    have exh_100 : Real.log (Q (e (Sum.inr i))) ≤ sc.T / 2 := by linarith [hC.pointwise_pos (e (Sum.inr i))]
    have key := hcf w sc g (com_125.FiniteMeasureScaleBounds.mono h_le_2941 h_loc_2635) h_le_2551 q₀ hC.prime hC.prime_le_scale l L hC.weight_sequence_bounds hC.exp_ceil_log_le
      (st (e (Sum.inr i))) m hC.depth (hC.concatenate_intervals _) (hC.le_one _) (hC.tiles _) (hC.supp _) (N (e (Sum.inr i))) hN'
      (Q (e (Sum.inr i))) hQ' exh_100 (J (e (Sum.inr i))) _ _ h_loc_7251
    have h_loc_20222 : valuation_of_directional_difference (fun o => B' o (e (Sum.inr i))) (exists_uniform_adjoint_residual_bound fun o => Z o (e (Sum.inr i))) = fun o => sequence_index_bound o (Sum.inr i) := by
      funext o
      simp [valuation_of_directional_difference, exists_uniform_adjoint_residual_bound, sequence_index_bound, X, split, combine_residue_families_1]
    rw [h_loc_20222] at key
    exact key

  have hB' : siegel_uniformization_1 B' := (uniform_pair_iff.mp h_mem_481).1
  have h_loc_12245 := valuation_matrix_norm_eq_sqrt_log (w := w) B' hB'
  have hLHS := siegel_product_affine_eval e hν (s, 1) t R J' X hX
  have hdist : dist ((FiniteIndexData.has_100 hν (s, 1) t R fun v => Inv_100.wei_100 (commuting_nilpotent_derivation_reduction e J' (ν v))).Y sequence_index_bound) (prime_power_fiber_scaling_finset_sum Finset.univ exists_continuous_polynomial_divided_difference) ≤
      (2 * (2 * sc.e) + 22 / (t : ℝ)) * Fintype.card (Pl ⊕ h_arg_11590) + ∑ x, dist (cc x) (exists_continuous_polynomial_divided_difference x) :=
    le_trans (dist_triangle _ (prime_power_fiber_scaling_finset_sum Finset.univ cc) _) (add_le_add hpi height_bound_scaled_monomial)
  have hsum : ∑ x, dist (cc x) (exists_continuous_polynomial_divided_difference x) ≤ Fintype.card Pl * (4 * (2 * sc.e) + 4 / (t : ℝ)) +
      Fintype.card h_arg_11590 * (2 * (2 * sc.e) + 22 / (t : ℝ)) := by
    calc ∑ x, dist (cc x) (exists_continuous_polynomial_divided_difference x) ≤ ∑ x, Sum.elim (fun _ : Pl => 4 * (2 * sc.e) + 4 / (t : ℝ))
          (fun _ : h_arg_11590 => 2 * (2 * sc.e) + 22 / (t : ℝ)) x := Finset.sum_le_sum fun x _ => hcd x
      _ = _ := by
        rw [Fintype.sum_sum_type]
        simp only [Sum.elim_inl, Sum.elim_inr, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h_loc_20165 : ∑ i : h_arg_11590, matrix_family_bilinear_form (exists_continuous_polynomial_divided_difference (Sum.inr i)) (witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => split e Q (B' o) (Sum.inr i)) ≤
      Fintype.card h_arg_11590 * (sc.T ^ (c₁ + 2))⁻¹ := by
    calc _ ≤ ∑ _i : h_arg_11590, (sc.T ^ (c₁ + 2))⁻¹ := Finset.sum_le_sum fun i _ => h_loc_21394 i
      _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]
  have hip := pairing_sub_profile_bound (witt_lift_matrix_condition w.A.toNormalizedMeasureAction B')
    ((FiniteIndexData.has_100 hν (s, 1) t R fun v => Inv_100.wei_100 (commuting_nilpotent_derivation_reduction e J' (ν v))).Y sequence_index_bound) (prime_power_fiber_scaling_finset_sum Finset.univ exists_continuous_polynomial_divided_difference)
  rw [h_loc_12245] at hip
  have hS0 : 0 ≤ ∑ α, Real.log (Q α) := Finset.sum_nonneg fun α _ =>
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne (Q α)))
  have h_loc_16020 : √(∑ α, Real.log (Q α)) ^ 2 ≤ (Fintype.card σ : ℕ) * sc.T := by
    rw [Real.sq_sqrt hS0]
    calc ∑ α, Real.log (Q α) ≤ ∑ _α : σ, sc.T / 100 := Finset.sum_le_sum fun α _ => hC.pointwise_pos α
      _ = Fintype.card σ * (sc.T / 100) := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := by nlinarith [(Nat.cast_nonneg (Fintype.card σ) : (0 : ℝ) ≤ _)]
  have h_le_8337 : 2 * sc.e ≤ 2 * (sc.T ^ c)⁻¹ := by linarith [h_loc_2635.1.1]
  have he0 : 0 ≤ 2 * sc.e := by linarith [sc.ramification_index_pos]
  have hlo_101 := valuation_derivation_change_le (p := Fintype.card Pl) (i := Fintype.card h_arg_11590) hT mem_base_of_mem_dvr_localizations he0 h_le_8337 h_le_4750 h_le_1908 h_loc_11725
    (Real.sqrt_nonneg _) h_loc_16020
  have h_loc_24943 := Real.sqrt_nonneg (∑ α, Real.log (Q α))
  have h_loc_19551 : (Fintype.card (Pl ⊕ h_arg_11590) : ℝ) = Fintype.card Pl + Fintype.card h_arg_11590 := by
    rw [hn]; push_cast; ring
  rw [h_loc_19551] at hdist
  have h_loc_15581 : matrix_family_bilinear_form (prime_power_fiber_scaling_finset_sum Finset.univ exists_continuous_polynomial_divided_difference) (witt_lift_matrix_condition w.A.toNormalizedMeasureAction B') =
      ∑ π, matrix_family_bilinear_form ((FiniteIndexData.has_100 hν (s, 1) t R fun v =>
                   siegel_family_product variable_change_equiv (fun i => (J (pair_coordinate e π i)).toEquivariantApproximation.toInv_100) (ν v)).Y
                   (fun o => combine_residue_families_1 (fun i => B' o (pair_coordinate e π i)) (fun i => Z o (pair_coordinate e π i))))
            (witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o i => B' o (pair_coordinate e π i)) +
        ∑ i : h_arg_11590, matrix_family_bilinear_form (exists_continuous_polynomial_divided_difference (Sum.inr i)) (witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => split e Q (B' o) (Sum.inr i)) := by
    rw [h_loc_11455, Fintype.sum_sum_type]
    rfl
  rw [hLHS, matrix_family_pairing_comm]
  rw [matrix_family_pairing_comm] at h_loc_15581
  have h_loc_4993 : 0 ≤ dist ((FiniteIndexData.has_100 hν (s, 1) t R fun v => Inv_100.wei_100 (commuting_nilpotent_derivation_reduction e J' (ν v))).Y sequence_index_bound) (prime_power_fiber_scaling_finset_sum Finset.univ exists_continuous_polynomial_divided_difference) :=
    dist_nonneg
  have hmul : √(∑ α, Real.log (Q α)) * dist ((FiniteIndexData.has_100 hν (s, 1) t R fun v => Inv_100.wei_100 (commuting_nilpotent_derivation_reduction e J' (ν v))).Y sequence_index_bound)
      (prime_power_fiber_scaling_finset_sum Finset.univ exists_continuous_polynomial_divided_difference) ≤ √(∑ α, Real.log (Q α)) * ((2 * (2 * sc.e) + 22 / (t : ℝ)) *
        (Fintype.card Pl + Fintype.card h_arg_11590) + (Fintype.card Pl * (4 * (2 * sc.e) + 4 / (t : ℝ)) +
          Fintype.card h_arg_11590 * (2 * (2 * sc.e) + 22 / (t : ℝ)))) :=
    mul_le_mul_of_nonneg_left (by linarith) h_loc_24943
  have hab := le_abs_self (matrix_family_bilinear_form (witt_lift_matrix_condition w.A.toNormalizedMeasureAction B')
    ((FiniteIndexData.has_100 hν (s, 1) t R fun v => Inv_100.wei_100 (commuting_nilpotent_derivation_reduction e J' (ν v))).Y sequence_index_bound) -
      matrix_family_bilinear_form (witt_lift_matrix_condition w.A.toNormalizedMeasureAction B') (prime_power_fiber_scaling_finset_sum Finset.univ exists_continuous_polynomial_divided_difference))
  linarith

end ExtendedRiemannHypothesis_1.BlockNormalForm.PrimeMeasure_12
