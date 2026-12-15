module
public import P.SumEqZeroOfMomentsEqZero_M24467
public import P.HeightLeOfSumBounds_M57137
public import P.SquareCornerIdentityEval_M27522
public import P.ResidueShiftAssocExceptionCard_M78852
public import P.SiegelUniformizationFstOfProd_M63204
public import P.AnalyticMatrixBoundsMono_M00916
public import P.SiegelUniformizationFstOfProd_M67785
public import P.ExistsColumnChoiceForDetProduct_M70893
public import P.ExistsUniformTraceBound_M17797

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.SignedPairingIdentities

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.Filter

namespace ResidueDistributions_1

theorem geometric_fiber_weight_le_four (v : marked_geometric_fiber) : ((bounded_weighted_family_estimate v : ℝ≥0) : ℝ) ≤ 4 := by
  rcases v with _ | _ <;> norm_num [bounded_weighted_family_estimate]

theorem lex_product_decay {T τ S Λ : ℝ} (hT : 100 ≤ T) (h_le_4907 : 0 ≤ τ) (hτ : τ ≤ 2 / T)
    (hS : S ≤ T ^ (1 / 1000 : ℝ)) (hΛ : Λ ≤ T ^ (1 / 100 : ℝ)) :
    4 * max Λ 0 * int_to_lex_product τ S ≤ 8 * T ^ (-((1 / 3 : ℝ) ^ 7)) := by
  have adj_101 : 0 ≤ T := by linarith
  have h_loc_18580 : 0 < T := by linarith
  have pol_110 : 1 ≤ T := by linarith
  have hsq : √T * √T = T := Real.mul_self_sqrt adj_101
  have det_eq_weight_two_minor : 2 ≤ √T := by
    rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  have h_lt_710 : 0 < √T := by linarith
  have h_loc_20011 : 2 / T ≤ T ^ (-(1 / 2 : ℝ)) := by
    rw [Real.rpow_neg adj_101, ← Real.sqrt_eq_rpow, div_le_iff₀ h_loc_18580]
    calc (2 : ℝ) ≤ √T := det_eq_weight_two_minor
      _ = (√T)⁻¹ * T := by rw [eq_comm, inv_mul_eq_iff_eq_mul₀ h_lt_710.ne', hsq]
  have h_cont_91 : τ ≤ T ^ (-(1 / 2 : ℝ)) := hτ.trans h_loc_20011
  have hA : τ ^ ((3 : ℝ) / 4) ≤ T ^ (-(3 / 8 : ℝ)) := by
    calc τ ^ ((3 : ℝ) / 4) ≤ (T ^ (-(1 / 2 : ℝ))) ^ ((3 : ℝ) / 4) :=
          Real.rpow_le_rpow h_le_4907 h_cont_91 (by norm_num)
      _ = T ^ (-(3 / 8 : ℝ)) := by rw [← Real.rpow_mul adj_101]; norm_num
  have hB : τ * S ≤ T ^ (-(3 / 8 : ℝ)) := by
    calc τ * S ≤ τ * T ^ (1 / 1000 : ℝ) := mul_le_mul_of_nonneg_left hS h_le_4907
      _ ≤ T ^ (-(1 / 2 : ℝ)) * T ^ (1 / 1000 : ℝ) :=
          mul_le_mul_of_nonneg_right h_cont_91 (Real.rpow_nonneg adj_101 _)
      _ = T ^ (-(1 / 2 : ℝ) + 1 / 1000) := (Real.rpow_add h_loc_18580 _ _).symm
      _ ≤ T ^ (-(3 / 8 : ℝ)) := Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
  have ten_101 : (T ^ (-(3 / 16 : ℝ))) ^ 2 = T ^ (-(3 / 8 : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul adj_101]; norm_num
  have hk : int_to_lex_product τ S ≤ 2 * T ^ (-(3 / 16 : ℝ)) := by
    unfold int_to_lex_product
    calc √(3 * τ ^ ((3 : ℝ) / 4) + τ * S) ≤ √((2 * T ^ (-(3 / 16 : ℝ))) ^ 2) :=
          Real.sqrt_le_sqrt (by rw [mul_pow, ten_101]; linarith)
      _ = 2 * T ^ (-(3 / 16 : ℝ)) := Real.sqrt_sq (by positivity [Real.rpow_nonneg adj_101 (-(3 / 16 : ℝ))])
  have h_loc_20888 : max Λ 0 ≤ T ^ (1 / 100 : ℝ) := max_le hΛ (Real.rpow_nonneg adj_101 _)
  have matrix_comparison_of_local_data : 0 ≤ int_to_lex_product τ S := Real.sqrt_nonneg _
  calc 4 * max Λ 0 * int_to_lex_product τ S ≤ 4 * T ^ (1 / 100 : ℝ) * (2 * T ^ (-(3 / 16 : ℝ))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h_loc_20888 (by norm_num)) hk matrix_comparison_of_local_data
          (mul_nonneg (by norm_num) (Real.rpow_nonneg adj_101 _))
    _ = 8 * T ^ ((1 / 100 : ℝ) + -(3 / 16 : ℝ)) := by rw [Real.rpow_add h_loc_18580]; ring
    _ ≤ 8 * T ^ (-((1 / 3 : ℝ) ^ 7)) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)) (by norm_num)

theorem scale_parameter_pos_inv_bound (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset) {ϖ : ℝ} (i₀ : ℕ)
    (hϖ : ϖ = 2 / 5 * (g.β * Real.exp (i₀ * g.η))) (h_mem_1684 : g.β⁻¹ ≤ sc.τ) :
    0 < ϖ ∧ 2 / ϖ ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 7 := by
  have hT := sc.hundred_le_thirtieth_power
  have adj_101 : 0 ≤ sc.T := by linarith
  have h_loc_18580 : 0 < sc.T := by linarith
  have pol_110 : 1 ≤ sc.T := by linarith
  have hβ := g.beta_condition
  have hex : 1 ≤ Real.exp (i₀ * g.η) := Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) g.inv_sq_pos.le)
  have h_irred : 2 / 5 * g.β ≤ ϖ := by rw [hϖ]; nlinarith
  have h_lt_46 : 0 < ϖ := lt_of_lt_of_le (by positivity) h_irred
  refine ⟨h_lt_46, ?_⟩
  have h1 : 2 / ϖ ≤ 5 * g.β⁻¹ := by
    calc 2 / ϖ ≤ 2 / (2 / 5 * g.β) := div_le_div_of_nonneg_left (by norm_num) (by positivity) h_irred
      _ = 5 * g.β⁻¹ := by field_simp
  have he := sc.linear_count_le_log_cube
  have h_lt_18 := sc.ramification_index_pos
  have h2 : sc.e / sc.T ≤ 1 / sc.T / sc.T := div_le_div_of_nonneg_right he adj_101
  have h3 : (sc.e / sc.T) ^ 4 ≤ (1 / sc.T / sc.T) ^ 4 := pow_le_pow_left₀ (by positivity) h2 4
  have h4 : 5 * (1 / sc.T / sc.T) ^ 4 ≤ (sc.T ^ 7)⁻¹ := by
    have h7 : 0 < sc.T ^ 7 := pow_pos h_loc_18580 7
    rw [show (1 / sc.T / sc.T) ^ 4 = 1 / (sc.T * sc.T ^ 7) by field_simp]
    rw [inv_eq_one_div, mul_one_div, div_le_div_iff₀ (by positivity) h7]
    nlinarith
  have h5 : (sc.T ^ 7)⁻¹ ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 7 := by
    unfold prime_power_residue_family_condition.neg_mul_error_bound
    rw [show (sc.T ^ 7)⁻¹ = sc.T ^ (-(7 : ℝ)) by
      rw [Real.rpow_neg adj_101, show (7 : ℝ) = ((7 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]]
    exact Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
  have abv_100 := sc.tau_eq_1
  linarith

end ResidueDistributions_1

open ResidueDistributions_1 in
theorem exists_ultrascale_threshold : ∀ c₀ ce : ℕ, ∃ C₀ : ℕ, ∀ (C c : ℕ), 8 ≤ C → 2 ≤ c → ∀ (w : com_125.FlatUltrafilterModel) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset), FiniteMeasureScaleBounds c₀ sc g →
    AdmissibleScale c sc g sc.T → (g.β * sc.T) ^ c ≤ sc.G → sc.G ^ c ≤ sc.ω.Λ → sc.e = (sc.T ^ ce)⁻¹ → prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc →
    ∀ (ε Θ : ℝ) (m κ : ℕ), 0 < ε → ε ≤ 1 / 10 → g.η ≤ 1 / 10 → κ = ⌈ε⁻¹ ^ 2⌉₊ → 1 ≤ m → m ≤ sc.n →
      (m : ℝ) ≤ Θ → (κ : ℝ) ≤ Θ → ε⁻¹ ≤ Θ → Real.log sc.Y ≤ Θ → 100 ≤ Θ → (C : ℝ) ≤ Θ → Θ ^ c ≤ sc.T →
    ∀ (ϖ : ℝ≥0) (i₀ kl linear_approximation_filter : ℕ), kl ≤ i₀ → i₀ + linear_approximation_filter ≤ g.K →
      (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η)) → linear_approximation_filter = ⌈Real.log 2 / g.η⌉₊ →
      kl = ⌈Real.log ε⁻¹ / g.η⌉₊ →
    ∀ (N : ℕ) [NeZero N], ((C : ℝ) / ε) ^ (2 * m) * ((κ : ℝ) * m) ^ C * sc.T ^ c ≤ N → Real.log N ≤ Θ →
    ∀ 𝓔 : Finset (NormalizedWeightCoordinates κ m → ℤ), 𝓔.Nonempty → Function.Injective (domain_weight_vector 𝓔 N) →
      (∀ x α, |(domain_weight_vector 𝓔 N x α : ℝ)| ≤ N * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C) →
    ∀ R : ℕ, (ϖ : ℝ) * Θ ^ C ≤ R → (R : ℝ) ≤ ϖ * sc.T →
      FiniteIndexData.SquareCornerBounds (SurjectiveParabolicLieEndomorphism (w := w) 𝓔 N ϖ R) (FiniteIndexData.square_corner_bounds_map (5 * m : ℝ≥0) id (lattice_span_locus_mono 𝓔 N ϖ R)) (prime_power_residue_family_condition.neg_mul_error_bound sc 6) →
      FiniteIndexData.dist_le_of_observable_family_close (lattice_span_locus_mono (w := w) 𝓔 N ϖ R) (Θ ^ C) (100 * m) (prime_power_residue_family_condition.neg_mul_error_bound sc 7) →
      (∀ (N₁ : ℕ) [NeZero N₁], (N₁ : ℝ) * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C * sc.T ^ c ≤ N →
          ((C : ℝ) / ε) ^ m * sc.T ^ c ≤ N₁ →
          ∀ ζ : ∀ α : NormalizedWeightCoordinates κ m, ResidueCellEstimate w sc N₁ (finite_ball_weight_3 g i₀ kl linear_approximation_filter α), (∀ α, prime_power_residue_family_condition.ResidueMomentBounds (ζ α)) →
            Le (twist_equivariant_map (𝓔 := 𝓔) (N₁ := N₁)) (lattice_span_locus_mono (w := w) 𝓔 N ϖ R)
              (Inv_100.smul (5 * m : ℝ≥0) (Inv_100.wei_100 fun α => (ζ α).toInv_100))
              (C * m ^ 3 * √(ε * κ) + prime_power_residue_family_condition.neg_mul_error_bound sc 7)) →
    ∀ (G : Type) [Fintype G] [DecidableEq G] [Nonempty G] (q : residue_family G κ m → ℕ) [∀ α, NeZero (q α)]
    (x : marked_geometric_fiber → Inv_100 w (∀ α, ZMod (q α))) (ρ : marked_geometric_fiber → ℕ) (δ' S Λ e : ℝ), (Fintype.card G : ℝ) ≤ sc.T →
    S ≤ sc.T ^ (1 / 1000 : ℝ) → Λ ≤ sc.T ^ (1 / 100 : ℝ) → (∀ v, (ρ v : ℝ) ≤ Θ) →
    (∀ α, (N : ℝ) * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C * sc.T ^ 4 ≤ q α) →
    (∀ v, FiniteIndexData.dist_le_of_observable_family_close (x v) S Λ e) → ∀ (Rx : ℕ) (o : ℝ), (∀ v, FiniteIndexData.wit_102 (Inv_100.smul (bounded_weighted_family_estimate v) (x v)) (Rx / ϖ) o) →
    (∀ v, Le (equivariant_residue_action 𝓔 N) (x v)
      (Inv_100.wei_100 fun _ : G => FiniteIndexData.square_corner_bounds_map (ρ v : ℝ≥0) id (invariant_family_of_fiber (w := w) m v (domain_weight_vector 𝓔 N))) (δ' * √(Fintype.card (residue_family G κ m)))) →
    ∀ (N₁ : ℕ) [NeZero N₁], (N₁ : ℝ) * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C * sc.T ^ c ≤ N →
      ((C : ℝ) / ε) ^ m * sc.T ^ c ≤ N₁ →
    ∀ ζ : ∀ α : residue_family G κ m, ResidueCellEstimate w sc N₁ (finite_ball_weight_3 g i₀ kl linear_approximation_filter (α.1.2, α.2)), (∀ α, prime_power_residue_family_condition.ResidueMomentBounds (ζ α)) →
      Le (combine_residue_families_1 (q := fun _ => N₁)) (siegel_family_average ϖ Rx x)
    (FiniteIndexData.add (Inv_100.differential_height_data_of_coordinates_2 (5 * m + sum_eq_zero_of_moments_eq_zero fun v => (ρ v : ℝ≥0))) (Inv_100.smul (5 * m : ℝ≥0) (Inv_100.wei_100 fun α => (ζ α).toInv_100)))
    (C₀ * (C * m ^ 3 * √ε + δ' + e + o + prime_power_residue_family_condition.neg_mul_error_bound sc 7) * √(Fintype.card (residue_family G κ m))) := by
  intro c₀ ce
  obtain ⟨C₁, hC₁⟩ := scale_estimate_of_admissible c₀ ce
  refine ⟨2 * C₁ + 100, ?_⟩
  intro C c hC hc w sc g h_loc_2635 h_loc_16275 h_mem_1191 h_le_4697 he h_loc_22471 ε Θ m κ hε congruent_one_pow hη hκ hm hmn h_loc_10017 h_loc_6687 h_le_7869 h_arg_9109 hΘ h_loc_16224 theta_pow_le_scale_1
    ϖ i₀ kl linear_approximation_filter exists_compatible_local_transform h_loc_10353 hϖ h_arg_8198 h_arg_33 N _ h_lt_423 h_loc_2619 𝓔 h_arg_9053 hinj noe_100 R hR1 h_le_389 h_loc_19040 orbit_height h_loc_11017 G _ _ _ q _ x ρ δ' S Λ e
    hG hS hΛ hρ hq h_arg_2889 Rx o h_loc_1031 hx N₁ _ hN₁ hN₁' ζ hζ
  classical
  have h1 := hC₁ C c hC (by omega) w sc g h_loc_2635 h_loc_16275 he.ge h_mem_1191 h_le_4697 h_loc_22471 ε Θ m κ hε congruent_one_pow hη hκ hm hmn h_loc_10017 h_loc_6687
    h_le_7869 h_arg_9109 hΘ h_loc_16224 theta_pow_le_scale_1 ϖ i₀ kl linear_approximation_filter exists_compatible_local_transform h_loc_10353 hϖ h_arg_8198 h_arg_33 N h_lt_423 h_loc_2619 𝓔 h_arg_9053 hinj noe_100 R hR1 h_le_389 h_loc_19040 orbit_height G q x ρ
    δ' S Λ e hG hS hΛ hρ hq h_arg_2889 Rx o h_loc_1031 hx
  have h2 := residue_family_domain_estimate (w := w) (N₁ := N₁) 𝓔 (lattice_span_locus_mono (w := w) 𝓔 N ϖ R) (fun α => (ζ α).toInv_100) (5 * m : ℝ≥0)
    ((5 * m : ℝ≥0) + sum_eq_zero_of_moments_eq_zero fun v => (ρ v : ℝ≥0)) (C * m ^ 3 * √(ε * κ) + prime_power_residue_family_condition.neg_mul_error_bound sc 7)
    (fun g' => h_loc_11017 N₁ hN₁ hN₁' (fun β => ζ ((g', β.1), β.2)) (fun β => hζ _))
  have hT := sc.hundred_le_thirtieth_power
  have adj_101 : 0 ≤ sc.T := by linarith
  have h_loc_18580 : 0 < sc.T := by linarith
  have pol_110 : 1 ≤ sc.T := by linarith
  have h_le_1469 : 1 ≤ κ := by rw [hκ]; exact Nat.ceil_pos.mpr (by positivity)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h_le_1329 : (1 : ℝ) ≤ κ := by exact_mod_cast h_le_1469
  have continuous_matrix_eq : (1 : ℝ) ≤ Fintype.card G := by exact_mod_cast Fintype.card_pos
  have h_loc_19620 : (Fintype.card (residue_family G κ m) : ℝ) = Fintype.card G * κ * (m + 1) := by
    simp only [residue_family, Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = √(Fintype.card (residue_family G κ m) : ℝ) := ⟨_, rfl⟩
  rw [← hP] at h1 ⊢
  have h_le_2578 : (1 : ℝ) ≤ m + 1 := le_add_of_nonneg_left (Nat.cast_nonneg m)
  have h_le_3811 : (1 : ℝ) ≤ κ * (m + 1) := one_le_mul_of_one_le_of_one_le h_le_1329 h_le_2578
  have hM1 : (1 : ℝ) ≤ Fintype.card (residue_family G κ m) := by
    rw [h_loc_19620]; exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le continuous_matrix_eq h_le_1329) h_le_2578
  have hP1 : 1 ≤ P := by
    rw [hP, show (1 : ℝ) = √1 from Real.sqrt_one.symm]; exact Real.sqrt_le_sqrt hM1
  have hP0 : 0 ≤ P := by linarith
  have submodule_independence : √(Fintype.card G : ℝ) ≤ P := by
    rw [hP]; apply Real.sqrt_le_sqrt; rw [h_loc_19620, mul_assoc]
    exact le_mul_of_one_le_right (Nat.cast_nonneg _) h_le_3811
  have h_loc_20682 : √(Fintype.card G : ℝ) * √(ε * κ) ≤ √ε * P := by
    rw [hP, ← Real.sqrt_mul (Nat.cast_nonneg _), ← Real.sqrt_mul hε.le]
    apply Real.sqrt_le_sqrt
    rw [h_loc_19620]
    have h0 : 0 ≤ ε * (Fintype.card G * κ) := by positivity
    calc (Fintype.card G : ℝ) * (ε * κ) = ε * (Fintype.card G * κ) * 1 := by ring
      _ ≤ ε * (Fintype.card G * κ) * (m + 1) := mul_le_mul_of_nonneg_left h_le_2578 h0
      _ = ε * (Fintype.card G * κ * (m + 1)) := by ring
  have h_ne_zero_861 : 0 ≤ (C : ℝ) * m ^ 3 := by positivity
  have hB1 : √(Fintype.card G : ℝ) * ((C : ℝ) * m ^ 3 * √(ε * κ)) ≤ (C : ℝ) * m ^ 3 * √ε * P := by
    calc √(Fintype.card G : ℝ) * ((C : ℝ) * m ^ 3 * √(ε * κ))
        = (C : ℝ) * m ^ 3 * (√(Fintype.card G : ℝ) * √(ε * κ)) := by ring
      _ ≤ (C : ℝ) * m ^ 3 * (√ε * P) := mul_le_mul_of_nonneg_left h_loc_20682 h_ne_zero_861
      _ = (C : ℝ) * m ^ 3 * √ε * P := by ring
  have : Nonempty ↥𝓔 := h_arg_9053.to_subtype
  obtain ⟨decode_assignment, -, -, number_field_polynomial_4, -⟩ := Ari_102.PrimeLocalAnalysis.finsupp_dual_coordinate_relation (∀ α, ZMod (q α)) ∅
  obtain ⟨E2, -, -, double_block_equiv_1, -⟩ := Ari_102.PrimeLocalAnalysis.finsupp_dual_coordinate_relation ((∀ α, ZMod (q α)) × (G → EquivariantDomainMap 𝓔 N)) ∅
  have h_ne_zero_1155 : int_to_lex_product 0 S = 0 := by
    simp [int_to_lex_product, Real.zero_rpow (show (3 : ℝ) / 4 ≠ 0 by norm_num)]
  have he0 : 0 ≤ e := by
    have := h_arg_2889 none decode_assignment decode_assignment number_field_polynomial_4 number_field_polynomial_4 0 le_rfl zero_le_one
      (Ari_102.PrimeLocalAnalysis.FiniteMeasureModels.measure_eq_zero_of_forall_not fun o h => h rfl).le
    rw [h_ne_zero_1155, dist_self, mul_zero, add_zero] at this
    exact this
  have h_le_1001 : 0 ≤ o := by
    obtain ⟨u, -, hu⟩ := h_loc_1031 none decode_assignment number_field_polynomial_4
    exact dist_nonneg.trans hu
  have prime_bound_le : 0 ≤ δ' := by
    have := (hx none).2 (fun o => (E2 o).1) (fun o => (E2 o).2) double_block_equiv_1
    have h0 : 0 ≤ δ' * P := by rw [hP]; exact dist_nonneg.trans this
    by_contra hneg
    exact absurd h0 (not_le.mpr (mul_neg_of_neg_of_pos (lt_of_not_ge hneg) (lt_of_lt_of_le one_pos hP1)))
  have h_le_5161 : 0 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 7 := Real.rpow_nonneg adj_101 _
  obtain ⟨h_lt_46, finsupp_identity⟩ := scale_parameter_pos_inv_bound sc g i₀ hϖ h_loc_2635.1.2
  have h_lt_170 : 0 < ϖ := by exact_mod_cast h_lt_46
  have exists_ad_nilpotent_eigenvector_of_row_pairings : FiniteIndexData.lattice_point_condition (![0, 1, 2] : Fin 3 → ℤ) (1, 0) := ⟨by norm_num, fun v => by simp⟩
  have hz : ∀ i : Fin 3, FiniteIndexData.dist_le_of_observable_family_close (Inv_100.smul (bounded_weighted_family_estimate (marked_fiber_triple i)) (x (marked_fiber_triple i))) S (4 * max Λ 0) (4 * e) := by
    intro i
    refine FiniteIndexData.analytic_matrix_bounds_mono (FiniteIndexData.analytic_matrix_bounds_smul_1 _ (h_arg_2889 _)) ?_ ?_
    · have h4 := geometric_fiber_weight_le_four (marked_fiber_triple i)
      have hc0 : (0 : ℝ) ≤ (bounded_weighted_family_estimate (marked_fiber_triple i) : ℝ) := NNReal.coe_nonneg _
      calc ((bounded_weighted_family_estimate (marked_fiber_triple i) : ℝ≥0) : ℝ) * Λ ≤ (bounded_weighted_family_estimate (marked_fiber_triple i) : ℝ) * max Λ 0 :=
            mul_le_mul_of_nonneg_left (le_max_left _ _) hc0
        _ ≤ 4 * max Λ 0 := mul_le_mul_of_nonneg_right h4 (le_max_right _ _)
    · exact mul_le_mul_of_nonneg_right (geometric_fiber_weight_le_four _) he0
  have h_loc_11649 := FiniteIndexData.analytic_bounds_family zero_one_two_injective exists_ad_nilpotent_eigenvector_of_row_pairings (by norm_num) h_lt_170 Rx
    (z := fun i => Inv_100.smul (bounded_weighted_family_estimate (marked_fiber_triple i)) (x (marked_fiber_triple i))) hz
  have hM := FiniteIndexData.analytic_matrix_bounds_smul_1 3 h_loc_11649
  have lie_103 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  obtain ⟨h_arg_12500, h_loc_8940⟩ : ∃ h_arg_12500 : ℝ, h_arg_12500 = ((Fintype.card (residue_family G κ m) * N₁ : ℕ) : ℝ) / N := ⟨_, rfl⟩
  have h_le_1977 : 0 ≤ h_arg_12500 := by rw [h_loc_8940]; positivity
  have h_loc_2591 : ((Fintype.card (residue_family G κ m) * N₁ : ℕ) : ℝ) ≤ h_arg_12500 * N := by rw [h_loc_8940]; exact (div_mul_cancel₀ _ lie_103.ne').ge
  have h_le_4802 : h_arg_12500 ≤ 2 / sc.T := by
    rw [h_loc_8940, div_le_div_iff₀ lie_103 h_loc_18580]
    push_cast
    rw [h_loc_19620]
    have a1 : (κ : ℝ) * m ≤ ((κ : ℝ) * m) ^ C := le_self_pow₀ (one_le_mul_of_one_le_of_one_le h_le_1329 hm1) (by omega)
    have a2 : (1 : ℝ) ≤ (C : ℝ) ^ m := one_le_pow₀ (by exact_mod_cast (show 1 ≤ C by omega))
    have a3 : sc.T ^ 2 ≤ sc.T ^ c := pow_le_pow_right₀ pol_110 hc
    have le_one_sub_inv_mul : (N₁ : ℝ) * (κ * m) * sc.T ^ 2 ≤ N₁ * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C * sc.T ^ c := by
      calc (N₁ : ℝ) * (κ * m) * sc.T ^ 2 = N₁ * 1 * (κ * m) * sc.T ^ 2 := by ring
        _ ≤ N₁ * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C * sc.T ^ c := by gcongr
    have iterate_two_pow_le_ack : (m : ℝ) + 1 ≤ 2 * m := by linarith
    calc (Fintype.card G : ℝ) * κ * (m + 1) * N₁ * sc.T ≤ sc.T * κ * (2 * m) * N₁ * sc.T := by gcongr
      _ = 2 * ((N₁ : ℝ) * (κ * m) * sc.T ^ 2) := by ring
      _ ≤ 2 * N := by linarith
  have h_le_7527 : h_arg_12500 ≤ 1 := h_le_4802.trans (by rw [div_le_one h_loc_18580]; linarith)
  have h_loc_1740 := residue_shift_assoc_exception_card (N := N) (N₁ := N₁) 𝓔 q h_loc_2591
  have hact : ∀ d : residue_family G κ m → ZMod N₁,
      Function.Bijective fun a : (∀ α, ZMod (q α)) => combine_residue_families_1 (q := fun _ => N₁) a d := by
    intro d
    have : (fun a : (∀ α, ZMod (q α)) => combine_residue_families_1 (q := fun _ => N₁) a d) =
        fun a => a + fun α => (((d α).val : ℕ) : ZMod (q α)) := by
      funext a α; rfl
    rw [this]; exact (Equiv.addRight _).bijective
  have h3 := FiniteIndexData.shift_box_relation_comp (h_arg_9646 := combine_residue_families_1 (q := fun _ => N₁)) h1 h2 hact h_le_1977 h_le_7527
    (by convert h_loc_1740 using 4) hM
  have matrix_submodule_bound : 4 * max Λ 0 * int_to_lex_product h_arg_12500 S ≤ 8 * prime_power_residue_family_condition.neg_mul_error_bound sc 7 := lex_product_decay hT h_le_1977 h_le_4802 hS hΛ
  refine FiniteIndexData.family_le_mono h3 ?_
  have matrix_comparison_of_local_data : 0 ≤ int_to_lex_product h_arg_12500 S := Real.sqrt_nonneg _
  have f2 : √(Fintype.card G : ℝ) * prime_power_residue_family_condition.neg_mul_error_bound sc 7 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 7 * P :=
    (mul_le_mul_of_nonneg_right submodule_independence h_le_5161).trans_eq (mul_comm _ _)
  have map_ring_bifiltration_exp_mul_exp : e ≤ e * P := le_mul_of_one_le_right he0 hP1
  have lie_bracket_matrix_intertwine : prime_power_residue_family_condition.neg_mul_error_bound sc 7 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 7 * P := le_mul_of_one_le_right h_le_5161 hP1
  have h_lt_263 : 0 ≤ √ε := Real.sqrt_nonneg _
  have g1 : 0 ≤ (C₁ : ℝ) * ((C : ℝ) * m ^ 3 * √ε) * P := by positivity
  have g2 : 0 ≤ (C₁ : ℝ) * e * P := by positivity
  have lift_compatibility_of_intertwining : 0 ≤ δ' * P := mul_nonneg prime_bound_le hP0
  have level_subgroup_of_matrix_and_polynomial : 0 ≤ o * P := mul_nonneg h_le_1001 hP0
  have polynomial_bound_of_joint_filtration : 0 ≤ (C : ℝ) * m ^ 3 * √ε * P := by positivity
  have determinant_bounds_of_local_subgroups : 0 ≤ e * P := mul_nonneg he0 hP0
  have continuous_polynomial_of_lie_reduction : 0 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 7 * P := mul_nonneg h_le_5161 hP0
  push_cast
  linarith only [hB1, f2, map_ring_bifiltration_exp_mul_exp, lie_bracket_matrix_intertwine, finsupp_identity, matrix_submodule_bound, g1, g2, lift_compatibility_of_intertwining, level_subgroup_of_matrix_and_polynomial, polynomial_bound_of_joint_filtration, determinant_bounds_of_local_subgroups, continuous_polynomial_of_lie_reduction]

end ExtendedRiemannHypothesis_1.SignedPairingIdentities
