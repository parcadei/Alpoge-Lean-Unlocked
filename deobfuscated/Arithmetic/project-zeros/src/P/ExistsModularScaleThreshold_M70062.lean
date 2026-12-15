module
public import P.EqZeroOfGridVanishing_M91130
public import P.DivisibilityScaleBound_M95805
public import P.CombineResidueCoordinatesBijective_M33401
public import P.InvariantFamilyExtension_M19419
public import P.SiegelUniformizationFstOfProd_M67785
public import P.InvariantSiegelFamilyExt_M89178
public import P.ValuationConditionComp_M23119
public import P.RootCertificateAffineRelation_M70208
public import P.LeRpowInvOfPowLe_M73919

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.Base.FiniteResidueFamily

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.Filter ExtendedRiemannHypothesis_1.SignedPairingIdentities

theorem exists_modular_scale_threshold_3 (hH : com_125.galois_field_measure_condition) : ∃ h_arg_3977 : ℕ, ∀ ce : ℕ, h_arg_3977 ≤ ce → ∀ BoundedProjectionData cs : ℕ, ∃ C c : ℕ, ∀ (B x : ℝ) (w : com_125.FlatUltrafilterModel) (sc : RationalUltrascale)
    (h η ε Θ : ℝ) (m κ kl linear_approximation_filter N R : ℕ) [NeZero N], ∀ hS : ModularScaleParameters ce C c B x sc h η ε Θ m κ kl linear_approximation_filter N R,
    ∀ 𝓔 : Finset (NormalizedWeightCoordinates κ m → ℤ), weight_encoding_condition BoundedProjectionData 𝓔 N →
    ∀ (U δ e₁ S Λ e R' D o : ℝ),
      (N : ℝ) * (BoundedProjectionData : ℝ) ^ m * ((κ : ℝ) * m) ^ BoundedProjectionData * (h * sc.T) ^ c ≤ Real.exp (3 * sc.n * Real.log sc.Y) → sc.T ^ (1 / 1000 : ℝ) / 10 ≤ U → U ≤ 9 / 20 * sc.T ^ (1 / 1000 : ℝ) →
      S ≤ sc.T ^ (1 / 1000 : ℝ) → Real.log 𝓔.card + Fintype.card (NormalizedWeightCoordinates κ m) * Real.log N ≤ S →
      0 ≤ Λ → Λ ≤ sc.T ^ (1 / 100 : ℝ) → 0 ≤ D → D ≤ h * sc.T → 1 ≤ R' → R' ≤ sc.T ^ (1 / 2 : ℝ) →
      0 ≤ δ → 0 ≤ e₁ → 0 ≤ e → 0 ≤ o →
      (∀ (Q : ℕ) [NeZero Q], (∃ k : ℕ, Q = 2 ^ k) → (N : ℝ) * (BoundedProjectionData : ℝ) ^ m * ((κ : ℝ) * m) ^ BoundedProjectionData * (h * sc.T) ^ c ≤ Q → (3 * sc.n * Real.log sc.Y) ≤ Real.log Q → Real.log Q ≤ U →
        ∀ J : ∀ α : NormalizedWeightCoordinates κ m, w.InvariantPairApproximation sc Q ((root_enumeration_certificate_at_scale η m α.2).concatenate_intervals h η),
          Le (translate_weight_coordinates 𝓔 N Q) (Inv_100.smul (m : ℝ≥0) (Inv_100.wei_100 fun α => (J α).toEquivariantApproximation.toInv_100)) (lattice_span_locus_mono (w := w) 𝓔 N (nonnegative_scale_2 h) R)
            (δ * Real.sqrt (Fintype.card (NormalizedWeightCoordinates κ m)))) →
      (∀ (N₁ : ℕ) [NeZero N₁], (N₁ : ℝ) * (BoundedProjectionData : ℝ) ^ m * ((κ : ℝ) * m) ^ BoundedProjectionData * sc.T ^ cs ≤ N →
          ((BoundedProjectionData : ℝ) / ε) ^ m * sc.T ^ cs ≤ N₁ →
          ∀ ζ : ∀ α : NormalizedWeightCoordinates κ m, ResidueCellEstimate w sc N₁ (finite_ball_weight_3 hS.eq_zero_of_grid_vanishing kl kl linear_approximation_filter α), (∀ α, prime_power_residue_family_condition.ResidueMomentBounds (ζ α)) →
          Le (twist_equivariant_map (𝓔 := 𝓔) (N₁ := N₁)) (lattice_span_locus_mono (w := w) 𝓔 N (nonnegative_scale_2 h) R) (Inv_100.smul (5 * m : ℝ≥0) (Inv_100.wei_100 fun α => (ζ α).toInv_100)) e₁) →
      dist_le_of_observable_family_close (lattice_span_locus_mono (w := w) 𝓔 N (nonnegative_scale_2 h) R) S Λ e → cartier_image_condition (lattice_span_locus_mono (w := w) 𝓔 N (nonnegative_scale_2 h) R) R' D o →
      prime_power_residue_family_condition.siegel_scale_bounds sc (fun α : NormalizedWeightCoordinates κ m => (scaled_root_enumeration_certificate η m α.2).concatenate_intervals h η) (normalized_invariant_siegel_family (w := w) 𝓔 N (nonnegative_scale_2 h) R) (3 * sc.n * Real.log sc.Y) (U - 10 * Real.log sc.T) (C * δ + prime_power_residue_family_condition.neg_mul_error_bound sc 9) := by
  classical
  refine ⟨0, fun ce _ BoundedProjectionData cs => ?_⟩
  obtain ⟨block_matrix_complexity_bound, hE⟩ := WeightedSum_1.exists_scale_extension_threshold hH ce
  refine ⟨1, max block_matrix_complexity_bound 20000, ?_⟩
  intro B x w sc h η ε Θ m κ kl linear_approximation_filter N R _ hS 𝓔 h_loc_24376 U δ e₁ S Λ e R' D o h_loc_9699 dedekind_valuation double_le_scaled_pow hS1 hS2 h_le_3902 h_le_4055 hD0 hD1
    hR1 h_le_389 hδ he₁ he ho h_le_2504 h_arg_14647 h_arg_11215 h_arg_8111
  set c : ℕ := max block_matrix_complexity_bound 20000 with h_arg_12545
  have h_loc_15537 : block_matrix_complexity_bound ≤ c := le_max_left _ _
  have hc : 20000 ≤ c := le_max_right _ _
  have h_loc_7234 : (100 : ℝ) ≤ Θ := hS.hundred_le_theta
  have h_le_5806 : (1 : ℝ) ≤ Θ := by linarith
  have h_le_3767 : (0 : ℝ) ≤ Θ := by linarith
  have ten_101 : Θ ^ c ≤ sc.T := hS.finite_family_condition_35
  have hTi : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc := hS.exists_small_power_specialization
  have combined_bound_eq : (3 : ℝ) ≤ sc.T :=
    le_trans (by norm_num : (3 : ℝ) ≤ 10) (le_trans (le_self_pow₀ (by norm_num) (by norm_num)) hTi.1)
  have pol_110 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) combined_bound_eq
  have adj_101 : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos pol_110
  have h_loc_3903 : 1 ≤ Real.log sc.T := by
    rw [Real.le_log_iff_exp_le adj_101]
    have := Real.exp_one_lt_d9
    linarith
  have h_loc_3568 : ∀ k : ℕ, k ≤ c → Θ ^ k ≤ sc.T := fun k hk => le_trans (pow_le_pow_right₀ h_le_5806 hk) ten_101
  have h_loc_18248 : Θ ^ 3 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have := NonnegativeLogBounds.le_rpow_inv_of_pow_le (a := Θ ^ 3) (T := sc.T) 1000 (by norm_num) (by positivity)
      (by rw [← pow_mul]; exact h_loc_3568 _ (by omega))
    rwa [show ((1000 : ℕ) : ℝ)⁻¹ = (1 / 1000 : ℝ) by norm_num] at this
  have h_le_5012 : Θ ^ 10 ≤ sc.T ^ (1 / 2000 : ℝ) := by
    have := NonnegativeLogBounds.le_rpow_inv_of_pow_le (a := Θ ^ 10) (T := sc.T) 2000 (by norm_num) (by positivity)
      (by rw [← pow_mul]; exact h_loc_3568 _ (by omega))
    rwa [show ((2000 : ℕ) : ℝ)⁻¹ = (1 / 2000 : ℝ) by norm_num] at this
  have h_loc_18056 : (80000 : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ) :=
    le_trans (le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h_loc_7234 10)) h_le_5012
  have hyz : sc.T ^ (1 / 1000 : ℝ) = (sc.T ^ (1 / 2000 : ℝ)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul adj_101.le]
    norm_num
  have h_loc_5242 : Real.log sc.T ≤ 2000 * sc.T ^ (1 / 2000 : ℝ) := by
    have h1 : Real.log (sc.T ^ (1 / 2000 : ℝ)) = (1 / 2000) * Real.log sc.T := Real.log_rpow adj_101 _
    have h2 := Real.log_le_sub_one_of_pos (show 0 < sc.T ^ (1 / 2000 : ℝ) by linarith)
    linarith
  have h_loc_7344 : 40 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) := by
    rw [hyz, sq]
    have h1 := mul_le_mul_of_nonneg_right h_loc_18056 (by linarith : (0 : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ))
    linarith
  have hy0 : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg adj_101.le _
  have he1 : 0 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 1 := Real.rpow_nonneg adj_101.le _
  have h_le_5559 : prime_power_residue_family_condition.neg_mul_error_bound sc 1 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 6 := by
    simp only [prime_power_residue_family_condition.neg_mul_error_bound]
    exact Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
  have h_le_559 : 2 * prime_power_residue_family_condition.neg_mul_error_bound sc 6 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 9 := by
    simp only [prime_power_residue_family_condition.neg_mul_error_bound]
    have hsplit : sc.T ^ (-((1 / 3 : ℝ) ^ 9)) =
        sc.T ^ ((1 / 3 : ℝ) ^ 6 - (1 / 3 : ℝ) ^ 9) * sc.T ^ (-((1 / 3 : ℝ) ^ 6)) := by
      rw [← Real.rpow_add adj_101]
      congr 1
      ring
    have has_independent_restrictions : sc.T ^ (1 / 2000 : ℝ) ≤ sc.T ^ ((1 / 3 : ℝ) ^ 6 - (1 / 3 : ℝ) ^ 9) :=
      Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
    have hp0 : 0 ≤ sc.T ^ (-((1 / 3 : ℝ) ^ 6)) := Real.rpow_nonneg adj_101.le _
    rw [hsplit]
    have h1 := mul_le_mul_of_nonneg_right (le_trans (by linarith : (2 : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ)) has_independent_restrictions) hp0
    linarith
  have hε0 : 0 < ε := hS.ε_pos
  have h_le_1469 : 0 < κ := by
    rw [hS.kappa_eq_ceil_inv_sq]
    exact Nat.ceil_pos.2 (pow_pos (inv_pos.2 hε0) 2)
  haveI : Nonempty (NormalizedWeightCoordinates κ m) := ⟨(⟨0, h_le_1469⟩, 0)⟩
  have hσ : (Fintype.card (NormalizedWeightCoordinates κ m) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have hcard : (Fintype.card (NormalizedWeightCoordinates κ m) : ℝ) = κ * (m + 1) := by
      simp only [NormalizedWeightCoordinates, Fintype.card_prod, Fintype.card_fin]
      push_cast
      ring
    rw [hcard]
    have hk := hS.local_log_condition
    have hm := hS.log_eq
    have h1 : (κ : ℝ) * (m + 1) ≤ Θ * (Θ + 1) := mul_le_mul hk (by linarith) (by positivity) h_le_3767
    have abv_100 : Θ + 1 ≤ Θ * Θ := by linarith [mul_le_mul_of_nonneg_right h_loc_7234 h_le_3767]
    have h2 : Θ * (Θ + 1) ≤ Θ ^ 3 :=
      le_trans (mul_le_mul_of_nonneg_left abv_100 h_le_3767) (le_of_eq (by ring))
    linarith
  have hM1 : (1 : ℝ) ≤ Real.sqrt (Fintype.card (NormalizedWeightCoordinates κ m)) := by
    rw [Real.one_le_sqrt]
    have : 0 < Fintype.card (NormalizedWeightCoordinates κ m) := Fintype.card_pos
    exact_mod_cast this
  have hN2 : (2 : ℝ) ≤ N := by
    have h1 := hS.eight_le_level
    have ha : (1 : ℝ) ≤ (((1 : ℕ) : ℝ) / ε) ^ (2 * m) := by
      apply one_le_pow₀
      rw [Nat.cast_one, one_div]
      exact (one_le_inv₀ hε0).2 (by linarith [hS.epsilon_le_one_div_hundred])
    have hb : (1 : ℝ) ≤ ((κ : ℝ) * m) ^ (1 : ℕ) := by
      rw [pow_one]
      have h3 : (1 : ℝ) ≤ κ := by exact_mod_cast h_le_1469
      have h4 : (1 : ℝ) ≤ m := by exact_mod_cast hS.m_pos
      exact one_le_mul_of_one_le_of_one_le h3 h4
    have nor_101 : (2 : ℝ) ≤ sc.T ^ c := le_trans (by linarith) (le_self_pow₀ pol_110 (by omega))
    have hab : (1 : ℝ) ≤ (((1 : ℕ) : ℝ) / ε) ^ (2 * m) * ((κ : ℝ) * m) ^ (1 : ℕ) :=
      one_le_mul_of_one_le_of_one_le ha hb
    calc (2 : ℝ) ≤ sc.T ^ c := nor_101
      _ ≤ (((1 : ℕ) : ℝ) / ε) ^ (2 * m) * ((κ : ℝ) * m) ^ (1 : ℕ) * sc.T ^ c :=
          le_mul_of_one_le_left (pow_nonneg adj_101.le c) hab
      _ ≤ N := h1
  have hA1 : (1 : ℝ) ≤ (N : ℝ) * (BoundedProjectionData : ℝ) ^ m * ((κ : ℝ) * m) ^ BoundedProjectionData := by
    obtain ⟨e0, he0⟩ := h_loc_24376.1
    have hb := h_loc_24376.2.2 (⟨e0, he0⟩, fun _ => 1) (⟨0, h_le_1469⟩, 0)
    have h_loc_4942 : 2 ≤ N := by exact_mod_cast hN2
    haveI : Fact (1 < N) := ⟨by omega⟩
    have eva_108 : domain_weight_vector 𝓔 N (⟨e0, he0⟩, fun _ => 1) (⟨0, h_le_1469⟩, 0) ≠ 0 := by
      show (N : ℤ) * e0 (⟨0, h_le_1469⟩, 0) + (((1 : ZMod N).val : ℕ) : ℤ) ≠ 0
      rw [ZMod.val_one]
      intro h0
      have hd : (N : ℤ) ∣ 1 := ⟨-(e0 (⟨0, h_le_1469⟩, 0)), by push_cast at h0; linear_combination h0⟩
      have := Int.eq_one_of_dvd_one (by positivity) hd
      omega
    have h1 : (1 : ℝ) ≤ |((domain_weight_vector 𝓔 N (⟨e0, he0⟩, fun _ => 1) (⟨0, h_le_1469⟩, 0) : ℤ) : ℝ)| := by
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs eva_108
    linarith
  have h_le_3732 : 1 ≤ h := le_trans (one_le_pow₀ pol_110) hS.exists_normal_closure_valuations.scale_pow_le_2
  have h_loc_16353 : sc.T ≤ h * sc.T := le_mul_of_one_le_left adj_101.le h_le_3732
  have h_le_7476 : sc.T ^ 4 ≤ (h * sc.T) ^ c :=
    le_trans (pow_le_pow_left₀ adj_101.le h_loc_16353 4) (pow_le_pow_right₀ (by linarith) (by omega))
  have h_le_6530 : 0 ≤ (h * sc.T) ^ c := le_trans (by positivity) h_le_7476
  have hlo : (h * sc.T) ^ c ≤ Real.exp (3 * sc.n * Real.log sc.Y) :=
    le_trans (le_mul_of_one_le_left h_le_6530 hA1) h_loc_9699
  have hΓ : Real.log (Fintype.card (EquivariantDomainMap 𝓔 N)) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have hc1 : (Fintype.card (EquivariantDomainMap 𝓔 N) : ℝ) = (𝓔.card : ℝ) * (N : ℝ) ^ Fintype.card (NormalizedWeightCoordinates κ m) := by
      simp [EquivariantDomainMap, Fintype.card_prod, Fintype.card_fun, ZMod.card]
    have h_loc_1940 : (0 : ℝ) < 𝓔.card := by exact_mod_cast h_loc_24376.1.card_pos
    have lie_103 : (0 : ℝ) < N := by linarith
    rw [hc1, Real.log_mul h_loc_1940.ne' (by positivity), Real.log_pow]
    linarith
  have hU' : U - 10 * Real.log sc.T + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have h_cont_47 : ∀ (Q : ℕ) [NeZero Q], (h * sc.T) ^ c ≤ Q → 3 * sc.n * Real.log sc.Y ≤ Real.log Q →
      Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) → ∀ i : ℕ, Nonempty (w.InvariantPairApproximation sc Q ((root_enumeration_certificate_at_scale η m i).concatenate_intervals h η)) :=
    fun Q _ => hE c h_loc_15537 1 B x w sc h η ε Θ m κ kl linear_approximation_filter N R hS Q
  haveI : Nonempty ↥𝓔 := h_loc_24376.1.to_subtype
  obtain ⟨y₀, hy₀⟩ : ∃ y : Inv_100 w (NormalizedWeightCoordinates κ m → ZMod N), y = push (exi_108 (Equiv.prodComm (NormalizedWeightCoordinates κ m → ZMod N) ↥𝓔)
      (FiniteIndexData.uniform_fibers_of_equiv _) (square_corner_bounds_map (5 * m : ℝ≥0) Prod.fst (lattice_span_locus_mono (w := w) 𝓔 N (nonnegative_scale_2 h) R))) := ⟨_, rfl⟩
  have h_loc_20990 : prime_power_residue_family_condition.siegel_scale_bounds sc (fun α : NormalizedWeightCoordinates κ m => (root_enumeration_certificate_at_scale η m α.2).concatenate_intervals h η) (Inv_100.smul ((m : ℝ≥0)⁻¹) y₀)
      (3 * sc.n * Real.log sc.Y) (U - 10 * Real.log sc.T) (δ + prime_power_residue_family_condition.neg_mul_error_bound sc 6 + 2 * prime_power_residue_family_condition.neg_mul_error_bound sc 1) := by
    intro Q _ hQq h_loc_16921 J
    obtain ⟨e₀, he₀⟩ : ∃ k : ℕ, k = ⌊U / Real.log 2⌋₊ := ⟨_, rfl⟩
    obtain ⟨Q₀, h_monic_37⟩ : ∃ Q' : ℕ, Q' = 2 ^ e₀ := ⟨_, rfl⟩
    haveI : NeZero Q₀ := ⟨by rw [h_monic_37]; exact pow_ne_zero _ two_ne_zero⟩
    have exc_100 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h_loc_11107 : Real.log 2 < 1 := by
      have := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num)
      linarith
    have h_loc_10578 : 0 ≤ U := le_trans (by positivity) dedekind_valuation
    have h_le_8335 : Real.log (Q₀ : ℝ) = e₀ * Real.log 2 := by
      rw [h_monic_37, Nat.cast_pow, Real.log_pow]
      norm_num
    have h_le_8665 : Real.log (Q₀ : ℝ) ≤ U := by
      rw [h_le_8335]
      have h1 : (e₀ : ℝ) ≤ U / Real.log 2 := by
        rw [he₀]
        exact Nat.floor_le (div_nonneg h_loc_10578 exc_100.le)
      calc (e₀ : ℝ) * Real.log 2 ≤ U / Real.log 2 * Real.log 2 := mul_le_mul_of_nonneg_right h1 exc_100.le
        _ = U := div_mul_cancel₀ U exc_100.ne'
    have h_le_7453 : U - 1 ≤ Real.log (Q₀ : ℝ) := by
      rw [h_le_8335]
      have h1 : U / Real.log 2 < e₀ + 1 := by
        rw [he₀]
        exact Nat.lt_floor_add_one _
      rw [div_lt_iff₀ exc_100] at h1
      linarith
    have h_loc_5032 := h_loc_16921 (⟨0, h_le_1469⟩, 0)
    have h_le_7031 : 3 * sc.n * Real.log sc.Y ≤ Real.log (Q₀ : ℝ) := by linarith [h_loc_5032.1, h_loc_5032.2]
    have h_lt_460 : (0 : ℝ) < Q₀ := by
      rw [h_monic_37]
      positivity
    have h_le_5546 : Real.exp (3 * sc.n * Real.log sc.Y) ≤ Q₀ := NonnegativeLogBounds.exp_le_mul_pow_div_pow h_lt_460 h_le_7031
    have h_loc_5930 : (N : ℝ) * (BoundedProjectionData : ℝ) ^ m * ((κ : ℝ) * m) ^ BoundedProjectionData * (h * sc.T) ^ c ≤ Q₀ := le_trans h_loc_9699 h_le_5546
    have h_le_5120 : (h * sc.T) ^ c ≤ Q₀ := le_trans hlo h_le_5546
    have h_loc_8582 : Real.log (Q₀ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
    have J₀ : ∀ α : NormalizedWeightCoordinates κ m, w.InvariantPairApproximation sc Q₀ ((root_enumeration_certificate_at_scale η m α.2).concatenate_intervals h η) :=
      fun α => Classical.choice (h_cont_47 Q₀ h_le_5120 h_le_7031 h_loc_8582 α.2)
    have H1 := h_le_2504 Q₀ ⟨e₀, h_monic_37⟩ h_loc_5930 h_le_7031 h_le_8665 J₀
    have hex₀ : ∀ (Q' : ℕ) [NeZero Q'], Q₀ ≤ Q' → Real.log Q' ≤ sc.T ^ (1 / 1000 : ℝ) →
        ∀ α : NormalizedWeightCoordinates κ m, Nonempty (w.InvariantPairApproximation sc Q' ((root_enumeration_certificate_at_scale η m α.2).concatenate_intervals h η)) := by
      intro Q' _ hQQ' h_arg_11737 α
      have h1 : (Q₀ : ℝ) ≤ Q' := by exact_mod_cast hQQ'
      exact h_cont_47 Q' (le_trans h_le_5120 h1) (le_trans h_le_7031 (Real.log_le_log h_lt_460 h1)) h_arg_11737 α.2
    have ht : ∀ (γ : EquivariantDomainMap 𝓔 N) (α : NormalizedWeightCoordinates κ m), (|((-((N : ℤ) * γ.1.1 α) : ℤ) : ℝ)|) * sc.T ^ 4 ≤ Q₀ := by
      intro γ α
      have hb := h_loc_24376.2.2 (γ.1, 0) α
      have hr : domain_weight_vector 𝓔 N (γ.1, 0) α = (N : ℤ) * γ.1.1 α := by simp [domain_weight_vector]
      rw [hr] at hb
      have h1 : |((-((N : ℤ) * γ.1.1 α) : ℤ) : ℝ)| = |(((N : ℤ) * γ.1.1 α : ℤ) : ℝ)| := by
        push_cast
        exact abs_neg _
      rw [h1]
      calc |(((N : ℤ) * γ.1.1 α : ℤ) : ℝ)| * sc.T ^ 4
          ≤ (N : ℝ) * (BoundedProjectionData : ℝ) ^ m * ((κ : ℝ) * m) ^ BoundedProjectionData * sc.T ^ 4 :=
            mul_le_mul_of_nonneg_right hb (by positivity)
        _ ≤ (N : ℝ) * (BoundedProjectionData : ℝ) ^ m * ((κ : ℝ) * m) ^ BoundedProjectionData * (h * sc.T) ^ c :=
            mul_le_mul_of_nonneg_left h_le_7476 (by linarith)
        _ ≤ Q₀ := h_loc_5930
    have H2 := IndexedResidueSets.uniform_residue_profile_estimate (p := fun α : NormalizedWeightCoordinates κ m => (root_enumeration_certificate_at_scale η m α.2).concatenate_intervals h η) hTi hσ hΓ Q₀
      (by linarith) (by linarith) hex₀ J₀ (fun (γ : EquivariantDomainMap 𝓔 N) (α : NormalizedWeightCoordinates κ m) => -((N : ℤ) * γ.1.1 α)) ht 5
      (by norm_num)
    have h_loc_6767 := le_smul H2 (m : ℝ≥0)
    have hiff : ∀ a a' : EquivariantDomainMap 𝓔 N, (fun (γ : EquivariantDomainMap 𝓔 N) (α : NormalizedWeightCoordinates κ m) => -((N : ℤ) * γ.1.1 α)) a =
        (fun (γ : EquivariantDomainMap 𝓔 N) (α : NormalizedWeightCoordinates κ m) => -((N : ℤ) * γ.1.1 α)) a' ↔ a.1 = a'.1 := by
      intro a a'
      have lie_103 : (N : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne N
      constructor
      · intro hh
        apply Subtype.ext
        funext α
        have h1 := congrFun hh α
        simp only [neg_inj] at h1
        exact mul_left_cancel₀ lie_103 h1
      · intro hh
        funext α
        simp only [hh]
    have h_loc_9325 : square_corner_bounds_map (5 * m : ℝ≥0) Prod.fst (lattice_span_locus_mono (w := w) 𝓔 N (nonnegative_scale_2 h) R) =
        add (lattice_span_locus_mono (w := w) 𝓔 N (nonnegative_scale_2 h) R) (complex_period_condition.invariant_siegel_family (5 * m : ℝ≥0) (Prod.fst : EquivariantDomainMap 𝓔 N → ↥𝓔)) :=
      FiniteMeasureSpaces_1.invariant_siegel_family_ext_1 rfl
    have h_loc_14192 : square_corner_bounds_map (5 * m : ℝ≥0) Prod.fst (lattice_span_locus_mono (w := w) 𝓔 N (nonnegative_scale_2 h) R) =
        add (Inv_100.smul (m : ℝ≥0) (complex_period_condition.invariant_siegel_family (w := w) 5
          (fun (γ : EquivariantDomainMap 𝓔 N) (α : NormalizedWeightCoordinates κ m) => -((N : ℤ) * γ.1.1 α)))) (lattice_span_locus_mono (w := w) 𝓔 N (nonnegative_scale_2 h) R) := by
      apply FiniteMeasureSpaces_1.invariant_siegel_family_ext_1
      funext X
      show (lattice_span_locus_mono (w := w) 𝓔 N (nonnegative_scale_2 h) R).Y X ⊞₂ (5 * m : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => (X o).1) =
        (m : ℝ≥0) • ((5 : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction
          (fun o => (fun (γ : EquivariantDomainMap 𝓔 N) (α : NormalizedWeightCoordinates κ m) => -((N : ℤ) * γ.1.1 α)) (X o))) ⊞₂
          (lattice_span_locus_mono (w := w) 𝓔 N (nonnegative_scale_2 h) R).Y X
      rw [MetricCone.binary_sum_comm, smul_smul, mul_comm (m : ℝ≥0) 5]
      congr 2
      exact (NonnegativeLogBounds.valuation_matrix_precomp_congr X _ (Prod.fst : EquivariantDomainMap 𝓔 N → ↥𝓔) hiff).symm
    have h₁ : Le (translate_weight_coordinates 𝓔 N Q₀) (Inv_100.smul (m : ℝ≥0) (Inv_100.wei_100 fun α => (J₀ α).toEquivariantApproximation.toInv_100))
        (square_corner_bounds_map (5 * m : ℝ≥0) Prod.fst (lattice_span_locus_mono (w := w) 𝓔 N (nonnegative_scale_2 h) R))
        (δ * Real.sqrt (Fintype.card (NormalizedWeightCoordinates κ m))) := by
      rw [h_loc_9325]
      exact le_add_right_1 H1 _
    have h₂ : Le (fun (B : NormalizedWeightCoordinates κ m → ZMod Q₀) (γ : EquivariantDomainMap 𝓔 N) α => B α + (((-((N : ℤ) * γ.1.1 α)) : ℤ) : ZMod Q₀))
        (Inv_100.smul (m : ℝ≥0) (Inv_100.wei_100 fun α => (J₀ α).toEquivariantApproximation.toInv_100))
        (square_corner_bounds_map (5 * m : ℝ≥0) Prod.fst (lattice_span_locus_mono (w := w) 𝓔 N (nonnegative_scale_2 h) R)) ((m : ℝ≥0) * prime_power_residue_family_condition.neg_mul_error_bound sc 6) := by
      rw [h_loc_14192]
      exact le_add_right_1 h_loc_6767 _
    have h₃ := le_comp_add h₁ h₂
    have h₄ := action_le_reindex h₃ (FiniteIndexData.uniform_fibers_of_equiv (Equiv.prodComm (NormalizedWeightCoordinates κ m → ZMod N) ↥𝓔))
    have h₅ : Le combine_residue_families_1 (Inv_100.smul (m : ℝ≥0) (Inv_100.wei_100 fun α => (J₀ α).toEquivariantApproximation.toInv_100)) y₀
        (δ * Real.sqrt (Fintype.card (NormalizedWeightCoordinates κ m)) + (m : ℝ≥0) * prime_power_residue_family_condition.neg_mul_error_bound sc 6) := by
      rw [hy₀]
      refine le_push_of_le (fun a p => ?_) h₄
      funext α
      simp only [translate_weight_coordinates, domain_weight_vector, combine_residue_families_1, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
      push_cast
      ring
    have h₆ := le_smul h₅ ((m : ℝ≥0)⁻¹)
    have hm0 : (m : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 (by have := hS.m_pos; omega)
    have eval2_smul_of_is_homogeneous : Inv_100.smul ((m : ℝ≥0)⁻¹) (Inv_100.smul (m : ℝ≥0) (Inv_100.wei_100 fun α => (J₀ α).toEquivariantApproximation.toInv_100)) =
        Inv_100.wei_100 fun α => (J₀ α).toEquivariantApproximation.toInv_100 := by
      apply FiniteMeasureSpaces_1.invariant_siegel_family_ext_1
      funext X
      show (m : ℝ≥0)⁻¹ • (m : ℝ≥0) • _ = _
      rw [smul_smul, inv_mul_cancel₀ hm0, one_smul]
    rw [eval2_smul_of_is_homogeneous] at h₆
    have h₇ : Le combine_residue_families_1 (Inv_100.wei_100 fun α => (J₀ α).toEquivariantApproximation.toInv_100) (Inv_100.smul ((m : ℝ≥0)⁻¹) y₀)
        ((δ + prime_power_residue_family_condition.neg_mul_error_bound sc 6) * Real.sqrt (Fintype.card (NormalizedWeightCoordinates κ m))) := by
      refine family_le_mono h₆ ?_
      have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hS.m_pos
      have h_loc_24250 : (m : ℝ) ≠ 0 := by positivity
      have h_le_3914 : 0 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 6 := Real.rpow_nonneg adj_101.le _
      have hs0 : 0 ≤ Real.sqrt (Fintype.card (NormalizedWeightCoordinates κ m)) := Real.sqrt_nonneg _
      have hmi : (m : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hm1
      have h_ne_zero_183 : 0 ≤ (m : ℝ)⁻¹ := by positivity
      have hds : 0 ≤ δ * Real.sqrt (Fintype.card (NormalizedWeightCoordinates κ m)) := mul_nonneg hδ hs0
      simp only [NNReal.coe_inv, NNReal.coe_natCast]
      calc (m : ℝ)⁻¹ * (δ * Real.sqrt (Fintype.card (NormalizedWeightCoordinates κ m)) + m * prime_power_residue_family_condition.neg_mul_error_bound sc 6)
          = (m : ℝ)⁻¹ * (δ * Real.sqrt (Fintype.card (NormalizedWeightCoordinates κ m))) + prime_power_residue_family_condition.neg_mul_error_bound sc 6 := by
            rw [mul_add, ← mul_assoc (m : ℝ)⁻¹ (m : ℝ), inv_mul_cancel₀ h_loc_24250, one_mul]
        _ ≤ δ * Real.sqrt (Fintype.card (NormalizedWeightCoordinates κ m)) + prime_power_residue_family_condition.neg_mul_error_bound sc 6 * Real.sqrt (Fintype.card (NormalizedWeightCoordinates κ m)) := by
            have h1 := mul_le_of_le_one_left hds hmi
            have h2 := le_mul_of_one_le_right h_le_3914 hM1
            linarith
        _ = (δ + prime_power_residue_family_condition.neg_mul_error_bound sc 6) * Real.sqrt (Fintype.card (NormalizedWeightCoordinates κ m)) := by ring
    have hq4 : ∀ α : NormalizedWeightCoordinates κ m, ((fun _ : NormalizedWeightCoordinates κ m => N) α : ℝ) * sc.T ^ 4 ≤ Q α := by
      intro α
      have h1 : sc.T ^ 4 ≤ sc.T ^ 10 := pow_le_pow_right₀ pol_110 (by norm_num)
      exact le_trans (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)) (hQq α)
    have h_mem_608 : ∀ α : NormalizedWeightCoordinates κ m, (Q α : ℝ) * sc.T ^ 4 ≤ ((fun _ : NormalizedWeightCoordinates κ m => Q₀) α : ℝ) := by
      intro α
      have h_loc_7882 : (0 : ℝ) < Q α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Q α))
      have hpos : (0 : ℝ) < Q α * sc.T ^ 4 := by positivity
      show (Q α : ℝ) * sc.T ^ 4 ≤ Q₀
      rw [← Real.log_le_log_iff hpos h_lt_460, Real.log_mul h_loc_7882.ne' (by positivity), Real.log_pow]
      have := (h_loc_16921 α).2
      push_cast
      linarith
    exact prime_power_residue_family_condition.comparison_of_bijective_action (Q₀ := fun _ : NormalizedWeightCoordinates κ m => Q₀) (Q := Q) hTi hσ (Inv_100.smul ((m : ℝ≥0)⁻¹) y₀)
      (fun _ => h_loc_8582) J₀ h₇ hq4 h_mem_608 J
  have hA2 := prime_power_residue_family_condition.invariant_family_extension_1 hTi hσ hU' ((5 : ℝ≥0)⁻¹) (Inv_100.smul ((m : ℝ≥0)⁻¹) y₀)
    (fun Q _ _ h_loc_16921 α => by
      have h_ne_zero_368 : (0 : ℝ) < Q α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Q α))
      exact h_cont_47 (Q α) (le_trans hlo (NonnegativeLogBounds.exp_le_mul_pow_div_pow h_ne_zero_368 (h_loc_16921 α).1)) (h_loc_16921 α).1
        (le_trans (h_loc_16921 α).2 hU') α.2) h_loc_20990
  have hp : (fun α : NormalizedWeightCoordinates κ m => (5 : ℝ≥0)⁻¹ • (root_enumeration_certificate_at_scale η m α.2).concatenate_intervals h η) =
      fun α => (scaled_root_enumeration_certificate η m α.2).concatenate_intervals h η := by
    funext α j μ
    simp only [Pi.smul_apply, smul_eq_mul, RootEnumerationCertificate.concatenate_intervals, scaled_root_enumeration_certificate]
    split_ifs <;> simp [div_eq_inv_mul]
  have hy : Inv_100.smul ((5 : ℝ≥0)⁻¹) (Inv_100.smul ((m : ℝ≥0)⁻¹) y₀) = normalized_invariant_siegel_family (w := w) 𝓔 N (nonnegative_scale_2 h) R := by
    apply FiniteMeasureSpaces_1.invariant_siegel_family_ext_1
    funext X
    rw [hy₀]
    show (5 : ℝ≥0)⁻¹ • (m : ℝ≥0)⁻¹ • _ = ((5 * m : ℝ≥0))⁻¹ • _
    rw [smul_smul, mul_inv]
  rw [hp, hy] at hA2
  unfold prime_power_residue_family_condition.siegel_scale_bounds at hA2 ⊢
  intro Q _ hQq h_loc_16921 J
  refine family_le_mono (hA2 Q hQq h_loc_16921 J) ?_
  have hs0 : 0 ≤ Real.sqrt (Fintype.card (NormalizedWeightCoordinates κ m)) := Real.sqrt_nonneg _
  apply mul_le_mul_of_nonneg_right _ hs0
  simp only [NNReal.coe_inv, NNReal.coe_ofNat, Nat.cast_one, one_mul]
  linarith

end ExtendedRiemannHypothesis_1.Base.FiniteResidueFamily
