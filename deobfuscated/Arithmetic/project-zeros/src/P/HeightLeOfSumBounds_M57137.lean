module
public import P.SumEqZeroOfMomentsEqZero_M24467
public import P.UniformizationOfBijectiveAction_M14048
public import P.ScaleBoundSmul_M63372
public import P.InvariantSiegelFamilyExt_M89178
public import P.DomainWeightFiberBound_M34272
public import P.FiniteIndexBoundsMono_M04360

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.SignedPairingIdentities.ResidueDistributions_1

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.Filter ExtendedRiemannHypothesis_1.FiniteMeasureBounds_2

private def marked_fiber_degree : marked_geometric_fiber → ℕ
  | none => 4
  | some _ => 3

private theorem weighted_family_eq_measure (v : marked_geometric_fiber) : bounded_weighted_family_estimate v = (marked_fiber_degree v : ℝ≥0) := by
  cases v <;> simp [bounded_weighted_family_estimate, marked_fiber_degree]

private theorem geometric_fiber_weight_le_four (v : marked_geometric_fiber) : ((bounded_weighted_family_estimate v : ℝ≥0) : ℝ) ≤ 4 := by
  cases v <;> norm_num [bounded_weighted_family_estimate]

private theorem marked_fiber_measure_le_four (v : marked_geometric_fiber) : marked_fiber_degree v ≤ 4 := by
  cases v <;> simp [marked_fiber_degree]

private theorem marked_triple_weight_bound (ρ : marked_geometric_fiber → ℕ) :
    sum_eq_zero_of_moments_eq_zero (fun v => (ρ v : ℝ≥0)) = ((∑ i : Fin 3, marked_fiber_degree (marked_fiber_triple i) * ρ (marked_fiber_triple i) : ℕ) : ℝ≥0) := by
  simp only [sum_eq_zero_of_moments_eq_zero, weighted_family_eq_measure]
  push_cast
  rfl

private theorem weighted_product_smul {w : com_125.FlatUltrafilterModel} {σ : Type} [Fintype σ] [DecidableEq σ] {Γ : σ → Type}
    [∀ α, Fintype (Γ α)] (c : ℝ≥0) (F : ∀ α, Inv_100 w (Γ α)) :
    Inv_100.smul c (Inv_100.wei_100 F) = Inv_100.wei_100 fun α => Inv_100.smul c (F α) := by
  apply ExtendedRiemannHypothesis_1.SignedPairingIdentities.FiniteMeasureSpaces_1.invariant_siegel_family_ext_1
  funext X
  show c • prime_power_fiber_scaling_finset_sum Finset.univ (fun α => (F α).Y fun o => X o α) =
    prime_power_fiber_scaling_finset_sum Finset.univ (fun α => c • (F α).Y fun o => X o α)
  unfold prime_power_fiber_scaling_finset_sum
  generalize (Finset.univ : Finset σ).toList = l
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.foldr_cons, MetricCone.smul_metric_cone_box, ih]

private theorem scale_pos_and_inv_le {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} {c : ℕ} (hR : FiniteMeasureScaleBounds c sc g) {ϖ : ℝ≥0} {i₀ : ℕ}
    (hϖ : (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η))) : 0 < (ϖ : ℝ) ∧ (ϖ : ℝ)⁻¹ ≤ 3 * (sc.T ^ 8)⁻¹ := by
  have h_mem_1684 : g.β⁻¹ ≤ sc.τ := hR.1.2
  have hβ := g.beta_condition
  have hη := g.inv_sq_pos
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : 1 ≤ Real.exp (i₀ * g.η) := Real.one_le_exp (by positivity)
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have adj_101 : 0 < sc.T := by linarith
  have he0 := sc.ramification_index_pos
  have h_ne_zero_1094 : 0 < (ϖ : ℝ) := by rw [hϖ]; positivity
  refine ⟨h_ne_zero_1094, ?_⟩
  have hτ : sc.τ ≤ (sc.T ^ 8)⁻¹ := by
    have h1 := sc.tau_eq_1
    have h2 : sc.e / sc.T ≤ 1 / sc.T / sc.T := div_le_div_of_nonneg_right sc.linear_count_le_log_cube adj_101.le
    have h3 : (sc.e / sc.T) ^ 4 ≤ (1 / sc.T / sc.T) ^ 4 := pow_le_pow_left₀ (by positivity) h2 4
    have h4 : (1 / sc.T / sc.T) ^ 4 = (sc.T ^ 8)⁻¹ := by field_simp
    linarith
  have h_le_42 : g.β⁻¹ ≤ (sc.T ^ 8)⁻¹ := h_mem_1684.trans hτ
  have h_loc_6679 : 2 / 5 * g.β ≤ (ϖ : ℝ) := by
    rw [hϖ]; nlinarith
  have h5 : (ϖ : ℝ)⁻¹ ≤ (2 / 5 * g.β)⁻¹ := inv_anti₀ (by positivity) h_loc_6679
  have abv_100 : (2 / 5 * g.β)⁻¹ = 5 / 2 * g.β⁻¹ := by field_simp
  have h7 : (0 : ℝ) ≤ (sc.T ^ 8)⁻¹ := by positivity
  linarith

private theorem scaled_error_le_sq_error (sc : RationalUltrascale) :
    0 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 6 ∧ prime_power_residue_family_condition.neg_mul_error_bound sc 6 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 7 ∧ sc.T⁻¹ ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 7 := by
  have hT : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_thirtieth_power]
  have adj_101 : (0 : ℝ) < sc.T := by linarith
  refine ⟨by unfold prime_power_residue_family_condition.neg_mul_error_bound; positivity, ?_, ?_⟩
  · unfold prime_power_residue_family_condition.neg_mul_error_bound
    apply Real.rpow_le_rpow_of_exponent_le hT
    norm_num
  · unfold prime_power_residue_family_condition.neg_mul_error_bound
    rw [← Real.rpow_neg_one]
    apply Real.rpow_le_rpow_of_exponent_le hT
    norm_num

private theorem height_le_of_sum_bounds {T Θ M Gc S ϖ δ' o o₁ eval_zero_combination_eq_sq h_loc_14860 : ℝ} (hT : 100 ≤ T) (h_le_3767 : 0 ≤ Θ) (theta_pow_le_scale_1 : Θ ≤ T)
    (hM : 1 ≤ M) (h_loc_3028 : Gc ≤ M) (hne_106 : 0 ≤ Gc) (h_loc_5913 : Gc ≤ T) (hS0 : 0 ≤ S) (hS : S ≤ 12 * Θ)
    (hϖ : 0 < ϖ) (h_le_1135 : ϖ⁻¹ ≤ 3 * (T ^ 8)⁻¹) (prime_measure_eq_3 : 0 ≤ δ') (ho : 0 ≤ o) (ho₁ : o₁ = 8 * Θ * (T ^ 10)⁻¹)
    (h_le_3914 : 0 ≤ eval_zero_combination_eq_sq) (h_le_6345 : eval_zero_combination_eq_sq ≤ h_loc_14860) (h_le_1057 : T⁻¹ ≤ h_loc_14860) :
    3 * (4 * (δ' * √M) + 20 * (o + Gc * o₁) + 100 / ϖ) +
        2 * (3 * ((2 * o₁ + 22 / ϖ) * Gc) + √(Gc * (3 * (10 * (1 + S) * o₁ + 100 * (1 + S) / ϖ) + eval_zero_combination_eq_sq) ^ 2)) ≤
      100 * (δ' + o + h_loc_14860) * √M := by
  have adj_101 : 0 < T := by linarith
  have h_lt_1271 : T * T⁻¹ = 1 := mul_inv_cancel₀ adj_101.ne'
  set v := T⁻¹ with wed_100
  have height_cons_one_le_sum : 0 < v := inv_pos.mpr adj_101
  have hv1 : v ≤ 1 / 100 := by
    rw [wed_100, inv_le_comm₀ adj_101 (by norm_num)]
    norm_num
    linarith
  rw [← inv_pow] at h_le_1135 ho₁
  rw [← wed_100] at h_le_1135 ho₁
  set q := ϖ⁻¹ with hq
  have tan_101 : 0 < q := inv_pos.mpr hϖ
  simp only [div_eq_mul_inv]
  rw [← hq]
  have h_le_7030 : 0 ≤ o₁ := by
    rw [ho₁]
    exact mul_nonneg (mul_nonneg (by norm_num) h_le_3767) (pow_nonneg height_cons_one_le_sum.le _)
  have h_le_5115 : o₁ ≤ 8 * v ^ 9 := by
    rw [ho₁]
    have h1 : Θ * v ^ 10 ≤ T * v ^ 10 := mul_le_mul_of_nonneg_right theta_pow_le_scale_1 (pow_nonneg height_cons_one_le_sum.le _)
    have h2 : T * v ^ 10 = v ^ 9 := by linear_combination v ^ 9 * h_lt_1271
    have h3 : 8 * Θ * v ^ 10 = 8 * (Θ * v ^ 10) := by ring
    rw [h3]
    linarith
  have h_le_351 : Gc * o₁ ≤ 8 * v ^ 8 := by
    have h1 : Gc * o₁ ≤ T * (8 * v ^ 9) := mul_le_mul h_loc_5913 h_le_5115 h_le_7030 (by linarith)
    have h2 : T * (8 * v ^ 9) = 8 * v ^ 8 := by linear_combination 8 * v ^ 8 * h_lt_1271
    linarith
  have h_lt_377 : Gc * q ≤ 3 * v ^ 7 := by
    have h1 : Gc * q ≤ T * (3 * v ^ 8) := mul_le_mul h_loc_5913 h_le_1135 tan_101.le (by linarith)
    have h2 : T * (3 * v ^ 8) = 3 * v ^ 7 := by linear_combination 3 * v ^ 7 * h_lt_1271
    linarith
  have h_le_5141 : 1 + S ≤ 13 * T := by linarith
  have h_le_5725 : 0 ≤ 1 + S := by linarith
  have hSo : (1 + S) * o₁ ≤ 104 * v ^ 8 := by
    have h1 : (1 + S) * o₁ ≤ (13 * T) * (8 * v ^ 9) := mul_le_mul h_le_5141 h_le_5115 h_le_7030 (by linarith)
    have h2 : (13 * T) * (8 * v ^ 9) = 104 * v ^ 8 := by linear_combination 104 * v ^ 8 * h_lt_1271
    linarith
  have h_loc_16225 : (1 + S) * q ≤ 39 * v ^ 7 := by
    have h1 : (1 + S) * q ≤ (13 * T) * (3 * v ^ 8) := mul_le_mul h_le_5141 h_le_1135 tan_101.le (by linarith)
    have h2 : (13 * T) * (3 * v ^ 8) = 39 * v ^ 7 := by linear_combination 39 * v ^ 7 * h_lt_1271
    linarith
  have h_le_3508 : v ^ 8 ≤ v ^ 7 := pow_le_pow_of_le_one height_cons_one_le_sum.le (by linarith) (by norm_num)
  have h_le_4724 : 0 ≤ v ^ 7 := pow_nonneg height_cons_one_le_sum.le _
  set X := 3 * (10 * (1 + S) * o₁ + 100 * (1 + S) * q) + eval_zero_combination_eq_sq with hX
  have hXe : X = 30 * ((1 + S) * o₁) + 300 * ((1 + S) * q) + eval_zero_combination_eq_sq := by rw [hX]; ring
  have h_loc_24386 : 0 ≤ X := by
    rw [hXe]
    have := mul_nonneg h_le_5725 h_le_7030
    have := mul_nonneg h_le_5725 tan_101.le
    linarith
  have h_le_6741 : X ≤ 15000 * v ^ 7 + h_loc_14860 := by
    rw [hXe]
    linarith
  have hsG : √(Gc * X ^ 2) = √Gc * X := by
    rw [Real.sqrt_mul hne_106, Real.sqrt_sq h_loc_24386]
  rw [hsG]
  have h_mem_1607 : 1 ≤ √M := Real.one_le_sqrt.mpr hM
  have h_le_5540 : √Gc ≤ √M := Real.sqrt_le_sqrt h_loc_3028
  have shifted_commutator_sandwich_eq_zero : √Gc * X ≤ √M * (15000 * v ^ 7 + h_loc_14860) :=
    mul_le_mul h_le_5540 h_le_6741 h_loc_24386 (by linarith)
  have k1' : √Gc * X ≤ 15000 * (v ^ 7 * √M) + h_loc_14860 * √M := by
    have : √M * (15000 * v ^ 7 + h_loc_14860) = 15000 * (v ^ 7 * √M) + h_loc_14860 * √M := by ring
    linarith
  have h_le_5589 : v ^ 6 ≤ (1 / 100) ^ 6 := pow_le_pow_left₀ height_cons_one_le_sum.le hv1 6
  have h_loc_3030 : 32000 * v ^ 7 ≤ v := by
    have e1 : 32000 * v ^ 7 = v * (32000 * v ^ 6) := by ring
    have e2 : 32000 * v ^ 6 ≤ 1 := by norm_num at h_le_5589 ⊢; linarith
    rw [e1]
    calc v * (32000 * v ^ 6) ≤ v * 1 := mul_le_mul_of_nonneg_left e2 height_cons_one_le_sum.le
      _ = v := mul_one v
  have h_loc_15991 : 0 ≤ √M := by linarith
  have mul_106 : o ≤ o * √M := le_mul_of_one_le_right ho h_mem_1607
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : v ^ 7 ≤ v ^ 7 * √M := le_mul_of_one_le_right h_le_4724 h_mem_1607
  have scaled_product_le_scaled_sq : 32000 * (v ^ 7 * √M) ≤ h_loc_14860 * √M := by
    have : 32000 * (v ^ 7 * √M) = (32000 * v ^ 7) * √M := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right (h_loc_3030.trans h_le_1057) h_loc_15991
  have connected_invariant_open_comparison : 0 ≤ δ' * √M := mul_nonneg prime_measure_eq_3 h_loc_15991
  have card_orthogonal_set_le : 0 ≤ h_loc_14860 * √M := mul_nonneg (le_trans height_cons_one_le_sum.le h_le_1057) h_loc_15991
  have differential_generating_system_seven : 0 ≤ o * √M := mul_nonneg ho h_loc_15991
  have eL : 3 * (4 * (δ' * √M) + 20 * (o + Gc * o₁) + 100 * q) +
      2 * (3 * ((2 * o₁ + 22 * q) * Gc) + √Gc * X) =
      12 * (δ' * √M) + 60 * o + 72 * (Gc * o₁) + 300 * q + 132 * (Gc * q) + 2 * (√Gc * X) := by ring
  have projection_relations_vanish : 100 * (δ' + o + h_loc_14860) * √M = 100 * (δ' * √M) + 100 * (o * √M) + 100 * (h_loc_14860 * √M) := by ring
  rw [eL, projection_relations_vanish]
  linarith

theorem scale_estimate_of_admissible : ∀ c₀ ce : ℕ, ∃ C₁ : ℕ, ∀ (C c : ℕ), 8 ≤ C → 1 ≤ c → ∀ (w : com_125.FlatUltrafilterModel) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset), FiniteMeasureScaleBounds c₀ sc g →
    AdmissibleScale c sc g sc.T →
    (sc.T ^ ce)⁻¹ ≤ sc.e →
    (g.β * sc.T) ^ c ≤ sc.G → sc.G ^ c ≤ sc.ω.Λ → prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc →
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
    ∀ (G : Type) [Fintype G] [DecidableEq G] [Nonempty G] (q : residue_family G κ m → ℕ) [∀ α, NeZero (q α)]
    (x : marked_geometric_fiber → Inv_100 w (∀ α, ZMod (q α))) (ρ : marked_geometric_fiber → ℕ) (δ' S Λ e : ℝ), (Fintype.card G : ℝ) ≤ sc.T →
    S ≤ sc.T ^ (1 / 1000 : ℝ) → Λ ≤ sc.T ^ (1 / 100 : ℝ) → (∀ v, (ρ v : ℝ) ≤ Θ) →
    (∀ α, (N : ℝ) * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C * sc.T ^ 4 ≤ q α) →
    (∀ v, FiniteIndexData.dist_le_of_observable_family_close (x v) S Λ e) → ∀ (Rx : ℕ) (o : ℝ), (∀ v, FiniteIndexData.wit_102 (Inv_100.smul (bounded_weighted_family_estimate v) (x v)) (Rx / ϖ) o) →
    (∀ v, Le (equivariant_residue_action 𝓔 N) (x v)
      (Inv_100.wei_100 fun _ : G => FiniteIndexData.square_corner_bounds_map (ρ v : ℝ≥0) id (invariant_family_of_fiber (w := w) m v (domain_weight_vector 𝓔 N))) (δ' * √(Fintype.card (residue_family G κ m)))) →
      Le (equivariant_residue_action 𝓔 N) (siegel_family_average ϖ Rx x)
        (Inv_100.wei_100 fun _ : G => FiniteIndexData.square_corner_bounds_map ((5 * m : ℝ≥0) + sum_eq_zero_of_moments_eq_zero fun v => (ρ v : ℝ≥0)) id (lattice_span_locus_mono (w := w) 𝓔 N ϖ R))
        (C₁ * (δ' + o + prime_power_residue_family_condition.neg_mul_error_bound sc 7) * √(Fintype.card (residue_family G κ m))) := by
  intro c₀ ce
  refine ⟨100, ?_⟩
  intro C c h_loc_1703 hc w sc g h_loc_2635 h_loc_16275 hce h_mem_1191 h_le_4697 h_loc_22471 ε Θ m κ hε congruent_one_pow hη hκ hm hmn h_loc_10017 h_loc_6687 h_le_7869 hY hΘ h_loc_16224
    theta_pow_le_scale_1 ϖ i₀ kl linear_approximation_filter exists_compatible_local_transform h_loc_10353 hϖ h_loc_13998 h_le_1483 N _ hN h_le_5243 𝓔 h_arg_9053 hinj log_height_le_of_size_bound R hR1 h_le_389 h_loc_19040 orbit_height G _ _ _ q _ x ρ
    δ' S Λ e hG hS hΛ hρ hq hx Rx o hxR hle
  set M : ℕ := Fintype.card (residue_family G κ m) with h_arg_5284
  obtain ⟨h_ne_zero_1094, h_loc_347⟩ := scale_pos_and_inv_le h_loc_2635 hϖ
  have ht : (0 : ℝ≥0) < ϖ := by exact_mod_cast h_ne_zero_1094
  have exists_ad_nilpotent_eigenvector_of_row_pairings : FiniteIndexData.lattice_point_condition (![0, 1, 2] : Fin 3 → ℤ) (1, 0) := by
    refine ⟨by decide, fun v => by simp⟩
  have hk : 0 < 3 := by norm_num
  have h_le_8852 : (ϖ : ℝ) * Θ ^ 8 ≤ R :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) h_loc_1703) h_ne_zero_1094.le).trans hR1
  obtain ⟨h_finite_46, h_loc_4218, hIP⟩ := ceil_inv_sq_scale_bound (w := w) (sc := sc) hc (by omega) hε congruent_one_pow hκ hm h_loc_10017 h_loc_6687 hΘ h_loc_16224 theta_pow_le_scale_1 hN h_le_5243
    hinj log_height_le_of_size_bound h_ne_zero_1094 h_le_8852
  set o₁ : ℝ := 8 * Θ * (sc.T ^ 10)⁻¹ with ho₁
  set z : Fin 3 → Inv_100 w (EquivariantDomainMap 𝓔 N) := fun i =>
    FiniteIndexData.square_corner_bounds_map ((marked_fiber_degree (marked_fiber_triple i) * ρ (marked_fiber_triple i) : ℕ) : ℝ≥0) id
      (Inv_100.smul (bounded_weighted_family_estimate (marked_fiber_triple i)) (invariant_family_of_fiber (w := w) m (marked_fiber_triple i) (domain_weight_vector 𝓔 N))) with hz
  have h_loc_3790 : ∀ i : Fin 3, Inv_100.smul (bounded_weighted_family_estimate (marked_fiber_triple i))
      (Inv_100.wei_100 fun _ : G => FiniteIndexData.square_corner_bounds_map (ρ (marked_fiber_triple i) : ℝ≥0) id (invariant_family_of_fiber (w := w) m (marked_fiber_triple i) (domain_weight_vector 𝓔 N))) =
      Inv_100.wei_100 fun _ : G => z i := by
    intro i
    have hc' : bounded_weighted_family_estimate (marked_fiber_triple i) * (ρ (marked_fiber_triple i) : ℝ≥0) = ((marked_fiber_degree (marked_fiber_triple i) * ρ (marked_fiber_triple i) : ℕ) : ℝ≥0) := by
      rw [weighted_family_eq_measure]; push_cast; ring
    rw [weighted_product_smul]
    congr 1
    funext _
    rw [ExtendedRiemannHypothesis_1.SignedPairingIdentities.FiniteMeasureSpaces_1.corner_map_smul, hc']
  have h_loc_301 : ∀ i : Fin 3, ((marked_fiber_degree (marked_fiber_triple i) * ρ (marked_fiber_triple i) : ℕ) : ℝ) ≤ 4 * Θ := by
    intro i
    push_cast
    exact mul_le_mul (by exact_mod_cast marked_fiber_measure_le_four _) (hρ _) (by positivity) (by norm_num)
  have hzI : ∀ i, FiniteIndexData.wit_102 (z i) (R / ϖ) o₁ := fun i => h_loc_4218 _ _ (h_loc_301 i)
  have adj_101 : (0 : ℝ) < sc.T := by linarith [sc.hundred_le_thirtieth_power]
  have h_le_3767 : (0 : ℝ) ≤ Θ := by linarith
  have h_le_7030 : 0 ≤ o₁ := mul_nonneg (mul_nonneg (by norm_num) h_le_3767) (inv_nonneg.mpr (pow_nonneg adj_101.le _))
  have h_lt_659 : 0 < κ := by rw [hκ]; exact Nat.ceil_pos.mpr (by positivity)
  have h_lt_1269 : 0 < M := Fintype.card_pos_iff.mpr ⟨((Classical.arbitrary G, ⟨0, h_lt_659⟩), 0)⟩
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast h_lt_1269
  have h_mem_1607 : 0 < √(M : ℝ) := Real.sqrt_pos.mpr (by linarith)
  have : Nonempty 𝓔 := h_arg_9053.to_subtype
  obtain ⟨E, -, -, hE, -⟩ := finsupp_dual_coordinate_relation ((∀ α, ZMod (q α)) × (G → EquivariantDomainMap 𝓔 N)) ∅
  have parameter_le : 0 ≤ δ' := by
    have h := dist_nonneg.trans ((hle none).2 (fun ω => (E ω).1) (fun ω => (E ω).2) hE)
    by_contra hneg
    have := mul_neg_of_neg_of_pos (not_le.mp hneg) h_mem_1607
    linarith
  have h_le_1001 : 0 ≤ o := by
    have hle_121 : siegel_uniformization_1 (exi_114 (fun ω => (E ω).1) (fun ω => (E ω).2)) := hE
    obtain ⟨u, -, hd⟩ := hxR none (fun ω => (E ω).1) (uniform_pair_iff.mp hle_121).1
    exact dist_nonneg.trans hd
  have hyI : ∀ i : Fin 3, FiniteIndexData.wit_102 (Inv_100.wei_100 fun _ : G => z i) (((Fintype.card G * R : ℕ) : ℝ) / ϖ)
      (Fintype.card G * o₁) := by
    intro i
    refine finite_index_bounds_mono (witt_complexity_weighted_product fun _ => hzI i) (le_of_eq ?_) le_rfl
    push_cast
    ring
  have hA : ∀ i : Fin 3, Le (equivariant_residue_action 𝓔 N) (Inv_100.smul (bounded_weighted_family_estimate (marked_fiber_triple i)) (x (marked_fiber_triple i)))
      (Inv_100.wei_100 fun _ : G => z i) (4 * (δ' * √(M : ℝ))) := by
    intro i
    rw [← h_loc_3790 i]
    exact FiniteIndexData.family_le_mono (FiniteIndexData.le_smul (hle _) _)
      (mul_le_mul_of_nonneg_right (geometric_fiber_weight_le_four _) (mul_nonneg parameter_le h_mem_1607.le))
  have hne_106 : (0 : ℝ) ≤ Fintype.card G * o₁ := mul_nonneg (Nat.cast_nonneg _) h_le_7030
  have h_loc_9814 := FiniteIndexData.indexed_action_comparison zero_one_two_injective exists_ad_nilpotent_eigenvector_of_row_pairings hk ht (R := Rx) (R' := Fintype.card G * R)
    (ξ := fun i => Inv_100.smul (bounded_weighted_family_estimate (marked_fiber_triple i)) (x (marked_fiber_triple i))) (y := fun i => Inv_100.wei_100 fun _ : G => z i)
    (o := o + Fintype.card G * o₁) hA
    (fun i => finite_index_bounds_mono (hxR _) le_rfl (by linarith)) (fun i => finite_index_bounds_mono (hyI i) le_rfl (by linarith))
  have hD := FiniteIndexData.le_smul h_loc_9814 3
  have decode_assignment := FiniteIndexData.invariant_family_product_bound zero_one_two_injective exists_ad_nilpotent_eigenvector_of_row_pairings hk ht (σ := G) (R := Fintype.card G * R) (R' := R) le_rfl
    (fun i (_ : G) => z i) (o := o₁) (fun i _ => hzI i)
  have h_loc_4953 := FiniteIndexData.SquareCornerBounds.smul 3 decode_assignment
  rw [weighted_product_smul] at h_loc_4953
  have witt_places := ExtendedRiemannHypothesis_1.complex_period_condition.witt_complexity_family_bound zero_one_two_injective exists_ad_nilpotent_eigenvector_of_row_pairings hk ht (R := R) (R₀ := R)
    (fun i => marked_fiber_degree (marked_fiber_triple i) * ρ (marked_fiber_triple i))
    (fun i => Inv_100.smul (bounded_weighted_family_estimate (marked_fiber_triple i)) (invariant_family_of_fiber (w := w) m (marked_fiber_triple i) (domain_weight_vector 𝓔 N)))
    (o := o₁) (fun i => h_finite_46 _) (fun i => h_loc_4218 _ _ (h_loc_301 i)) hIP
  have NaturalMatrixEmbedding := FiniteIndexData.SquareCornerBounds.smul 3 witt_places
  rw [ExtendedRiemannHypothesis_1.SignedPairingIdentities.FiniteMeasureSpaces_1.corner_map_smul] at NaturalMatrixEmbedding
  have h3 : (3 : ℝ≥0) * (((∑ v : Fin 3, marked_fiber_degree (marked_fiber_triple v) * ρ (marked_fiber_triple v) : ℕ) : ℝ≥0) / ((3 : ℕ) : ℝ≥0)) =
      sum_eq_zero_of_moments_eq_zero fun v => (ρ v : ℝ≥0) := by
    rw [marked_triple_weight_bound]
    push_cast
    field_simp
  rw [h3] at NaturalMatrixEmbedding
  have phase_pair_condition := FiniteIndexData.SquareCornerBounds.square_corner_bounds_map (sum_eq_zero_of_moments_eq_zero fun v => (ρ v : ℝ≥0)) id h_loc_19040
  rw [ExtendedRiemannHypothesis_1.SignedPairingIdentities.FiniteMeasureSpaces_1.corner_bounds_map_add] at phase_pair_condition
  have E2 := ExtendedRiemannHypothesis_1.SignedPairingIdentities.FiniteMeasureSpaces_1.valuation_sub_mul_lt_of_close NaturalMatrixEmbedding phase_pair_condition
  have indexed_polynomial_row := FiniteIndexData.SquareCornerBounds.wei_100 (σ := G) (fun _ : G => E2)
  have E := ExtendedRiemannHypothesis_1.SignedPairingIdentities.FiniteMeasureSpaces_1.valuation_sub_mul_lt_of_close h_loc_4953 indexed_polynomial_row
  have hF := FiniteIndexData.le_of_square_corner_bounds hD E
  refine FiniteIndexData.family_le_mono hF ?_
  obtain ⟨h_le_3914, h_le_6345, h_le_1057⟩ := scaled_error_le_sq_error sc
  have h_le_4596 : Θ ≤ sc.T := (le_self_pow₀ (by linarith) (by omega)).trans theta_pow_le_scale_1
  have h_loc_3028 : (Fintype.card G : ℝ) ≤ M := by
    have : Fintype.card G ≤ M := by
      rw [h_arg_5284, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_assoc]
      exact Nat.le_mul_of_pos_right _ (Nat.mul_pos h_lt_659 (Nat.succ_pos m))
    exact_mod_cast this
  have hS0 : (0 : ℝ) ≤ ∑ v : Fin 3, ((marked_fiber_degree (marked_fiber_triple v) * ρ (marked_fiber_triple v) : ℕ) : ℝ) :=
    Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hS : ∑ v : Fin 3, ((marked_fiber_degree (marked_fiber_triple v) * ρ (marked_fiber_triple v) : ℕ) : ℝ) ≤ 12 * Θ := by
    rw [Fin.sum_univ_three]
    linarith [h_loc_301 0, h_loc_301 1, h_loc_301 2]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, NNReal.coe_ofNat, Nat.cast_ofNat]
  exact height_le_of_sum_bounds sc.hundred_le_thirtieth_power h_le_3767 h_le_4596 hM1 h_loc_3028 (Nat.cast_nonneg _) hG hS0 hS h_ne_zero_1094 h_loc_347 parameter_le h_le_1001 rfl h_le_3914 h_le_6345 h_le_1057

end ResidueDistributions_1

end ExtendedRiemannHypothesis_1.SignedPairingIdentities
