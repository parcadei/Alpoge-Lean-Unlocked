module

public import P.PadicCoefficientPrecompEquiv_M65327
public import P.SeparatedScaleBounds_M23067
public import P.ExistsBoundAfterMatrixMap_M59365
public import P.SiegelUniformizationFstOfProd_M67785
public import P.InvariantPairMidpointEstimate_M69813
public import P.InvariantFamilyExtension_M19419

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData

private def map_root_weights (f : ℝ≥0 → ℝ≥0) (P : RootEnumerationCertificate) : RootEnumerationCertificate := fun j k => f (P j k)

private theorem concatenate_map_1 {f : ℝ≥0 → ℝ≥0} (hf : f 0 = 0) (P : RootEnumerationCertificate) (h η : ℝ) :
    (map_root_weights f P).concatenate_intervals h η = fun j μ => f (P.concatenate_intervals h η j μ) := by
  funext j μ
  simp only [RootEnumerationCertificate.concatenate_intervals, map_root_weights]; split_ifs <;> simp [hf]

private def scaled_root_certificate {σ : Type} (κ : ℝ≥0) (P : σ → RootEnumerationCertificate) (α : σ) : RootEnumerationCertificate :=
  map_root_weights (fun x => (1 / 2 : ℝ≥0) * (x + κ * x)) (P α)

private theorem concatenate_scaled_certificates {σ : Type} (κ : ℝ≥0) (P : σ → RootEnumerationCertificate) (α : σ) (h η : ℝ) :
    (scale_root_certificates_2 κ P α).concatenate_intervals h η = κ • (P α).concatenate_intervals h η := by
  have e := concatenate_map_1 (f := fun x => κ * x) (by simp) (P α) h η
  funext j μ
  show (map_root_weights (fun x => κ * x) (P α)).concatenate_intervals h η j μ = κ * (P α).concatenate_intervals h η j μ
  rw [e]

private theorem concatenate_average {σ : Type} (κ : ℝ≥0) (P : σ → RootEnumerationCertificate) (α : σ) (h η : ℝ) :
    (scaled_root_certificate κ P α).concatenate_intervals h η = (1 / 2 : ℝ≥0) • ((P α).concatenate_intervals h η + (scale_root_certificates_2 κ P α).concatenate_intervals h η) := by
  rw [concatenate_scaled_certificates]
  funext j μ
  simp only [scaled_root_certificate, map_root_weights, RootEnumerationCertificate.concatenate_intervals, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  split_ifs <;> simp

private theorem affine_relations_transfer_1 {σ : Type} {κ : ℝ≥0} {P : σ → RootEnumerationCertificate} {α : σ} {m : ℕ} {k₀ k₁ : ℤ}
    (hP : (P α).AffineRelationSystem m k₀ k₁) (hκ : (scale_root_certificates_2 κ P α).AffineRelationSystem m k₀ k₁) : (scaled_root_certificate κ P α).AffineRelationSystem m k₀ k₁ := by
  obtain ⟨ha, hl, hz, hs⟩ := hP
  obtain ⟨ha', hl', -, -⟩ := hκ
  refine ⟨fun k a b hab => ?_, fun j k => ?_, fun j k hj => ?_, fun j k eva_108 => hs j k fun h0 => eva_108 ?_⟩
  · simp only [scaled_root_certificate, map_root_weights]
    exact mul_le_mul_of_nonneg_left (add_le_add (ha k hab) (ha' k hab)) zero_le
  · simp only [scaled_root_certificate, map_root_weights]
    calc (1 / 2 : ℝ≥0) * (P α j k + κ * P α j k) ≤ (1 / 2) * (1 + 1) :=
          mul_le_mul_of_nonneg_left (add_le_add (hl j k) (hl' j k)) zero_le
      _ = 1 := by norm_num
  · simp [scaled_root_certificate, map_root_weights, hz j k hj]
  · simp [scaled_root_certificate, map_root_weights, h0]

private theorem midpoint_modulus_estimate {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {q Q : ℕ} [NeZero q] [NeZero Q]
    {a b mm : ℕ → ℝ → ℝ≥0} {c : ℝ≥0} (hb : b = c • a) (hm : mm = (1 / 2 : ℝ≥0) • (a + b))
    (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q) (h_loc_21966 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ)) (hT : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc)
    (MatrixParameterBounds : w.InvariantPairApproximation sc Q a) (SiegelAnalyticHypotheses : w.InvariantPairApproximation sc Q b) (coordinate_relation_set : w.InvariantPairApproximation sc Q mm) {h_arg_13010 : ResidueCellEstimate w sc q mm}
    (h_loc_3135 : prime_power_residue_family_condition.ResidueMomentBounds h_arg_13010) {h_arg_12272 : ResidueCellEstimate w sc q a} {h_loc_3898 : ResidueCellEstimate w sc q b} (ha : prime_power_residue_family_condition.ResidueMomentBounds h_arg_12272)
    (hb' : prime_power_residue_family_condition.ResidueMomentBounds h_loc_3898) : SquareCornerBounds (Inv_100.smul c h_arg_12272.toInv_100) h_loc_3898.toInv_100 ((1 + c) * prime_power_residue_family_condition.neg_mul_error_bound sc 2) := by
  subst hm; subst hb
  exact ExtendedRiemannHypothesis_1.prime_power_residue_family_condition.invariant_pair_midpoint_estimate c hQ h_loc_21966 hT MatrixParameterBounds SiegelAnalyticHypotheses coordinate_relation_set h_loc_3135 ha hb'

private theorem scaled_error_le_1 {sc : RationalUltrascale} {κ : ℝ≥0} (hT : 1 ≤ sc.T)
    (hκ : 1 + (κ : ℝ) ≤ sc.T ^ (1 / 100 : ℝ)) {k : ℕ} (hk : k ≤ 2) :
    (1 + (κ : ℝ)) * prime_power_residue_family_condition.neg_mul_error_bound sc k ≤ o₁ sc := by
  have adj_101 : 0 < sc.T := by linarith
  have he : 0 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc k := by unfold prime_power_residue_family_condition.neg_mul_error_bound; positivity
  have hp : (1 / 3 : ℝ) ^ 2 ≤ (1 / 3) ^ k := pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
  have h2 : (1 / 3 : ℝ) ^ 2 = 1 / 9 := by norm_num
  have h5 : (1 / 3 : ℝ) ^ 5 = 1 / 243 := by norm_num
  calc (1 + (κ : ℝ)) * prime_power_residue_family_condition.neg_mul_error_bound sc k ≤ sc.T ^ (1 / 100 : ℝ) * prime_power_residue_family_condition.neg_mul_error_bound sc k :=
        mul_le_mul_of_nonneg_right hκ he
    _ = sc.T ^ ((1 / 100 : ℝ) + -((1 / 3 : ℝ) ^ k)) := by unfold prime_power_residue_family_condition.neg_mul_error_bound; rw [Real.rpow_add adj_101]
    _ ≤ sc.T ^ (-((1 / 3 : ℝ) ^ 5)) := Real.rpow_le_rpow_of_exponent_le hT (by linarith)
    _ = o₁ sc := rfl

private def residue_scale_index (x : ℝ) : ℕ := ⌈Real.exp x⌉₊

private theorem exponential_weight_pos (x : ℝ) : 0 < residue_scale_index x := Nat.ceil_pos.mpr (Real.exp_pos x)

private theorem le_log_ceil_exp (x : ℝ) : x ≤ Real.log (residue_scale_index x) := by
  rw [Real.le_log_iff_exp_le (by exact_mod_cast exponential_weight_pos x)]
  exact Nat.le_ceil _

private theorem log_ceil_exp_le_1 {x : ℝ} (hx : 0 ≤ x) : Real.log (residue_scale_index x) ≤ x + 1 := by
  rw [Real.log_le_iff_le_exp (by exact_mod_cast exponential_weight_pos x), Real.exp_add]
  have h1 : 1 ≤ Real.exp x := Real.one_le_exp hx
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
  have h3 : ((residue_scale_index x : ℕ) : ℝ) < Real.exp x + 1 := Nat.ceil_lt_add_one (Real.exp_pos x).le
  nlinarith

theorem exists_uniform_ultrafilter_bound : ∃ c : ℕ, ∀ {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] {P : σ → RootEnumerationCertificate} {q : σ → ℕ} [∀ α, NeZero (q α)]
    {D R o ε S S₁ hle_112 : ℝ}
    (κ : ℝ≥0),
    prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc → sc.e ≤ (sc.T ^ c)⁻¹ → finite_ball_condition w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc →
    (∀ α, (P α).AffineRelationSystem m k₀ k₁) → (∀ α, zc ≤ Real.log (q α)) → (∀ α, Real.log (q α) ≤ z) → 1 ≤ z →
    (Fintype.card σ : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) → FiniteIndexData.SeparatedScaleBounds S S₁ hle_112 → R ≤ S₁ / 2 →
    (Fintype.card σ : ℝ) * z ≤ S₁ → D ≤ S / 10 ^ 10 → (∀ α, Real.log (q α) + 30 * Real.log sc.T ≤ U) →
    lo + (c + 30) * Real.log sc.T ≤ U → zc ≤ lo → U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    (∀ α, (scale_root_certificates_2 κ P α).AffineRelationSystem m k₀ k₁) → (κ : ℝ) ≤ S₁ → 1 + (κ : ℝ) ≤ sc.T ^ (1 / 100 : ℝ) → 1 ≤ Fintype.card σ →
    ∀ s : RationalBoxApproximation w sc h η P q D R o ε,
      ∃ s' : RationalBoxApproximation w sc h η (scale_root_certificates_2 κ P) q (κ * D + S₁ ^ 6 * Real.log S) (κ * R + hle_112) (κ * o + hle_112)
          (κ * ε + o₁ sc),
        s'.y = s.y.smul κ ∧ ∀ δ : ℝ, prime_power_residue_family_condition.siegel_scale_bounds sc (root_window_weight h η P) s.y lo U δ →
          prime_power_residue_family_condition.siegel_scale_bounds sc (root_window_weight h η (scale_root_certificates_2 κ P)) s'.y lo (U - 10 * Real.log sc.T) (κ * δ + o₁ sc) := by
  refine ⟨0, ?_⟩
  intro w sc h η m k₀ k₁ lo U zc z σ _ _ P q _ D R o ε S S₁ hle_112 κ hT _ hS hP bounded_integral_weighted_coeff hz coordinate_height_bound_one hcz hr hR h_arg_8492 hD h_mem_2319
    hlo _ h_loc_369 h_loc_21640 h_loc_18710 h_le_4833 _ s
  have pol_110 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have adj_101 : (0 : ℝ) < sc.T := by linarith
  have h_loc_3903 : 1 ≤ Real.log sc.T := by
    rw [Real.le_log_iff_exp_le adj_101]
    have h3 : (3 : ℝ) ≤ 10 ^ 5000 :=
      le_trans (by norm_num : (3 : ℝ) ≤ 10 ^ 1) (pow_le_pow_right₀ (by norm_num) (by norm_num))
    have h_loc_24669 : (3 : ℝ) ≤ sc.T := h3.trans hT.1
    linarith [Real.exp_one_lt_d9]
  have tangent_size_one_of_height_axioms : ∀ α, (1 : ℝ) ≤ q α := fun α => by exact_mod_cast NeZero.one_le
  have h_loc_3603 : ∀ α, Real.log (q α) ≤ U + 30 * Real.log sc.T := fun α => by linarith [h_mem_2319 α]
  have h_loc_22453 : lo + 30 * Real.log sc.T ≤ U := by push_cast at hlo; linarith
  have hcard : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) :=
    le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) coordinate_height_bound_one) hcz
  obtain ⟨M, hM⟩ : ∃ M : σ → ℝ, ∀ α, M α = max lo (Real.log (q α) + 10 * Real.log sc.T) :=
    ⟨_, fun _ => rfl⟩
  have first_period_eq : ∀ α, 0 ≤ M α := fun α => by
    rw [hM]; exact le_max_of_le_right (add_nonneg (Real.log_nonneg (tangent_size_one_of_height_axioms α)) (by linarith))
  obtain ⟨ApproximateQuadraticForm, hQf⟩ : ∃ ApproximateQuadraticForm : σ → ℕ, ∀ α, ApproximateQuadraticForm α = residue_scale_index (M α) := ⟨_, fun _ => rfl⟩
  have : ∀ α, NeZero (ApproximateQuadraticForm α) := fun α => ⟨by rw [hQf]; exact (exponential_weight_pos _).ne'⟩
  have h_ne_zero_1243 : Real.exp (10 * Real.log sc.T) = sc.T ^ 10 := by
    rw [show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log adj_101]
  have hQ : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ ApproximateQuadraticForm α := fun α => by
    calc (q α : ℝ) * sc.T ^ 10 = Real.exp (Real.log (q α) + 10 * Real.log sc.T) := by
          rw [Real.exp_add, Real.exp_log (by linarith [tangent_size_one_of_height_axioms α]), h_ne_zero_1243]
      _ ≤ Real.exp (M α) := Real.exp_le_exp.mpr (by rw [hM]; exact le_max_right _ _)
      _ ≤ ApproximateQuadraticForm α := by rw [hQf]; exact Nat.le_ceil _
  have h_loc_8283 : ∀ α, lo ≤ Real.log (ApproximateQuadraticForm α) := fun α => by
    rw [hQf]; exact le_trans (by rw [hM]; exact le_max_left _ _) (le_log_ceil_exp (M α))
  have h_le_947 : ∀ α, Real.log (ApproximateQuadraticForm α) ≤ U + 30 * Real.log sc.T := fun α => by
    rw [hQf]
    refine le_trans (log_ceil_exp_le_1 (first_period_eq α)) ?_
    rw [hM]
    rcases le_total lo (Real.log (q α) + 10 * Real.log sc.T) with hle | hle
    · rw [max_eq_right hle]; linarith [h_mem_2319 α]
    · rw [max_eq_left hle]; linarith
  have h_loc_21966 : ∀ α, Real.log (ApproximateQuadraticForm α) ≤ sc.T ^ (1 / 1000 : ℝ) := fun α => (h_le_947 α).trans h_loc_369
  choose ζ' hζ' using fun α => (hS _ (h_loc_21640 α)).2 (q α) (bounded_integral_weighted_coeff α) (h_loc_3603 α)
  choose h_arg_13010 h_loc_3135 using fun α => (hS _ (affine_relations_transfer_1 (hP α) (h_loc_21640 α))).2 (q α) (bounded_integral_weighted_coeff α) (h_loc_3603 α)
  have hcell : ∀ α, SquareCornerBounds (Inv_100.smul κ (s.ζ α).toInv_100) (ζ' α).toInv_100 ((1 + κ) * prime_power_residue_family_condition.neg_mul_error_bound sc 2) := fun α =>
    midpoint_modulus_estimate (concatenate_scaled_certificates κ P α h η) (concatenate_average κ P α h η) (hQ α) (h_loc_21966 α) hT
      ((hS _ (hP α)).1 (ApproximateQuadraticForm α) (h_loc_8283 α) (h_le_947 α)).some
      ((hS _ (h_loc_21640 α)).1 (ApproximateQuadraticForm α) (h_loc_8283 α) (h_le_947 α)).some
      ((hS _ (affine_relations_transfer_1 (hP α) (h_loc_21640 α))).1 (ApproximateQuadraticForm α) (h_loc_8283 α) (h_le_947 α)).some
      (h_loc_3135 α) (s.good α) (hζ' α)
  have hpi := FiniteIndexData.SquareCornerBounds.wei_100 hcell
  have intertwine_transformed_operator : 0 ≤ (1 + (κ : ℝ)) * prime_power_residue_family_condition.neg_mul_error_bound sc 2 := by unfold prime_power_residue_family_condition.neg_mul_error_bound; positivity
  have hsq : Real.sqrt (∑ _α : σ, ((1 + (κ : ℝ)) * prime_power_residue_family_condition.neg_mul_error_bound sc 2) ^ 2) =
      (1 + (κ : ℝ)) * prime_power_residue_family_condition.neg_mul_error_bound sc 2 * Real.sqrt (Fintype.card σ) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _),
      Real.sqrt_sq intertwine_transformed_operator, mul_comm]
  have h_mem_2460 := scaled_error_le_1 pol_110 h_le_4833 (k := 2) le_rfl
  have h_loc_10186 : ∀ X : characteristic_locus → (∀ α, ZMod (q α)),
      ((Inv_100.wei_100 fun α => (s.ζ α).toInv_100).smul κ).Y X = (Inv_100.wei_100 fun α => Inv_100.smul κ (s.ζ α).toInv_100).Y X :=
    fun X => Ari_102.PrimeLocalAnalysis.smul_finset_sum_character κ Finset.univ _
  refine ⟨⟨ζ', hζ', s.y.smul κ, ?_, ?_⟩, rfl, ?_⟩
  · exact FiniteIndexData.cartier_image_smul hr κ h_loc_18710 (by linarith [hr.power_lower_bound])
      (le_trans hD (div_le_div_of_nonneg_left (by linarith [hr.bound_refl]) (by norm_num) (by norm_num)))
      s.rat
  · intro X hX
    have a1 := SquareCornerBounds.smul κ s.mab_100 X hX
    have a2 := hpi X hX
    rw [hsq, ← h_loc_10186 X] at a2
    have t := dist_triangle ((s.y.smul κ).Y X) (((Inv_100.wei_100 fun α => (s.ζ α).toInv_100).smul κ).Y X)
      ((Inv_100.wei_100 fun α => (ζ' α).toInv_100).Y X)
    have hs0 : 0 ≤ Real.sqrt (Fintype.card σ : ℝ) := Real.sqrt_nonneg _
    have := mul_le_mul_of_nonneg_right h_mem_2460 hs0
    nlinarith
  · intro δ hA
    have h1 := prime_power_residue_family_condition.invariant_family_extension_1 hT hcard h_loc_369 κ s.y
      (fun Q _ _ hl α => (hS _ (hP α)).1 (Q α) (hl α).1 (hl α).2) hA
    have heq : root_window_weight h η (scale_root_certificates_2 κ P) = fun α => κ • root_window_weight h η P α :=
      funext fun α => concatenate_scaled_certificates κ P α h η
    have hlo_101 := scaled_error_le_1 pol_110 h_le_4833 (k := 1) (by norm_num)
    rw [heq]
    intro Q _ hQ' hl J
    exact FiniteIndexData.family_le_mono (h1 Q hQ' (fun α => ⟨(hl α).1, (hl α).2.trans (by linarith)⟩) J)
      (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))

end ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility
