module

public import P.PadicCoefficientPrecompEquiv_M65327
public import P.SeparatedScaleBounds_M23067
public import P.ExistsBoundAfterMatrixMap_M59365
public import P.SiegelUniformizationFstOfProd_M67785
public import P.UniformWeightScaleEstimate_M27595
public import P.ExistsScaledWeightsWithLogBound_M37621

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData

private def admissible_nonnegative_transform (f : ℝ≥0 → ℝ≥0) : Prop := f 0 = 0 ∧ Monotone f ∧ ∀ x ≤ 1, f x ≤ 1

private def map_root_weights_1 (f : ℝ≥0 → ℝ≥0) (P : RootEnumerationCertificate) : RootEnumerationCertificate := fun j k => f (P j k)

private theorem map_concatenate_intervals {f : ℝ≥0 → ℝ≥0} (hf : f 0 = 0) (P : RootEnumerationCertificate) (h η : ℝ) :
    (map_root_weights_1 f P).concatenate_intervals h η = fun j μ => f (P.concatenate_intervals h η j μ) := by
  funext j μ
  simp only [RootEnumerationCertificate.concatenate_intervals, map_root_weights_1]; split_ifs <;> simp [hf]

private theorem affine_relations_map {f : ℝ≥0 → ℝ≥0} (hf : admissible_nonnegative_transform f) {P : RootEnumerationCertificate} {m : ℕ} {k₀ k₁ : ℤ}
    (hP : P.AffineRelationSystem m k₀ k₁) : (map_root_weights_1 f P).AffineRelationSystem m k₀ k₁ := by
  obtain ⟨eq_zero_of_rat_mul_integral, hfm, hf1⟩ := hf
  obtain ⟨ha, hl, hz, hs⟩ := hP
  refine ⟨fun k => hfm.comp_antitone (ha k), fun j k => hf1 _ (hl j k), fun j k hj => ?_,
    fun j k eva_108 => hs j k fun h0 => eva_108 ?_⟩
  · simp [map_root_weights_1, hz j k hj, eq_zero_of_rat_mul_integral]
  · simp [map_root_weights_1, h0, eq_zero_of_rat_mul_integral]

private theorem min_coefficient_condition (θ : ℝ≥0) : admissible_nonnegative_transform fun x => min x θ :=
  ⟨by simp, fun _ _ h => min_le_min_right θ h, fun x hx => (min_le_left x θ).trans hx⟩

private theorem admissible_truncated_sub (θ : ℝ≥0) : admissible_nonnegative_transform fun x => x - θ :=
  ⟨by simp, fun _ _ h => tsub_le_tsub_right h θ, fun x hx => tsub_le_self.trans hx⟩

private theorem half_mul_condition : admissible_nonnegative_transform fun x => (1 / 2 : ℝ≥0) * x := by
  refine ⟨by simp, fun a b hab => mul_le_mul_of_nonneg_left hab zero_le, fun x hx => ?_⟩
  calc (1 / 2 : ℝ≥0) * x ≤ (1 / 2) * 1 := mul_le_mul_of_nonneg_left hx zero_le
    _ ≤ 1 := by norm_num

private theorem weighted_add_bound {g : ℝ≥0 → ℝ≥0} (hg : admissible_nonnegative_transform g) :
    admissible_nonnegative_transform fun x => (1 / 2 : ℝ≥0) * (x + g x) := by
  obtain ⟨h0, hm, h1⟩ := hg
  refine ⟨by simp [h0], fun a b hab => mul_le_mul_of_nonneg_left (add_le_add hab (hm hab)) zero_le, fun x hx => ?_⟩
  calc (1 / 2 : ℝ≥0) * (x + g x) ≤ (1 / 2) * (1 + 1) := mul_le_mul_of_nonneg_left (add_le_add hx (h1 x hx)) zero_le
    _ = 1 := by norm_num

private def measure_cutoff (x : ℝ) : ℕ := ⌈Real.exp x⌉₊

private theorem exp_weight_pos (x : ℝ) : 0 < measure_cutoff x := Nat.ceil_pos.mpr (Real.exp_pos x)

private theorem exp_le_majorant (x : ℝ) : Real.exp x ≤ measure_cutoff x := Nat.le_ceil _

private theorem le_log_rounded_exp (x : ℝ) : x ≤ Real.log (measure_cutoff x) := by
  rw [Real.le_log_iff_exp_le (by exact_mod_cast exp_weight_pos x)]
  exact exp_le_majorant x

private theorem rounded_exp_le_exp_add_one {x : ℝ} (hx : 0 ≤ x) : (measure_cutoff x : ℝ) ≤ Real.exp (x + 1) := by
  rw [Real.exp_add]
  have h1 : 1 ≤ Real.exp x := Real.one_le_exp hx
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
  have h3 : ((measure_cutoff x : ℕ) : ℝ) < Real.exp x + 1 := Nat.ceil_lt_add_one (Real.exp_pos x).le
  nlinarith

private theorem log_rounded_exp_le {x : ℝ} (hx : 0 ≤ x) : Real.log (measure_cutoff x) ≤ x + 1 := by
  rw [Real.log_le_iff_le_exp (by exact_mod_cast exp_weight_pos x)]
  exact rounded_exp_le_exp_add_one hx

private theorem three_le_log_of_large {S₁ : ℝ} (h : 10 ^ 9 ≤ S₁) : 3 ≤ Real.log S₁ := by
  rw [Real.le_log_iff_exp_le (by linarith)]
  have h3 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
  have he : Real.exp 1 ≤ 3 := by have := Real.exp_one_lt_d9; linarith
  have : Real.exp 1 ^ 3 ≤ 3 ^ 3 := pow_le_pow_left₀ (Real.exp_pos 1).le he 3
  rw [h3]; linarith

private theorem log_sqrt_billion_floor_le : Real.log 31622 ≤ 10.4 := by
  have h1 : Real.log 31622 ≤ Real.log (2 ^ 15) := Real.log_le_log (by norm_num) (by norm_num)
  rw [Real.log_pow] at h1
  push_cast at h1; linarith [Real.log_two_lt_d9]

private theorem sqrt_log_estimate {c z S₁ hle_112 θ : ℝ} (hcz : 1 ≤ c * z) (h_arg_8492 : c * z ≤ S₁)
    (hS₁ : 10 ^ 9 ≤ S₁) (hδ : 1 / S₁ ≤ hle_112) (h_ne_zero_1249 : 0 ≤ θ) (hθ : θ ≤ 1) :
    100 * (θ + 2) * √(2 * (c * z)) * (1 + Real.log (√(2 * (c * z)) / hle_112)) + 10 ≤
        1000 * √(c * z) * Real.log S₁ ∧
      100 * (θ + 2) * √(2 * (c * z)) * (1 + Real.log (√(2 * (c * z)) / hle_112)) + 10 ≤ S₁ / 2 := by
  have hS0 : 0 < S₁ := by linarith
  have prime_bound_le : 0 < hle_112 := lt_of_lt_of_le (by positivity) hδ
  have period_coordinates_2 : 3 ≤ Real.log S₁ := three_le_log_of_large hS₁
  set L := Real.log S₁ with hL
  set t := √(c * z) with ht
  have mem_base_of_mem_dvr_localizations : 1 ≤ t := by
    rw [ht, ← Real.sqrt_one]; exact Real.sqrt_le_sqrt hcz
  have exc_101 : 0 < t := by linarith
  have hs0 : √(2 * (c * z)) = √2 * t := by rw [ht, Real.sqrt_mul (by norm_num)]
  have h_le_7863 : √2 ≤ 1.5 := by
    calc √2 ≤ √(1.5 ^ 2) := Real.sqrt_le_sqrt (by norm_num)
      _ = 1.5 := Real.sqrt_sq (by norm_num)
  have h_lt_985 : 0 < √2 := by positivity
  have h_loc_5194 : Real.log √2 ≤ 0.35 := by
    rw [Real.log_sqrt (by norm_num)]; have := Real.log_two_lt_d9; linarith
  have hu : √S₁ ^ 2 = S₁ := Real.sq_sqrt hS0.le
  have htu : t ≤ √S₁ := Real.sqrt_le_sqrt h_arg_8492
  have h_loc_6864 : Real.log t ≤ L / 2 := by
    calc Real.log t ≤ Real.log √S₁ := Real.log_le_log exc_101 htu
      _ = L / 2 := by rw [Real.log_sqrt hS0.le]
  have hinv : 1 / hle_112 ≤ S₁ := by
    rw [div_le_iff₀ prime_bound_le]; rw [div_le_iff₀ hS0] at hδ; linarith
  have hB : 1 + Real.log (√(2 * (c * z)) / hle_112) ≤ 1.35 + 1.5 * L := by
    have h1 : √(2 * (c * z)) / hle_112 ≤ √2 * t * S₁ := by
      rw [hs0, div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left hinv (by positivity)
    have h2 : Real.log (√(2 * (c * z)) / hle_112) ≤ Real.log (√2 * t * S₁) :=
      Real.log_le_log (by rw [hs0]; positivity) h1
    rw [Real.log_mul (by positivity) hS0.ne', Real.log_mul h_lt_985.ne' exc_101.ne'] at h2
    linarith
  have hK : 100 * (θ + 2) * √(2 * (c * z)) ≤ 450 * t := by
    rw [hs0]
    have : (θ + 2) * √2 ≤ 3 * 1.5 := mul_le_mul (by linarith) h_le_7863 h_lt_985.le (by norm_num)
    nlinarith
  have hK0 : 0 ≤ 100 * (θ + 2) * √(2 * (c * z)) := by positivity
  have h_loc_3471 : 100 * (θ + 2) * √(2 * (c * z)) * (1 + Real.log (√(2 * (c * z)) / hle_112)) + 10 ≤
      617.5 * t + 675 * t * L := by
    have e1 := mul_le_mul_of_nonneg_left hB hK0
    have e2 := mul_le_mul_of_nonneg_right hK (by linarith : (0 : ℝ) ≤ 1.35 + 1.5 * L)
    nlinarith
  refine ⟨?_, ?_⟩
  · have : 0 ≤ t * (L - 3) := mul_nonneg exc_101.le (by linarith)
    nlinarith
  · set u := √S₁ with hu'
    have hu0 : 31622 ≤ u := by
      rw [hu']
      calc (31622 : ℝ) = √(31622 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ ≤ √S₁ := Real.sqrt_le_sqrt (by linarith)
    have h_loc_4062 : L = 2 * Real.log u := by
      rw [hL, hu', Real.log_sqrt hS0.le]; ring
    have h_loc_5751 : Real.log u ≤ 9.4 + u / 31622 := by
      have h1 : Real.log u = Real.log 31622 + Real.log (u / 31622) := by
        rw [← Real.log_mul (by norm_num) (by positivity)]; congr 1; field_simp
      have h2 := Real.log_le_sub_one_of_pos (by positivity : 0 < u / 31622)
      have h3 := log_sqrt_billion_floor_le
      linarith
    have h_lt_325 : 0 ≤ L := by linarith
    have e1 : 617.5 * t + 675 * t * L ≤ 617.5 * u + 675 * u * L := by
      have := mul_le_mul_of_nonneg_right htu h_lt_325
      nlinarith
    have e2 : 675 * u * L ≤ 1350 * u * (9.4 + u / 31622) := by
      rw [h_loc_4062]; have := mul_le_mul_of_nonneg_left h_loc_5751 (by linarith : (0 : ℝ) ≤ 1350 * u); nlinarith
    have spe_100 : 0 ≤ u * (0.4573 * u - 13307.5) := mul_nonneg (by linarith) (by linarith)
    have finite_prime_condition_of_max_valuation_diff : S₁ = u ^ 2 := hu.symm
    nlinarith

private theorem cast_pair_approximation_projection {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {n : ℕ} [NeZero n] {a b : ℕ → ℝ → ℝ≥0}
    (e : a = b) (ζ : ResidueCellEstimate w sc n a) : (cast (congrArg (ResidueCellEstimate w sc n) e) ζ).toInv_100 = ζ.toInv_100 := by
  subst e; rfl

private theorem residue_moment_bounds_cast {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {n : ℕ} [NeZero n] {a b : ℕ → ℝ → ℝ≥0}
    (e : a = b) (ζ : ResidueCellEstimate w sc n a) (hζ : prime_power_residue_family_condition.ResidueMomentBounds ζ) :
    prime_power_residue_family_condition.ResidueMomentBounds (cast (congrArg (ResidueCellEstimate w sc n) e) ζ) := by
  subst e; exact hζ

theorem enumeration_certificate_error_bound : ∃ c : ℕ, ∀ {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] {P : σ → RootEnumerationCertificate} {q : σ → ℕ} [∀ α, NeZero (q α)]
    {D R o ε S S₁ hle_112 : ℝ}
    (θ : ℝ≥0) (q' : σ → ℕ) [∀ α, NeZero (q' α)],
    prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc → sc.e ≤ (sc.T ^ c)⁻¹ → finite_ball_condition w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc →
    (∀ α, (P α).AffineRelationSystem m k₀ k₁) → (∀ α, zc ≤ Real.log (q α)) → (∀ α, Real.log (q α) ≤ z) → 1 ≤ z →
    (Fintype.card σ : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) → FiniteIndexData.SeparatedScaleBounds S S₁ hle_112 → R ≤ S₁ / 2 →
    (Fintype.card σ : ℝ) * z ≤ S₁ → D ≤ S / 10 ^ 10 → (∀ α, Real.log (q α) + 30 * Real.log sc.T ≤ U) →
    lo + (c + 30) * Real.log sc.T ≤ U → zc ≤ lo → U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    (sc.T)⁻¹ ≤ θ → θ ≤ 1 → (∀ α, q' α ∣ q α) →
    (∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ q α ∧ (q α : ℝ) ≤ 2 * sc.T ^ 10 * q' α) → (∀ α, zc ≤ Real.log (q' α)) → 1 ≤ Fintype.card σ →
    R + 1000 * Real.sqrt (Fintype.card σ * z) * Real.log S₁ ≤ S₁ →
    ∀ s : RationalBoxApproximation w sc h η P q D R o ε,
      ∃ s' : RationalBoxApproximation w sc h η (scale_root_certificates_1 θ P) q (D + 10 * S₁ ^ 6 * Real.log S)
          (R + 1000 * Real.sqrt (Fintype.card σ * z) * Real.log S₁) (o + 20 * hle_112) (ε + o₁ sc),
        s'.y = square_corner_bounds_lift θ q' s.y ∧ ∀ δ : ℝ, prime_power_residue_family_condition.siegel_scale_bounds sc (root_window_weight h η P) s.y lo U δ →
          prime_power_residue_family_condition.siegel_scale_bounds sc (root_window_weight h η (scale_root_certificates_1 θ P)) s'.y lo (U - 10 * Real.log sc.T) (δ + o₁ sc) := by
  refine ⟨0, ?_⟩
  intro w sc h η m k₀ k₁ lo U zc z σ _ _ P q _ D R o ε S S₁ hle_112 θ q' _ hT _ hS hP bounded_integral_weighted_coeff hz coordinate_height_bound_one hcz hr hR
    h_arg_8492 hD h_mem_2319 prime_lower_bound _ h_loc_369 h_loc_11567 h_le_5931 _ hlo_172 h_ne_zero_473 _ _ s
  have hlo : lo + 30 * Real.log sc.T ≤ U := by norm_num at prime_lower_bound; linarith
  have adj_101 : 0 < sc.T := lt_of_lt_of_le (by positivity) hT.1
  have pol_110 : 1 ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have h_loc_3903 : 1 ≤ Real.log sc.T := by
    rw [Real.le_log_iff_exp_le adj_101]; have := Real.exp_one_lt_d9
    have hlo_156 : (10 : ℝ) ≤ 10 ^ 5000 := le_self_pow₀ (by norm_num) (by norm_num)
    have h_le_6662 : (10 : ℝ) ≤ sc.T := hlo_156.trans hT.1
    linarith
  have h_lt_437 : (θ : ℝ) ≤ 1 := by exact_mod_cast h_le_5931
  have hcard : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) :=
    le_trans (le_mul_of_one_le_right (by positivity) coordinate_height_bound_one) hcz
  have tangent_size_one_of_height_axioms : ∀ α, (1 : ℝ) ≤ q α := fun α => by exact_mod_cast NeZero.one_le
  have h_loc_17531 : ∀ α, (1 : ℝ) ≤ q' α := fun α => by exact_mod_cast NeZero.one_le
  have h_loc_3603 : ∀ α, Real.log (q α) ≤ U + 30 * Real.log sc.T := fun α => by linarith [h_mem_2319 α]
  have h_loc_10235 : ∀ α, (q' α : ℝ) ≤ q α := fun α => by
    have h4 : 1 ≤ sc.T ^ 4 := one_le_pow₀ pol_110; have := (hlo_172 α).1
    nlinarith [h_loc_17531 α]
  have h_le_4804 : ∀ α, Real.log (q' α) ≤ U + 30 * Real.log sc.T := fun α =>
    (Real.log_le_log (by linarith [h_loc_17531 α]) (h_loc_10235 α)).trans (h_loc_3603 α)
  have h_loc_6288 : ∀ f, admissible_nonnegative_transform f → ∀ α (n : ℕ) [NeZero n], lo ≤ Real.log n →
      Real.log n ≤ U + 30 * Real.log sc.T → Nonempty (w.InvariantPairApproximation sc n fun j μ => f ((P α).concatenate_intervals h η j μ)) := by
    intro f hf α n _ h1 h2
    rw [← map_concatenate_intervals hf.1 (P α) h η]; exact (hS _ (affine_relations_map hf (hP α))).1 n h1 h2
  have selected_weight_index : ∀ f, admissible_nonnegative_transform f → ∀ α (n : ℕ) [NeZero n], zc ≤ Real.log n →
      Real.log n ≤ U + 30 * Real.log sc.T →
      ∃ ζ : ResidueCellEstimate w sc n (fun j μ => f ((P α).concatenate_intervals h η j μ)), prime_power_residue_family_condition.ResidueMomentBounds ζ := by
    intro f hf α n _ h1 h2
    rw [← map_concatenate_intervals hf.1 (P α) h η]; exact (hS _ (affine_relations_map hf (hP α))).2 n h1 h2
  have hc' : ∀ α, ∃ ζ : ResidueCellEstimate w sc (q α) ((scale_root_certificates_1 θ P α).concatenate_intervals h η), prime_power_residue_family_condition.ResidueMomentBounds ζ :=
    fun α => (hS _ (affine_relations_map (min_coefficient_condition θ) (hP α))).2 (q α) (bounded_integral_weighted_coeff α) (h_loc_3603 α)
  choose ζ' hζ' using hc'
  have h_loc_8523 : ∀ α, (scale_root_certificates_1 θ P α).concatenate_intervals h η = fun j μ => min ((P α).concatenate_intervals h η j μ) θ :=
    fun α => map_concatenate_intervals (f := fun x => min x θ) (by simp) (P α) h η
  choose h_arg_11793 h_loc_11328 using fun α => selected_weight_index _ (admissible_truncated_sub θ) α (q' α) (h_ne_zero_473 α) (h_le_4804 α)
  choose h_arg_8863 h_arg_10171 using fun α => selected_weight_index _ (admissible_truncated_sub θ) α (q α) (bounded_integral_weighted_coeff α) (h_loc_3603 α)
  choose h_arg_10522 h_arg_5955 using fun α => selected_weight_index _ half_mul_condition α (q α) (bounded_integral_weighted_coeff α) (h_loc_3603 α)
  choose h_arg_3883 h_arg_11413 using fun α =>
    selected_weight_index _ (weighted_add_bound (min_coefficient_condition θ)) α (q α) (bounded_integral_weighted_coeff α) (h_loc_3603 α)
  choose h_arg_11529 h_arg_12076 using fun α =>
    selected_weight_index _ (weighted_add_bound (admissible_truncated_sub θ)) α (q α) (bounded_integral_weighted_coeff α) (h_loc_3603 α)
  obtain ⟨M, hM⟩ : ∃ M : σ → ℝ, ∀ α, M α = max lo (Real.log (q α) + 10 * Real.log sc.T) :=
    ⟨_, fun _ => rfl⟩
  have first_period_eq : ∀ α, 0 ≤ M α := fun α => by
    rw [hM]; exact le_max_of_le_right (add_nonneg (Real.log_nonneg (tangent_size_one_of_height_axioms α)) (by linarith))
  have h_le_8242 : ∀ α, lo ≤ M α := fun α => by rw [hM]; exact le_max_left _ _
  have hMU : ∀ α, M α + 10 * Real.log sc.T + 2 ≤ U + 30 * Real.log sc.T := fun α => by
    rw [hM]
    rcases le_total lo (Real.log (q α) + 10 * Real.log sc.T) with hle | hle
    · rw [max_eq_right hle]; linarith [h_mem_2319 α]
    · rw [max_eq_left hle]; linarith
  obtain ⟨ApproximateQuadraticForm, hQf⟩ : ∃ ApproximateQuadraticForm : σ → ℕ, ∀ α, ApproximateQuadraticForm α = measure_cutoff (M α) := ⟨_, fun _ => rfl⟩
  obtain ⟨h_arg_1331, h_arg_6167⟩ : ∃ h_arg_1331 : σ → ℕ, ∀ α, h_arg_1331 α = measure_cutoff (M α + 10 * Real.log sc.T + 1) :=
    ⟨_, fun _ => rfl⟩
  have : ∀ α, NeZero (ApproximateQuadraticForm α) := fun α => ⟨by rw [hQf]; exact (exp_weight_pos _).ne'⟩
  have : ∀ α, NeZero (h_arg_1331 α) := fun α => ⟨by rw [h_arg_6167]; exact (exp_weight_pos _).ne'⟩
  have h_ne_zero_1243 : Real.exp (10 * Real.log sc.T) = sc.T ^ 10 := by
    rw [show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log adj_101]
  have hQ : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ ApproximateQuadraticForm α := fun α => by
    rw [hQf]
    calc (q α : ℝ) * sc.T ^ 10 = Real.exp (Real.log (q α) + 10 * Real.log sc.T) := by
          rw [Real.exp_add, Real.exp_log (by linarith [tangent_size_one_of_height_axioms α]), h_ne_zero_1243]
      _ ≤ Real.exp (M α) := Real.exp_le_exp.mpr (by rw [hM]; exact le_max_right _ _)
      _ ≤ measure_cutoff (M α) := exp_le_majorant _
  have h_le_5829 : ∀ α, M α ≤ Real.log (ApproximateQuadraticForm α) := fun α => by rw [hQf]; exact le_log_rounded_exp _
  have h_le_8246 : ∀ α, Real.log (ApproximateQuadraticForm α) ≤ M α + 1 := fun α => by rw [hQf]; exact log_rounded_exp_le (first_period_eq α)
  have hQ₂ : ∀ α, (ApproximateQuadraticForm α : ℝ) * sc.T ^ 10 ≤ h_arg_1331 α := fun α => by
    rw [hQf, h_arg_6167]
    calc (measure_cutoff (M α) : ℝ) * sc.T ^ 10 ≤ Real.exp (M α + 1) * Real.exp (10 * Real.log sc.T) := by
          rw [h_ne_zero_1243]; exact mul_le_mul_of_nonneg_right (rounded_exp_le_exp_add_one (first_period_eq α)) (by positivity)
      _ = Real.exp (M α + 10 * Real.log sc.T + 1) := by rw [← Real.exp_add]; ring_nf
      _ ≤ measure_cutoff (M α + 10 * Real.log sc.T + 1) := exp_le_majorant _
  have h_le_3608 : ∀ α, M α + 10 * Real.log sc.T + 1 ≤ Real.log (h_arg_1331 α) := fun α => by
    rw [h_arg_6167]; exact le_log_rounded_exp _
  have h_le_7299 : ∀ α, Real.log (h_arg_1331 α) ≤ M α + 10 * Real.log sc.T + 2 := fun α => by
    rw [h_arg_6167]; have := log_rounded_exp_le (x := M α + 10 * Real.log sc.T + 1) (by linarith [first_period_eq α])
    linarith
  have h_loc_8283 : ∀ α, lo ≤ Real.log (ApproximateQuadraticForm α) := fun α => (h_le_8242 α).trans (h_le_5829 α)
  have h_le_947 : ∀ α, Real.log (ApproximateQuadraticForm α) ≤ U + 30 * Real.log sc.T := fun α => by
    linarith [h_le_8246 α, hMU α]
  have h_lt_1235 : ∀ α, lo ≤ Real.log (h_arg_1331 α) := fun α => by linarith [h_le_8242 α, h_le_3608 α]
  have h_loc_23761 : ∀ α, Real.log (h_arg_1331 α) ≤ U + 30 * Real.log sc.T := fun α => by
    linarith [h_le_7299 α, hMU α]
  have hlo_101 : prime_power_residue_family_condition.rational_ultrascale_residue_scale sc ≤ o₁ sc := by
    unfold prime_power_residue_family_condition.rational_ultrascale_residue_scale o₁ prime_power_residue_family_condition.neg_mul_error_bound; exact Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
  have h_le_2131 : prime_power_residue_family_condition.neg_mul_error_bound sc 3 ≤ o₁ sc := hlo_101
  have hn2 := prime_power_residue_family_condition.uniform_weight_scale_estimate (q := q) (q' := q') (Q := ApproximateQuadraticForm) h_loc_11567 h_le_5931 hT hcard s.ζ
    (fun α => cast (congrArg (ResidueCellEstimate w sc (q α)) (h_loc_8523 α)) (ζ' α)) h_arg_11793 h_arg_8863 s.good
    (fun α => residue_moment_bounds_cast (h_loc_8523 α) (ζ' α) (hζ' α)) h_loc_11328 h_arg_10171 h_arg_10522 h_arg_3883 h_arg_11529 h_arg_5955 h_arg_11413 h_arg_12076
    (fun α => (hlo_172 α).1) hQ (fun α => (h_le_947 α).trans h_loc_369)
    (fun α => ⟨(hS _ (hP α)).1 (ApproximateQuadraticForm α) (h_loc_8283 α) (h_le_947 α),
      h_loc_6288 _ (min_coefficient_condition θ) α (ApproximateQuadraticForm α) (h_loc_8283 α) (h_le_947 α),
      h_loc_6288 _ (admissible_truncated_sub θ) α (ApproximateQuadraticForm α) (h_loc_8283 α) (h_le_947 α)⟩)
    (fun α => ⟨h_loc_6288 _ half_mul_condition α (ApproximateQuadraticForm α) (h_loc_8283 α) (h_le_947 α),
      h_loc_6288 _ (weighted_add_bound (min_coefficient_condition θ)) α (ApproximateQuadraticForm α) (h_loc_8283 α) (h_le_947 α),
      h_loc_6288 _ (weighted_add_bound (admissible_truncated_sub θ)) α (ApproximateQuadraticForm α) (h_loc_8283 α) (h_le_947 α)⟩)
    h_arg_1331 hQ₂ (fun α => (h_loc_23761 α).trans h_loc_369)
    (fun α => h_loc_6288 _ (min_coefficient_condition θ) α (h_arg_1331 α) (h_lt_1235 α) (h_loc_23761 α))
  refine ⟨⟨ζ', hζ', square_corner_bounds_lift θ q' s.y, ?_, ?_⟩, rfl, ?_⟩
  · rcases isEmpty_or_nonempty σ with hσ | hσ
    · intro X hX
      have e0 : √(Fintype.card σ : ℝ) = 0 := by simp [Fintype.card_eq_zero]
      have a1 := SquareCornerBounds.square_corner_bounds_lift θ q' s.mab_100 X hX; have a2 := hn2 X hX
      have a3 := s.mab_100 X hX
      have hpi : (Inv_100.wei_100 fun α => (cast (congrArg (ResidueCellEstimate w sc (q α)) (h_loc_8523 α)) (ζ' α)).toInv_100) =
          Inv_100.wei_100 fun α => (s.ζ α).toInv_100 := congrArg Inv_100.wei_100 (funext fun α => isEmptyElim α)
      rw [hpi] at a2; rw [e0, mul_zero] at a1 a2 a3
      have hxy : (square_corner_bounds_lift θ q' s.y).Y X = s.y.Y X := by
        apply dist_le_zero.mp
        have t1 := dist_triangle ((square_corner_bounds_lift θ q' s.y).Y X)
          ((square_corner_bounds_lift θ q' (Inv_100.wei_100 fun α => (s.ζ α).toInv_100)).Y X) ((Inv_100.wei_100 fun α => (s.ζ α).toInv_100).Y X)
        have t2 := dist_triangle ((square_corner_bounds_lift θ q' s.y).Y X) ((Inv_100.wei_100 fun α => (s.ζ α).toInv_100).Y X) (s.y.Y X)
        rw [dist_comm ((Inv_100.wei_100 fun α => (s.ζ α).toInv_100).Y X)] at t2
        linarith
      rw [hxy]
      have hS1 : 0 ≤ Real.log S₁ := Real.log_nonneg (by linarith [hr.power_lower_bound])
      have hS0 : 0 ≤ Real.log S := Real.log_nonneg (by linarith [hr.bound_refl])
      have prime_bound_le : 0 ≤ hle_112 := le_trans (div_nonneg zero_le_one (by linarith [hr.power_lower_bound])) hr.inv_scale_le
      exact FiniteIndexData.cartier_image_condition_mono s.rat
        (le_add_of_nonneg_right (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) hS1))
        (le_add_of_nonneg_right (mul_nonneg (mul_nonneg (by norm_num) (by positivity)) hS0))
        (le_add_of_nonneg_right (mul_nonneg (by norm_num) prime_bound_le)) X hX
    have h_le_5071 : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast Fintype.card_pos
    have h_loc_19051 : 1 ≤ (Fintype.card σ : ℝ) * z := by nlinarith
    obtain ⟨hb1, hb2⟩ := sqrt_log_estimate h_loc_19051 h_arg_8492 hr.power_lower_bound hr.inv_scale_le θ.coe_nonneg h_lt_437
    have h_loc_20382 : 0 < S₁ := by linarith [hr.power_lower_bound]
    have prime_bound_le : 0 < hle_112 := lt_of_lt_of_le (by positivity) hr.inv_scale_le
    set s0 := √(2 * ((Fintype.card σ : ℝ) * z)) with hs0
    have h_loc_10447 : 1 ≤ s0 := by
      rw [hs0, ← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
    have h_le_159 : s0 ≤ S₁ := by
      rw [hs0]
      calc √(2 * ((Fintype.card σ : ℝ) * z)) ≤ √(S₁ ^ 2) :=
            Real.sqrt_le_sqrt (by nlinarith [hr.power_lower_bound])
        _ = S₁ := Real.sqrt_sq h_loc_20382.le
    have hH : Real.log ((∏ α, (q α : ℝ)) * ∏ α, (q' α : ℝ)) ≤ s0 ^ 2 := by
      have tan_101 : ∀ α, (q α : ℝ) ≠ 0 := fun α => (by linarith [tangent_size_one_of_height_axioms α] : (0 : ℝ) < q α).ne'
      have h_ne_zero_1227 : ∀ α, (q' α : ℝ) ≠ 0 := fun α => (by linarith [h_loc_17531 α] : (0 : ℝ) < q' α).ne'
      rw [hs0, Real.sq_sqrt (by linarith),
        Real.log_mul (Finset.prod_ne_zero_iff.mpr fun α _ => tan_101 α)
          (Finset.prod_ne_zero_iff.mpr fun α _ => h_ne_zero_1227 α),
        Real.log_prod (fun α _ => tan_101 α), Real.log_prod (fun α _ => h_ne_zero_1227 α)]
      have e1 : ∑ α, Real.log (q α) ≤ ∑ _α : σ, z := Finset.sum_le_sum fun α _ => hz α
      have e2 : ∑ α, Real.log (q' α) ≤ ∑ _α : σ, z := Finset.sum_le_sum fun α _ =>
        (Real.log_le_log (by linarith [h_loc_17531 α]) (h_loc_10235 α)).trans (hz α)
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at e1 e2; linarith
    have h_le_402 : D ≤ S / 10 ^ 9 := by have := hr.bound_refl; linarith
    have log_height_rat_cast_le_1 := FiniteIndexData.product_modulus_family_bound hr θ (by linarith [hr.power_lower_bound] : (θ : ℝ) ≤ S₁) q' h_loc_10447 h_le_159 hH
      (by linarith : R ≤ S₁)
      (by linarith : R + 100 * ((θ : ℝ) + 2) * s0 * (1 + Real.log (s0 / hle_112)) + 10 ≤ S₁) h_le_402 s.rat
    exact FiniteIndexData.cartier_image_condition_mono log_height_rat_cast_le_1 (by linarith) le_rfl
      (by nlinarith [mul_le_mul_of_nonneg_right h_lt_437 prime_bound_le.le])
  · intro X hX
    have a1 := SquareCornerBounds.square_corner_bounds_lift θ q' s.mab_100 X hX; have a2 := hn2 X hX
    rw [show (Inv_100.wei_100 fun α => (cast (congrArg (ResidueCellEstimate w sc (q α)) (h_loc_8523 α)) (ζ' α)).toInv_100) =
      Inv_100.wei_100 fun α => (ζ' α).toInv_100 from congrArg Inv_100.wei_100 (funext fun α => cast_pair_approximation_projection (h_loc_8523 α) (ζ' α))] at a2
    have hsq : 0 ≤ √(Fintype.card σ : ℝ) := Real.sqrt_nonneg _
    have := dist_triangle ((square_corner_bounds_lift θ q' s.y).Y X)
      ((square_corner_bounds_lift θ q' (Inv_100.wei_100 fun α => (s.ζ α).toInv_100)).Y X) ((Inv_100.wei_100 fun α => (ζ' α).toInv_100).Y X)
    nlinarith [mul_le_mul_of_nonneg_right h_le_2131 hsq]
  · intro δ hA
    have hp : ∀ α m μ, root_window_weight h η P α m μ ≤ 1 := by
      intro α j μ; simp only [root_window_weight, RootEnumerationCertificate.concatenate_intervals]; split_ifs; exacts [(hP α).2.1 _ _, zero_le_one]
    have hA' := prime_power_residue_family_condition.modular_profile_approximation hT hcard h_loc_369 h_le_5931 h_loc_11567 hp (fun α => (hlo_172 α).1) h_mem_2319 s.y
      (fun Q _ _ hl α => ⟨(hS _ (hP α)).1 (Q α) (hl α).1 (hl α).2,
        h_loc_6288 _ (min_coefficient_condition θ) α (Q α) (hl α).1 (hl α).2,
        h_loc_6288 _ (admissible_truncated_sub θ) α (Q α) (hl α).1 (hl α).2,
        h_loc_6288 _ half_mul_condition α (Q α) (hl α).1 (hl α).2,
        h_loc_6288 _ (weighted_add_bound (min_coefficient_condition θ)) α (Q α) (hl α).1 (hl α).2,
        h_loc_6288 _ (weighted_add_bound (admissible_truncated_sub θ)) α (Q α) (hl α).1 (hl α).2⟩)
      (fun α => selected_weight_index _ (admissible_truncated_sub θ) α (q' α) (h_ne_zero_473 α) (h_le_4804 α)) hA
    have heq : root_window_weight h η (scale_root_certificates_1 θ P) = fun α m μ => min (root_window_weight h η P α m μ) θ := funext h_loc_8523
    have hlo_101 : prime_power_residue_family_condition.neg_mul_error_bound sc 4 ≤ o₁ sc := by
      unfold o₁ prime_power_residue_family_condition.neg_mul_error_bound; exact Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
    rw [heq]
    intro Q _ hQ' hl J
    exact FiniteIndexData.family_le_mono (hA' Q hQ' hl J)
      (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))

end ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility
