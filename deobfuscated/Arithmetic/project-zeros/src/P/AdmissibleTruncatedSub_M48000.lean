module

public import P.PadicCoefficientPrecompEquiv_M65327
public import P.SeparatedScaleBounds_M23067
public import P.SquareCornerBoundsMap_M16091
import P.ExistsBoundAfterMatrixMap_M59365
import P.SiegelUniformizationFstOfProd_M67785
import P.AlgebraicIndependentOfAdjoinEqTop_M62551
import P.PrimePowerLiftConditionReindex_M74183
import P.SumCharacterSplit_M03621
import P.SquareCornerBoundsMono_M22631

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

private theorem cast_pair_approximation_projection {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {n : ℕ} [NeZero n] {a b : ℕ → ℝ → ℝ≥0}
    (e : a = b) (ζ : ResidueCellEstimate w sc n a) : (cast (congrArg (ResidueCellEstimate w sc n) e) ζ).toInv_100 = ζ.toInv_100 := by
  subst e; rfl

private theorem residue_moment_bounds_cast {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {n : ℕ} [NeZero n] {a b : ℕ → ℝ → ℝ≥0}
    (e : a = b) (ζ : ResidueCellEstimate w sc n a) (hζ : prime_power_residue_family_condition.ResidueMomentBounds ζ) :
    prime_power_residue_family_condition.ResidueMomentBounds (cast (congrArg (ResidueCellEstimate w sc n) e) ζ) := by
  subst e; exact hζ

private theorem sum_modulus_coordinate_estimate {w : com_125.FlatUltrafilterModel} {σ : Type} [Fintype σ] [DecidableEq σ] {q q' : σ → ℕ}
    [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] (F : ∀ s : σ ⊕ σ, Inv_100 w (ZMod (Sum.elim q q' s)))
    (X : characteristic_locus → ∀ s : σ ⊕ σ, ZMod (Sum.elim q q' s)) (hX : siegel_uniformization_1 X) :
    (exi_108 (Equiv.sumPiEquivProdPi fun s => ZMod (Sum.elim q q' s)) (PrimeLocalAnalysis.uniform_fibers_of_equiv _)
      (Inv_100.box (Inv_100.wei_100 fun α => F (Sum.inl α)) (Inv_100.wei_100 fun α => F (Sum.inr α)))).Y X =
        (Inv_100.wei_100 F).Y X := by
  obtain ⟨int_109, h_loc_10636⟩ := joint_iff_marginals_and_independence.1 (show siegel_uniformization_1 fun ω s => X ω s from hX)
  have h_loc_6434 : ∀ s, mem_polar_cone_1 ((F s).Y fun o => X o s) ∧ bou_100 (fun o => X o s) ((F s).Y fun o => X o s) :=
    fun s => ⟨mem_polar_cone_of_eq_zero w.A.prod ((F s).mean _ (int_109 s)), (F s).fix _ (int_109 s)⟩
  obtain ⟨K, hK, hxK, -⟩ := exists_pairing_cone_subset_polar h_loc_10636 h_loc_6434
  exact (sum_character_split hK hxK).symm

theorem exists_residue_scaling_bound : ∃ c : ℕ, ∀ {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] {P : σ → RootEnumerationCertificate} {q : σ → ℕ} [∀ α, NeZero (q α)]
    {D R o ε S S₁ hle_112 : ℝ}
    (θ : ℝ≥0) (q' : σ → ℕ) [∀ α, NeZero (q' α)],
    prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc → sc.e ≤ (sc.T ^ c)⁻¹ → finite_ball_condition w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc →
    (∀ α, (P α).AffineRelationSystem m k₀ k₁) → (∀ α, zc ≤ Real.log (q α)) → (∀ α, Real.log (q α) ≤ z) → 1 ≤ z →
    (Fintype.card σ : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) → FiniteIndexData.SeparatedScaleBounds S S₁ hle_112 → R ≤ S₁ / 2 →
    (Fintype.card σ : ℝ) * z ≤ S₁ → D ≤ S / 10 ^ 10 → (∀ α, Real.log (q α) + 30 * Real.log sc.T ≤ U) →
    lo + (c + 30) * Real.log sc.T ≤ U → zc ≤ lo → U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    (sc.T)⁻¹ ≤ θ → θ ≤ 1 → (∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ q α) → (∀ α, zc ≤ Real.log (q' α)) → 1 ≤ Fintype.card σ →
    R + 2000 * Real.sqrt (Fintype.card σ * z) * Real.log S₁ ≤ S₁ →
    ∀ s : RationalBoxApproximation w sc h η P q D R o ε,
      ∃ s' : RationalBoxApproximation w sc h η (Sum.elim (scale_root_certificates_1 θ P) (scale_root_certificates θ P)) (Sum.elim q q')
          (D + 20 * S₁ ^ 6 * Real.log S) (R + 2000 * Real.sqrt (Fintype.card σ * z) * Real.log S₁)
          (o + 30 * hle_112) (ε + o₁ sc),
        s'.y = prime_power_residue_family_condition.invariant_siegel_sum θ q' s.y ∧ ∀ δ : ℝ, prime_power_residue_family_condition.siegel_scale_bounds sc (root_window_weight h η P) s.y lo U δ →
          prime_power_residue_family_condition.siegel_scale_bounds sc (root_window_weight h η (Sum.elim (scale_root_certificates_1 θ P) (scale_root_certificates θ P))) s'.y lo (U - 10 * Real.log sc.T)
            (δ + o₁ sc) := by
  refine ⟨0, ?_⟩
  intro w sc h η m k₀ k₁ lo U zc z σ _ _ P q _ D R o ε S S₁ hle_112 θ q' _ hT _ hS hP bounded_integral_weighted_coeff hz coordinate_height_bound_one hcz hr hR
    h_arg_8492 hD h_mem_2319 hle_130 _ h_loc_369 h_loc_11567 h_le_5931 hlo_172 h_ne_zero_473 hσ1 hRS s
  have adj_101 : 0 < sc.T := lt_of_lt_of_le (by positivity) hT.1
  have pol_110 : 1 ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have h_loc_3903 : 1 ≤ Real.log sc.T := by
    rw [Real.le_log_iff_exp_le adj_101]
    have := Real.exp_one_lt_d9
    have hlo_156 : (10 : ℝ) ≤ 10 ^ 5000 := le_self_pow₀ (by norm_num) (by norm_num)
    have h_le_6662 : (10 : ℝ) ≤ sc.T := hlo_156.trans hT.1
    linarith
  have hlo : lo + 30 * Real.log sc.T ≤ U := by have := hle_130; push_cast at this; linarith
  have h_lt_437 : (θ : ℝ) ≤ 1 := by exact_mod_cast h_le_5931
  have hcard : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) :=
    le_trans (le_mul_of_one_le_right (by positivity) coordinate_height_bound_one) hcz
  have tangent_size_one_of_height_axioms : ∀ α, (1 : ℝ) ≤ q α := fun α => by exact_mod_cast NeZero.one_le
  have h_loc_17531 : ∀ α, (1 : ℝ) ≤ q' α := fun α => by exact_mod_cast NeZero.one_le
  have h_loc_3603 : ∀ α, Real.log (q α) ≤ U + 30 * Real.log sc.T := fun α => by linarith [h_mem_2319 α]
  have h_loc_10235 : ∀ α, (q' α : ℝ) ≤ q α := fun α => by
    have h4 : 1 ≤ sc.T ^ 4 := one_le_pow₀ pol_110
    have := hlo_172 α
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
  have commute_adjoin_of_commute_pow : ∀ α, ∃ ζ : ResidueCellEstimate w sc (q α) ((scale_root_certificates_1 θ P α).concatenate_intervals h η), prime_power_residue_family_condition.ResidueMomentBounds ζ :=
    fun α => (hS _ (affine_relations_map (min_coefficient_condition θ) (hP α))).2 (q α) (bounded_integral_weighted_coeff α) (h_loc_3603 α)
  have hcc : ∀ α, ∃ ζ : ResidueCellEstimate w sc (q' α) ((scale_root_certificates θ P α).concatenate_intervals h η), prime_power_residue_family_condition.ResidueMomentBounds ζ :=
    fun α => (hS _ (affine_relations_map (admissible_truncated_sub θ) (hP α))).2 (q' α) (h_ne_zero_473 α) (h_le_4804 α)
  choose h_arg_13010 h_loc_3135 using commute_adjoin_of_commute_pow
  choose h_loc_17181 h_loc_18873 using hcc
  have h_loc_8523 : ∀ α, (scale_root_certificates_1 θ P α).concatenate_intervals h η = fun j μ => min ((P α).concatenate_intervals h η j μ) θ :=
    fun α => map_concatenate_intervals (f := fun x => min x θ) (by simp) (P α) h η
  have h_loc_12240 : ∀ α, (scale_root_certificates θ P α).concatenate_intervals h η = fun j μ => (P α).concatenate_intervals h η j μ - θ :=
    fun α => map_concatenate_intervals (f := fun x => x - θ) (by simp) (P α) h η
  let h_loc_18295 : ∀ s : σ ⊕ σ, ResidueCellEstimate w sc (Sum.elim q q' s) ((Sum.elim (scale_root_certificates_1 θ P) (scale_root_certificates θ P) s).concatenate_intervals h η) :=
    fun s => Sum.rec (motive := fun s =>
      ResidueCellEstimate w sc (Sum.elim q q' s) ((Sum.elim (scale_root_certificates_1 θ P) (scale_root_certificates θ P) s).concatenate_intervals h η)) h_arg_13010 h_loc_17181 s
  have h_loc_18158 : ∀ s, prime_power_residue_family_condition.ResidueMomentBounds (h_loc_18295 s) := fun s =>
    Sum.rec (motive := fun s => prime_power_residue_family_condition.ResidueMomentBounds (h_loc_18295 s)) h_loc_3135 h_loc_18873 s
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
    rw [h_arg_6167]
    have := log_rounded_exp_le (x := M α + 10 * Real.log sc.T + 1) (by linarith [first_period_eq α])
    linarith
  have h_loc_8283 : ∀ α, lo ≤ Real.log (ApproximateQuadraticForm α) := fun α => (h_le_8242 α).trans (h_le_5829 α)
  have h_le_947 : ∀ α, Real.log (ApproximateQuadraticForm α) ≤ U + 30 * Real.log sc.T := fun α => by
    linarith [h_le_8246 α, hMU α]
  have h_lt_1235 : ∀ α, lo ≤ Real.log (h_arg_1331 α) := fun α => by linarith [h_le_8242 α, h_le_3608 α]
  have h_loc_23761 : ∀ α, Real.log (h_arg_1331 α) ≤ U + 30 * Real.log sc.T := fun α => by
    linarith [h_le_7299 α, hMU α]
  have hlo_101 : prime_power_residue_family_condition.rational_ultrascale_residue_scale sc ≤ o₁ sc := by
    unfold prime_power_residue_family_condition.rational_ultrascale_residue_scale o₁ prime_power_residue_family_condition.neg_mul_error_bound; exact Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
  have ho₁ : 0 ≤ o₁ sc := by unfold o₁ prime_power_residue_family_condition.neg_mul_error_bound; positivity
  choose h_arg_8863 h_arg_10171 using fun α => selected_weight_index _ (admissible_truncated_sub θ) α (q α) (bounded_integral_weighted_coeff α) (h_loc_3603 α)
  choose h_arg_10522 h_arg_5955 using fun α => selected_weight_index _ half_mul_condition α (q α) (bounded_integral_weighted_coeff α) (h_loc_3603 α)
  choose h_arg_3883 h_arg_11413 using fun α =>
    selected_weight_index _ (weighted_add_bound (min_coefficient_condition θ)) α (q α) (bounded_integral_weighted_coeff α) (h_loc_3603 α)
  choose h_arg_11529 h_arg_12076 using fun α =>
    selected_weight_index _ (weighted_add_bound (admissible_truncated_sub θ)) α (q α) (bounded_integral_weighted_coeff α) (h_loc_3603 α)
  have hn2 := prime_power_residue_family_condition.ultrascale_profile_estimate_1 (q := q) (q' := q') (Q := ApproximateQuadraticForm) h_loc_11567 h_le_5931 hT hcard s.ζ
    (fun α => cast (congrArg (ResidueCellEstimate w sc (q α)) (h_loc_8523 α)) (h_arg_13010 α))
    (fun α => cast (congrArg (ResidueCellEstimate w sc (q' α)) (h_loc_12240 α)) (h_loc_17181 α)) h_arg_8863 s.good
    (fun α => residue_moment_bounds_cast (h_loc_8523 α) (h_arg_13010 α) (h_loc_3135 α)) (fun α => residue_moment_bounds_cast (h_loc_12240 α) (h_loc_17181 α) (h_loc_18873 α)) h_arg_10171
    h_arg_10522 h_arg_3883 h_arg_11529 h_arg_5955 h_arg_11413 h_arg_12076 hlo_172 hQ (fun α => (h_le_947 α).trans h_loc_369)
    (fun α => ⟨(hS _ (hP α)).1 (ApproximateQuadraticForm α) (h_loc_8283 α) (h_le_947 α),
      h_loc_6288 _ (min_coefficient_condition θ) α (ApproximateQuadraticForm α) (h_loc_8283 α) (h_le_947 α),
      h_loc_6288 _ (admissible_truncated_sub θ) α (ApproximateQuadraticForm α) (h_loc_8283 α) (h_le_947 α)⟩)
    (fun α => ⟨h_loc_6288 _ half_mul_condition α (ApproximateQuadraticForm α) (h_loc_8283 α) (h_le_947 α),
      h_loc_6288 _ (weighted_add_bound (min_coefficient_condition θ)) α (ApproximateQuadraticForm α) (h_loc_8283 α) (h_le_947 α),
      h_loc_6288 _ (weighted_add_bound (admissible_truncated_sub θ)) α (ApproximateQuadraticForm α) (h_loc_8283 α) (h_le_947 α)⟩)
    h_arg_1331 hQ₂ (fun α => (h_loc_23761 α).trans h_loc_369)
    (fun α => h_loc_6288 _ (min_coefficient_condition θ) α (h_arg_1331 α) (h_lt_1235 α) (h_loc_23761 α))
  rw [show (Inv_100.wei_100 fun α => (cast (congrArg (ResidueCellEstimate w sc (q α)) (h_loc_8523 α)) (h_arg_13010 α)).toInv_100) =
      Inv_100.wei_100 fun α => (h_arg_13010 α).toInv_100 from congrArg Inv_100.wei_100 (funext fun α => cast_pair_approximation_projection (h_loc_8523 α) (h_arg_13010 α)),
    show (Inv_100.wei_100 fun α => (cast (congrArg (ResidueCellEstimate w sc (q' α)) (h_loc_12240 α)) (h_loc_17181 α)).toInv_100) =
      Inv_100.wei_100 fun α => (h_loc_17181 α).toInv_100 from congrArg Inv_100.wei_100 (funext fun α => cast_pair_approximation_projection (h_loc_12240 α) (h_loc_17181 α))] at hn2
  have nor_101 : √(Fintype.card (σ ⊕ σ) : ℝ) = √2 * √(Fintype.card σ : ℝ) := by
    rw [Fintype.card_sum, Nat.cast_add, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]; congr 1; ring
  have h_le_7863 : (1 : ℝ) ≤ √2 := by
    rw [show (1 : ℝ) = √1 from Real.sqrt_one.symm]; exact Real.sqrt_le_sqrt (by norm_num)
  have h_loc_19040 : SquareCornerBounds (prime_power_residue_family_condition.invariant_siegel_sum θ q' s.y) (Inv_100.wei_100 fun s => (h_loc_18295 s).toInv_100)
      ((ε + o₁ sc) * √(Fintype.card (σ ⊕ σ) : ℝ)) := by
    intro X hX
    have heX : siegel_uniformization_1 fun o => (Equiv.sumPiEquivProdPi fun s => ZMod (Sum.elim q q' s)) (X o) :=
      uniformization_comp_1 (PrimeLocalAnalysis.uniform_fibers_of_equiv _) X hX
    have a1 := prime_power_residue_family_condition.SquareCornerBounds.square_corner_bounds_map_1 θ (q' := q') s.mab_100 _ heX
    have a2 := hn2 _ heX
    rw [← sum_modulus_coordinate_estimate (q := q) (q' := q') (fun s => (h_loc_18295 s).toInv_100) X hX]
    change dist ((prime_power_residue_family_condition.square_corner_bounds_map_1 θ q' s.y).Y _)
      ((Inv_100.box (Inv_100.wei_100 fun α => (h_arg_13010 α).toInv_100) (Inv_100.wei_100 fun α => (h_loc_17181 α).toInv_100)).Y _) ≤ _
    refine (dist_triangle _ ((prime_power_residue_family_condition.square_corner_bounds_map_1 θ q' (Inv_100.wei_100 fun α => (s.ζ α).toInv_100)).Y
      fun o => (Equiv.sumPiEquivProdPi fun s => ZMod (Sum.elim q q' s)) (X o)) _).trans ?_
    have h_lt_963 : 0 ≤ ε * √(Fintype.card σ : ℝ) := le_trans dist_nonneg a1
    have aev_102 := Real.sqrt_nonneg (Fintype.card σ : ℝ)
    rw [nor_101]
    nlinarith [mul_le_mul_of_nonneg_right hlo_101 aev_102, mul_nonneg (sub_nonneg.2 h_le_7863) h_lt_963,
      mul_nonneg (sub_nonneg.2 h_le_7863) (mul_nonneg ho₁ aev_102)]
  refine ⟨⟨h_loc_18295, h_loc_18158, prime_power_residue_family_condition.invariant_siegel_sum θ q' s.y, ?_, h_loc_19040⟩, rfl, ?_⟩
  · have : Nonempty σ := Fintype.card_pos_iff.1 hσ1
    exact ModularAverages.separated_scale_bound hr h_le_5931 coordinate_height_bound_one hz h_loc_10235 h_arg_8492 hRS hD s.rat
  · intro δ hA
    have hp : ∀ α m μ, root_window_weight h η P α m μ ≤ 1 := by
      intro α j μ; simp only [root_window_weight, RootEnumerationCertificate.concatenate_intervals]; split_ifs; exacts [(hP α).2.1 _ _, zero_le_one]
    have hA' := prime_power_residue_family_condition.ultrascale_weight_estimate hT hcard h_loc_369 h_le_5931 h_loc_11567 hp hlo_172 h_mem_2319 s.y
      (fun Q _ _ hl α => ⟨(hS _ (hP α)).1 (Q α) (hl α).1 (hl α).2,
        h_loc_6288 _ (min_coefficient_condition θ) α (Q α) (hl α).1 (hl α).2,
        h_loc_6288 _ (admissible_truncated_sub θ) α (Q α) (hl α).1 (hl α).2,
        h_loc_6288 _ half_mul_condition α (Q α) (hl α).1 (hl α).2,
        h_loc_6288 _ (weighted_add_bound (min_coefficient_condition θ)) α (Q α) (hl α).1 (hl α).2,
        h_loc_6288 _ (weighted_add_bound (admissible_truncated_sub θ)) α (Q α) (hl α).1 (hl α).2⟩)
      (fun α => selected_weight_index _ (admissible_truncated_sub θ) α (q' α) (h_ne_zero_473 α) (h_le_4804 α)) hA
    have heq : root_window_weight h η (Sum.elim (scale_root_certificates_1 θ P) (scale_root_certificates θ P)) =
        Sum.elim (fun α m μ => min (root_window_weight h η P α m μ) θ) fun α m μ => root_window_weight h η P α m μ - θ := by
      funext x
      cases x with
      | inl α => exact h_loc_8523 α
      | inr α => exact h_loc_12240 α
    have h_le_1883 : prime_power_residue_family_condition.neg_mul_error_bound sc 4 ≤ o₁ sc := by
      unfold o₁ prime_power_residue_family_condition.neg_mul_error_bound; exact Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
    rw [heq]
    intro Q _ hQ' hl J
    exact FiniteIndexData.family_le_mono (hA' Q hQ' hl J)
      (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))

end ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility
