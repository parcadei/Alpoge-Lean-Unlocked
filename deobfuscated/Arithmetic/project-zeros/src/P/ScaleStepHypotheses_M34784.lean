module

public import P.UltrascaleParameterBounds_M71440
public import P.CoordinatesOfWeightOperator_M75473
public import P.MultiModulusScaleEstimate_M45647
public import P.UltrascalePowerBoundsMono_M20950

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1.specialization_growth_condition_1

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility

structure ScaleStepHypotheses (ce c C₀ : ℕ) (B x h_arg_11094 Θ : ℝ) (sc : RationalUltrascale) (h η : ℝ) (M : ℕ) : Prop where
  exists_normal_closure_valuations : FiniteEntropy_1.UltrascalePowerBounds ce c B x sc h
  step : matrix_family_prime_weight_condition.UltrascaleParameterBounds c Θ sc h η M
  hundred_le : 100 ≤ h_arg_11094
  theta_lower_bound : h_arg_11094 ≤ Θ
  inv_sq_pos : 0 < η
  scale_eq_4 : η ≤ h_arg_11094 ^ (-(C₀ : ℝ))
  log_growth_bound_1 : sc.n * Real.log sc.Y ≤ h_arg_11094
  hT : Real.log (h * sc.T) ≤ h_arg_11094
  mul_log_height_le_dim : c * Real.log (h * sc.T) ≤ sc.n

theorem ScaleStepHypotheses.mono {ce c c' C₀ C₀' : ℕ} {B x h_arg_11094 Θ : ℝ} {sc : RationalUltrascale} {h η : ℝ} {M M' : ℕ} (hx : 1 ≤ x)
    (hc : c' ≤ c) (hC : C₀' ≤ C₀) (hM : M' ≤ M) (s : ScaleStepHypotheses ce c C₀ B x h_arg_11094 Θ sc h η M) :
    ScaleStepHypotheses ce c' C₀' B x h_arg_11094 Θ sc h η M' := by
  have hT : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.hundred_le_thirtieth_power
  have hh : (1 : ℝ) ≤ h := (one_le_pow₀ hT).trans s.exists_normal_closure_valuations.scale_pow_le_2
  have h_loc_16353 : 0 ≤ Real.log (h * sc.T) := Real.log_nonneg (by nlinarith)
  have hΘ : (1 : ℝ) ≤ Θ := le_trans (by norm_num) s.step.ge
  have h_mem_2028 : (1 : ℝ) ≤ h_arg_11094 := le_trans (by norm_num) s.hundred_le
  refine ⟨LatticeSpanningWitness.ultrascale_power_bounds_mono_1 hx hc s.exists_normal_closure_valuations, { s.step with
      pow_le := (pow_le_pow_right₀ hΘ hc).trans s.step.pow_le
      names := (Nat.cast_le.mpr hM).trans s.step.names }, s.hundred_le, s.theta_lower_bound, s.inv_sq_pos, ?_, s.log_growth_bound_1, s.hT, ?_⟩
  · refine s.scale_eq_4.trans (Real.rpow_le_rpow_of_exponent_le h_mem_2028 ?_)
    have : (C₀' : ℝ) ≤ C₀ := Nat.cast_le.mpr hC
    linarith
  · have : (c' : ℝ) ≤ c := Nat.cast_le.mpr hc
    nlinarith [s.mul_log_height_le_dim]

theorem ScaleStepHypotheses.pow {ce c C₀ j : ℕ} {B x h_arg_11094 Θ : ℝ} {sc : RationalUltrascale} {h η : ℝ} {M M' : ℕ} (hx : 1 ≤ x) (hj : 1 ≤ j)
    (hM : (M' : ℝ) ≤ Θ ^ j) (s : ScaleStepHypotheses ce (c * j) C₀ B x h_arg_11094 Θ sc h η M) :
    ScaleStepHypotheses ce c C₀ B x h_arg_11094 (Θ ^ j) sc h η M' := by
  have hT : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.hundred_le_thirtieth_power
  have hh : (1 : ℝ) ≤ h := (one_le_pow₀ hT).trans s.exists_normal_closure_valuations.scale_pow_le_2
  have h_loc_16353 : 0 ≤ Real.log (h * sc.T) := Real.log_nonneg (by nlinarith)
  have hΘ : (1 : ℝ) ≤ Θ := le_trans (by norm_num) s.step.ge
  have h_le_1970 : Θ ≤ Θ ^ j := le_self_pow₀ hΘ (by omega)
  have hcj : c ≤ c * j := Nat.le_mul_of_pos_right c hj
  refine ⟨LatticeSpanningWitness.ultrascale_power_bounds_mono_1 hx hcj s.exists_normal_closure_valuations, { s.step with
      ge := s.step.ge.trans h_le_1970
      pow_le := by rw [← pow_mul, mul_comm]; exact s.step.pow_le
      names := hM
      eta := s.step.eta.trans h_le_1970
      log_growth_bound_1 := s.step.log_growth_bound_1.trans h_le_1970
      hT := s.step.hT.trans h_le_1970 }, s.hundred_le, s.theta_lower_bound.trans h_le_1970, s.inv_sq_pos, s.scale_eq_4, s.log_growth_bound_1, s.hT, ?_⟩
  have : (c : ℝ) ≤ ((c * j : ℕ) : ℝ) := Nat.cast_le.mpr hcj
  nlinarith [s.mul_log_height_le_dim]

structure UltrafilterBoxFamily (w : com_125.FlatUltrafilterModel) (sc : RationalUltrascale) (h η β : ℝ) (r : ℕ) (Φ : Type) [Fintype Φ] [DecidableEq Φ]
    (h_loc_23096 : Φ × Fin (r + 1) → RootEnumerationCertificate) (k₀ : ℤ) (e e₂ : ℕ) (D R o S Λ em lo U δ δ₁ : ℝ) where
  u : Inv_100 w (Box fun _ : AdmissibleScale Φ β r => 2 ^ e)
  rat : cartier_image_condition u R D o
  mod : dist_le_of_observable_family_close u S Λ em
  abv : prime_power_residue_family_condition.siegel_scale_bounds sc (fun x : AdmissibleScale Φ β r => (root_certificate_at_admissible_scale (β := β) h η h_loc_23096 x).concatenate_intervals h η) u lo U δ
  upper : ∀ ζ : ∀ x : AdmissibleScale Φ β r, ResidueCellEstimate w sc (2 ^ e₂) ((root_enumeration_of_admissible_scale (β := β) h η k₀ x).concatenate_intervals h η), (∀ x, prime_power_residue_family_condition.ResidueMomentBounds (ζ x)) →
    Le combine_residue_families_1 u (Inv_100.wei_100 fun x => (ζ x).toInv_100) (δ₁ * Real.sqrt (Fintype.card (AdmissibleScale Φ β r)))

structure RootBoxApproximation (w : com_125.FlatUltrafilterModel) (sc : RationalUltrascale) (h η : ℝ) (σ : Type) [Fintype σ] [DecidableEq σ] (θ : ℝ≥0)
    (K P : σ → RootEnumerationCertificate) (e ex e₃ : ℕ) (D R o ε S Λ em lo U δ δ₁ : ℝ) where
  st : RationalBoxApproximation w sc h η (Sum.elim (scale_root_certificates_1 θ K) P) (Sum.elim (fun _ : σ => 2 ^ e) (fun _ : σ => 2 ^ ex)) D R o ε
  mod : dist_le_of_observable_family_close st.y S Λ em
  local_derivation_defect_le : ∀ (PolynomialSubstitution_20 : σ → ℕ) [∀ i, NeZero (PolynomialSubstitution_20 i)], (∀ i, ((2 ^ ex : ℕ) : ℝ) * sc.T ^ 10 ≤ PolynomialSubstitution_20 i) →
    (∀ i, lo ≤ Real.log (PolynomialSubstitution_20 i) ∧ Real.log (PolynomialSubstitution_20 i) ≤ U) → ∀ J : ∀ i, w.InvariantPairApproximation sc (PolynomialSubstitution_20 i) (root_window_weight h η P i),
      Le combine_split_residues (Inv_100.wei_100 fun i => (J i).toEquivariantApproximation.toInv_100) st.y (δ * Real.sqrt (Fintype.card σ))
  upper : ∀ h_arg_11155 : ∀ i, ResidueCellEstimate w sc (2 ^ e₃) (root_window_weight h η P i), (∀ i, prime_power_residue_family_condition.ResidueMomentBounds (h_arg_11155 i)) →
    Le translate_right_residues st.y (Inv_100.wei_100 fun i => (h_arg_11155 i).toInv_100) (δ₁ * Real.sqrt (Fintype.card σ))

end ExtendedRiemannHypothesis_1.CutOutInWeight_1.specialization_growth_condition_1
