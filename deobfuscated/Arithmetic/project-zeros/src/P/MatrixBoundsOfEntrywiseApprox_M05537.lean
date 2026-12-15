module

public import P.ExistsIterateCloseToConstant_M31248

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.PrimeIntegration_1
open MetricCone Had_100 EquivariantVectorCovectorFamily
section h_arg_6233
variable {p : ℕ} [Fact p.Prime]
theorem integral_kernel_bounds {t μ : ℝ} (ht : 0 < t) (hμ : 0 < μ) :
    t ≤ galois_weight_type.integral_kernel_3 p t μ ∧ galois_weight_type.integral_kernel_3 p t μ < p * t := by
  have hq : (1 : ℝ) < p := Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt
  have e := Real.rpow_logb (by linarith) hq.ne' (div_pos ht hμ)
  have h₁ := Real.rpow_le_rpow_of_exponent_le hq.le (Int.le_ceil (Real.logb p (t / μ)))
  have h₂ := Real.rpow_lt_rpow_of_exponent_lt hq (Int.ceil_lt_add_one (Real.logb p (t / μ)))
  rw [Real.rpow_intCast, e] at h₁
  rw [Real.rpow_intCast, Real.rpow_add_one (by linarith), e] at h₂
  simp only [galois_weight_type.integral_kernel_3, ht.ne', ↓reduceIte]
  have h₃ : μ * ((t / μ) * p) = p * t := by field_simp
  exact ⟨(div_le_iff₀' hμ).1 h₁, by nlinarith⟩
theorem galois_weight_estimate_1 (γ : galois_weight_type (p := p)) {μ : ℝ} (hμ : μ ∈ Ico (1 : ℝ) p) :
    (γ.bounded_sum_nat_ceil.1 μ : ℝ) = galois_weight_type.integral_kernel_3 p (γ.1 μ) μ := by
  refine Real.coe_toNNReal _ ?_
  unfold galois_weight_type.integral_kernel_3; split_ifs
  exacts [le_rfl, mul_nonneg (by linarith [hμ.1]) (zpow_nonneg (Nat.cast_nonneg _) _)]
theorem galois_weight_measure_identity_1 (γ : galois_weight_type (p := p)) : galois_weight_integral γ.bounded_sum_nat_ceil := fun μ hμ => by
  have h := galois_weight_estimate_1 γ hμ
  unfold galois_weight_type.integral_kernel_3 at h; split_ifs at h
  exacts [.inl (by exact_mod_cast h), .inr ⟨_, h⟩]
theorem fundamental_interval_action (γ : galois_weight_type (p := p)) (μ : ℝ) (hμ : μ ∈ Ico (1 : ℝ) p) :
    γ.bounded_sum_nat_ceil.1 μ ≤ (γ.smul p).1 μ ∧ (γ.smul p).1 μ ≤ p * γ.bounded_sum_nat_ceil.1 μ := by
  rw [← NNReal.coe_le_coe, ← NNReal.coe_le_coe, smul_period_apply, NNReal.coe_mul, NNReal.coe_mul,
    galois_weight_estimate_1 γ hμ, NNReal.coe_natCast]
  rcases (γ.1 μ).coe_nonneg.eq_or_lt with h0 | h0
  · simp [← h0, galois_weight_type.integral_kernel_3]
  · have h := integral_kernel_bounds (p := p) h0 (one_pos.trans_le hμ.1)
    exact ⟨by linarith, mul_le_mul_of_nonneg_left h.1 (Nat.cast_nonneg p)⟩
end h_arg_6233
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M : Fin_101.{0} K} {a : AdmissibleSubobjectAction (residue_linear_subgroup p) M} {X : EquivariantVectorCovectorFamily a} {B : FundamentalIntervalMeasure X}
theorem almost_everywhere_weight_of_scale {l : ℝ≥0} (hl : measure_scale_condition p B.m l) : ∀ᵐ μ ∂B.m,
    (galois_weight_type.const (p := p) l).bounded_sum_nat_ceil.1 μ < ((galois_weight_type.const (p := p) l).smul p).1 μ ∧
      ((galois_weight_type.const (p := p) l).smul p).1 μ < p * (galois_weight_type.const (p := p) l).bounded_sum_nat_ceil.1 μ := by
  filter_upwards [ae_mem_fundamental_interval_1 B, measure_eq_zero_iff_ae_notMem.1 hl.2] with μ hμ eva_108
  have h := integral_kernel_bounds (p := p) (NNReal.coe_pos.2 hl.1) (one_pos.trans_le hμ.1)
  have hne' : galois_weight_type.integral_kernel_3 p l μ ≠ l := eva_108
  rw [← NNReal.coe_lt_coe, ← NNReal.coe_lt_coe, smul_period_apply, NNReal.coe_mul, NNReal.coe_mul,
    galois_weight_estimate_1 _ hμ, NNReal.coe_natCast]
  exact ⟨h.2, mul_lt_mul_of_pos_left (h.1.lt_of_ne hne'.symm)
    (Nat.cast_pos.2 (Fact.out : p.Prime).pos)⟩
def theta_bound_of_reduced_periods (a : AdmissibleSubobjectAction (residue_linear_subgroup p) M) (z₀ : M.F) (s : OnePoint (ZMod p)) : M.F := a.adjoint_sub_eq_smul_imaginary_unit (residue_line s) z₀
variable {z₀ : M.F}
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem projective_pairing_eq_base_pairing (W : EquivariantVectorCovectorFamily a) (s) : matrix_family_bilinear_form (theta_bound_of_reduced_periods a z₀ s) (W.F (projective_line_vector_1 s)) = matrix_family_bilinear_form z₀ (W.f 0) ∧
    matrix_family_bilinear_form (theta_bound_of_reduced_periods a z₀ s) (W.F (exists_coprime_singular_locus_bound s)) = matrix_family_bilinear_form z₀ (W.f 1) ∧
      matrix_family_bilinear_form (theta_bound_of_reduced_periods a z₀ s) (W.H (projective_functional s)) = matrix_family_bilinear_form z₀ (W.h 1) := by
  have hF : ∀ i, W.F ((residue_line s).1 (e p i)) = a.adjoint_sub_eq_smul_imaginary_unit (residue_line s) (W.f i) := fun i =>
    (W.equivariant_on_nonzero _ _ (exponent_ne_zero_1 i)).symm
  have hH : W.H (projective_functional s) = a.adjoint_sub_eq_smul_imaginary_unit (residue_line s) (W.h 1) := by
    rw [W.dual_equivariant _ _ (coordinate_functional_condition 1), ← chart_coordinate_eq s]
  simp only [theta_bound_of_reduced_periods, ← projective_lift_initial_coordinate s, ← chart_basis_image s, hF, hH, AdmissibleSubobjectAction.adjoint_sub_eq_smul_imaginary_unit, map_preserves_bilinear_form_1, and_self]
def SupportedRationalLift (B : FundamentalIntervalMeasure X) (z₀ : M.F) : Prop :=
  ∀ δ, matrix_family_bilinear_form z₀ ((B.frame_vanishing_and_independence δ).f 1) = 0 ∧ matrix_family_bilinear_form z₀ ((B.frame_vanishing_and_independence δ).h 1) = 0
theorem SupportedRationalLift.filtration_pair_component (h : SupportedRationalLift B z₀) : AdmissibleSequenceBounds B (theta_bound_of_reduced_periods a z₀) := fun δ s =>
  ⟨(projective_pairing_eq_base_pairing _ s).2.1.trans (h δ).1, (projective_pairing_eq_base_pairing _ s).2.2.trans (h δ).2⟩
theorem SupportedRationalLift.frame_pairing_identity (h : SupportedRationalLift B z₀) (c ψ) : ideal_variable_locus (theta_bound_of_reduced_periods a z₀) c (RationalShadowApproximation.init (compatible_pair_of_measure_relation B)) ψ =
    (p + 1) * (matrix_family_bilinear_form z₀ ((B.frame_vanishing_and_independence ψ).f 0) - has_line_deriv_at_pairing (B.frame_vanishing_and_independence ψ) (B.frame_vanishing_and_independence c)) := by
  have hs : ∀ s, matrix_family_bilinear_form ((RationalShadowApproximation.init (compatible_pair_of_measure_relation B)).d.adjoint_sub_eq_smul_imaginary_unit (theta_bound_of_reduced_periods a z₀ s))
      ((RationalShadowApproximation.init (compatible_pair_of_measure_relation B)).d.adjoint_sub_eq_smul_imaginary_unit (B.frame_vanishing_and_independence ψ).V) = matrix_family_bilinear_form z₀ ((B.frame_vanishing_and_independence ψ).f 0) := fun s =>
    (h.filtration_pair_component.shadow_frame_of_admissible_sequence _ ψ s).trans (projective_pairing_eq_base_pairing _ s).1
  rw [ideal_variable_locus, weighted_residue_transform, Finset.sum_congr rfl fun s _ => hs s, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, card_one_point_triple, mul_sub]
theorem frame_quadratic_identity (c) : linear_independence_field_intersection B (theta_bound_of_reduced_periods a z₀) c =
    ((p + 1) ^ 2 * isi_100 z₀ ^ 2 - projective_family_weight_2 (theta_bound_of_reduced_periods a z₀) ^ 2) / 2 - p * isi_100 ((B.frame_vanishing_and_independence c).f 0) ^ 2 := by
  rw [linear_independence_field_intersection, Finset.sum_congr rfl fun s _ => by rw [theta_bound_of_reduced_periods, AdmissibleSubobjectAction.adjoint_sub_eq_smul_imaginary_unit, map_preserves_integral_test], Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, card_one_point_triple]
  ring
variable [IsAlgClosed K] (hM : M.paired_integrals_eq_diagonal = 1) (h : SupportedRationalLift B z₀)
include hM h
theorem SupportedRationalLift.galois_frame_estimate (γ : galois_weight_type (p := p)) : p * ((p + 1) * (matrix_family_bilinear_form z₀ ((B.frame_vanishing_and_independence γ).f 0) -
    has_line_deriv_at_pairing (B.frame_vanishing_and_independence γ) (B.frame_vanishing_and_independence γ.bounded_sum_nat_ceil))) ≤ linear_independence_field_intersection B (theta_bound_of_reduced_periods a z₀) γ.bounded_sum_nat_ceil := by
  have hb := galois_weight_integral_1 hM h.filtration_pair_component (galois_weight_measure_identity_1 γ) (ψ := γ.smul p) (fun μ hμ => fundamental_interval_action γ μ hμ)
    (RationalShadowApproximation.init (compatible_pair_of_measure_relation B))
  rwa [ideal_locus_smul, h.frame_pairing_identity, NNReal.coe_natCast] at hb
variable {l : ℝ≥0} (hl : measure_scale_condition p B.m l) {E : ℝ}
  (hE : E ≤ matrix_family_bilinear_form z₀ ((B.frame_vanishing_and_independence (.const l)).f 0) - has_line_deriv_at_pairing (B.frame_vanishing_and_independence (.const l)) (B.frame_vanishing_and_independence (galois_weight_type.const l).bounded_sum_nat_ceil))
  (hcap : linear_independence_field_intersection B (theta_bound_of_reduced_periods a z₀) (galois_weight_type.const l).bounded_sum_nat_ceil ≤ p * ((p + 1) * E))
include hl hE hcap
omit hE in
private theorem SupportedRationalLift.mab_100 {η : ℝ} (hη : 0 < η) : ∃ ε : ℝ, 0 < ε ∧ ε < p * l ∧ ∀ ψ : galois_weight_type (p := p),
    (∀ μ ∈ Ico (1 : ℝ) p, |(ψ.1 μ : ℝ) - p * l| ≤ ε) → derivation_scalar_integrality B (theta_bound_of_reduced_periods a z₀) (galois_weight_type.const l).bounded_sum_nat_ceil ψ
      (p * ((p + 1) * E) + η * ε) := by
  have exi_115 := galois_weight_measure_estimate hM h.filtration_pair_component (galois_weight_measure_identity_1 _) (h_loc_16503 := (galois_weight_type.const l).smul p)
    (fun μ hμ => fundamental_interval_action _ μ hμ) (almost_everywhere_weight_of_scale hl) hη
  obtain ⟨ε, hε, hε₀⟩ := (exi_115.and (Ioo_mem_nhdsGT (show (0 : ℝ) < p * l by
    have := (Fact.out : p.Prime).pos; have := hl.1; positivity))).exists
  exact ⟨ε, hε₀.1, hε₀.2, fun ψ hψ σ => ((hε ψ fun μ hμ => by
    rw [smul_period_apply, NNReal.coe_mul, NNReal.coe_natCast]; exact hψ μ hμ) σ).trans (by linarith)⟩
private theorem SupportedRationalLift.integral_frame_root_estimate : E = 0 := by
  by_contra h_loc_1940
  have hlo_200 : (0 : ℝ) < l := hl.1
  have hA : 0 < (p + 1) * |E| := by have := abs_pos.2 h_loc_1940; positivity
  obtain ⟨ε, hε, hεp, hb⟩ := h.mab_100 hM hl hcap (η := (p + 1) * |E| / (2 * l)) (by positivity)
  set τ : ℝ≥0 := ⟨ε / l, by positivity⟩
  have hτ : (τ : ℝ) * l = ε := div_mul_cancel₀ _ hlo_200.ne'
  have h_loc_13876 : τ ≤ p := by
    rw [← NNReal.coe_le_coe, NNReal.coe_natCast]; exact (div_le_iff₀ hlo_200).2 hεp.le
  have key : ∀ s : ℝ≥0, |(s : ℝ) - p| ≤ τ →
      s * ((p + 1) * E) ≤ p * ((p + 1) * E) + (p + 1) * |E| * τ / 2 :=
    fun s hs => by
    have h₁ := hb ((galois_weight_type.const l).smul s) (fun μ _ => by
      simp only [smul_period_apply, NNReal.coe_mul]
      change |(s : ℝ) * l - p * l| ≤ ε
      rw [← hτ, show (s : ℝ) * l - p * l = (s - p) * l by ring, abs_mul, abs_of_pos hlo_200]
      exact mul_le_mul_of_nonneg_right hs hlo_200.le) (RationalShadowApproximation.init (compatible_pair_of_measure_relation B))
    rw [ideal_locus_smul, h.frame_pairing_identity, ← hτ] at h₁
    have e : (p + 1) * |E| / (2 * l) * (τ * l) = (p + 1) * |E| * τ / 2 := by field_simp
    nlinarith [mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hE (by positivity : (0 : ℝ) ≤ p + 1))
      s.coe_nonneg]
  have h₁ := key (p + τ) (by simp)
  have h₂ := key (p - τ) (by rw [NNReal.coe_sub h_loc_13876]; simp)
  rw [NNReal.coe_sub h_loc_13876] at h₂
  push_cast at h₁ h₂
  have h₃ := mul_pos hA (show (0 : ℝ) < τ from div_pos hε hlo_200)
  rcases abs_cases E with ⟨hle_121, -⟩ | ⟨hle_121, -⟩ <;> rw [hle_121] at h₁ h₂ h₃ <;> nlinarith
theorem SupportedRationalLift.nonpos_of_zero_fraction_bound : E ≤ 0 := (h.integral_frame_root_estimate hM hl hE hcap).le
theorem SupportedRationalLift.initial_frame_bound :
    0 ≤ ideal_variable_locus (theta_bound_of_reduced_periods a z₀) (galois_weight_type.const l).bounded_sum_nat_ceil (RationalShadowApproximation.init (compatible_pair_of_measure_relation B)) (galois_weight_type.const l).bounded_sum_nat_ceil := by
  set c := (galois_weight_type.const (p := p) l).bounded_sum_nat_ceil
  set N := ideal_variable_locus (theta_bound_of_reduced_periods a z₀) c (RationalShadowApproximation.init (compatible_pair_of_measure_relation B)) c
  by_contra! hN
  have mat_106 : (0 : ℝ) < p * l := by have := (Fact.out : p.Prime).pos; have := hl.1; positivity
  obtain ⟨ε, hε, hεp, hb⟩ := h.mab_100 hM hl hcap (η := -N / (2 * (p * l)))
    (by have := neg_pos.2 hN; positivity)
  set τ : ℝ≥0 := ⟨ε / (p * l), by positivity⟩
  have hτ : (τ : ℝ) * (p * l) = ε := div_mul_cancel₀ _ mat_106.ne'
  have hcle : ∀ μ ∈ Ico (1 : ℝ) p, (c.1 μ : ℝ) ≤ p * l := fun μ hμ => by
    have h₁ := NNReal.coe_le_coe.2 (fundamental_interval_action (galois_weight_type.const l) μ hμ).1
    rwa [smul_period_apply, NNReal.coe_mul, NNReal.coe_natCast] at h₁
  have hle : ∀ μ ∈ Ico (1 : ℝ) p, (c.smul τ).1 μ ≤ ((galois_weight_type.const (p := p) l).smul p).1 μ :=
    fun μ hμ => by
    have h₁ : (τ : ℝ) * c.1 μ ≤ p * l := by
      nlinarith [mul_le_mul_of_nonneg_left (hcle μ hμ) τ.coe_nonneg]
    rwa [← NNReal.coe_le_coe, smul_period_apply, smul_period_apply, NNReal.coe_mul, NNReal.coe_mul,
      NNReal.coe_natCast]
  have hs := scalar_retraction_family_of_add_on_ico B (h_loc_16503 := ((galois_weight_type.const l).smul p).galois_weight_pairing (c.smul τ)) (ψ₁ := c.smul τ)
    (ψ := (galois_weight_type.const l).smul p) fun μ hμ => (tsub_add_cancel_of_le (hle μ hμ)).symm
  have h₁ := (hb (((galois_weight_type.const l).smul p).galois_weight_pairing (c.smul τ)) fun μ hμ => by
    rw [galois_pair_estimate, NNReal.coe_sub (hle μ hμ), smul_period_apply, smul_period_apply, NNReal.coe_mul,
      NNReal.coe_mul, NNReal.coe_natCast]
    change |(p : ℝ) * l - τ * c.1 μ - p * l| ≤ ε
    rw [sub_sub_cancel_left, abs_neg, abs_of_nonneg (by positivity), ← hτ]
    exact mul_le_mul_of_nonneg_left (hcle μ hμ) τ.coe_nonneg).lintegral_le_of_exceptional_set hs
    (RationalShadowApproximation.init (compatible_pair_of_measure_relation B))
  rw [ideal_locus_smul, ideal_locus_smul, h.frame_pairing_identity c (galois_weight_type.const l), NNReal.coe_natCast, ← hτ] at h₁
  change _ ≤ _ + _ + τ * N at h₁
  have e : -N / (2 * (p * l)) * (τ * (p * l)) = -N * τ / 2 := by
    rw [div_mul_eq_mul_div, show -N * (τ * (p * l)) = -N * τ * (p * l) by ring,
      mul_div_mul_right _ _ mat_106.ne']
  nlinarith [mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hE (by positivity : (0 : ℝ) ≤ p + 1))
    (Nat.cast_nonneg (α := ℝ) p), mul_pos (neg_pos.2 hN) (show (0 : ℝ) < τ from div_pos hε mat_106)]
theorem SupportedRationalLift.frame_square_le_and_error_zero : isi_100 ((B.frame_vanishing_and_independence (galois_weight_type.const l).bounded_sum_nat_ceil).f 0) ^ 2 ≤
    matrix_family_bilinear_form z₀ ((B.frame_vanishing_and_independence (galois_weight_type.const l).bounded_sum_nat_ceil).f 0) ∧ E = 0 := by
  have hN := h.initial_frame_bound hM hl hE hcap
  rw [h.frame_pairing_identity, has_line_deriv_at_pairing, pairing_self_eq_norm_sq] at hN
  exact ⟨by nlinarith [show (0 : ℝ) < p + 1 by positivity], h.integral_frame_root_estimate hM hl hE hcap⟩
end Ari_102.PrimeLocalAnalysis.PrimeIntegration_1
