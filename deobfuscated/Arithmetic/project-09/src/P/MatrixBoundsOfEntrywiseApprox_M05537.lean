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
theorem integral_kernel_bounds {t μ : ℝ} (ht : 0 < t) (hμ : 0 < μ) : t ≤ galois_weight_type.integral_kernel_3 p t μ ∧ galois_weight_type.integral_kernel_3 p t μ < p * t := by
  have hp : (1 : ℝ) < p := Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt
  have hx : 0 < t / μ := div_pos ht hμ
  have e : (p : ℝ) ^ Real.logb p (t / μ) = t / μ := Real.rpow_logb (by linarith) hp.ne' hx
  have h₁ := Real.rpow_le_rpow_of_exponent_le hp.le (Int.le_ceil (Real.logb p (t / μ)))
  have h₂ := Real.rpow_lt_rpow_of_exponent_lt hp (Int.ceil_lt_add_one (Real.logb p (t / μ)))
  rw [Real.rpow_add_one (by linarith), e, Real.rpow_intCast, div_mul_eq_mul_div, lt_div_iff₀ hμ] at h₂
  rw [e, Real.rpow_intCast, div_le_iff₀ hμ] at h₁
  rw [galois_weight_type.integral_kernel_3, ite_eq_right ht.ne']
  constructor <;> linarith
theorem galois_weight_estimate_1 (γ : galois_weight_type (p := p)) {μ : ℝ} (hμ : μ ∈ Ico (1 : ℝ) p) :
    (γ.bounded_sum_nat_ceil.1 μ : ℝ) = galois_weight_type.integral_kernel_3 p (γ.1 μ) μ := by
  refine Real.coe_toNNReal _ ?_
  have : 0 ≤ μ := zero_le_one.trans hμ.1
  rw [galois_weight_type.integral_kernel_3]
  split_ifs <;> positivity
theorem galois_weight_measure_identity_1 (γ : galois_weight_type (p := p)) : galois_weight_integral γ.bounded_sum_nat_ceil := fun μ hμ => by
  have h := galois_weight_estimate_1 γ hμ
  rw [galois_weight_type.integral_kernel_3] at h
  split_ifs at h
  exacts [.inl (NNReal.coe_eq_zero.1 h), .inr ⟨_, h⟩]
theorem fundamental_interval_action (γ : galois_weight_type (p := p)) (μ : ℝ) (hμ : μ ∈ Ico (1 : ℝ) p) :
    γ.bounded_sum_nat_ceil.1 μ ≤ (γ.smul p).1 μ ∧ (γ.smul p).1 μ ≤ p * γ.bounded_sum_nat_ceil.1 μ := by
  rw [smul_period_apply]
  rcases eq_or_ne (γ.1 μ) 0 with h | h
  · have h₀ : γ.bounded_sum_nat_ceil.1 μ = 0 := NNReal.coe_eq_zero.1 (by rw [galois_weight_estimate_1 γ hμ, h, galois_weight_type.integral_kernel_3]; simp)
    simp [h, h₀]
  · have h₁ := integral_kernel_bounds (p := p) (NNReal.coe_pos.2 (pos_iff_ne_zero.2 h)) (one_pos.trans_le hμ.1)
    rw [← galois_weight_estimate_1 γ hμ] at h₁
    exact ⟨by exact_mod_cast h₁.2.le, mul_le_mul_right (NNReal.coe_le_coe.1 h₁.1) _⟩
end h_arg_6233

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M : Fin_101.{0} K} {a : AdmissibleSubobjectAction (residue_linear_subgroup p) M} {X : EquivariantVectorCovectorFamily a} {B : FundamentalIntervalMeasure X}
theorem almost_everywhere_weight_of_scale {l : ℝ≥0} (hl : measure_scale_condition p B.m l) : ∀ᵐ μ ∂B.m,
    (galois_weight_type.const (p := p) l).bounded_sum_nat_ceil.1 μ < ((galois_weight_type.const (p := p) l).smul p).1 μ ∧
      ((galois_weight_type.const (p := p) l).smul p).1 μ < p * (galois_weight_type.const (p := p) l).bounded_sum_nat_ceil.1 μ := by
  have hp : (0 : ℝ≥0) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  filter_upwards [ae_mem_fundamental_interval_1 B, measure_eq_zero_iff_ae_notMem.1 hl.2] with μ hμ eva_108
  have h₁ := integral_kernel_bounds (p := p) (NNReal.coe_pos.2 hl.1) (one_pos.trans_le hμ.1)
  have h₂ := galois_weight_estimate_1 (galois_weight_type.const (p := p) l) hμ
  change _ = galois_weight_type.integral_kernel_3 p l μ at h₂
  have h₃ : (l : ℝ) < (galois_weight_type.const (p := p) l).bounded_sum_nat_ceil.1 μ := h₂ ▸ lt_of_le_of_ne h₁.1 (Ne.symm eva_108)
  rw [← h₂] at h₁
  change _ < p * l ∧ p * l < _
  exact ⟨by exact_mod_cast h₁.2, mul_lt_mul_of_pos_left (NNReal.coe_lt_coe.1 h₃) hp⟩

def theta_bound_of_reduced_periods (a : AdmissibleSubobjectAction (residue_linear_subgroup p) M) (z₀ : M.F) (s : OnePoint (ZMod p)) : M.F := a.adjoint_sub_eq_smul_imaginary_unit (residue_line s) z₀
variable {z₀ : M.F}
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem projective_pairing_eq_base_pairing (W : EquivariantVectorCovectorFamily a) (s) : matrix_family_bilinear_form (theta_bound_of_reduced_periods a z₀ s) (W.F (projective_line_vector_1 s)) = matrix_family_bilinear_form z₀ (W.f 0) ∧
    matrix_family_bilinear_form (theta_bound_of_reduced_periods a z₀ s) (W.F (exists_coprime_singular_locus_bound s)) = matrix_family_bilinear_form z₀ (W.f 1) ∧ matrix_family_bilinear_form (theta_bound_of_reduced_periods a z₀ s) (W.H (projective_functional s)) = matrix_family_bilinear_form z₀ (W.h 1) := by
  rw [← projective_lift_initial_coordinate, ← chart_basis_image, ← chart_coordinate_eq, ← W.equivariant_on_nonzero _ _ (exponent_ne_zero_1 0), ← W.equivariant_on_nonzero _ _ (exponent_ne_zero_1 1),
    ← W.dual_equivariant _ _ (coordinate_functional_condition 1)]
  exact ⟨map_preserves_bilinear_form_1 _ _ _ _, map_preserves_bilinear_form_1 _ _ _ _, map_preserves_bilinear_form_1 _ _ _ _⟩
def SupportedRationalLift (B : FundamentalIntervalMeasure X) (z₀ : M.F) : Prop := ∀ δ, matrix_family_bilinear_form z₀ ((B.frame_vanishing_and_independence δ).f 1) = 0 ∧ matrix_family_bilinear_form z₀ ((B.frame_vanishing_and_independence δ).h 1) = 0
theorem SupportedRationalLift.filtration_pair_component (h : SupportedRationalLift B z₀) : AdmissibleSequenceBounds B (theta_bound_of_reduced_periods a z₀) := fun δ s =>
  ⟨(projective_pairing_eq_base_pairing _ s).2.1.trans (h δ).1, (projective_pairing_eq_base_pairing _ s).2.2.trans (h δ).2⟩
theorem SupportedRationalLift.frame_pairing_identity (h : SupportedRationalLift B z₀) (c ψ) : ideal_variable_locus (theta_bound_of_reduced_periods a z₀) c (RationalShadowApproximation.init (compatible_pair_of_measure_relation B)) ψ =
    (p + 1) * (matrix_family_bilinear_form z₀ ((B.frame_vanishing_and_independence ψ).f 0) - has_line_deriv_at_pairing (B.frame_vanishing_and_independence ψ) (B.frame_vanishing_and_independence c)) := by
  have h₁ := fun s => h.filtration_pair_component.shadow_frame_of_admissible_sequence (RationalShadowApproximation.init (compatible_pair_of_measure_relation B)) ψ s
  have h₂ : ∀ s, matrix_family_bilinear_form ((RationalShadowApproximation.init (compatible_pair_of_measure_relation B)).d.adjoint_sub_eq_smul_imaginary_unit (theta_bound_of_reduced_periods a z₀ s))
      ((RationalShadowApproximation.init (compatible_pair_of_measure_relation B)).d.adjoint_sub_eq_smul_imaginary_unit ((B.frame_vanishing_and_independence ψ).F (projective_line_vector_1 s))) = matrix_family_bilinear_form z₀ ((B.frame_vanishing_and_independence ψ).f 0) := fun s => by
    rw [RationalShadowApproximation.initial_action_eq_self, RationalShadowApproximation.initial_action_eq_self]
    exact (projective_pairing_eq_base_pairing (B.frame_vanishing_and_independence ψ) s).1
  rw [ideal_variable_locus, weighted_residue_transform, Finset.sum_congr rfl fun s _ => (h₁ s).trans (h₂ s), Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, card_one_point_triple, mul_sub]
theorem frame_quadratic_identity (c) : linear_independence_field_intersection B (theta_bound_of_reduced_periods a z₀) c =
    ((p + 1) ^ 2 * isi_100 z₀ ^ 2 - projective_family_weight_2 (theta_bound_of_reduced_periods a z₀) ^ 2) / 2 - p * isi_100 ((B.frame_vanishing_and_independence c).f 0) ^ 2 := by
  have h : ∀ s, isi_100 (theta_bound_of_reduced_periods a z₀ s) = isi_100 z₀ := fun s => map_preserves_integral_test _ (a.eta_100 _ Unit) _
  simp only [linear_independence_field_intersection, h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_one_point_triple]
  ring

variable [IsAlgClosed K] (hM : M.paired_integrals_eq_diagonal = 1) (h : SupportedRationalLift B z₀)
include hM h
theorem SupportedRationalLift.galois_frame_estimate (γ : galois_weight_type (p := p)) :
    p * ((p + 1) * (matrix_family_bilinear_form z₀ ((B.frame_vanishing_and_independence γ).f 0) - has_line_deriv_at_pairing (B.frame_vanishing_and_independence γ) (B.frame_vanishing_and_independence γ.bounded_sum_nat_ceil))) ≤ linear_independence_field_intersection B (theta_bound_of_reduced_periods a z₀) γ.bounded_sum_nat_ceil := by
  have h₁ := galois_weight_integral_1 hM h.filtration_pair_component (galois_weight_measure_identity_1 γ) (fundamental_interval_action γ) (RationalShadowApproximation.init (compatible_pair_of_measure_relation B))
  rwa [ideal_locus_smul, h.frame_pairing_identity, NNReal.coe_natCast] at h₁

variable {l : ℝ≥0} (hl : measure_scale_condition p B.m l) {E : ℝ}
  (hE : E ≤ matrix_family_bilinear_form z₀ ((B.frame_vanishing_and_independence (.const l)).f 0) - has_line_deriv_at_pairing (B.frame_vanishing_and_independence (.const l)) (B.frame_vanishing_and_independence (galois_weight_type.const l).bounded_sum_nat_ceil))
  (hcap : linear_independence_field_intersection B (theta_bound_of_reduced_periods a z₀) (galois_weight_type.const l).bounded_sum_nat_ceil ≤ p * ((p + 1) * E))
include hl hE hcap
theorem SupportedRationalLift.nonpos_of_zero_fraction_bound : E ≤ 0 := by
  have hl₀ : (0 : ℝ) < l := hl.1
  have hk : (0 : ℝ) < p + 1 := by positivity
  refine le_of_forall_pos_le_add fun η hη => ?_
  obtain ⟨ε, hε, hε₀⟩ := ((galois_weight_measure_estimate hM h.filtration_pair_component (galois_weight_measure_identity_1 _) (fundamental_interval_action (.const l)) (almost_everywhere_weight_of_scale hl)
    (div_pos hη hl₀)).and self_mem_nhdsWithin).exists
  obtain ⟨t, ht⟩ : ∃ t : ℝ≥0, (t : ℝ) = ε / l := ⟨⟨_, (div_pos hε₀ hl₀).le⟩, rfl⟩
  have ht₀ : (0 : ℝ) < t := ht ▸ div_pos hε₀ hl₀
  have core_of_structural_hypotheses : ε = t * l := by rw [ht]; field_simp
  have h₁ := hε ((galois_weight_type.const l).smul (p + t)) (fun μ _ => by
    change |(((p + t) * l : ℝ≥0) : ℝ) - ((p * l : ℝ≥0) : ℝ)| ≤ ε
    push_cast
    rw [show ((p : ℝ) + t) * l - p * l = ε by rw [core_of_structural_hypotheses]; ring, abs_of_pos hε₀]) (RationalShadowApproximation.init (compatible_pair_of_measure_relation B))
  rw [ideal_locus_smul, h.frame_pairing_identity, show η / l * ε = t * η by rw [core_of_structural_hypotheses]; field_simp] at h₁
  push_cast at h₁
  have h₂ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE hk.le) (show (0 : ℝ) ≤ p + t by positivity)
  have h₃ : (p + 1) * E ≤ η := le_of_mul_le_mul_left (by linarith) ht₀
  by_contra hc
  nlinarith [Nat.cast_nonneg (α := ℝ) p]

theorem SupportedRationalLift.initial_frame_bound :
    0 ≤ ideal_variable_locus (theta_bound_of_reduced_periods a z₀) (galois_weight_type.const l).bounded_sum_nat_ceil (RationalShadowApproximation.init (compatible_pair_of_measure_relation B)) (galois_weight_type.const l).bounded_sum_nat_ceil := by
  have hR : (0 : ℝ) < p * l := mul_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) hl.1
  refine le_of_forall_pos_le_add fun η hη => ?_
  obtain ⟨ε, hε, hε₀, hε₁⟩ := ((galois_weight_measure_estimate hM h.filtration_pair_component (galois_weight_measure_identity_1 _) (fundamental_interval_action (.const l)) (almost_everywhere_weight_of_scale hl)
    (div_pos hη hR)).and (Ioc_mem_nhdsGT hR)).exists
  obtain ⟨t, ht⟩ : ∃ t : ℝ≥0, (t : ℝ) = ε / (p * l) := ⟨⟨_, (div_pos hε₀ hR).le⟩, rfl⟩
  have ht₀ : (0 : ℝ) < t := ht ▸ div_pos hε₀ hR
  have ht₁ : t ≤ 1 := NNReal.coe_le_coe.1 (ht ▸ (div_le_one hR).2 hε₁)
  have core_of_structural_hypotheses : ε = t * (p * l) := by rw [ht, div_mul_cancel₀ _ hR.ne']
  set c := (galois_weight_type.const (p := p) l).bounded_sum_nat_ceil with hc
  set h_loc_16503 := (galois_weight_type.const (p := p) l).smul p with h_loc_20390
  have hle : ∀ μ ∈ Ico (1 : ℝ) p, (c.smul t).1 μ ≤ h_loc_16503.1 μ := fun μ hμ =>
    (mul_le_of_le_one_left zero_le ht₁).trans (fundamental_interval_action _ μ hμ).1
  have h₁ := (hε (h_loc_16503.galois_weight_pairing (c.smul t)) fun μ hμ => by
    have h₂ : (c.1 μ : ℝ) ≤ p * l := by exact_mod_cast (fundamental_interval_action _ μ hμ).1
    rw [galois_pair_estimate, NNReal.coe_sub (hle μ hμ), sub_sub_cancel_left, abs_neg, smul_period_apply, NNReal.coe_mul,
      abs_of_nonneg (by positivity), core_of_structural_hypotheses]
    exact mul_le_mul_of_nonneg_left h₂ ht₀.le).lintegral_le_of_exceptional_set
    (scalar_retraction_family_of_add_on_ico B (ψ := h_loc_16503) fun μ hμ => (tsub_add_cancel_of_le (hle μ hμ)).symm) (RationalShadowApproximation.init (compatible_pair_of_measure_relation B))
  rw [h_loc_20390, ideal_locus_smul, ideal_locus_smul, h.frame_pairing_identity _ (.const l), NNReal.coe_natCast,
    show η / (p * l) * ε = t * η by rw [core_of_structural_hypotheses, mul_left_comm, div_mul_cancel₀ _ hR.ne']] at h₁
  have h₂ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE (show (0 : ℝ) ≤ p + 1 by positivity))
    (Nat.cast_nonneg (α := ℝ) p)
  exact nonneg_of_mul_nonneg_right (by linarith) ht₀

theorem SupportedRationalLift.frame_square_le_and_error_zero :
    isi_100 ((B.frame_vanishing_and_independence (galois_weight_type.const l).bounded_sum_nat_ceil).f 0) ^ 2 ≤ matrix_family_bilinear_form z₀ ((B.frame_vanishing_and_independence (galois_weight_type.const l).bounded_sum_nat_ceil).f 0) ∧ E = 0 := by
  have hp : (1 : ℝ≥0) ≤ p := Nat.one_le_cast.2 (Fact.out : p.Prime).one_le
  have hk : (0 : ℝ) < p + 1 := by positivity
  have h₁ := h.initial_frame_bound hM hl hE hcap
  have h₂ := galois_weight_integral_1 hM h.filtration_pair_component (galois_weight_measure_identity_1 (.const l)) (ψ := (galois_weight_type.const l).bounded_sum_nat_ceil)
    (fun μ _ => ⟨le_rfl, le_mul_of_one_le_left zero_le hp⟩) (RationalShadowApproximation.init (compatible_pair_of_measure_relation B))
  have h₃ : 0 ≤ E := nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_right (h₁.trans (h₂.trans hcap))
    (Nat.cast_pos.2 (Fact.out : p.Prime).pos)) hk
  rw [h.frame_pairing_identity, has_line_deriv_at_pairing, pairing_self_eq_norm_sq] at h₁
  exact ⟨sub_nonneg.1 (nonneg_of_mul_nonneg_right h₁ hk), le_antisymm (h.nonpos_of_zero_fraction_bound hM hl hE hcap) h₃⟩

end Ari_102.PrimeLocalAnalysis.PrimeIntegration_1
