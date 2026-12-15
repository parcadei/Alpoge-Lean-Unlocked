module

public import P.LeMulOfDifferenceBound_M87664
public import P.NormKroneckerEqMul_M44995

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.LocalIntegration_2
open MetricCone Had_100 EquivariantVectorCovectorFamily IntervalIntegralPositivity
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : Fin_101.{0} K} {a : AdmissibleSubobjectAction (residue_linear_subgroup p) M}

def exists_uniform_arithmetic_bound (p : ℕ) (x : ℝ) : ℝ := if x < p then x else x / p
omit [Fact p.Prime] in
theorem arithmetic_bound_measurable : Measurable (exists_uniform_arithmetic_bound p) := by
  unfold exists_uniform_arithmetic_bound
  exact Measurable.ite measurableSet_Iio measurable_id (measurable_id.div_const _)

omit [Fact p.Prime] in
theorem normalized_value_mem_range {lo x : ℝ} (h₁ : 1 < lo) (h₂ : lo < p) (hx : x ∈ Icc lo (p * lo)) :
    exists_uniform_arithmetic_bound p x ∈ Ico (1 : ℝ) p := by
  have hp : (0 : ℝ) < p := by linarith
  unfold exists_uniform_arithmetic_bound
  split_ifs with h
  · exact ⟨by linarith [hx.1], h⟩
  · exact ⟨(one_le_div hp).2 (not_lt.1 h), (div_lt_iff₀ hp).2 (by nlinarith [hx.2])⟩

def pull (γ : galois_weight_type (p := p)) (x : ℝ) : ℝ := γ.1 (exists_uniform_arithmetic_bound p x) * x⁻¹

namespace Spec
variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {X : EquivariantVectorCovectorFamily a} {lo : ℝ} (S : Spec X lo)
def m : Measure ℝ := (S.n.withDensity fun x => (x⁻¹ * x⁻¹).toNNReal).map (exists_uniform_arithmetic_bound p)
theorem integral_pull_mul_pull_eq_integral_mul (γ γ' : galois_weight_type (p := p)) :
    ∫ x, pull γ x * pull γ' x ∂S.n = ∫ μ, (γ.1 μ * γ'.1 μ : ℝ) ∂S.m := by
  have hγ : Measurable fun μ => (γ.1 μ * γ'.1 μ : ℝ) :=
    γ.2.1.coe_nnreal_real.mul γ'.2.1.coe_nnreal_real
  rw [Spec.m, integral_map arithmetic_bound_measurable.aemeasurable hγ.aestronglyMeasurable,
    integral_withDensity_eq_integral_smul
      (show Measurable fun x : ℝ => (x⁻¹ * x⁻¹).toNNReal by fun_prop)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [pull, NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (mul_self_nonneg x⁻¹)]
  ring

theorem indicator_integral_equivariant [IsAlgClosed K] (hM : M.paired_integrals_eq_diagonal = 1) {A : Set ℝ} (hA : MeasurableSet A) :
    (S.J.I (A.indicator fun _ => 1)).equivariant_pair_condition := by
  have h1 : SmallRangeSequence S.n fun _ => (1 : ℝ) := .const zero_le_one
  refine equivariant_pair_condition.weighted_sum_on_count_fibre hM (S.J.integral_relation_of_ae_add (h1.ind_100 hA) (h1.ind_100 hA.compl) h1
    (ae_of_all _ fun x => ?_)) ?_ S.place_outside
  · by_cases hx : x ∈ A <;> simp [hx]
  · rw [S.J.matrix_family_bilinear_form (h1.ind_100 hA) (h1.ind_100 hA.compl)]
    exact integral_eq_zero_of_ae (ae_of_all _ fun x => by by_cases hx : x ∈ A <;> simp [hx])

variable (h₁ : 1 < lo) (h₂ : lo < p)
include h₁ h₂
theorem galois_weight_measure_identity (γ : galois_weight_type (p := p)) : SmallRangeSequence S.n (pull γ) := by
  obtain ⟨B, hB⟩ := γ.2.2
  refine .bounded_size_of_computable_majorant ((γ.2.1.comp arithmetic_bound_measurable).coe_nnreal_real.mul measurable_inv) B
    (S.supp.mono fun x hx => ?_)
  have hx1 : 1 ≤ x := h₁.le.trans hx.1
  have hγ : γ.1 (exists_uniform_arithmetic_bound p x) ≤ B := hB ⟨_, normalized_value_mem_range h₁ h₂ hx, rfl⟩
  exact ⟨mul_nonneg (NNReal.coe_nonneg _) (inv_nonneg.2 (by linarith)),
    (mul_le_of_le_one_right (NNReal.coe_nonneg _) (inv_le_one_of_one_le₀ hx1)).trans hγ⟩

theorem galois_weight_measure_bound [IsAlgClosed K] (hM : M.paired_integrals_eq_diagonal = 1) (I : Set ℝ) (γ : galois_weight_type (p := p))
    (h : ∀ μ, γ.1 μ = I.indicator Real.toNNReal μ) : (S.J.I (pull γ)).equivariant_pair_condition := by
  set G := exists_uniform_arithmetic_bound p ⁻¹' {μ | γ.1 μ ≠ 0}
  have hG : MeasurableSet G := arithmetic_bound_measurable (γ.2.1 (measurableSet_singleton 0)).compl
  have h1 : SmallRangeSequence S.n fun _ => (1 : ℝ) := .const zero_le_one
  set c : ℝ≥0 := (p : ℝ≥0) ^ (-1 : ℤ)
  have hP : MeasurableSet (Iio (p : ℝ)) := measurableSet_Iio
  have hA := h1.ind_100 (hG.inter hP)
  have hB := h1.ind_100 (hG.diff hP)
  have hB' := hB.smul c
  have hX := S.indicator_integral_equivariant hM (hG.inter hP)
  refine equivariant_pair_condition.pol_100 hM (S.J.integral_relation_of_ae_add hA hB' (S.galois_weight_measure_identity h₁ h₂ γ) ?_) ?_ hX
    (equivariant_pair_condition.congr hM ((S.indicator_integral_equivariant hM (hG.diff hP)).equivariant_pair_smul_zpow hM (-1))
      (eqv_symm (S.J.frame_smul_equiv c hB hB' (ae_of_all _ fun _ => rfl))))
  · filter_upwards [S.supp] with x hx
    have hw := normalized_value_mem_range h₁ h₂ hx
    have hw0 : 0 < exists_uniform_arithmetic_bound p x := by linarith [hw.1]
    have e : exists_uniform_arithmetic_bound p x = if x < p then x else x / p := rfl
    have hx0 : x ≠ 0 := by linarith [hx.1]
    by_cases hI : exists_uniform_arithmetic_bound p x ∈ I <;> by_cases hxp : x < p <;>
      simp [G, pull, c, h, hI, hxp, hw0, max_eq_left hw0.le] <;> simp [e, hxp] <;>
      field_simp
  · rw [S.J.matrix_family_bilinear_form hA hB']
    exact integral_eq_zero_of_ae (ae_of_all _ fun x => by
      by_cases hx : x ∈ G ∩ Iio (p : ℝ) <;> simp_all)

include S in
theorem nonempty_fundamental_interval_measure [IsAlgClosed K] (hM : M.paired_integrals_eq_diagonal = 1) : Nonempty (FundamentalIntervalMeasure X) := by
  have hlo : 0 < lo := by linarith
  have hi := S.small_range_inverse hlo
  have : IsFiniteMeasure (S.n.withDensity fun x => ((x⁻¹ * x⁻¹).toNNReal : ENNReal)) :=
    isFiniteMeasure_withDensity_ofReal (hi.int_101 hi).2
  have hadm := S.galois_weight_measure_identity h₁ h₂
  exact ⟨{
    m := S.m
    fin := by unfold Spec.m; infer_instance
    supp := by
      rw [Spec.m, Measure.map_apply arithmetic_bound_measurable measurableSet_Ico.compl]
      exact withDensity_absolutelyContinuous _ _
        (ae_iff.1 (S.supp.mono fun x hx => normalized_value_mem_range h₁ h₂ hx))
    frame_vanishing_and_independence := fun γ => S.J.I (pull γ)
    add := fun γ γ' h_arg_8510 h => S.J.integral_relation_of_ae_add (hadm γ) (hadm γ') (hadm h_arg_8510)
      (ae_of_all _ fun x => by simp [pull, h, add_mul])
    smul := fun c γ γ' h => S.J.frame_smul_equiv c (hadm γ) (hadm γ')
      (ae_of_all _ fun x => by simp [pull, h, mul_assoc])
    independent_sum_matrix_estimate := fun γ γ' => (S.J.matrix_family_bilinear_form (hadm γ) (hadm γ')).trans (S.integral_pull_mul_pull_eq_integral_mul γ γ')
    one := eqv_trans (S.J.map_sub_sum_zsmul (S.small_range_inverse hlo) (hadm _)
      (ae_of_all _ fun x => by simp [pull, galois_weight_type.const])) (S.inversion_equivalence hlo)
    indicator_weight_condition := fun I γ h => S.galois_weight_measure_bound h₁ h₂ hM I γ h }⟩

end Spec

end Ari_102.PrimeLocalAnalysis.LocalIntegration_2
