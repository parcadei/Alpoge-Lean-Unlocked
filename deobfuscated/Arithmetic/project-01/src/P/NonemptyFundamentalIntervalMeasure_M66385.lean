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
theorem arithmetic_bound_measurable : Measurable (exists_uniform_arithmetic_bound p) :=
  Measurable.ite measurableSet_Iio measurable_id (measurable_id.div_const _)
omit [Fact p.Prime] in
theorem normalized_value_mem_range {lo x : ℝ} (h₁ : 1 < lo) (h₂ : lo < p) (hx : x ∈ Icc lo (p * lo)) : exists_uniform_arithmetic_bound p x ∈ Ico (1 : ℝ) p := by
  have hp : (0 : ℝ) < p := by linarith
  unfold exists_uniform_arithmetic_bound
  split_ifs with h
  · exact ⟨by linarith [hx.1], h⟩
  · exact ⟨(one_le_div hp).2 (not_lt.1 h), ((div_le_iff₀' hp).2 hx.2).trans_lt h₂⟩
def pull (γ : galois_weight_type (p := p)) (x : ℝ) : ℝ := γ.1 (exists_uniform_arithmetic_bound p x) * x⁻¹

namespace Spec
variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {X : EquivariantVectorCovectorFamily a} {lo : ℝ} (S : Spec X lo)
def m : Measure ℝ := (S.n.withDensity fun x => (x⁻¹ * x⁻¹).toNNReal).map (exists_uniform_arithmetic_bound p)
theorem integral_pull_mul_pull_eq_integral_mul (γ γ' : galois_weight_type (p := p)) :
    ∫ x, pull γ x * pull γ' x ∂S.n = ∫ μ, (γ.1 μ * γ'.1 μ : ℝ) ∂S.m := by
  have hm : Measurable fun μ => (γ.1 μ * γ'.1 μ : ℝ) := γ.2.1.coe_nnreal_real.mul γ'.2.1.coe_nnreal_real
  rw [m, integral_map arithmetic_bound_measurable.aemeasurable hm.aestronglyMeasurable,
    integral_withDensity_eq_integral_smul (by fun_prop)]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [pull, NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (mul_self_nonneg x⁻¹)]
  ring
theorem indicator_integral_equivariant [IsAlgClosed K] (hM : M.paired_integrals_eq_diagonal = 1) {A : Set ℝ} (hA : MeasurableSet A) :
    (S.J.I (A.indicator fun _ => 1)).equivariant_pair_condition := by
  have a₁ : SmallRangeSequence S.n fun _ => 1 := .const zero_le_one
  refine equivariant_pair_condition.weighted_sum_on_count_fibre hM (S.J.integral_relation_of_ae_add (a₁.ind_100 hA) (a₁.ind_100 hA.compl) a₁
    (.of_forall fun x => (indicator_self_add_compl_apply A (fun _ => 1) x).symm)) ?_ S.place_outside
  rw [S.J.matrix_family_bilinear_form (a₁.ind_100 hA) (a₁.ind_100 hA.compl)]
  refine integral_eq_zero_of_ae (.of_forall fun x => ?_)
  by_cases hx : x ∈ A <;> simp [hx]

variable (h₁ : 1 < lo) (h₂ : lo < p)
include h₁ h₂
theorem galois_weight_measure_identity (γ : galois_weight_type (p := p)) : SmallRangeSequence S.n (pull γ) := by
  obtain ⟨C, hC⟩ := γ.2.2
  refine .bounded_size_of_computable_majorant ((γ.2.1.comp arithmetic_bound_measurable).coe_nnreal_real.mul measurable_inv) C (S.supp.mono fun x hx => ?_)
  have hx1 : 1 ≤ x := h₁.le.trans hx.1
  have hx0 : 0 ≤ x⁻¹ := inv_nonneg.2 (zero_le_one.trans hx1)
  have hγ : (γ.1 (exists_uniform_arithmetic_bound p x) : ℝ) ≤ C := hC ⟨_, normalized_value_mem_range h₁ h₂ hx, rfl⟩
  exact ⟨mul_nonneg (γ.1 _).2 hx0, (mul_le_of_le_one_right (γ.1 _).2 (inv_le_one_of_one_le₀ hx1)).trans hγ⟩

theorem galois_weight_measure_bound [IsAlgClosed K] (hM : M.paired_integrals_eq_diagonal = 1) (I : Set ℝ) (γ : galois_weight_type (p := p))
    (h : ∀ μ, γ.1 μ = I.indicator Real.toNNReal μ) : (S.J.I (pull γ)).equivariant_pair_condition := by
  have hp : (0 : ℝ) < p := by linarith
  have a₁ : SmallRangeSequence S.n fun _ => 1 := .const zero_le_one
  let T := {x | γ.1 (exists_uniform_arithmetic_bound p x) ≠ 0}
  have hT : MeasurableSet T := (γ.2.1.comp arithmetic_bound_measurable) (measurableSet_singleton 0).compl
  have hA : MeasurableSet (T ∩ Iio (p : ℝ)) := hT.inter measurableSet_Iio
  have hB : MeasurableSet (T ∩ Ici (p : ℝ)) := hT.inter measurableSet_Ici
  have integral_mem_local_ring := (a₁.ind_100 hB).smul ((p : ℝ≥0) ^ (-1 : ℤ))
  refine equivariant_pair_condition.pol_100 hM (S.J.integral_relation_of_ae_add (a₁.ind_100 hA) integral_mem_local_ring (S.galois_weight_measure_identity h₁ h₂ γ) ?_) ?_ (S.indicator_integral_equivariant hM hA)
    (((S.indicator_integral_equivariant hM hB).equivariant_pair_smul_zpow hM (-1)).congr hM
      (eqv_symm (S.J.frame_smul_equiv _ (a₁.ind_100 hB) integral_mem_local_ring (.of_forall fun _ => rfl))))
  · filter_upwards [S.supp] with x hx
    have hx0 : x ≠ 0 := by linarith [hx.1]
    by_cases h_loc_6446 : x ∈ T
    · have hw : (γ.1 (exists_uniform_arithmetic_bound p x) : ℝ) = exists_uniform_arithmetic_bound p x := by
        have hI : exists_uniform_arithmetic_bound p x ∈ I := mem_of_indicator_ne_zero (h _ ▸ show γ.1 (exists_uniform_arithmetic_bound p x) ≠ 0 from h_loc_6446)
        rw [h, indicator_of_mem hI, Real.coe_toNNReal _ (zero_le_one.trans (normalized_value_mem_range h₁ h₂ hx).1)]
      rw [pull, hw, exists_uniform_arithmetic_bound]
      by_cases hxp : x < p
      · simp [h_loc_6446, hxp, hx0]
      · simp only [hxp, ite_false, mem_inter_iff, h_loc_6446, mem_Iio, and_false, not_false_eq_true, indicator_of_notMem,
          mem_Ici, not_lt.1 hxp, and_self, indicator_of_mem, zpow_neg, zpow_one, NNReal.coe_inv, NNReal.coe_natCast]
        field_simp
        ring
    · have h0 : γ.1 (exists_uniform_arithmetic_bound p x) = 0 := not_not.1 h_loc_6446
      simp [pull, h_loc_6446, h0]
  · rw [S.J.matrix_family_bilinear_form (a₁.ind_100 hA) integral_mem_local_ring]
    refine integral_eq_zero_of_ae (.of_forall fun x => ?_)
    by_cases hx : x < p <;> simp [hx]

include S in
theorem nonempty_fundamental_interval_measure [IsAlgClosed K] (hM : M.paired_integrals_eq_diagonal = 1) : Nonempty (FundamentalIntervalMeasure X) := by
  have hlo : 0 < lo := zero_lt_one.trans h₁
  have hz := S.small_range_inverse hlo
  have hγ := S.galois_weight_measure_identity h₁ h₂
  have hfin : IsFiniteMeasure (S.n.withDensity fun x => (x⁻¹ * x⁻¹).toNNReal) :=
    isFiniteMeasure_withDensity_ofReal (hz.int_101 hz).hasFiniteIntegral
  refine ⟨{ m := S.m
            fin := by unfold m; infer_instance
            supp := ?_
            frame_vanishing_and_independence := fun γ => S.J.I (pull γ)
            add := fun γ γ' h_arg_8510 h => S.J.integral_relation_of_ae_add (hγ _) (hγ _) (hγ _) (.of_forall fun x => by simp [pull, h, add_mul])
            smul := fun c γ γ' h => S.J.frame_smul_equiv c (hγ _) (hγ _) (.of_forall fun x => by simp [pull, h, mul_assoc])
            independent_sum_matrix_estimate := fun γ γ' => (S.J.matrix_family_bilinear_form (hγ _) (hγ _)).trans (S.integral_pull_mul_pull_eq_integral_mul γ γ')
            one := eqv_trans (S.J.map_sub_sum_zsmul hz (hγ _) (.of_forall fun x => by simp [pull, galois_weight_type.const])) (S.inversion_equivalence hlo)
            indicator_weight_condition := S.galois_weight_measure_bound h₁ h₂ hM }⟩
  rw [m, Measure.map_apply arithmetic_bound_measurable measurableSet_Ico.compl]
  exact withDensity_absolutelyContinuous _ _ (S.supp.mono fun x hx => normalized_value_mem_range h₁ h₂ hx)
end Spec

end Ari_102.PrimeLocalAnalysis.LocalIntegration_2
