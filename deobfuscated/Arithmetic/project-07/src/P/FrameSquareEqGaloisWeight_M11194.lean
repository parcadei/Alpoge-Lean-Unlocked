module

public import P.NormKroneckerEqMul_M44995
public import P.ThetaComparisonOfScale_M60011
import P.TwoPointTestFunction_M29647
import P.ExistsMultipleOfEigenvalueMem_M59634
import P.CardOnePointTriple_M35781

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
open MetricCone Had_100

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N : Fin_101.{0} K} {a : AdmissibleSubobjectAction (residue_linear_subgroup p) M} {b : AdmissibleSubobjectAction (residue_linear_subgroup p) N}
namespace FundamentalIntervalMeasure
open EquivariantVectorCovectorFamily LocalIntegration_2
variable [IsAlgClosed K] (hM : M.paired_integrals_eq_diagonal = 1) {X : EquivariantVectorCovectorFamily a} (B : FundamentalIntervalMeasure X)
include hM
private theorem equivariant_pair_restriction (γ : galois_weight_type) {A : Set ℝ} (hA : MeasurableSet A) {n : ℤ} (h : A ⊆ γ.exists_multiple_of_eigenvalue_mem n) :
    (B.frame_vanishing_and_independence (γ.on hA)).equivariant_pair_condition := by
  have indicator_transform_at_six := (B.indicator_weight_condition A (galois_weight_type.analytic_at_matrix_of.on hA) fun _ => rfl).equivariant_pair_smul_zpow hM n
  refine indicator_transform_at_six.congr hM (eqv_symm (B.frame_equiv_smul fun μ hμ => ?_))
  change A.indicator γ.1 μ = _ * A.indicator Real.toNNReal μ
  by_cases hμA : μ ∈ A
  · rw [Set.indicator_of_mem hμA, Set.indicator_of_mem hμA]
    apply NNReal.coe_injective
    rw [h hμA, NNReal.coe_mul, Real.coe_toNNReal _ (zero_le_one.trans hμ.1), mul_comm]
    simp
  · rw [Set.indicator_of_notMem hμA, Set.indicator_of_notMem hμA, mul_zero]
private theorem equivariant_pair_of_union (γ : galois_weight_type) {A A' : Set ℝ} (hA : MeasurableSet A) (hA' : MeasurableSet A')
    (h : Disjoint A A') (h₁ : (B.frame_vanishing_and_independence (γ.on hA)).equivariant_pair_condition) (h₂ : (B.frame_vanishing_and_independence (γ.on hA')).equivariant_pair_condition) :
    (B.frame_vanishing_and_independence (γ.on (hA.union hA'))).equivariant_pair_condition := by
  refine equivariant_pair_condition.pol_100 hM (B.add (γ.on hA) (γ.on hA') _ (congrFun (Set.indicator_union_of_disjoint h γ.1))) ?_ h₁ h₂
  rw [B.independent_sum_matrix_estimate]
  refine integral_eq_zero_of_ae (.of_forall fun μ => ?_)
  change ((A.indicator γ.1 μ : ℝ≥0) * (A'.indicator γ.1 μ : ℝ≥0) : ℝ) = 0
  by_cases hμ : μ ∈ A
  · simp [Set.indicator_of_notMem (Set.disjoint_left.1 h hμ)]
  · simp [Set.indicator_of_notMem hμ]
private theorem equivariant_pair_restrict_iunion (γ : galois_weight_type) (s : Finset ℤ) :
    (B.frame_vanishing_and_independence (γ.on (s.measurableSet_biUnion fun n _ => γ.galois_weight_estimate_3 n))).equivariant_pair_condition := by
  induction s using Finset.induction_on with
  | empty => exact B.equivariant_pair_restriction hM γ _ (n := 0) (by simp)
  | insert n s _ ih =>
    have hs := s.measurableSet_biUnion fun n _ => γ.galois_weight_estimate_3 n
    have h := B.equivariant_pair_of_union hM γ hs ((γ.galois_weight_estimate_3 n).diff hs) Set.disjoint_sdiff_right ih
      (B.equivariant_pair_restriction hM γ _ Set.sdiff_subset)
    simpa only [Finset.set_biUnion_insert, Set.union_sdiff_self, Set.union_comm] using h
omit [IsAlgClosed K] hM in
private theorem two_point_test_of_eventually_mem (γ : galois_weight_type) {A : ℕ → Set ℝ} (hA : ∀ n, MeasurableSet (A n))
    (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ.1 μ = 0 ∨ ∀ᶠ n in atTop, μ ∈ A n) :
    TwoPointTestFunction (fun n => B.frame_vanishing_and_independence (γ.on (hA n))) (B.frame_vanishing_and_independence γ) := by
  have lim : Tendsto (fun n => ∫ μ, ((γ.on (hA n)).1 μ - γ.1 μ : ℝ) ^ 2 ∂B.m) atTop (𝓝 (∫ _, 0 ∂B.m)) := by
    refine tendsto_integral_of_dominated_convergence _ (fun n => ?_) (B.int_101 γ γ)
      (fun n => .of_forall fun μ => ?_) (B.aeval_mem_adjoin_of_coeff_mem.mono fun μ hμ => tendsto_const_nhds.congr' ?_)
    · exact (((γ.on (hA n)).2.1.coe_nnreal_real.sub γ.2.1.coe_nnreal_real).pow_const 2).aestronglyMeasurable
    · by_cases hμ : μ ∈ A n
      · simp [galois_weight_type.on, hμ, mul_self_nonneg]
      · simp [galois_weight_type.on, hμ, sq]
    · rcases h μ hμ with h | h
      · exact .of_forall fun n => by by_cases hn : μ ∈ A n <;> simp [galois_weight_type.on, hn, h]
      · exact h.mono fun n hn => by simp [galois_weight_type.on, hn]
  have root := lim.sqrt
  rw [integral_zero, Real.sqrt_zero] at root
  constructor <;> refine tendsto_iff_dist_tendsto_zero.2 (root.congr fun n => ?_)
  · rw [← (B.frame_dist_sq_eq_integral _ _).1, Real.sqrt_sq dist_nonneg]
  · rw [← (B.frame_dist_sq_eq_integral _ _).2, Real.sqrt_sq dist_nonneg]
theorem equivariant_frame_of_prime_powers (γ : galois_weight_type) (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ.1 μ = 0 ∨ ∃ n : ℤ, γ.1 μ = μ * (p : ℝ) ^ n) :
    (B.frame_vanishing_and_independence γ).equivariant_pair_condition := by
  have lim := B.two_point_test_of_eventually_mem γ (fun N : ℕ => (Finset.Icc (-N : ℤ) N).measurableSet_biUnion fun n _ => γ.galois_weight_estimate_3 n)
    fun μ hμ => (h μ hμ).imp_right fun ⟨n, hn⟩ => (eventually_ge_atTop n.natAbs).mono fun N hN =>
      Set.mem_biUnion (Finset.mem_coe.2 (Finset.mem_Icc.2 ⟨by omega, by omega⟩)) hn
  exact equivariant_pair_condition.equivariant_family_limit hM (fun N => B.equivariant_pair_restrict_iunion hM γ _) lim.1 lim.2
theorem equivariant_frame_ceil (γ : galois_weight_type) : (B.frame_vanishing_and_independence γ.bounded_sum_nat_ceil).equivariant_pair_condition := B.equivariant_frame_of_prime_powers hM _ fun _ => γ.rounded_weight_eq_zero_or_zpow
theorem frame_star_eq_shift (γ : galois_weight_type) (s) :
    (B.frame_vanishing_and_independence γ).star 1 (exists_intermediate_field_with_indep_generators p s) = (B.frame_vanishing_and_independence ((γ.root_enumeration_certificate_at_scale_1.add γ.galois_weight_kernel).smul 2)).change_box_modulus s := by
  have smul := fun c (δ : galois_weight_type (p := p)) => B.smul c δ (δ.smul c) fun _ => rfl
  have le : ∀ {c} {δ δ' : galois_weight_type (p := p)}, (∀ μ ∈ Set.Ico (1 : ℝ) p, δ.1 μ ≤ c * δ'.1 μ) →
      Le (B.frame_vanishing_and_independence δ) (c • B.frame_vanishing_and_independence δ') := fun h => (B.frame_mono (γ' := .smul _ _) h).congr (valuation_transfer_equiv_refl _) (smul _ _)
  have hW := B.add (γ.smul (p + 1)) (γ.root_enumeration_certificate_at_scale_1.smul 2) (.add _ _) fun _ => rfl
  have hW' : ScalarRetractionFamily (B.frame_vanishing_and_independence (γ.bounded_sum_nat_ceil.smul 2)) (B.frame_vanishing_and_independence (γ.galois_weight_kernel.smul 2)) _ :=
    B.frame_pair_relation (h_arg_8510 := (γ.smul (p + 1)).add (γ.root_enumeration_certificate_at_scale_1.smul 2)) fun _ => γ.commuting_nilpotent_derivation_reduction
  have ske_100 : has_line_deriv_at_pairing (B.frame_vanishing_and_independence (γ.galois_weight_kernel.smul 2)) (B.frame_vanishing_and_independence (γ.root_enumeration_certificate_at_scale_1.smul 2)) = 0 := by
    rw [B.independent_sum_matrix_estimate]
    refine integral_eq_zero_of_ae (.of_forall fun μ => ?_)
    change ((2 * γ.galois_weight_kernel.1 μ : ℝ≥0) * (2 * γ.root_enumeration_certificate_at_scale_1.1 μ : ℝ≥0) : ℝ) = 0
    rw [← NNReal.coe_mul, mul_mul_mul_comm, γ.weight_kernel_mul_root_eq_zero, mul_zero, NNReal.coe_zero]
  rw [scalar_retraction_comparison hM (B.equivariant_frame_ceil hM γ) (B.frame_mono fun _ => γ.weight_le_ceil) (le fun _ => γ.ceil_size_bounds)
    (le fun _ => γ.twice_kernel_le_rounded_weight) (le fun μ _ => γ.twice_root_le_rounded_weight μ) (B.local_sections_of_radial_contraction _ _) ske_100
    (scalar_retraction_family_congr hW (smul _ _) (valuation_transfer_equiv_refl _) (valuation_transfer_equiv_refl _)) (scalar_retraction_family_congr hW' (smul _ _) (valuation_transfer_equiv_refl _) (valuation_transfer_equiv_refl _))]
  exact ((B.add _ _ _ fun μ => (mul_add _ _ _).trans (add_comm _ _)).change_box_modulus s).symm
theorem frame_square_eq_galois_weight (γ : galois_weight_type) : (B.frame_vanishing_and_independence γ).S ^ 2 = γ.galois_weight_expression B.m := by
  rw [← EquivariantVectorCovectorFamily.one_smul_family (B.frame_vanishing_and_independence γ), ← star_size_eq_smul hM _ 1 (exists_intermediate_field_with_indep_generators p OnePoint.infty), B.frame_star_eq_shift hM, norm_sq_eq_add_of_orthogonal,
    ← tendsto_self_pairing, B.independent_sum_matrix_estimate, ← integral_div]
  refine B.integral_congr_on_fundamental_interval fun μ hμ => ?_
  rw [← γ.kernel_sq_eq_rounding_error_sq hμ]
  change ((2 * (γ.root_enumeration_certificate_at_scale_1.1 μ + γ.galois_weight_kernel.1 μ) : ℝ≥0) * (2 * (γ.root_enumeration_certificate_at_scale_1.1 μ + γ.galois_weight_kernel.1 μ) : ℝ≥0) : ℝ) / 2 = _
  push_cast
  ring
private theorem frame_bound_of_weight_comparison {γ δ : galois_weight_type} (hδ : (B.frame_vanishing_and_independence δ).equivariant_pair_condition) (h : ∀ μ ∈ Set.Ico (1 : ℝ) p,
    ((p + 1) * γ.1 μ / 2 - δ.1 μ : ℝ) ^ 2 = ((p + 1) * γ.1 μ / 2 - galois_weight_type.integral_kernel_3 p (γ.1 μ) μ) ^ 2) :
    CompatibleThetaPair (B.frame_vanishing_and_independence γ) (B.frame_vanishing_and_independence δ) := by
  refine ⟨B.local_sections_of_radial_contraction γ δ, hδ, (sq_eq_sq₀ (matrix_norm_nonneg _) dist_nonneg).1 ?_⟩
  change (B.frame_vanishing_and_independence γ).S ^ 2 = field_tower_derivation_property_of_uniformity _ _ ^ 2
  have e : γ.galois_weight_expression B.m = (∫ μ, ((p + 1) * γ.1 μ - 2 * δ.1 μ : ℝ) ^ 2 ∂B.m) / 2 := by
    rw [← integral_div]
    exact B.integral_congr_on_fundamental_interval fun μ hμ => by rw [← h μ hμ]; ring
  rw [B.frame_square_eq_galois_weight hM, pairing_quadratic_formula (B.local_sections_of_radial_contraction γ δ), e, galois_weight_pair_estimate, tendsto_self_pairing, tendsto_self_pairing]
  ring
theorem compatible_theta_pair_ceil (γ : galois_weight_type) : CompatibleThetaPair (B.frame_vanishing_and_independence γ) (B.frame_vanishing_and_independence γ.bounded_sum_nat_ceil) :=
  B.frame_bound_of_weight_comparison hM (B.equivariant_frame_ceil hM γ) fun _ hμ => by rw [γ.coe_kernel_bound hμ]
set_option linter.unusedSectionVars false in
theorem sum_kernel_sq_eq_half_weight (γ : galois_weight_type) (i) : isi_100 (B.norm_kronecker_eq_mul γ.root_enumeration_certificate_at_scale_1 γ.galois_weight_kernel i) ^ 2 = γ.galois_weight_expression B.m / 2 := by
  rw [norm_sq_eq_integral_weight_sub_sq, galois_weight_type.galois_weight_expression, ← integral_div]
  exact B.integral_congr_on_fundamental_interval fun μ hμ => by rw [← γ.scale_root_difference_eq_kernel_defect hμ]; ring
theorem rounded_constant_pair_bound {l l' : ℝ≥0} (h0 : 0 < l) (h : l < l') (h' : l' < p * l) :
    CompatibleThetaPair (B.frame_vanishing_and_independence (galois_weight_type.const l).bounded_sum_nat_ceil) (B.frame_vanishing_and_independence (galois_weight_type.const l').bounded_sum_nat_ceil) := by
  refine B.frame_bound_of_weight_comparison hM (B.equivariant_frame_ceil hM _) fun μ hμ => ?_
  have hμ0 := one_pos.trans_le hμ.1
  rw [galois_weight_type.coe_kernel_bound _ hμ, galois_weight_type.coe_kernel_bound _ hμ]
  simp only [galois_weight_type.const]
  rw [galois_weight_type.integral_kernel_idempotent (t := l) h0 hμ0]
  rcases galois_weight_type.integral_kernel_eq_or_mul_prime (p := p) (t := l) (t' := l') h0 hμ0 h h' with e | e
  · rw [e]
  · rw [e]
    ring
theorem constant_distance_sq_eq_integral (l : ℝ≥0) (hl : 0 < l) : isi_100 (X.star l OnePoint.infty) ^ 2 =
    ∫ μ, 2 * ((p + 1) * l / 2 - μ * (p : ℝ) ^ ⌈Real.logb p (l / μ)⌉) ^ 2 ∂B.m := by
  rw [star_size_eq_smul hM, ← (B.constant_frame_equiv_smul l).S hM, B.frame_square_eq_galois_weight hM]
  simp only [galois_weight_type.galois_weight_expression, galois_weight_type.const, galois_weight_type.integral_kernel_3, NNReal.coe_eq_zero, hl.ne', ↓reduceIte]
end FundamentalIntervalMeasure

end Ari_102.PrimeLocalAnalysis
