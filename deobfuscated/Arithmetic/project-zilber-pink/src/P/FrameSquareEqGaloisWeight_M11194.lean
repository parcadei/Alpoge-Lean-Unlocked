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
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M N : Fin_101.{0} K} {a : AdmissibleSubobjectAction (residue_linear_subgroup p) M} {b : AdmissibleSubobjectAction (residue_linear_subgroup p) N}
namespace FundamentalIntervalMeasure
open EquivariantVectorCovectorFamily LocalIntegration_2
variable [IsAlgClosed K] (hM : M.paired_integrals_eq_diagonal = 1) {X : EquivariantVectorCovectorFamily a} (B : FundamentalIntervalMeasure X)
include hM
private theorem equivariant_pair_restriction (γ : galois_weight_type) {A : Set ℝ} (hA : MeasurableSet A) {n : ℤ}
    (h : A ⊆ γ.exists_multiple_of_eigenvalue_mem n) : (B.frame_vanishing_and_independence (γ.on hA)).equivariant_pair_condition := by
  refine ((B.indicator_weight_condition A _ fun _ => rfl).equivariant_pair_smul_zpow hM n).congr hM
    (eqv_symm (B.frame_equiv_smul (γ := (galois_weight_type.analytic_at_matrix_of (p := p)).on hA) fun μ hμ => ?_))
  change A.indicator γ.1 μ = _ * A.indicator Real.toNNReal μ
  by_cases hμA : μ ∈ A
  · rw [Set.indicator_of_mem hμA, Set.indicator_of_mem hμA]
    exact NNReal.eq <| by
      rw [NNReal.coe_mul, Real.coe_toNNReal _ (by linarith [hμ.1]), h hμA]; push_cast; ring
  · simp [hμA]
private theorem equivariant_pair_restrict_iunion (γ : galois_weight_type) (s : Finset ℤ)
    (hs : MeasurableSet (⋃ n ∈ s, γ.exists_multiple_of_eigenvalue_mem n)) : (B.frame_vanishing_and_independence (γ.on hs)).equivariant_pair_condition := by
  induction s using Finset.induction_on with
  | empty =>
    refine (zero_smul_equivariant hM (B.frame_vanishing_and_independence γ)).congr hM (eqv_symm (B.frame_equiv_smul fun μ _ => ?_))
    simp [galois_weight_type.on]
  | insert n s hn ih =>
    have hA := s.measurableSet_biUnion fun n _ => γ.galois_weight_estimate_3 n
    have hd : ∀ μ ∈ Set.Ico (1 : ℝ) p, μ ∉ γ.exists_multiple_of_eigenvalue_mem n ∩ ⋃ m ∈ s, γ.exists_multiple_of_eigenvalue_mem m := fun μ hμ ⟨hn', hs⟩ => by
      obtain ⟨m, hm, hs⟩ := Set.mem_iUnion₂.1 hs
      have hp := galois_weight_type.one_lt_exponent_1 (p := p)
      refine hn (zpow_right_injective₀ (by linarith) hp.ne' (mul_left_cancel₀ ?_
        ((hn' : _ = _).symm.trans hs)) ▸ hm)
      linarith [hμ.1]
    revert hs
    rw [Finset.set_biUnion_insert]
    refine fun _ => equivariant_pair_condition.pol_100 hM (B.frame_pair_relation (γ := γ.on (γ.galois_weight_estimate_3 n))
      (γ' := γ.on hA) fun μ hμ => Set.indicator_union_of_notMem_inter (hd μ hμ) γ.1) ?_
      (equivariant_pair_restriction hM B γ _ subset_rfl) (ih _)
    rw [B.independent_sum_matrix_estimate, ← integral_zero ℝ ℝ]
    refine B.integral_congr_on_fundamental_interval fun μ hμ => ?_
    change ((Set.indicator _ γ.1 μ : ℝ≥0) : ℝ) * (Set.indicator _ γ.1 μ : ℝ≥0) = 0
    by_cases h : μ ∈ γ.exists_multiple_of_eigenvalue_mem n
    · simp [Set.indicator_of_notMem fun h' => hd μ hμ ⟨h, h'⟩]
    · simp [h]
omit [IsAlgClosed K] hM in
private theorem two_point_test_of_eventually_mem (γ : galois_weight_type) {A : ℕ → Set ℝ} (hA : ∀ n, MeasurableSet (A n))
    (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ.1 μ = 0 ∨ ∀ᶠ n in atTop, μ ∈ A n) :
    TwoPointTestFunction (fun n => B.frame_vanishing_and_independence (γ.on (hA n))) (B.frame_vanishing_and_independence γ) := by
  have := B.fin
  obtain ⟨C, hC⟩ := γ.2.2
  have hI := tendsto_integral_of_dominated_convergence (f := 0) (fun _ => (C : ℝ) ^ 2)
    (fun n => (((γ.on (hA n)).2.1.coe_nnreal_real.sub γ.2.1.coe_nnreal_real).pow_const
      2).aestronglyMeasurable) (integrable_const _) (fun n => B.aeval_mem_adjoin_of_coeff_mem.mono fun μ hμ => ?_)
    (B.aeval_mem_adjoin_of_coeff_mem.mono fun μ hμ => ?_)
  · have hs := hI.sqrt
    simp only [Pi.zero_apply, integral_zero, Real.sqrt_zero] at hs
    exact ⟨tendsto_iff_dist_tendsto_zero.2 (hs.congr fun n =>
        (congrArg Real.sqrt (B.frame_dist_sq_eq_integral (γ.on (hA n)) γ).1).symm.trans (Real.sqrt_sq dist_nonneg)),
      tendsto_iff_dist_tendsto_zero.2 (hs.congr fun n =>
        (congrArg Real.sqrt (B.frame_dist_sq_eq_integral (γ.on (hA n)) γ).2).symm.trans (Real.sqrt_sq dist_nonneg))⟩
  · have h₁ : (((A n).indicator γ.1 μ : ℝ≥0) : ℝ) ≤ γ.1 μ :=
      NNReal.coe_le_coe.2 (Set.indicator_le_self _ _ μ)
    have h₂ : (γ.1 μ : ℝ) ≤ C := hC ⟨μ, hμ, rfl⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    change (((A n).indicator γ.1 μ : ℝ≥0) - γ.1 μ : ℝ) ^ 2 ≤ _
    nlinarith [((A n).indicator γ.1 μ).2]
  · rcases h μ hμ with h0 | exi_115
    · simp [galois_weight_type.on, Set.indicator, h0]
    · exact tendsto_const_nhds.congr' (exi_115.mono fun n hn => by simp [galois_weight_type.on, hn])
theorem equivariant_frame_of_prime_powers (γ : galois_weight_type)
    (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ.1 μ = 0 ∨ ∃ n : ℤ, γ.1 μ = μ * (p : ℝ) ^ n) :
    (B.frame_vanishing_and_independence γ).equivariant_pair_condition := by
  have hA := fun N : ℕ =>
    (Finset.Icc (-(N : ℤ)) N).measurableSet_biUnion fun n _ => γ.galois_weight_estimate_3 n
  have hl := two_point_test_of_eventually_mem B γ hA fun μ hμ => (h μ hμ).imp_right fun ⟨n, hn⟩ =>
    (eventually_ge_atTop n.natAbs).mono fun N hN =>
      Set.mem_iUnion₂.2 ⟨n, Finset.mem_Icc.2 ⟨by omega, by omega⟩, hn⟩
  exact equivariant_pair_condition.equivariant_family_limit hM (fun N => equivariant_pair_restrict_iunion hM B γ _ _) hl.1 hl.2
theorem equivariant_frame_ceil (γ : galois_weight_type) : (B.frame_vanishing_and_independence γ.bounded_sum_nat_ceil).equivariant_pair_condition :=
  equivariant_frame_of_prime_powers hM B γ.bounded_sum_nat_ceil fun _ => γ.rounded_weight_eq_zero_or_zpow
theorem frame_star_eq_shift (γ : galois_weight_type) (s) :
    (B.frame_vanishing_and_independence γ).star 1 (exists_intermediate_field_with_indep_generators p s) = (B.frame_vanishing_and_independence ((γ.root_enumeration_certificate_at_scale_1.add γ.galois_weight_kernel).smul 2)).change_box_modulus s := by
  have le : ∀ {δ δ' : galois_weight_type} {c : ℝ≥0}, (∀ μ ∈ Set.Ico (1 : ℝ) p, δ.1 μ ≤ c * δ'.1 μ) →
      Le (B.frame_vanishing_and_independence δ) (c • B.frame_vanishing_and_independence δ') := fun {δ δ' c} h =>
    (B.frame_mono (γ' := δ'.smul c) h).congr (valuation_transfer_equiv_refl _) (B.frame_equiv_smul fun _ _ => rfl)
  rw [(B.frame_pair_relation (γ := γ.galois_weight_kernel.smul 2) (γ' := γ.root_enumeration_certificate_at_scale_1.smul 2) (h_arg_8510 := (γ.root_enumeration_certificate_at_scale_1.add γ.galois_weight_kernel).smul 2)
    fun _ _ => (mul_add _ _ _).trans (add_comm _ _)).change_box_modulus s]
  refine scalar_retraction_comparison hM (equivariant_frame_ceil hM B γ) (B.frame_mono fun _ => γ.weight_le_ceil)
    (le fun _ => γ.ceil_size_bounds) (le fun _ => γ.twice_kernel_le_rounded_weight) (le fun μ _ => γ.twice_root_le_rounded_weight μ)
    (B.local_sections_of_radial_contraction _ _) ?_ (scalar_retraction_family_congr (B.add _ _ _ fun _ => rfl) (B.smul _ γ _ fun _ => rfl)
      (valuation_transfer_equiv_refl _) (valuation_transfer_equiv_refl _))
    (scalar_retraction_family_congr (B.frame_pair_relation (γ := γ.bounded_sum_nat_ceil.smul 2) (γ' := γ.galois_weight_kernel.smul 2)
      (h_arg_8510 := (γ.smul ((p : ℝ≥0) + 1)).add (γ.root_enumeration_certificate_at_scale_1.smul 2)) fun _ => γ.commuting_nilpotent_derivation_reduction)
      (B.smul _ _ _ fun _ => rfl) (valuation_transfer_equiv_refl _) (valuation_transfer_equiv_refl _)) s
  rw [B.independent_sum_matrix_estimate, ← integral_zero ℝ ℝ]
  refine integral_congr_ae (.of_forall fun μ => ?_)
  change ((2 * γ.galois_weight_kernel.1 μ : ℝ≥0) : ℝ) * ((2 * γ.root_enumeration_certificate_at_scale_1.1 μ : ℝ≥0) : ℝ) = 0
  rw [← NNReal.coe_mul, mul_mul_mul_comm, γ.weight_kernel_mul_root_eq_zero, mul_zero, NNReal.coe_zero]
theorem frame_square_eq_galois_weight (γ : galois_weight_type) : (B.frame_vanishing_and_independence γ).S ^ 2 = γ.galois_weight_expression B.m := by
  rw [EquivariantVectorCovectorFamily.S, show (OnePoint.infty : OnePoint K) = exists_intermediate_field_with_indep_generators p OnePoint.infty by simp [exists_intermediate_field_with_indep_generators],
    frame_star_eq_shift hM B, norm_sq_eq_add_of_orthogonal, ← tendsto_self_pairing, B.independent_sum_matrix_estimate, galois_weight_type.galois_weight_expression, ← integral_div]
  refine B.integral_congr_on_fundamental_interval fun μ hμ => ?_
  dsimp only [galois_weight_type.smul, galois_weight_type.add]
  push_cast
  linear_combination 2 * γ.kernel_sq_eq_rounding_error_sq hμ
private theorem frame_bound_of_weight_comparison {γ δ : galois_weight_type} (hδ : (B.frame_vanishing_and_independence δ).equivariant_pair_condition) (h : ∀ μ ∈ Set.Ico (1 : ℝ) p,
    ((p + 1) * γ.1 μ / 2 - δ.1 μ : ℝ) ^ 2 = ((p + 1) * γ.1 μ / 2 - galois_weight_type.integral_kernel_3 p (γ.1 μ) μ) ^ 2) :
    CompatibleThetaPair (B.frame_vanishing_and_independence γ) (B.frame_vanishing_and_independence δ) := by
  refine ⟨B.local_sections_of_radial_contraction γ δ, hδ, (sq_eq_sq₀ (matrix_norm_nonneg _) dist_nonneg).1 ?_⟩
  have hx : γ.galois_weight_expression B.m = (∫ μ, ((p + 1) * γ.1 μ - 2 * δ.1 μ : ℝ) ^ 2 ∂B.m) / 2 := by
    rw [galois_weight_type.galois_weight_expression, ← integral_div]
    exact B.integral_congr_on_fundamental_interval fun μ hμ => by rw [← h μ hμ]; ring
  change (B.frame_vanishing_and_independence γ).S ^ 2 = field_tower_derivation_property_of_uniformity (B.frame_vanishing_and_independence γ) (B.frame_vanishing_and_independence δ) ^ 2
  rw [frame_square_eq_galois_weight hM B, hx, B.galois_weight_pair_estimate, pairing_quadratic_formula (B.local_sections_of_radial_contraction γ δ), ← tendsto_self_pairing, ← tendsto_self_pairing]
  ring
theorem compatible_theta_pair_ceil (γ : galois_weight_type) : CompatibleThetaPair (B.frame_vanishing_and_independence γ) (B.frame_vanishing_and_independence γ.bounded_sum_nat_ceil) :=
  frame_bound_of_weight_comparison hM B (equivariant_frame_ceil hM B γ) fun μ hμ => by rw [γ.coe_kernel_bound hμ]
set_option linter.unusedSectionVars false in
theorem sum_kernel_sq_eq_half_weight (γ : galois_weight_type) (i) : isi_100 (B.norm_kronecker_eq_mul γ.root_enumeration_certificate_at_scale_1 γ.galois_weight_kernel i) ^ 2 = γ.galois_weight_expression B.m / 2 := by
  rw [B.norm_sq_eq_integral_weight_sub_sq, galois_weight_type.galois_weight_expression, ← integral_div]
  exact B.integral_congr_on_fundamental_interval fun μ hμ => by rw [← γ.scale_root_difference_eq_kernel_defect hμ]; ring
theorem rounded_constant_pair_bound {l l' : ℝ≥0} (h0 : 0 < l) (h : l < l') (h' : l' < p * l) :
    CompatibleThetaPair (B.frame_vanishing_and_independence (galois_weight_type.const l).bounded_sum_nat_ceil) (B.frame_vanishing_and_independence (galois_weight_type.const l').bounded_sum_nat_ceil) := by
  refine frame_bound_of_weight_comparison hM B (equivariant_frame_ceil hM B _) fun μ hμ => ?_
  have hμ0 : (0 : ℝ) < μ := one_pos.trans_le hμ.1
  have hl : (0 : ℝ) < l := h0
  rw [galois_weight_type.coe_kernel_bound _ hμ, galois_weight_type.coe_kernel_bound _ hμ]
  dsimp only [galois_weight_type.const]
  rw [galois_weight_type.integral_kernel_idempotent hl hμ0]
  rcases galois_weight_type.integral_kernel_eq_or_mul_prime (t' := l') hl hμ0 (by exact_mod_cast h) (by exact_mod_cast h') with e | e
    <;> rw [e]; ring
theorem constant_distance_sq_eq_integral (l : ℝ≥0) (hl : 0 < l) : isi_100 (X.star l OnePoint.infty) ^ 2 =
    ∫ μ, 2 * ((p + 1) * l / 2 - μ * (p : ℝ) ^ ⌈Real.logb p (l / μ)⌉) ^ 2 ∂B.m := by
  rw [star_eq_smul_star_one hM X l, ← (B.constant_frame_equiv_smul l).star hM]
  change (B.frame_vanishing_and_independence (galois_weight_type.const l)).S ^ 2 = _
  rw [frame_square_eq_galois_weight hM B, galois_weight_type.galois_weight_expression]
  exact integral_congr_ae (.of_forall fun μ => by
    dsimp only [galois_weight_type.const]; rw [galois_weight_type.integral_kernel_3, ite_eq_right (by exact_mod_cast hl.ne')])
end FundamentalIntervalMeasure
end Ari_102.PrimeLocalAnalysis
