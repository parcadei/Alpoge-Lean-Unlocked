module

public import P.DifferenceEqSumSelfPairings_M21843
import P.MatrixExtensionApply_M58714
import P.ExistsUniformValuationBoundOfIsAlgebra_M29283

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
open MetricCone Had_100
set_option warn.classDefReducibility false
set_option linter.unusedSectionVars false
universe u

variable {N : Type} [SizedAtLeastTwo N] [DecidableEq N] {Q : configuration_space N → Prop} {J f : prime_measure_space_type N} {Δ : ℕ → prime_measure_space_type N}

theorem exists_closed_configuration_model (hQ : ConfigurationCone Q) (h : IntegralProjectiveFamily Q J Δ) (hf : DominatedFunctional Q J f) : Nonempty (ClosedConfigurationModel Q f) :=
  (hf.weighted_witness_shift_action hQ h).exists_uniform_witt_bound_2.map DominatedFunctional.closed_configuration_of_witnesses

namespace ClosedConfigurationModel
variable (R : ClosedConfigurationModel Q f) (hQ : ConfigurationCone Q)
theorem first_component_mem_matrix_space {x : configuration_space N} (hx : Q x) : R.U x ∈ R.T.L Unit := by
  simpa only [Closed_1.zero_stage_eq_self (R.mem x hx)] using R.gen.1 (⟨x, hx⟩, 0)
private theorem shifted_chart_density_eq_parameter {x : configuration_space N} (hx : Q x) (hf : EquivariantRadialContraction Q f) (ϑ : ℝ) :
    R.T.toCommensurableSublatticeFamily.compact_chart_density_gluing (R.T.exists_uniform_valuation_bound_of_is_algebraic (-ϑ) (R.U x)) = ϑ := by
  have := R.value (DerivationEmbeddingInvariance.exists_rational_shift_diagonal (fun _ : Unit => x) fun _ => ϑ) (DerivationEmbeddingInvariance.normalized_gap_basis_of_forall (fun _ => hx) _)
  rw [hf.diag _ _ fun _ => hx, Fintype.sum_unique] at this
  simpa only [DerivationEmbeddingInvariance.exists_rational_shift_diagonal, int_102.Sub.specialized_block_unit_eq] using this
private theorem sup_has_finite_projection_action {x x' : configuration_space N} (hx : Q x) (hx' : Q x') (β β' : ℝ) :
    R.T.toCommensurableSublatticeFamily.compact_chart_density_gluing (R.T.exists_uniform_valuation_bound_of_is_algebraic (-β) (R.U x) ⊔ R.T.exists_uniform_valuation_bound_of_is_algebraic (-β') (R.U x')) = f (DerivationEmbeddingInvariance.exists_rescaled_parameter_bounds x β x' β') := by
  rw [← R.value _ (DerivationEmbeddingInvariance.normalized_gap_basis_of_configurations hx hx' β β'), int_102.Sub.gradient_estimate_sup]
  exact congrArg _ (congrArg₂ _ (int_102.Sub.gradient_one_eq_self _).symm (int_102.Sub.gradient_one_eq_self _).symm)
theorem theta_trace_to_real_eq_sub {x x' : configuration_space N} (hx : Q x) (hx' : Q x') (hf : EquivariantRadialContraction Q f) (ϑ : ℝ) :
    (R.T.rel (R.U x) (R.T.exists_uniform_valuation_bound_of_is_algebraic (-ϑ) (R.U x'))).toReal = f (DerivationEmbeddingInvariance.exi_114 x x' ϑ) - ϑ := by
  have := R.sup_has_finite_projection_action hx hx' 0 ϑ
  rw [neg_zero, Closed_1.zero_stage_eq_self (R.mem x hx)] at this
  rw [Closed_1.rel_to_real_eq_sub (R.first_component_mem_matrix_space hx) (Closed_1.transform_mem_of_mem _ (R.first_component_mem_matrix_space hx')), this, R.shifted_chart_density_eq_parameter hx' hf]
  rfl
private theorem relative_value_radial_contraction {x x' : configuration_space N} (hx : Q x) (hx' : Q x') (hf : EquivariantRadialContraction Q f) (r : ℝ) :
    Con_101.rel (⟨_, R.first_component_mem_matrix_space hx⟩ : R.T.L Unit) (ShiftedValuedLattice.shift r ⟨_, R.first_component_mem_matrix_space hx'⟩) = f (DerivationEmbeddingInvariance.exi_114 x x' r) - r := by
  have e : (ShiftedValuedLattice.shift r ⟨_, R.first_component_mem_matrix_space hx'⟩ : R.T.L Unit) = ⟨_, Closed_1.transform_mem_of_mem (-r) (R.first_component_mem_matrix_space hx')⟩ :=
    Subtype.ext ((R.T.matrix_family_identity (-r) ⟨_, R.first_component_mem_matrix_space hx'⟩).trans (by rw [neg_neg]; rfl)).symm
  have := Con_101.sym_101 (⟨_, R.first_component_mem_matrix_space hx⟩ : R.T.L Unit) ⟨_, Closed_1.transform_mem_of_mem (-r) (R.first_component_mem_matrix_space hx')⟩
  rw [← R.theta_trace_to_real_eq_sub hx hx' hf, Closed_1.rel_to_real_eq_sub (R.first_component_mem_matrix_space hx) (Closed_1.transform_mem_of_mem _ (R.first_component_mem_matrix_space hx')), e, Con_101.rel]
  exact sub_eq_sub_iff_add_eq_add.2 this.symm
private theorem shifted_lattice_valuation_relation {x x' : configuration_space N} (hx : Q x) (hx' : Q x') (hf : EquivariantRadialContraction Q f) {d : ℝ}
    (h : ∀ r, f (DerivationEmbeddingInvariance.exi_114 x x' r) - r ≤ scale_threshold_1 d r) : IntegrableOn (fun r =>
      Con_101.rel (⟨_, R.first_component_mem_matrix_space hx⟩ : R.T.L Unit) (ShiftedValuedLattice.shift r ⟨_, R.first_component_mem_matrix_space hx'⟩)) (Set.Ioi 0) := by
  simp only [R.relative_value_radial_contraction hx hx' hf]
  refine integrable_on_of_le_threshold (fun r r' hr => ?_) (fun r => sub_nonneg.2 (hf.le_uniform_trace_value hx hx' r)) h
  simp only [← R.theta_trace_to_real_eq_sub hx hx' hf]
  exact ENNReal.toReal_mono (Closed_1.relation_ne_top_1 (R.first_component_mem_matrix_space hx) (Closed_1.transform_mem_of_mem _ (R.first_component_mem_matrix_space hx')))
    (R.T.rel_antitone_right_1 _ (Closed_1.span_power_bound_antitone_1 (neg_le_neg hr) (R.mem x' hx')))
include hQ in
theorem exists_configuration_point_lift (hf : EquivariantRadialContraction Q f)
    (hp : ∀ I x x' ϑ, Q x → Q x' → configuration_space.agree_on_finset I x x' →
      f (DerivationEmbeddingInvariance.exi_114 x x' ϑ) ≤ ϑ + scale_threshold_1 (configuration_space.configuration_dist I x x') ϑ) {x : configuration_space N} (hx : Q x) :
    ∃ n : R.T.X, n.pt.1 = R.U x ∧ R.T.toCommensurableSublatticeFamily.compact_chart_density_gluing (R.U x) = 0 := by
  have e : (ShiftedValuedLattice.base : R.T.L Unit) = ⟨_, R.first_component_mem_matrix_space hQ.zero⟩ :=
    Subtype.ext ((int_102.Sub.pow_unit_1 _).trans R.U_zero.symm)
  refine ⟨⟨⟨_, R.first_component_mem_matrix_space hx⟩, fun s hs => ?_, ?_, ?_⟩, rfl, ?_⟩
  · have := Closed_1.span_power_bound_antitone_1 (neg_nonpos.2 hs) (R.mem x hx)
    rwa [Closed_1.zero_stage_eq_self (R.mem x hx), R.T.matrix_family_identity (-s) ⟨_, R.first_component_mem_matrix_space hx⟩, neg_neg] at this
  · exact e ▸ R.shifted_lattice_valuation_relation hx hQ.zero hf fun r => (hQ.bound_of_finite_agreement hp hx r).1
  · exact e ▸ R.shifted_lattice_valuation_relation hQ.zero hx hf fun r => (hQ.bound_of_finite_agreement hp hx r).2
  · simpa only [neg_zero, Closed_1.zero_stage_eq_self (R.mem x hx)] using R.shifted_chart_density_eq_parameter hx hf 0
include hQ in
theorem projective_sequence_ultrafilter_bound (h : IntegralProjectiveFamily Q J Δ) (hf : DominatedFunctional Q J f) {x : configuration_space N} (hx : Q x) :
    ∃ n : R.T.X, n.pt.1 = R.U x ∧ R.T.toCommensurableSublatticeFamily.compact_chart_density_gluing (R.U x) = 0 :=
  R.exists_configuration_point_lift hQ hf.exists_bihomogeneous_coordinates (hf.gaussian_pair_bound h) hx
include hQ in
private theorem specialized_matrix_recovers_value {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : DerivationEmbeddingInvariance N ρ κ)
    (hx : ∀ i, Q (s.x i)) (φ : ℝ) :
    R.T.toCommensurableSublatticeFamily.compact_chart_density_gluing (R.T.exists_group_factorization φ (int_102.Sub.is_unit_of_specialized_block_matrix s.v fun i => R.T.exists_uniform_valuation_bound_of_is_algebraic (-s.β i) (R.U (s.x i)))) = f (s.exists_group_factorization φ) := by
  rw [← R.value _ (DerivationEmbeddingInvariance.normalized_gap_basis_of_theta_relations hQ.zero hx φ), Closed_1.exists_group_factorization, Closed_1.transform_pow _ (R.U_zero ▸ R.mem _ hQ.zero),
    ← int_102.Sub.identity_block_eq_power, ← int_102.Sub.block_specialization_sup]
  congr 2
  funext i
  cases i <;> simp [DerivationEmbeddingInvariance.exists_group_factorization, R.U_zero]
include hQ in
theorem matrix_expansion_comparison {infinite_place_bounds_1 : Type} (x x' : infinite_place_bounds_1 → configuration_space N) (hx : ∀ a, Q (x a)) (hx' : ∀ a, Q (x' a))
    (z : ∃ a, x a = configuration_space.exists_bounded_local_ideal_expansion ∧ x' a = configuration_space.exists_bounded_local_ideal_expansion) (c : ℝ)
    (e : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (a : κ → infinite_place_bounds_1) (β : κ → ℝ),
      integer_matrix_condition_4 v → f ⟨v, fun i => x' (a i), fun i => c * β i⟩ = c * f ⟨v, fun i => x (a i), β⟩) (hc : 0 < c)
    {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (wed_100 : matrix_row_condition v) (a : κ → infinite_place_bounds_1) (β : κ → ℝ) :
    R.T.toCommensurableSublatticeFamily.compact_chart_density_gluing (int_102.Sub.is_unit_of_specialized_block_matrix v fun i => R.T.exists_uniform_valuation_bound_of_is_algebraic (c * β i) (R.U (x' (a i)))) =
      c * R.T.toCommensurableSublatticeFamily.compact_chart_density_gluing (int_102.Sub.is_unit_of_specialized_block_matrix v fun i => R.T.exists_uniform_valuation_bound_of_is_algebraic (β i) (R.U (x (a i)))) := by
  classical
  obtain ⟨a₀, h₀, h₀'⟩ := z
  have hL := R.T.toCommensurableSublatticeFamily.matrix_image_mem wed_100 fun i => Closed_1.transform_mem_of_mem (β i) (R.first_component_mem_matrix_space (hx (a i)))
  have hL' := R.T.toCommensurableSublatticeFamily.matrix_image_mem wed_100 fun i => Closed_1.transform_mem_of_mem (c * β i) (R.first_component_mem_matrix_space (hx' (a i)))
  refine tendsto_nhds_unique ((Closed_1.tendsto_chart_density hL').comp (tendsto_id.const_mul_atTop hc))
    (((Closed_1.tendsto_chart_density hL).const_mul c).congr fun φ => ?_)
  have h₁ := R.specialized_matrix_recovers_value hQ ⟨v, fun i => x (a i), fun i => -β i⟩ (fun i => hx _) φ
  have h₂ := R.specialized_matrix_recovers_value hQ ⟨v, fun i => x' (a i), fun i => -(c * β i)⟩ (fun i => hx' _) (c * φ)
  have h₃ := e (Matrix.fromCols v 1) (Sum.elim a fun _ => a₀) (Sum.elim (fun i => -β i) fun _ => -φ)
    (DerivationEmbeddingInvariance.normalized_gap_basis_of_theta_relations (s := ⟨v, fun i => x (a i), β⟩) hQ.zero (fun i => hx _) φ).2
  simp only [neg_neg] at h₁ h₂
  simp only [Function.comp_apply, id, h₁, h₂, DerivationEmbeddingInvariance.exists_group_factorization]
  convert h₃.symm using 5 with i i i <;> cases i <;> simp [h₀, h₀']
include hQ in
theorem base_preserving_action_on_lattice (hf : EquivariantRadialContraction Q f) :
    ∃ a : R.T.AdmissibleSubobjectAction (configuration_permutation_subgroup N), ∀ (g : configuration_permutation_subgroup N) x, Q x → a.app g (R.U x) = R.U (x.move g.1) := by
  obtain ⟨a, ha⟩ := R.T.base_preserving_action_on_lattice _ R.gen
    (fun (g : configuration_permutation_subgroup N) (p : {x // Q x} × ℝ) => (⟨p.1.1.move g.1, hQ.move p.1.2 g.2⟩, p.2)) (fun _ => rfl)
    (fun _ _ _ => rfl)
    (fun g _ _ _ _ v α wed_100 => by
      simpa only [one_mul] using R.matrix_expansion_comparison hQ (fun p : {x // Q x} => p.1) (fun p => p.1.move g.1)
        (fun p => p.2) (fun p => hQ.move p.2 g.2) ⟨⟨_, hQ.zero⟩, rfl, configuration_space.move_base_configuration _⟩ 1
        (fun v a β wed_100 => by
          simpa only [one_mul] using! hf.move ⟨v, fun i => (a i).1, β⟩ g.1 ⟨fun i => (a i).2, wed_100⟩ g.2)
        one_pos v wed_100 (fun i => (α i).1) fun i => (α i).2)
    ⟨(⟨_, hQ.zero⟩, 0), (Closed_1.zero_stage_eq_self (R.mem _ hQ.zero)).trans R.U_zero, fun g => by
      simp only [configuration_space.move_base_configuration]
      exact (Closed_1.zero_stage_eq_self (R.mem _ hQ.zero)).trans R.U_zero⟩
    fun t p => ⟨(p.1, t + p.2), Closed_1.matrix_pow_prod_add_single _ _ (R.mem _ p.1.2),
      fun g => Closed_1.matrix_pow_prod_add_single _ _ (R.mem _ (hQ.move p.1.2 g.2))⟩
  refine ⟨a, fun g x hx => ?_⟩
  simpa only [Closed_1.zero_stage_eq_self (R.mem _ hx), Closed_1.zero_stage_eq_self (R.mem _ (hQ.move hx g.2))] using ha g (⟨x, hx⟩, 0)

section Scalar
variable {q : ℤ} {t : ℝ}
  (H : ∀ s : DerivationEmbeddingInvariance N Unit Bool, s.theta_value_entry_nonvanishing Q → (s.invariant_of_normalized_gap_basis true q t).theta_value_entry_nonvanishing Q → f (s.invariant_of_normalized_gap_basis true q t) = f s)
include H
private theorem shifted_join_chart_density {x x' : configuration_space N} (hx : Q x) (hx' : Q x') (β β' : ℝ) :
    R.T.toCommensurableSublatticeFamily.compact_chart_density_gluing (R.T.exists_uniform_valuation_bound_of_is_algebraic (-β) (R.U x) ⊔ (R.T.exists_uniform_valuation_bound_of_is_algebraic (-(β' + t)) (R.U x')).smul q) =
      R.T.toCommensurableSublatticeFamily.compact_chart_density_gluing (R.T.exists_uniform_valuation_bound_of_is_algebraic (-β) (R.U x) ⊔ R.T.exists_uniform_valuation_bound_of_is_algebraic (-β') (R.U x')) := by
  have hs := DerivationEmbeddingInvariance.normalized_gap_basis_of_configurations hx hx' β β'
  have hs' : ((DerivationEmbeddingInvariance.exists_rescaled_parameter_bounds x β x' β').invariant_of_normalized_gap_basis true q t).theta_value_entry_nonvanishing Q := ⟨hs.1, fun _ => ⟨false, fun _ => rfl⟩⟩
  rw [R.sup_has_finite_projection_action hx hx', ← H _ hs hs', ← R.value _ hs', int_102.Sub.gradient_estimate_sup, int_102.Sub.smul_eq_cast_mul_vec, ← int_102.Sub.unit_gradient_eq_scalar_matrix_map]
  simp [DerivationEmbeddingInvariance.invariant_of_normalized_gap_basis, DerivationEmbeddingInvariance.exists_rescaled_parameter_bounds, int_102.Sub.gradient_one_eq_self]
include hQ
private theorem matrix_norm_scaling_of_constraint {x : configuration_space N} (hx : Q x) : R.T.MatrixNormScaling q t (R.U x) := by
  have hC := R.mem x hx
  have hL := R.first_component_mem_matrix_space hx
  have hA := Closed_1.integer_smul_mem q (R.T.iterate_mem_ratio_closure (-t) _ hC)
  have h₁ : (R.T.exists_uniform_valuation_bound_of_is_algebraic (-t) (R.U x)).smul q ≤ R.U x := by
    have e := R.shifted_join_chart_density H hx hx 0 0
    rw [neg_zero, zero_add, Closed_1.zero_stage_eq_self hC, sup_idem, sup_comm] at e
    exact le_sup_left.trans (Closed_1.eq_of_chart_density_le hL
      (R.T.map_sup_mem _ _ (Closed_1.transform_mem_of_mem _ hL) _ hL) le_sup_right e.le).ge
  have h₂ : R.U x ≤ (R.T.exists_uniform_valuation_bound_of_is_algebraic (-t) (R.U x)).smul q := Closed_1.le_of_forall_le_sup hC hA fun φ => by
    have e := R.shifted_join_chart_density H hQ.zero hx (-φ) 0
    rw [neg_neg, neg_zero, zero_add, Closed_1.zero_stage_eq_self hC, R.U_zero, ← int_102.Sub.pow_unit_1 R.T.o, sup_comm,
      sup_comm _ (R.U x)] at e
    exact le_sup_left.trans (Closed_1.eq_of_chart_density_le (Closed_1.transform_mem_of_mem_1 φ hA) (Closed_1.transform_mem_of_mem_1 φ hC)
      (sup_le_sup_right h₁ _) e.ge).ge
  refine ⟨hC, ?_⟩
  nth_rw 2 [le_antisymm h₂ h₁]
  rw [Closed_1.span_power_bound_scales _ _ (R.T.iterate_mem_ratio_closure _ _ hC), ← Closed_1.matrix_pow_prod_add_single _ _ hC, add_neg_cancel, Closed_1.zero_stage_eq_self hC]
private theorem smul_eq_filtration_shift {ι : Type} [Fintype ι] {S : R.T.Sub ι} (hS : S ∈ R.T.C ι) : S.smul q = R.T.exists_uniform_valuation_bound_of_is_algebraic t S :=
  ((R.U_zero ▸ R.matrix_norm_scaling_of_constraint hQ H hQ.zero : R.T.MatrixNormScaling q t R.T.o).matrix_norm_scaling_of_mem_c R.gen
    (fun p => (R.matrix_norm_scaling_of_constraint hQ H p.1.2).exists_uniform_valuation_bound_of_is_algebraic p.2) hS).eq
end Scalar
end ClosedConfigurationModel
theorem ClosedConfigurationModel.prime_condition_of_integral_family {ℓ : ℕ} (hℓ : ℓ.Prime) (R : ClosedConfigurationModel Q (Δ ℓ)) (hQ : ConfigurationCone Q) (h : IntegralProjectiveFamily Q J Δ) :
    R.T.matrix_measure_condition ℓ :=
  Closed_1.matrix_measure_of_prime (fun _ hS => R.smul_eq_filtration_shift hQ (fun s => h.prime_family_compatible_of_local.prime ℓ hℓ s true) hS) hℓ
theorem ClosedConfigurationModel.projective_family_criterion (R : ClosedConfigurationModel Q J) (hQ : ConfigurationCone Q) (h : IntegralProjectiveFamily Q J Δ) : R.T.homogeneous_degree_condition := by
  intro ι _ _ S hS q hq
  rw [← int_102.Sub.smul_eq_cast_mul_vec, R.smul_eq_filtration_shift hQ (fun s => h.unit s true q hq) hS, Closed_1.zero_stage_eq_self hS]
set_option linter.unusedVariables false in
theorem DominatedFunctional.functional_sub_le_of_replacement (hQ : ConfigurationCone Q) (h : IntegralProjectiveFamily Q J Δ) (hf : DominatedFunctional Q J f) {ρ κ : Type} [Fintype ρ]
    [DecidableEq ρ] [Fintype κ] (s : DerivationEmbeddingInvariance N ρ κ) (x' : κ → configuration_space N) (hs : s.theta_value_entry_nonvanishing Q) (hx' : ∀ i, Q (x' i)) :
    f s - f ⟨s.v, x', s.β⟩ ≤ ∑ i, J (DerivationEmbeddingInvariance.exi_114 (s.x i) (x' i) 0) := by
  have := hf.exists_bihomogeneous_coordinates.rescaled_parameter_error (s := ⟨s.v, x', s.β⟩) ⟨hx', hs.2⟩ hs.1 s.β
  refine sub_le_iff_le_add'.2 (this.trans (add_le_add le_rfl (Finset.sum_le_sum fun i _ => ?_)))
  rw [hf.exists_bihomogeneous_coordinates.rescaled_parameter_symmetry (hx' i) (hs.1 i), hf.exists_bihomogeneous_coordinates.translate_difference_eq (hs.1 i) (hx' i), sub_self, add_sub_cancel_right]
  exact hf.le _ (DerivationEmbeddingInvariance.normalized_gap_basis_of_configurations (hs.1 i) (hx' i) _ _)

end Ari_102
