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
  ⟨DominatedFunctional.closed_configuration_of_witnesses (hf.weighted_witness_shift_action hQ h).exists_uniform_witt_bound_2.some⟩

namespace ClosedConfigurationModel
variable (R : ClosedConfigurationModel Q f) (hQ : ConfigurationCone Q)
theorem first_component_mem_matrix_space {x : configuration_space N} (hx : Q x) : R.U x ∈ R.T.L Unit := by
  simpa only [Closed_1.zero_stage_eq_self (R.mem x hx)] using R.gen.1 (⟨x, hx⟩, 0)
private theorem shifted_chart_density_eq_parameter {x : configuration_space N} (hx : Q x) (hf : EquivariantRadialContraction Q f) (ϑ : ℝ) :
    R.T.toCommensurableSublatticeFamily.compact_chart_density_gluing (R.T.exists_uniform_valuation_bound_of_is_algebraic (-ϑ) (R.U x)) = ϑ := by
  simpa [DerivationEmbeddingInvariance.exists_rational_shift_diagonal, int_102.Sub.specialized_block_unit_eq] using (R.value (DerivationEmbeddingInvariance.exists_rational_shift_diagonal (fun _ : Unit => x) fun _ => ϑ)
    (DerivationEmbeddingInvariance.normalized_gap_basis_of_forall (fun _ => hx) _)).trans (hf.diag _ _ fun _ => hx)
private theorem sup_has_finite_projection_action {x x' : configuration_space N} (hx : Q x) (hx' : Q x') (β β' : ℝ) :
    R.T.toCommensurableSublatticeFamily.compact_chart_density_gluing (R.T.exists_uniform_valuation_bound_of_is_algebraic (-β) (R.U x) ⊔ R.T.exists_uniform_valuation_bound_of_is_algebraic (-β') (R.U x')) = f (DerivationEmbeddingInvariance.exists_rescaled_parameter_bounds x β x' β') := by
  rw [← R.value _ (DerivationEmbeddingInvariance.normalized_gap_basis_of_configurations hx hx' β β'), int_102.Sub.gradient_estimate_sup]
  simp [DerivationEmbeddingInvariance.exists_rescaled_parameter_bounds, int_102.Sub.gradient_one_eq_self]
theorem theta_trace_to_real_eq_sub {x x' : configuration_space N} (hx : Q x) (hx' : Q x') (hf : EquivariantRadialContraction Q f) (ϑ : ℝ) :
    (R.T.rel (R.U x) (R.T.exists_uniform_valuation_bound_of_is_algebraic (-ϑ) (R.U x'))).toReal = f (DerivationEmbeddingInvariance.exi_114 x x' ϑ) - ϑ := by
  have e := R.sup_has_finite_projection_action hx hx' 0 ϑ
  rw [neg_zero, Closed_1.zero_stage_eq_self (R.mem x hx), hf.translate_difference_eq hx hx', sub_zero, add_zero] at e
  rw [Closed_1.rel_to_real_eq_sub (R.first_component_mem_matrix_space hx) (Closed_1.transform_mem_of_mem _ (R.first_component_mem_matrix_space hx')), e, R.shifted_chart_density_eq_parameter hx' hf]
private theorem shift_first_component {x : configuration_space N} (hx : Q x) (s : ℝ) :
    (ShiftedValuedLattice.shift s (⟨_, R.first_component_mem_matrix_space hx⟩ : R.T.L Unit)).1 = R.T.exists_uniform_valuation_bound_of_is_algebraic (-s) (R.U x) := by
  have e := R.T.matrix_family_identity (-s) ⟨_, R.first_component_mem_matrix_space hx⟩
  rw [neg_neg] at e
  exact e.symm
private theorem endpoint_residue_estimate {x : configuration_space N} (hx : Q x) {s : ℝ} (hs : 0 ≤ s) :
    (⟨_, R.first_component_mem_matrix_space hx⟩ : R.T.L Unit) ≤ ShiftedValuedLattice.shift s ⟨_, R.first_component_mem_matrix_space hx⟩ := by
  exact ((Closed_1.zero_stage_eq_self (R.mem x hx)).symm.le.trans (Closed_1.span_power_bound_antitone_1 (neg_nonpos.2 hs) (R.mem x hx))).trans
    (R.shift_first_component hx s).ge
private theorem relative_value_radial_contraction {x x' : configuration_space N} (hx : Q x) (hx' : Q x') (hf : EquivariantRadialContraction Q f) (r : ℝ) :
    Con_101.rel (⟨_, R.first_component_mem_matrix_space hx⟩ : R.T.L Unit) (ShiftedValuedLattice.shift r ⟨_, R.first_component_mem_matrix_space hx'⟩) = f (DerivationEmbeddingInvariance.exi_114 x x' r) - r := by
  have m := CommensurableSublatticeFamily.sup_inf_measure_identity (⟨_, R.first_component_mem_matrix_space hx⟩ : R.T.L Unit) (ShiftedValuedLattice.shift r ⟨_, R.first_component_mem_matrix_space hx'⟩)
  have e := R.theta_trace_to_real_eq_sub hx hx' hf r
  rw [Closed_1.rel_to_real_eq_sub (R.first_component_mem_matrix_space hx) (Closed_1.transform_mem_of_mem _ (R.first_component_mem_matrix_space hx'))] at e
  simp only [Sublattice.coe_sup, Sublattice.coe_inf, R.shift_first_component hx'] at m
  change R.T.toCommensurableSublatticeFamily.compact_chart_density_gluing (R.U x) - R.T.toCommensurableSublatticeFamily.compact_chart_density_gluing (R.U x ⊓ (ShiftedValuedLattice.shift r _ : R.T.L Unit).1) = _
  rw [R.shift_first_component hx']
  linarith
private theorem shifted_lattice_valuation_relation {x x' : configuration_space N} (hx : Q x) (hx' : Q x') (hf : EquivariantRadialContraction Q f) {d : ℝ}
    (h : ∀ r, f (DerivationEmbeddingInvariance.exi_114 x x' r) - r ≤ scale_threshold_1 d r) : IntegrableOn (fun r =>
      Con_101.rel (⟨_, R.first_component_mem_matrix_space hx⟩ : R.T.L Unit) (ShiftedValuedLattice.shift r ⟨_, R.first_component_mem_matrix_space hx'⟩)) (Set.Ioi 0) := by
  refine integrable_on_of_le_threshold (fun r r' hr => ?_) (fun r => ?_) (d := d) fun r => ?_
  · refine sub_le_sub_left (Con_101.val_mono (inf_le_inf_left _ ?_)) _
    rw [show r' = r + (r' - r) by ring, ShiftedValuedLattice.shift_add]
    exact (ShiftedValuedLattice.shift r).monotone (R.endpoint_residue_estimate hx' (sub_nonneg.2 hr))
  · exact sub_nonneg.2 (Con_101.val_mono inf_le_left)
  · exact (R.relative_value_radial_contraction hx hx' hf r).trans_le (h r)
include hQ in
theorem exists_configuration_point_lift (hf : EquivariantRadialContraction Q f)
    (hp : ∀ I x x' ϑ, Q x → Q x' → configuration_space.agree_on_finset I x x' →
      f (DerivationEmbeddingInvariance.exi_114 x x' ϑ) ≤ ϑ + scale_threshold_1 (configuration_space.configuration_dist I x x') ϑ) {x : configuration_space N} (hx : Q x) :
    ∃ n : R.T.X, n.pt.1 = R.U x ∧ R.T.toCommensurableSublatticeFamily.compact_chart_density_gluing (R.U x) = 0 := by
  have hb : (ShiftedValuedLattice.base : R.T.L Unit) = ⟨_, R.first_component_mem_matrix_space hQ.zero⟩ :=
    Subtype.ext ((int_102.Sub.pow_unit_1 R.T.o).trans R.U_zero.symm)
  refine ⟨⟨⟨_, R.first_component_mem_matrix_space hx⟩, fun s hs => R.endpoint_residue_estimate hx hs, ?_, ?_⟩, rfl, ?_⟩
  · exact hb ▸ R.shifted_lattice_valuation_relation hx hQ.zero hf fun r => (hQ.bound_of_finite_agreement hp hx r).1
  · exact hb ▸ R.shifted_lattice_valuation_relation hQ.zero hx hf fun r => (hQ.bound_of_finite_agreement hp hx r).2
  · simpa [Closed_1.zero_stage_eq_self (R.mem x hx)] using R.shifted_chart_density_eq_parameter hx hf 0
include hQ in
theorem projective_sequence_ultrafilter_bound (h : IntegralProjectiveFamily Q J Δ) (hf : DominatedFunctional Q J f) {x : configuration_space N} (hx : Q x) :
    ∃ n : R.T.X, n.pt.1 = R.U x ∧ R.T.toCommensurableSublatticeFamily.compact_chart_density_gluing (R.U x) = 0 :=
  R.exists_configuration_point_lift hQ hf.exists_bihomogeneous_coordinates (fun I x x' ϑ => DominatedFunctional.gaussian_pair_bound h hf I x x' ϑ) hx
include hQ in
private theorem specialized_matrix_recovers_value {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : DerivationEmbeddingInvariance N ρ κ)
    (hx : ∀ i, Q (s.x i)) (φ : ℝ) :
    R.T.toCommensurableSublatticeFamily.compact_chart_density_gluing (R.T.exists_group_factorization φ (int_102.Sub.is_unit_of_specialized_block_matrix s.v fun i => R.T.exists_uniform_valuation_bound_of_is_algebraic (-s.β i) (R.U (s.x i)))) = f (s.exists_group_factorization φ) := by
  rw [← R.value _ (DerivationEmbeddingInvariance.normalized_gap_basis_of_theta_relations hQ.zero hx φ)]
  have e : (fun i => R.T.exists_uniform_valuation_bound_of_is_algebraic (-(s.exists_group_factorization φ).β i) (R.U ((s.exists_group_factorization φ).x i))) =
      Sum.elim (fun i => R.T.exists_uniform_valuation_bound_of_is_algebraic (-s.β i) (R.U (s.x i))) fun _ => R.T.exists_uniform_valuation_bound_of_is_algebraic φ R.T.o := by
    funext i; rcases i with i | i <;> simp [DerivationEmbeddingInvariance.exists_group_factorization, R.U_zero]
  rw [e, show (s.exists_group_factorization φ).v = Matrix.fromCols s.v 1 from rfl, int_102.Sub.block_specialization_sup, int_102.Sub.identity_block_eq_power, Closed_1.exists_group_factorization,
    Closed_1.transform_pow _ (R.U_zero ▸ R.mem _ hQ.zero)]
include hQ in
theorem matrix_expansion_comparison {infinite_place_bounds_1 : Type} (x x' : infinite_place_bounds_1 → configuration_space N) (hx : ∀ a, Q (x a)) (hx' : ∀ a, Q (x' a))
    (z : ∃ a, x a = configuration_space.exists_bounded_local_ideal_expansion ∧ x' a = configuration_space.exists_bounded_local_ideal_expansion) (c : ℝ)
    (e : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (a : κ → infinite_place_bounds_1) (β : κ → ℝ),
      integer_matrix_condition_4 v → f ⟨v, fun i => x' (a i), fun i => c * β i⟩ = c * f ⟨v, fun i => x (a i), β⟩) (hc : 0 < c)
    {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (wed_100 : matrix_row_condition v) (a : κ → infinite_place_bounds_1) (β : κ → ℝ) :
    R.T.toCommensurableSublatticeFamily.compact_chart_density_gluing (int_102.Sub.is_unit_of_specialized_block_matrix v fun i => R.T.exists_uniform_valuation_bound_of_is_algebraic (c * β i) (R.U (x' (a i)))) =
      c * R.T.toCommensurableSublatticeFamily.compact_chart_density_gluing (int_102.Sub.is_unit_of_specialized_block_matrix v fun i => R.T.exists_uniform_valuation_bound_of_is_algebraic (β i) (R.U (x (a i)))) := by
  classical
  obtain ⟨z, hz, hz'⟩ := z
  have mem : ∀ (y : infinite_place_bounds_1 → configuration_space N), (∀ a, Q (y a)) → ∀ γ : κ → ℝ,
      int_102.Sub.is_unit_of_specialized_block_matrix v (fun i => R.T.exists_uniform_valuation_bound_of_is_algebraic (γ i) (R.U (y (a i)))) ∈ R.T.L ρ := fun y hy γ =>
    R.T.toCommensurableSublatticeFamily.matrix_image_mem wed_100 fun i => Closed_1.transform_mem_of_mem _ (R.first_component_mem_matrix_space (hy _))
  have key : ∀ φ, R.T.toCommensurableSublatticeFamily.compact_chart_density_gluing (R.T.exists_group_factorization (c * φ) (int_102.Sub.is_unit_of_specialized_block_matrix v fun i => R.T.exists_uniform_valuation_bound_of_is_algebraic (c * β i) (R.U (x' (a i))))) =
      c * R.T.toCommensurableSublatticeFamily.compact_chart_density_gluing (R.T.exists_group_factorization φ (int_102.Sub.is_unit_of_specialized_block_matrix v fun i => R.T.exists_uniform_valuation_bound_of_is_algebraic (β i) (R.U (x (a i))))) := fun φ => by
    have h₁ := R.specialized_matrix_recovers_value hQ ⟨v, fun i => x' (a i), fun i => -(c * β i)⟩ (fun i => hx' _) (c * φ)
    have h₂ := R.specialized_matrix_recovers_value hQ ⟨v, fun i => x (a i), fun i => -β i⟩ (fun i => hx _) φ
    simp only [neg_neg] at h₁ h₂
    rw [h₁, h₂]
    have u : integer_matrix_condition_4 (Matrix.fromCols v (1 : Matrix ρ ρ ℤ)) := fun j => ⟨Sum.inr j, fun j' => by
      simp [Matrix.one_apply]⟩
    simp only [DerivationEmbeddingInvariance.exists_group_factorization]
    convert e _ (Sum.elim a fun _ => z) (Sum.elim (fun i => -β i) fun _ => -φ) u using 3 <;>
      (try simp only [DerivationEmbeddingInvariance.mk.injEq, true_and, and_true]) <;> funext i <;> rcases i with i | i <;> simp [hz, hz']
  refine tendsto_nhds_unique (((Closed_1.tendsto_chart_density (mem x' hx' _)).comp
    (tendsto_id.const_mul_atTop hc)).congr key) ((Closed_1.tendsto_chart_density (mem x hx _)).const_mul c)
include hQ in
theorem base_preserving_action_on_lattice (hf : EquivariantRadialContraction Q f) :
    ∃ a : R.T.AdmissibleSubobjectAction (configuration_permutation_subgroup N), ∀ (g : configuration_permutation_subgroup N) x, Q x → a.app g (R.U x) = R.U (x.move g.1) := by
  classical
  have ho : R.T.o ∈ R.T.C Unit := R.U_zero ▸ R.mem _ hQ.zero
  have hq : ∀ o : Option {x // Q x}, Q (o.elim configuration_space.exists_bounded_local_ideal_expansion Subtype.val) := fun o => by
    cases o <;> simp [hQ.zero, Subtype.prop]
  obtain ⟨a, ha⟩ := R.T.base_preserving_action_on_lattice _ R.gen (Γ := configuration_permutation_subgroup N)
    (fun g p => (⟨p.1.1.move g.1, hQ.move p.1.2 g.2⟩, p.2)) (fun p => by simp [configuration_space.move_one])
    (fun g h p => by simp [configuration_space.move_mul]) (fun g ρ κ _ _ v p wed_100 => by
      simpa using R.matrix_expansion_comparison hQ (fun o : Option {x // Q x} => o.elim configuration_space.exists_bounded_local_ideal_expansion Subtype.val)
        (fun o => (o.elim configuration_space.exists_bounded_local_ideal_expansion Subtype.val).move g.1) hq (fun o => hQ.move (hq o) g.2)
        ⟨none, rfl, configuration_space.move_base_configuration _⟩ 1 (fun w b γ hw => by
          simp only [one_mul]
          exact hf.move ⟨w, _, γ⟩ g.1 ⟨fun i => hq (b i), hw⟩ g.2)
        one_pos v wed_100 (fun i => some (p i).1) fun i => (p i).2)
    ⟨(⟨configuration_space.exists_bounded_local_ideal_expansion, hQ.zero⟩, 0), by simp [R.U_zero, Closed_1.zero_stage_eq_self ho], fun g => by
      simp [configuration_space.move_base_configuration, R.U_zero, Closed_1.zero_stage_eq_self ho]⟩
    (fun t p => ⟨(p.1, t + p.2), Closed_1.matrix_pow_prod_add_single _ _ (R.mem _ p.1.2),
      fun g => Closed_1.matrix_pow_prod_add_single _ _ (R.mem _ (hQ.move p.1.2 g.2))⟩)
  exact ⟨a, fun g x hx => by
    simpa [Closed_1.zero_stage_eq_self (R.mem _ hx), Closed_1.zero_stage_eq_self (R.mem _ (hQ.move hx g.2))] using ha g (⟨x, hx⟩, 0)⟩
section Scalar
variable {q : ℤ} {t : ℝ}
  (H : ∀ s : DerivationEmbeddingInvariance N Unit Bool, s.theta_value_entry_nonvanishing Q → (s.invariant_of_normalized_gap_basis true q t).theta_value_entry_nonvanishing Q → f (s.invariant_of_normalized_gap_basis true q t) = f s)
include H
include hQ
private theorem shifted_join_chart_density {x x' : configuration_space N} (hx : Q x) (hx' : Q x') (β β' : ℝ) :
    R.T.toCommensurableSublatticeFamily.compact_chart_density_gluing (R.T.exists_uniform_valuation_bound_of_is_algebraic (-β) (R.U x) ⊔ (R.T.exists_uniform_valuation_bound_of_is_algebraic (-(β' + t)) (R.U x')).smul q) =
      R.T.toCommensurableSublatticeFamily.compact_chart_density_gluing (R.T.exists_uniform_valuation_bound_of_is_algebraic (-β) (R.U x) ⊔ R.T.exists_uniform_valuation_bound_of_is_algebraic (-β') (R.U x')) := by
  have wed_100 : ((DerivationEmbeddingInvariance.exists_rescaled_parameter_bounds x β x' β').invariant_of_normalized_gap_basis true q t).theta_value_entry_nonvanishing Q :=
    ⟨fun b => by cases b <;> simpa [DerivationEmbeddingInvariance.invariant_of_normalized_gap_basis, DerivationEmbeddingInvariance.exists_rescaled_parameter_bounds], fun _ => ⟨false, fun _ => by simp [DerivationEmbeddingInvariance.invariant_of_normalized_gap_basis, DerivationEmbeddingInvariance.exists_rescaled_parameter_bounds]⟩⟩
  rw [R.sup_has_finite_projection_action hx hx', ← H _ (DerivationEmbeddingInvariance.normalized_gap_basis_of_configurations hx hx' β β') wed_100, ← R.value _ wed_100, int_102.Sub.gradient_estimate_sup]
  simp [DerivationEmbeddingInvariance.invariant_of_normalized_gap_basis, DerivationEmbeddingInvariance.exists_rescaled_parameter_bounds, int_102.Sub.gradient_one_eq_self, int_102.Sub.unit_gradient_eq_scalar_matrix_map, int_102.Sub.smul_eq_cast_mul_vec]
private theorem matrix_norm_scaling_of_constraint {x : configuration_space N} (hx : Q x) : R.T.MatrixNormScaling q t (R.U x) := by
  have hU := R.mem x hx
  have hA : (R.T.exists_uniform_valuation_bound_of_is_algebraic (-t) (R.U x)).smul q ∈ R.T.C Unit := Closed_1.integer_smul_mem q (R.T.iterate_mem_ratio_closure _ _ hU)
  have le : (R.T.exists_uniform_valuation_bound_of_is_algebraic (-t) (R.U x)).smul q ≤ R.U x := by
    have v := R.shifted_join_chart_density hQ H hx hx 0 0
    simp only [neg_zero, zero_add, Closed_1.zero_stage_eq_self hU, sup_idem] at v
    have hAB : R.U x ⊔ (R.T.exists_uniform_valuation_bound_of_is_algebraic (-t) (R.U x)).smul q ∈ R.T.L Unit := by
      rw [sup_comm, int_102.Sub.smul_eq_cast_mul_vec]
      exact R.T.map_sup_mem _ _ (Closed_1.transform_mem_of_mem _ (R.first_component_mem_matrix_space hx)) _ (R.first_component_mem_matrix_space hx)
    exact le_sup_right.trans (Closed_1.eq_of_chart_density_le (R.first_component_mem_matrix_space hx) hAB le_sup_left v.le).ge
  have e : (R.T.exists_uniform_valuation_bound_of_is_algebraic (-t) (R.U x)).smul q = R.U x := le_antisymm le (Closed_1.le_of_forall_le_sup hU hA fun φ => by
    refine (Closed_1.le_factorized_value _ _).trans (Closed_1.eq_of_chart_density_le (Closed_1.transform_mem_of_mem_1 _ hA) (Closed_1.transform_mem_of_mem_1 _ hU)
      (sup_le_sup_right le _) ?_).ge
    have v := R.shifted_join_chart_density hQ H hQ.zero hx (-φ) 0
    simp only [neg_neg, zero_add, neg_zero, Closed_1.zero_stage_eq_self hU, R.U_zero] at v
    simp only [Closed_1.exists_group_factorization, int_102.Sub.pow_unit_1, sup_comm _ (R.T.exists_uniform_valuation_bound_of_is_algebraic (φ : ℝ) R.T.o), v, le_refl])
  refine ⟨hU, ?_⟩
  rw [← congrArg (R.T.exists_uniform_valuation_bound_of_is_algebraic t) e, Closed_1.span_power_bound_scales t q (R.T.iterate_mem_ratio_closure _ _ hU), ← Closed_1.matrix_pow_prod_add_single _ _ hU, add_neg_cancel,
    Closed_1.zero_stage_eq_self hU]
private theorem smul_eq_filtration_shift {ι : Type} [Fintype ι] {S : R.T.Sub ι} (hS : S ∈ R.T.C ι) : S.smul q = R.T.exists_uniform_valuation_bound_of_is_algebraic t S :=
  (Closed_1.MatrixNormScaling.matrix_norm_scaling_of_mem_c (R.U_zero ▸ R.matrix_norm_scaling_of_constraint hQ H hQ.zero) R.gen
    (fun p => (R.matrix_norm_scaling_of_constraint hQ H p.1.2).exists_uniform_valuation_bound_of_is_algebraic p.2) hS).eq
end Scalar
end ClosedConfigurationModel
theorem ClosedConfigurationModel.prime_condition_of_integral_family {ℓ : ℕ} (hℓ : ℓ.Prime) (R : ClosedConfigurationModel Q (Δ ℓ)) (hQ : ConfigurationCone Q) (h : IntegralProjectiveFamily Q J Δ) :
    R.T.matrix_measure_condition ℓ :=
  Closed_1.matrix_measure_of_prime (fun _ hS => R.smul_eq_filtration_shift hQ (q := ℓ) (t := 1)
    (fun s hs hs' => h.prime_family_compatible_of_local.prime ℓ hℓ s true hs hs') hS) hℓ
theorem ClosedConfigurationModel.projective_family_criterion (R : ClosedConfigurationModel Q J) (hQ : ConfigurationCone Q) (h : IntegralProjectiveFamily Q J Δ) : R.T.homogeneous_degree_condition := by
  intro ι _ _ S hS q hq
  rw [← int_102.Sub.smul_eq_cast_mul_vec, R.smul_eq_filtration_shift hQ (t := 0) (fun s hs hs' => h.unit s true q hq hs hs') hS, Closed_1.zero_stage_eq_self hS]
set_option linter.unusedVariables false in
theorem DominatedFunctional.functional_sub_le_of_replacement (hQ : ConfigurationCone Q) (h : IntegralProjectiveFamily Q J Δ) (hf : DominatedFunctional Q J f) {ρ κ : Type} [Fintype ρ]
    [DecidableEq ρ] [Fintype κ] (s : DerivationEmbeddingInvariance N ρ κ) (x' : κ → configuration_space N) (hs : s.theta_value_entry_nonvanishing Q) (hx' : ∀ i, Q (x' i)) :
    f s - f ⟨s.v, x', s.β⟩ ≤ ∑ i, J (DerivationEmbeddingInvariance.exi_114 (s.x i) (x' i) 0) := by
  refine sub_le_iff_le_add'.2 ((hf.exists_bihomogeneous_coordinates.rescaled_parameter_error (s := ⟨s.v, x', s.β⟩) ⟨hx', hs.2⟩ hs.1 s.β).trans
    (add_le_add le_rfl (Finset.sum_le_sum fun i _ => ?_)))
  rw [hf.exists_bihomogeneous_coordinates.rescaled_parameter_symmetry (hx' i) (hs.1 i), hf.exists_bihomogeneous_coordinates.translate_difference_eq (hs.1 i) (hx' i), sub_self, add_sub_cancel_right]
  exact hf.le _ (DerivationEmbeddingInvariance.normalized_gap_basis_of_configurations (hs.1 i) (hx' i) 0 0)

end Ari_102
