import P.ExistsResidueSpecialization_M69616
import P.ScalarRetractionFamily_M61577

open MeasureTheory Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets
open Ari_102 MetricCone Had_100 NumberField Ari_102.number_field_zeta_condition

structure MaskedCoefficientBounds where
  F : Type
  [exists_bounded_conjugate_fields : Field F]
  [exists_extension_matrix_data : NumberField F]
  A₀ : DenseRationalPlaceSystem
  d₀ : SubspaceDegree A₀
  B : PrimeLocalModels A₀ F
  dg : LocalModelDegree d₀ B
attribute [instance] MaskedCoefficientBounds.exists_bounded_conjugate_fields MaskedCoefficientBounds.exists_extension_matrix_data

namespace MaskedCoefficientBounds
variable (A : MaskedCoefficientBounds)
abbrev toNormalizedMeasureAction : NormalizedMeasureAction A.F := A.B.toNormalizedMeasureAction
abbrev M : Fin_101.{0} A.F := A.B.toNormalizedMeasureAction.M
abbrev arithmeticAction_1 := A.B.toNormalizedMeasureAction.act
abbrev Pol_101 : Type := 𝓞 A.F
abbrev IntegralFieldRealization : Type := Pair A.F
def dim : ℝ := Module.finrank ℚ A.F
abbrev exists_residue_specialization (P : A.IntegralFieldRealization) := A.A₀.res P.1
abbrev dist_le_of_rare_residue_error (P : A.IntegralFieldRealization) : A.M.Sub Unit →o (A.exists_residue_specialization P).M.Sub Unit := A.B.red P
abbrev map_105 (P : A.IntegralFieldRealization) (y : A.M.F) : (A.exists_residue_specialization P).M.F := A.B.map_105 P y
abbrev exi_101 (q : Nat.Primes) : Place_1 (A.M.Sub Unit) := A.B.pl q
abbrev X (q : Nat.Primes) := A.B.X q
abbrev GeneratedSublattice (S : A.M.Sub Unit) : Prop := A.B.toNormalizedMeasureAction.GeneratedSublattice S
def type_a_weight_parity_condition (y : A.M.F) : Prop := (Set.range y.step).Finite ∧ ∀ a, A.GeneratedSublattice (y.step a)
abbrev exists_bounded_metric_extension (g : configuration_permutation_subgroup) (T : A.M.Sub Unit) : A.M.Sub Unit := (A.arithmeticAction_1.hom g).app Unit T
def finrank_adjoin_le_card_of_galois_labels (S : A.M.Sub Unit) : ℝ := A.dg.deg S
def D (y : A.M.F) : ℝ := -∫ a, A.finrank_adjoin_le_card_of_galois_labels (y.step a)
def projective_residue_value (q : Nat.Primes) (n : A.X q) (T : A.M.Sub Unit) : ℝ := A.finrank_adjoin_le_card_of_galois_labels T + Real.log q * A.B.local_subspace_mass q T n
def prime_local_weight_1 (q : Nat.Primes) (n : A.X q) (y : A.M.F) : ℝ := A.D y - Real.log q * (A.exi_101 q).b y n

theorem paired_integrals_eq_diagonal : A.M.paired_integrals_eq_diagonal = 1 := A.B.mass
theorem one_le_dim : 1 ≤ A.dim := Nat.one_le_cast.2 Module.finrank_pos
theorem eventually_exists_bounded_ratio_multiplier_1 (P : A.IntegralFieldRealization) (S : A.M.Sub Unit) : Fin_101.eta_100 (M := (A.exists_residue_specialization P).M) (A.dist_le_of_rare_residue_error P S) = Fin_101.eta_100 S := A.B.eventually_exists_bounded_ratio_multiplier_1 P S
theorem reduction_top (P : A.IntegralFieldRealization) : A.dist_le_of_rare_residue_error P ⊤ = ⊤ := A.B.reduction_top P
theorem specialize_action (P : A.IntegralFieldRealization) (g : configuration_permutation_subgroup) (S : A.M.Sub Unit) : A.dist_le_of_rare_residue_error P (A.exists_bounded_metric_extension g S) = ((A.exists_residue_specialization P).act.hom g).app Unit (A.dist_le_of_rare_residue_error P S) :=
  A.B.specialize_action P g Unit S
theorem degree_top_1 : A.finrank_adjoin_le_card_of_galois_labels ⊤ = 0 := by
  rw [finrank_adjoin_le_card_of_galois_labels, ← A.B.ext_top, A.dg.degree_ext_eq _ DenseRationalPlaceSystem.generated_sublattice_top_1, A.d₀.degree_top_1]
theorem degree_bound_of_coordinates_mem : A.finrank_adjoin_le_card_of_galois_labels ⊥ = 0 := by
  rw [finrank_adjoin_le_card_of_galois_labels, ← Mri_100.map_bot_eq_bot (L' := A.M.Sub Unit) A.B.ext A.B.prime_parameter_eq, A.dg.degree_ext_eq _ DenseRationalPlaceSystem.generated_sublattice_bot_1, A.d₀.degree_bound_of_coordinates_mem]
theorem growth_filtration_nonpos {S : A.M.Sub Unit} (h : A.GeneratedSublattice S) : A.finrank_adjoin_le_card_of_galois_labels S ≤ 0 := A.dg.nonpos S h
theorem rank_invariant_under_extension (g : configuration_permutation_subgroup) {S : A.M.Sub Unit} (h : A.GeneratedSublattice S) : A.finrank_adjoin_le_card_of_galois_labels (A.exists_bounded_metric_extension g S) = A.finrank_adjoin_le_card_of_galois_labels S := A.dg.act g S h
theorem density_smul (ℓ) (g : configuration_permutation_subgroup) (n : A.X ℓ) :
    (A.exi_101 ℓ).compact_chart_density_gluing (g • n) = (A.exi_101 ℓ).compact_chart_density_gluing n ∧ g • (ProjectiveKobayashiChain.o : A.X ℓ) = ProjectiveKobayashiChain.o :=
  ⟨(A.B.exists_universal_polynomial_system ℓ).compact_chart_density_gluing g n.pt.2, (A.B.exists_universal_polynomial_system ℓ).action_fixes_origin g⟩
private theorem ordered_iso_filtration_point_mem (ℓ) (g : configuration_permutation_subgroup) {y : A.M.F} (hy : (Set.range y.step).Finite) :
    (A.exi_101 ℓ).filtration_point (A.toNormalizedMeasureAction.aeval_preserves_congruence g y) = (A.B.exists_universal_polynomial_system ℓ).ordered_iso_apply_mem g ((A.exi_101 ℓ).filtration_point y) := by
  have hy' : (Set.range (A.toNormalizedMeasureAction.aeval_preserves_congruence g y).step).Finite :=
    (hy.image ((A.arithmeticAction_1.hom g).app Unit)).subset (Set.range_subset_iff.2 fun a => ⟨_, ⟨a, rfl⟩, rfl⟩)
  have hC : ∀ S, (A.exi_101 ℓ).disjoint_average_norm_dist_bounds S ∈ (A.exi_101 ℓ).T.C Unit := fun S => ((A.exi_101 ℓ).pure S).1
  refine ProjectiveKobayashiChain.ext (Subtype.ext ((A.B.exists_universal_polynomial_system ℓ).compare_lubs_of_sequences g (fun β => (A.exi_101 ℓ).T.iterate_mem_ratio_closure _ _ (hC _))
    ((A.exi_101 ℓ).T.matrix_card_le _ ((A.exi_101 ℓ).filtration_point y).pt.2) ((A.exi_101 ℓ).T.matrix_card_le _ ((A.exi_101 ℓ).filtration_point _).pt.2) ((A.exi_101 ℓ).finite_range_condition y hy) ?_))
  simp only [(A.B.exists_universal_polynomial_system ℓ).exists_uniform_valuation_bound_of_is_algebraic g _ _ (hC _)]
  simpa only [← A.B.pointwise_eq, A.B.finite_set_identity_at_prime, NormalizedMeasureAction.action_step] using (A.exi_101 ℓ).finite_range_condition _ hy'
theorem action_equivariant_and_weight_invariant (ℓ) (g : configuration_permutation_subgroup) (y z : A.M.F) (n : A.X ℓ) :
    (A.exi_101 ℓ).exists_fixed_tripotent_of_idempotent (A.toNormalizedMeasureAction.aeval_preserves_congruence g y) = g • (A.exi_101 ℓ).exists_fixed_tripotent_of_idempotent y ∧
    (A.exi_101 ℓ).b (A.toNormalizedMeasureAction.aeval_preserves_congruence g z) (g • n) = (A.exi_101 ℓ).b z n := by
  have key := (A.exi_101 ℓ).filtration_transport_of_isometry _ ((A.B.exists_universal_polynomial_system ℓ).isometry_action g) (A.toNormalizedMeasureAction.aeval_preserves_congruence g)
    (A.toNormalizedMeasureAction.isometry_configuration_permutation g).continuous (A.toNormalizedMeasureAction.permutation_smul g)
    (fun y => by rw [Mri_100.exists_maximal_ideal_of_valuation, Mri_100.exists_maximal_ideal_of_valuation, A.toNormalizedMeasureAction.projection_coloring_invariant, A.toNormalizedMeasureAction.permutation_scalar_action])
    fun _ hy => A.ordered_iso_filtration_point_mem ℓ g hy
  exact ⟨(key y n).1, (key z n).2⟩

variable {A}
theorem generated_sublattice_bot_1 : A.GeneratedSublattice ⊥ := int_102.GeneratedSublattice.bot Unit
theorem generated_sublattice_top_1 : A.GeneratedSublattice ⊤ := int_102.GeneratedSublattice.top Unit
theorem generated_sublattice_inf {S S' : A.M.Sub Unit} (h : A.GeneratedSublattice S) (h' : A.GeneratedSublattice S') : A.GeneratedSublattice (S ⊓ S') := int_102.GeneratedSublattice.inf h h'
theorem generated_sublattice_sup {S S' : A.M.Sub Unit} (h : A.GeneratedSublattice S) (h' : A.GeneratedSublattice S') : A.GeneratedSublattice (S ⊔ S') := int_102.GeneratedSublattice.sup h h'
theorem generated_sublattice_act (g : configuration_permutation_subgroup) {S : A.M.Sub Unit} (h : A.GeneratedSublattice S) : A.GeneratedSublattice (A.exists_bounded_metric_extension g S) := h.arithmeticAction_1 g
variable {y z : A.M.F} {δ : ℝ}
theorem type_a_weight_parity_condition.weight_parity_of_finite_steps {s : Set (A.M.Sub Unit)} (fin : s.Finite) (hs : ∀ S ∈ s, A.GeneratedSublattice S)
    (h : ∀ a, y.step a = ⊤ ∨ y.step a = ⊥ ∨ y.step a ∈ s) : A.type_a_weight_parity_condition y := by
  refine ⟨((fin.insert ⊥).insert ⊤).subset (Set.range_subset_iff.2 h), fun a => ?_⟩
  rcases h a with e | e | e
  exacts [e ▸ generated_sublattice_top_1, e ▸ generated_sublattice_bot_1, hs _ e]
theorem type_a_weight_parity_condition.sub_le_sub_of_step (hz : A.type_a_weight_parity_condition z) (h : ∀ a, y.step a = ⊤ ∨ y.step a = ⊥ ∨ ∃ b, z.step b = y.step a) :
    A.type_a_weight_parity_condition y :=
  type_a_weight_parity_condition.weight_parity_of_finite_steps hz.1 (Set.forall_mem_range.2 hz.2) h
theorem type_a_weight_parity_condition.exists_bounded_local_ideal_expansion : A.type_a_weight_parity_condition 0 :=
  type_a_weight_parity_condition.weight_parity_of_finite_steps Set.finite_empty (by simp) fun a => by rw [Mri_100.zero_step]; split_ifs <;> simp
theorem type_a_weight_parity_condition.algebraic_independent_of_adjoin_eq_top {S : A.M.Sub Unit} (h : A.GeneratedSublattice S) : A.type_a_weight_parity_condition (Mri_100.algebraic_independent_of_adjoin_eq_top S) :=
  type_a_weight_parity_condition.weight_parity_of_finite_steps (Set.finite_singleton S) (by simpa using h) fun a => by rw [Mri_100.single_step_apply]; split_ifs <;> simp
theorem type_a_weight_parity_condition.smul (h : A.type_a_weight_parity_condition y) (ξ : ℝ≥0) : A.type_a_weight_parity_condition (ξ • y) := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · rw [MetricCone.zero_smul']; exact type_a_weight_parity_condition.exists_bounded_local_ideal_expansion
  · exact h.sub_le_sub_of_step fun a => .inr (.inr ⟨_, (Mri_100.smul_step_bounds hξ y a).symm⟩)
theorem type_a_weight_parity_condition.represents_ultralimit_scalar_action (h : A.type_a_weight_parity_condition y) (c : ℝ) : A.type_a_weight_parity_condition (y.represents_ultralimit_scalar_action c) :=
  h.sub_le_sub_of_step fun _ => .inr (.inr ⟨_, rfl⟩)
theorem type_a_weight_parity_condition.prime_weight_bound_of_uniform_estimate (h : A.type_a_weight_parity_condition y) (a : ℝ≥0) : A.type_a_weight_parity_condition (y.prime_weight_bound_of_uniform_estimate a) :=
  h.sub_le_sub_of_step fun b => by rw [Mri_100.truncated_filtration_step]; split_ifs <;> simp
theorem type_a_weight_parity_condition.modular_transition (h : A.type_a_weight_parity_condition y) {δ : ℝ} (θ : ℝ) (hδ : 0 < δ) : A.type_a_weight_parity_condition (y.modular_transition δ θ hδ) :=
  h.sub_le_sub_of_step fun _ => .inr (.inr ⟨_, rfl⟩)
theorem type_a_weight_parity_condition.aeval_preserves_congruence (h : A.type_a_weight_parity_condition y) (g : configuration_permutation_subgroup) : A.type_a_weight_parity_condition (A.toNormalizedMeasureAction.aeval_preserves_congruence g y) :=
  ⟨(h.1.image ((A.arithmeticAction_1.hom g).app Unit)).subset (Set.range_subset_iff.2 fun a => ⟨_, ⟨a, rfl⟩, rfl⟩),
    fun a => generated_sublattice_act g (h.2 a)⟩
theorem type_a_weight_parity_condition.box (h : A.type_a_weight_parity_condition y) (h' : A.type_a_weight_parity_condition z) : A.type_a_weight_parity_condition (y ⊞₂ z) :=
  ⟨Mri_100.finite_step_range_add h.1 h'.1, Mri_100.finite_step_filtration_closure (𝒟 := {S | A.GeneratedSublattice S}) (fun _ => Fin_101.generated_sublattice_s_sup)
    (fun _ => Fin_101.generated_sublattice_sinf) h.1 h'.1 h.2 h'.2⟩

section Reduction
variable (P : A.IntegralFieldRealization)
theorem map_to_residue_field_step (y : A.M.F) (a : ℝ) : (A.map_105 P y).step a = A.dist_le_of_rare_residue_error P (y.step a) := rfl
theorem map_to_residue_field_smul_2 (ξ : ℝ≥0) (y : A.M.F) : A.map_105 P (ξ • y) = ξ • A.map_105 P y := Mri_100.filtration_map_smul_1 _ _ _ ξ y
theorem residue_map_commutes_with_scaling (y : A.M.F) (c : ℝ) : A.map_105 P (y.represents_ultralimit_scalar_action c) = (A.map_105 P y).represents_ultralimit_scalar_action c := rfl
theorem map_prime_weight_bound (y : A.M.F) (a : ℝ≥0) : A.map_105 P (y.prime_weight_bound_of_uniform_estimate a) = (A.map_105 P y).prime_weight_bound_of_uniform_estimate a :=
  Mri_100.transfer_smul_1 _ _ _ a y
theorem residue_map_modular_transition (y : A.M.F) {δ : ℝ} (θ : ℝ) (hδ : 0 < δ) :
    A.map_105 P (y.modular_transition δ θ hδ) = (A.map_105 P y).modular_transition δ θ hδ := rfl
theorem residue_map_permute (g : configuration_permutation_subgroup) (y : A.M.F) : A.map_105 P (A.toNormalizedMeasureAction.aeval_preserves_congruence g y) = (A.exists_residue_specialization P).aeval_preserves_congruence g (A.map_105 P y) :=
  Mri_100.ext (funext fun a => A.specialize_action P g (y.step a))
theorem residual_action_commutes (S : A.M.Sub Unit) : A.map_105 P (Mri_100.algebraic_independent_of_adjoin_eq_top S) = Mri_100.algebraic_independent_of_adjoin_eq_top (A.dist_le_of_rare_residue_error P S) := Mri_100.residual_map_apply _ _ _ S
theorem residue_map_preserves_level (y : A.M.F) : (A.map_105 P y).exists_computable_theta_level = y.exists_computable_theta_level := Mri_100.filtration_map_level _ _ _ y
theorem residue_map_preserves_invariants (y : A.M.F) : (A.map_105 P y).mul_volume_ball_le_lintegral_of_circle_average = y.mul_volume_ball_le_lintegral_of_circle_average := Mri_100.map_filtration_value _ _ _ y
theorem integrality_test_map_residue (y : A.M.F) : isi_100 (A.map_105 P y) = isi_100 y := (Mri_100.pairing_le_and_norm_eq _ _ _ y y).2
theorem dist_map_to_residue_field_le : LipschitzWith 1 (A.map_105 P) := Mri_100.lipschitz_with_one_pullback _ (A.eventually_exists_bounded_ratio_multiplier_1 P) (A.reduction_top P)
theorem pairing_le_residue_pairing (y z : A.M.F) : matrix_family_bilinear_form y z ≤ matrix_family_bilinear_form (A.map_105 P y) (A.map_105 P z) := (Mri_100.pairing_le_and_norm_eq _ _ _ y z).1
theorem bounded_filtration_map_residue {y : A.M.F} {R : ℕ} (h : weighted_atlas_transform.is_bounded_integral_filtration y R) : weighted_atlas_transform.is_bounded_integral_filtration (A.map_105 P y) R :=
  ⟨fun a => congrArg (A.dist_le_of_rare_residue_error P) (h.1 a), (congrArg (A.dist_le_of_rare_residue_error P) h.2.1).trans (A.reduction_top P),
    (congrArg (A.dist_le_of_rare_residue_error P) h.2.2).trans (Mri_100.map_bot_eq_bot _ (A.eventually_exists_bounded_ratio_multiplier_1 P))⟩


theorem residue_map_extend (y : A.A₀.M.F) : A.map_105 P (A.B.extend_derivation_fraction_field y) = A.A₀.map_105 P.1 y := Mri_100.ext (funext fun _ => A.B.prime_set_condition P _)
end Reduction

section Height
variable (A)
variable {y z : A.M.F}
theorem integrable_step_of_parity (h : A.type_a_weight_parity_condition y) : Integrable fun a => A.finrank_adjoin_le_card_of_galois_labels (y.step a) :=
  Mri_100.integrable_comp_step_1 h.1 A.finrank_adjoin_le_card_of_galois_labels A.degree_bound_of_coordinates_mem A.degree_top_1
theorem degree_nonneg_of_rank_zero (h : A.type_a_weight_parity_condition y) : 0 ≤ A.D y :=
  neg_nonneg.2 (integral_nonpos fun a => A.dg.nonpos _ (h.2 a))
theorem degree_zero_1 : A.D 0 = 0 := by
  simp only [D, Mri_100.zero_step, apply_ite A.finrank_adjoin_le_card_of_galois_labels, A.degree_top_1, A.degree_bound_of_coordinates_mem, ite_self, integral_zero, neg_zero]
theorem residual_rank_eq_neg {S : A.M.Sub Unit} : A.D (Mri_100.algebraic_independent_of_adjoin_eq_top S) = -A.finrank_adjoin_le_card_of_galois_labels S := by
  have e : (fun a => A.finrank_adjoin_le_card_of_galois_labels ((Mri_100.algebraic_independent_of_adjoin_eq_top S).step a)) = (Set.Ioc 0 1).indicator fun _ => A.finrank_adjoin_le_card_of_galois_labels S := by
    funext a
    rcases le_or_gt a 0 with h₀ | h₀
    · rw [Mri_100.step_eq_top_of_nonpos S h₀, A.degree_top_1, Set.indicator_of_notMem fun h => h.1.not_ge h₀]
    rcases le_or_gt a 1 with h₁ | h₁
    · rw [Mri_100.step_indicator S h₀ h₁, Set.indicator_of_mem (Set.mem_Ioc.2 ⟨h₀, h₁⟩)]
    · rw [Mri_100.step_eq_bot_of_one_lt S h₁, A.degree_bound_of_coordinates_mem, Set.indicator_of_notMem fun h => h.2.not_gt h₁]
  rw [D, e, integral_indicator_const _ measurableSet_Ioc]
  simp
theorem degree_invariant_of_weight_parity (g : configuration_permutation_subgroup) (h : A.type_a_weight_parity_condition y) : A.D (A.toNormalizedMeasureAction.aeval_preserves_congruence g y) = A.D y := by
  simp only [D, finrank_adjoin_le_card_of_galois_labels, NormalizedMeasureAction.action_step, A.dg.act g _ (h.2 _)]
theorem density_shift_smul (ξ : ℝ≥0) (c : ℝ) (y : A.M.F) : A.D ((ξ • y).represents_ultralimit_scalar_action c) = ξ * A.D y := by
  have shift : A.D ((ξ • y).represents_ultralimit_scalar_action c) = A.D (ξ • y) :=
    congrArg Neg.neg (integral_sub_right_eq_self (fun a => A.finrank_adjoin_le_card_of_galois_labels ((ξ • y).step a)) c)
  rw [shift]
  rcases eq_or_ne ξ 0 with rfl | hξ
  · rw [MetricCone.zero_smul', A.degree_zero_1, NNReal.coe_zero, zero_mul]
  · simp only [D, Mri_100.smul_step_bounds hξ]
    rw [Measure.integral_comp_div fun a => A.finrank_adjoin_le_card_of_galois_labels (y.step a), NNReal.abs_eq, smul_eq_mul, mul_neg]
theorem exists_agreeing_functional (h : A.type_a_weight_parity_condition y) (hδ : 0 < δ) : ∃ θ ∈ Set.Ico 0 δ, A.D (y.modular_transition δ θ hδ) ≤ A.D y := by
  simpa only [D, integral_neg] using Mri_100.exists_shift_integral_le h.1 hδ (fun S => -A.finrank_adjoin_le_card_of_galois_labels S) (by rw [A.degree_bound_of_coordinates_mem, neg_zero])
    (by rw [A.degree_top_1, neg_zero]) fun a => neg_nonneg.2 (A.dg.nonpos _ (h.2 a))
theorem level_bound_antitone (h : A.type_a_weight_parity_condition y) (a : ℝ≥0) : A.D (y.prime_weight_bound_of_uniform_estimate a) ≤ A.D y := by
  refine neg_le_neg (integral_mono (A.integrable_step_of_parity h) (A.integrable_step_of_parity (h.prime_weight_bound_of_uniform_estimate a)) fun b => ?_)
  simp only [Mri_100.truncated_filtration_step]
  split_ifs
  · exact (A.dg.nonpos _ (h.2 b)).trans_eq A.degree_top_1.symm
  · exact le_rfl
  · exact (A.dg.nonpos _ (h.2 b)).trans_eq A.degree_bound_of_coordinates_mem.symm
theorem height_scalar_action (y : A.M.F) (c : ℝ) : A.D (y.represents_ultralimit_scalar_action c) = A.D y :=
  congrArg Neg.neg (integral_sub_right_eq_self (fun a => A.finrank_adjoin_le_card_of_galois_labels (y.step a)) c)
theorem exists_scaled_filtration_approximation_1 (exists_map_of_commuting_action : A.type_a_weight_parity_condition y) {r : ℝ} (hy : y.BoundedFiltration r) (t : ℝ≥0) :
    ∃ y', A.type_a_weight_parity_condition y' ∧ weighted_atlas_transform.is_bounded_integral_filtration y' (⌈(t : ℝ) * r⌉₊ + 1) ∧ A.D y' ≤ t * A.D y ∧ dist y' (t • y) ≤ 2 := by
  have mass : Ari_102.paired_integrals_eq_diagonal (A.M.Sub Unit) = 1 := A.paired_integrals_eq_diagonal
  obtain ⟨θ, hθ, hD⟩ := A.exists_agreeing_functional (exists_map_of_commuting_action.smul t) one_pos
  refine ⟨((t • y).modular_transition 1 θ one_pos).represents_ultralimit_scalar_action (-θ), ((exists_map_of_commuting_action.smul t).modular_transition θ one_pos).represents_ultralimit_scalar_action _,
    RealScaleEstimates.integral_filtration_after_translation (hy.smul t) hθ, ?_, ?_⟩
  · rw [height_scalar_action, ← A.density_shift_smul t 0 y, Mri_100.scalar_action_zero]
    exact hD
  · have shift := Mri_100.dist_scalar_action mass ((t • y).modular_transition 1 θ one_pos) (-θ)
    have round := Mri_100.dist_discretization_le (θ := θ) one_pos (t • y)
    rw [mass, Real.sqrt_one, dist_comm] at round
    rw [abs_neg, abs_of_nonneg hθ.1] at shift
    linarith [dist_triangle (((t • y).modular_transition 1 θ one_pos).represents_ultralimit_scalar_action (-θ)) ((t • y).modular_transition 1 θ one_pos) (t • y), hθ.2]
end Height
end MaskedCoefficientBounds

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets
