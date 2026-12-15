module

public import P.SubspaceDegree_M33392
import P.GeneratedSublatticeSinf_M46035
import P.MemReindexIff_M87063
import P.BoundedFiltration_M26432

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
open MetricCone Had_100
namespace DenseRationalPlaceSystem
variable {A : DenseRationalPlaceSystem} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem top_mem_place_system (A : DenseRationalPlaceSystem) : (⊤ : A.M.Sub Unit) ∈ A.arithmetic_bounds_of_common_scale := A.toNormalizedMeasureAction.top_mem_place_system
theorem bottom_satisfies_arithmetic_bounds (A : DenseRationalPlaceSystem) : (⊥ : A.M.Sub Unit) ∈ A.arithmetic_bounds_of_common_scale := A.toNormalizedMeasureAction.bottom_satisfies_arithmetic_bounds
theorem generated_sublattice_of_mem {U : A.M.Sub Unit} (h : U ∈ A.arithmetic_bounds_of_common_scale) : A.GeneratedSublattice U := int_102.GeneratedSublattice.gen h
theorem generated_sublattice_bot_1 : A.GeneratedSublattice (⊥ : A.M.Sub ι) := int_102.GeneratedSublattice.bot ι
theorem generated_sublattice_top_1 : A.GeneratedSublattice (⊤ : A.M.Sub ι) := int_102.GeneratedSublattice.top ι
theorem generated_sublattice_inf {S S' : A.M.Sub ι} (h : A.GeneratedSublattice S) (h' : A.GeneratedSublattice S') : A.GeneratedSublattice (S ⊓ S') := int_102.GeneratedSublattice.inf h h'
theorem generated_sublattice_sup {S S' : A.M.Sub ι} (h : A.GeneratedSublattice S) (h' : A.GeneratedSublattice S') : A.GeneratedSublattice (S ⊔ S') := int_102.GeneratedSublattice.sup h h'
theorem generated_sublattice_map_2 (t : Matrix κ ι ℚ) {S : A.M.Sub ι} (h : A.GeneratedSublattice S) : A.GeneratedSublattice (S.map t : A.M.Sub κ) := int_102.GeneratedSublattice.map t h
theorem generated_sublattice_comap (t : Matrix κ ι ℚ) {S : A.M.Sub κ} (h : A.GeneratedSublattice S) : A.GeneratedSublattice (S.exi_108 t : A.M.Sub ι) :=
  int_102.GeneratedSublattice.comap t h
theorem generated_sublattice_map_3 (t : Matrix κ ι ℤ) {S : A.M.Sub ι} (h : A.GeneratedSublattice S) : A.GeneratedSublattice (local_bound_matrix_image t S) :=
  generated_sublattice_inf h (generated_sublattice_comap _ generated_sublattice_bot_1)
theorem generated_sublattice_combine {S : A.M.Sub ι} {S' : A.M.Sub κ} (h : A.GeneratedSublattice S) (h' : A.GeneratedSublattice S') : A.GeneratedSublattice (is_big_o_finset_sum S S') :=
  int_102.GeneratedSublattice.sum_index_submodule h h'
theorem generated_sublattice_weighted_product_1 {J : Type} [Fintype J] {S : J → A.M.Sub ι} (h : ∀ j, A.GeneratedSublattice (S j)) :
    A.GeneratedSublattice (int_102.Sub.wei_100 S : A.M.Sub (ι × J)) := int_102.GeneratedSublattice.wei_100 h
theorem generated_sublattice_finset_inf {J : Type} [Finite J] {S : J → A.M.Sub ι} (h : ∀ j, A.GeneratedSublattice (S j)) : A.GeneratedSublattice (⨅ j, S j) :=
  Fin_101.generated_sublattice_sinf (Set.finite_range _) (Set.forall_mem_range.2 h)
theorem generated_sublattice_product {U : ι → A.M.Sub Unit} (h : ∀ j, A.GeneratedSublattice (U j)) : A.GeneratedSublattice (weighted_atlas_transform.deriv_eq_sum_of_weighted_sum U) :=
  generated_sublattice_finset_inf fun j => generated_sublattice_comap _ (h j)
theorem generated_sublattice_act (g : configuration_permutation_subgroup prime_measure_index) {S : A.M.Sub ι} (h : A.GeneratedSublattice S) : A.GeneratedSublattice ((A.act.hom g).app ι S) := h.arithmeticAction_1 g

theorem generated_sublattice_induction_1 {P : ∀ (ι : Type) [Fintype ι], A.M.Sub ι → Prop}
    (step : ∀ U ∈ A.arithmetic_bounds_of_common_scale, P Unit U)
    (hsum : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (S : A.M.Sub ι) (S' : A.M.Sub κ), A.GeneratedSublattice S → A.GeneratedSublattice S' →
      P ι S → P κ S' → P (ι ⊕ κ) (is_big_o_finset_sum S S'))
    (h_le_562 : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (e : ι ≃ κ) (S : A.M.Sub ι), A.GeneratedSublattice S → P ι S → P κ (exists_perm_iff_constant_on_classes e S))
    (h_loc_2541 : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (g : Matrix κ ι ℤ) (S : A.M.Sub ι), A.GeneratedSublattice S →
      Function.Injective g.mulVec → P ι S → P κ (prime_degree_bounds_map_cast_int_matrix g S))
    (h_loc_11894 : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (S : A.M.Sub (ι ⊕ κ)), A.GeneratedSublattice S → P (ι ⊕ κ) S →
      P κ (flat S) ∧ P ι (height_bound_of_log_estimate S))
    {S : A.M.Sub ι} (h : A.GeneratedSublattice S) : P ι S := by
  have closed : SubspaceClosure fun ι _ (S : A.M.Sub ι) => A.GeneratedSublattice S ∧ P ι S :=
    { top := ⟨generated_sublattice_top_1, step ⊤ A.top_mem_place_system⟩
      sum := fun h h' => ⟨generated_sublattice_combine h.1 h'.1, hsum _ _ h.1 h'.1 h.2 h'.2⟩
      perm := fun e _ h => ⟨generated_sublattice_map_2 _ h.1, h_le_562 e _ h.1 h.2⟩
      prime_degree_bounds_map_cast_int_matrix := fun g _ hg h => ⟨generated_sublattice_map_2 _ h.1, h_loc_2541 g _ h.1 hg h.2⟩
      flat := fun h => ⟨generated_sublattice_comap _ h.1, (h_loc_11894 _ h.1 h.2).1⟩
      height_bound_of_log_estimate := fun h => ⟨generated_sublattice_map_2 _ h.1, (h_loc_11894 _ h.1 h.2).2⟩ }
  exact (closed.generated_sublattice_induction (fun U hU => ⟨generated_sublattice_of_mem hU, step U hU⟩) h).2

variable {y z : A.M.F}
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
theorem type_a_weight_parity_condition.aeval_preserves_congruence (h : A.type_a_weight_parity_condition y) (g : configuration_permutation_subgroup prime_measure_index) : A.type_a_weight_parity_condition (A.toNormalizedMeasureAction.aeval_preserves_congruence g y) :=
  ⟨(h.1.image ((A.act.hom g).app Unit)).subset (Set.range_subset_iff.2 fun a => ⟨_, ⟨a, rfl⟩, rfl⟩),
    fun a => generated_sublattice_act g (h.2 a)⟩
theorem type_a_weight_parity_condition.box (h : A.type_a_weight_parity_condition y) (h' : A.type_a_weight_parity_condition z) : A.type_a_weight_parity_condition (y ⊞₂ z) :=
  ⟨Mri_100.finite_step_range_add h.1 h'.1, Mri_100.finite_step_filtration_closure (𝒟 := {S | A.GeneratedSublattice S}) (fun _ => Fin_101.generated_sublattice_s_sup)
    (fun _ => Fin_101.generated_sublattice_sinf) h.1 h'.1 h.2 h'.2⟩
theorem eventual_residue_model_subspaces {S : A.M.Sub ι} (h : A.GeneratedSublattice S) :
    ∀ᶠ I : Finset prime_measure_index in atTop, int_102.GeneratedSublattice (configuration_subspaces configuration_space.EventualResidueModel A.F I) ι S := by
  induction h with
  | gen h =>
    obtain ⟨x, a, ⟨I, hx⟩, rfl⟩ := h
    filter_upwards [eventually_ge_atTop I] with I' hI' using .gen ⟨x, a, ⟨I, hx⟩, hx.finite_left_continuous_filtration_mono hI', rfl⟩
  | bot ι => exact .of_forall fun _ => .bot ι
  | inf _ _ h h' => filter_upwards [h, h'] with I h h' using h.inf h'
  | sup _ _ h h' => filter_upwards [h, h'] with I h h' using h.sup h'
  | map t _ h => filter_upwards [h] with I h using h.map t
  | comap t _ h => filter_upwards [h] with I h using h.comap t
theorem type_a_weight_parity_condition.polynomial_subalgebra_restriction (h : A.type_a_weight_parity_condition y) :
    ∃ I : Finset prime_measure_index, ∀ I' ⊇ I, ∀ a, int_102.GeneratedSublattice (configuration_subspaces configuration_space.EventualResidueModel A.F I') Unit (y.step a) := by
  have all : ∀ᶠ I : Finset prime_measure_index in atTop, ∀ S ∈ Set.range y.step, int_102.GeneratedSublattice (configuration_subspaces configuration_space.EventualResidueModel A.F I) Unit S :=
    (eventually_all_finite h.1).2 (Set.forall_mem_range.2 fun a => eventual_residue_model_subspaces (h.2 a))
  obtain ⟨I, hI⟩ := eventually_atTop.1 all
  exact ⟨I, fun I' hI' a => hI I' hI' _ ⟨a, rfl⟩⟩

variable (P : Nat.Primes)
theorem map_to_residue_field_step (y : A.M.F) (a : ℝ) : (A.map_105 P y).step a = A.red P (y.step a) := rfl
theorem map_to_residue_field_smul_2 (ξ : ℝ≥0) (y : A.M.F) : A.map_105 P (ξ • y) = ξ • A.map_105 P y := Mri_100.filtration_map_smul_1 _ _ _ ξ y
theorem residue_map_commutes_with_scaling (y : A.M.F) (c : ℝ) : A.map_105 P (y.represents_ultralimit_scalar_action c) = (A.map_105 P y).represents_ultralimit_scalar_action c := rfl
theorem map_prime_weight_bound (y : A.M.F) (a : ℝ≥0) : A.map_105 P (y.prime_weight_bound_of_uniform_estimate a) = (A.map_105 P y).prime_weight_bound_of_uniform_estimate a :=
  Mri_100.transfer_smul_1 _ _ _ a y
theorem residue_map_modular_transition (y : A.M.F) {δ : ℝ} (θ : ℝ) (hδ : 0 < δ) :
    A.map_105 P (y.modular_transition δ θ hδ) = (A.map_105 P y).modular_transition δ θ hδ := rfl
theorem residue_map_permute (g : configuration_permutation_subgroup prime_measure_index) (y : A.M.F) : A.map_105 P (A.toNormalizedMeasureAction.aeval_preserves_congruence g y) = (A.res P).aeval_preserves_congruence g (A.map_105 P y) :=
  Mri_100.ext (funext fun a => A.specialize_action P g Unit (y.step a))
theorem residue_map_eval {x : configuration_space prime_measure_index} (h : x.EventualResidueModel) : A.map_105 P (A.F x) = (A.res P).F x :=
  Mri_100.ext (funext fun a => A.residue_mem_adjoin P x a h)
theorem residual_action_commutes (S : A.M.Sub Unit) : A.map_105 P (Mri_100.algebraic_independent_of_adjoin_eq_top S) = Mri_100.algebraic_independent_of_adjoin_eq_top (A.red P S) := Mri_100.residual_map_apply _ _ _ S
theorem residue_map_preserves_level (y : A.M.F) : (A.map_105 P y).exists_computable_theta_level = y.exists_computable_theta_level := Mri_100.filtration_map_level _ _ _ y
theorem residue_map_preserves_invariants (y : A.M.F) : (A.map_105 P y).mul_volume_ball_le_lintegral_of_circle_average = y.mul_volume_ball_le_lintegral_of_circle_average := Mri_100.map_filtration_value _ _ _ y
theorem integrality_test_map_residue (y : A.M.F) : isi_100 (A.map_105 P y) = isi_100 y := (Mri_100.pairing_le_and_norm_eq _ _ _ y y).2
theorem dist_map_to_residue_field_le : LipschitzWith 1 (A.map_105 P) := Mri_100.lipschitz_with_one_pullback _ (A.eventually_exists_bounded_ratio_multiplier_1 P) (A.reduction_top P)
theorem pairing_le_residue_pairing (y z : A.M.F) : matrix_family_bilinear_form y z ≤ matrix_family_bilinear_form (A.map_105 P y) (A.map_105 P z) := (Mri_100.pairing_le_and_norm_eq _ _ _ y z).1
theorem bounded_filtration_map_residue {y : A.M.F} {R : ℕ} (h : weighted_atlas_transform.is_bounded_integral_filtration y R) : weighted_atlas_transform.is_bounded_integral_filtration (A.map_105 P y) R :=
  ⟨fun a => congrArg (A.red P) (h.1 a), (congrArg (A.red P) h.2.1).trans (A.reduction_top P),
    (congrArg (A.red P) h.2.2).trans (Mri_100.map_bot_eq_bot _ (A.eventually_exists_bounded_ratio_multiplier_1 P))⟩

end DenseRationalPlaceSystem
end Ari_102
