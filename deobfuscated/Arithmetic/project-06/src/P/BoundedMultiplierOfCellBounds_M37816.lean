module

public import P.ExistsBoundedCounterexampleCondition_M14304

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
open MetricCone Had_100
namespace SubspaceSequence
open DenseRationalPlaceSystem
variable {A : DenseRationalPlaceSystem} {σ : DivergentUltrafilterScale}

theorem eventually_sum_card_cube_le (l l' : SubspaceSequence A σ) : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ),
    (Fintype.card (Fin (l.m J) ⊕ Fin (l'.m J)) : ℝ) ^ 3 ≤ c * σ.u J := by
  obtain ⟨c, hc⟩ := l.rank
  obtain ⟨c', hc'⟩ := l'.rank
  refine ⟨4 * (c + c'), ?_⟩
  filter_upwards [hc, hc'] with J h h'
  have := add_pow_le (Nat.cast_nonneg (α := ℝ) (l.m J)) (Nat.cast_nonneg (l'.m J)) 3
  simp only [Fintype.card_sum, Fintype.card_fin, Nat.cast_add]
  norm_num at this
  linarith

theorem exists_eventually_from_cols_height_bound (l l' : SubspaceSequence A σ) : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ),
    rational_matrix_height_bound (Matrix.fromCols (l.t J) (l'.t J)) (Real.exp (c * σ.u J)) := by
  obtain ⟨c, hc⟩ := l.norm
  obtain ⟨c', hc'⟩ := l'.norm
  refine ⟨max c c', ?_⟩
  filter_upwards [hc, hc', σ.eventually_scale_pos] with J h h' pos k i
  cases i with
  | inl i => exact (h k i).trans (by gcongr; exact le_max_left _ _)
  | inr i => exact (h' k i).trans (by gcongr; exact le_max_right _ _)

theorem exists_eventually_zero_from_cols_height_bound (l l' : SubspaceSequence A σ) : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ),
    rational_matrix_height_bound (Matrix.fromCols (0 : Matrix Unit (Fin (l.m J)) ℚ) (l'.t J)) (Real.exp (c * σ.u J)) := by
  refine l'.norm.imp fun c hc => hc.mono fun J h k i => ?_
  cases i with
  | inl i => simpa using (Real.exp_pos _).le
  | inr i => exact h k i

def plane_curve_parametrization_sum (l l' : SubspaceSequence A σ) : SubspaceSequence A σ :=
  reindex_bounded_family (fun J => is_big_o_finset_sum (l.S J) (l'.S J)) (fun J => Matrix.fromCols (l.t J) (l'.t J))
    (fun J => generated_sublattice_combine (l.word J) (l'.word J)) (eventually_sum_card_cube_le l l') (exists_eventually_from_cols_height_bound l l')

def paired_subspace_step (l l' : SubspaceSequence A σ) (J : ℕ) : A.M.Sub (Fin (l.m J) ⊕ Fin (l'.m J)) :=
  is_big_o_finset_sum (l.S J) (l'.S J) ⊓ int_102.Sub.exi_108 (Matrix.fromCols (l.t J) (l'.t J)) ⊥

theorem paired_arithmetic_actions_cancel {l l' : SubspaceSequence A σ} {J : ℕ} {x} : x ∈ (paired_subspace_step l l' J).1 ↔
    (x ∘ .inl ∈ (l.S J).1 ∧ x ∘ .inr ∈ (l'.S J).1) ∧
      Ari_102.arithmeticAction_1 A.M.W (l.t J) (x ∘ .inl) + Ari_102.arithmeticAction_1 A.M.W (l'.t J) (x ∘ .inr) = 0 := by
  rw [paired_subspace_step, int_102.Sub.mem_inf_iff_1, int_102.Sub.mem_matrix_preimage_iff, int_102.Sub.mem_bot_of_empty_variables, arithmetic_action_from_cols]
  rfl

theorem generated_sublattice_sum (l l' : SubspaceSequence A σ) (J : ℕ) : A.GeneratedSublattice (paired_subspace_step l l' J) :=
  generated_sublattice_inf (generated_sublattice_combine (l.word J) (l'.word J)) (generated_sublattice_comap _ generated_sublattice_bot_1)

def bounded_multiplier_of_cell_bounds (l l' : SubspaceSequence A σ) : SubspaceSequence A σ :=
  reindex_bounded_family (paired_subspace_step l l') (fun J => Matrix.fromCols 0 (l'.t J)) (generated_sublattice_sum l l') (eventually_sum_card_cube_le l l') (exists_eventually_zero_from_cols_height_bound l l')

theorem le_sequence_sum_left (l l' : SubspaceSequence A σ) : l ≤ plane_curve_parametrization_sum l l' :=
  le_reindex_iff_filtered_model_lift.2 ⟨_, (projective_condition_select_option fun _ => id).field_condition_from_rows projective_condition_zero, .of_forall fun J x hx => by
    rw [arithmetic_action_from_rows, action_select_eq_comp, zero_matrix_action, arithmetic_action_from_cols]
    exact ⟨⟨hx, (l'.S J).1.zero_mem⟩, by simp [← Pi.zero_def]⟩⟩

theorem right_le_lattice_sum (l l' : SubspaceSequence A σ) : l' ≤ plane_curve_parametrization_sum l l' :=
  le_reindex_iff_filtered_model_lift.2 ⟨_, projective_condition_zero.field_condition_from_rows (projective_condition_select_option fun _ => id), .of_forall fun J x hx => by
    rw [arithmetic_action_from_rows, action_select_eq_comp, zero_matrix_action, arithmetic_action_from_cols]
    exact ⟨⟨(l.S J).1.zero_mem, hx⟩, by simp [← Pi.zero_def]⟩⟩

theorem lattice_inter_le_left (l l' : SubspaceSequence A σ) : bounded_multiplier_of_cell_bounds l l' ≤ l :=
  reindex_le_iff_model_lift.2 ⟨_, (projective_condition_select_option fun _ => .inl).exi_106, .of_forall fun J x hx => by
    rw [arithmetic_action_neg_1, action_select_eq_comp, arithmetic_action_from_cols, zero_matrix_action, zero_add, map_neg]
    exact ⟨(l.S J).1.neg_mem (paired_arithmetic_actions_cancel.1 hx).1.1, eq_neg_of_add_eq_zero_right (paired_arithmetic_actions_cancel.1 hx).2⟩⟩

theorem lattice_inter_le_right (l l' : SubspaceSequence A σ) : bounded_multiplier_of_cell_bounds l l' ≤ l' :=
  reindex_le_iff_model_lift.2 ⟨_, projective_condition_select_option fun _ => .inr, .of_forall fun J x hx => by
    rw [action_select_eq_comp, arithmetic_action_from_cols, zero_matrix_action, zero_add]
    exact ⟨(paired_arithmetic_actions_cancel.1 hx).1.2, rfl⟩⟩

theorem is_admissible_subspace_sequence.mono {l l' : SubspaceSequence A σ} (h : l.is_admissible_subspace_sequence) (le : l ≤ l') : l'.is_admissible_subspace_sequence :=
  h.imp fun _ hφ => hφ.trans le

theorem subspace_sequence_admissible : (o : SubspaceSequence A σ).is_admissible_subspace_sequence := ⟨0, by rw [neg_zero]; exact eq_zero_of_disjoint_supports o⟩

theorem directional_difference_mono (l : SubspaceSequence A σ) {ϑ h_loc_19482 : ℝ} (h : ϑ ≤ h_loc_19482) : valuation_of_directional_difference ϑ l ≤ valuation_of_directional_difference h_loc_19482 l :=
  (le_directional_difference (h_loc_19482 - ϑ) (sub_nonneg.2 h) _).trans (by simpa using (homogeneous_circuit_transfer ϑ (h_loc_19482 - ϑ) l).1)

theorem is_admissible_subspace_sequence.bounded_multiplier_of_cell_bounds {l l' : SubspaceSequence A σ} (h : l.is_admissible_subspace_sequence) (h' : l'.is_admissible_subspace_sequence) : (bounded_multiplier_of_cell_bounds l l').is_admissible_subspace_sequence := by
  obtain ⟨φ, hφ⟩ := h
  obtain ⟨φ', hφ'⟩ := h'
  obtain ⟨g, hg, e⟩ := filtered_lift_scalar.1 ((directional_difference_mono o (neg_le_neg (le_max_left φ φ'))).trans hφ)
  obtain ⟨g', hg', e'⟩ := filtered_lift_scalar.1 ((directional_difference_mono o (neg_le_neg (le_max_right φ φ'))).trans hφ')
  refine ⟨max φ φ', rational_approximation_lift.2 ⟨_, hg.exi_106.field_condition_from_rows hg', ?_⟩⟩
  filter_upwards [e, e'] with J e e' x hx
  rw [arithmetic_action_from_rows, arithmetic_action_neg_1, paired_arithmetic_actions_cancel, arithmetic_action_from_cols, zero_matrix_action, zero_add, Sum.elim_comp_inl, Sum.elim_comp_inr,
    map_neg, ← (e x hx).2, ← (e' x hx).2]
  exact ⟨⟨⟨(l.S J).1.neg_mem (e x hx).1, (e' x hx).1⟩, neg_add_cancel _⟩, (e' x hx).2⟩

theorem generated_sublattice_map_top (d : SubspaceDegree A) {ι ι' : Type} [Fintype ι] [Fintype ι'] {S : A.M.Sub ι} {S' : A.M.Sub ι'}
    (hS : A.GeneratedSublattice S) (hS' : A.GeneratedSublattice S') {t : Matrix Unit ι ℚ} (t' : Matrix Unit ι' ℚ)
    (ht : (S.map t : A.M.Sub Unit) = ⊤) :
    d.rational_matrix_weight_1 (is_big_o_finset_sum S S' ⊓ int_102.Sub.exi_108 (Matrix.fromCols t t') ⊥) (Matrix.fromCols 0 t') =
      d.rational_matrix_weight_1 S t + d.rational_matrix_weight_1 S' t' - d.rational_matrix_weight_1 (is_big_o_finset_sum S S') (Matrix.fromCols t t') := by
  classical
  set K : A.M.Sub (ι ⊕ ι') := is_big_o_finset_sum S S' ⊓ int_102.Sub.exi_108 (Matrix.fromCols t t') ⊥ with hK
  set pr : Matrix ι' (ι ⊕ ι') ℚ := Matrix.fromCols 0 1 with hpr
  have frame_action_compatibility : ∀ x, Ari_102.arithmeticAction_1 A.M.W pr x = fun k => x (.inr k) := fun x => by
    rw [arithmetic_action_from_cols, zero_matrix_action, one_matrix_action, zero_add]
  have wK : A.GeneratedSublattice K := generated_sublattice_inf (generated_sublattice_combine hS hS') (generated_sublattice_comap _ generated_sublattice_bot_1)
  have mul : t' * pr = Matrix.fromCols 0 t' := by simp [hpr, Matrix.mul_fromCols]
  have exists_theta_mem_mul_with_smul_identity : (K.map pr : A.M.Sub ι') = S' := by
    refine int_102.Sub.ext fun y => ⟨fun ⟨x, hx, e⟩ => ?_, fun hy => ?_⟩
    · rw [← e, frame_action_compatibility]
      exact hx.1.2
    · obtain ⟨x, hx, e⟩ : -Ari_102.arithmeticAction_1 A.M.W t' y ∈ (S.map t).1 := ht ▸ int_102.Sub.subfield_condition_top _
      refine ⟨Sum.elim x y, ⟨⟨hx, hy⟩, int_102.Sub.mem_matrix_preimage_iff.2 (int_102.Sub.mem_bot_of_empty_variables.2 ?_)⟩, frame_action_compatibility _⟩
      rw [arithmetic_action_from_cols]
      exact add_eq_zero_iff_eq_neg.2 e
  have ker : K ⊓ int_102.Sub.exi_108 (t' * pr) ⊥ = is_big_o_finset_sum (S ⊓ int_102.Sub.exi_108 t ⊥) (S' ⊓ int_102.Sub.exi_108 t' ⊥) := by
    refine int_102.Sub.ext fun x => ?_
    simp only [hK, int_102.Sub.mem_inf_iff_1, int_102.Sub.mem_sum_index_submodule_iff, int_102.Sub.mem_matrix_preimage_iff, int_102.Sub.mem_bot_of_empty_variables, arithmetic_action_from_cols, matrix_mul_action_eq_comp_apply, frame_action_compatibility]
    exact ⟨fun ⟨⟨h, e⟩, e'⟩ => ⟨⟨h.1, by simpa [e'] using e⟩, h.2, e'⟩,
      fun ⟨h, h'⟩ => ⟨⟨⟨h.1, h'.1⟩, by rw [h.2, h'.2, add_zero]⟩, h'.2⟩⟩
  have zero : ∀ {X : A.M.Sub ι} {X' : A.M.Sub ι'}, A.GeneratedSublattice X → A.GeneratedSublattice X' → d.rational_matrix_weight_1 (is_big_o_finset_sum X X') pr = 0 := by
    intro X X' hX hX'
    have := d.matrix_weight_from_cols hX hX' (0 : Matrix Unit ι ℚ) 0 (by simp)
    rw [Matrix.fromCols_zero, d.matrix_log_eq_zero_of_map_bot hX (by simp), d.matrix_log_eq_zero_of_map_bot (generated_sublattice_combine hX hX') (by simp),
      int_102.Sub.matrix_preimage_zero, inf_top_eq] at this
    linarith
  have h₁ := d.matrix_weight_from_cols hS hS' t t' (ht ▸ le_top)
  have h₂ := d.rational_matrix_weight_comp wK t' pr
  rw [ker, zero (generated_sublattice_inf hS (generated_sublattice_comap _ generated_sublattice_bot_1)) (generated_sublattice_inf hS' (generated_sublattice_comap _ generated_sublattice_bot_1)), exists_theta_mem_mul_with_smul_identity, mul] at h₂
  linarith

variable {d : SubspaceDegree A} (R : (exists_bounded_rational_witness d σ).Real)

theorem subspace_of_sum_eq_sup (l l' : SubspaceSequence A σ) : R.U (plane_curve_parametrization_sum l l') = R.U l ⊔ R.U l' := by
  have le : R.U l ⊔ R.U l' ≤ R.U (plane_curve_parametrization_sum l l') := sup_le (R.mono (le_sequence_sum_left l l')) (R.mono (right_le_lattice_sum l l'))
  have mem := (R.C.C Unit).supClosed (R.mem l) (R.mem l')
  refine le_antisymm (Closed_1.le_of_forall_le_sup (R.mem _) mem fun φ => ?_) le
  refine le_sup_left.trans (ge_of_eq (b := R.C.exists_group_factorization φ (R.U (plane_curve_parametrization_sum l l'))) ?_)
  have compact_chart_density_gluing : _ = R.C.toCommensurableSublatticeFamily.compact_chart_density_gluing (R.C.exists_group_factorization φ (R.U (plane_curve_parametrization_sum l l'))) :=
    tendsto_nhds_unique (rational_approximation_tendsto R φ l l') (from_cols_rational_approximation_bound R φ)
  exact congrArg Subtype.val (Con_101.eq_of_le_of_val_ge (L := R.C.L Unit)
    (a := ⟨_, R.C.matrix_mem φ _ mem⟩) (b := ⟨_, R.C.matrix_mem φ _ (R.mem _)⟩) (sup_le_sup_right le _) compact_chart_density_gluing.ge)

theorem subspace_lattice_inter {l l' : SubspaceSequence A σ} (h : l.is_admissible_subspace_sequence) (h' : l'.is_admissible_subspace_sequence) : R.U (bounded_multiplier_of_cell_bounds l l') = R.U l ⊓ R.U l' := by
  have le : R.U (bounded_multiplier_of_cell_bounds l l') ≤ R.U l ⊓ R.U l' := le_inf (R.mono (lattice_inter_le_left l l')) (R.mono (lattice_inter_le_right l l'))
  obtain ⟨mem, -, lim⟩ := h.U R
  obtain ⟨mem', -, lim'⟩ := h'.U R
  obtain ⟨-, -, h_arg_14703⟩ := (h.mono (le_sequence_sum_left l l')).U R
  obtain ⟨h_arg_11446, -, field_finite_condition⟩ := (h.bounded_multiplier_of_cell_bounds h').U R
  have compact_chart_density_gluing := tendsto_nhds_unique field_finite_condition (((lim.add lim').sub h_arg_14703).congr' ?_)
  · have sym_101 := CommensurableSublatticeFamily.sup_inf_measure_identity (⟨_, mem⟩ : R.C.L Unit) ⟨_, mem'⟩
    rw [subspace_of_sum_eq_sup] at compact_chart_density_gluing
    refine congrArg Subtype.val (Con_101.eq_of_le_of_val_ge (L := R.C.L Unit)
      (a := ⟨_, h_arg_11446⟩) (b := ⟨_, mem⟩ ⊓ ⟨_, mem'⟩) le ?_)
    exact (eq_sub_of_add_eq' sym_101).le.trans compact_chart_density_gluing.ge
  · filter_upwards [h.eventually_map_eq_top] with J blo_104
    rw [bounded_multiplier_of_cell_bounds, plane_curve_parametrization_sum, rational_weight_of_sequence, rational_weight_of_sequence, paired_subspace_step, generated_sublattice_map_top d (l.word J) (l'.word J) _ blo_104, sub_div, add_div]

theorem monotone_lattice_action (g : ℕ → configuration_permutation_subgroup prime_measure_index) {l l' : SubspaceSequence A σ} (h : l ≤ l') : aeval_preserves_congruence g l ≤ aeval_preserves_congruence g l' := by
  obtain ⟨k, hk, e⟩ := h
  refine ⟨k, hk, e.mono fun J blo_104 => ⟨?_, ?_⟩⟩
  · exact ((A.act.hom (g J)).map_polynomial_action _ _).ge.trans ((A.act.hom (g J)).mono blo_104.1)
  · refine ((A.act.hom (g J)).mono blo_104.2).trans_eq ?_
    rw [int_102.Hom.matrix_identity_2, int_102.Hom.app_bot]
    rfl

theorem generated_sublattice_action_compatible (g : ℕ → configuration_permutation_subgroup prime_measure_index) {S : ℕ → A.M.Sub Unit} (h : ∀ J, A.GeneratedSublattice (S J)) :
    (aeval_preserves_congruence g (fg_adjoin_and_is_transcendence_basis S h) : SubspaceSequence A σ) = fg_adjoin_and_is_transcendence_basis (fun J => (A.act.hom (g J)).app Unit (S J)) fun J => generated_sublattice_act _ (h J) := by
  simp only [aeval_preserves_congruence, fg_adjoin_and_is_transcendence_basis, reindex_bounded_family]
  congr
  exact funext fun J => (A.act.hom (g J)).map_polynomial_action _ _

theorem reindex_subspace_sequence_eq (g : ℕ → configuration_permutation_subgroup prime_measure_index) : (aeval_preserves_congruence g o : SubspaceSequence A σ) = o := by
  rw [o, generated_sublattice_action_compatible]
  simp only [int_102.Hom.app_top]

end SubspaceSequence
end Ari_102
