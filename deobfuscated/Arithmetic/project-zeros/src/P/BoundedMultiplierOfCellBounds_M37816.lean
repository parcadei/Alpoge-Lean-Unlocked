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
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Nat.cast_add]
  nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ l.m J + l'.m J)
    (sq_nonneg ((l.m J : ℝ) - l'.m J))]
theorem exists_eventually_from_cols_height_bound (l l' : SubspaceSequence A σ) : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ),
    rational_matrix_height_bound (Matrix.fromCols (l.t J) (l'.t J)) (Real.exp (c * σ.u J)) := by
  obtain ⟨c, hc⟩ := l.norm
  obtain ⟨c', hc'⟩ := l'.norm
  refine ⟨max c c', ?_⟩
  filter_upwards [hc, hc', σ.eventually_scale_pos] with J h h' pos
  rintro k (i | i) <;> [refine (h k i).trans ?_; refine (h' k i).trans ?_] <;>
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by simp) pos.le)
theorem exists_eventually_zero_from_cols_height_bound (l l' : SubspaceSequence A σ) : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ),
    rational_matrix_height_bound (Matrix.fromCols (0 : Matrix Unit (Fin (l.m J)) ℚ) (l'.t J)) (Real.exp (c * σ.u J)) := by
  obtain ⟨c, hc⟩ := l'.norm
  refine ⟨c, hc.mono fun J h => ?_⟩
  rintro k (i | i)
  · simpa using (Real.exp_pos _).le
  · exact h k i
def plane_curve_parametrization_sum (l l' : SubspaceSequence A σ) : SubspaceSequence A σ :=
  reindex_bounded_family (fun J => is_big_o_finset_sum (l.S J) (l'.S J)) (fun J => Matrix.fromCols (l.t J) (l'.t J))
    (fun J => generated_sublattice_combine (l.word J) (l'.word J)) (eventually_sum_card_cube_le l l') (exists_eventually_from_cols_height_bound l l')

def paired_subspace_step (l l' : SubspaceSequence A σ) (J : ℕ) : A.M.Sub (Fin (l.m J) ⊕ Fin (l'.m J)) :=
  is_big_o_finset_sum (l.S J) (l'.S J) ⊓ int_102.Sub.exi_108 (Matrix.fromCols (l.t J) (l'.t J)) ⊥

theorem paired_arithmetic_actions_cancel {l l' : SubspaceSequence A σ} {J : ℕ} {x} : x ∈ (paired_subspace_step l l' J).1 ↔
    (x ∘ .inl ∈ (l.S J).1 ∧ x ∘ .inr ∈ (l'.S J).1) ∧
      Ari_102.arithmeticAction_1 A.M.W (l.t J) (x ∘ .inl) + Ari_102.arithmeticAction_1 A.M.W (l'.t J) (x ∘ .inr) = 0 := by
  rw [paired_subspace_step, int_102.Sub.mem_inf_iff_1, int_102.Sub.mem_matrix_preimage_iff, int_102.Sub.mem_bot_of_empty_variables, arithmetic_action_from_cols]
  exact Iff.rfl
theorem generated_sublattice_sum (l l' : SubspaceSequence A σ) (J : ℕ) : A.GeneratedSublattice (paired_subspace_step l l' J) := by
  exact generated_sublattice_inf (generated_sublattice_combine (l.word J) (l'.word J)) (generated_sublattice_comap _ generated_sublattice_bot_1)
def bounded_multiplier_of_cell_bounds (l l' : SubspaceSequence A σ) : SubspaceSequence A σ :=
  reindex_bounded_family (paired_subspace_step l l') (fun J => Matrix.fromCols 0 (l'.t J)) (generated_sublattice_sum l l') (eventually_sum_card_cube_le l l')
    (exists_eventually_zero_from_cols_height_bound l l')

theorem le_sequence_sum_left (l l' : SubspaceSequence A σ) : l ≤ plane_curve_parametrization_sum l l' := by
  refine le_reindex_iff_filtered_model_lift.2 ⟨fun _ => Matrix.fromRows (complexity_select_option ℚ id) 0, (projective_condition_select_option _).field_condition_from_rows projective_condition_zero,
    .of_forall fun J x hx => ?_⟩
  rw [arithmetic_action_from_rows, action_select_eq_comp, zero_matrix_action]
  exact ⟨int_102.Sub.mem_sum_index_submodule_iff.2 ⟨hx, zero_mem _⟩, by simp [arithmetic_action_from_cols]; exact map_zero _⟩
theorem right_le_lattice_sum (l l' : SubspaceSequence A σ) : l' ≤ plane_curve_parametrization_sum l l' := by
  refine le_reindex_iff_filtered_model_lift.2 ⟨fun _ => Matrix.fromRows 0 (complexity_select_option ℚ id), projective_condition_zero.field_condition_from_rows (projective_condition_select_option _),
    .of_forall fun J x hx => ?_⟩
  rw [arithmetic_action_from_rows, action_select_eq_comp, zero_matrix_action]
  exact ⟨int_102.Sub.mem_sum_index_submodule_iff.2 ⟨zero_mem _, hx⟩, by simp [arithmetic_action_from_cols]; exact map_zero _⟩
theorem lattice_inter_le_left (l l' : SubspaceSequence A σ) : bounded_multiplier_of_cell_bounds l l' ≤ l := by
  refine reindex_le_iff_model_lift.2 ⟨fun _ => -complexity_select_option ℚ Sum.inl, (projective_condition_select_option _).exi_106, .of_forall fun J x hx => ?_⟩
  obtain ⟨⟨h₁, -⟩, h₃⟩ := paired_arithmetic_actions_cancel.1 hx
  rw [arithmetic_action_neg_1, action_select_eq_comp, arithmetic_action_from_cols, zero_matrix_action, zero_add, map_neg]
  exact ⟨neg_mem h₁, eq_neg_of_add_eq_zero_right h₃⟩
theorem lattice_inter_le_right (l l' : SubspaceSequence A σ) : bounded_multiplier_of_cell_bounds l l' ≤ l' := by
  refine reindex_le_iff_model_lift.2 ⟨fun _ => complexity_select_option ℚ Sum.inr, projective_condition_select_option _, .of_forall fun J x hx => ?_⟩
  rw [action_select_eq_comp, arithmetic_action_from_cols, zero_matrix_action, zero_add]
  exact ⟨(paired_arithmetic_actions_cancel.1 hx).1.2, rfl⟩

theorem is_admissible_subspace_sequence.mono {l l' : SubspaceSequence A σ} (h : l.is_admissible_subspace_sequence) (le : l ≤ l') : l'.is_admissible_subspace_sequence := by
  exact h.imp fun _ hφ => hφ.trans le
theorem subspace_sequence_admissible : (o : SubspaceSequence A σ).is_admissible_subspace_sequence := by
  exact ⟨0, by simpa using eq_zero_of_disjoint_supports o⟩
theorem directional_difference_mono (l : SubspaceSequence A σ) {ϑ h_loc_19482 : ℝ} (h : ϑ ≤ h_loc_19482) : valuation_of_directional_difference ϑ l ≤ valuation_of_directional_difference h_loc_19482 l := by
  simpa using (le_directional_difference _ (sub_nonneg.2 h) _).trans (homogeneous_circuit_transfer ϑ (h_loc_19482 - ϑ) l).1
theorem is_admissible_subspace_sequence.bounded_multiplier_of_cell_bounds {l l' : SubspaceSequence A σ} (h : l.is_admissible_subspace_sequence) (h' : l'.is_admissible_subspace_sequence) : (bounded_multiplier_of_cell_bounds l l').is_admissible_subspace_sequence := by
  obtain ⟨φ, hφ⟩ := h
  obtain ⟨φ', hφ'⟩ := h'
  obtain ⟨g, hg, ev⟩ := filtered_lift_scalar.1 ((directional_difference_mono o (neg_le_neg (le_max_left φ φ'))).trans hφ)
  obtain ⟨g', hg', eval_sum_eq_zero_map⟩ :=
    filtered_lift_scalar.1 ((directional_difference_mono o (neg_le_neg (le_max_right φ φ'))).trans hφ')
  refine ⟨max φ φ', rational_approximation_lift.2
    ⟨fun J => Matrix.fromRows (-g J) (g' J), hg.exi_106.field_condition_from_rows hg', ?_⟩⟩
  filter_upwards [ev, eval_sum_eq_zero_map] with J e e' x hx
  obtain ⟨m, v⟩ := e x hx
  obtain ⟨m', v'⟩ := e' x hx
  rw [arithmetic_action_from_rows, arithmetic_action_neg_1]
  refine ⟨paired_arithmetic_actions_cancel.2 ⟨⟨neg_mem m, m'⟩, ?_⟩, ?_⟩
  · simp only [Sum.elim_comp_inl, Sum.elim_comp_inr]
    rw [map_neg, ← v, ← v', neg_add_cancel]
  · rw [arithmetic_action_from_cols, zero_matrix_action, zero_add]
    exact v'

theorem generated_sublattice_map_top (d : SubspaceDegree A) {ι ι' : Type} [Fintype ι] [Fintype ι'] {S : A.M.Sub ι}
    {S' : A.M.Sub ι'}
    (hS : A.GeneratedSublattice S) (hS' : A.GeneratedSublattice S') {t : Matrix Unit ι ℚ} (t' : Matrix Unit ι' ℚ)
    (ht : (S.map t : A.M.Sub Unit) = ⊤) :
    d.rational_matrix_weight_1 (is_big_o_finset_sum S S' ⊓ int_102.Sub.exi_108 (Matrix.fromCols t t') ⊥) (Matrix.fromCols 0 t') =
      d.rational_matrix_weight_1 S t + d.rational_matrix_weight_1 S' t' - d.rational_matrix_weight_1 (is_big_o_finset_sum S S') (Matrix.fromCols t t') := by
  classical
  have p₁ := d.matrix_weight_from_cols hS hS' t t' (ht ▸ le_top)
  set K := is_big_o_finset_sum S S' ⊓ int_102.Sub.exi_108 (Matrix.fromCols t t') ⊥
  have p₂ := d.rational_matrix_weight_comp (S := K) (generated_sublattice_inf (generated_sublattice_combine hS hS') (generated_sublattice_comap _ generated_sublattice_bot_1)) t'
    (Matrix.fromCols (0 : Matrix ι' ι ℚ) 1)
  have e₂ : (K.map (Matrix.fromCols (0 : Matrix ι' ι ℚ) 1) : A.M.Sub ι') = S' := by
    refine int_102.Sub.ext_apply_of_mem fun y => ⟨?_, fun hy => ?_⟩
    · rintro ⟨x, ⟨⟨-, hx⟩, -⟩, rfl⟩
      rw [arithmetic_action_from_cols, zero_matrix_action, zero_add, one_matrix_action]
      exact hx
    · obtain ⟨z, hz, hz'⟩ := int_102.Sub.variable_pow_eq_sum_iff_map.1 (ht ▸ int_102.Sub.subfield_condition_top (-Ari_102.arithmeticAction_1 A.M.W t' y))
      refine int_102.Sub.variable_pow_eq_sum_iff_map.2
        ⟨Sum.elim z y, ⟨⟨hz, hy⟩, int_102.Sub.mem_matrix_preimage_iff.2 (int_102.Sub.mem_bot_of_empty_variables.2 ?_)⟩, by simp [arithmetic_action_from_cols]⟩
      rw [arithmetic_action_from_cols]
      simp [hz']
  have e₃ : K ⊓ int_102.Sub.exi_108 (Matrix.fromCols 0 t') ⊥ =
      is_big_o_finset_sum (S ⊓ int_102.Sub.exi_108 t ⊥) (S' ⊓ int_102.Sub.exi_108 t' ⊥) :=
    int_102.Sub.ext_apply_of_mem fun x => by
      simp only [K, int_102.Sub.mem_inf_iff_1, int_102.Sub.mem_sum_index_submodule_iff, int_102.Sub.mem_matrix_preimage_iff, int_102.Sub.mem_bot_of_empty_variables,
        arithmetic_action_from_cols, zero_matrix_action, zero_add]
      aesop
  have mem_102 : ∀ {μ : Type} [Fintype μ] (X : A.M.Sub μ),
      (X.map (0 : Matrix Unit μ ℚ) : A.M.Sub Unit) ≤ ⊥ :=
    fun _ => int_102.Sub.map_le_iff_le_comap_1.2 (by rw [int_102.Sub.matrix_preimage_zero]; exact le_top)
  have k₁ := generated_sublattice_inf hS (generated_sublattice_comap t generated_sublattice_bot_1)
  have k₂ := generated_sublattice_inf hS' (generated_sublattice_comap t' generated_sublattice_bot_1)
  have p₃ := d.matrix_weight_from_cols k₁ k₂ (0 : Matrix Unit ι ℚ) 0 ((mem_102 _).trans bot_le)
  rw [Matrix.fromCols_zero, d.matrix_log_eq_zero_of_map_bot (generated_sublattice_combine k₁ k₂) (le_bot_iff.1 (mem_102 _)),
    d.matrix_log_eq_zero_of_map_bot k₁ (le_bot_iff.1 (mem_102 _)), int_102.Sub.matrix_preimage_zero, inf_top_eq] at p₃
  rw [Matrix.mul_fromCols, Matrix.mul_zero, Matrix.mul_one, e₂, e₃] at p₂
  linarith
private theorem chart_gluing_injective {T : Closed_1} {S S' : T.Sub Unit} (hS : S ∈ T.L Unit) (hS' : S' ∈ T.L Unit)
    (le : S ≤ S') (e : T.toCommensurableSublatticeFamily.compact_chart_density_gluing S = T.toCommensurableSublatticeFamily.compact_chart_density_gluing S') : S = S' := by
  by_contra ne
  exact (T.toCommensurableSublatticeFamily.chart_density_strict_mono Unit (a := ⟨S, hS⟩) (b := ⟨S', hS'⟩)
    (lt_of_le_of_ne le fun h => ne (congrArg Subtype.val h))).ne e

variable {d : SubspaceDegree A} (R : (exists_bounded_rational_witness d σ).Real)

theorem subspace_of_sum_eq_sup (l l' : SubspaceSequence A σ) : R.U (plane_curve_parametrization_sum l l') = R.U l ⊔ R.U l' := by
  have hX := (R.C.C Unit).sup_mem (R.mem l) (R.mem l')
  have le := sup_le (R.mono (le_sequence_sum_left l l')) (R.mono (right_le_lattice_sum l l'))
  refine le_antisymm (Closed_1.le_of_forall_le_sup (R.mem _) hX fun φ => le_sup_left.trans
    (chart_gluing_injective (R.C.matrix_mem φ _ hX) (R.C.matrix_mem φ _ (R.mem _)) (sup_le_sup_right le _)
      (tendsto_nhds_unique (rational_approximation_tendsto R φ l l') (from_cols_rational_approximation_bound R φ))).ge) le
theorem subspace_lattice_inter {l l' : SubspaceSequence A σ} (h : l.is_admissible_subspace_sequence) (h' : l'.is_admissible_subspace_sequence) :
    R.U (bounded_multiplier_of_cell_bounds l l') = R.U l ⊓ R.U l' := by
  obtain ⟨L₁, -, v₁⟩ := h.U R
  obtain ⟨L₂, -, v₂⟩ := h'.U R
  obtain ⟨L₃, -, v₃⟩ := (h.bounded_multiplier_of_cell_bounds h').U R
  obtain ⟨-, -, h_loc_2331⟩ := (h.mono (le_sequence_sum_left l l')).U R
  rw [subspace_of_sum_eq_sup R] at h_loc_2331
  have leibniz_defect_le_1 := tendsto_nhds_unique (v₃.congr fun J => congrArg (· / σ.u J) (rational_weight_of_sequence d J))
    (((v₁.add v₂).sub (h_loc_2331.congr fun J => congrArg (· / σ.u J) (rational_weight_of_sequence d J))).congr' (by
      filter_upwards [h.eventually_map_eq_top] with J blo_104
      rw [paired_subspace_step, generated_sublattice_map_top d (l.word J) (l'.word J) (l'.t J) blo_104]
      ring))
  have hI := (R.C.L Unit).inf_mem L₁ L₂
  have m := CommensurableSublatticeFamily.sup_inf_measure_identity (N := R.C.toCommensurableSublatticeFamily) ⟨_, L₁⟩ ⟨_, L₂⟩
  rw [Sublattice.coe_sup, Sublattice.coe_inf] at m
  exact chart_gluing_injective L₃ hI (le_inf (R.mono (lattice_inter_le_left l l')) (R.mono (lattice_inter_le_right l l')))
    (by linarith)

theorem monotone_lattice_action (g : ℕ → configuration_permutation_subgroup prime_measure_index) {l l' : SubspaceSequence A σ} (h : l ≤ l') : aeval_preserves_congruence g l ≤ aeval_preserves_congruence g l' := by
  obtain ⟨G, hG, ev⟩ := h
  refine (⟨G, hG, ev.mono fun J blo_104 => ⟨?_, ?_⟩⟩ : Le (aeval_preserves_congruence g l) (aeval_preserves_congruence g l'))
  · exact ((A.act.hom (g J)).map_polynomial_action _ _).symm.le.trans ((A.act.hom (g J)).mono blo_104.1)
  · exact ((A.act.hom (g J)).mono blo_104.2).trans_eq
      (((A.act.hom (g J)).matrix_identity_2 _ _).trans (congrArg _ (A.act.hom (g J)).app_bot))
theorem generated_sublattice_action_compatible (g : ℕ → configuration_permutation_subgroup prime_measure_index) {S : ℕ → A.M.Sub Unit} (h : ∀ J, A.GeneratedSublattice (S J)) :
    (aeval_preserves_congruence g (fg_adjoin_and_is_transcendence_basis S h) : SubspaceSequence A σ) =
      fg_adjoin_and_is_transcendence_basis (fun J => (A.act.hom (g J)).app Unit (S J)) fun J => generated_sublattice_act _ (h J) := by
  simp only [aeval_preserves_congruence, fg_adjoin_and_is_transcendence_basis, reindex_bounded_family]
  congr
  exact funext fun J => (A.act.hom (g J)).map_polynomial_action _ _
theorem reindex_subspace_sequence_eq (g : ℕ → configuration_permutation_subgroup prime_measure_index) : (aeval_preserves_congruence g o : SubspaceSequence A σ) = o := by
  exact (generated_sublattice_action_compatible g _).trans (by simp only [int_102.Hom.app_top]; rfl)
end SubspaceSequence
end Ari_102
