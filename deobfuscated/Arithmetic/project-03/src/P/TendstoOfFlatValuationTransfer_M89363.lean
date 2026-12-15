module

public import P.ExistsUniformTraceBound_M39365
import P.InfStepLeSumStep_M77897
import P.LocalSqErrorCutoffEstimate_M62154
import P.Closed_M11033

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.Pri_101
open MetricCone Ari_102.PrimeLocalAnalysis
variable {K : Type} [Field K] {M : Fin_101.{0} K}

namespace Sig_100
variable (m : Sig_100 M)
def padic_group_element (k : ℕ) : SquareSummableGrading M := (m.exi_147 two_ne_zero k).choose
def iterate_valuation_transfer (k : ℕ) (φ : Moc_101 M) : Moc_101 M := ((m.padic_group_element k).exi_105 fun i => (m.padic_group_element k).π i * φ).choose
def submodule_power (k : ℕ) (S : M.Sub Unit) : M.Sub Unit := ⨆ i, (S ⊓ (m.padic_group_element k).finrank_le_sum_local_contributions i).transform_submodule ((m.padic_group_element k).π i)
def transfer_compatible (φ φ₀ : Moc_101 M) : Prop :=
  (∀ a, Stab φ (m.up.step a)) ∧ Tendsto (fun k => Fin_101.exi_111 (m.iterate_valuation_transfer k φ - φ₀)) atTop (𝓝 0)
def measure_comparison_1 (x x₀ : M.F) : Prop :=
  ∀ a, Tendsto (fun k => Con_101.is_term_conditional_prod (m.submodule_power k (x.step a)) (x₀.step a)) atTop (𝓝 0)

variable {m} {φ ψ φ₀ h_loc_16503 : Moc_101 M} {x y x₀ y₀ : M.F} {S T : M.Sub Unit} {k : ℕ} {c : ℝ}

private theorem padic_group_projection_eq_frame (m : Sig_100 M) (k : ℕ) (i : ℤ) : (m.padic_group_element k).π i = m.thi_100 2 k i :=
  (m.exi_147 two_ne_zero k).choose_spec.1 i
private theorem dyadic_step_apply (m : Sig_100 M) (k : ℕ) (i : ℤ) : (m.padic_group_element k).finrank_le_sum_local_contributions i = m.up.step (i / 2 ^ k) := by
  simpa [padic_group_element] using (m.exi_147 two_ne_zero k).choose_spec.2.2.1 i
private theorem dyadic_height_step_bound (m : Sig_100 M) (k : ℕ) (i : ℤ) : (m.padic_group_element k).weight_lt_of_boundary_bound i ≤ m.exi_145.step (-(i / 2 ^ k)) := by
  have lt : (m.padic_group_element k).weight_lt_of_boundary_bound i = _ := (m.exi_147 two_ne_zero k).choose_spec.2.2.2 i
  exact lt.trans_le (iSup₂_le fun b hb => m.exi_145.anti (by simpa using hb.le))
private theorem stab_of_step (h : ∀ a, Stab φ (m.up.step a)) (k : ℕ) (i : ℤ) : Stab φ ((m.padic_group_element k).finrank_le_sum_local_contributions i) :=
  dyadic_step_apply m k i ▸ h _
private theorem dyadic_step_stable (h : m.filtration_pair_compatible_1 S) (k : ℕ) (i : ℤ) : Stab ((m.padic_group_element k).π i) S := padic_group_projection_eq_frame m k i ▸ sta_104 h _
private theorem padic_action_intertwines_transfer (m : Sig_100 M) (k : ℕ) (φ : Moc_101 M) : m.iterate_valuation_transfer k φ = IntegerFiltration.iterate_valuation_transfer (m.padic_group_element k) φ := rfl
private theorem submodule_power_dyadic (m : Sig_100 M) (k : ℕ) (S : M.Sub Unit) : m.submodule_power k S = IntegerFiltration.submodule_power (m.padic_group_element k) S := rfl

theorem submodule_power_mono (h : S ≤ T) : m.submodule_power k S ≤ m.submodule_power k T := IntegerFiltration.submodule_power_mono (m.padic_group_element k) h
theorem submodule_power_invariant (S : M.Sub Unit) : Fin_101.eta_100 (m.submodule_power k S) = Fin_101.eta_100 S := IntegerFiltration.submodule_power_invariant (m.padic_group_element k) S
theorem submodule_power_eq_of_stable (h : m.filtration_pair_compatible_1 S) : m.submodule_power k S = S := IntegerFiltration.submodule_power_eq_of_stable (dyadic_step_stable h k)
theorem valuation_transfer_preserves_mul (h : ∀ a, Stab φ (m.up.step a)) (h' : ∀ a, Stab ψ (m.up.step a)) :
    m.iterate_valuation_transfer k (φ * ψ) = m.iterate_valuation_transfer k φ * m.iterate_valuation_transfer k ψ := IntegerFiltration.valuation_transfer_preserves_mul (stab_of_step h k) (stab_of_step h' k)
theorem transformed_submodule_le_power (h : ∀ a, Stab φ (m.up.step a)) (S : M.Sub Unit) :
    (m.submodule_power k S).transform_submodule (m.iterate_valuation_transfer k φ) ≤ m.submodule_power k (S.transform_submodule φ) := IntegerFiltration.transformed_submodule_le_power (stab_of_step h k) S

theorem transfer_compatible.tendsto_of_flat_valuation_transfer : m.transfer_compatible 1 1 :=
  ⟨fun _ => Stab.tendsto_of_flat_valuation_transfer _, by simp [padic_action_intertwines_transfer, IntegerFiltration.valuation_transfer_preserves_one, Fin_101.minor_rank_eq_zero_iff.2 rfl]⟩

private theorem transfer_compatible.exists_bounded_local_ideal_expansion : m.transfer_compatible 0 0 :=
  ⟨fun _ => Stab.exists_bounded_local_ideal_expansion _, by simp [padic_action_intertwines_transfer, IntegerFiltration.valuation_transfer_zero, Fin_101.minor_rank_eq_zero_iff.2 rfl]⟩

theorem transfer_compatible.mul (h : m.transfer_compatible φ φ₀) (h' : m.transfer_compatible ψ h_loc_16503) : m.transfer_compatible (φ * ψ) (φ₀ * h_loc_16503) := by
  refine ⟨fun a => (h.1 a).mul (h'.1 a), squeeze_zero (fun _ => Fin_101.rel_100 _) (fun k => ?_)
    (by simpa using h.2.add h'.2)⟩
  have split : m.iterate_valuation_transfer k φ * m.iterate_valuation_transfer k ψ - φ₀ * h_loc_16503 = (m.iterate_valuation_transfer k φ - φ₀) * m.iterate_valuation_transfer k ψ + φ₀ * (m.iterate_valuation_transfer k ψ - h_loc_16503) := by
    noncomm_ring
  rw [valuation_transfer_preserves_mul h.1 h'.1, split]
  exact (Fin_101.rank_add_le_of_sup_le _ _).trans (add_le_add (Fin_101.rank_mul_le_both _ _).1 (Fin_101.rank_mul_le_both _ _).2)

private theorem transfer_compatible.add (h : m.transfer_compatible φ φ₀) (h' : m.transfer_compatible ψ h_loc_16503) : m.transfer_compatible (φ + ψ) (φ₀ + h_loc_16503) := by
  refine ⟨fun a => (h.1 a).add (h'.1 a), squeeze_zero (fun _ => Fin_101.rel_100 _) (fun k => ?_)
    (by simpa using h.2.add h'.2)⟩
  rw [padic_action_intertwines_transfer, IntegerFiltration.valuation_transfer_add, add_sub_add_comm]
  exact Fin_101.rank_add_le_of_sup_le _ _

private theorem transfer_compatible.smul (c : K) (h : m.transfer_compatible φ φ₀) : m.transfer_compatible (c • φ) (c • φ₀) := by
  refine ⟨fun a => (h.1 a).smul c, squeeze_zero (fun _ => Fin_101.rel_100 _) (fun k => ?_) h.2⟩
  rw [padic_action_intertwines_transfer, IntegerFiltration.valuation_transfer_smul, ← smul_sub]
  exact IntegerFiltration.rank_smul_le _ _

private theorem transfer_compatible.equivariant_family_limit {a a₀ : ℕ → Moc_101 M} (h : ∀ n, m.transfer_compatible (a n) (a₀ n)) (hφ : ∀ b, Stab φ (m.up.step b))
    (lim : Tendsto (fun n => Fin_101.exi_111 (a n - φ)) atTop (𝓝 0))
    (h_loc_7249 : Tendsto (fun n => Fin_101.exi_111 (a₀ n - φ₀)) atTop (𝓝 0)) : m.transfer_compatible φ φ₀ := by
  refine ⟨hφ, tendsto_order.2 ⟨fun b hb => .of_forall fun _ => hb.trans_le (Fin_101.rel_100 _), fun ε hε => ?_⟩⟩
  have analytic_coordinates_of_denominator_ne_zero : 0 < ε / 3 := by positivity
  obtain ⟨n, h₁, h₂⟩ := ((lim.eventually_lt_const analytic_coordinates_of_denominator_ne_zero).and (h_loc_7249.eventually_lt_const analytic_coordinates_of_denominator_ne_zero)).exists
  filter_upwards [(h n).2.eventually_lt_const analytic_coordinates_of_denominator_ne_zero] with k hk
  have small : Fin_101.exi_111 (m.iterate_valuation_transfer k φ - m.iterate_valuation_transfer k (a n)) ≤ Fin_101.exi_111 (a n - φ) := by
    rw [IntegerFiltration.rank_sub_comm, padic_action_intertwines_transfer, padic_action_intertwines_transfer, ← IntegerFiltration.valuation_transfer_sub]
    exact IntegerFiltration.rank_valuation_transfer_le (stab_of_step (fun b => ((h n).1 b).fg_adjoin_and_is_transcendence_basis (hφ b)) k)
  linarith [IntegerFiltration.place_transition_measure_bound (m.iterate_valuation_transfer k φ) (m.iterate_valuation_transfer k (a n)) φ₀, IntegerFiltration.place_transition_measure_bound (m.iterate_valuation_transfer k (a n)) (a₀ n) φ₀]

theorem measure_comparison_1.prime_condition_of_weighted_matrix (h : m.weighted_witt_matrix_condition x) : m.measure_comparison_1 x x := fun a => by
  simpa only [submodule_power_eq_of_stable (h a), Con_101.controlled_product_self] using tendsto_const_nhds

private theorem submodule_power_step_le (h : m.weighted_witt_matrix_condition x₀) (e : x ⊞₂ m.up = x₀ ⊞₂ m.up) (k : ℕ) (a : ℝ) :
    m.submodule_power k (x.step a) ≤ x₀.step (a - 1 / 2 ^ k) := by
  refine iSup_le fun i => ?_
  have up : x.step a ⊓ (m.padic_group_element k).finrank_le_sum_local_contributions i ≤ (x₀ ⊞₂ m.up).step (a + i / 2 ^ k) := by
    rw [dyadic_step_apply, ← e]
    exact Mri_100.inf_step_le_sum_step_1 _ _ _ _
  have keep := dyadic_step_stable (m.adj_100.weighted_matrix_condition_add_2 h m.adj_100.weighted_matrix_condition_self (a + i / 2 ^ k)) k i
  have exi_145 := ((m.padic_group_element k).representation_le_weight_of_lt (lt_add_one i)).trans (dyadic_height_step_bound m k _)
  refine (le_inf ((int_102.Sub.transform_submodule_mono _ up).trans keep) ((transform_le_restriction _ _).trans exi_145)).trans ?_
  refine (Mri_100.inf_step_le_sum_step_1 _ _ _ _).trans (le_of_eq ?_)
  rw [m.adj_100.double_translate_eq_self h]
  congr 1
  push_cast
  ring

private theorem indexed_valuation_bound (x : M.F) (a : ℝ) :
    Tendsto (fun k : ℕ => val (x.step (a - 1 / 2 ^ k))) atTop (𝓝 (val (x.step a))) := by
  have relation_term_weight : Tendsto (fun k : ℕ => a - 1 / 2 ^ k) atTop (𝓝 a) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).const_sub a
  have anti : Antitone fun k : ℕ => x.step (a - 1 / 2 ^ k) := fun j k h => x.anti (by gcongr; norm_num)
  have inf : ⨅ k : ℕ, x.step (a - 1 / 2 ^ k) = x.step a := by
    refine le_antisymm ?_ (le_iInf fun k => x.anti (sub_le_self _ (by positivity)))
    rw [x.left a]
    refine le_iInf₂ fun b hb => ?_
    obtain ⟨k, hk⟩ := (relation_term_weight.eventually_const_lt hb).exists
    exact iInf_le_of_le k (x.anti hk.le)
  exact inf ▸ CompleteValuedLattice.tendsto_val_iinf anti

theorem measure_comparison_1.measure_of_add_eq (h : m.weighted_witt_matrix_condition x₀) (law : x.exists_computable_theta_level = x₀.exists_computable_theta_level) (e : x ⊞₂ m.up = x₀ ⊞₂ m.up) : m.measure_comparison_1 x x₀ := by
  intro a
  have lim := ((indexed_valuation_bound x₀ a).sub_const (val (x₀.step a))).const_mul 2
  rw [sub_self, mul_zero] at lim
  refine squeeze_zero (fun _ => Con_101.controlled_product_nonneg_1 _ _) (fun k => ?_) lim
  have len : val (m.submodule_power k (x.step a)) = val (x₀.step a) :=
    (submodule_power_invariant _).trans (by rw [← Fin_101.val_eq_ratio_multiplier, ← Mri_100.measure_ici_eq_step, law, Mri_100.measure_ici_eq_step])
  have exi_200 := Con_101.symm_rel_triangle (m.submodule_power k (x.step a)) (x₀.step (a - 1 / 2 ^ k)) (x₀.step a)
  rw [Con_101.relative_value_eq_sub_of_le (submodule_power_step_le h e k a), Con_101.controlled_product_with_indicator_comm (x₀.step (a - _)),
    Con_101.relative_value_eq_sub_of_le (x₀.anti (sub_le_self a (by positivity))), len] at exi_200
  linarith

section h_arg_14745
variable (N : Sig_100 M) (a : ℝ)
private theorem countably_valued_measurable_indicator_ici : Cou_100 ((Set.Ici a).indicator (1 : ℝ → K)) := .ind_100 measurableSet_Ici
private theorem countably_valued_indicator_iio : Cou_100 ((Set.Iio a).indicator (1 : ℝ → K)) := .ind_100 measurableSet_Iio

private theorem indicator_mass_product :
    N.fif_100 ((Set.Ici a).indicator 1) * N.fif_100 ((Set.Ici a).indicator 1) = N.fif_100 ((Set.Ici a).indicator 1) := by
  rw [fif_100, ← countable_transform_mul (countably_valued_measurable_indicator_ici a) (countably_valued_measurable_indicator_ici a), ← Set.inter_indicator_one, Set.inter_self]

private theorem complement_indicator_restriction : res_100 (1 - N.fif_100 ((Set.Ici a).indicator 1)) ≤ N.exi_145.step (-a) := by
  have compl : 1 - N.fif_100 ((Set.Ici a).indicator 1) = N.fif_100 ((Set.Iio a).indicator 1) := by
    rw [sub_eq_iff_eq_add', fif_100, fif_100, ← local_transfer_add (countably_valued_measurable_indicator_ici a) (countably_valued_indicator_iio a), ← Set.compl_Ici,
      Set.indicator_self_add_compl, local_transfer_one]
  rw [compl, ← N.restrict_indicator_eq_step, neg_neg, ← Set.inter_eq_right.2 (Set.Iio_subset_Iic_self (a := a)),
    Set.inter_indicator_one, fif_100, countable_transform_mul (.ind_100 measurableSet_Iic) (countably_valued_indicator_iio a)]
  exact restriction_mul_le_left _ _

private theorem indicator_ici_eq_filtration_step (ha : N.up.exists_computable_theta_level {a} = 0) :
    res_100 (1 - N.fif_100 ((Set.Ici a).indicator 1)) = N.exi_145.step (-a) := by
  refine Fin_101.eq_of_le_of_rank_ge (complement_indicator_restriction N a) ?_
  have idem : IsCompl (res_100 _) (res_100 _) := int_102.Sub.idempotent_images_complementary (indicator_mass_product N a)
  have add := Fin_101.add_of_is_compl idem
  rw [restrict_indicator_eq_up_step] at add
  linarith [Fin_101.add_of_is_compl (N.adj_100.is_compl_step_of_mass_zero ha)]
end h_arg_14745

private theorem transfer_compatible.indicator_ici_comparison {N N₀ : Sig_100 M} (h : N.weighted_witt_matrix_condition m.up) (up : m.measure_comparison_1 N.up N₀.up) (exi_145 : m.measure_comparison_1 N.exi_145 N₀.exi_145)
    {a : ℝ} (ha : N₀.up.exists_computable_theta_level {a} = 0) :
    m.transfer_compatible (N.fif_100 ((Set.Ici a).indicator 1)) (N₀.fif_100 ((Set.Ici a).indicator 1)) := by
  have trace_span_of_paired_scalars := fun b => sta_104 (h b) ((Set.Ici a).indicator (1 : ℝ → K))
  refine ⟨trace_span_of_paired_scalars, squeeze_zero (fun _ => Fin_101.rel_100 _) (fun k => ?_) (by simpa using (up a).add (exi_145 (-a)))⟩
  refine (IntegerFiltration.complement_representation_comparison (indicator_mass_product N₀ a) _).trans (add_le_add ?_ ?_)
  · rw [restrict_indicator_eq_up_step, ← N.restrict_indicator_eq_up_step]
    exact (Con_101.rel_monotone_left (IntegerFiltration.restrict_iterate_le_submodule_power (stab_of_step trace_span_of_paired_scalars k)) _).trans (IntegerFiltration.rel_le_controlled_product _ _)
  · rw [indicator_ici_eq_filtration_step N₀ a ha, padic_action_intertwines_transfer, ← IntegerFiltration.valuation_transfer_preserves_one (m.padic_group_element k), ← IntegerFiltration.valuation_transfer_sub]
    refine (Con_101.rel_monotone_left ?_ _).trans (IntegerFiltration.rel_le_controlled_product _ _)
    exact (IntegerFiltration.restrict_iterate_le_submodule_power (stab_of_step (fun b => (Stab.tendsto_of_flat_valuation_transfer _).fg_adjoin_and_is_transcendence_basis (trace_span_of_paired_scalars b)) k)).trans
      (submodule_power_mono (complement_indicator_restriction N a))

theorem transfer_compatible.fif_100 {N N₀ : Sig_100 M} (h : N.weighted_witt_matrix_condition m.up) (up : m.measure_comparison_1 N.up N₀.up) (exi_145 : m.measure_comparison_1 N.exi_145 N₀.exi_145) (f : ℝ → K) :
    m.transfer_compatible (N.fif_100 f) (N₀.fif_100 f) := by
  by_cases hf : Cou_100 f
  · have closed : IntegerFiltration.Closed_1 fun f : ℝ → K => m.transfer_compatible (lot_101 N.eli_100 f) (lot_101 N₀.eli_100 f) :=
      { one := by simpa only [local_transfer_one] using transfer_compatible.tendsto_of_flat_valuation_transfer
        add := fun f g hf hg p q => by simpa only [local_transfer_add hf hg] using p.add q
        mul := fun f g hf hg p q => by simpa only [countable_transform_mul hf hg] using p.mul q
        smul := fun c f hf p => by simpa only [local_transfer_smul c hf] using p.smul c
        lim := fun f g hf hg p lim => transfer_compatible.equivariant_family_limit p (fun b => sta_104 (h b) f)
          (IntegerFiltration.local_transfer_limit _ hf hg lim) (IntegerFiltration.local_transfer_limit _ hf hg lim) }
    have atoms : {a : ℝ | 0 < N₀.up.exists_computable_theta_level {a}}.Countable := Measure.countable_meas_level_set_pos measurable_id
    exact closed.countably_valued_measurable_induction (atoms.dense_compl ℝ) (fun a ha => transfer_compatible.indicator_ici_comparison h up exi_145 (by simpa using ha)) hf
  · have zero : ∀ n : Sig_100 M, n.fif_100 f = 0 := fun n => (exists_measurable_function_transfer n.eli_100).choose_spec.2.2.2.2 f hf
    rw [zero, zero]
    exact transfer_compatible.exists_bounded_local_ideal_expansion

private theorem transfer_compatible.tendsto_controlled_indicator_product (h : m.transfer_compatible φ φ₀) {S₀ : M.Sub Unit}
    (hS : Tendsto (fun k => Con_101.is_term_conditional_prod (m.submodule_power k S) S₀) atTop (𝓝 0)) :
    Tendsto (fun k => Con_101.is_term_conditional_prod (L := M.Sub Unit) ((m.submodule_power k S).transform_submodule (m.iterate_valuation_transfer k φ)) (S₀.transform_submodule φ₀)) atTop (𝓝 0) := by
  refine squeeze_zero (fun _ => Con_101.controlled_product_nonneg_1 _ _) (fun k => ?_) (by simpa using (h.2.const_mul 2).add hS)
  refine (Con_101.symm_rel_triangle _ ((m.submodule_power k S).transform_submodule φ₀) _).trans (add_le_add ?_ (IntegerFiltration.transformed_submodule_rank_difference_le _ _ _))
  simpa using Fin_101.transformed_submodule_rank_difference_le (m.iterate_valuation_transfer k φ) φ₀ (m.submodule_power k S)

theorem measure_comparison_1.exists_adjoin_coeffs_of_valuation_cover {u u₀ : (Moc_101 M)ˣ} (h : m.transfer_compatible u.1 u₀.1) (h' : m.transfer_compatible u⁻¹.1 u₀⁻¹.1) (hx : m.measure_comparison_1 x x₀) :
    m.measure_comparison_1 (unit_action_hom u • x) (unit_action_hom u₀ • x₀) := fun a =>
  (h.tendsto_controlled_indicator_product (hx a)).congr fun k => by
    rw [scalar_action_transforms_filtration_steps, scalar_action_transforms_filtration_steps, submodule_power_dyadic, submodule_power_dyadic, padic_action_intertwines_transfer,
      IntegerFiltration.transfer_submodule_power_eq (stab_of_step h.1 k) (stab_of_step h'.1 k)]

theorem matrix_norm_scaling_transfer (h : m.transfer_compatible φ φ₀) (hx : m.measure_comparison_1 x x₀) (hy : m.measure_comparison_1 y y₀) (s : MatrixNormScaling φ x y c) :
    MatrixNormScaling φ₀ x₀ y₀ c := fun a =>
  Con_101.le_of_eventually_le_of_limits (h.tendsto_controlled_indicator_product (hx a)) (hy (a - c))
    (.of_forall fun _ => (transformed_submodule_le_power h.1 _).trans (submodule_power_mono (s a)))

theorem square_corner_bounds_transfer_1 (hx : m.measure_comparison_1 x x₀) (hy : m.measure_comparison_1 y y₀) (s : SquareCornerBounds x y c) : SquareCornerBounds x₀ y₀ c :=
  ⟨fun a => Con_101.le_of_eventually_le_of_limits (hx a) (hy (a - c)) (.of_forall fun _ => submodule_power_mono (s.1 a)),
    fun a => Con_101.le_of_eventually_le_of_limits (hy a) (hx (a - c)) (.of_forall fun _ => submodule_power_mono (s.2 a))⟩
end Sig_100

end Ari_102.Pri_101
