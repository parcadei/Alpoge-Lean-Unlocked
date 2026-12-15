module

public import P.BoundedParameterSetOfLoc_M68071
public import P.SmulStepBounds_M47387
public import P.UniformTestBounds_M18542
import P.UniformCriterionIffCongruent_M12953

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
open MetricCone Had_100
variable {K : Type} [Field K] {W : NormalizedMeasureAction K} {Γ Δ : Type}

theorem integral_exceptional_join (A I : Finset prime_measure_index) : exists_integral_tuple_of_valuation_bound (A \ I) = exists_integral_tuple_of_valuation_bound A ⊔ exists_common_exceptional_integer I := by
  refine le_antisymm (fun a b e => ?_) (sup_le (coefficient_order_condition.finite_index_bound_antitone Finset.sdiff_subset) coefficient_order_condition.exceptional_index_le_complement_bound)
  refine (exists_integral_tuple_of_valuation_bound A ⊔ exists_common_exceptional_integer I).trans' (y := fun n => if n ∈ A then a n else b n)
    (le_sup_left (a := exists_integral_tuple_of_valuation_bound A) (coefficient_order_condition.invariant_pair_approximation_iff.2 fun n hn => (ite_eq_left hn).symm))
    (le_sup_right (b := exists_common_exceptional_integer I) (coefficient_order_condition.uniform_criterion_iff_congruent.2 fun n hn => ?_))
  split_ifs with h
  exacts [coefficient_order_condition.invariant_pair_approximation_iff.1 e n (Finset.mem_sdiff.2 ⟨h, hn⟩), rfl]
theorem prime_events_inter_eq_inf (A I : Finset prime_measure_index) : exists_common_exceptional_integer (A \ I) = exists_integral_tuple_of_valuation_bound I ⊓ exists_common_exceptional_integer A := by
  refine le_antisymm (le_inf (fun a b e => coefficient_order_condition.invariant_pair_approximation_iff.2 fun n hn => coefficient_order_condition.uniform_criterion_iff_congruent.1 e n (by simp [hn]))
    (coefficient_order_condition.exceptional_integer_mono Finset.sdiff_subset)) fun a b e => coefficient_order_condition.uniform_criterion_iff_congruent.2 fun n hn => ?_
  by_cases hI : n ∈ I
  exacts [coefficient_order_condition.invariant_pair_approximation_iff.1 e.1 n hI, coefficient_order_condition.uniform_criterion_iff_congruent.1 e.2 n fun hA => hn (Finset.mem_sdiff.2 ⟨hA, hI⟩)]
theorem integral_bound_meet (I J : Finset prime_measure_index) : exists_integral_tuple_of_valuation_bound (I ∪ J) = exists_integral_tuple_of_valuation_bound I ⊓ exists_integral_tuple_of_valuation_bound J :=
  Setoid.ext fun _ _ => coefficient_order_condition.invariant_pair_approximation_iff.trans (Finset.forall_mem_union.trans (and_congr coefficient_order_condition.invariant_pair_approximation_iff coefficient_order_condition.invariant_pair_approximation_iff).symm)
theorem exceptional_integer_union (I J : Finset prime_measure_index) : exists_common_exceptional_integer (I ∪ J) = exists_common_exceptional_integer I ⊔ exists_common_exceptional_integer J := by
  refine le_antisymm (fun a b e => ?_)
    (sup_le (coefficient_order_condition.exceptional_integer_mono Finset.subset_union_left) (coefficient_order_condition.exceptional_integer_mono Finset.subset_union_right))
  refine (exists_common_exceptional_integer I ⊔ exists_common_exceptional_integer J).trans' (y := fun n => if n ∈ I then b n else a n)
    (le_sup_left (a := exists_common_exceptional_integer I) (coefficient_order_condition.uniform_criterion_iff_congruent.2 fun n hn => (ite_eq_right hn).symm))
    (le_sup_right (b := exists_common_exceptional_integer J) (coefficient_order_condition.uniform_criterion_iff_congruent.2 fun n hn => ?_))
  split_ifs with h
  exacts [rfl, coefficient_order_condition.uniform_criterion_iff_congruent.1 e n (by simp [h, hn])]
theorem move_exceptional_integer_of_disjoint {g : residue_coordinate_space} {I I' : Finset prime_measure_index} (hg : Renaming g.1 I') (hd : Disjoint I I') :
    (exists_common_exceptional_integer I).move g.1 = exists_common_exceptional_integer I := by
  have split : exists_common_exceptional_integer I = exists_integral_tuple_of_valuation_bound I' ⊓ exists_common_exceptional_integer (I ∪ I') := by
    rw [← prime_events_inter_eq_inf, Finset.union_sdiff_cancel_right hd]
  rw [split, RelationTerm.move_inf, hg.move_prefix_image.1, (hg.mono Finset.subset_union_right).move_prefix_image.2]

theorem smul_step (g : residue_coordinate_space) (y : W.M.F) (t : ℝ) : (g • y).step t = (W.act.hom g).app Unit (y.step t) := rfl

theorem action_mem_configuration_subspaces {g : residue_coordinate_space} {J J' : Finset prime_measure_index} (h₁ : (exists_integral_tuple_of_valuation_bound J).move g.1 = exists_integral_tuple_of_valuation_bound J')
    (h₂ : (exists_common_exceptional_integer J).move g.1 = exists_common_exceptional_integer J') {U : W.M.Sub Unit} (hU : U ∈ configuration_subspaces configuration_space.EventualResidueModel W.F J) :
    (W.act.hom g).app Unit U ∈ configuration_subspaces configuration_space.EventualResidueModel W.F J' := by
  obtain ⟨x, a, hx, on, rfl⟩ := hU
  exact ⟨_, a, hx.move g.2, on.move h₁ h₂, W.map_step_move g x a hx⟩

theorem residue_model_set_mono {I J : Finset prime_measure_index} (h : I ⊆ J) : configuration_subspaces configuration_space.EventualResidueModel W.F I ⊆ configuration_subspaces configuration_space.EventualResidueModel W.F J :=
  fun _ ⟨x, a, hx, on, e⟩ => ⟨x, a, hx, on.finite_left_continuous_filtration_mono h, e⟩

theorem action_fixes_configuration_subspace {g : residue_coordinate_space} {I J : Finset prime_measure_index} (hg : Renaming g.1 I) (hd : Disjoint I J)
    {U : W.M.Sub Unit} (hU : U ∈ configuration_subspaces configuration_space.EventualResidueModel W.F J) : (W.act.hom g).app Unit U = U := by
  obtain ⟨x, a, hx, on, rfl⟩ := hU
  rw [W.map_step_move g x a hx, on.move_eq_self_of_support hg hd]

theorem finite_prime_integrability_condition.move {g : residue_coordinate_space} {I I' : Finset prime_measure_index} (h₁ : (exists_integral_tuple_of_valuation_bound I').move g.1 = exists_integral_tuple_of_valuation_bound I)
    (h₂ : (exists_common_exceptional_integer I').move g.1 = exists_common_exceptional_integer I) {ι : Type} [Fintype ι] {S : W.M.Sub ι} (h : finite_prime_integrability_condition W I' S) :
    finite_prime_integrability_condition W I ((W.act.hom g).app ι S) := by
  refine Fin_101.map_subspace_divisor_data (W.ratio_multiplier_eq g ι) (𝒰 := indexed_subobject_set W I') (fun U ⟨J, hd, hU⟩ => ?_) h
  obtain ⟨A, hg⟩ := g.2
  have keep := (hg.mono (Finset.subset_union_left (s₂ := J))).move_prefix_image
  refine ⟨(A ∪ J) \ I, Finset.disjoint_sdiff, action_mem_configuration_subspaces (J := (A ∪ J) \ I') ?_ ?_
    (residue_model_set_mono (Finset.subset_sdiff.2 ⟨Finset.subset_union_right, hd.symm⟩) hU)⟩
  · rw [integral_exceptional_join, integral_exceptional_join, RelationTerm.move_sup, keep.1, h₂]
  · rw [prime_events_inter_eq_inf, prime_events_inter_eq_inf, RelationTerm.move_inf, keep.2, h₁]

theorem finite_prime_integrable_all_steps.move {g : residue_coordinate_space} {I I' : Finset prime_measure_index} (h₁ : (exists_integral_tuple_of_valuation_bound I').move g.1 = exists_integral_tuple_of_valuation_bound I)
    (h₂ : (exists_common_exceptional_integer I').move g.1 = exists_common_exceptional_integer I) {y : W.M.F} (h : finite_prime_integrable_all_steps W I' y) : finite_prime_integrable_all_steps W I (g • y) :=
  fun t => (h t).move h₁ h₂

theorem subspace_divisor_bounded_sublattice (𝒰 : Set (W.M.Sub Unit)) : IsBoundedSublattice (W.M.SubspaceDivisorData 𝒰 Unit) :=
  ⟨Fin_101.generated_sublattice_mem_divisor_data_1 (.top _), Fin_101.generated_sublattice_mem_divisor_data_1 (.bot _), (Fin_101.closed_subspace_divisor_family 𝒰).sup, (Fin_101.closed_subspace_divisor_family 𝒰).inf,
    fun _ => Fin_101.mem_divisor_data_of_approximation⟩

theorem prime_support_closed_box_cone (I : Finset prime_measure_index) : BoxCone {y | finite_prime_integrable_all_steps W I y} ∧ IsClosed {y | finite_prime_integrable_all_steps W I y} :=
  have h := subspace_divisor_bounded_sublattice (indexed_subobject_set W I)
  ⟨⟨h.zero_step, fun c _ => h.smul_step_bounds c, fun _ hx _ hy => h.sum_step_eq_finset_sup hx hy⟩, h.is_closed_of_scheme_subset⟩
theorem finite_prime_integrable_all_steps.mono {I J : Finset prime_measure_index} {y : W.M.F} (h : finite_prime_integrable_all_steps W I y) (blo_104 : J ⊆ I) : finite_prime_integrable_all_steps W J y :=
  fun t => Fin_101.subspace_divisor_of_le (𝒰 := indexed_subobject_set W I) (fun _ hU => hU.imp fun _ hU => ⟨hU.1.mono_left blo_104, hU.2⟩) (h t)
theorem finite_prime_integrable_all_steps.g {I I' : Finset prime_measure_index} {y : W.M.F} (h : finite_prime_integrable_all_steps W I y) {g : residue_coordinate_space} (hg : Renaming g.1 I')
    (hd : Disjoint I I') : finite_prime_integrable_all_steps W I (g • y) :=
  h.move (hg.move_eq_self_of_support hd.symm le_rfl) (move_exceptional_integer_of_disjoint hg hd)
theorem residue_model_supported_on_variables {I : Finset prime_measure_index} {y : W.M.F}
    (h : ∀ t, y.step t ∈ W.M.SubspaceDivisorData (configuration_subspaces configuration_space.EventualResidueModel W.F I) Unit) : supported_on_variables I y := fun g _ hg hd =>
  Mri_100.ext (funext fun t =>
    Fin_101.fixed_on_divisor_data (W.ratio_multiplier_eq g Unit) (fun _ hU => action_fixes_configuration_subspace hg hd.symm hU) (h t))
theorem supported_of_finite_filtration {I : Finset prime_measure_index} {x : configuration_space prime_measure_index} (h : x.FiniteLeftContinuousFiltration I) : supported_on_variables I (W.F x) := fun g _ hg hd => by
  rw [smul_eq_move_of_eventual_residue_model g ⟨I, h⟩, h.move_eq_self_of_support hg hd.symm]

theorem eventual_residue_model_bound {ι : Type} [Fintype ι] {S : W.M.Sub ι} (h : int_102.GeneratedSublattice W.arithmetic_bounds_of_common_scale ι S) :
    ∃ I, int_102.GeneratedSublattice (configuration_subspaces configuration_space.EventualResidueModel W.F I) ι S := by
  have mono : ∀ {ι : Type} [Fintype ι] {S : W.M.Sub ι} {I J : Finset prime_measure_index}, I ⊆ J →
      int_102.GeneratedSublattice (configuration_subspaces configuration_space.EventualResidueModel W.F I) ι S → int_102.GeneratedSublattice (configuration_subspaces configuration_space.EventualResidueModel W.F J) ι S :=
    fun hIJ => int_102.GeneratedSublattice.mono fun _ hU => .gen (residue_model_set_mono hIJ hU)
  induction h with
  | gen hU =>
    obtain ⟨x, a, ⟨I, on⟩, e⟩ := hU
    exact ⟨I, .gen ⟨x, a, ⟨I, on⟩, on, e⟩⟩
  | bot => exact ⟨∅, .bot _⟩
  | inf _ _ a b =>
    exact a.elim fun I a => b.elim fun J b =>
      ⟨I ∪ J, (mono Finset.subset_union_left a).inf (mono Finset.subset_union_right b)⟩
  | sup _ _ a b =>
    exact a.elim fun I a => b.elim fun J b =>
      ⟨I ∪ J, (mono Finset.subset_union_left a).sup (mono Finset.subset_union_right b)⟩
  | map t _ a => exact a.imp fun _ a => a.map t
  | comap t _ a => exact a.imp fun _ a => a.comap t

variable [W.IsDense]
theorem exists_controlled_lattice_approximation {ι : Type} [Fintype ι] (S : W.M.Sub ι) {ε : ℝ} (hε : 0 < ε) :
    ∃ T, int_102.GeneratedSublattice W.arithmetic_bounds_of_common_scale ι T ∧ Con_101.is_term_conditional_prod S T < ε :=
  (NormalizedMeasureAction.IsDense.dense (W := W) ι).ge (Set.mem_univ S) ε hε
theorem exists_configuration_approximation (y : W.M.F) {ε : ℝ} (hε : 0 < ε) : ∃ (I : Finset prime_measure_index) (y' : W.M.F), dist y y' ≤ ε ∧
    (Set.range y'.step).Finite ∧ ∀ t, int_102.GeneratedSublattice (configuration_subspaces configuration_space.EventualResidueModel W.F I) Unit (y'.step t) := by
  obtain ⟨z, hd, fin, differential_membership_iff⟩ := Metric.dense_iff.1 (Mri_100.dense_finite_step_filtrations (𝒟 := {S | int_102.GeneratedSublattice W.arithmetic_bounds_of_common_scale Unit S})
    (.top _) (.bot _) (fun _ a _ b => a.sup b) fun S _ => exists_controlled_lattice_approximation S) y ε hε
  have on : ∀ S ∈ fin.toFinset, ∃ I, int_102.GeneratedSublattice (configuration_subspaces configuration_space.EventualResidueModel W.F I) Unit S := fun S hS => by
    obtain ⟨t, rfl⟩ := fin.mem_toFinset.1 hS
    exact eventual_residue_model_bound (differential_membership_iff t)
  choose! I hI using on
  refine ⟨fin.toFinset.biUnion I, z, (Metric.mem_ball'.1 hd).le, fin, fun t => ?_⟩
  have mem : z.step t ∈ fin.toFinset := fin.mem_toFinset.2 ⟨t, rfl⟩
  exact (hI _ mem).mono fun _ hU => .gen (residue_model_set_mono (Finset.subset_biUnion_of_mem I mem) hU)
theorem supported_on_variables.exists_common_exceptional_integer {I I' : Finset prime_measure_index} {y : W.M.F} (h : supported_on_variables I y) (hd : Disjoint I' I) :
    finite_prime_integrable_all_steps W I' y := by
  intro t ε hε
  obtain ⟨T, hT, mab_100⟩ := exists_controlled_lattice_approximation (y.step t) hε
  obtain ⟨J, blo_104⟩ := eventual_residue_model_bound hT
  obtain ⟨σ, size, exists_weight_parity_involution, scaled_box_comparison, fix⟩ := exists_negating_reindexing I' (I ∪ J)
  obtain ⟨g, hg, -, move⟩ := move_eq_image_of_perm σ (fun n => congrArg (· + 2) (size n)) _ fix
  let γ : residue_coordinate_space := ⟨g, _, hg⟩
  have hy : γ • y = y := h γ _ hg (Finset.disjoint_union_right.2 ⟨hd.symm, scaled_box_comparison.symm.mono_left (by grind)⟩)
  have hJ' : Disjoint I' (J.image σ) := Finset.disjoint_left.2 fun n hn hn' => by
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hn'
    refine Finset.disjoint_left.1 scaled_box_comparison (Finset.mem_image_of_mem σ hn) ?_
    rw [← Equiv.Perm.mul_apply, exists_weight_parity_involution, Equiv.Perm.one_apply]
    grind
  refine ⟨(W.act.hom γ).app Unit T, (W.act.hom γ).exists_eventual_affine_exponent (fun U hU => .gen ?_) blo_104, ?_⟩
  · exact ⟨_, hJ', action_mem_configuration_subspaces (move J).1 (move J).2 hU⟩
  · rw [← hy, smul_step]
    exact (Fin_101.submodule_product_control (W.ratio_multiplier_eq γ Unit) _ _).trans_lt mab_100

end Ari_102.PrimeLocalAnalysis
