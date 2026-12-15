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

private theorem rel_sup_of_chain {r s : Setoid (local_residue_space prime_measure_index)} {ω μ ω' : local_residue_space prime_measure_index} (h₁ : r ω μ)
    (h₂ : s μ ω') : (r ⊔ s) ω ω' :=
  (r ⊔ s).iseqv.trans (le_sup_left (b := s) h₁) (le_sup_right (a := r) h₂)

theorem integral_exceptional_join (A I : Finset prime_measure_index) : exists_integral_tuple_of_valuation_bound (A \ I) = exists_integral_tuple_of_valuation_bound A ⊔ exists_common_exceptional_integer I := by
  refine le_antisymm (fun ω ω' h => ?_)
    (sup_le (coefficient_order_condition.finite_index_bound_antitone Finset.sdiff_subset) coefficient_order_condition.exceptional_index_le_complement_bound)
  simp only [coefficient_order_condition.invariant_pair_approximation_iff, Finset.mem_sdiff] at h
  exact rel_sup_of_chain (μ := fun n => if n ∈ I then ω n else ω' n)
    (coefficient_order_condition.invariant_pair_approximation_iff.2 fun _ _ => by grind) (coefficient_order_condition.uniform_criterion_iff_congruent.2 fun _ _ => by grind)

theorem prime_events_inter_eq_inf (A I : Finset prime_measure_index) : exists_common_exceptional_integer (A \ I) = exists_integral_tuple_of_valuation_bound I ⊓ exists_common_exceptional_integer A :=
  Setoid.ext fun _ _ => by
    simp only [Setoid.inf_iff_and, coefficient_order_condition.invariant_pair_approximation_iff, coefficient_order_condition.uniform_criterion_iff_congruent, Finset.mem_sdiff]; grind

theorem integral_bound_meet (I J : Finset prime_measure_index) : exists_integral_tuple_of_valuation_bound (I ∪ J) = exists_integral_tuple_of_valuation_bound I ⊓ exists_integral_tuple_of_valuation_bound J :=
  FiniteMeasureModels.integral_bound_meet I J

theorem exceptional_integer_union (I J : Finset prime_measure_index) : exists_common_exceptional_integer (I ∪ J) = exists_common_exceptional_integer I ⊔ exists_common_exceptional_integer J := by
  refine le_antisymm (fun ω ω' h => ?_)
    (sup_le (coefficient_order_condition.exceptional_integer_mono Finset.subset_union_left) (coefficient_order_condition.exceptional_integer_mono Finset.subset_union_right))
  simp only [coefficient_order_condition.uniform_criterion_iff_congruent, Finset.mem_union, not_or] at h
  exact rel_sup_of_chain (μ := fun n => if n ∈ I then ω' n else ω n)
    (coefficient_order_condition.uniform_criterion_iff_congruent.2 fun _ _ => by grind) (coefficient_order_condition.uniform_criterion_iff_congruent.2 fun _ _ => by grind)

theorem move_exceptional_integer_of_disjoint {g : residue_coordinate_space} {I I' : Finset prime_measure_index} (hg : Renaming g.1 I')
    (hd : Disjoint I I') : (exists_common_exceptional_integer I).move g.1 = exists_common_exceptional_integer I := by
  rw [FiniteMeasureModels.integral_tuple_inf_union hd, RelationTerm.move_inf, hg.move_prefix_image.1,
    (hg.mono Finset.subset_union_right).move_prefix_image.2]

theorem smul_step (g : residue_coordinate_space) (y : W.M.F) (t : ℝ) :
    (g • y).step t = (W.act.hom g).app Unit (y.step t) := rfl

theorem action_mem_configuration_subspaces {g : residue_coordinate_space} {J J' : Finset prime_measure_index} (h₁ : (exists_integral_tuple_of_valuation_bound J).move g.1 = exists_integral_tuple_of_valuation_bound J')
    (h₂ : (exists_common_exceptional_integer J).move g.1 = exists_common_exceptional_integer J') {U : W.M.Sub Unit} (hU : U ∈ configuration_subspaces configuration_space.EventualResidueModel W.F J) :
    (W.act.hom g).app Unit U ∈ configuration_subspaces configuration_space.EventualResidueModel W.F J' := by
  obtain ⟨x, a, -, hx, rfl⟩ := hU
  exact ⟨_, a, ⟨_, hx.move h₁ h₂⟩, hx.move h₁ h₂, W.map_step_move g x a ⟨_, hx⟩⟩

theorem residue_model_set_mono {I J : Finset prime_measure_index} (h : I ⊆ J) :
    configuration_subspaces configuration_space.EventualResidueModel W.F I ⊆ configuration_subspaces configuration_space.EventualResidueModel W.F J :=
  fun _ ⟨x, a, hp, hx, e⟩ => ⟨x, a, hp, coefficient_order_condition.finite_left_continuous_filtration_mono_1 hx h, e⟩

theorem action_fixes_configuration_subspace {g : residue_coordinate_space} {I J : Finset prime_measure_index} (hg : Renaming g.1 I)
    (hd : Disjoint I J)
    {U : W.M.Sub Unit} (hU : U ∈ configuration_subspaces configuration_space.EventualResidueModel W.F J) : (W.act.hom g).app Unit U = U := by
  obtain ⟨x, a, hx, hxJ, rfl⟩ := hU
  rw [W.map_step_move g x a hx, hxJ.move_eq_self_of_support hg hd]

theorem finite_prime_integrability_condition.move {g : residue_coordinate_space} {I I' : Finset prime_measure_index} (h₁ : (exists_integral_tuple_of_valuation_bound I').move g.1 = exists_integral_tuple_of_valuation_bound I)
    (h₂ : (exists_common_exceptional_integer I').move g.1 = exists_common_exceptional_integer I) {ι : Type} [Fintype ι] {S : W.M.Sub ι} (h : finite_prime_integrability_condition W I' S) :
    finite_prime_integrability_condition W I ((W.act.hom g).app ι S) := by
  refine Fin_101.map_subspace_divisor_data (W.ratio_multiplier_eq g ι) (fun U hU => ?_) h
  obtain ⟨J, blo_104, hU⟩ := hU
  obtain ⟨A, hA⟩ := g.2
  obtain ⟨hfB, h_loc_20375⟩ := (hA.mono (Finset.subset_union_right (s₁ := J ∪ I'))).move_prefix_image
  have hJ' : J ⊆ (J ∪ I' ∪ A) \ I' := Finset.subset_sdiff.2
    ⟨Finset.subset_union_left.trans Finset.subset_union_left, blo_104.symm⟩
  refine ⟨(J ∪ I' ∪ A) \ I, Finset.disjoint_sdiff, action_mem_configuration_subspaces ?_ ?_ (residue_model_set_mono hJ' hU)⟩
  · rw [integral_exceptional_join, RelationTerm.move_sup, hfB, h₂, ← integral_exceptional_join]
  · rw [prime_events_inter_eq_inf, RelationTerm.move_inf, h₁, h_loc_20375, ← prime_events_inter_eq_inf]

theorem finite_prime_integrable_all_steps.move {g : residue_coordinate_space} {I I' : Finset prime_measure_index} (h₁ : (exists_integral_tuple_of_valuation_bound I').move g.1 = exists_integral_tuple_of_valuation_bound I)
    (h₂ : (exists_common_exceptional_integer I').move g.1 = exists_common_exceptional_integer I) {y : W.M.F} (h : finite_prime_integrable_all_steps W I' y) :
    finite_prime_integrable_all_steps W I (g • y) := fun t => finite_prime_integrability_condition.move h₁ h₂ (h t)

theorem subspace_divisor_bounded_sublattice (𝒰 : Set (W.M.Sub Unit)) : IsBoundedSublattice (W.M.SubspaceDivisorData 𝒰 Unit) where
  top := by
    rw [← int_102.Sub.matrix_preimage_zero (ι := Unit) (⊥ : W.M.Sub Unit)]
    exact Fin_101.mem_divisor_data_of_generated (int_102.GeneratedSublattice.comap 0 (int_102.GeneratedSublattice.bot Unit))
  bot := Fin_101.mem_divisor_data_of_generated (int_102.GeneratedSublattice.bot Unit)
  sup := (Fin_101.closed_subspace_divisor_family 𝒰).sup
  inf := (Fin_101.closed_subspace_divisor_family 𝒰).inf
  lim := fun _ => Fin_101.mem_divisor_data_of_approximation

theorem prime_support_closed_box_cone (I : Finset prime_measure_index) :
    BoxCone {y | finite_prime_integrable_all_steps W I y} ∧ IsClosed {y | finite_prime_integrable_all_steps W I y} :=
  have h := subspace_divisor_bounded_sublattice (W := W) (indexed_subobject_set W I)
  ⟨⟨h.zero_step, fun c _ => h.smul_step_bounds c, fun _ hx _ => h.sum_step_eq_finset_sup hx⟩, h.is_closed_of_scheme_subset⟩

theorem finite_prime_integrable_all_steps.mono {I J : Finset prime_measure_index} {y : W.M.F} (h : finite_prime_integrable_all_steps W I y)
    (blo_104 : J ⊆ I) : finite_prime_integrable_all_steps W J y :=
  fun t => Fin_101.subspace_divisor_of_le (𝒰 := indexed_subobject_set W I) (𝒰' := indexed_subobject_set W J)
    (fun _ ⟨I', hd, hU⟩ => ⟨I', hd.mono_left blo_104, hU⟩) (h t)

theorem finite_prime_integrable_all_steps.g {I I' : Finset prime_measure_index} {y : W.M.F} (h : finite_prime_integrable_all_steps W I y) {g : residue_coordinate_space}
    (hg : Renaming g.1 I') (hd : Disjoint I I') : finite_prime_integrable_all_steps W I (g • y) := by
  refine h.move ?_ (move_exceptional_integer_of_disjoint hg hd)
  rw [← Finset.union_sdiff_cancel_right hd, integral_exceptional_join, RelationTerm.move_sup,
    (hg.mono Finset.subset_union_right).move_prefix_image.1, hg.move_prefix_image.2]

theorem residue_model_supported_on_variables {I : Finset prime_measure_index} {y : W.M.F}
    (h : ∀ t, y.step t ∈ W.M.SubspaceDivisorData (configuration_subspaces configuration_space.EventualResidueModel W.F I) Unit) : supported_on_variables I y :=
  fun g _ hg hd => Mri_100.ext (funext fun t => by
    rw [smul_step]
    exact Fin_101.fixed_on_divisor_data (W.ratio_multiplier_eq g Unit)
        (fun _ => action_fixes_configuration_subspace hg hd.symm) (h t))

theorem supported_of_finite_filtration {I : Finset prime_measure_index} {x : configuration_space prime_measure_index} (h : x.FiniteLeftContinuousFiltration I) : supported_on_variables I (W.F x) :=
  residue_model_supported_on_variables fun t => Fin_101.mem_divisor_data_of_generated (.gen ⟨x, t, ⟨I, h⟩, h, rfl⟩)

theorem eventual_residue_model_bound {ι : Type} [Fintype ι] {S : W.M.Sub ι} (h : int_102.GeneratedSublattice W.arithmetic_bounds_of_common_scale ι S) :
    ∃ I, int_102.GeneratedSublattice (configuration_subspaces configuration_space.EventualResidueModel W.F I) ι S := by
  induction h with
  | gen hU => obtain ⟨x, a, ⟨I, hI⟩, rfl⟩ := hU; exact ⟨I, .gen ⟨x, a, ⟨I, hI⟩, hI, rfl⟩⟩
  | bot ι => exact ⟨∅, .bot ι⟩
  | inf _ _ hA hB | sup _ _ hA hB =>
    obtain ⟨⟨I, hI⟩, J, blo_104⟩ := And.intro hA hB
    exact ⟨I ∪ J, by
      constructor <;> [exact hI.mono fun _ hU => .gen (residue_model_set_mono Finset.subset_union_left hU);
        exact blo_104.mono fun _ hU => .gen (residue_model_set_mono Finset.subset_union_right hU)]⟩
  | map t _ hA => exact hA.imp fun _ => .map t
  | comap t _ hB => exact hB.imp fun _ => .comap t

variable [W.IsDense]

theorem exists_controlled_lattice_approximation {ι : Type} [Fintype ι] (S : W.M.Sub ι) {ε : ℝ} (hε : 0 < ε) :
    ∃ T, int_102.GeneratedSublattice W.arithmetic_bounds_of_common_scale ι T ∧ Con_101.is_term_conditional_prod S T < ε :=
  (show S ∈ W.M.SubspaceDivisorData W.arithmetic_bounds_of_common_scale ι by rw [NormalizedMeasureAction.IsDense.dense]; trivial) ε hε

theorem exists_configuration_approximation (y : W.M.F) {ε : ℝ} (hε : 0 < ε) : ∃ (I : Finset prime_measure_index) (y' : W.M.F),
    dist y y' ≤ ε ∧ (Set.range y'.step).Finite ∧
    ∀ t, int_102.GeneratedSublattice (configuration_subspaces configuration_space.EventualResidueModel W.F I) Unit (y'.step t) := by
  obtain ⟨z, hz, fin, differential_membership_iff⟩ := Metric.dense_iff.1
    (Mri_100.dense_finite_step_filtrations (𝒟 := {S | int_102.GeneratedSublattice W.arithmetic_bounds_of_common_scale Unit S}) (.gen W.top_mem_place_system) (.bot Unit)
      (fun _ ha _ => .sup ha) fun a _ => exists_controlled_lattice_approximation a) y ε hε
  have := fin.fintype
  choose names h_loc_15201 using fun S : Set.range z.step => eventual_residue_model_bound (S.2.choose_spec ▸ differential_membership_iff _)
  exact ⟨Finset.univ.sup names, z, (Metric.mem_ball'.1 hz).le, fin, fun t =>
    (h_loc_15201 ⟨_, t, rfl⟩).mono fun _ hU =>
      .gen (residue_model_set_mono (Finset.le_sup (Finset.mem_univ ⟨_, t, rfl⟩)) hU)⟩

private theorem exceptional_integer_perm {τ : ℕ → Equiv.Perm ℕ} (inv : Function.Involutive (permute_prime_index τ))
    (A : Finset prime_measure_index) : RelationTerm.move (coordinatewise_perm τ) (exists_integral_tuple_of_valuation_bound (A.image (permute_prime_index τ))) = exists_integral_tuple_of_valuation_bound A ∧
      RelationTerm.move (coordinatewise_perm τ) (exists_common_exceptional_integer (A.image (permute_prime_index τ))) = exists_common_exceptional_integer A := by
  have point (ω : characteristic_locus) (m : prime_measure_index) : coordinatewise_perm τ ω (permute_prime_index τ m) = ω m := by
    simp only [coordinatewise_perm, permute_prime_index, Equiv.coe_fn_mk]; rw [Equiv.symm_apply_apply]; rfl
  simp only [RelationTerm.move, FiniteMeasureModels.coordinate_perm_symm inv]
  refine ⟨Setoid.ext fun ω ω' => ?_, Setoid.ext fun ω ω' => ?_⟩ <;>
    simp only [Setoid.comap_rel, coefficient_order_condition.invariant_pair_approximation_iff, coefficient_order_condition.uniform_criterion_iff_congruent]
  · rw [Finset.forall_mem_image]; simp only [point]; rfl
  · rw [inv.surjective.forall]; simp only [inv.injective.mem_finset_image, point]; rfl

theorem supported_on_variables.exists_common_exceptional_integer {I I' : Finset prime_measure_index} {y : W.M.F} (h : supported_on_variables I y) (hd : Disjoint I' I) :
    finite_prime_integrable_all_steps W I' y := by
  refine (prime_support_closed_box_cone I').2.closure_subset (Metric.mem_closure_iff.2 fun ε hε => ?_)
  obtain ⟨J, z, hz, -, differential_membership_iff⟩ := exists_configuration_approximation y (half_pos hε)
  obtain ⟨g, I'', scaled_box_comparison, ex⟩ := exists_disjoint_translate I' (I ∪ J)
  simp only [Finset.disjoint_union_right] at scaled_box_comparison
  have fix : g • y = y := h g _ (residue_index_sets_compatible.renaming ex).1
      (Finset.disjoint_union_right.2 ⟨hd.symm, scaled_box_comparison.2.1.symm⟩)
  obtain ⟨τ, hg, inv, prime_degree_bounds_map_cast_int_matrix, -⟩ := ex
  obtain ⟨h_arg_14531, h_arg_9949⟩ := exceptional_integer_perm inv I'
  rw [← hg, prime_degree_bounds_map_cast_int_matrix] at h_arg_14531 h_arg_9949
  refine ⟨g • z, finite_prime_integrable_all_steps.move h_arg_14531 h_arg_9949 fun t => Fin_101.mem_divisor_data_of_generated
    (int_102.GeneratedSublattice.mono (𝒱 := indexed_subobject_set W I'') (fun _ hU => .gen ⟨J, scaled_box_comparison.2.2, hU⟩) (differential_membership_iff t)),
    by rw [← fix, _root_.dist_smul]; linarith⟩

end Ari_102.PrimeLocalAnalysis
