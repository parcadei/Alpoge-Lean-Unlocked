module

public import P.ExistsLipschitzRemainder_M12605
import P.UniformCriterionIffCongruent_M12953

@[expose] public section

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
variable {Γ Δ Θ : Type}

namespace FiniteMeasureModels
theorem is_iff_ker_eq {J : Finset prime_measure_index} {E : characteristic_locus → Γ} : (FilteredNilpotentGenerators.extract_weighted_indices J).Is E ↔ Setoid.ker E = exists_integral_tuple_of_valuation_bound J := Iff.rfl

theorem depends_on_of_finite_support {J : Finset prime_measure_index} {E : characteristic_locus → Γ} (h : (FilteredNilpotentGenerators.extract_weighted_indices J).Is E) : DependsOn E (J : Set prime_measure_index) :=
  depends_on_iff_kernel_condition.2 (is_iff_ker_eq.1 h).ge

theorem siegel_uniformization_of_card_eq [Fintype Γ] {J : Finset prime_measure_index} {E : characteristic_locus → Γ} (h : (FilteredNilpotentGenerators.extract_weighted_indices J).Is E)
    (card : Fintype.card (finite_configuration_1 J) = Fintype.card Γ) : siegel_uniformization_1 E := by
  have inj : Function.Injective fun x => E (exists_countable_compatible_extension J x) := fun x y e => by
    have : exists_integral_tuple_of_valuation_bound J (exists_countable_compatible_extension J x) (exists_countable_compatible_extension J y) := (is_iff_ker_eq.1 h).le e
    exact (projection_extension J x).symm.trans (Eq.trans this (projection_extension J y))
  have := siegel_uniformization_comp_equiv (finite_projection_uniformization J) (Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).2 ⟨inj, card⟩))
  simpa only [Equiv.ofBijective_apply, apply_extension_projection (depends_on_of_finite_support h)] using this

theorem singleton_configuration_card {q : ℕ} (hq : 2 ≤ q) (l : ℕ) : Fintype.card (finite_configuration_1 {sum_sq_norm_inner_matrix_mul_vec_eq q l}) = q := by
  rw [Fintype.card_pi, Finset.prod_coe_sort {sum_sq_norm_inner_matrix_mul_vec_eq q l} fun n => Fintype.card (Fin (SizedAtLeastTwo.size n)),
    Finset.prod_singleton, Fintype.card_fin]
  exact Nat.sub_add_cancel hq

theorem exists_disjoint_configuration_card (I : Finset prime_measure_index) {q : ℕ} (hq : 0 < q) :
    ∃ J : Finset prime_measure_index, Disjoint I J ∧ Fintype.card (finite_configuration_1 J) = q := by
  rcases (Nat.succ_le_of_lt hq).eq_or_lt with rfl | hq
  · exact ⟨∅, Finset.disjoint_empty_right I, by simp⟩
  obtain ⟨l, hl⟩ := Infinite.exists_notMem_finset (I.image Prod.snd)
  exact ⟨{sum_sq_norm_inner_matrix_mul_vec_eq q l}, Finset.disjoint_singleton_right.2 fun h => hl (Finset.mem_image_of_mem Prod.snd h),
    singleton_configuration_card hq l⟩
end FiniteMeasureModels

theorem finsupp_dual_coordinate_relation (Γ : Type) [Fintype Γ] [Nonempty Γ] (I : Finset prime_measure_index) :
    ∃ (E : characteristic_locus → Γ) (J : Finset prime_measure_index), Disjoint I J ∧ siegel_uniformization_1 E ∧ (FilteredNilpotentGenerators.extract_weighted_indices J).Is E := by
  obtain ⟨J, hd, card⟩ := FiniteMeasureModels.exists_disjoint_configuration_card I (Fintype.card_pos (α := Γ))
  let e := Fintype.equivOfCardEq card
  exact ⟨fun ω => e (fin_110 J ω), J, hd, FiniteMeasureModels.siegel_uniformization_comp_equiv (finite_projection_uniformization J) e, Setoid.ext fun _ _ => e.injective.eq_iff⟩

theorem exists_independent_subset_rank_bound (Γ : Type) [Fintype Γ] [Nonempty Γ] {Z : characteristic_locus → Δ} (h : Loc Z) :
    ∃ E : characteristic_locus → Γ, siegel_uniformization_1 E ∧ Indep E Z :=
  let ⟨I, hI⟩ := h
  let ⟨E, _, hd, hE, blo_104⟩ := finsupp_dual_coordinate_relation Γ I
  ⟨E, hE, indep_of_disjoint_supports (FiniteMeasureModels.depends_on_of_finite_support blo_104) hI hd.symm⟩

namespace FiniteMeasureModels
theorem measure_and_comm {X : Type} [Fintype X] (p q : X → Prop) [Fintype {x // p x}] [Nonempty {x // p x}] :
    complex_function_condition_2.thi_100 (fun x : {x // p x} => q x) * complex_function_condition_2.thi_100 p = complex_function_condition_2.thi_100 fun x => q x ∧ p x := by
  classical
  have pos : (Fintype.card {x // p x} : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  unfold complex_function_condition_2.thi_100
  rw [← Fintype.card_subtype p, div_mul_div_cancel₀ pos]
  congr 2
  exact Finset.card_bij (fun x _ => x.1) (fun x hx => by simpa [x.2] using hx) (fun _ _ _ _ => Subtype.ext)
    fun x hx => by simpa [and_comm] using hx

theorem exists_exceptional_set_of_average_bound {Z' : characteristic_locus → Δ} {E : characteristic_locus → Θ} (h' : Loc Z') (hE : Loc E) (I : Finset prime_measure_index) :
    ∃ (φ : Set.range E → characteristic_locus → Δ) (J : Finset prime_measure_index), Disjoint I J ∧ (∀ e, DependsOn (φ e) (J : Set prime_measure_index)) ∧
      ∀ e z, thi_100 (fun ω => φ e ω = z) * thi_100 (fun ω => E ω = e) = thi_100 fun ω => Z' ω = z ∧ E ω = e := by
  classical
  obtain ⟨K, hK', hK⟩ := exists_common_finite_support_1 h' hE
  have := hE.finite_range_of_map_mem_finset.fintype
  let fib : Set.range E → Type := fun e => {x : finite_configuration_1 K // E (exists_countable_compatible_extension K x) = e}
  have : ∀ e, Nonempty (fib e) := fun ⟨_, ω, e⟩ => ⟨⟨fin_110 K ω, (apply_extension_projection hK ω).trans e⟩⟩
  obtain ⟨T, J, hd, hT, blo_104⟩ := finsupp_dual_coordinate_relation (∀ e, fib e) I
  refine ⟨fun e ω => Z' (exists_countable_compatible_extension K (T ω e).1), J, hd,
    fun e => depends_on_of_observable (depends_on_of_finite_support blo_104) (observable_relation_comp_1 T fun t => Z' (exists_countable_compatible_extension K (t e).1)), fun e z => ?_⟩
  rw [uniform_event_pullback_eq ((joint_iff_marginals_and_independence (E := fun e ω => T ω e)).1 hT |>.1 e) fun x => Z' (exists_countable_compatible_extension K x.1) = z,
    event_weight_eq_finite_weight (depends_on_of_observable hK (observable_relation_comp_1 E (· = e.1))),
    event_weight_eq_finite_weight (I := K) fun ω ω' eq => congrArg₂ (fun a b => a = z ∧ b = e.1) (hK' eq) (hK eq)]
  exact measure_and_comm (fun x => E (exists_countable_compatible_extension K x) = e) fun x => Z' (exists_countable_compatible_extension K x) = z
end FiniteMeasureModels

theorem characteristic_locus_compatibility_1.exists_disjoint_reindexing {Z : characteristic_locus → Γ} {Z' : characteristic_locus → Δ} {E : characteristic_locus → Θ} (h : characteristic_locus_compatibility_1 Z Z' E) (hE : observable_relation E Z)
    {I : Finset prime_measure_index} (hI : DependsOn Z (I : Set prime_measure_index)) : ∃ (g : residue_coordinate_space) (I₁ : Finset prime_measure_index), Disjoint I I₁ ∧
      prime_power_lift_condition_reindex g Z = Z ∧ observable_relation (prime_power_lift_condition_reindex g Z') (exi_114 E (fin_110 I₁)) := by
  obtain ⟨int_109, hZ', h_loc_1938, cond⟩ := h
  obtain ⟨φ, J, hd, dep, law⟩ := FiniteMeasureModels.exists_exceptional_set_of_average_bound hZ' h_loc_1938 I
  let Y : characteristic_locus → Δ := fun ω => φ ⟨E ω, ω, rfl⟩ ω
  have hY : observable_relation Y (exi_114 E (fin_110 J)) := fun ω ω' e => by
    have e₁ : (⟨E ω, ω, rfl⟩ : Set.range E) = ⟨E ω', ω', rfl⟩ := Subtype.ext (congrArg Prod.fst e)
    simp only [Y, e₁]
    exact dep _ (coefficient_order_condition.invariant_pair_approximation_iff.1 (congrArg Prod.snd e))
  have sta_101 : residue_families_compatible (exi_114 Z Z') (exi_114 Z Y) := fun ⟨c, z⟩ => by
    simp only [Prod.mk.injEq]
    by_cases hc : ∃ h_loc_16306, Z h_loc_16306 = c
    swap
    · rw [FiniteMeasureModels.measure_eq_zero_of_forall_not fun ω hω => hc ⟨ω, hω.1⟩, FiniteMeasureModels.measure_eq_zero_of_forall_not fun ω hω => hc ⟨ω, hω.1⟩]
    obtain ⟨h_loc_16306, rfl⟩ := hc
    have e₁ : thi_100 (fun ω => Z ω = Z h_loc_16306 ∧ Z' ω = z) = thi_100 fun ω => Z ω = Z h_loc_16306 ∧ Z' ω = z ∧ E ω = E h_loc_16306 :=
      FiniteMeasureModels.frame_matrix_congr fun ω => and_congr_right fun e => (and_iff_left (hE _ _ e)).symm
    have e₂ : thi_100 (fun ω => Z ω = Z h_loc_16306 ∧ E ω = E h_loc_16306) = thi_100 fun ω => Z ω = Z h_loc_16306 :=
      FiniteMeasureModels.frame_matrix_congr fun ω => and_iff_left_of_imp (hE _ _)
    have e₃ : thi_100 (fun ω => Z ω = Z h_loc_16306 ∧ Y ω = z) = thi_100 fun ω => Z ω = Z h_loc_16306 ∧ φ ⟨E h_loc_16306, h_loc_16306, rfl⟩ ω = z :=
      FiniteMeasureModels.frame_matrix_congr fun ω => and_congr_right fun e => by
        have : (⟨E ω, ω, rfl⟩ : Set.range E) = ⟨E h_loc_16306, h_loc_16306, rfl⟩ := Subtype.ext (hE _ _ e)
        simp only [Y, this]
    refine mul_right_cancel₀ (FiniteMeasureModels.realization_order_pos (A := fun ω => E ω = E h_loc_16306) (h_loc_1938.comp (· = E h_loc_16306)) rfl).ne' ?_
    rw [e₁, cond, e₂, e₃, (indep_of_disjoint_supports hI (dep _) hd).2.2, mul_assoc, law]
  obtain ⟨g, hg, hg'⟩ := FiniteMeasureModels.weight_three_modular_form_comparison (int_109.exi_114 hZ') (int_109.exi_114 ((h_loc_1938.exi_114 (FiniteMeasureModels.loc_finite_coordinate_projection J)).smooth_curve_pair_function hY)) sta_101
  exact ⟨g, J, hd, hg, hg' ▸ hY⟩

namespace FiniteMeasureModels
theorem moved_realization {B : FilteredNilpotentGenerators} {Z : characteristic_locus → Γ} (h : B.Is Z) (g : residue_coordinate_space) : (B.move g).Is (prime_power_lift_condition_reindex g Z) :=
  congrArg (RelationTerm.move g.1) h
theorem filtered_generator_condition_move {B : FilteredNilpotentGenerators} {Z : characteristic_locus → Γ} (h : B.filtered_generator_condition_1 Z) (g : residue_coordinate_space) : (B.move g).filtered_generator_condition_1 (prime_power_lift_condition_reindex g Z) :=
  coefficient_order_condition.monotone_move g.1 h
theorem filtered_generator_move {B : FilteredNilpotentGenerators} {Z : characteristic_locus → Γ} (h : B.filtered_generator_condition Z) (g : residue_coordinate_space) : (B.move g).filtered_generator_condition (prime_power_lift_condition_reindex g Z) :=
  ⟨h.1.prime_power_lift_condition_reindex g, coefficient_order_condition.monotone_move g.1 h.2⟩
theorem move_inverse_eq_indices (B : FilteredNilpotentGenerators) : B.move B.g⁻¹ = FilteredNilpotentGenerators.extract_weighted_indices B.I := by
  rw [FilteredNilpotentGenerators.move, inv_mul_cancel, FilteredNilpotentGenerators.extract_weighted_indices]

theorem extracted_indices_satisfy_generator_condition {I J : Finset prime_measure_index} (hd : Disjoint I J) {Z : characteristic_locus → Γ} (h : DependsOn Z (J : Set prime_measure_index)) :
    (FilteredNilpotentGenerators.extract_weighted_indices I).filtered_generator_condition Z :=
  ⟨⟨J, h⟩, fun _ _ e => h fun n hn => coefficient_order_condition.uniform_criterion_iff_congruent.1 e n (Finset.disjoint_right.1 hd hn)⟩

theorem integral_tuple_inf_union {I J : Finset prime_measure_index} (hd : Disjoint I J) : exists_common_exceptional_integer I = exists_integral_tuple_of_valuation_bound J ⊓ exists_common_exceptional_integer (I ∪ J) := by
  refine le_antisymm (le_inf ?_ (coefficient_order_condition.exceptional_integer_mono Finset.subset_union_left)) ?_
  · exact fun _ _ e => coefficient_order_condition.invariant_pair_approximation_iff.2 fun n hn => coefficient_order_condition.uniform_criterion_iff_congruent.1 e n (Finset.disjoint_right.1 hd hn)
  · rw [← Finset.union_sdiff_cancel_left hd]
    simpa using coefficient_order_condition.exceptional_inf_le (I := I) (I' := I ∪ J)

theorem exists_residue_reindex [Fintype Γ] {I J : Finset prime_measure_index} (hd : Disjoint I J) {X Y : characteristic_locus → Γ}
    (hX : (FilteredNilpotentGenerators.extract_weighted_indices I).Is X) (hY : (FilteredNilpotentGenerators.extract_weighted_indices J).Is Y) (h_loc_6993 : siegel_uniformization_1 X) (h_loc_7414 : siegel_uniformization_1 Y) :
    ∃ g : residue_coordinate_space, prime_power_lift_condition_reindex g Y = X ∧ (exists_common_exceptional_integer J).move g.1 = exists_common_exceptional_integer I := by
  have dX := depends_on_of_finite_support hX
  have lift_radius := depends_on_of_finite_support hY
  have ind := indep_of_disjoint_supports dX lift_radius hd
  obtain ⟨g, exists_polynomial_lift_with_support, hg⟩ := conj (Finset.union_comm J I ▸ depends_on_pair_union lift_radius dX) (depends_on_pair_union dX lift_radius)
    (joint_law_eq_of_uniform_indep ind.symm ind (uniformizations_equivalent h_loc_7414 h_loc_6993) (uniformizations_equivalent h_loc_6993 h_loc_7414))
  have hXY : prime_power_lift_condition_reindex g X = Y := funext fun ω => congrArg Prod.snd (congrFun hg ω)
  refine ⟨g, funext fun ω => congrArg Prod.fst (congrFun hg ω), ?_⟩
  rw [integral_tuple_inf_union hd.symm, RelationTerm.move_inf, Finset.union_comm J I, exists_polynomial_lift_with_support.move_prefix_image.2, ← is_iff_ker_eq.1 hX, ← ker_reindex_eq_move, hXY,
    is_iff_ker_eq.1 hY, ← integral_tuple_inf_union hd]

theorem exists_orbit_reindex [Fintype Γ] {B B' : FilteredNilpotentGenerators} {X Y : characteristic_locus → Γ} (hX : B.Is X) (hY : B'.Is Y) (h_loc_6993 : siegel_uniformization_1 X)
    (h_loc_7414 : siegel_uniformization_1 Y) : ∃ g : residue_coordinate_space, prime_power_lift_condition_reindex g Y = X ∧ (B'.move g).local_orbit_comparison = B.local_orbit_comparison := by
  have : Nonempty Γ := ⟨X 0⟩
  obtain ⟨E, J, hd, successor_subspace, hE⟩ := finsupp_dual_coordinate_relation Γ (B.I ∪ B'.I)
  rw [Finset.disjoint_union_left] at hd
  obtain ⟨g, hg, cg⟩ := exists_residue_reindex hd.1 (move_inverse_eq_indices B ▸ moved_realization hX B.g⁻¹) hE (h_loc_6993.prime_power_lift_condition_reindex _) successor_subspace
  obtain ⟨k, hk, arithmetic_analytic_parametrization_base_change⟩ := exists_residue_reindex hd.2.symm hE (move_inverse_eq_indices B' ▸ moved_realization hY B'.g⁻¹) successor_subspace (h_loc_7414.prime_power_lift_condition_reindex _)
  refine ⟨B.g * (g * (k * B'.g⁻¹)), ?_, ?_⟩
  · rw [reindex_mul, reindex_mul, reindex_mul, hk, hg, reindex_inv_cancel]
  · change RelationTerm.move B.g.1 (RelationTerm.move g.1 (RelationTerm.move k.1 (B'.move B'.g⁻¹).local_orbit_comparison)) = _
    rw [move_inverse_eq_indices]
    exact congrArg (RelationTerm.move B.g.1) ((congrArg (RelationTerm.move g.1) arithmetic_analytic_parametrization_base_change).trans cg)

theorem integral_bound_meet (I J : Finset prime_measure_index) : exists_integral_tuple_of_valuation_bound (I ∪ J) = exists_integral_tuple_of_valuation_bound I ⊓ exists_integral_tuple_of_valuation_bound J :=
  Setoid.ext fun _ _ => by
    simp only [Setoid.inf_iff_and, coefficient_order_condition.invariant_pair_approximation_iff, Finset.forall_mem_union]
end FiniteMeasureModels

theorem Indep.periodic_relation_of_coefficients {Z : characteristic_locus → Γ} {Z' : characteristic_locus → Δ} (h : Indep Z Z') : ∃ B : FilteredNilpotentGenerators, B.filtered_generator_condition_1 Z ∧ B.filtered_generator_condition Z' := by
  obtain ⟨I, hI⟩ := h.1
  obtain ⟨k, J, hd, blo_104⟩ := FiniteMeasureModels.exists_disjoint_dependency_set h.2.1 I
  have ind := indep_of_disjoint_supports hI blo_104 hd
  obtain ⟨g, hg, hg'⟩ := FiniteMeasureModels.weight_three_modular_form_comparison (ind.1.exi_114 ind.2.1) (h.1.exi_114 h.2.1)
    (FiniteMeasureModels.joint_law_eq_of_uniform_indep ind h (fun _ => rfl) (FiniteMeasureModels.residue_compatible_of_local h.2.1 k))
  have on : (FilteredNilpotentGenerators.extract_weighted_indices I).filtered_generator_condition_1 Z := depends_on_iff_kernel_condition.1 hI
  exact ⟨(FilteredNilpotentGenerators.extract_weighted_indices I).move g, hg ▸ FiniteMeasureModels.filtered_generator_condition_move on g, hg' ▸ FiniteMeasureModels.filtered_generator_move (FiniteMeasureModels.extracted_indices_satisfy_generator_condition hd blo_104) g⟩

theorem siegel_uniformization_1.periodic_relation_of_coefficients [Fintype Γ] {E : characteristic_locus → Γ} {Z : characteristic_locus → Δ} (hE : siegel_uniformization_1 E) (h : Indep E Z) :
    ∃ B : FilteredNilpotentGenerators, B.Is E ∧ B.filtered_generator_condition Z := by
  have : Nonempty Γ := ⟨E 0⟩
  obtain ⟨I, hI⟩ := h.2.1
  obtain ⟨E₀, J, hd, u₀, blo_104⟩ := finsupp_dual_coordinate_relation Γ I
  have ind := indep_of_disjoint_supports (FiniteMeasureModels.depends_on_of_finite_support blo_104) hI hd.symm
  obtain ⟨g, hg, hg'⟩ := FiniteMeasureModels.weight_three_modular_form_comparison (ind.1.exi_114 ind.2.1) (h.1.exi_114 h.2.1)
    (FiniteMeasureModels.joint_law_eq_of_uniform_indep ind h (FiniteMeasureModels.uniformizations_equivalent u₀ hE) fun _ => rfl)
  exact ⟨(FilteredNilpotentGenerators.extract_weighted_indices J).move g, hg ▸ FiniteMeasureModels.moved_realization blo_104 g, hg' ▸ FiniteMeasureModels.filtered_generator_move (FiniteMeasureModels.extracted_indices_satisfy_generator_condition hd.symm hI) g⟩

theorem FilteredNilpotentGenerators.exists_uniform_indep_residue_pair [Fintype Γ] [Fintype Δ] {B : FilteredNilpotentGenerators} {E : characteristic_locus → Γ} {E' : characteristic_locus → Δ} (h : B.Is (exi_114 E E'))
    (hu : siegel_uniformization_1 (exi_114 E E')) : ∃ B₁ B₂, B.MatrixSplittingConditions B₁ B₂ ∧ B₁.Is E ∧ B₂.Is E' := by
  have : Nonempty Γ := ⟨E 0⟩
  have : Nonempty Δ := ⟨E' 0⟩
  obtain ⟨Y, J, -, h_loc_7414, hY⟩ := finsupp_dual_coordinate_relation Γ ∅
  obtain ⟨Y', J', hd, h_arg_2226, hY'⟩ := finsupp_dual_coordinate_relation Δ J
  have h_loc_9504 : (FilteredNilpotentGenerators.extract_weighted_indices (J ∪ J')).Is (exi_114 Y Y') := by
    rw [FiniteMeasureModels.is_iff_ker_eq, FiniteMeasureModels.integral_bound_meet, ← FiniteMeasureModels.is_iff_ker_eq.1 hY, ← FiniteMeasureModels.is_iff_ker_eq.1 hY']
    exact Setoid.ext fun _ _ => Prod.ext_iff
  obtain ⟨g, hg, local_orbit_comparison⟩ := FiniteMeasureModels.exists_orbit_reindex h h_loc_9504 hu
    (uniform_pair_iff.2 ⟨h_loc_7414, h_arg_2226, indep_of_disjoint_supports (FiniteMeasureModels.depends_on_of_finite_support hY) (FiniteMeasureModels.depends_on_of_finite_support hY') hd⟩)
  have e : prime_power_lift_condition_reindex g Y = E := funext fun ω => congrArg Prod.fst (congrFun hg ω)
  have e' : prime_power_lift_condition_reindex g Y' = E' := funext fun ω => congrArg Prod.snd (congrFun hg ω)
  exact ⟨⟨g, J⟩, ⟨g, J'⟩, ⟨g, J, J', hd, rfl, rfl, rfl, rfl, h.symm.trans (hg ▸ FiniteMeasureModels.moved_realization h_loc_9504 g), local_orbit_comparison.symm⟩,
    e ▸ FiniteMeasureModels.moved_realization hY g, e' ▸ FiniteMeasureModels.moved_realization hY' g⟩

theorem FilteredNilpotentGenerators.Is.exists_column_choice_for_det_product {B : FilteredNilpotentGenerators} {Z : characteristic_locus → Γ} (h : B.Is Z) : Loc Z :=
  ((FiniteMeasureModels.loc_finite_coordinate_projection B.I).prime_power_lift_condition_reindex B.g).smooth_curve_pair_function fun _ _ e => Eq.ge h e

theorem factorial_exp_bound_spec {q : ℕ} (hq : 2 ≤ q) (l : ℕ) : (FilteredNilpotentGenerators.extract_weighted_indices {sum_sq_norm_inner_matrix_mul_vec_eq q l}).Is (exists_geometric_bound_of_generators q l) := by
  have lt : ∀ ω : characteristic_locus, (ω (sum_sq_norm_inner_matrix_mul_vec_eq q l) : ℕ) < q := fun ω => (ω (sum_sq_norm_inner_matrix_mul_vec_eq q l)).2.trans_eq (Nat.sub_add_cancel hq)
  refine FiniteMeasureModels.is_iff_ker_eq.2 (Setoid.ext fun ω ω' => ?_)
  rw [coefficient_order_condition.invariant_pair_approximation_iff, Setoid.ker_def, exists_geometric_bound_of_generators, exists_geometric_bound_of_generators, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (lt ω),
    Nat.mod_eq_of_lt (lt ω'), Fin.val_inj]
  simp

theorem uniformization_row_sum {q : ℕ} [NeZero q] (hq : 2 ≤ q) {σ : Type} [Fintype σ] [DecidableEq σ] (i : σ ↪ ℕ) :
    siegel_uniformization_1 fun ω α => exists_geometric_bound_of_generators q (i α) ω :=
  joint_iff_marginals_and_independence.2 ⟨fun _ => FiniteMeasureModels.siegel_uniformization_of_card_eq (factorial_exp_bound_spec hq _) ((FiniteMeasureModels.singleton_configuration_card hq _).trans (ZMod.card q).symm),
    FiniteMeasureModels.independent_of_disjoint_dependencies (fun α => FiniteMeasureModels.depends_on_of_finite_support (factorial_exp_bound_spec hq (i α))) fun _ _ ne =>
      Finset.disjoint_singleton.2 fun e => ne (i.injective (congrArg Prod.snd e))⟩

theorem FilteredNilpotentGenerators.exists_residue_approximation {q : ℕ} [NeZero q] (hq : 2 ≤ q) {σ : Type} [Fintype σ] [DecidableEq σ] {B : FilteredNilpotentGenerators}
    {E : σ → characteristic_locus → ZMod q} (hB : B.Is fun ω α => E α ω) (hE : siegel_uniformization_1 fun ω α => E α ω) (i : σ ↪ ℕ) :
    ∃ g : residue_coordinate_space, (∀ α, prime_power_lift_condition_reindex g (exists_geometric_bound_of_generators q (i α)) = E α) ∧
      (FilteredNilpotentGenerators.mk g (Finset.univ.image fun α => sum_sq_norm_inner_matrix_mul_vec_eq q (i α))).local_orbit_comparison = B.local_orbit_comparison := by
  have names : (FilteredNilpotentGenerators.extract_weighted_indices (Finset.univ.image fun α => sum_sq_norm_inner_matrix_mul_vec_eq q (i α))).Is fun ω α => exists_geometric_bound_of_generators q (i α) ω := by
    refine FiniteMeasureModels.is_iff_ker_eq.2 (Setoid.ext fun ω ω' => ?_)
    rw [coefficient_order_condition.invariant_pair_approximation_iff, Finset.forall_mem_image, Setoid.ker_def, funext_iff]
    refine forall_congr' fun α => ?_
    have := Setoid.ext_iff.1 (FiniteMeasureModels.is_iff_ker_eq.1 (factorial_exp_bound_spec hq (i α))) ω ω'
    rw [coefficient_order_condition.invariant_pair_approximation_iff] at this
    simpa using this
  obtain ⟨g, hg, local_orbit_comparison⟩ := FiniteMeasureModels.exists_orbit_reindex hB names hE (uniformization_row_sum hq i)
  exact ⟨g, fun α => funext fun ω => congrFun (congrFun hg ω) α, local_orbit_comparison⟩

end Ari_102.PrimeLocalAnalysis
