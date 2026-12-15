module

public import P.ExistsDisjointReindexing_M16398

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.CompatibleLevelOperators.Ari_102.Pri_101.IndependentPrimeMeasures
open _root_.Ari_102
open MetricCone Had_100 PrimeLocalAnalysis PrimeLocalAnalysis.PrimeIndexedMeasures
variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} {j : ℕ} {η l η' l' : ℝ} {D : CommonMeasureFamily W} {G : ReductionCompatible W j}
variable {h_arg_3299 h_arg_7021 : ℝ → ℝ≥0} {S : Set ℝ}

theorem indicator_integral_difference (hb : FundamentalIntervalBounds p η' l' h_arg_3299 h_arg_7021) (h' : PrimeLocalAnalysis.HomogeneousEliminationData p η' l')
    (hA : exists_group_factorization η' l' ⊆ S) (i : ℕ) {μ : ℝ} (hμ : μ ∈ Set.Ico (1 : ℝ) p) :
    localized_weight_1 η l j (prime_power_modulus_comparison p l') (S.indicator h_arg_3299) i μ - exists_aeval_compatible_specialization η' l' =
        localized_weight_1 η l j (RationalSymplecticTransport η' l') (exists_bounded_degree_map η' l') i μ ∧
      localized_weight_1 η l j (prime_power_modulus_comparison p l') (S.indicator h_arg_7021) i μ - exists_aeval_compatible_specialization η' l' =
        localized_weight_1 η l j (RationalSymplecticTransport η' l') 0 i μ := by
  obtain ⟨hm, hp⟩ := hb.val μ hμ
  have hθ : S.indicator h_arg_3299 μ - exists_aeval_compatible_specialization η' l' = exists_bounded_degree_map η' l' μ := by
    by_cases hw : μ ∈ exists_group_factorization η' l'
    · rw [Set.indicator_of_mem (hA hw), hp]
    · have z : exists_bounded_degree_map η' l' μ = 0 := by simpa [hw] using (h'.degree_bound_le_smul_window μ).2
      rw [z] at hp ⊢
      exact tsub_eq_zero_of_le ((Set.indicator_le_self S h_arg_3299 μ).trans (tsub_eq_zero_iff_le.1 hp))
  have h_loc_10794 : S.indicator h_arg_7021 μ - exists_aeval_compatible_specialization η' l' = 0 :=
    tsub_eq_zero_of_le ((Set.indicator_le_self S h_arg_7021 μ).trans hm)
  rw [unique_index_of_valuation_lt_one h']
  by_cases hw : μ ∈ exists_group_factorization η l <;> rcases lt_or_ge i j with lt | lt <;> by_cases weighted_polynomial_degree : i = j <;>
    by_cases i0 : i = 0 <;> simp_all [localized_weight_1, window_indicator, ite_apply, lt.not_gt]
variable [W.IsDense]
variable (D) in
theorem residue_pair_smul_add_average (hb : FundamentalIntervalBounds p η' l' h_arg_3299 h_arg_7021) (h : PrimeLocalAnalysis.HomogeneousEliminationData p η l)
    (hS : MeasurableSet S) (c : ℝ≥0) {X Y : characteristic_locus → ZMod (p ^ (j + 1))} (hE : siegel_uniformization_1 (exi_114 X Y)) :
    c • residue_pair_measure D η l j X Y ⊞₂
        projective_average_term D η l j (S.indicator fun _ => l'.toNNReal) (projective_residues p) X Y (6 : ZMod p) =
      coefficient_bound_of_algebraic_independence D η l j c (S.indicator h_arg_3299) (exi_101 1 6 X Y) ⊞₂ coefficient_bound_of_algebraic_independence D η l j c (S.indicator h_arg_7021) (exi_101 1 2 X Y) := by
  have hw : MeasurableSet (exists_group_factorization η l) := measurableSet_Ioo
  have h_loc_7277 := uniformization_affine_change one_ne_zero 6 hE
  have h_loc_10332 : exi_101 (-4) 1 Y (exi_101 1 6 X Y) = exi_101 1 2 X Y := funext fun ω => by
    simp only [exi_101, Equiv.apply_symm_apply]
    congr 1
    module
  have h_loc_24769 : siegel_uniformization_1 (exi_114 (exi_101 1 6 X Y) (exi_101 1 2 X Y)) :=
    finite_group_coordinate_comparison (h_loc_10332 ▸ uniformization_affine_change (neg_ne_zero.2 (four_ne_zero_1 h)) 1 (finite_group_coordinate_comparison h_loc_7277))
  obtain ⟨eval_det_mul_det_mem, h_loc_23199, -⟩ := uniform_pair_iff.1 h_loc_24769
  let ω : ℕ → ℝ → ℝ≥0 := fun i => if i < j then window_indicator η l else 0
  have hω : ∀ i, measurable_bounded_on_fundamental_interval p (ω i) := fun i => by
    show measurable_bounded_on_fundamental_interval p (ite _ _ _)
    split_ifs
    exacts [window_indicator_measurable_bounded_1 η l, measurable_bounded_on_fundamental_interval.const 0]
  have one : ∀ {m : ℕ} {a : ℝ → ℝ≥0}, measurable_bounded_on_fundamental_interval p a → ∀ i, measurable_bounded_on_fundamental_interval p (if i = m then a else 0) :=
    fun ha i => by split_ifs; exacts [ha, measurable_bounded_on_fundamental_interval.const 0]
  have V : residue_pair_measure D η l j X Y =
      residue_profile_mem D (j + 1) ω (exi_101 1 6 X Y) ⊞₂ residue_profile_mem D (j + 1) ω (exi_101 1 2 X Y) := by
    obtain ⟨h_loc_6993, h_loc_7414, -⟩ := uniform_pair_iff.1 hE
    rw [residue_pair_measure, witt_lift_comparison, residue_profile_up j.le_succ (fun _ => window_indicator_measurable_bounded_1 η l) h_loc_6993,
      residue_profile_up j.le_succ (fun _ => window_indicator_measurable_bounded_1 η l) h_loc_7414]
    refine (residue_profile_add_2 D hω hω (fun _ _ _ => le_rfl) hE one_ne_zero 6).symm.trans ?_
    rw [binary_sum_comm, ← residue_profile_add_2 D hω hω (fun _ _ _ => le_rfl) (finite_group_coordinate_comparison h_loc_7277)
      (neg_ne_zero.2 (four_ne_zero_1 h)) 1, h_loc_10332, binary_sum_comm]
  have frame_vanishing_and_independence : ∀ γ : ℝ → ℝ≥0, localized_weight_1 η l j c (S.indicator γ) = c • ω +
      ((fun i => if i = 0 then (S \ exists_group_factorization η l).indicator γ else 0) +
        fun i => if i = j then (S ∩ exists_group_factorization η l).indicator γ else 0) := fun γ => by
    funext i
    rw [localized_weight_1, add_assoc, (indicator_mul_window S γ).1, (indicator_mul_window S γ).2]
    simp [ω]
  have q₁ := hb.hp.ind_100 (hS.diff hw)
  have q₂ := hb.hm.ind_100 (hS.diff hw)
  have q₃ := hb.hp.ind_100 (hS.inter hw)
  have h_loc_24714 := hb.hm.ind_100 (hS.inter hw)
  have hc : ∀ i, measurable_bounded_on_fundamental_interval p ((c • ω) i) := fun i => (hω i).smul c
  have add : ∀ {γ δ : ℕ → ℝ → ℝ≥0}, (∀ i, measurable_bounded_on_fundamental_interval p (γ i)) → (∀ i, measurable_bounded_on_fundamental_interval p (δ i)) →
      ∀ i, measurable_bounded_on_fundamental_interval p ((γ + δ) i) := fun hγ hδ i => (hγ i).add (hδ i)
  rw [coefficient_bound_of_algebraic_independence, coefficient_bound_of_algebraic_independence, frame_vanishing_and_independence, frame_vanishing_and_independence,
    (residue_profile_add_1 D hc hc (add (one q₁) (one q₃)) (add (one q₂) (one h_loc_24714)) h_loc_24769).1,
    (residue_profile_add_1 D (one q₁) (one q₂) (one q₃) (one h_loc_24714) h_loc_24769).1, (residue_profile_add_smul hω hω c eval_det_mul_det_mem).2.1,
    (residue_profile_add_smul hω hω c h_loc_23199).2.1, ← smul_metric_cone_box, ← V, residue_profile_single D j.succ_pos _ eval_det_mul_det_mem,
    residue_profile_single D j.succ_pos _ h_loc_23199, residue_profile_single D j.lt_succ_self _ eval_det_mul_det_mem,
    residue_profile_single D j.lt_succ_self _ h_loc_23199, projective_average_term, (indicator_mul_window _ _).1,
    (indicator_mul_window _ _).2, hb.indicator_transform_at_six D (hS.diff hw) (uniformization_reduce hE j.succ_pos),
    hb.indicator_transform_at_six D (hS.inter hw) (uniformization_reduce hE j.lt_succ_self), digit_comp_linear_combination _ _ _ _ j.succ_pos,
    digit_comp_linear_combination _ _ _ _ j.succ_pos, digit_comp_linear_combination _ _ _ _ j.lt_succ_self, digit_comp_linear_combination _ _ _ _ j.lt_succ_self]
  rfl
variable {O : PrimeLinearModel D η l G} (h : PrimeLocalAnalysis.HomogeneousEliminationData p η l) (hG : Num_100 D η l j G)
include h hG
theorem has_100 (hb : FundamentalIntervalBounds p η' l' h_arg_3299 h_arg_7021) (hS : MeasurableSet S) {x : ReductionCompatible W (j + 1)}
    (hx : O.Lift l'.toNNReal (S.indicator fun _ => l'.toNNReal) x) {g : fib_100 p j} (hg : Base g) :
    FixedPairDecomposition O (prime_power_modulus_comparison p l') (S.indicator h_arg_3299) (S.indicator h_arg_7021) (real_place_factor p (projective_residues p)
      (scaled_pair_sum x (fun E => l'.toNNReal • G.up (j + 1) E) (even_coordinate_form (exists_fraction_of_adjoin_eq g 0)) (even_coordinate_form (exists_fraction_of_adjoin_eq g 1)))
        (6 : ZMod p)) := by
  have hE := uniformization_reindex_1 g zero_ne_one
  have ny := equivariant_filtration_smul_1 (O.exists_successor_lift h hG).equivariant_filtration_assignment_of_approx l'.toNNReal
  have fix : ∀ v : OnePoint (ZMod p), bou_100 (exi_114 (even_coordinate_form (exists_fraction_of_adjoin_eq g 0)) (even_coordinate_form (exists_fraction_of_adjoin_eq g 1)))
      (scaled_pair_sum x (fun E => l'.toNNReal • G.up (j + 1) E) (even_coordinate_form (exists_fraction_of_adjoin_eq g 0)) (even_coordinate_form (exists_fraction_of_adjoin_eq g 1)) v) := fun v =>
    (joint_parameter_comparison hx.equivariant_filtration_assignment_of_approx.eqv ny.eqv (uniformization_projective_transform hE v).1).mono (uniformization_projective_transform hE v).2.1
  refine ⟨((closed_fiber_cone_of_bounded _).fib _ _ _ fun v _ => fix v).mono hg.smooth_curve_pair_function, transfer_condition_of_germ_eq h hG hg.sp ?_, ?_, ?_,
    ?_⟩
  · convert fiber_weight_condition_1.exi_113 h hG (projective_residues p) (fun v _ => (hx.transfer_invariant_coordinate_pair h hG g v).1) (6 : ZMod p) using 1
    rw [pair_weight_eq_add_single zero_ne_one, prime_power_modulus_comparison, Finset.sum_const, smul_add, Finsupp.smul_single,
      Finsupp.smul_single]
    simp
  · rw [hx.transfer_pair_sum_eq_card_smul h hG, hb.has_100 _ _ _ _ (linear_independent_reduced_pair g zero_ne_one) S hS, hg.reduction_at_six_eq_single, hg.reduce_mod_prime_eq_single,
      transfer_pair_reduction O h hG g zero_ne_one, fiber_reduction_congr h hG g 1 _ _ hg.sp, ← transfer_pair_reduction O h hG 1 zero_ne_one]
    rfl
  · have n₁ := (hx.residue_measure_average_identity h hG hE (projective_residues p) (card_residue_set_eq_three h).ge (six_not_mem_projective_residues h)).1
    have n₂ := chart_ratio_unit_and_transition D (by linarith [h.meromorphic_data]) hE (prime_power_matrix_is_unit h)
      (measurable_bounded_transform (η := η) (l := l) (j := j) (ϱ := prime_power_modulus_comparison p l') (hb.hp.ind_100 hS))
      (measurable_bounded_transform (η := η) (l := l) (j := j) (ϱ := prime_power_modulus_comparison p l') (hb.hm.ind_100 hS))
    have e := (observable_eq_range_character_sum (W := W) (siegel_uniformization_pair hE) _ (prime_power_matrix_is_unit h)).1
    rw [observable_family_value, observable_family_value, sum_eq_pair_add_sum_erase, sum_eq_pair_add_sum_erase, hg.linear_map_of_spanning_kernel, hg.eval_even_forms_eq_residue_family] at e
    rw [residue_pair_smul_add_average D hb h hS _ hE, observable_family_value, sum_eq_pair_add_sum_erase] at n₁
    rw [hg.linear_map_of_spanning_kernel, hg.eval_even_forms_eq_residue_family] at n₂
    simp only [prime_power_matrix, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, digit_zero_one, reduce_lift_eq] at n₂
    rw [prime_coordinate, e]
    exact valuation_sub_mul_lt_of_close n₁ (square_corner_bounds_symm_1 n₂)
  · obtain ⟨-, eval_det_mul_det_mem, iA⟩ := uniform_pair_iff.1 (uniform_observable_of_uniform_pair (p := p) (j := j))
    have i := iA.mono hg.smooth_curve_pair_function fun _ _ e => e
    obtain ⟨h_loc_6993, -, iX⟩ := uniform_pair_iff.1 ((uniform_pair_iff.2 ⟨hE, eval_det_mul_det_mem, i⟩).comp
      (uniform_fibers_of_equiv (Equiv.prodAssoc _ _ _)) :
        siegel_uniformization_1 (exi_114 (even_coordinate_form (exists_fraction_of_adjoin_eq g 0)) (exi_114 (even_coordinate_form (exists_fraction_of_adjoin_eq g 1)) (prime_power_residue_family p j 2))))
    obtain ⟨τ, t₁, t₂⟩ := exists_reindex_of_indep h_loc_6993 iX fun z => Equiv.addRight z.2
    have tX : ∀ ω, even_coordinate_form (exists_fraction_of_adjoin_eq g 0) (τ.1.symm ω) = even_coordinate_form (exists_fraction_of_adjoin_eq g 0) ω + prime_power_residue_family p j 2 ω := congrFun t₁
    have rin_100 : ∀ ω, even_coordinate_form (exists_fraction_of_adjoin_eq g 1) (τ.1.symm ω) = even_coordinate_form (exists_fraction_of_adjoin_eq g 1) ω := fun ω =>
      congrArg Prod.fst (congrFun t₂ ω)
    have is_term_binary_apply : prime_power_lift_condition_reindex τ (prime_power_residue_family p j 2) = prime_power_residue_family p j 2 := funext fun ω => congrArg Prod.snd (congrFun t₂ ω)
    refine ⟨τ, ?_, ?_, is_term_binary_apply, ?_⟩
    · rw [hg.even_form_six_identity]; funext ω; simp only [Function.comp_apply, tX, rin_100]; ring
    · rw [hg.even_form_two_identity]; funext ω; simp only [Function.comp_apply, tX, rin_100]; ring
    rw [binary_sum_comm, prime_power_modulus_comparison, ← real_place_factor_shift eval_det_mul_det_mem i.symm _ _ fun v _ => fix v]
    refine (closed_fiber_cone_fixed_points {τ}).fib _ _ _ (fun v wed_100 _ e => ?_) τ rfl
    obtain ⟨s, -, rfl⟩ := Finset.mem_map.1 wed_100
    obtain ⟨h_loc_24651, fL, -⟩ := uniformization_projective_transform hE (s : OnePoint (ZMod p))
    obtain ⟨h_arg_525, h_arg_4556, -⟩ := uniform_pair_iff.1 h_loc_24651
    have h_loc_24011 : prime_power_lift_condition_reindex τ (projective_linear_combination (even_coordinate_form (exists_fraction_of_adjoin_eq g 0)) (even_coordinate_form (exists_fraction_of_adjoin_eq g 1)) (s : OnePoint (ZMod p))) =
        fun ω => projective_linear_combination (even_coordinate_form (exists_fraction_of_adjoin_eq g 0)) (even_coordinate_form (exists_fraction_of_adjoin_eq g 1)) (s : OnePoint (ZMod p)) ω + prime_power_residue_family p j 2 ω := by
      funext ω; simp only [projective_linear_combination, Function.comp_apply, tX, rin_100]; ring
    rw [e, Function.Embedding.coeFn_mk, scaled_pair_sum, smul_box_add, smul_box_add, hx.equivariant_filtration_assignment_of_approx.eqv τ _ h_arg_525, ny.eqv τ _ h_arg_4556,
      smul_comm, smul_local_observable τ eval_det_mul_det_mem.1, is_term_binary_apply, h_loc_24011,
      show prime_power_lift_condition_reindex τ (projective_cases (even_coordinate_form (exists_fraction_of_adjoin_eq g 0)) (even_coordinate_form (exists_fraction_of_adjoin_eq g 1)) (s : OnePoint (ZMod p))) = _ from funext rin_100,
      binary_sum_comm (x _), binary_sum_comm (x _)]
    exact dense_action_trace_bound hx.equivariant_filtration_assignment_of_approx.eqv hx.le (uniform_pair_iff.2 ⟨h_loc_24651, eval_det_mul_det_mem, i.mono fL fun _ _ e => e⟩)
      (ny.preserved_under_nonneg_shift _ h_arg_4556) (ny.eqv.exists_base_coordinates_of_galois_stable_line h_arg_4556)
end Ari_102.CompatibleLevelOperators.Ari_102.Pri_101.IndependentPrimeMeasures
