import P.ResidueDegreeBound_M86149
import P.LeSmulStepZero_M98575
import P.ValuationDataSum_M79075
import P.FilteredGeneratorVanishing_M46515
import P.LargeParameterBoundAdd_M40161
import P.UltrascaleBounds_M74046
import P.LogQuadraticBound_M72146

open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds_1.RationalUltrascale
open Ari_102 Ari_102.number_field_zeta_condition MetricCone w_arith
open w_arith.G (FilteredNilpotentGenerators NormalizedWeightCoordinates)
open Ari_102.Pri_101 (BoundedLatticePairs)
open Ari_102.Pri_101.prime_power_bound_condition (matrix_list_prod_bound)

private theorem relative_valuation_mem_unit_interval (A : DenseRationalPlaceSystem) (q : Nat.Primes) (S T : A.M.Sub Unit) :
    0 ≤ Con_101.rel S T ∧ Con_101.rel S T ≤ 1 :=
  ⟨sub_nonneg.2 (Con_101.strict.monotone inf_le_left),
    (sub_le_self _ (Mri_100.padic_val_rat_nonneg_of_abs_le_one _)).trans ((Mri_100.val_le_total _).trans_eq (A.pl q).pairing_singleton_eq_integral)⟩

private theorem residual_ideal_bound_le_one (A : DenseRationalPlaceSystem) (q : Nat.Primes) (T : A.M.Sub Unit) :
    isi_100 (Mri_100.algebraic_independent_of_adjoin_eq_top T).exists_maximal_ideal_of_valuation ≤ 1 := by
  have hm := (A.pl q).pairing_singleton_eq_integral
  have hsq : isi_100 (Mri_100.algebraic_independent_of_adjoin_eq_top T) ^ 2 ≤ 1 :=
    (Mri_100.sq_eq_val T).trans_le ((Mri_100.val_le_total T).trans_eq hm)
  exact (Mri_100.size_le_of_bounded_filtration hm (Mri_100.algebraic_independent_of_adjoin_eq_top T)).trans ((sq_le_one_iff₀ (matrix_norm_nonneg _)).1 hsq)

namespace PrimeTestData.WeightedLevelRepresentation
variable {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : LevelParameters d n} {dep : ι → ℕ} {τ : ι → ℝ≥0} {a : PrimeTestData K dep τ}
  (V : a.WeightedLevelRepresentation)

private theorem masked_coefficient_bound (h : K.LargeParameterBounds) :
    4 + 2 * (K.number_field_rank_parameter 3 * K.J) + 2 * (K.number_field_rank_parameter 10 * K.J) + K.number_field_rank_parameter 10 * K.J +
      K.J * (2 * K.number_field_rank_parameter 60 + 1 + 2 * K.number_field_rank_parameter 10) + 2 * K.number_field_rank_parameter 4 * K.J ≤
        K.number_field_rank_parameter 2 * K.J := by
  have blo_104 := h.eventually_one_le_scale
  have h_le_2297 := h.one_le_number_field_log_bound_of_le_sixty (i := 60) le_rfl
  have h₁ := h.hundred_mul_scale_le (i := 2) (j := 3) (by norm_num)
  have h₂ := h.hundred_mul_scale_le (i := 3) (j := 4) (by norm_num)
  have h₃ := h.hundred_mul_scale_le (i := 4) (j := 10) (by norm_num)
  have h₄ := h.hundred_mul_scale_le (i := 10) (j := 60) (by norm_num)
  have hsum : 2 * K.number_field_rank_parameter 3 + 2 * K.number_field_rank_parameter 4 + 5 * K.number_field_rank_parameter 10 + 7 * K.number_field_rank_parameter 60 ≤
      K.number_field_rank_parameter 2 := by
    linarith [h.log_scale_pos 60]
  nlinarith [mul_le_mul_of_nonneg_right hsum (zero_le_one.trans blo_104),
    mul_nonneg (sub_nonneg.2 h_le_2297) (zero_le_one.trans blo_104)]

theorem local_bound_of_density_zero (h : K.LargeParameterBounds) (hs : BoundedGeneratorDepths K dep τ) (z : ι → ℤ) (ω : ι → ℝ≥0)
    (γ : ℝ) (x x' : BoundedLatticePairs (G.WeightedResidueData dep (ι → ℤ))) (hz : a.BoundedAdjointLattice z) (h_lt_44 : a.admissible_residue_weights ω)
    (hω : ∀ l, ω l ≤ 1) (h_arg_10944 : ∀ l, ω l ≠ τ l → z l = 0) (hx : x.box_parametrization_principle a.weighted_residue_condition)
    (hx' : x'.box_parametrization_principle a.weighted_residue_condition) (hw : matrix_list_prod_bound x + matrix_list_prod_bound x' ≤ K.Q)
    (h_loc_2140 : ∀ β, x.eval V.weighted_residue_subobject ≤ V.weighted_residue_subobject ⟨0, 0, Pi.single β 1, 0⟩)
    (h_loc_14297 : (x.eval V.weighted_residue_subobject ⊔ x'.eval V.weighted_residue_subobject) ⊓
      V.weighted_residue_subobject ⟨0, 0, fun β => ω (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β), γ⟩ ≤ x'.eval V.weighted_residue_subobject) :
    PrimeCounting_1.local_subspace_distance_1 A a.q (x.eval V.weighted_residue_subobject) (x'.eval V.weighted_residue_subobject) ≤
      γ * K.prime_sum_constant_2 * K.J * Con_101.rel (x.eval V.weighted_residue_subobject) (x'.eval V.weighted_residue_subobject) -
        a.masked_submodule_weight z (x.eval V.weighted_residue_subobject) - a.masked_submodule_weight 0 (x'.eval V.weighted_residue_subobject) +
        K.number_field_rank_parameter 2 * K.J := by
  obtain ⟨p, h_arg_10148, h_arg_7442, h_arg_12217⟩ := h_lt_44
  set S := x.eval V.weighted_residue_subobject
  set T := x'.eval V.weighted_residue_subobject
  set c : FilteredNilpotentGenerators dep → ℝ≥0 := fun β => ω (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β)
  have blo_104 : 0 ≤ K.J := h.scale_j_pos.le
  have hc : ∀ β, c β ≤ 1 := fun β => hω _
  obtain ⟨y', hyy', hsub⟩ := V.step_zero_of_residue_bounds h hs c hc
  have hrep := (V.rep_spec 0 c fun β => ⟨zero_le, hc β⟩).2.1
  set y := V.rep 0 c
  have hS : A.GeneratedSublattice S := (V.residue_degree_bound h hs x hx (le_of_add_le_left hw)).1
  have hT : A.GeneratedSublattice T := (V.residue_degree_bound h hs x' hx' (le_of_add_le_right hw)).1
  have hei_109 : ∀ U, PrimeCounting_1.masked_submodule_weight d a.q a.Λ U + K.J * matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top U).exists_maximal_ideal_of_valuation y.exists_maximal_ideal_of_valuation - K.number_field_rank_parameter
      10 * K.J ≤
      PrimeCounting_1.masked_submodule_weight d a.q p U := by
    intro U
    have h_mem_2089 := (h_arg_7442 _ (hrep.mono h (h.log_scale_antitone (by norm_num)) (by norm_num)
      (h.one_le_scale_pow 10))).2 (Mri_100.algebraic_independent_of_adjoin_eq_top U)
    have hΛ := (PrimeCounting_1.prime_lipschitz_criteria.large_parameter_bound_add A d a.q a.Λ a.compact_chart_density_gluing).1 U 1
    have hp := (PrimeCounting_1.prime_lipschitz_criteria.large_parameter_bound_add A d a.q p h_arg_10148).1 U 1
    simp only [PrimeCounting_1.prime_fiber_weight, one_smul, NNReal.coe_one, one_mul] at hΛ hp
    have hn := mul_le_mul_of_nonneg_left (residual_ideal_bound_le_one A a.q U)
      (mul_nonneg (h.log_scale_pos 10).le blo_104)
    linarith
  have height_linear_forms_le : ∀ U, U = S ⊔ T ∨ U = S ⊓ T →
      PrimeCounting_1.masked_submodule_weight d a.q p U ≤ K.J * matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top U).exists_maximal_ideal_of_valuation y.exists_maximal_ideal_of_valuation + K.number_field_rank_parameter 3 * K.J := by
    rintro U (rfl | rfl)
    · exact V.weighted_box_parameter_bound h hs ω p (x ⊔ x') hω h_arg_10148 h_arg_7442 ⟨hx, hx'⟩ hw
    · exact V.weighted_box_parameter_bound h hs ω p (x ⊓ x') hω h_arg_10148 h_arg_7442 ⟨hx, hx'⟩ hw
  have hgy : dist (a.move z • y) y ≤ 2 * K.number_field_rank_parameter 60 + 1 := by
    have h_exists_144 := (hrep.smul h (a.move z) a.finite_index_condition_3.1).residue_condition_of_succ h (a.unimodular_lift_house_bound z hz)
    have hframe : K.weighted_residue_condition_1 a.frame (G.wt dep 0 c) (a.move z • y) (K.number_field_rank_parameter 60) 99 1 := by
      have := (LevelParameters.filtered_generator_vanishing (K := K) a.frame z 0 c 1 (a.move z • y)
        (K.number_field_rank_parameter 60) 99 1 fun β => Or.inl zero_le).1
        (by rwa [one_smul])
      rwa [one_smul] at this
    have extended_function_family := (LevelParameters.smooth_homogeneous_pair h (Z' := a.frame) 1 a.finite_index_condition_3 (fun α => (a.size α).2)
      (coordinate_card_bounds h hs).2.2).2.1
    have hQ : 1 + 1 ≤ K.Q ^ 59 := by
      have := h.hundred_mul_pow_le_pow_1 (i := 0) (j := 59) (by norm_num)
      rw [pow_zero] at this
      omega
    have hd := hframe.large_parameter_comparison h extended_function_family hrep (by norm_num) (by norm_num) hQ
    rw [hd.2.2.2.2, sub_zero] at hd
    linarith [(abs_le.1 hd.1).2]
  have h_le_6733 : (S ⊔ T) ⊓ y.step (V.level 0 c γ) ≤ T := by
    have e : V.weighted_residue_subobject ⟨0, 0, c, γ⟩ = y.step (V.level 0 c γ) := by
      simp only [weighted_residue_subobject, a.move_base_configuration]
      exact A.act.one Unit _
    rw [← e]
    exact h_loc_14297
  have hIB := ExplicitBounds_1.RationalUltrascale.local_bound_of_density_zero d hS hT h_arg_10148 blo_104 h_le_6733 (hsub _ h_loc_2140) height_linear_forms_le hei_109
    (h_arg_12217 z hz h_arg_10944)
  obtain ⟨hr0, hr1⟩ := relative_valuation_mem_unit_interval A a.q S T
  have h_loc_9102 : a.masked_submodule_weight 0 T = PrimeCounting_1.masked_submodule_weight d a.q a.Λ T :=
      by simp [masked_submodule_weight, a.move_base_configuration]
  have h_loc_16655 : a.masked_submodule_weight z S = PrimeCounting_1.masked_submodule_weight d a.q (a.move z • a.Λ) S := rfl
  have h_loc_9611 := (V.level_bounds 0 c γ).2
  have hA : K.J * (V.level 0 c γ : ℝ) * Con_101.rel S T ≤
      γ * K.prime_sum_constant_2 * K.J * Con_101.rel S T + 2 * K.number_field_rank_parameter 4 * K.J := by
    have h₁ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_loc_9611 blo_104) hr0
    have h₂ := mul_le_of_le_one_right
      (mul_nonneg (mul_nonneg zero_le_two (h.log_scale_pos 4).le) blo_104) hr1
    nlinarith
  have hB := mul_le_mul_of_nonneg_left
    (add_le_add hgy (mul_le_mul_of_nonneg_left hyy' zero_le_two)) blo_104
  rw [h_loc_9102, h_loc_16655]
  linarith [masked_coefficient_bound h, hIB]

private theorem small_exception_bound_for_list (S : PrimeCutoffData d n) {α : Type} (sz : α → ℕ) (c : ℝ)
    (r : α → Nat.Primes → Prop) :
    ∀ l : List α, (∀ x ∈ l, S.prime_interval_estimate (sz x * c) (r x)) →
      S.prime_interval_estimate ((l.map sz).sum * c) fun P => ∀ x ∈ l, r x P := by
  obtain ⟨-, -, -, -, -, -, -, hmono, hand, -, -, szp_100, -⟩ := residue_bound_1
  intro l
  induction l with
  | nil =>
    intro _
    refine hmono S 0 _ _ _ (szp_100 S (fun _ => True) fun _ _ => trivial) (by simp) ?_
    simp
  | cons x l ih =>
    intro hl
    refine hmono S _ _ _ _ (hand S _ _ _ _ (hl x List.mem_cons_self)
      (ih fun y hy => hl y (List.mem_cons_of_mem _ hy))) (by simp [add_mul]) ?_
    rintro P - ⟨hx, hl⟩ y hy
    rcases List.mem_cons.1 hy with rfl | hy
    exacts [hx, hl y hy]

theorem prime_test_of_size_bound (h : K.LargeParameterBounds) (hs : BoundedGeneratorDepths K dep τ)
    (𝒲 : List (BoundedLatticePairs (G.WeightedResidueData dep (ι → ℤ)))) (M : ℤ) (szp_100 : ∀ x ∈ 𝒲, x.box_parametrization_principle a.weighted_residue_condition)
    (hw : (𝒲.map matrix_list_prod_bound).sum ≤ K.Q) (hM : M ≠ 0) (h_le_5587 : |(M : ℝ)| ≤ Real.exp (K.Q * K.J)) :
    ∃ P ∈ K.level.finite_place_sum_bound, P ≠ a.q ∧ ¬ ((P : ℕ) : ℤ) ∣ M ∧
      ∃ E : NormalizedWeightCoordinates dep → characteristic_locus → ZMod ((P : ℕ) ^ n), siegel_uniformization_1 (fun ω α => E α ω) ∧ ∀ x ∈ 𝒲,
        |Con_101.val (x.eval V.weighted_residue_subobject) -
          Con_101.val (x.eval fun i => a.normalized_weight_vector i.y i.s i.t (i.β * K.prime_sum_constant_2) P E)| ≤
            matrix_list_prod_bound x * (6 / (K.Q : ℝ) ^ 4) := by
  obtain ⟨-, -, -, -, -, -, -, hmono, hand, -, hex, -, -, hdvd, -⟩ := residue_bound_1
  have hμ : 0 ≤ K.μ := h.first_scale_nonneg
  have h_loc_15247 : ∀ x ∈ 𝒲, K.level.prime_interval_estimate (matrix_list_prod_bound x * (4 * K.μ)) fun P => P ≠ a.q ∧
      ∀ E, modular_event_bound ((P : ℕ) ^ n) a.frame E (90 * K.π) →
        Con_101.is_term_conditional_prod (A.red P (x.eval V.weighted_residue_subobject))
          (x.eval fun i => a.normalized_weight_vector i.y i.s i.t (i.β * K.prime_sum_constant_2) P E) ≤
            matrix_list_prod_bound x * (5 / (K.Q : ℝ) ^ 4 + 1 / (K.Q : ℝ) ^ 60) := by
    intro x hx
    have hle : matrix_list_prod_bound x ≤ K.Q :=
      (List.le_sum_of_mem (List.mem_map_of_mem hx)).trans hw
    have h_loc_102 := h.hundred_mul_pow_le_pow_1 (i := 1) (j := 9) (by norm_num)
    have log_height_le_of_size_bound : matrix_list_prod_bound x * (3 + 1) ≤ K.Q ^ 9 := by rw [pow_one] at h_loc_102; omega
    have trace_bound_of_entry_bounds := PrimeTestData.period_derivation_condition.eval h hs V.weighted_residue_subobject
      (fun i => a.normalized_weight_vector i.y i.s i.t (i.β * K.prime_sum_constant_2)) (5 / (K.Q : ℝ) ^ 4) 3 x
      ((szp_100 x hx).mono fun i hi => (V.period_derivation_of_large_parameters h hs i hi).2) log_height_le_of_size_bound
    exact hmono K.level _ _ _ _ trace_bound_of_entry_bounds.2.2 (le_of_eq (by push_cast; ring)) fun P _ hP => hP
  have extended_function_family := (LevelParameters.smooth_homogeneous_pair h (Z' := a.frame) 1 a.finite_index_condition_3 (fun α => (a.size α).2)
    (coordinate_card_bounds h hs).2.2).1
  have eva_108 : K.level.prime_interval_estimate 1
      fun P => P ≠ a.q := ⟨{a.q}, by simp, fun P _ hP => by simpa using hP⟩
  have hcard : ((𝒲.map matrix_list_prod_bound).sum : ℝ) * (4 * K.μ) + 2 * (K.Q * K.J) + 1 + 0 <
      K.level.finite_place_sum_bound.card := by
    refine h.lt_level_place_card ?_
    have h₁ : ((𝒲.map matrix_list_prod_bound).sum : ℝ) * (4 * K.μ) ≤ K.Q * (4 * K.μ) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hw) (by linarith)
    have h₂ : (K.Q : ℝ) * K.J ≤ K.μ := by
      have := mul_le_mul_of_nonneg_right (h.scale_pow_mono (i := 1) (j := 20) (by norm_num))
        h.scale_j_pos.le
      rw [pow_one] at this
      exact this.trans h.pow_mul_le_mu
    have h₃ := h.hundred_mul_pow_le_pow (i := 1) (j := 60) (by norm_num)
    rw [pow_one] at h₃
    have h₄ : (4 * (K.Q : ℝ) + 3) * K.μ ≤ (K.Q : ℝ) ^ 60 * K.μ :=
      mul_le_mul_of_nonneg_right (by linarith [h.hundred_le_q]) hμ
    linarith [h.one_le_mu]
  obtain ⟨P, h_loc_19122, ⟨⟨h_arg_4590, h_loc_14038⟩, h_loc_3991⟩, E, hE⟩ := hex K.level _ _
    (hand K.level _ _ _ _ (hand K.level _ _ _ _
      (hand K.level _ _ _ _ (small_exception_bound_for_list K.level matrix_list_prod_bound (4 * K.μ) _ 𝒲 h_loc_15247)
        (hdvd K.level M (K.Q * K.J) hM h_le_5587)) eva_108) extended_function_family) hcard
  refine ⟨P, h_loc_19122, h_loc_3991, h_loc_14038.1, E, hE.1, fun x hx => ?_⟩
  have hd := (h_arg_4590 x hx).2 E ⟨hE.1, hE.2.trans (by linarith [h.analytic_component_size.1])⟩
  have hQ : 1 / (K.Q : ℝ) ^ 60 ≤ 1 / (K.Q : ℝ) ^ 4 :=
    one_div_le_one_div_of_le (h.q_pow_pos 4) (h.scale_pow_mono (by norm_num))
  have com_102 : Con_101.val (A.red P (x.eval V.weighted_residue_subobject)) = Con_101.val (x.eval V.weighted_residue_subobject) :=
    A.eventually_exists_bounded_ratio_multiplier_1 P _
  rw [← com_102]
  refine (Con_101.abs_val_sub_le_controlled_product _ _).trans (hd.trans ?_)
  have abv_100 : (6 : ℝ) / (K.Q : ℝ) ^ 4 = 5 / (K.Q : ℝ) ^ 4 + 1 / (K.Q : ℝ) ^ 4 := by ring
  exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)

end PrimeTestData.WeightedLevelRepresentation

end ExplicitBounds_1.RationalUltrascale
