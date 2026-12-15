import P.ExistsIntegralTupleOfValuationBound_M10371

noncomputable section

namespace w_arith.EffectiveForm_1.FieldGenerators_2

open Module IntermediateFieldIndependence_2 IntermediateField DynamicalSetting_1 ValuedFieldExtensions_5 ValuedFieldExtensions_5.Data_1 ValuedFieldExtensions_5.IntegralZeroSetBounds
open scoped Classical

variable {Γ : AnalyticLocalSection} {C : ∀ π, Γ.X π → ComplexFieldWithCoordinates} {X : ∀ π x, Frame ℂ (C π x).K} {s : Γ.P → ℕ}
  {b : ∀ π, Γ.X π → Fin (s π) → ℂ}

theorem subgroup_growth_of_elimination {P : Type} [Pol_100 P] (n₀ n₁ : P → ℕ) : subgroup_growth_condition fun π => homogeneous_elimination_estimate (n₀ π) (n₁ π) :=
  ⟨fun _ => inferInstance, (SublatticeShiftAndTailConditions.const 5).hei_100 fun π => by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    exact Finset.card_le_five⟩

variable (H : AnalyticAlgebraicHypotheses)
include H

theorem exists_dual_coordinate_expansion {r N : Γ.P → ℕ} {f} (P : EffectiveForm_1.BoundedCurveFrames Γ C X s b) (hr : SublatticeShiftAndTailConditions r) (hN : SublatticeShiftAndTailConditions N)
    (hf : coordinate_family_compatible Γ C (fun π => Fin (r π)) f) : matrix_abs_value Γ fun π x => ∃ J : Fin (r π) → ℕ × ℕ × ℕ,
      (∀ j, J j ≤ (N π, N π, N π) ∧ ((J j).1 : ℂ) ∉ Set.range (b π x)) ∧
        ∀ i j, exists_eq_of_mixed_moments (X π x) (C π x).z (J j) (f π x i) = if i = j then 1 else 0 := by
  refine matrix_abs_value.congr ?_ fun π x => exists_dual_moment_family _ _ _ _ _
  refine H.defs.hom_bound (.fin hr) fun Γ₁ ρ₁ j => ?_
  have N₁ := hN.comp ρ₁.inertia_action_of_finite_order
  refine H.defs.exists_block_witness (.witt_filtration_finset_prod (subgroup_growth_fin_succ N₁) (.witt_filtration_finset_prod (subgroup_growth_fin_succ N₁) (subgroup_growth_fin_succ N₁))) fun Γ₂ ρ₂ t => ?_
  have N₂ := N₁.comp ρ₂.inertia_action_of_finite_order
  have P₂ := pull (pull P ρ₁) ρ₂
  have t₁ := exists_radius_bounded_sum N₂ fun π => (t π).1
  have t₂ := exists_radius_bounded_sum N₂ fun π => (t π).2.1
  have t₃ := exists_radius_bounded_sum N₂ fun π => (t π).2.2
  refine H.defs.and (H.defs.not (range_condition_of_family H P₂ (H.homogeneous_term_weight.nat t₁)))
    (H.defs.hom_bound (.fin ((hr.comp ρ₁.inertia_action_of_finite_order).comp ρ₂.inertia_action_of_finite_order)) fun h_arg_11239 h_loc_20279 i => ?_)
  exact H.homogeneous_term_weight.eq (mixed_moment_matrix_condition H (pull P₂ h_loc_20279) (t₁.comp h_loc_20279.inertia_action_of_finite_order) (t₂.comp h_loc_20279.inertia_action_of_finite_order) (t₃.comp h_loc_20279.inertia_action_of_finite_order)
    (((hf.pull ρ₁).pull ρ₂).pullback_of_parameter_condition h_loc_20279 i)) (H.homogeneous_term_weight.nat ((SublatticeShiftAndTailConditions.const 1).hei_100 fun π => by split_ifs <;> simp))

theorem affine_chart_of_stalk_condition {N : Γ.P → ℕ} (P : EffectiveForm_1.BoundedCurveFrames Γ C X s b) (hN : SublatticeShiftAndTailConditions N) : matrix_abs_value Γ fun π x =>
    ∃ (j : Fin 2) (l l' : ℕ), l ≤ N π ∧ l' ≤ N π ∧ (X π x).x = l' + ((C π x).z j - l)⁻¹ := by
  refine matrix_abs_value.congr (R := fun π x => ∃ t : Fin 2 × Fin (N π + 1) × Fin (N π + 1),
    (X π x).x = (t.2.2 : ℕ) + ((C π x).z t.1 - (t.2.1 : ℕ))⁻¹) ?_ fun π x =>
      ⟨fun ⟨j, l, l', h, h', e⟩ => ⟨(j, ⟨l, Nat.lt_succ_of_le h⟩, ⟨l', Nat.lt_succ_of_le h'⟩), e⟩,
        fun ⟨t, e⟩ => ⟨t.1, t.2.1, t.2.2, Nat.le_of_lt_succ t.2.1.2, Nat.le_of_lt_succ t.2.2.2, e⟩⟩
  refine H.defs.exists_block_witness (.witt_filtration_finset_prod (.const _) (.witt_filtration_finset_prod (subgroup_growth_fin_succ hN) (subgroup_growth_fin_succ hN))) fun Γ' ρ t => ?_
  have c := P.cur.pull ρ
  have N' := hN.comp ρ.inertia_action_of_finite_order
  exact H.fn.eq c (P.x.pull ρ) (H.fn.add c (H.fn.nat c (exists_radius_bounded_sum N' fun π => (t π).2.2)) (H.fn.inv c
    (H.fn.sub c (H.fn.gen (fun π => (t π).1) c) (H.fn.nat c (exists_radius_bounded_sum N' fun π => (t π).2.1)))))

theorem nor_100 {g n₀ n₁ N : Γ.P → ℕ} {e : ∀ π x w, Fin (dim (g π) w) → (C π x).K} (P : EffectiveForm_1.BoundedCurveFrames Γ C X s b)
    (hg : SublatticeShiftAndTailConditions g) (h₀ : SublatticeShiftAndTailConditions n₀) (h₁ : SublatticeShiftAndTailConditions n₁) (hN : SublatticeShiftAndTailConditions N)
    (he : coordinate_family_compatible Γ C (fun π => branch_index_type (g π) (n₀ π) (n₁ π)) fun π x j => e π x j.1 j.2) :
    matrix_abs_value Γ fun π x => FunctionFieldFrameBounds (g π) (n₀ π) (n₁ π) (N π) (N π) (C π x).z (X π x) (b π x) (e π x) := by
  have ne : matrix_abs_value Γ fun π x => ∀ i, b π x i ≠ 0 :=
    H.defs.hom_bound (.fin P.card) fun _ ρ i => H.homogeneous_term_weight.ne (P.homogeneous_system_of_integral_extension.pullback_of_parameter_condition ρ i) H.homogeneous_term_weight.zero
  have bs : matrix_abs_value Γ fun π x => ∀ w : homogeneous_elimination_estimate (n₀ π) (n₁ π), Dua_100 (X π x) w (e π x w) ∧
      ∃ J : Fin (dim (g π) w) → ℕ × ℕ × ℕ, (∀ j, J j ≤ (N π, N π, N π) ∧ ((J j).1 : ℂ) ∉ Set.range (b π x)) ∧
        ∀ i j, exists_eq_of_mixed_moments (X π x) (C π x).z (J j) (e π x w i) = if i = j then 1 else 0 := by
    refine H.defs.hom_bound (subgroup_growth_of_elimination n₀ n₁) fun Γ' ρ w => ?_
    have hw : SublatticeShiftAndTailConditions fun π => ((w π).1 : ℕ) := (((((SublatticeShiftAndTailConditions.const 2).mul h₀).add h₁).add (.const 2)).comp ρ.inertia_action_of_finite_order).hei_100
      fun π => exponent_le_sum_exponent_of_injective (w π).2
    have hr : SublatticeShiftAndTailConditions fun π => dim (g (ρ.par π)) (w π) := ((SublatticeShiftAndTailConditions.const 2).mul hw).fg_adjoin_and_is_transcendence_basis.mul (hg.comp ρ.inertia_action_of_finite_order).fg_adjoin_and_is_transcendence_basis
    have hf : coordinate_family_compatible Γ' (ρ.transcendental_second_coordinate C) (fun π => Fin (dim (g (ρ.par π)) (w π))) fun π x => e _ (ρ.pt x) (w π) :=
      coordinate_family_compatible.intro fun Γ'' ρ' i => (he.pull ρ).pullback_of_parameter_condition ρ' fun π => ⟨w _, i π⟩
    exact H.defs.and (exists_integer_basis_of_coeff_bound H (pull P ρ) hw hr hf) (exists_dual_coordinate_expansion H (pull P ρ) hr (hN.comp ρ.inertia_action_of_finite_order) hf)
  refine (H.defs.and (H.defs.pure fun π => 2 ≤ g π ∧ 2 ≤ n₀ π ∧ 2 ≤ n₁ π) (H.defs.and (H.pl.prime_matrix_condition_of_siegel_geometry P.cur hg)
    (H.defs.and (affine_chart_of_stalk_condition H P hN) (H.defs.and (homogeneous_pullback_comparison H P) (H.defs.and ne (H.defs.and
      (exists_integral_tuple_of_valuation_bound H (w := fun π => 2 * n₀ π + n₁ π + 1) P hN) bs)))))).congr fun π x => ?_
  exact ⟨fun h => ⟨h.low, h.prime_matrix_condition_of_siegel_geometry, h.x, h.branch, h.ne, h.exists_integral_tuple_of_valuation_bound.1, fun w => h.basis w w.2⟩,
    fun ⟨a, a', c, d, d', f, f'⟩ => ⟨a, a', c, d, d', ⟨f, le_rfl⟩, fun w hw => f' ⟨w, hw⟩⟩⟩

theorem bounded_parameter_frame_relation {g n₀ n₁ N : Γ.P → ℕ}
    {R : ∀ π x, Frame ℂ (C π x).K → (branch_index_type (g π) (n₀ π) (n₁ π) → (C π x).K) → Prop} (hC : TranscendentalParameter Γ C) (hs : SublatticeShiftAndTailConditions s)
    (hb : parameterized_family_condition Γ (fun π => Fin (s π)) b) (hg : SublatticeShiftAndTailConditions g) (h₀ : SublatticeShiftAndTailConditions n₀) (h₁ : SublatticeShiftAndTailConditions n₁) (hN : SublatticeShiftAndTailConditions N)
    (hR : ∀ (Γ' : AnalyticLocalSection) (ρ : Hom Γ' Γ)
      (X : ∀ π x, Frame ℂ (ρ.transcendental_second_coordinate C π x).K) (e : ∀ π x w, Fin (dim (g (ρ.par π)) w) → (ρ.transcendental_second_coordinate C π x).K),
      (compatible_field_section Γ' (ρ.transcendental_second_coordinate C) fun π x => (X π x).x) → (coordinate_family_compatible Γ' (ρ.transcendental_second_coordinate C)
        (fun π => branch_index_type (g (ρ.par π)) (n₀ (ρ.par π)) (n₁ (ρ.par π))) fun π x j => e π x j.1 j.2) →
      (∀ π x, FunctionFieldFrameBounds (g (ρ.par π)) (n₀ (ρ.par π)) (n₁ (ρ.par π)) (N (ρ.par π)) (N (ρ.par π)) (ρ.transcendental_second_coordinate C π x).z (X π x)
        (b _ (ρ.pt x)) (e π x)) → matrix_abs_value Γ' fun π x => R _ (ρ.pt x) (X π x) fun j => e π x j.1 j.2) :
    matrix_abs_value Γ fun π x => ∃ X e, FunctionFieldFrameBounds (g π) (n₀ π) (n₁ π) (N π) (N π) (C π x).z X (b π x) e ∧
      R π x X fun j => e j.1 j.2 := by
  refine matrix_abs_value.congr (R := fun π x => ∃ X, ∃ f : branch_index_type (g π) (n₀ π) (n₁ π) → (C π x).K,
    FunctionFieldFrameBounds (g π) (n₀ π) (n₁ π) (N π) (N π) (C π x).z X (b π x) (filtration_polynomial_data f) ∧ R π x X fun j => filtration_polynomial_data f j.1 j.2) ?_
    fun π x => exists_congr fun X => ⟨fun ⟨e, h, r⟩ => ⟨_, branch_filtration_polynomial_estimate h, by simpa only [filtration_polynomial_data_apply] using r⟩,
      fun ⟨f, h⟩ => ⟨_, h⟩⟩
  refine H.fn.polynomial_matrix_witness N hC hN (fun π x X h => ⟨X, ?_, h⟩) fun Γ₁ ρ₁ X hX => ?_
  · obtain ⟨f, h, -⟩ := h
    rw [map_ne_zero_and_degree_eq H.frobenius_filtration_independence_bound]
    exact (Nat.le_add_right _ _).trans h.card
  have P₁ : EffectiveForm_1.BoundedCurveFrames Γ₁ (ρ₁.transcendental_second_coordinate C) X (fun π => s (ρ₁.par π)) fun _ x => b _ (ρ₁.pt x) :=
    ⟨hC.pull ρ₁, hX, hs.comp ρ₁.inertia_action_of_finite_order, hb.pull ρ₁⟩
  have norm_sq_mul_pow_le_sum_of_squares : SublatticeShiftAndTailConditions fun π => (2 * n₀ π + n₁ π + 2) * (2 * g π + 2 * N π) := by fun_prop
  refine H.fn.ex _ P₁.cur (norm_sq_mul_pow_le_sum_of_squares.comp ρ₁.inertia_action_of_finite_order) (fun π x f h => ⟨f, branch_function_height_bound H.frobenius_filtration_independence_bound H.form h.1, h⟩)
    fun Γ₂ ρ₂ f hf => ?_
  have P₂ := pull P₁ ρ₂
  have t := ρ₁.inertia_action_of_finite_order.comp ρ₂.inertia_action_of_finite_order
  have hf' : coordinate_family_compatible Γ₂ (ρ₂.transcendental_second_coordinate (ρ₁.transcendental_second_coordinate C)) (fun π => branch_index_type (g (ρ₁.par (ρ₂.par π))) (n₀ (ρ₁.par (ρ₂.par π)))
      (n₁ (ρ₁.par (ρ₂.par π)))) fun π x j => filtration_polynomial_data (f π x) j.1 j.2 := by simpa only [filtration_polynomial_data_apply] using hf
  refine H.defs.polynomial_bound_eq (nor_100 H (e := fun π x => filtration_polynomial_data (f π x)) P₂ (hg.comp t) (h₀.comp t) (h₁.comp t) (hN.comp t)
    hf') fun h_arg_11239 h_loc_20279 h => ?_
  exact hR h_arg_11239 ((h_loc_20279.trans ρ₂).trans ρ₁) (fun π x => X _ (ρ₂.pt (h_loc_20279.pt x))) (fun π x => filtration_polynomial_data (f _ (h_loc_20279.pt x)))
    (P₂.x.pull h_loc_20279) (hf'.pull h_loc_20279) h

end w_arith.EffectiveForm_1.FieldGenerators_2

namespace w_arith.EffectiveForm_1

open FieldGenerators_2

theorem intermediate_polynomial_criterion_holds : intermediate_polynomial_criterion_2 := fun O H =>
  { model := lifted_constraint_subspace H
    branch := homogeneous_pullback_comparison H
    exact := matrix_bound_of_bounded_sum H
    eq_zero_of_grid_vanishing := range_eq_grid_zero_set H
    exists_integral_tuple_of_valuation_bound := exists_integral_tuple_of_valuation_bound H
    basis := exists_integer_basis_of_coeff_bound H
    pair := trace_bound_scalar_condition H O.val
    fixed := nor_100 H
    bounded_parameter_frame_relation := bounded_parameter_frame_relation H
    matrix_abs_value_polynomial_direction := matrix_abs_value_polynomial_direction H }

end w_arith.EffectiveForm_1
