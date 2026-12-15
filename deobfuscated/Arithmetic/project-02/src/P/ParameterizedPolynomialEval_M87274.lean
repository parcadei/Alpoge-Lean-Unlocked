import P.IsUnitIffFinitePlaceEqOne_M49748
noncomputable section
namespace w_arith.EffectiveForm_1.IntegralPolynomialRelations_2
open MvPolynomial
open scoped Classical

theorem bounded_square_range_card {P : Type} [Pol_100 P] {D : P → ℕ} (hD : SublatticeShiftAndTailConditions D) :
    SublatticeShiftAndTailConditions fun π => (Finset.range (D π + 1) ×ˢ Finset.range (D π + 1)).card := by
  simp only [Finset.card_product, Finset.card_range]
  exact (hD.add (SublatticeShiftAndTailConditions.const 1)).mul (hD.add (SublatticeShiftAndTailConditions.const 1))

theorem subgroup_growth_fin_square {P : Type} [Pol_100 P] {D : P → ℕ} (hD : SublatticeShiftAndTailConditions D) :
    subgroup_growth_condition fun π => Fin (D π + 1) × Fin (D π + 1) := by
  refine ⟨fun _ => inferInstance, ?_⟩
  simp only [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin]
  exact (hD.add (SublatticeShiftAndTailConditions.const 1)).mul (hD.add (SublatticeShiftAndTailConditions.const 1))

theorem parameterized_polynomial_eval (hT : AnalyticGraphCriterion) {Γ : AnalyticLocalSection} {D : Γ.P → ℕ} {y a} (hD : SublatticeShiftAndTailConditions D)
    (hy : parameterized_family_condition Γ (fun _ => ℕ × ℕ) y) (ha : parameterized_family_condition Γ (fun _ => Fin 2) a) :
    scalar_family_condition Γ fun π x => eval (a π x) (cont_diff_and_polynomial_of_linear_generators (D π) (y π x)) := by
  refine scalar_family_condition.congr (hT.sum (s := fun π => Finset.range (D π + 1) ×ˢ Finset.range (D π + 1))
    (φ := fun π x m => y π x m * a π x 0 ^ m.1 * a π x 1 ^ m.2) (bounded_square_range_card hD) ?_)
    (fun π x => bivariate_eval_sum _ _ _)
  intro Γ' ρ j hj
  have hj1 : SublatticeShiftAndTailConditions fun π => (j π).1 := (hD.comp ρ.inertia_action_of_finite_order).hei_100 fun π => by
    have := hj π; simp only [Finset.mem_product, Finset.mem_range] at this; omega
  have hj2 : SublatticeShiftAndTailConditions fun π => (j π).2 := (hD.comp ρ.inertia_action_of_finite_order).hei_100 fun π => by
    have := hj π; simp only [Finset.mem_product, Finset.mem_range] at this; omega
  exact hT.mul (hT.mul (hy.pullback_of_parameter_condition ρ j) (hT.pow (ha.pullback_of_parameter_condition ρ fun _ => 0) hj1)) (hT.pow (ha.pullback_of_parameter_condition ρ fun _ => 1) hj2)

theorem analytic_graph_extension (hL : PredicateClosureAxioms) (hT : AnalyticGraphCriterion) {Γ : AnalyticLocalSection} {D : Γ.P → ℕ}
    {u : ∀ π, Γ.X π → Fin (D π + 1) × Fin (D π + 1) → ℂ}
    (hu : parameterized_family_condition Γ (fun π => Fin (D π + 1) × Fin (D π + 1)) u) :
    parameterized_family_condition Γ (fun _ => ℕ × ℕ) fun π x => ext (D π) (u π x) := by
  apply parameterized_family_condition.intro
  intro Γ' ρ j
  exact hT.ite (hL.pure fun π => (j π).1 ≤ D (ρ.par π) ∧ (j π).2 ≤ D (ρ.par π))
    (hu.pullback_of_parameter_condition ρ fun π => (⟨(j π).1 % (D (ρ.par π) + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩,
      ⟨(j π).2 % (D (ρ.par π) + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩)) hT.zero

theorem zero_parameterized_family (hT : AnalyticGraphCriterion) {Γ : AnalyticLocalSection} : parameterized_family_condition Γ (fun _ => Fin 2) fun _ _ _ => 0 :=
  parameterized_family_condition.intro fun _ _ _ => hT.zero

theorem eval_ne_eval_zero (hL : PredicateClosureAxioms) (hT : AnalyticGraphCriterion) {Γ : AnalyticLocalSection} {D : Γ.P → ℕ} {y} (hD : SublatticeShiftAndTailConditions D)
    (hy : parameterized_family_condition Γ (fun _ => ℕ × ℕ) y) :
    matrix_abs_value Γ fun π x => ∃ t : Fin 2 → ℂ, eval t (cont_diff_and_polynomial_of_linear_generators (D π) (y π x)) ≠ eval 0 (cont_diff_and_polynomial_of_linear_generators (D π) (y π x)) := by
  refine hL.exists_hom_witness fun Γ' ρ a ha => ?_
  exact hT.ne (parameterized_polynomial_eval hT (hD.comp ρ.inertia_action_of_finite_order) (hy.pull ρ) ha) (parameterized_polynomial_eval hT (hD.comp ρ.inertia_action_of_finite_order) (hy.pull ρ) (zero_parameterized_family hT))

theorem homogeneous_lift_total_degree_le (hL : PredicateClosureAxioms) (hT : AnalyticGraphCriterion) {Γ : AnalyticLocalSection} {D : Γ.P → ℕ} {y} (hD : SublatticeShiftAndTailConditions D)
    (hy : parameterized_family_condition Γ (fun _ => ℕ × ℕ) y) : matrix_abs_value Γ fun π x => (cont_diff_and_polynomial_of_linear_generators (D π) (y π x)).totalDegree ≤ D π := by
  refine matrix_abs_value.congr (hL.hom_bound (R := fun π x w => D π < (w.1 : ℕ) + w.2 → y π x ((w.1 : ℕ), (w.2 : ℕ)) = 0)
    (subgroup_growth_fin_square hD) fun Γ' ρ j => hL.imp
    (hL.pure fun π => D (ρ.par π) < ((j π).1 : ℕ) + (j π).2)
    (hT.eq (hy.pullback_of_parameter_condition ρ fun π => (((j π).1 : ℕ), ((j π).2 : ℕ))) hT.zero)) fun π x => ?_
  rw [total_degree_le_iff_coeff_zero, Prod.forall]

theorem exists_polynomial_total_degree_bound (hL : PredicateClosureAxioms) (hT : AnalyticGraphCriterion) {Γ : AnalyticLocalSection} {D : Γ.P → ℕ} {y} (hD : SublatticeShiftAndTailConditions D)
    (hy : parameterized_family_condition Γ (fun _ => ℕ × ℕ) y) :
    matrix_abs_value Γ fun π x => Irreducible (cont_diff_and_polynomial_of_linear_generators (D π) (y π x)) ∧ (cont_diff_and_polynomial_of_linear_generators (D π) (y π x)).totalDegree ≤ D π := by
  have hfac : matrix_abs_value Γ fun π x => ∃ u v : Fin (D π + 1) × Fin (D π + 1) → ℂ,
      (∃ t, eval t (cont_diff_and_polynomial_of_linear_generators (D π) (ext (D π) u)) ≠ eval 0 (cont_diff_and_polynomial_of_linear_generators (D π) (ext (D π) u))) ∧
      (∃ t, eval t (cont_diff_and_polynomial_of_linear_generators (D π) (ext (D π) v)) ≠ eval 0 (cont_diff_and_polynomial_of_linear_generators (D π) (ext (D π) v))) ∧
      ∀ t, eval t (cont_diff_and_polynomial_of_linear_generators (D π) (y π x)) = eval t (cont_diff_and_polynomial_of_linear_generators (D π) (ext (D π) u)) * eval t (cont_diff_and_polynomial_of_linear_generators (D π) (ext (D π) v)) := by
    refine hL.exists_hom_witness fun Γ' ρ u hu => ?_
    refine hL.exists_hom_witness fun Γ'' ρ' v wed_100 => ?_
    have hD' := (hD.comp ρ.inertia_action_of_finite_order).comp ρ'.inertia_action_of_finite_order
    have hu' := analytic_graph_extension hL hT (hu.pull ρ')
    have hv' := analytic_graph_extension hL hT wed_100
    have hy' := (hy.pull ρ).pull ρ'
    refine hL.and (eval_ne_eval_zero hL hT hD' hu') (hL.and (eval_ne_eval_zero hL hT hD' hv') ?_)
    refine hL.polynomial_bound_eq_1 fun h_arg_8693 h_arg_1510 t ht => ?_
    have h_loc_10948 := hD'.comp h_arg_1510.inertia_action_of_finite_order
    exact hT.eq (parameterized_polynomial_eval hT h_loc_10948 (hy'.pull h_arg_1510) ht)
      (hT.mul (parameterized_polynomial_eval hT h_loc_10948 (hu'.pull h_arg_1510) ht) (parameterized_polynomial_eval hT h_loc_10948 (hv'.pull h_arg_1510) ht))
  refine matrix_abs_value.congr (hL.and (homogeneous_lift_total_degree_le hL hT hD hy) (hL.and (eval_ne_eval_zero hL hT hD hy) (hL.not hfac)))
    fun π x => ?_
  constructor
  · rintro ⟨hi, hd⟩; exact ⟨hd, (exists_nonunit_chart_pair hd).1 hi⟩
  · rintro ⟨hd, hi⟩; exact ⟨(exists_nonunit_chart_pair hd).2 hi, hd⟩

end w_arith.EffectiveForm_1.IntegralPolynomialRelations_2
