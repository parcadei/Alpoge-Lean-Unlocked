import P.ModelLiftingPrinciples_M25476

noncomputable section

open w_arith.V.SchemeSetting_1 w_arith.ValuedFieldExtensions_1

namespace w_arith.uniform_bombieri_lang

theorem logarithmic_form_valuation {L K : Type} [Field L] [Field K] [Algebra L K] {p : ℕ} (y : Fin p → K) :
    valuation_subring_derivation_condition (gram_form_eq_quadratic_of_sum L ![1 / ∏ i, y i] ![y]) := fun O _ =>
  ⟨1, ![1], ![y], fun a => by fin_cases a; exact O.one_mem, by simp [gram_form_eq_quadratic_of_sum]⟩

theorem wedge_derivative_prime_condition {L K : Type} [Field L] [Field K] [Algebra L K] {X : ProjectiveImageCriterion L K} {Δ : GradedEquationFamily X}
    {n p m : ℕ} {τ : Fin p → K} {f : Fin (p + 1) → K} (h : differential_coordinate_condition Δ n m τ f) :
    graded_differential_condition Δ n m (wedgeD_1 L p τ) f := h

theorem smooth_valuation_atlas : SmoothValuationAtlas (n := 0) (J := Unit) (fun _ => Set.univ) (fun _ _ => Set.univ) (fun _ _ => id)
    (fun _ _ _ => 1) (fun _ _ => 0) fun _ _ _ => 0 where
  isOpen _ _ := ⟨isOpen_univ, isOpen_univ, le_rfl⟩
  transition _ _ _ _ := ⟨trivial, rfl, differentiableAt_id⟩
  smooth _ _ := ⟨contDiffOn_const, fun _ _ => zero_le_one⟩
  agree _ _ _ _ _ := rfl
  support _ _ _ h := (h.2 trivial).elim
  compact _ := ⟨Set.univ, le_rfl, (Set.toFinite _).isCompact, fun _ h => (h.2 trivial).elim⟩
  roots_of_unity_eq_of_dist_lt_one _ _ _ := by simp
  analytic_ball_subalgebra _ := ⟨contDiffOn_const, fun _ => contDiffOn_const⟩
  field_index_condition _ _ _ _ := by simp
  top _ _ _ _ := by simp
  below _ _ _ _ _ := Subsingleton.elim _ _

end w_arith.uniform_bombieri_lang
