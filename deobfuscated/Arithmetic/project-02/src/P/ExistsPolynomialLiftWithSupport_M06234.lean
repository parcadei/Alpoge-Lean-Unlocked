import P.HeightTransfer_M94682

noncomputable section

namespace w_arith.EffectiveForm_1.FieldArithmetic_2

open scoped Classical

variable {P P' : Type} [Pol_100 P] [Pol_100 P'] {V : P → Type} {V' : P' → Type}

def exists_polynomial_lift_with_support {ρ : P' → P} (h : SublatticeShiftAndTailConditions ρ) (e : ∀ π, V (ρ π) → V' π) : Hom ((AnalyticLocalSection.exists_valuation_adapted_coordinates P').exists_exponential_counting_parameters V') ((AnalyticLocalSection.exists_valuation_adapted_coordinates P).exists_exponential_counting_parameters V) :=
  ⟨ρ, h, fun {π} x => (x.1, x.2 ∘ e π), fun π => Sum.map id (e π), fun π x y r => ⟨trivial, by
    have := r.2
    show x.2 ∘ e π = _
    rw [this]
    rfl⟩⟩

theorem uniform_padic_predicate_reindex {R} (d : uniform_complex_relation V R) {ρ : P' → P} (h : SublatticeShiftAndTailConditions ρ) (e : ∀ π, V (ρ π) → V' π) :
    uniform_complex_relation V' fun π y => R (ρ π) (y ∘ e π) := matrix_abs_value.pull d (exists_polynomial_lift_with_support h e)

theorem evaluation_relation_of_pullback (D : PredicateClosureAxioms) (T : AnalyticGraphCriterion) {V' : P → Type} {φ} (h : NaturalScalarFamilyCondition V φ) (e : ∀ π, V π → V' π)
    (c : ∀ π, V' π) : uniform_complex_relation V' fun π y => y (c π) = φ π ⟨ℂ, y ∘ e π, .trivial⟩ :=
  T.eq ((D.var (Γ := AnalyticLocalSection.exists_valuation_adapted_coordinates P) V').pullback_of_parameter_condition (.exists_root_reflection_matrix _) c) (h.homogeneous_term_weight.pull (exists_polynomial_lift_with_support .id' e))

theorem matrix_absolute_value_of_reindex (D : PredicateClosureAxioms) {R} (d : uniform_complex_relation V R) {Γ : AnalyticLocalSection} {ρ : Γ.P → P} (h : SublatticeShiftAndTailConditions ρ) {a}
    (ha : parameterized_family_condition Γ (fun π => V (ρ π)) a) : matrix_abs_value Γ fun π x => R (ρ π) (a π x) :=
  D.subst (R := fun π _ y => R (ρ π) y) (matrix_abs_value.pull d (Hom.exists_exponential_counting_parameters (Γ := AnalyticLocalSection.exists_valuation_adapted_coordinates P)
    ⟨ρ, h, fun _ => PUnit.unit, fun _ e => e.elim, fun _ _ _ _ => trivial⟩ V)) ha

theorem polynomial_relation_image (D : PredicateClosureAxioms) (T : AnalyticGraphCriterion) {R} (d : uniform_complex_relation V R) {I S} (h : supported_family_condition V I S) :
    uniform_complex_relation I fun π s => ∃ x, R π x ∧ ∀ i, s i = S π ⟨ℂ, x, .trivial⟩ i := by
  have g : uniform_complex_relation (fun p : Σ π, I π => V p.1 ⊕ I p.1) fun p y =>
      y (.inr p.2) = S p.1 ⟨ℂ, y ∘ .inl, .trivial⟩ p.2 :=
    evaluation_relation_of_pullback D T (V' := fun p : Σ π, I π => V p.1 ⊕ I p.1) h.2 (fun _ => Sum.inl) fun p => Sum.inr p.2
  have g' : uniform_complex_relation (fun π => V π ⊕ I π) fun π y => ∀ i, y (.inr i) = S π ⟨ℂ, y ∘ .inl, .trivial⟩ i :=
    D.hom_bound (Γ := (AnalyticLocalSection.exists_valuation_adapted_coordinates P).exists_exponential_counting_parameters fun π => V π ⊕ I π) h.1 fun Γ' ρ j =>
      matrix_abs_value.pull (Γ := ((AnalyticLocalSection.exists_valuation_adapted_coordinates P).exists_exponential_counting_parameters fun π => V π ⊕ I π).exists_common_coordinate_indexing I) g (ρ.toPairedCoordinateIndices j)
  refine D.exists_hom_witness (Γ := (AnalyticLocalSection.exists_valuation_adapted_coordinates P).exists_exponential_counting_parameters I) fun Γ' ρ a ha => D.and (matrix_absolute_value_of_reindex D d ρ.inertia_action_of_finite_order ha) ?_
  exact matrix_absolute_value_of_reindex D g' ρ.inertia_action_of_finite_order (T.elim ha ((D.var (Γ := AnalyticLocalSection.exists_valuation_adapted_coordinates P) I).pull ρ))

theorem map {I S} (h : supported_family_condition V I S) (π : P) {k k' : Type} [Field k] [Field k'] (σ : k →+* k') (y : V π → k) (v v')
    (i : I π) : S π ⟨k', σ ∘ y, v'⟩ i = σ (S π ⟨k, y, v⟩ i) := h.2.map ⟨π, i⟩ ⟨k, y, v⟩ ⟨k', σ ∘ y, v'⟩ σ rfl

theorem alg_100 {I S} (h : supported_family_condition V I S) (π : P) {k : Type} [Field k] (y : V π → k) (v v') (i : I π) :
    (show k from S π ⟨k, y, v'⟩ i) = S π ⟨k, y, v⟩ i := map h π (RingHom.id k) y v v' i

end w_arith.EffectiveForm_1.FieldArithmetic_2
