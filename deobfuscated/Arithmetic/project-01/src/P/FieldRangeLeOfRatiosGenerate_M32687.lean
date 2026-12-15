import P.ContDiffAtComplexLinearApply_M26042

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ValuedFieldExtensions_6
open MvPolynomial IntermediateField
noncomputable section
variable {k Ω ι : Type} [Field k] [Field Ω] [Algebra k Ω]

theorem integral_adjoin_map {y : ι → Ω} {τ : Ω ≃ₐ[k] Ω} (h : ∀ i, τ (y i) = y i) {b : Ω}
    (hb : IsIntegral (Algebra.adjoin k (Set.range y)) b) : IsIntegral (Algebra.adjoin k (Set.range y)) (τ b) := by
  have hfix : ∀ a : Algebra.adjoin k (Set.range y), τ a = a := by
    rintro ⟨a, ha⟩
    refine Algebra.adjoin_induction (p := fun a _ => τ a = a) ?_ ?_ ?_ ?_ ha
    · rintro _ ⟨i, rfl⟩; exact h i
    · intro r; exact τ.commutes r
    · intro a b _ _ h1 h2; rw [map_add, h1, h2]
    · intro a b _ _ h1 h2; rw [map_mul, h1, h2]
  let τ' : Ω →ₐ[Algebra.adjoin k (Set.range y)] Ω := { (τ : Ω →+* Ω) with commutes' := hfix }
  exact hb.map τ'

def valuation_congruence_of_fixed_coordinates (k : Type) [Field k] [Algebra k Ω] (O : ValuationSubring Ω) (y : ι → Ω) : Subgroup (Ω ≃ₐ[k] Ω) where
  carrier := {τ | (∀ i, τ (y i) = y i) ∧
    ∀ b, IsIntegral (Algebra.adjoin k (Set.range y)) b → O.valuation (τ b - b) < 1}
  one_mem' := ⟨fun _ => rfl, fun b _ => by simp⟩
  mul_mem' := by
    rintro σ τ ⟨h1, h2⟩ ⟨h3, h4⟩
    refine ⟨fun i => by rw [AlgEquiv.mul_apply, h3, h1], fun b hb => ?_⟩
    have : (σ * τ) b - b = (σ (τ b) - τ b) + (τ b - b) := by rw [AlgEquiv.mul_apply]; ring
    rw [this]
    exact O.valuation.map_add_lt (h2 _ (integral_adjoin_map h3 hb)) (h4 b hb)
  inv_mem' := by
    rintro τ ⟨h1, h2⟩
    have h3 : ∀ i, τ⁻¹ (y i) = y i := fun i => by
      conv_lhs => rw [← h1 i]
      exact τ.symm_apply_apply _
    refine ⟨h3, fun b hb => ?_⟩
    have := h2 _ (integral_adjoin_map h3 hb)
    rw [show τ (τ⁻¹ b) = b from τ.apply_symm_apply b] at this
    rwa [Valuation.map_sub_swap]

theorem exists_close_on_integral_elements {O : ValuationSubring Ω} {y : ι → Ω} {τ : Ω ≃ₐ[k] Ω} : τ ∈ valuation_congruence_of_fixed_coordinates k O y ↔ (∀ i, τ (y i) = y i) ∧
    ∀ b, IsIntegral (Algebra.adjoin k (Set.range y)) b → O.valuation (τ b - b) < 1 := Iff.rfl

def valuation_subring_coordinate_condition (O : ValuationSubring Ω) (Ψ : IntermediateField k Ω) (x : ι → Ω) : Prop :=
  ∀ P : MvPolynomial ι Ψ, (∀ α, (P.coeff α : Ω) ∈ O) → O.valuation (aeval x P) < 1 →
    ∀ α, O.valuation (P.coeff α : Ω) < 1

namespace BigradedVariableIdeal
variable (S : BigradedVariableIdeal k)
def field_range_le_of_ratios_generate (y : S.ι → Ω) : Fin S.n → Ω := fun i => y (.inl i)
def mem_and_fixed_by_compatible_automorphisms (y y' : S.ι → Ω) (D : Ideal S.R) : Prop := ∀ (O : ValuationSubring Ω) (D' : Ideal S.R), S.is_metric_interpolant D' → D' ≤ D →
  valuation_relation_condition O y D' → ∀ a ∈ S.exists_bounded_conjugate_fields y', ∃ (r : ℕ) (b : Ω), b ∈ S.exists_bounded_conjugate_fields y ∧ O.valuation a ^ ringExpChar k ^ r = O.valuation b
end BigradedVariableIdeal

def valuation_extension_condition_11 : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] (S : BigradedVariableIdeal k) (Ω : Type) [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]
  (y : S.ι → Ω) (O : ValuationSubring Ω) (l : ℕ), S.GeneralPosition_1 y → Algebra.IsAlgebraic (S.exists_bounded_conjugate_fields y) Ω → Over k O → (∀ i, y i ∈ O) →
  S.mab_100 O l y = {w | ∃ τ ∈ valuation_congruence_of_fixed_coordinates k O (S.cont_diff_at_complex_linear_apply^[l] y), w = τ ∘ y}

def valued_extension_condition_5 : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] (S : BigradedVariableIdeal k), S.SublatticeShiftAndTailConditions → ∃ Δ ∉ S.I,
  ∀ (Ω : Type) [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] (y y' : S.ι → Ω) (O : ValuationSubring Ω) (D : Ideal S.R) (l : ℕ),
  S.GeneralPosition_1 y → Algebra.IsAlgebraic (S.exists_bounded_conjugate_fields y) Ω → S.power_series_evaluation_condition y' → S.cont_diff_at_complex_linear_apply^[l] y' = S.cont_diff_at_complex_linear_apply^[l] y → valuation_relation_condition O y D → Δ ∉ D → S.mem_and_fixed_by_compatible_automorphisms y y' D →
  ∀ τ ∈ valuation_congruence_of_fixed_coordinates k O y, τ ∘ y' = y'

def valuation_restriction_condition_69 : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] (S : BigradedVariableIdeal k), S.SublatticeShiftAndTailConditions → ∃ Δ ∉ S.I,
  ∀ (Ω : Type) [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] (y y' : S.ι → Ω) (O : ValuationSubring Ω) (D D' : Ideal S.R)
  (l e e' : ℕ), S.GeneralPosition_1 y → Algebra.IsAlgebraic (S.exists_bounded_conjugate_fields y) Ω → S.power_series_evaluation_condition y' → S.cont_diff_at_complex_linear_apply^[l] y' = S.cont_diff_at_complex_linear_apply^[l] y → valuation_relation_condition O y D →
  valuation_relation_condition O y' D' → Δ ∉ D → Δ ∉ D' → S.mem_and_fixed_by_compatible_automorphisms y y' D → S.mem_and_fixed_by_compatible_automorphisms y' y D' → S.Loc l D e → S.Loc l D' e' → e = e'

def valued_field_specialization_condition : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] (S : BigradedVariableIdeal k), S.SublatticeShiftAndTailConditions → ∀ g ∉ S.I, ∃ g' ∉ S.I,
  ∀ (Ω : Type) [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] (y : S.ι → Ω) (G : Subgroup (Ω ≃ₐ[k] Ω)) (m : ℕ)
  (P : Ideal S.R) (h : S.R), S.GeneralPosition_1 y → Algebra.IsAlgebraic (S.exists_bounded_conjugate_fields y) Ω →
  (∀ σ ∈ G, ∃ l, S.cont_diff_at_complex_linear_apply^[l] (σ ∘ y) = S.cont_diff_at_complex_linear_apply^[l] y) → trdeg_of_independent_coordinate_polynomials (fixedField G) (Set.range y) = m →
  P.IsPrime → S.I ≤ P → g' ∉ P →
  (∀ (i : ℕ) (O : ValuationSubring Ω) (D : Ideal S.R), valuation_relation_condition O y D → S.push^[i] D = P → g ∉ D →
    (∀ σ ∈ G, O.valuation (aeval (S.cont_diff_at_complex_linear_apply^[i] (σ ∘ y)) h) < 1 ∧ S.mem_and_fixed_by_compatible_automorphisms y (σ ∘ y) D) ∧
    ∃ (O' : ValuationSubring Ω) (w : Fin m → S.R), (∀ a ∈ fixedField G, a ∈ O' ↔ a ∈ O) ∧ (∀ j, y j ∈ O') ∧
      O'.valuation (aeval (S.cont_diff_at_complex_linear_apply^[i] y) h) = 1 ∧ valuation_subring_coordinate_condition O' (fixedField G) fun a => aeval y (w a)) → False

end
end ValuedFieldExtensions_6
