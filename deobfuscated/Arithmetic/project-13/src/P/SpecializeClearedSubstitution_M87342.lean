import P.PolynomialSizeBounds_M30886
import P.BoundedOfVariableOrConstant_M63391

noncomputable section
namespace w_arith.FixedDegree_1
open MvPolynomial w_arith.V
open w_arith.V.is_adapted_family (specialize)
open w_arith.V.EffectiveForm_1 (Bounded_1)
open w_arith.V.EffectiveForm_1.FiniteIndexData.AuxiliaryPolynomialBounds_1 (degree_coeff_bound_variable bounded_sub_succ_1)
open w_arith.V.EffectiveForm_1.Pol_100.mv_polynomial_relation_condition_2 (bounded_add_2 mv_polynomial_mul_bounded_add effective_form_bound_mono)
open w_arith.V.EffectiveForm_1.GeometricAuxiliaryHypotheses.bombieri_lang_height_bounds_1 (bounded_rename_of_le)
open w_arith.V.is_adapted_family.ArithmeticSpecialization_2 (specialize_rename)
open w_arith.AllDegreesForm_1.height_bound_with_error.ExplicitInequalities_1.RingOfIntegers_5 (bounded_of_variable_or_constant)

variable {γ α β κ : Type}

def cleared_substitution_family (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ)
    (ρ : κ → MvPolynomial (γ ⊕ α) ℤ) : Option (β ⊕ κ) → MvPolynomial (γ ⊕ ((α ⊕ β) ⊕ Bool)) ℤ
  | some (.inl l) => rename (Sum.map id (Sum.inl ∘ Sum.inl)) den * X (.inr (.inl (.inr l))) -
      rename (Sum.map id (Sum.inl ∘ Sum.inl)) (num l)
  | some (.inr i) => rename (Sum.map id (Sum.inl ∘ Sum.inl)) (ρ i)
  | none => X (.inr (.inr true)) - (1 + X (.inr (.inr false)) * rename
              (Sum.map id (Sum.inl ∘ Sum.inl)) den)

theorem specialize_cleared_substitution {R : Type} [CommRing R] (den : MvPolynomial (γ ⊕ α) ℤ)
    (num : β → MvPolynomial (γ ⊕ α) ℤ) (ρ : κ → MvPolynomial (γ ⊕ α) ℤ) (c : γ → R)
    (i : Option (β ⊕ κ)) :
    specialize c (cleared_substitution_family den num ρ i) =
      graph_equations (specialize c den) (fun l => specialize c (num l))
          (fun i => specialize c (ρ i)) i := by
  have hX : ∀ v : (α ⊕ β) ⊕ Bool, specialize c
      (X (Sum.inr v) : MvPolynomial (γ ⊕ ((α ⊕ β) ⊕ Bool)) ℤ) = X v :=
    fun v => by simp [specialize]
  have hsub : ∀ P Q : MvPolynomial (γ ⊕ ((α ⊕ β) ⊕ Bool)) ℤ, specialize c (P - Q) =
      specialize c P - specialize c Q :=
    fun P Q => map_sub _ P Q
  have log_height_add_le_of_finrank_le : ∀ P Q : MvPolynomial (γ ⊕ ((α ⊕ β) ⊕ Bool)) ℤ, specialize c (P + Q) =
      specialize c P + specialize c Q :=
    fun P Q => map_add _ P Q
  have hmul : ∀ P Q : MvPolynomial (γ ⊕ ((α ⊕ β) ⊕ Bool)) ℤ, specialize c (P * Q) =
      specialize c P * specialize c Q :=
    fun P Q => map_mul _ P Q
  have bounded_field_representation_one : specialize c (1 : MvPolynomial (γ ⊕ ((α ⊕ β) ⊕ Bool)) ℤ) = 1 := map_one _
  rcases i with _ | l | i
  · simp only [cleared_substitution_family, graph_equations, hsub, log_height_add_le_of_finrank_le, hmul, bounded_field_representation_one, hX, specialize_rename]
  · simp only [cleared_substitution_family, graph_equations, hsub, hmul, hX, specialize_rename]
  · simp only [cleared_substitution_family, graph_equations, specialize_rename]

theorem bounded_rational_substitution_2 (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ)
    (ρ : κ → MvPolynomial (γ ⊕ α) ℤ) {g : ℕ} (hden : Bounded_1 g den) (hnum : ∀ l, Bounded_1 g (num l))
    (hρ : ∀ i, Bounded_1 g (ρ i)) (i : Option (β ⊕ κ)) :
        Bounded_1 (2 * g + 4) (cleared_substitution_family den num ρ i) := by
  rcases i with _ | l | i
  · simp only [cleared_substitution_family]
    have h1 := mv_polynomial_mul_bounded_add (degree_coeff_bound_variable (Sum.inr (Sum.inr false) : γ ⊕ ((α ⊕ β) ⊕ Bool)))
      (bounded_rename_of_le (Sum.map id (Sum.inl ∘ Sum.inl)) hden)
    have h2 := bounded_add_2 (effective_form_bound_mono (Nat.zero_le (1 + g)) bounded_of_variable_or_constant) h1
    exact effective_form_bound_mono (by omega) (bounded_sub_succ_1
        (effective_form_bound_mono (by omega : 1 ≤ 1 + g + 1) (degree_coeff_bound_variable _)) h2)
  · simp only [cleared_substitution_family]
    exact effective_form_bound_mono (by omega) (bounded_sub_succ_1 (mv_polynomial_mul_bounded_add (bounded_rename_of_le _ hden) (degree_coeff_bound_variable _))
      (effective_form_bound_mono (by omega) (bounded_rename_of_le _ (hnum l))))
  · simp only [cleared_substitution_family]
    exact effective_form_bound_mono (by omega) (bounded_rename_of_le _ (hρ i))

theorem graph_equations_eval {R : Type} [CommRing R] (den : MvPolynomial α R) (num : β → MvPolynomial α R)
    (ρ : κ → MvPolynomial α R) (x : (α ⊕ β) ⊕ Bool → R)
    (hw : ∀ l, eval (fun a => x (.inl (.inl a))) den * x (.inl (.inr l)) =
        eval (fun a => x (.inl (.inl a))) (num l))
    (hρ : ∀ i, eval (fun a => x (.inl (.inl a))) (ρ i) = 0)
    (hU : x (.inr true) = 1 + x (.inr false) * eval (fun a => x (.inl (.inl a))) den)
    (i : Option (β ⊕ κ)) :
    eval x (graph_equations den num ρ i) = 0 := by
  have hr : ∀ P : MvPolynomial α R, eval x (rename (Sum.inl ∘ Sum.inl) P) =
      eval (fun a => x (.inl (.inl a))) P :=
    fun P => by rw [eval_rename]; rfl
  rcases i with _ | l | i
  · simp only [graph_equations, map_sub, map_add, map_mul, map_one, eval_X, hr, hU, sub_self]
  · simp only [graph_equations, map_sub, map_mul, eval_X, hr, hw, sub_self]
  · simp only [graph_equations, hr, hρ]

end w_arith.FixedDegree_1
