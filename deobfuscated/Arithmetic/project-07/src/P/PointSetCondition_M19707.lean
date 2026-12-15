module
public import P.CoordinateMinor_M82343
public import P.DegreeHeightCondition_M54094

@[expose] public section

noncomputable section
namespace Corollaries_1.DifferentialMatrixModel
open NumberField Height MvPolynomial Module w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.EffectiveHeightBounds

section Defs
variable {Z σ ν F : Type} [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Field F]

def polynomial_direction_condition_2 (ρ : ν → MvPolynomial (Z ⊕ σ ⊕ ν) ℤ) (z : Z → F) (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F) : Prop :=
  (∀ i, aeval (Sum.elim z x) (ρ i) = 0) ∧
    (Matrix.of fun i j => aeval (Sum.elim z x) (pderiv (.inr (.inr j)) (ρ i))).det ≠ 0 ∧
    (∀ s t, v s (.inl t) = if s = t then 1 else 0) ∧
    ∀ s i, ∑ l, v s l * aeval (Sum.elim z x) (pderiv (.inr l) (ρ i)) = 0

def point_set_condition (N : ℕ) (T : Set ((σ ⊕ ν → F) × (σ → σ ⊕ ν → F))) : Prop :=
  ∀ H : MvPolynomial σ F, H ≠ 0 → H.totalDegree ≤ N → ∃ p ∈ T, eval (p.1 ∘ .inl) H ≠ 0

open Classical in
def projective_integrality_at [NumberField F] (z : Z → F) (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F) (E : ℝ) : Prop :=
  ∀ (a : InfinitePlace F → σ → σ ⊕ ν) (b : FinitePlace F → σ → σ ⊕ ν),
    (∀ w, coordinate_minor x v (a w) ≠ 0) → (∀ w, coordinate_minor x v (b w) ≠ 0) →
      ∑ w : InfinitePlace F, w.mult * Real.log (w (coordinate_minor x v (a w))) +
        ∑ᶠ w : FinitePlace F, (Real.log (w (coordinate_minor x v (b w))) -
          if (∀ j, z j ≠ 0 → w (z j) = 1) ∧ ∃ s, w (x (b w s)) ≠ 1 then AffineRatioCover.log_residue_norm w else 0) ≤ E
end Defs

def rational_fiber_card_bound (N : ℕ → ℕ) (Q : ℕ → ℕ → Prop) (err : ℕ → ℕ → ℝ → ℝ) : Prop :=
  ∀ (g : ℕ) (Z σ ν : Type) [Fintype Z] [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]
    (ρ : ν → MvPolynomial (Z ⊕ σ ⊕ ν) ℤ), Fintype.card (Z ⊕ σ ⊕ ν) ≤ g → (∀ i, Bounded_1 g (ρ i)) →
    ∀ (F : Type) [Field F] [NumberField F], Q g (finrank ℚ F) →
      ∀ (z : Z → F) (T : Set ((σ ⊕ ν → F) × (σ → σ ⊕ ν → F))), (∀ p ∈ T, polynomial_direction_condition_2 ρ z p.1 p.2) → point_set_condition (N g) T →
        ∃ p ∈ T, projective_integrality_at z p.1 p.2 ((1 / (g + 1) : ℝ) * (∑ j, logHeight₁ (z j) + ∑ l, logHeight₁ (p.1 l)) +
          err g (finrank ℚ F) (Real.log |(discr F : ℝ)|))

def linear_ideal_degree_growth_condition (G : ℕ → ℕ) : Prop := rational_fiber_card_bound G (fun _ _ => True) fun g d L => G (g + d) * (1 + L)

def degree_bound_condition_1 (G : ℕ → ℕ) : Prop := rational_fiber_card_bound G (fun g d => d ≤ g) fun g _ L => L / (g + 1) + G g

def bounded_variable_elimination : Prop := ∀ (g : ℕ) (Z F : Type) [Fintype Z] [DecidableEq Z] [Field F] [CharZero F] (U : Finset Z)
  (H : Z → MvPolynomial Z ℤ) (z : Z → F), (∀ j, Bounded_1 g (H j)) → polynomial_coordinate_family_condition U H z → Exceptional_1 g (fun j : U => z j) →
    ∃ j ∈ U, ∃ H' : Z → MvPolynomial Z ℤ, (∀ i, Bounded_1 (2 ^ g * g) (H' i)) ∧ polynomial_coordinate_family_condition (U.erase j) H' z

def point_set_condition_of_not_exceptional : Prop := ∀ (e r : ℕ) (U σ ν F : Type) [Fintype U] [Fintype σ] [Field F] (z : U → F)
  (T : Set ((σ ⊕ ν → F) × (σ → σ ⊕ ν → F))), ¬ Exceptional_1 e z →
    point_set_condition (e * (2 ^ (e + 1) + 1) ^ (e + 1) ^ (Fintype.card U + r * Fintype.card σ)) T →
      ∃ p : Fin r → (σ ⊕ ν → F) × (σ → σ ⊕ ν → F), (∀ i, p i ∈ T) ∧
        ¬ Exceptional_1 e (Sum.elim z fun q : Fin r × σ => (p q.1).1 (.inl q.2))

def coordinate_minor_product_identity : Prop := ∀ (g r : ℕ) (Z σ ν F : Type) [Fintype Z] [DecidableEq Z] [Fintype σ] [DecidableEq σ]
  [Fintype ν] [DecidableEq ν] [Field F] (ρ : ν → MvPolynomial (Z ⊕ σ ⊕ ν) ℤ) (U : Finset Z) (H : Z → MvPolynomial Z ℤ)
  (z : Z → F) (x : Fin r → σ ⊕ ν → F) (v : Fin r → σ → σ ⊕ ν → F), (∀ i, Bounded_1 g (ρ i)) → (∀ j, Bounded_1 g (H j)) →
    polynomial_coordinate_family_condition U H z → (∀ i, polynomial_direction_condition_2 ρ z (x i) (v i)) →
      ∃ (R : {j // j ∉ U} ⊕ Fin r × ν → MvPolynomial ((U ⊕ Fin r × σ) ⊕ {j // j ∉ U} ⊕ Fin r × ν) ℤ)
        (V : U ⊕ Fin r × σ → (U ⊕ Fin r × σ) ⊕ {j // j ∉ U} ⊕ Fin r × ν → F), (∀ i, Bounded_1 g (R i)) ∧
        let X : (U ⊕ Fin r × σ) ⊕ {j // j ∉ U} ⊕ Fin r × ν → F :=
          Sum.elim (Sum.elim (fun j => z j) fun q => x q.1 (.inl q.2)) (Sum.elim (fun j => z j) fun q => x q.1 (.inr q.2))
        Tangent_1 R X V ∧ ∀ I : Fin r → σ → σ ⊕ ν, coordinate_minor X V (Sum.elim (fun j => .inl (.inl j)) fun q =>
          (I q.1 q.2).elim (fun s => .inl (.inr (q.1, s))) fun n => .inr (.inr (q.1, n))) =
            (∏ j : U, (z j)⁻¹) * ∏ i, coordinate_minor (x i) (v i) (I i)

def number_field_polynomial_system : Prop := iterate_and_jump_growth_laws → bounded_variable_elimination → point_set_condition_of_not_exceptional → coordinate_minor_product_identity → ∀ G G' : ℕ → ℕ, theta_locus_at 1 G G' →
  ((uniform_arithmetic_bounds_1 G fun g d => G (g + d)) → linear_ideal_degree_growth_condition G') ∧ (degree_height_bound_condition G G → degree_bound_condition_1 G')

end Corollaries_1.DifferentialMatrixModel
