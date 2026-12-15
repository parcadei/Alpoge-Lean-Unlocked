import P.Positivity_M36938
import P.PrescribedLocalFactors_M03790
import P.IntegralSymplecticAffineMap_M10557
import P.Sized_M38132

noncomputable section
namespace w_arith.AbelianHeights_1.GradedOperatorExpansion
open MvPolynomial w_arith.V.EffectiveForm_1 NumberField Height Module Fintype NumberFieldEmbeddings_1 ArithmeticAnalysis
open scoped Nat

variable {g M : ℕ}

structure ThetaTransformationLaw_1 (s : CharacteristicPhaseAction g M) (Ω W : Matrix (Fin g) (Fin g) ℂ) (κ : ℂ) (A : Matrix (Fin g) (Fin g) ℂ) :
    Prop where
  det : A.det ^ 4 = κ ^ 8
  null : theta_value_at_level M Ω = κ • s.null W
  gradient : ∀ e j, theta_partial_derivative {j} M Ω 0 e = κ * s.phase e * ∑ i, theta_partial_derivative {i} M W 0 (s.map e) * A i j
  harmonic : ∀ c P, theta_polynomial_value Ω c P = κ ^ 2 * s.phase c.1 * s.phase c.2 *
    theta_polynomial_value W (s.map c.1, s.map c.2) (aeval (fun j => ∑ i, X i * C (A i j)) P)

def theta_transformation_of_symplectic_affine_map : Prop := ∀ g M, 0 < M → 4 ∣ M → ∀ T : IntegralSymplecticAffineMap (Fin g), ∃ (s : CharacteristicPhaseAction g M)
  (π : Equiv.Perm (rank_condition_space g M)), (∀ e, (π e).1 = s.map e.1) ∧
    ∀ Ω W κ, Siegel_1 Ω → Siegel_1 W → T.symplectic_period_relation Ω W κ → ∃ A, ThetaTransformationLaw_1 s Ω W κ A

def theta_polynomial_linearity_and_product_formula : Prop := ∀ (g M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (c : Der_100 g M × Der_100 g M),
  Siegel_1 τ → IsLinearMap ℂ (theta_polynomial_value τ c) ∧ ∀ (ι : Type) [DecidableEq ι] (s : Finset ι) (l : ι → Fin g),
    theta_polynomial_value τ c (∏ i ∈ s, X (l i)) = ∑ t ∈ s.powerset, Complex.I ^ (s \ t).card *
      (theta_partial_derivative (t.val.map l) M τ 0 c.1 * theta_partial_derivative ((s \ t).val.map l) M τ 0 c.2)

section Vector
variable (M) {δ : Type} (Φ : Matrix (Fin g) (Fin g) ℂ → δ → ℂ)

def theta_fourth_power_transformation (k : ℕ) : Prop := ∀ T : IntegralSymplecticAffineMap (Fin g), ∃ (s : CharacteristicPhaseAction g M) (π : Equiv.Perm δ) (ζ : δ → ℂ),
  (∀ j, ζ j ^ (4 * M ^ 2) = 1) ∧ ∀ Ω W κ, Siegel_1 Ω → Siegel_1 W → T.symplectic_period_relation Ω W κ →
    theta_value_at_level M Ω = κ • s.null W ∧ ∀ j, Φ Ω j ^ 4 = κ ^ (4 * k) * (ζ j * Φ W (π j)) ^ 4

structure SiegelFamilyBounds [Fintype δ] (n A : ℕ) : Prop where
  pos : 0 < n
  card_le : card δ ≤ A
  exists_bound_on_forms : ∀ j, has_bounded_polynomial_representation_1 {ξ | Siegel_1 (exists_pos_period_on M ξ)} A fun ξ => n * Φ (exists_pos_period_on M ξ) j
  norm_le : ∀ Ω, Siegel_1 Ω → matrix_tolerance_condition (1 / (4 * (g + 1)! : ℕ)) Ω → ∀ j, ‖n * Φ Ω j‖ ≤ A

def RelationCountingBound (r : ℝ) : Prop :=
  ∃ c > (0 : ℝ), ∀ Ω, Med_100 Ω → ∃ j, c * Real.exp (-(r * NumberFieldEmbeddings_1.period_matrix_bound Ω)) ≤ ‖Φ Ω j‖
end Vector

def period_family_predicate (P : ∀ (g _ _ _ _ : ℕ) (δ : Type) [Fintype δ], (Matrix (Fin g) (Fin g) ℂ → δ → ℂ) → Prop) : Prop :=
  ∀ (g M k n A : ℕ) (δ : Type) [Fintype δ] (Φ : Matrix (Fin g) (Fin g) ℂ → δ → ℂ), matrix_dimension_bound_1 g ≤ M → 4 ∣ M → 0 < k →
    theta_fourth_power_transformation M Φ k → SiegelFamilyBounds M Φ n A → P g M k n A δ Φ

def period_rank_value (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (E : Fin g → rank_condition_space g M) : ℂ :=
  theta_matrix_value M τ (Subtype.val ∘ E)

variable (G : ℕ → ℕ)

def witt_polynomial_weight_bound : Prop := period_family_predicate fun g M k n A δ _ Φ => ∃ (S : Type) (_ : Fintype S)
  (X : ComplexFibreFamily (Sym2 (Fin g)) (Der_100 g M) Unit δ S (4 * k) 0), X.Sized_1 (G (g + M + A)) ∧
    (∀ χ, relation_map_condition χ → X.character_scale_condition χ (Real.pi / (32 * (g + 1)!))) ∧ (∀ r, RelationCountingBound Φ r → X.CountingScaleBounds (4 * r)) ∧
    (∀ s ξ, X.fibre s ξ = 1) ∧ X.denominator = 0 ∧ ∃ s, ∀ Ω, Siegel_1 Ω → ∃ ξ ∈ X.domain,
      X.base s ξ = theta_value_at_level M Ω ∧ X.form s ξ = fun j => (n * Φ Ω j) ^ 4

def arithmetic_polynomial_bound_30 : Prop := period_family_predicate fun g M k _ A δ _ Φ => ∀ τ, Siegel_1 τ → ∀ (L : Type) [Field L] [NumberField L]
  (i : L →+* ℂ) (y : Der_100 g M → L), embedded_coordinate_condition i (theta_value_at_level M τ) y →
    ∃ (L' : Type) (_ : Field L') (_ : NumberField L') (_ : Algebra L L') (i' : L' →+* ℂ) (w : δ → L'),
      i'.comp (algebraMap L L') = i ∧ embedded_coordinate_condition i' (Φ τ) w ∧
        relative_height L w ≤ (k + 1) * logHeight y + G (g + M + k + A) * finrank ℚ L

def arithmetic_polynomial_relation_8 : Prop := period_family_predicate fun g M k _ A δ _ Φ => ∀ (e : ℕ) (r : ℝ), RelationCountingBound Φ r →
  4 ^ g * (e + 1) * (4 * r) < Real.pi / (32 * (g + 1)!) → ∀ τ, Siegel_1 τ → Φ τ ≠ 0 ∧ ∀ (L : Type) [Field L]
    [NumberField L] (i : L →+* ℂ) (y : Der_100 g M → L) (w : δ → L), embedded_coordinate_condition i (theta_value_at_level M τ) y →
      embedded_coordinate_condition i (Φ τ) w →
        (k - 1 / (e + 1 : ℝ)) * logHeight y ≤ logHeight w + G (g + M + k + A + e) * finrank ℚ L

def number_field_polynomial_condition_6 : Prop := ∀ g M, 0 < M → 4 ∣ M → theta_fourth_power_transformation M (period_rank_value (g := g) M) (g + 2) ∧
  ∀ s D, theta_fourth_power_transformation M (fun τ => theta_derivative_coefficient (g := g) (M := M) (s := s) (D := D) τ) (D * (g + 1) + 2 * s)

def arithmetic_polynomial_bound_20 : Prop := ∀ g M, 0 < M → SiegelFamilyBounds M (period_rank_value (g := g) M) (M ^ g) (G (g + M)) ∧
  ∀ s D, SiegelFamilyBounds M (fun τ => theta_derivative_coefficient (g := g) (M := M) (s := s) (D := D) τ) (M ^ (g * D)) (G (g + M + s + D))

def period_rank_relation_count_bound (N : ℕ → ℕ) : Prop := ∀ g M, N g ≤ M → 4 ∣ M → RelationCountingBound (period_rank_value (g := g) M) (N g / M ^ 2)

def period_relation_auxiliary_degree (M₁ : ℕ → ℕ → ℕ) (N : ℕ → ℕ) (g n : ℕ) : ℕ :=
  M₁ g n * (4 * (matrix_dimension_bound_1 g + 128 * 4 ^ g * (n + 1) * (g + 1)! * N g))

def polynomial_point_bound : Prop := ∀ G G', Lift G G' → witt_polynomial_weight_bound G'
def field_bound_lifting : Prop := ∀ G G', Lift G G' → witt_polynomial_weight_bound G → arithmetic_polynomial_bound_30 G'
def growth_of_period_relation_degree : Prop := ∀ G G', Lift G G' → witt_polynomial_weight_bound G → arithmetic_polynomial_relation_8 G'
def number_field_polynomial_height_bound_1 : Prop := theta_transformation_of_symplectic_affine_map → theta_polynomial_linearity_and_product_formula → number_field_polynomial_condition_6
def polynomial_degree_bound_35 : Prop := theta_polynomial_linearity_and_product_formula → ∀ G G', Lift G G' → arithmetic_polynomial_bound_20 G'
def number_field_polynomial_coefficient_bound : Prop := polynomial_point_bound → field_bound_lifting → growth_of_period_relation_degree → number_field_polynomial_condition_6 →
  (∀ G G', Lift G G' → arithmetic_polynomial_bound_20 G') → ∀ M₁ N, arithmetic_polynomial_degree_bound M₁ → period_rank_relation_count_bound N →
    theta_locus_degree_and_height_conditions (period_relation_auxiliary_degree M₁ N)

end w_arith.AbelianHeights_1.GradedOperatorExpansion
