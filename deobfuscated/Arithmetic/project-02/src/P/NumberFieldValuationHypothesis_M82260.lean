module
public import P.ArithmeticAction_M10593

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1
open NumberField MvPolynomial

def finite_geometric_torsion : Prop := ∀ (S : SmoothHomogeneousPresentation) (m : ℕ), m ≠ 0 → {p : S.G.FieldValuedPoint S.E | m • p = 0}.Finite

def number_field_valuation_hypothesis_2 : Prop :=
  ∀ (S : SmoothHomogeneousPresentation) (H : AddSubgroup (S.G.FieldValuedPoint S.E)), (∀ p : S.G.FieldValuedPoint S.E, S.point_specialization_condition H p → p ∈ H) →
    ∃ H₀, S.point_subgroup_condition H₀ H

def local_valuation_bound_3 : Prop :=
  ∀ (S : SmoothHomogeneousPresentation) (K : Type) [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K] (P : S.G.FieldValuedPoint K),
    S.projective_polynomial_condition P → (∀ p : S.G.FieldValuedPoint S.E, S.point_specialization_condition (S.point_subgroup P) p → p ∈ S.point_subgroup P) ∧
      ∀ (A : Set (S.G.FieldValuedPoint S.E)) (U : Finset (S.G.FieldValuedPoint S.E)), S.point_set_relation P A → (∀ u ∈ U, u ∉ S.point_subgroup P) →
        S.point_set_relation P {p ∈ A | ∀ u ∈ U, p + u ∉ S.binary_witt_polynomials P}

def fiber_difference_membership : Prop :=
  ∀ (S : SmoothHomogeneousPresentation) (K : Type) [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]
    (L : Type) [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L] (P : S.G.FieldValuedPoint K)
    (δ : S.G.FieldValuedPoint L), S.projective_polynomial_condition P → S.ThetaRelationEmbedding P δ → ∀ c ∈ S.binary_witt_polynomials δ, ∀ c' ∈ S.binary_witt_polynomials δ, c - c' ∈ S.point_subgroup P

def theta_embedding_of_point_specialization : Prop :=
  ∀ (S : SmoothHomogeneousPresentation) (K : Type) [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]
    (L : Type) [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L] (P : S.G.FieldValuedPoint K)
    (δ : S.G.FieldValuedPoint L), S.projective_polynomial_condition P → S.point_specialization_condition (S.point_subgroup P) δ → S.ThetaRelationEmbedding P δ

def number_field_valuation_estimate : Prop :=
  ∀ (S : SmoothHomogeneousPresentation) (K : Type) [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K] (P : S.G.FieldValuedPoint K),
    ∃ F : IntermediateField S.k S.E, FiniteDimensional S.k F ∧
      (∀ τ ∈ F.fixingSubgroup, ∀ p, p ∈ S.binary_witt_polynomials P ↔ S.arithmeticAction_1 τ p ∈ S.binary_witt_polynomials P) ∧
      ∀ A A' : Set (S.G.FieldValuedPoint S.E), S.point_specialization_condition A P → (∀ p ∈ A, ∃ τ ∈ F.fixingSubgroup, S.arithmeticAction_1 τ p ∈ A') →
        S.point_specialization_condition A' P

def finite_pair_condition : Prop :=
  ∀ (S : SmoothHomogeneousPresentation) (K : Type) [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K] (P : S.G.FieldValuedPoint K),
    S.projective_polynomial_condition P → ∀ S₀ G₀, S.point_subgroup_condition S₀ (S.point_subgroup P) → S.point_subgroup_condition G₀ ⊤ →
    ∀ (o : Fin (S.r + 1)) (e : Fin (S.r + 1) → S.E), S.ω.projective_chart_condition_1 o e → (0 : S.G.FieldValuedPoint S.E).BaseChangeCompatibility e →
    ∃ (n : ℕ) (f : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.E), n ≠ 0 ∧ (∀ l, eval e (f l) = e l) ∧
      ∀ p ∈ G₀, ∀ x, p.BaseChangeCompatibility x → x o = 1 → eval x (f o) ≠ 0 → ∃ p' : S.G.FieldValuedPoint S.E, p'.BaseChangeCompatibility (fun l => eval x (f l)) ∧
        p' - n • p ∈ S₀ ∧ ∀ s ∈ S₀, ∀ y, (p + s).BaseChangeCompatibility y → y o = 1 → eval y (f o) ≠ 0 → p'.BaseChangeCompatibility fun l => eval y (f l)

def core_hypothesis_2 : Prop := intermediate_field_of_derivation_constants → subfield_derivation_condition → LieSubalgebraReduction → fiber_difference_membership → theta_embedding_of_point_specialization → finite_pair_condition

def number_field_local_valuation_condition : Prop :=
  ∀ (S : SmoothHomogeneousPresentation) (L : Type) [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]
    (n p : ℕ) (η : Fin n → S.G.FieldValuedPoint L) (lam : Fin p → Fin S.ω.g → S.E),
    let w := fun (D : Derivation S.E L L) (i : Fin n × Fin p) => ∑ a, lam i.2 a • S.point_derivation_coordinate D (η i.1) a
    ∃ Y : Finset L, (∀ s : L ≃+* L, (∀ D, ∃ D', (fun i => s (w D i)) = w D') → ∀ y ∈ Y, s y = y) ∧
      ∀ μ : Fin n × Fin p → S.E,
        (∀ v : Fin n × Fin p → S.E, (∃ D, w D = fun i => algebraMap S.E L (v i)) → ∑ i, μ i * v i = 0) →
        ∃ (N : ℕ) (t y : Fin N → L),
          (∀ j, IsAlgebraic (IntermediateField.adjoin S.E (Y : Set L)) (t j) ∧
            IsAlgebraic (IntermediateField.adjoin S.E (Y : Set L)) (y j)) ∧
          ∀ D, ∑ i, μ i • w D i = ∑ j, t j * D (y j)

def finite_place_bound_condition : Prop :=
  ∀ (S : SmoothHomogeneousPresentation) (I : Type) (𝒰 : Ultrafilter I), ∃ (L : Type) (_ : Field L) (_ : Algebra S.k L) (_ : Algebra S.E L)
    (_ : IsScalarTower S.k S.E L) (g : (I → S.E) →ₐ[S.E] L) (γ : (I → S.G.FieldValuedPoint S.E) →+ S.G.FieldValuedPoint L),
    Function.Surjective g ∧ (∀ a, g a = 0 ↔ ∀ᶠ i in (𝒰 : Filter I), a i = 0) ∧
    (∀ (t : I → S.G.FieldValuedPoint S.E) (x : I → Fin (S.r + 1) → S.E), (∀ᶠ i in (𝒰 : Filter I), (t i).BaseChangeCompatibility (x i)) →
      (γ t).BaseChangeCompatibility fun l => g fun i => x i l) ∧
    (∀ t, ∀ᶠ i in (𝒰 : Filter I), t i ∈ S.binary_witt_polynomials (γ t)) ∧
    ∀ σ : S.E ≃ₐ[S.k] S.E, ∃ s : L ≃ₐ[S.k] L, (∀ a, s (g a) = g fun i => σ (a i)) ∧
      ∀ t, S.G.map S.homogeneous (s : L →ₐ[S.k] L) (γ t) = γ fun i => S.arithmeticAction_1 σ (t i)

def valuation_extension_hypothesis_10 : Prop :=
  ∀ (E : Type) [Field E] [CharZero E] [IsAlgClosed E] (s : E ≃+* E), (∀ a, ∃ j : ℕ, j ≠ 0 ∧ (s ^ j) a = a) →
    ∀ (n : Type) [Fintype n] [DecidableEq n] (A : Matrix n n ℚ), IsUnit A → ∃ j : ℕ, j ≠ 0 ∧
      ∀ T : Submodule E (n → E), (∀ v ∈ T, ∃ u ∈ T, (fun i => s (v i)) = (A.map (algebraMap ℚ E)).mulVec u) →
        ∀ v ∈ T, ((A ^ j).map (algebraMap ℚ E)).mulVec v ∈ T

def arithmetic_norm_condition_2 : Prop :=
  ∀ (S : SmoothHomogeneousPresentation) (K : Type) [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K] (P : S.G.FieldValuedPoint K),
    S.projective_polynomial_condition P → ∃ F : IntermediateField S.k S.E, FiniteDimensional S.k F ∧ ∀ σ ∈ F.fixingSubgroup,
      ∀ Φ : Polynomial ℤ, Φ ≠ 0 → ∀ A, S.point_set_relation P A → (∀ t ∈ A, Polynomial.aeval (S.arithmeticAction_1 σ) Φ t ∈ S.point_subgroup P) →
        ∃ (j : ℕ) (c : S.G.FieldValuedPoint S.E), j ≠ 0 ∧ S.point_set_relation P {t ∈ A | (S.arithmeticAction_1 σ ^ j) t - t - c ∈ S.point_subgroup P}

def finite_place_condition_3 : Prop :=
  number_field_valuation_estimate → fiber_difference_membership → theta_embedding_of_point_specialization → number_field_local_valuation_condition → finite_place_bound_condition → valuation_extension_hypothesis_10 → arithmetic_norm_condition_2

def valuation_radius_bound (R : ℕ) : Prop :=
  ∀ (S : SmoothHomogeneousPresentation) (K : Type) [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K] (P : S.G.FieldValuedPoint K),
    S.projective_polynomial_condition P → ∀ S₀ ≤ S.point_subgroup P, add_subgroup_condition S₀ → ∀ F : IntermediateField S.k S.E, FiniteDimensional S.k F →
    ∀ (T : Finset S.E) (A : Set (S.G.FieldValuedPoint S.E)), S.point_set_relation P A →
      (∀ x ∈ A, (∀ τ ∈ F.fixingSubgroup, S.arithmeticAction_1 τ (R • x) - R • x ∈ S₀) ∧
        ∀ O : ValuationSubring S.E, (∀ t ∈ T, t ∈ O) → S.Integral O (R • x)) → S.ThetaRelationEmbedding P P

def valuation_radius_bound_one_criterion : Prop :=
  intermediate_field_of_derivation_constants → valuation_comparison_condition_1 → has_local_degree_bound → valuation_approximation_condition_1 → number_field_valuation_estimate → valuation_radius_bound 1

def nonzero_scale_reduction : Prop := valuation_radius_bound 1 → ∀ R, R ≠ 0 → valuation_radius_bound R

end Corollaries_1.LogCotangent_1
