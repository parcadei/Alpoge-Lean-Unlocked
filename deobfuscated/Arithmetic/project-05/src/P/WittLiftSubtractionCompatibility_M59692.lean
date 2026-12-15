module
public import P.NumberFieldValuationHypothesis_M82260
public import P.AdditiveGroupFunctorLift_M24910

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1
open NumberField MvPolynomial

def prime_cardinality_condition : Prop :=
  ∀ S : SmoothHomogeneousPresentation, ∃ T : Finset S.E, ∀ O : ValuationSubring S.E, (∀ t ∈ T, t ∈ O) → S.iterated_derivative_bound O

def witt_subtraction_valuation_condition : Prop :=
  ∀ (S : SmoothHomogeneousPresentation) (O : ValuationSubring S.E), S.iterated_derivative_bound O → ∃ H H₁ : AddSubgroup (S.G.FieldValuedPoint S.E),
    (∀ p, p ∈ H ↔ S.Integral O p) ∧ (∀ p, p ∈ H₁ ↔ S.congruent_mod_valuation O p 0) ∧
      ∀ p ∈ H, ∀ q ∈ H, p - q ∈ H₁ ↔ S.congruent_mod_valuation O p q

def WittLiftSubtractionCompatibility : Prop :=
  ∀ (S : SmoothHomogeneousPresentation) (O : ValuationSubring S.E), S.iterated_derivative_bound O →
    (∀ (o : Fin (S.r + 1)) (e : Fin (S.r + 1) → S.E), S.ω.projective_chart_condition_1 o e → (0 : S.G.FieldValuedPoint S.E).BaseChangeCompatibility e → (∀ l, e l ∈ O) →
      ∀ (p q : S.G.FieldValuedPoint S.E) x y (γ γ' : O.ValueGroup), p.BaseChangeCompatibility x → q.BaseChangeCompatibility y → x o = 1 → y o = 1 → γ < 1 → γ' < 1 →
        (∀ l, O.valuation (x l - e l) ≤ γ) → (∀ l, O.valuation (y l - e l) ≤ γ') →
        ∃ z, (p + q).BaseChangeCompatibility z ∧ z o = 1 ∧ ∀ l, O.valuation (z l - x l - y l + e l) ≤ γ * γ') ∧
    ∀ (u : S.G.FieldValuedPoint S.E) (m : ℕ), S.congruent_mod_valuation O u 0 → O.valuation (m : S.E) = 1 → m • u = 0 → u = 0

def ramification_subgroup_condition : Prop :=
  ∀ (k E : Type) [Field k] [NumberField k] [Field E] [Algebra k E] [IsAlgClosure k E] (T : Finset E),
    ∃ (p : ℕ) (O : ValuationSubring E), p.Prime ∧ O.valuation (p : E) < 1 ∧ (∀ t ∈ T, t ∈ O) ∧
      ∀ F : IntermediateField k E, FiniteDimensional k F →
        (∃ σ ∈ F.fixingSubgroup, ∃ q, 2 ≤ q ∧ ramification_condition O q σ) ∧
          valuation_inertia_condition O p {τ | τ ∈ F.fixingSubgroup ∧ ramification_condition O 1 τ}

structure ProjectiveLawRepresentation {κ : Type} [Field κ] {r n : ℕ}
    (law : Fin n → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) κ) (V : Type) [AddCommGroup V] where
  Has : V → (Fin (r + 1) → κ) → Prop
  exists_point_of_homogeneous_zero : ∀ v, ∃ x, Has v x
  ne_zero : ∀ {v x}, Has v x → x ≠ 0
  base_change_iff_point_condition : ∀ {v x y}, Has v x → (Has v y ↔ ∃ c : κ, c ≠ 0 ∧ y = c • x)
  ext : ∀ {v w x}, Has v x → Has w x → v = w
  complete : ∀ {v w x y}, Has v x → Has w y → ∃ j l, eval (Sum.elim x y) (law j l) ≠ 0
  sound : ∀ {v w x y}, Has v x → Has w y → ∀ j l, eval (Sum.elim x y) (law j l) ≠ 0 →
    Has (v - w) fun l => eval (Sum.elim x y) (law j l)

def rational_function_extension_degree_bound : Prop :=
  ∀ (κ K n : Type) [Field κ] [Field K] [Algebra κ K] [Finite n] (ξ : n → K),
    IntermediateField.adjoin κ (Set.range ξ) = ⊤ → ∀ d : ℕ, Algebra.trdeg κ K = d → ∃ C : ℕ, ∀ (D : ℕ)
      (f : Option (Fin d) → MvPolynomial n κ), 0 < D → (∀ i, (f i).totalDegree ≤ D) →
      AlgebraicIndependent κ (fun i => aeval ξ (f (some i)) / aeval ξ (f none)) →
      Module.rank (IntermediateField.adjoin κ (Set.range fun i => aeval ξ (f (some i)) / aeval ξ (f none))) K ≤
        (C * D ^ d : ℕ)

def integer_polynomial_principle (p : Polynomial ℤ → Prop) : Prop :=
  ∀ (κ : Type) [Field κ] [IsAlgClosed κ] (r n : ℕ)
    (law : Fin n → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) κ) (V : Type) [AddCommGroup V]
    (c : ProjectiveLawRepresentation law V) (q : ℕ) (π : Module.End ℤ V), 2 ≤ q → (∀ v x, c.Has v x → c.Has (π v) fun l => x l ^ q) →
    ∀ (W : Type) [AddCommGroup W] (s : Module.End ℤ W) (f : W →+ V), (∀ w, f (s w) = π (f w)) →
      add_subgroup_condition (⊤ : AddSubgroup W) → (∀ w : W, IsOfFinAddOrder w) → (∀ m : ℕ, m ≠ 0 → {w : W | m • w = 0}.Finite) →
      ∃ F : Polynomial ℤ, p F ∧ ∀ w, Polynomial.aeval π F (f w) = 0

def nonzero_polynomial_principle_of_degree_bound : Prop := rational_function_extension_degree_bound → integer_polynomial_principle (· ≠ 0)

def has_ramification_bound : Prop := integer_polynomial_principle (· ≠ 0) → integer_polynomial_principle integer_polynomial_valuation_condition

def arithmetic_place_condition : Prop :=
  ∀ (S : SmoothHomogeneousPresentation) (O : ValuationSubring S.E), S.iterated_derivative_bound O → (∀ u : S.G.FieldValuedPoint S.E, IsOfFinAddOrder u → S.Integral O u) →
    ∀ (q : ℕ) (σ : S.E ≃ₐ[S.k] S.E), 2 ≤ q → ramification_condition O q σ → ∃ F : Polynomial ℤ, integer_polynomial_valuation_condition F ∧
      ∀ u : S.G.FieldValuedPoint S.E, IsOfFinAddOrder u → S.congruent_mod_valuation O (Polynomial.aeval (S.arithmeticAction_1 σ) F u) 0

def witt_lift_valuation_extension_criterion : Prop :=
  finite_geometric_torsion → number_field_valuation_hypothesis_2 → witt_subtraction_valuation_condition → integer_polynomial_principle integer_polynomial_valuation_condition → arithmetic_place_condition

def eventual_prime_scale_difference_bound : Prop :=
  ∀ (S : SmoothHomogeneousPresentation) (K : Type) [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K] (P : S.G.FieldValuedPoint K),
    S.projective_polynomial_condition P → ∃ (F : IntermediateField S.k S.E) (T : Finset S.E), FiniteDimensional S.k F ∧
      ∀ O : ValuationSubring S.E, S.iterated_derivative_bound O → (∀ t ∈ T, t ∈ O) → ∀ p : ℕ, p.Prime → O.valuation (p : S.E) < 1 →
      ∀ I : Set (S.E ≃ₐ[S.k] S.E), (∀ τ ∈ I, τ ∈ F.fixingSubgroup ∧ ramification_condition O 1 τ) → valuation_inertia_condition O p I →
        ∃ c : ℕ, c ≠ 0 ∧ ∀ u : S.G.FieldValuedPoint S.E, IsOfFinAddOrder u → S.congruent_mod_valuation O u 0 →
          (∀ τ ∈ I, S.arithmeticAction_1 τ u - u ∈ S.point_subgroup P) → c • u ∈ S.point_subgroup P

def cone_polynomial_condition_2 : Prop :=
  number_field_valuation_hypothesis_2 → local_valuation_bound_3 → finite_pair_condition → witt_subtraction_valuation_condition → WittLiftSubtractionCompatibility → eventual_prime_scale_difference_bound

def valuation_product_condition : Prop :=
  ∀ (W : Type) [AddCommGroup W] (τ : Module.End ℤ W) (p : ℕ), p.Prime → (∀ w, p ^ 2 • w = 0 → τ w = w) →
    ∀ (t : W) (m : ℕ), τ t ≠ t → p ^ m • (τ t - t) = 0 → ∃ j : ℕ, (τ ^ j) t ≠ t ∧ p • ((τ ^ j) t - t) = 0

def arithmetic_action_difference_constraint : Prop :=
  ∀ (S : SmoothHomogeneousPresentation) (K : Type) [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K] (P : S.G.FieldValuedPoint K),
    S.G.projective_addition_condition → S.projective_polynomial_condition P → ∀ Γ₀ : AddSubgroup (S.G.FieldValuedPoint S.E), Γ₀.FG →
    S.point_specialization_condition {p ∈ S.binary_witt_polynomials P | ∃ n : ℕ, n ≠ 0 ∧ n • p ∈ Γ₀} P →
    ∀ F₀ : IntermediateField S.k S.E, FiniteDimensional S.k F₀ →
    ∃ (F : IntermediateField S.k S.E) (A : Set (S.G.FieldValuedPoint S.E)) (Φ : Polynomial ℤ), F₀ ≤ F ∧ FiniteDimensional S.k F ∧
      S.point_set_relation P A ∧ (∀ t ∈ A, ∃ n : ℕ, n ≠ 0 ∧ n • t ∈ Γ₀) ∧ integer_polynomial_valuation_condition Φ ∧ ∃ σ ∈ F.fixingSubgroup,
        ∀ τ ∈ F.fixingSubgroup, (∀ γ ∈ Γ₀, S.arithmeticAction_1 τ γ = γ) ∧ ∀ t ∈ A, S.arithmeticAction_1 τ t ∈ A ∧
          Polynomial.aeval (S.arithmeticAction_1 σ) Φ (S.arithmeticAction_1 τ t - t) ∈ S.point_subgroup P

def intermediate_polynomial_reduction : Prop :=
  finite_geometric_torsion → number_field_valuation_hypothesis_2 → local_valuation_bound_3 → number_field_valuation_estimate → fg_subgroup_coordinates_in_finite_extension → prime_cardinality_condition → witt_subtraction_valuation_condition →
    WittLiftSubtractionCompatibility → ramification_subgroup_condition → arithmetic_place_condition → eventual_prime_scale_difference_bound → valuation_product_condition → arithmetic_action_difference_constraint

def arithmetic_valuation_property : Prop :=
  ∀ (S : SmoothHomogeneousPresentation) (K : Type) [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K] (P : S.G.FieldValuedPoint K),
    S.G.projective_addition_condition → S.projective_polynomial_condition P → ∀ Γ₀ : AddSubgroup (S.G.FieldValuedPoint S.E), Γ₀.FG →
    S.point_specialization_condition {p ∈ S.binary_witt_polynomials P | ∃ n : ℕ, n ≠ 0 ∧ n • p ∈ Γ₀} P →
    ∀ c ∈ S.binary_witt_polynomials P, ∀ c' ∈ S.binary_witt_polynomials P, c - c' ∈ S.point_subgroup P

def normalized_valuation_condition : Prop :=
  number_field_valuation_hypothesis_2 → local_valuation_bound_3 → number_field_valuation_estimate → fiber_difference_membership → prime_cardinality_condition → witt_subtraction_valuation_condition → arithmetic_action_difference_constraint →
    arithmetic_norm_condition_2 → (∀ R, R ≠ 0 → valuation_radius_bound R) → arithmetic_valuation_property

def valuation_estimate_reduction : Prop := arithmetic_valuation_property → solution_set_finite_union_of_cosets

def additive_model_transfer : Prop :=
  ∀ (k : Type) [Field k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k), Homogeneous_1 ρ →
    ∀ T : PolynomialGroupFunctor ρ, (∀ j, T.AnalyticGroupCoordinatesAtOne j) → ∀ (t : ℕ) (X : AdditiveGroupFunctorLift T t) (r' : ℕ) (ι' : Type)
      (ρ' : ι' → MvPolynomial (Fin (r' + 1)) k), Homogeneous_1 ρ' → ∀ (T' : PolynomialGroupFunctor ρ')
      (φ : ∀ (R : Type) [CommRing R] [Algebra k R], X.WittCoordinateLift R ≃+ T'.WittCoordinateLift R),
      (∀ (R S : Type) [CommRing R] [Algebra k R] [CommRing S] [Algebra k S] (f : R →ₐ[k] S) (P : X.WittCoordinateLift R),
        φ S (X.map f P) = T'.map f (φ R P)) →
      ∀ (ω : HomogeneousCoefficientSystem ρ') (G : ω.CompleteProjectiveAdditionLaws), (∀ b, ω.Λ b = ∅ ↔ T'.AnalyticGroupCoordinatesAtOne b) →
      (∀ (L : Type) [Field L] [Algebra k L], ∃ e : T'.WittCoordinateLift L ≃+ G.FieldValuedPoint L, ∀ P x, (e P).BaseChangeCompatibility x ↔ T'.BaseChangeCompatibility P x) →
      G.projective_addition_condition

end Corollaries_1.LogCotangent_1
