import P.NaturalScalarFamilyCondition_M50520
import P.MollifySupportAndFderiv_M13943
import P.ExistsBoundedConjugateCocharacter_M38281

set_option autoImplicit false
noncomputable section
namespace Ana_100.V
open MvPolynomial Filter Topology Classical DynamicalSetting_1 Ana_100.A Metric
open Function (Injective)
open Module (finrank)

def IsSymplecticLatticeComparison {ι : Type} (T : Set (ι → ℂ)) : Set (ι → ℂ) := {x | ∀ P : PadicComplexValuation ι, (∀ y ∈ T, eval y P = 0) → eval x P = 0}
def coordinate_projection_condition {ι : Type} {n : ℕ} (Z : Set (ι → ℂ)) (c : Fin n → ι) : Prop := ∀ A : PadicComplexValuation (Fin n), (∀ x ∈ Z, eval (x ∘ c) A = 0) → A = 0
def continuous_differential_condition_4 : Prop := ∀ (ι : Type) [Fintype ι] (Z : Set (ι → ℂ)), (∀ n (c : Fin n → ι), coordinate_projection_condition Z c → n ≤ dim Z) ∧ (Z.Nonempty → ∃ c : Fin (dim Z) → ι, coordinate_projection_condition Z c) ∧
  (∀ Z', Z' ⊆ IsSymplecticLatticeComparison Z → dim Z' ≤ dim Z) ∧ (∀ p : Ideal (PadicComplexValuation ι), p.IsPrime → (∀ P, P ∈ p ↔ ∀ x ∈ Z, eval x P = 0) → RelationTerm p (dim Z)) ∧
  ∀ (Ω : Type) [Field Ω] [Algebra ℂ Ω] (y : ι → Ω), (∀ P : PadicComplexValuation ι, aeval y P = 0 ↔ ∀ x ∈ Z, eval x P = 0) → ValuedFieldExtensions_6.trdeg_of_independent_coordinate_polynomials ℂ (Set.range y) = dim Z
def analytic_differentiability_condition_12 : Prop := ∀ (ι Ω : Type) [Fintype ι] [Field Ω] [Algebra ℂ Ω] (Z : Set (ι → ℂ)) (y : ι → Ω), y ≠ 0 → (∀ x ∈ Z, ∀ c : ℂ, c ≠ 0 → c • x ∈ Z) →
  (∀ e (P : PadicComplexValuation ι), P.IsHomogeneous e → (aeval y P = 0 ↔ ∀ x ∈ Z, eval x P = 0)) → ValuedFieldExtensions_6.trdeg_of_independent_coordinate_polynomials ℂ (ValuedFieldExtensions_6.exists_intermediate_field_with_indep_generators y) + 1 = dim Z
def affine_embedding_principle (P : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E], Prop) : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E], P E
def analytic_differentiability_condition_5 : Prop := affine_embedding_principle fun E _ _ _ => (affine_embedding_principle fun F _ _ _ => ∀ f : E → F, Differentiable ℂ f → AnalyticOnNhd ℂ f Set.univ) ∧ ∀ f : E → ℂ, Differentiable ℂ f →
  (f ≠ 0 → Dense {x | f x ≠ 0}) ∧ ∀ (M : AddSubgroup E) x, (∀ v ∈ M, ∀ n : ℕ, ((n : ℂ) + 1)⁻¹ • v ∈ M) → (∀ v ∈ M, f (x + v) = 0) →
    ∀ v ∈ Submodule.span ℂ (M : Set E), f (x + v) = 0
def exi_111 {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] (f : E → F) (p : E) : ℕ :=
  finrank ℂ (LinearMap.range (fderiv ℂ f p).toLinearMap)
def analytic_estimate_condition : Prop := affine_embedding_principle fun E _ _ _ => affine_embedding_principle fun F _ _ _ => ∀ f : E → F, Differentiable ℂ f → ∃ (p : E) (π : F →L[ℂ] Fin (exi_111 f p) → ℂ) (h : (Fin (exi_111 f p) → ℂ) → F),
  AnalyticAt ℂ h (π (f p)) ∧ (∀ᶠ x in 𝓝 p, f x = h (π (f x))) ∧ ((∀ᶠ x in 𝓝 p, f x = f p → x = p) → Injective (fderiv ℂ f p))
def differential_estimate_1 : Prop := affine_embedding_principle fun E _ _ _ => ∀ (ι : Type) [Fintype ι] (f : E → ι → ℂ), Differentiable ℂ f → ∀ p, exi_111 f p ≤ dim (Set.range f)
def is_dependent_over_set {X ι : Type} (f : X → ι → ℂ) (g : X → ℂ) : Prop := ∃ Q : Polynomial (PadicComplexValuation ι), (∀ x, Q.eval₂ (eval (f x)) (g x) = 0) ∧ ∃ x, Q.map (eval (f x)) ≠ 0
def analytic_lattice_property : Prop := affine_embedding_principle fun E _ _ _ => ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (f : E → ι → ℂ) (w : E → κ → ℂ), Differentiable ℂ f → Differentiable ℂ w →
  (∃ p : Ideal (PadicComplexValuation ι), p.IsPrime ∧ ∀ P, P ∈ p ↔ ∀ x, eval (f x) P = 0) ∧ ((∀ k, is_dependent_over_set f (w · k)) → dim (Set.range w) ≤ dim (Set.range f)) ∧
  dim (Set.range fun x => Sum.elim (f x) (w x)) ≤ dim (Set.range f) + Fintype.card κ ∧
  (dim (Set.range fun x => Sum.elim (f x) (w x)) ≤ dim (Set.range f) → ∀ k, is_dependent_over_set f (w · k)) ∧
  ∀ k, is_dependent_over_set f (w · k) → (∃ x, w x k ≠ 0) → ∃ P : PadicComplexValuation ι, (∃ x, eval (f x) P ≠ 0) ∧ ∀ x, w x k = 0 → eval (f x) P = 0
def intermediate_field_valuation_bound_7 : Prop := affine_embedding_principle fun E _ _ _ => ∀ (ι : Type) [Fintype ι] (p : Ideal (PadicComplexValuation ι)), RelationTerm p (finrank ℂ E) → ∃ w ∉ p, ∀ (γ : E → ι → ℂ) z, AnalyticAt ℂ γ z →
  (∀ᶠ u in 𝓝 z, γ u ∈ period_solution_locus p) → Injective (fderiv ℂ γ z) → eval (γ z) w ≠ 0 → map γ (𝓝 z) = 𝓝[period_solution_locus p] γ z

abbrev AnalyticParametrization (g : ℕ) := Module.Basis (Fin (2 * g)) ℝ (Fin g → ℂ)
abbrev NondegenerateAdjointRepresentation {g : ℕ} (b : AnalyticParametrization g) : Submodule ℤ (Fin g → ℂ) := .span ℤ (Set.range b)
section residue_approximation_of_discrete_norm
variable {g : ℕ} {τ ι : Type} [Fintype τ] [Fintype ι] (b : AnalyticParametrization g) (χ : ι → τ → ℤ) (Ψ : (Fin g → ℂ) × (τ → ℂ) → ι → ℂ)
def preserves_product_and_polynomial (l : Fin g → ℂ) (a : (Fin g → ℂ) →ᵃ[ℂ] τ → ℂ) : Prop := ∀ z u, Ψ (z + l, u + a z) = Ψ (z, u)
structure DifferentialValuationCut : Prop where
  integral_of_derivation_valuation_bounds : Differentiable ℂ Ψ
  isolate_weight_component : ∀ z u s i, Ψ (z, u + s) i = Complex.exp (∑ j, χ i j * s j) * Ψ (z, u) i
  eve_101 : ∀ l ∈ NondegenerateAdjointRepresentation b, ∃ a, preserves_product_and_polynomial Ψ l a
def has_normalized_inverse_data (x : ι → ℂ) : Prop := ∀ z (w : τ → ℝ), (∀ i, Ψ (z, 0) i ≠ 0 → ∑ j, χ i j * w j ≤ 0) → (∀ i, x i ≠ 0 → 0 ≤ ∑ j, χ i j * w j) → w = 0
end residue_approximation_of_discrete_norm
def derivation_tower_condition_1 (P : ∀ {g : ℕ} {τ ι : Type} [Fintype τ] [Fintype ι], AnalyticParametrization g → (ι → τ → ℤ) → ((Fin g → ℂ) × (τ → ℂ) → ι → ℂ) → Prop) : Prop :=
  ∀ g (τ ι : Type) [Fintype τ] [Fintype ι] (b : AnalyticParametrization g) (χ : ι → τ → ℤ) Ψ, DifferentialValuationCut b χ Ψ → P b χ Ψ
def polynomial_relation_condition_16 : Prop := ∀ g (τ ι : Type) (b : AnalyticParametrization g) (Ψ : (Fin g → ℂ) × (τ → ℂ) → ι → ℂ), (∀ l, ∃ a, preserves_product_and_polynomial Ψ (b l) a) → ∀ l ∈ NondegenerateAdjointRepresentation b, ∃ a, preserves_product_and_polynomial Ψ l a
def analytic_differential_relation_1 : Prop := derivation_tower_condition_1 fun {_ _ ι _ _} _ _ Ψ => ∀ p, ∃ R > (0 : ℝ), ∃ C : ℕ, ∀ (P : PadicComplexValuation ι) (M : ℝ), (∀ x ∈ closedBall p R, ‖eval (Ψ x) P‖ ≤ M) →
  ∀ x ∈ ball p (3 * R), ‖eval (Ψ x) P‖ ≤ 2 ^ (C * P.totalDegree) * M
def analytic_differential_condition_101 : Prop := derivation_tower_condition_1 fun _ _ Ψ => ∃ p, dim (Set.range Ψ) ≤ exi_111 Ψ p
def analytic_differentiability_condition_32 : Prop := continuous_differential_condition_4 → analytic_differentiability_condition_5 → analytic_estimate_condition → analytic_differential_relation_1 → analytic_differential_condition_101
def analytic_derivative_compatibility_1 : Prop := derivation_tower_condition_1 fun {_ τ _ _ _} b χ Ψ => ∀ p₀, Injective (fderiv ℂ Ψ p₀) → ∃ (J : _ → Unit → ℂ) (m : Unit → τ → ℤ),
  DifferentialValuationCut b (Sum.elim χ m) (fun p => Sum.elim (Ψ p) (J p)) ∧ J p₀ () ≠ 0 ∧ ∀ p, J p () ≠ 0 → Injective (fderiv ℂ Ψ p)
def minor_vanishing_differential_condition : Prop := derivation_tower_condition_1 fun b χ Ψ => ∀ x, has_normalized_inverse_data χ Ψ x → (x ∈ closure (Set.range Ψ) → x ∈ Set.range Ψ) ∧ ∃ K, IsCompact K ∧ ∀ᶠ x' in 𝓝 x, ∀ z u, Ψ (z, u) = x' →
  ∃ l ∈ NondegenerateAdjointRepresentation b, ∃ a, preserves_product_and_polynomial Ψ l a ∧ (z + l, u + a z) ∈ K
def analytic_continuation_condition_3 : Prop := derivation_tower_condition_1 fun {g τ _ _ _} _ χ Ψ => dim (Set.range Ψ) = g + Fintype.card τ → (∃ x ∈ IsSymplecticLatticeComparison (Set.range Ψ), has_normalized_inverse_data χ Ψ x) → IsSymplecticLatticeComparison (Set.range Ψ) ⊆ closure (Set.range Ψ)
def analytic_derivative_condition_18 : Prop := continuous_differential_condition_4 → analytic_differentiability_condition_5 → analytic_lattice_property → intermediate_field_valuation_bound_7 → analytic_differential_condition_101 → analytic_derivative_compatibility_1 → minor_vanishing_differential_condition → Z.cocharacter_continuation_condition → analytic_continuation_condition_3
def exists_nsmul_of_injective_preserver : Prop := ∀ g (b : AnalyticParametrization g) (ψ : (Fin g → ℂ) →ₗ[ℝ] Fin g → ℂ), Injective ψ → (∀ l ∈ NondegenerateAdjointRepresentation b, ψ l ∈ NondegenerateAdjointRepresentation b) → ∃ N : ℕ, 0 < N ∧ ∀ z, ψ z ∈ NondegenerateAdjointRepresentation b → N • z ∈ NondegenerateAdjointRepresentation b
def minor_analytic_derivative_condition : Prop := ∀ t (L : Submodule ℂ (Fin t → ℂ)), ∃ (r N : ℕ) (n m : Fin r → Fin t → ℤ), 0 < N ∧ (∀ k k', ∑ j, n k j * m k' j = if k = k' then (N : ℤ) else 0) ∧
  (∀ k, ∀ s ∈ L, ∑ j, n k j * s j = 0) ∧ ∀ s : Fin t → ℂ, (∀ k, ∑ j, n k j * s j = 0) → ∀ n' : Fin t → ℤ, (∀ s' ∈ L, ∑ j, n' j * s' j = 0) → ∑ j, n' j * s j = 0
def minor_analytic_derivative_condition_1 : Prop := ∀ t (ι : Type) [Fintype ι] (χ : ι → Fin t → ℤ) (x : ι → ℂ) (L : Submodule ℂ (Fin t → ℂ)) (s : Fin t → ℂ),
  (∀ n : Fin t → ℤ, (∀ s' ∈ L, ∑ j, n j * s' j = 0) → ∑ j, n j * s j = 0) → let e := fun (s : Fin t → ℂ) i => Complex.exp (∑ j, χ i j * s j) * x i; e s ∈ IsSymplecticLatticeComparison (e '' L)

def analytic_period_property : Prop := ∀ (ι : Type) [Fintype ι] d (F : ι → PadicComplexValuation ι), 0 < d → (∀ i, (F i).IsHomogeneous d) → (∀ x, ev F x = 0 → x = 0) →
  (bind₁ F : PadicComplexValuation ι →ₐ[ℂ] PadicComplexValuation ι).toRingHom.IsIntegral ∧ ∀ x ≠ 0, ∀ᶠ x' in 𝓝 x, (∃ c : ℂ, ev F x' = c • ev F x) → ∃ c : ℂ, x' = c • x
def bounded_hypersurface_condition_2 : Prop := ∀ (ι κ : Type) [Fintype κ] (w : ι → κ) (Q : Ideal (PadicComplexValuation ι)), Q.IsPrime → ∃ Q' : Ideal (PadicComplexValuation ι), Q'.IsPrime ∧
  ∀ P, P ∈ Q' ↔ ∀ c : κ → ℂ, (∀ k, c k ≠ 0) → bind₁ (fun i => C (c (w i)) * X i) P ∈ Q
def PairedRepresentationBounds {R : Type} [CommRing R] (φ : R →+* R) : Prop := ∀ P Q : Ideal R, P.IsPrime → Q.IsPrime → Q ≤ P.comap φ → ∃ P' ≤ P, P'.IsPrime ∧ P'.comap φ = Q
def matrix_descent_1 : Prop := ∀ (R : Type) [CommRing R] [IsDomain R] [Algebra ℂ R] [Algebra.FiniteType ℂ R] (φ : R →ₐ[ℂ] R), φ.toRingHom.IsIntegral →
  ∃ (R' : Type) (_ : CommRing R') (_ : Algebra ℂ R') (i : R →ₐ[ℂ] R') (φ' : R' →+* R'), Algebra.FiniteType ℂ R' ∧ Injective i ∧ i.toRingHom.IsIntegral ∧
    (∀ x, φ' (i x) = i (φ x)) ∧ PairedRepresentationBounds φ'
def subset_polynomial {X : Type} (f : X → X) (x : X) : Prop := ∃ a b, a < b ∧ f^[b] x = f^[a] x
def polynomial_pair_relation : Prop := ∀ (A R : Type) [CommRing A] [CommRing R] [IsNoetherianRing R] (j : A →+* R) (ψ : A →+* A) (φ : R →+* R) (m : Ideal A) (P : Ideal R),
  ψ.IsIntegral → (∀ x, φ (j x) = j (ψ x)) → PairedRepresentationBounds φ → m.IsMaximal → subset_polynomial (Ideal.comap ψ) m → P ∈ (m.map j).minimalPrimes → subset_polynomial (Ideal.comap φ) P
def minor_analytic_regularity_condition : Prop := ∀ (κ R : Type) [Fintype κ] [CommRing R] [IsDomain R] [Algebra ℂ R] [Algebra.FiniteType ℂ R] (φ : R →ₐ[ℂ] R) (j : PadicComplexValuation κ →ₐ[ℂ] R) (θ : κ → PadicComplexValuation κ)
  (Q : Ideal R), φ.toRingHom.IsIntegral → (bind₁ θ : PadicComplexValuation κ →ₐ[ℂ] PadicComplexValuation κ).toRingHom.IsIntegral → (∀ x, φ (j x) = j (bind₁ θ x)) → Q ∈ ((Q.comap j).map j).minimalPrimes →
  (∃ᶠ s in gen (Q.comap j), subset_polynomial (ev θ) s) → ∀ a ∉ Q, ∃ P : Ideal R, P.IsPrime ∧ Q ≤ P ∧ a ∉ P ∧ subset_polynomial (Ideal.comap φ) P
def analytic_extension_condition_43 : Prop := intermediate_field_continuity → local_conjugate_weight_compatibility → matrix_descent_1 → polynomial_pair_relation → minor_analytic_regularity_condition
def minor_analytic_differentiability_condition : Prop := ∀ (ι : Type) [Fintype ι] d (F : ι → PadicComplexValuation ι) (p : Ideal (PadicComplexValuation ι)), 2 ≤ d → (∀ i, (F i).IsHomogeneous d) → (∀ x, ev F x = 0 → x = 0) → p.IsPrime →
  (∀ x ∈ period_solution_locus p, ∀ c : ℂ, c • x ∈ period_solution_locus p) → p.comap (bind₁ F) = p → ∃ᶠ x in gen p, ∃ π > 0, ∃ c : ℂ, (ev F)^[π] x = c • x
def analytic_derivative_estimate : Prop := ∀ N d (f : ProjectiveEndomorphismData ℂ N d) (p : Ideal (PadicComplexValuation (Fin (N + 1)))), 2 ≤ d → p.IsPrime → subset_polynomial (Ideal.comap (bind₁ f.F)) p → ∀ A ∉ p,
  ∃ x ∈ f.card_le_degree_pow, eval x A ≠ 0 ∧ x ∈ IsSymplecticLatticeComparison {y | ∃ c : ℂ, c ≠ 0 ∧ c • y ∈ period_solution_locus p}
def analytic_differential_bound_7 : Prop := intermediate_field_continuity → local_conjugate_weight_compatibility → bounded_hypersurface_condition_2 → minor_analytic_differentiability_condition → analytic_derivative_estimate
def minor_analytic_differential_bound : Prop := ∀ N M (Γ Z : Set (Fin (N + 1) ⊕ Fin (M + 1) → ℂ)) S, irreducible_bicone_condition Γ → ProperIntegralVariety S → Maximal (fun Z' => irreducible_bicone_condition Z' ∧ Z' ⊆ Γ ∧ ∀ p ∈ Z', p ∘ Sum.inr ∈ S) Z →
  ∀ Q : Ideal (PadicComplexValuation _), Q.IsPrime → (∀ P, (∀ x ∈ Γ, eval x P = 0) → P ∈ Q) → (∀ P, (∀ x ∈ S, eval x P = 0) → rename Sum.inr P ∈ Q) → (∀ P ∈ Q, ∀ x ∈ Z, eval x P = 0) →
    ∀ P, (∀ x ∈ Z, eval x P = 0) → P ∈ Q
def number_field_polynomial_condition_47 : Prop := ∀ N d (f : ProjectiveEndomorphismData ℂ N d) Y, 2 ≤ d → ProperIntegralVariety Y → (point_set_relation f.card_le_degree_pow Y → point_set_relation {x | subset_polynomial f.cont_diff_at_complex_linear_apply x} Y) ∧
  ∀ n, point_set_relation f.card_le_degree_pow (IsSymplecticLatticeComparison (f.cont_diff_at_complex_linear_apply^[n] '' Y)) → point_set_relation f.card_le_degree_pow Y
def analytic_differentiability_hypothesis_2 : Prop := ∀ (R : Type) [CommRing R] [IsNoetherianRing R] [Algebra ℂ R] (L : Submodule ℂ R) n (G : Fin n → R), ∃ h : Fin n → R, (∀ i, h i ∈ L) ∧
  ∀ P : Ideal R, P.IsPrime → (∀ i, G i + h i ∈ P) → (∃ x ∈ L, x ∉ P) → n ≤ P.height
def analytic_regularity_condition : Prop := analytic_differentiability_hypothesis_2 → continuous_field_extension_condition_4
end Ana_100.V
