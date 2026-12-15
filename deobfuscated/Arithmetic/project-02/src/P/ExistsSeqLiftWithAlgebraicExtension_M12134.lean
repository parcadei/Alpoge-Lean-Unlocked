import P.ModelLiftingPrinciples_M75986
import P.CMFieldProperties_M78056

noncomputable section
namespace w_arith.SmoothCurve_1
open PolynomialLinearAlgebra_1 Module IntermediateField Filter Polynomial TensorProduct KaehlerDifferential
open scoped LaurentSeries

section
variable (R : Type) {K : Type} [CommRing R] [Field K] [Algebra R K]

abbrev Over (W : ValuationSubring K) : Prop := ∀ c : R, algebraMap R K c ∈ W

def exists_seq_lift_with_algebraic_extension (t : K) : Subalgebra R K := (integralClosure (Algebra.adjoin R {t}) K).restrictScalars R

end

section
variable {k K : Type} [Field k] [Field K] [Algebra k K]

structure AffineDedekindModel (A : Subalgebra k K) : Prop where
  finiteType : Algebra.FiniteType k A
  is_dedekind_domain : IsDedekindDomain A
  fraction : IsFractionRing A K

def field_coordinate_relations (A B : Subalgebra k K) : Prop := AffineDedekindModel A ∧ AffineDedekindModel B ∧
  ∀ W : ValuationSubring K, Over k W → (A : Set K) ⊆ W ∨ (B : Set K) ⊆ W

abbrev Quot (M N : Submodule k K) : Type := M ⧸ N.submoduleOf M

abbrev H (A B : Subalgebra k K) : Type := Quot (A ⊔ B).toSubmodule (A.toSubmodule ⊔ B.toSubmodule)

variable (k)

def exists_ball_differentiable_scaled_chart (Q : ValuationSubring K) (τ : K) : Submodule k K := Submodule.span k {f | Q.valuation f ≤ Q.valuation τ}

def finrank_quotient_eq_index (Q : ValuationSubring K) (τ : K) : ℕ := finrank k (Quot (exists_ball_differentiable_scaled_chart k Q 1) (exists_ball_differentiable_scaled_chart k Q τ))

def local_derivation_condition_1 (τ : ValuationSubring K → K) (S : Finset (ValuationSubring K)) : Prop := (∀ Q ∈ S, Over k Q) ∧
  ∀ Q, Over k Q → τ Q ≠ 0 ∧ τ Q ∈ Q ∧ (Q.valuation (τ Q) < 1 ↔ Q ∈ S)

def exists_tangent_submodule (τ : ValuationSubring K → K) (m : ℕ) : Submodule k K :=
  Submodule.span k {y | ∀ Q, Over k Q → τ Q ^ m * y ∈ Q}

def valuation_tuple_condition (t : K) : Prop := Transcendental k t ∧ Algebra.IsSeparable k⟮t⟯ K

def derivation_coordinate_condition (t s : K) : Prop := ∀ f ∈ exists_seq_lift_with_algebraic_extension k t, (Algebra.trace k⟮t⟯ K (s * f) : K) ∈ Algebra.adjoin k {t}

end

def derivation_family_principle (P : ∀ (k K : Type) [Field k] [Field K] [Algebra k K], Prop) : Prop :=
  ∀ (k K : Type) [Field k] [PerfectField k] [Field K] [Algebra k K], sharp_mordell_conjecture k K → P k K

def torus_action_condition : Prop := derivation_family_principle fun k K _ _ _ => (∀ φ : K, Transcendental k φ → FiniteDimensional k⟮φ⟯ K) ∧
  (∃ t : K, valuation_tuple_condition k t) ∧ ∀ t : K, valuation_tuple_condition k t → Function.Bijective fun s : K => s • D k K t

def dedekind_global_condition_1 : Prop := ∀ (K : Type) [Field K] (A : Subring K), IsDedekindDomain A → IsFractionRing A K →
  (∀ C, A ≤ C → ∀ f, (∀ W : ValuationSubring K, (C : Set K) ⊆ W → f ∈ W) → f ∈ C) ∧
  (∀ f, {W : ValuationSubring K | (A : Set K) ⊆ W ∧ f ∉ W}.Finite) ∧ ∀ W : ValuationSubring K, (A : Set K) ⊆ W →
    (∀ f ∈ W, ∃ s ∈ A, W.valuation s = 1 ∧ s * f ∈ A) ∧ (W ≠ ⊤ → IsDiscreteValuationRing W ∧ IsCoatom W)

def ParameterFamilyControl : Prop := ∀ (K : Type) [Field K] (A : Subring K), IsDedekindDomain A → IsFractionRing A K →
  ∀ (S : Finset (ValuationSubring K)) (a : ValuationSubring K → K) (c : K), (∀ P ∈ S, (A : Set K) ⊆ P) →
    ∃ f, (∀ P ∈ S, c * (f - a P) ∈ P) ∧ ∀ P ∉ S, (A : Set K) ⊆ P → f ∈ P

def dedekind_local_condition_1 : Prop := derivation_family_principle fun k K _ _ _ => ∀ t : K, Transcendental k t → field_coordinate_relations (exists_seq_lift_with_algebraic_extension k t) (exists_seq_lift_with_algebraic_extension k t⁻¹) ∧
  (∀ W : ValuationSubring K, Over k W → ((exists_seq_lift_with_algebraic_extension k t : Set K) ⊆ W ↔ t ∈ W)) ∧
  (∀ f, f ∈ exists_seq_lift_with_algebraic_extension k t ⊔ exists_seq_lift_with_algebraic_extension k t⁻¹ ↔ ∃ n : ℕ, t ^ n * f ∈ exists_seq_lift_with_algebraic_extension k t) ∧
  (∀ m f, f ∈ bounded_degree_values k t m ↔ ∀ W : ValuationSubring K, Over k W → W.valuation f ≤ max 1 (W.valuation t) ^ m) ∧
  finrank k (Quot (exists_seq_lift_with_algebraic_extension k t).toSubmodule ((exists_seq_lift_with_algebraic_extension k t).toSubmodule.map (LinearMap.mulLeft k t))) = finrank k⟮t⟯ K

def MarkedSubalgebraFamily : Prop := derivation_family_principle fun k K _ _ _ => (∀ f : K, {W : ValuationSubring K | Over k W ∧ f ∉ W}.Finite) ∧
  (∀ f : K, (∀ W : ValuationSubring K, Over k W → f ∈ W) ↔ IsAlgebraic k f) ∧
  FiniteDimensional k (algebraicClosure k K) ∧ ∀ W : ValuationSubring K, Over k W →
    (W ≠ ⊤ → IsDiscreteValuationRing W ∧ IsCoatom W) ∧ ∀ τ : K, (∀ f, f ∈ exists_ball_differentiable_scaled_chart k W τ ↔ W.valuation f ≤ W.valuation τ) ∧
      (τ ≠ 0 → FiniteDimensional k (Quot (exists_ball_differentiable_scaled_chart k W 1) (exists_ball_differentiable_scaled_chart k W τ)))

def independent_embedding_ranges : Prop := derivation_family_principle fun k K _ _ _ => ∀ A B A' B' : Subalgebra k K, field_coordinate_relations A B → field_coordinate_relations A' B' →
  Nonempty (H A B ≃ₗ[k] H A' B')

def is_compatible_complex_structure : Prop := derivation_family_principle fun k K _ _ _ => IsFunctionField_1 k K → ∀ t : K, Transcendental k t →
  FiniteDimensional k (H (exists_seq_lift_with_algebraic_extension k t) (exists_seq_lift_with_algebraic_extension k t⁻¹)) ∧ ∀ᶠ m in atTop,
    finrank k (bounded_degree_values k t m) + finrank k (H (exists_seq_lift_with_algebraic_extension k t) (exists_seq_lift_with_algebraic_extension k t⁻¹)) = m * finrank k⟮t⟯ K + 1

def GradedCoefficientSystem : Prop := derivation_family_principle fun k K _ _ _ => ∀ (t : K) (N : Submodule k K), valuation_tuple_condition k t →
  (∀ s, s ∈ N ↔ derivation_coordinate_condition k t s ∧ derivation_coordinate_condition k t⁻¹ (t ^ 2 * s)) → Nonempty (N ≃ₗ[k] Dual k (H (exists_seq_lift_with_algebraic_extension k t) (exists_seq_lift_with_algebraic_extension k t⁻¹)))

def valuation_extension_bound : Prop := derivation_family_principle fun k K _ _ _ => ∀ (t : K) (W : ValuationSubring K), valuation_tuple_condition k t → Over k W →
  t ∈ W → ∃ x ∈ exists_seq_lift_with_algebraic_extension k t, ∃ u ∈ Algebra.adjoin k {t, x}, W.valuation u = 1 ∧
    ∀ b ∈ exists_seq_lift_with_algebraic_extension k t, u * b ∈ Algebra.adjoin k {t, x}

def integral_extension_condition : Prop := derivation_family_principle fun k K _ _ _ => ∀ (t x : K) (W : ValuationSubring K) (f : k[X][X]), valuation_tuple_condition k t →
  Over k W → t ∈ W → x ∈ W → f.Monic → f.natDegree = finrank k⟮t⟯ K → aevalAeval t x f = 0 →
  (∀ y ∈ W, ∃ u ∈ Algebra.adjoin k {t, x}, W.valuation u = 1 ∧ u * y ∈ Algebra.adjoin k {t, x}) →
    ∀ s : K, s • D k K t ∈ formsOn_1 k (W : Set K) ↔ s * aevalAeval t x (derivative f) ∈ W

def dedekind_extension_property : Prop := derivation_family_principle fun k K _ _ _ => ∀ t s : K, valuation_tuple_condition k t →
  (derivation_coordinate_condition k t s ↔ ∀ W : ValuationSubring K, Over k W → t ∈ W → s • D k K t ∈ formsOn_1 k (W : Set K))

def dedekind_field_condition_7 : Prop := ∀ (k K : Type) [Field k] [PerfectField k] [Field K] [Algebra k K],
  (∀ g, rational_bivariate_degree_condition k K g ↔ IsFunctionField_1 k K ∧ finrank k (joint_arithmetic_bounds k K) = g) ∧ (IsFunctionField_1 k K →
    FiniteDimensional k (joint_arithmetic_bounds k K) ∧ ∀ A B : Subalgebra k K, field_coordinate_relations A B →
      FiniteDimensional k (H A B) ∧ finrank k (H A B) = finrank k (joint_arithmetic_bounds k K))

def dedekind_height_condition_5 : Prop := derivation_family_principle fun k K _ _ _ => ∀ A : Subalgebra k K, AffineDedekindModel A → Algebra.Smooth k A ∧
  RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension 1) (algebraMap k A)

def GeometricReductionHypotheses : Prop := derivation_family_principle fun k K _ _ _ => IsFunctionField_1 k K →
  ∀ (Ω : Type) [Field Ω] [Algebra k Ω], IsDomain (Ω ⊗[k] K)

def field_tower_property_1 (P : ∀ (k K k' K' : Type) [Field k] [Field K] [Field k'] [Field K'] [Algebra k K] [Algebra k k']
    [Algebra K K'] [Algebra k' K'] [Algebra k K'] [IsScalarTower k K K'] [IsScalarTower k k' K'], Prop) : Prop :=
  ∀ (k K k' K' : Type) [Field k] [PerfectField k] [Field K] [Field k'] [Field K'] [Algebra k K] [Algebra k k']
    [Algebra K K'] [Algebra k' K'] [Algebra k K'] [IsScalarTower k K K'] [IsScalarTower k k' K'],
    IsFunctionField_1 k K → Algebra.IsAlgebraic k k' → adjoin k' (Set.range (algebraMap K K')) = ⊤ → P k K k' K'

def function_field_base_change_degree : Prop := field_tower_property_1 fun k K k' K' _ _ _ _ _ _ _ _ _ _ _ => Algebra.IsPushout k K k' K' ∧
  IsFunctionField_1 k' K' ∧ ∀ φ : K, Transcendental k φ →
    Transcendental k' (algebraMap K K' φ) ∧ finrank k'⟮algebraMap K K' φ⟯ K' = finrank k⟮φ⟯ K

def dedekind_base_change_condition : Prop := field_tower_property_1 fun k K k' K' _ _ _ _ _ _ _ _ _ _ _ => ∀ g, rational_bivariate_degree_condition k K g → rational_bivariate_degree_condition k' K' g

def adjoin_base_change_eq_top : Prop := ∀ (k K k' : Type) [Field k] [Field K] [Field k'] [Algebra k K] [Algebra k k'],
  ∃ (K' : Type) (_ : Field K') (_ : Algebra K K') (_ : Algebra k' K') (_ : Algebra k K') (_ : IsScalarTower k K K')
    (_ : IsScalarTower k k' K'), adjoin k' (Set.range (algebraMap K K')) = ⊤

def place_element_condition : Prop := derivation_family_principle fun k K _ _ _ => IsFunctionField_1 k K → ∀ Q : ValuationSubring K, Over k Q → Q ≠ ⊤ →
  ∃ y ∉ Q, ∀ Q' ≠ Q, Over k Q' → y ∈ Q'

def counting_profile_condition : Prop := derivation_family_principle fun k K _ _ _ => ∃ c : ℕ, ∀ (τ : ValuationSubring K → K) S (m : ℕ), local_derivation_condition_1 k τ S →
  FiniteDimensional k (exists_tangent_submodule k τ m) ∧ finrank k (exists_tangent_submodule k τ m) ≤ c + m * ∑ Q ∈ S, finrank_quotient_eq_index k Q (τ Q)

def exists_transcendental_with_degree_bound : Prop := derivation_family_principle fun k K _ _ _ => IsFunctionField_1 k K → ∀ (τ : ValuationSubring K → K) S,
  local_derivation_condition_1 k τ S → S.Nonempty → ∃ (e : ℕ) (y : K), 0 < e ∧ Transcendental k y ∧
    finrank k⟮y⟯ K ≤ e * ∑ Q ∈ S, finrank_quotient_eq_index k Q (τ Q) ∧ ∀ m, bounded_degree_values k y m = exists_tangent_submodule k τ (e * m)

def power_and_bounded_value_degree_bounds : Prop := derivation_family_principle fun k K _ _ _ => ∀ (ψ : K) (m : ℕ), Transcendental k ψ →
  FiniteDimensional k (bounded_degree_values k ψ m) ∧ (0 < m → finrank k⟮ψ ^ m⟯ K = m * finrank k⟮ψ⟯ K) ∧
    ∀ φ ∈ bounded_degree_values k ψ m, Transcendental k φ → finrank k⟮φ⟯ K ≤ m * finrank k⟮ψ⟯ K

def valuation_rings_and_laurent_series_embeddings : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K], (∀ P ∈ exists_finsupp_finite_place_exponents k K,
  IsDiscreteValuationRing P → ∃ j : K →ₐ[k] k⸨X⸩, (∃ t, (j t).order = 1) ∧ ∀ f, 0 ≤ (j f).order ↔ f ∈ P) ∧
    ∀ j : K →ₐ[k] k⸨X⸩, ∃ P ∈ exists_finsupp_finite_place_exponents k K, ∀ f, 0 ≤ (j f).order ↔ f ∈ P

def DegreeLe_1 : Prop := ∀ (k K κ L : Type) [Field k] [Field K] [Algebra k K] [Field κ] [Field L] [Algebra κ L]
  (V : ValuationSubring K) (ρ : V →+* L) (φ : V), Function.Surjective ρ →
  ρ '' {f | f.1 ∈ (algebraMap k K).range} ⊆ (algebraMap κ L).range → Transcendental κ (ρ φ) → Transcendental k φ.1 ∧
    (FiniteDimensional k⟮φ.1⟯ K → FiniteDimensional κ⟮ρ φ⟯ L ∧ finrank κ⟮ρ φ⟯ L ≤ finrank k⟮φ.1⟯ K)

def matrix_family_continuity_condition : Prop := ∀ (k K K' : Type) [Field k] [Field K] [Field K'] [Algebra k K] [Algebra k K'] (e : K ≃ₐ[k] K')
  (g : ℕ), (rational_bivariate_degree_condition k K' g → rational_bivariate_degree_condition k K g) ∧
    (∀ w : AbsoluteValue k ℝ, residue_specialization_preserving_finrank K' g w → residue_specialization_preserving_finrank K g w) ∧
    ∀ j : K' →ₐ[k] k⸨X⸩, regular_away_from_pole_algebra (j.comp (e : K →ₐ[k] K')) = regular_away_from_pole_algebra j

def adjoin_degree_preservation : Prop := ∀ (F K k L : Type) [Field F] [NumberField F] [Field K] [Field k] [Field L] [Algebra F K]
  [Algebra F k] [Algebra K L] [Algebra k L] [Algebra F L] [IsScalarTower F K L] [IsScalarTower F k L] [IsAlgClosure F k]
  (g : ℕ) (w : NumberField.FinitePlace F), adjoin k (Set.range (algebraMap K L)) = ⊤ → rational_bivariate_degree_condition F K g →
  residue_specialization_preserving_finrank K g w.1 → ∃ (analytic_growth_bound_of_local_estimates ArithmeticCompatibility : Type) (_ : Field analytic_growth_bound_of_local_estimates) (_ : Field ArithmeticCompatibility) (_ : Algebra analytic_growth_bound_of_local_estimates ArithmeticCompatibility) (_ : IsAlgClosed analytic_growth_bound_of_local_estimates)
    (W : ValuationSubring L) (ρ : W →+* ArithmeticCompatibility) (τ : W.comap (algebraMap k L) →+* analytic_growth_bound_of_local_estimates) (x : W), Function.Surjective ρ ∧
    Function.Surjective τ ∧ (∀ a : W.comap (algebraMap k L), ρ ⟨algebraMap k L a, a.2⟩ = algebraMap analytic_growth_bound_of_local_estimates ArithmeticCompatibility (τ a)) ∧
    (∀ a, algebraMap F L a ∈ W ↔ w a ≤ 1) ∧ rational_bivariate_degree_condition analytic_growth_bound_of_local_estimates ArithmeticCompatibility g ∧ x.1 ∈ (algebraMap K L).range ∧
    Transcendental analytic_growth_bound_of_local_estimates (ρ x) ∧ finrank analytic_growth_bound_of_local_estimates⟮ρ x⟯ ArithmeticCompatibility = finrank k⟮x.1⟯ L ∧
    adjoin analytic_growth_bound_of_local_estimates (ρ '' {f | f.1 ∈ (algebraMap K L).range}) = ⊤

end w_arith.SmoothCurve_1
