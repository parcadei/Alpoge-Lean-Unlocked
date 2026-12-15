import P.InvariantSiegelFamily_M33622
import P.ExistsCompatibleLevelOperators_M83538

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.RankedValueSpace
open Matrix MvPowerSeries

variable {D : IsHypersurfacePresentation} {𝒞 : D.LevelIndexedCoordinateFamily} {p : ℕ} [Fact p.Prime] {e : RationalMatrixAlgebraConditions D 𝒞 p}
section
variable {L : ℕ} (a a' : integral_matrix_polynomial_bound.AnalyticLocalSection e.w 𝒞 e.s L) {A : Type} [CommRing A]
def matrix_endomorphism_condition (φ : A →+* A) (G : transform_compatible e.s.N A) (x : a.R →+* A) (k : transform_compatible e.s.N A) : Prop :=
  ∃ φ₀, integral_matrix_polynomial_bound.Lift a φ₀ ∧ Inv_100 p e.H e.μ ⊤ (e.exi_103 a φ₀) φ G x k
def matrix_lift_condition (I : Ideal A) (x x' : a.R →+* A) (Y : transform_compatible e.s.N A) : Prop := ∀ φ₀, SelfAdjointLieProjection e.H (e.exi_103 a φ₀) I x x' Y
def DifferentialWeierstrassCoordinates (P : WittCoordinateLift e) (x : a.R →+* e.W) (h : transform_compatible e.s.N e.K) (k : transform_compatible e.s.N e.W) : Prop :=
  ∃ E₀, a.power_series_evaluation_condition (e.ι.comp x) P.y E₀ ∧ P.E = e.C (h * k.map e.W.subtype) * E₀
def ValuationPreservingRealization (N : ℕ) (κ : transform_compatible D.n (EventuallyRingHom p)) (j : e.W →+* A) (x : a.R →+* A) (x'' : a'.R →+* A) (Γ : transform_compatible e.s.N A) : Prop :=
  ∃ x' Y, matrix_lift_condition a' (Ideal.span {(p : A)}) x'' x' Y ∧ subspace_weight e N a a' κ j x x' (Y * Γ)
variable (r : BoundedProductRing e.toLoc)
def witt_matrix_compatibility (P : WittCoordinateLift e) (h : transform_compatible e.s.N e.K) (G : transform_compatible e.s.N (BasePointFreeForms 1 e.W)) (f : a.R →+* BasePointFreeForms 1 e.W) (k : transform_compatible e.s.N (BasePointFreeForms 1 e.W)) : Prop :=
  matrix_endomorphism_condition a r.φ₁ G f k ∧ DifferentialWeierstrassCoordinates a P (constantCoeff.comp f) h (k.map constantCoeff)
def power_series_matrix_condition (N : ℕ) (κ : transform_compatible D.n (EventuallyRingHom p)) (f : a.R →+* BasePointFreeForms 1 e.W) (f' : a'.R →+* BasePointFreeForms 1 e.W) (Γ : transform_compatible e.s.N (BasePointFreeForms 1 e.W)) : Prop :=
  ValuationPreservingRealization a a' N κ (r.ι.comp C) (r.ι.comp f) (r.ι.comp f') (Γ.map r.ι)
end
structure period_map_absolute_value_bound (r : BoundedProductRing e.toLoc) (N : ℕ) where
  b : transform_compatible e.s.N e.K
  h : transform_compatible e.s.N e.K
  h' : transform_compatible e.s.N e.K
  G : transform_compatible e.s.N (BasePointFreeForms 1 e.W)
  G' : transform_compatible e.s.N (BasePointFreeForms 1 e.W)
  Γ : transform_compatible e.s.N (BasePointFreeForms 1 e.W)
  ok : lifted_matrix_congruence e.toLoc r ⊤ N b h h' G G' Γ
def DifferentialGeneratingSystem (P : WittCoordinateLift e) (h b : transform_compatible e.s.N e.K) : Prop := ∃ k ∈ growth_subalgebra.G e.H ⊤ e.W.toSubring, RingBifiltration e.H e.μ k ∧ CompatibleLevelCorrespondences P (h * k) b
variable {r : BoundedProductRing e.toLoc} {N : ℕ} (𝔞 : period_map_absolute_value_bound r N)
def period_map_absolute_value_bound.SiegelGeneratorStep {L : ℕ} (a a' : integral_matrix_polynomial_bound.AnalyticLocalSection e.w 𝒞 e.s L) (x : a.R →+* e.W) (x' : a'.R →+* e.W) (P Q : WittCoordinateLift e) : Prop :=
  a ∈ e.𝒜 L ∧ a' ∈ e.𝒜 L ∧ P.a ∈ exists_subgroup_matrix_decomposition D p 3 ∧ Q.a ∈ exists_subgroup_matrix_decomposition D p 3 ∧ ∃ f k f' k', constantCoeff.comp f = x ∧ constantCoeff.comp f' = x' ∧
    witt_matrix_compatibility a r P 𝔞.h 𝔞.G f k ∧ witt_matrix_compatibility a' r Q (e.twisted_mul_iterate 𝔞.b N 𝔞.h') (𝔞.G'.map (r.φ₁ ^ N : _ →+* _)) f' k' ∧
    power_series_matrix_condition a a' r N (Q.a * P.a⁻¹) f f' (k'⁻¹ * coordinate_bounds_double_dim r.φ₁ 𝔞.G 𝔞.Γ N * k)
def period_map_absolute_value_bound.EtaleSolution (M : ℕ) (P Q : WittCoordinateLift e) : Prop := ∃ P' Q' a a' x x', Eq P P' ∧ Eq Q Q' ∧ 𝔞.SiegelGeneratorStep (L := 3 * M ^ 2) a a' x x' P' Q'
def period_map_absolute_value_bound.RationalBoxApproximation (P Q : WittCoordinateLift e) : Prop := DifferentialGeneratingSystem P 𝔞.h 𝔞.b ∧ DifferentialGeneratingSystem Q (e.twisted_mul_iterate 𝔞.b N 𝔞.h') 𝔞.b ∧ ∀ M : ℕ, M.Coprime p → 𝔞.EtaleSolution M P Q
variable (r) in
def witt_lift_comparison (N : ℕ) (P : WittCoordinateLift e) (h' : transform_compatible e.s.N e.K) (Q : WittCoordinateLift e) : Prop := ∃ (𝔞 : period_map_absolute_value_bound r N) (P₁ Q₁ : WittCoordinateLift e), rational_matrix_point_condition P P₁ ∧ rational_matrix_point_condition Q₁ Q ∧
  (∃ h, CompatibleLevelCorrespondences Q h 𝔞.b) ∧ e.transform_relation h' 𝔞.h' ∧ 𝔞.RationalBoxApproximation P₁ Q₁
def local_product_bound_condition (Q : ∀ {D : IsHypersurfacePresentation} {𝒞 : D.LevelIndexedCoordinateFamily} {p : ℕ} [Fact p.Prime] (e : RationalMatrixAlgebraConditions D 𝒞 p), BoundedProductRing e.toLoc → ℕ → Prop) : Prop :=
  uniform_matrix_algebra_condition fun e c => ∀ r, Q e r c

def subspace_weight_descent : Prop := uniform_matrix_algebra_condition fun e _ => universal_derivation_condition e fun {M} a O _ j φ => ∀ N, ∀ a' ∈ e.𝒜 M, ∀ c ∈ e.𝒜 M, ∀ η g κ x G (x' : c.R →+* O) Γ,
  integral_matrix_polynomial_bound.Over c a' η g 1 → transform_compatible_at e a φ x G → IsUnit (exists_open_root_multiplicity_bound e.H e.μ G) → IntegralFieldRealization e c j x' →
  subspace_weight e N a a' κ j x (x'.comp η) (g.1.map x' * Γ) → subspace_weight e N a c κ j x x' Γ
def subspace_weight_under_matrix_action : Prop := uniform_matrix_algebra_condition fun {D _ p _} e _ => ∀ L N, ∀ a ∈ e.𝒜 L, ∀ a' ∈ e.𝒜 L, ∀ κ (A : Type) [CommRing A] (j : e.W →+* A) x x' Γ,
  (∀ (B : Type) [CommRing B] (β : A →+* B), (matrix_point_compatibility e N a a' κ j x x' Γ → matrix_point_compatibility e N a a' κ (β.comp j) (β.comp x) (β.comp x') (Γ.map β)) ∧
    (Function.Injective β → matrix_point_compatibility e N a a' κ (β.comp j) (β.comp x) (β.comp x') (Γ.map β) → matrix_point_compatibility e N a a' κ j x x' Γ) ∧
    (IsSaturated_1 p β → IsRegular (p : B) → subspace_weight e N a a' κ (β.comp j) (β.comp x) (β.comp x') (Γ.map β) → subspace_weight e N a a' κ j x x' Γ)) ∧
  (subspace_weight e N a a' κ j x x' Γ → (∀ (B : Type) [CommRing B] (β : A →+* B), subspace_weight e N a a' κ (β.comp j) (β.comp x) (β.comp x') (Γ.map β)) ∧
    (comm_ring_condition p A → matrix_point_compatibility e N a a' κ j x x' Γ ∧ RingBifiltration e.H e.μ Γ) ∧ (∀ κ', matrix_congruent_at_level L κ κ' → subspace_weight e N a a' κ' j x x' Γ) ∧
    ∀ L' d, ∀ b ∈ e.𝒜 L', ∀ b' ∈ e.𝒜 L', ∀ η g α η' g' α', ∀ κ' ∈ exists_subgroup_matrix_decomposition D p 3, Nat.Coprime d p → L' * d ^ 2 ∣ L → 3 ∣ L' → κ ∈ exists_subgroup_matrix_decomposition D p 3 →
      integral_matrix_polynomial_bound.WeightedPullbackData D D d α → integral_matrix_polynomial_bound.WeightedPullbackData D D d α' → integral_matrix_polynomial_bound.Over a b η g α → integral_matrix_polynomial_bound.Over a' b' η' g' α' → κ' * skew_adjoint_of_hermitian_contraction p α = skew_adjoint_of_hermitian_contraction p α' * κ →
      subspace_weight e N b b' κ' j (x.comp η) (x'.comp η') (g'.1.map x' * Γ * g⁻¹.1.map x))
def differential_system_prime_ideal_lifting : Prop := uniform_matrix_algebra_condition fun {D _ p _} e _ => ∀ L L', ∀ a ∈ e.𝒜 L, ∀ b ∈ e.𝒜 L', ∀ η g α d, Nat.Coprime d p → integral_matrix_polynomial_bound.WeightedPullbackData D D d α →
  integral_matrix_polynomial_bound.Over a b η g α → ∀ (A : Type) [CommRing A] (x : a.R →+* A), (∀ φ G k, comm_ring_condition p A → Lift p φ →
    (matrix_endomorphism_condition a φ G x (k * g.1.map x) ↔ matrix_endomorphism_condition b φ G (x.comp η) k)) ∧ ∀ I (π : A) x' Y, BoundedMatrixComparison p I π → dist_le_of_observable_family_close (Ideal.span {π}) x x' →
    matrix_lift_condition a I x x' Y → matrix_lift_condition b I (x.comp η) (x'.comp η) (g.1.map x' * Y * g⁻¹.1.map x)
def field_valuation_condition_2 : Prop := uniform_matrix_algebra_condition fun {D _ p _} e _ => (∀ L L', ∀ a ∈ e.𝒜 L, ∀ b ∈ e.𝒜 L', ∀ η g α x x₀, integral_matrix_polynomial_bound.Over a b η g α →
    RingHom.comp x η = e.ι.comp x₀ → ∃ x₁, x = e.ι.comp x₁) ∧
  ∀ (P : WittCoordinateLift e) h b G₀, DifferentialGeneratingSystem P h b → e.CompatibleLieCongruences ⊤ b h G₀ → P.a ∈ exists_subgroup_matrix_decomposition D p 3 → ∀ M : ℕ, M.Coprime p → ∀ a ∈ e.𝒜 (3 * M ^ 2), ∀ x E,
    a.power_series_evaluation_condition x P.y E → ∃ x₀ k, x = e.ι.comp x₀ ∧ DifferentialWeierstrassCoordinates a P x₀ h k ∧ matrix_endomorphism_condition a e.valuation_ring_endomorphism G₀ x₀ k
def ideal_reduction_condition : Prop := local_product_bound_condition fun {_ _ p _} e r _ => LaurentSeriesSpecialization e → ∀ M : ℕ, M.Coprime p → ∀ a ∈ e.𝒜 (3 * M), ∀ a' ∈ e.𝒜 (3 * M),
  ∀ N κ f f' Γ k k' j d, power_series_matrix_condition a a' r N κ f f' (k'⁻¹ * Γ * k) → bounded_lattice_pairs_of_mem p e.H ⊤ (2 * N) Γ → (∀ l ∈ ({k, k'} : Set _), valuation_transform_condition e.H ⊤ l ∧ RingBifiltration e.H e.μ l) →
  r.idempotent_transform_condition ⊤ j Γ → 2 * j ≤ d → ∀ (i : BasePointFreeForms 1 e.W →+* r.A d) (u π : r.A d), (r.A d).subtype.comp i = r.ι → u.1 = p * r.τ⁻¹.1 ^ d →
  π.1 = p * r.τ⁻¹.1 ^ j → ∃ x' Y, dist_le_of_observable_family_close (Ideal.span {π}) (i.comp f') x' ∧ matrix_lift_condition a' (Ideal.span {u}) (i.comp f') x' Y ∧
    subspace_weight e N a a' κ (r.ι.comp C) (r.ι.comp f) ((r.A d).subtype.comp x') ((Y * (k'⁻¹ * Γ * k).map i).map (r.A d).subtype) ∧
    ∀ t ev, r.IntegralMatrixHypotheses d t ev → ∃ α y, IndicatorDecomposition e N a a' κ α y (ev.comp (i.comp f)) (ev.comp x') ((Y * (k'⁻¹ * Γ * k).map i).map ev)
def polynomial_elimination_hypothesis : Prop := local_product_bound_condition fun {D _ p _} e r _ => LaurentSeriesSpecialization e → ∀ N (𝔞 : period_map_absolute_value_bound r N) (P : WittCoordinateLift e), DifferentialGeneratingSystem P 𝔞.h 𝔞.b → P.a ∈ exists_subgroup_matrix_decomposition D p 3 →
  ∀ M : ℕ, M.Coprime p → ∀ a ∈ e.𝒜 (3 * M ^ 2), ∀ x E, a.power_series_evaluation_condition (e.ι.comp x) P.y E → ∃ a' x' Q, 𝔞.SiegelGeneratorStep a a' x x' P Q
def prime_ideal_hypothesis_1 : Prop := local_product_bound_condition fun {D _ p _} e r _ => ∀ N (𝔞 : period_map_absolute_value_bound r N) L, ∀ a a' x x' P Q, 𝔞.SiegelGeneratorStep (L := 3 * L) a a' x x' P Q → L.Coprime p →
  (∀ L' d, ∀ b ∈ e.𝒜 (3 * L'), ∀ b' ∈ e.𝒜 (3 * L'), ∀ η g α η' g' α' θ (P' Q' : WittCoordinateLift e), Nat.Coprime d p → L' * d ^ 2 ∣ L →
    integral_matrix_polynomial_bound.WeightedPullbackData D D d α → integral_matrix_polynomial_bound.WeightedPullbackData D D d α' → integral_matrix_polynomial_bound.Over a b η g α → integral_matrix_polynomial_bound.Over a' b' η' g' α' → P'.a ∈ exists_subgroup_matrix_decomposition D p 3 → Q'.a ∈ exists_subgroup_matrix_decomposition D p 3 →
    P'.y = integral_matrix_polynomial_bound.trdeg_of_independent_coordinate_polynomials α P.y ∧ P'.a = skew_adjoint_of_hermitian_contraction p α * P.a * θ ∧ P'.E * integral_matrix_polynomial_bound.intermediate_field_of_polynomial_hypotheses α = P.E → Q'.y = integral_matrix_polynomial_bound.trdeg_of_independent_coordinate_polynomials α' Q.y ∧ Q'.a = skew_adjoint_of_hermitian_contraction p α' * Q.a * θ ∧
    Q'.E * integral_matrix_polynomial_bound.intermediate_field_of_polynomial_hypotheses α' = Q.E → 𝔞.SiegelGeneratorStep b b' (x.comp η) (x'.comp η') P' Q') ∧
  (∀ c ∈ e.𝒜 (3 * L), ∀ η g x'' E, integral_matrix_polynomial_bound.Over c a' η g 1 → RingHom.comp x'' η = x' → c.power_series_evaluation_condition (e.ι.comp x'') Q.y E → 𝔞.SiegelGeneratorStep a c x x'' P Q) ∧
  ∀ k ∈ exists_subgroup_matrix_decomposition D p (3 * L), 𝔞.SiegelGeneratorStep a a' x x' P (Q.exists_congruent_factor k)
def prime_ideal_lifting_condition_6 : Prop := local_product_bound_condition fun {D _ p _} e r _ => LaurentSeriesSpecialization e → ∀ N (𝔞 : period_map_absolute_value_bound r N) L a a₁ a₂ x x₁ x₂ P Q₁ Q₂, L.Coprime p →
  𝔞.SiegelGeneratorStep (L := 3 * L) a a₁ x x₁ P Q₁ → 𝔞.SiegelGeneratorStep a a₂ x x₂ P Q₂ → ∃ k ∈ exists_subgroup_matrix_decomposition D p (3 * L), Eq Q₁ (Q₂.exists_congruent_factor k)
def prime_ideal_reduction_condition : Prop := local_product_bound_condition fun {D _ p _} e r _ => LaurentSeriesSpecialization e → ∀ N (𝔞 : period_map_absolute_value_bound r N) (M : ℕ) (P Q : WittCoordinateLift e), M.Coprime p → DifferentialGeneratingSystem P 𝔞.h 𝔞.b → 𝔞.EtaleSolution M P Q →
  P.a ∈ exists_subgroup_matrix_decomposition D p 3 → Q.a ∈ exists_subgroup_matrix_decomposition D p 3 → ∀ a ∈ e.𝒜 (3 * M ^ 2), ∀ a' ∈ e.𝒜 (3 * M ^ 2), ∀ x E x' E', a.power_series_evaluation_condition x P.y E → a'.power_series_evaluation_condition x' Q.y E' →
    ∃ x₀ x₀', x = e.ι.comp x₀ ∧ x' = e.ι.comp x₀' ∧ 𝔞.SiegelGeneratorStep a a' x₀ x₀' P Q
def valuation_intermediate_condition : Prop := local_product_bound_condition fun e r _ => LaurentSeriesSpecialization e → ∀ N (𝔞 : period_map_absolute_value_bound r N) (P : WittCoordinateLift e), DifferentialGeneratingSystem P 𝔞.h 𝔞.b → (∃ Q, 𝔞.RationalBoxApproximation P Q) ∧
  ∀ Q Q', 𝔞.RationalBoxApproximation P Q → 𝔞.RationalBoxApproximation P Q' → Eq Q Q'
def analytic_derivative_condition_23 : Prop := uniform_matrix_algebra_condition fun {D _ p _} e _ => LaurentSeriesSpecialization e → universal_derivation_condition e fun {M} a O _ j φ => ∀ N, ∀ a' ∈ e.𝒜 M, ∀ κ ∈ exists_subgroup_matrix_decomposition D p 3, ∀ (B : Type) [CommRing B]
  (i : e.W →+* B) (ψ : B →+* B) (β : B →+* PowerSeries O) (φ' : PowerSeries O →+* PowerSeries O) x x' G G' Γ Z, comm_ring_condition p B → Lift p ψ →
  IsSaturated_1 p β → β.comp i = PowerSeries.C.comp j → φ' .X = .X ^ p → (∀ c, φ' (.C c) = .C (φ c)) → φ'.comp β = β.comp ψ →
  transform_compatible_at e a ψ x G → transform_compatible_at e a' ψ x' G' → IsUnit (exists_open_root_multiplicity_bound e.H e.μ G) → Pair p e.H e.μ ⊤ ψ (2 * N) G G' Γ → wit_100 e.H e.μ ⊤ Z →
  RingBifiltration e.H e.μ (ex e.H ((p : B) • Z) * Γ) → let β₀ := PowerSeries.constantCoeff.comp β
  ValuationPreservingRealization a a' N κ j (β₀.comp x) (β₀.comp x') (Γ.map β₀) → ValuationPreservingRealization a a' N κ i x x' Γ
def rational_box_approximation_transfer : Prop := local_product_bound_condition fun e r _ => LaurentSeriesSpecialization e → ∀ N (𝔞 𝔟 : period_map_absolute_value_bound r N) P Q, 𝔞.b = 𝔟.b → 𝔞.h = 𝔟.h → 𝔞.h' = 𝔟.h' → 𝔞.RationalBoxApproximation P Q → 𝔟.RationalBoxApproximation P Q
def intermediate_field_matrix_condition_2 : Prop := local_product_bound_condition fun e r _ => LaurentSeriesSpecialization e → ∀ N (𝔞 : period_map_absolute_value_bound r N) P Q P' Q' h h' G₀', 𝔞.RationalBoxApproximation P Q → rational_matrix_point_condition P P' → rational_matrix_point_condition Q Q' → DifferentialGeneratingSystem P' h 𝔞.b →
  e.CompatibleLieCongruences ⊤ 𝔞.b h' G₀' → e.transform_relation 𝔞.h' h' → DifferentialGeneratingSystem Q' (e.twisted_mul_iterate 𝔞.b N h') 𝔞.b → ∃ 𝔟 : period_map_absolute_value_bound r N, 𝔟.b = 𝔞.b ∧ 𝔟.h = h ∧ 𝔟.h' = h' ∧ 𝔟.RationalBoxApproximation P' Q'
def valuation_polynomial_hypothesis : Prop := uniform_matrix_algebra_condition fun e _ => ∀ (P : WittCoordinateLift e) h b, (DifferentialGeneratingSystem P h b → (∃ G, e.CompatibleLieCongruences ⊤ b h G) ∧ (∀ Q, Eq P Q → DifferentialGeneratingSystem Q h b) ∧
    (∀ η ∈ e.eventual_transform_set, DifferentialGeneratingSystem (P.exists_congruent_factor η) h b) ∧ ∀ N h' G, e.CompatibleLieCongruences ⊤ b h' G → e.CompatibleLieCongruences ⊤ b (e.twisted_mul_iterate b N h') (G.map (e.valuation_ring_endomorphism ^ N : _ →+* _))) ∧
  ∀ h' G, CompatibleLevelCorrespondences P h b → e.transform_relation h h' → e.CompatibleLieCongruences ⊤ b h' G → ∃ Q, rational_matrix_point_condition P Q ∧ DifferentialGeneratingSystem Q h' b
def prime_ideal_condition_8 : Prop := local_product_bound_condition fun e r _ => LaurentSeriesSpecialization e → ∀ N (𝔞 : period_map_absolute_value_bound r N) P Q, 𝔞.RationalBoxApproximation P Q → (∀ η ∈ e.eventual_transform_set, 𝔞.RationalBoxApproximation (P.exists_congruent_factor η) (Q.exists_congruent_factor η)) ∧
  ∀ g ∈ growth_subalgebra.G e.H ⊤ ⊤, ∃ 𝔟 : period_map_absolute_value_bound r N, 𝔟.b = g * 𝔞.b * (g.map e.σ)⁻¹ ∧ 𝔟.h' = g * 𝔞.h' ∧ 𝔟.RationalBoxApproximation (P.exists_fraction_of_adjoin_eq g) (Q.exists_fraction_of_adjoin_eq g)
def box_approximation_map_sigma : Prop := local_product_bound_condition fun e r _ => ∀ N (𝔞 : period_map_absolute_value_bound r N) P Q P' Q', 𝔞.RationalBoxApproximation P Q → RationalAndLocalMatrixData e.v.σ P P' → RationalAndLocalMatrixData e.v.σ Q Q' →
  ∃ 𝔟 : period_map_absolute_value_bound r N, 𝔟.b = 𝔞.b.map e.σ ∧ 𝔟.h' = 𝔞.h'.map e.σ ∧ 𝔟.RationalBoxApproximation P' Q'
def exists_matrix_and_inverse_with_valuation_bounds : Prop := local_product_bound_condition fun {_ _ p _} e r c => LaurentSeriesSpecialization e → ∀ N P h b h' Q Λ (Δ : PowerSeriesFrobeniusLift Λ P) (Δ' : PowerSeriesFrobeniusLift Λ Q), CompatibleLevelCorrespondences P h b → witt_lift_comparison r N P h' Q →
  e.SiegelGeometryCoreHypotheses Λ e.μ b Δ.h → e.SiegelGeometryCoreHypotheses Λ e.μ b h' → ∃ U U' ev eval_sum_eq_zero_map g, Δ.power_series_evaluation_condition (p ^ (-1 / (c * p ^ (N + 1)) : ℝ)) U ev 1 ∧
    Δ'.power_series_evaluation_condition (p ^ (-1 / (c * p ^ (N + 1)) : ℝ)) U' eval_sum_eq_zero_map g ∧ orbit_approximation (p ^ (2 * N)) U U' ∧
      ∀ i j, e.v.ν (g i j) ≤ p ^ (2 * N) ∧ e.v.ν (g⁻¹ i j) ≤ p ^ (2 * N)
def prime_ideal_condition_21 : Prop := growth_subalgebra.siegel_family_number_field_valuation_condition → automorphic_norm_condition_1 → sized_presentation_condition → siegel_family_prime_ideal_condition → polynomial_atlas_prime_condition → box_prime_integrality_condition → rational_box_prime_integrality → valuation_polynomial_hypothesis → valuation_intermediate_condition → rational_box_approximation_transfer → intermediate_field_matrix_condition_2 → prime_ideal_condition_8 → box_approximation_map_sigma → exists_matrix_and_inverse_with_valuation_bounds → valued_extension_condition_3

end finite_scale_index.RankedValueSpace
