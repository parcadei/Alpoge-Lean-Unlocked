import P.WeightedIrreducibilityBounds_M10298
import P.ExistsUniformBoundOfSmallSqIntegral_M83250
import P.BoundedSpecialization_M21651
import P.ArithmeticAction_M21270
set_option autoImplicit false

noncomputable section
namespace CanonicalHeights_1
open CategoryTheory AlgebraicGeometry int_106 DualLieFrames.T ComplexArithmetic.K is_dependent_over_set PlaneCurveParametrizationData finite_place_sum finite_place_sum.ControlledFiberMap Matrix Module
open Fintype (card)
open w_arith.AbelianHeights_1 (AbelianVariety_1)
section
variable {g : ℕ} {I G : Type} [Fintype I] [AddCommGroup G] (e : Q →+* ℂ) (Λ : AddSubgroup (Fin g → ℂ))
  (u : AddSubgroup ((Fin g → ℂ) × G)) (H : Matrix (Fin g) (Fin g) ℂ)
structure ProjectiveThetaUniformization (ϑ : (Fin g → ℂ) → I → ℂ) (y : G → I → Q) : Prop where
  base : Base Λ u
  aeval_mem_span_of_quotient_span : ThetaTransformationLaw Λ H ϑ
  ne : ∀ z, ϑ z ≠ 0
  val : ∀ z a, (z, a) ∈ u → ∃ c : ℂ, ϑ z = c • (e ∘ y a)
  inj : ∀ z w (c : ℂ), ϑ z = c • ϑ w → z - w ∈ Λ
  all : ∀ z (c : ℂ) η, ϑ z = c • (e ∘ η) → ∃ a, (z, a) ∈ u
def RationalBoxApproximation (Γ : Set G) : Prop := ∀ N : Matrix (Fin g) (Fin g) ℂ, (∀ l ∈ Λ, N *ᵥ l ∈ Λ) → ∀ z, ∀ a ∈ Γ, (z, a) ∈ u → ∃ a' ∈ Γ, (N *ᵥ z, a') ∈ u
structure PolarizedPeriodData (W : Matrix (Fin g) (Fin g) ℂ) (ρ : G →+ bounded_field_relation g) : Prop where
  sg : Adj_101 W
  exists_kernel_vector_or_bounded_multiplier : ∀ a, eve_101 W a ∈ Λ ↔ a ∈ BranchedFiberData g
  transfer_invariant_valuation_predicate : ∀ a t, (eve_101 W a, t) ∈ u ↔ ρ t = a
  form : ∀ a b, (weighted_product_bound H (eve_101 W a) (eve_101 W b)).im = 16 * sym a b
def theta_family_condition (ϑ : (Fin g → ℂ) → I → ℂ) : Prop := ∀ f : (Fin g → ℂ) → ℂ, Differentiable ℂ f →
  (∀ l ∈ Λ, ∀ z, f (z + l) = Complex.exp (Real.pi * (weighted_product_bound H z l + weighted_product_bound H l l / 2)) * f z) → ∃ c : I → ℂ, ∀ z, f z = c ⬝ᵥ ϑ z
end
def uniform_local_cover_condition (P : ∀ {g : ℕ} {I G : Type} [Fintype I] [AddCommGroup G], (Q →+* ℂ) → AddSubgroup (Fin g → ℂ) →
    AddSubgroup ((Fin g → ℂ) × G) → Matrix (Fin g) (Fin g) ℂ → ((Fin g → ℂ) → I → ℂ) → (G → I → Q) → Prop) : Prop :=
  ∀ (g : ℕ) (I G : Type) [Fintype I] [AddCommGroup G] e Λ (u : AddSubgroup ((Fin g → ℂ) × G)) H ϑ (y : G → I → Q),
    ProjectiveThetaUniformization e Λ u H ϑ y → P e Λ u H ϑ y

def arithmetic_scheme_condition_2 : Prop := DifferentialWeierstrassCoordinates fun e W _ _ => ∀ (T : Type) [AddCommGroup T] x τ ρ, TorusCoordinateRealization (T := T) e W x τ ρ →
  ∃ Λ u H ϑ, ProjectiveThetaUniformization e Λ u H ϑ x ∧ PolarizedPeriodData Λ u H W ρ ∧ theta_family_condition Λ H ϑ
def complex_family_condition : Prop := uniform_local_cover_condition fun {g _ G} _ _ _ _ _ _ _ y => (∀ R, 2 * g ≤ R → coordinate_expansion_condition y R) ∧ {a : G | 2 • a = 0}.encard = (4 ^ g : ℕ)
def integral_form_condition : Prop := derivation_bound_principle fun x _ _ => ∃ J : Matrix _ _ Q, (∀ a, HomogeneousEliminationData (x (-a)) (J *ᵥ x a)) ∧ ∀ a, 2 • a = 0 → J *ᵥ x a = x a
def arithmetic_chart_condition : Prop := ∀ (k : LevelFieldConditions) [NumberField k] (ι G : Type) [Fintype ι] [AddCommGroup G] (x : G → ι → Q) L, HomogeneousAdditionLaw x L → (∀ i, GeneratedFunctionAlgebra k (L i)) →
  (∀ a b, HomogeneousEliminationData (x a) (x b) → a = b) → (∀ y ≠ 0, (∀ P, padic_matrix_polynomial_condition x P → P.eval y = 0) → ∃ a, HomogeneousEliminationData y (x a)) →
  (∀ P P', padic_matrix_polynomial_condition x (P * P') → padic_matrix_polynomial_condition x P ∨ padic_matrix_polynomial_condition x P') → (∀ (γ : Q ≃ₐ[k] Q) a, ∃ a', HomogeneousEliminationData (x a') (γ ∘ x a)) →
    ∃ (A : AbelianVariety_1 k) (c : ProjectiveCoordinateCover A (card ι)) (θ : TranslatedThresholdFamily A ≃+ G) (σ : Fin (card ι) ≃ ι),
      (∀ y, SeparatingLiftFamily c y → ∀ P, HomogeneousEliminationData (y P) (x (θ P) ∘ σ)) ∧ (∀ a, LocalAutomorphismCompatibility k (x a) → ∃ P, θ (up A P) = a) ∧ ∀ S : Set (cartier_image_condition A),
        (∀ b, b ∈ is_algebraic_of_mem_adjoin_1 x (θ '' (up A '' S))) → ∀ O : A.toOver.left.Opens, Nonempty O → ∃ P ∈ S, point_lies_in_open P O
def polynomial_arithmetic_valuation_condition : Prop := field_tower_derivation_property fun _ _ _ x _ => ∀ e, ∃ (g : ℕ) (Λ : AddSubgroup (Fin g → ℂ)) (u H ϑ : _), ProjectiveThetaUniformization e Λ u H ϑ x
def intermediate_field_valuation_condition_22 : Prop := uniform_local_cover_condition fun {g _ G} _ _ e Λ u _ _ y => uniform_local_cover_condition fun {g' _ G'} _ _ e' Λ' u' _ _ y' => e' = e →
  ∃ (Λ₂ : AddSubgroup (Fin (g + g') → ℂ)) (finite_index_system_data : AddSubgroup (_ × (G × G'))) (H₂ : _), Base Λ₂ finite_index_system_data ∧
    (DerivationEmbeddingInvariance e Λ₂ finite_index_system_data H₂ fun p => exists_ring_model_of_product_independence (y p.1) (y' p.2)) ∧ ∀ z z', (Fin.append z z' ∈ Λ₂ ↔ z ∈ Λ ∧ z' ∈ Λ') ∧
      ∀ p, (Fin.append z z', p) ∈ finite_index_system_data ↔ (z, p.1) ∈ u ∧ (z', p.2) ∈ u'
def arithmetic_geometry_condition_3 : Prop := (uniform_local_cover_condition fun {_ _ G} _ _ e Λ u _ _ _ => uniform_local_cover_condition fun {_ _ G'} _ _ e' Λ' u' H' _ y' => e' = e → ∀ N : Matrix _ _ ℂ,
    (∀ l ∈ Λ, N *ᵥ l ∈ Λ') → ∃ f : G →+ G', (∀ z a, (z, a) ∈ u → (N *ᵥ z, f a) ∈ u') ∧ DerivationEmbeddingInvariance e Λ u (Nᴴ * H' * N) (y' ∘ f)) ∧
  derivation_tower_condition fun {_ G} _ e Λ u => ∀ (I I' : Type) [Fintype I] [Fintype I'] H H' (y : G → I → Q) (y' : G → I' → Q), DerivationEmbeddingInvariance e Λ u H y →
    DerivationEmbeddingInvariance e Λ u H' y' → (DerivationEmbeddingInvariance e Λ u (H + H') fun a => exists_ring_model_of_product_independence (y a) (y' a)) ∧ (H = H' → exists_ring_realization_of_stabilizer (ht ∘ y) = exists_ring_realization_of_stabilizer (ht ∘ y')) ∧
      ∀ a, exists_ring_realization_of_stabilizer (ht ∘ fun a => exists_ring_model_of_product_independence (y a) (y' a)) a = exists_ring_realization_of_stabilizer (ht ∘ y) a + exists_ring_realization_of_stabilizer (ht ∘ y') a
def graded_vanishing_filtration_bound_1 : Prop := uniform_local_cover_condition fun {g _ G} _ _ e Λ u _ _ x => ∀ L (s : Q ≃+* Q) g' (Λ' : AddSubgroup (Fin g' → ℂ)) u' H' h_loc_19482 (Γ : AddSubgroup G),
  HomogeneousAdditionLaw x L → (ProjectiveThetaUniformization e Λ' u' H' h_loc_19482 fun a => s ∘ x a) → (∀ b, b ∈ is_algebraic_of_mem_adjoin_1 x Γ) → BoundedAdicLifting x s Γ → ∃ N : Matrix (Fin g') (Fin g) ℂ,
    (∀ l ∈ Λ, N *ᵥ l ∈ Λ') ∧ ∀ z, ∀ a ∈ Γ, (z, a) ∈ u → (N *ᵥ z, a) ∈ u'
def polarization_eq_of_height_agreement : Prop := uniform_local_cover_condition fun {_ _ G} _ _ e Λ u H _ x => ∀ W ρ (I' : Type) [Fintype I'] H' (z : G → I' → Q) (Γ : AddSubgroup G),
  PolarizedPeriodData Λ u H W ρ → DerivationEmbeddingInvariance e Λ u H' z → (∀ b, b ∈ is_algebraic_of_mem_adjoin_1 x Γ) → RationalBoxApproximation Λ u Γ → {a ∈ Γ | exists_ring_realization_of_stabilizer (ht ∘ x) a = 0}.Finite →
  (∀ a ∈ Γ, exists_ring_realization_of_stabilizer (ht ∘ z) a = exists_ring_realization_of_stabilizer (ht ∘ x) a) → H' = H
def geometric_descent_condition : Prop := field_tower_derivation_property fun k _ _ x _ => {a | LocalAutomorphismCompatibility k (x a) ∧ exists_ring_realization_of_stabilizer (ht ∘ x) a = 0}.Finite
def square_corner_polynomial_hypothesis : Prop := field_tower_derivation_property fun {ι T _} _ _ _ k _ _ x _ => ∀ e g (Λ : AddSubgroup (Fin g → ℂ)) u H ϑ W ρ (J : Matrix ι ι Q) (Γ : AddSubgroup T) s,
  ProjectiveThetaUniformization e Λ u H ϑ x → PolarizedPeriodData Λ u H W ρ → theta_family_condition Λ H ϑ → (∀ a, HomogeneousEliminationData (x (-a)) (J *ᵥ x a)) → (∀ a, 2 • a = 0 → J *ᵥ x a = x a) →
  (∀ a ∈ Γ, LocalAutomorphismCompatibility k (x a)) → (∀ b, b ∈ is_algebraic_of_mem_adjoin_1 x Γ) → RationalBoxApproximation Λ u Γ → BoundedAdicLifting x s Γ → automorphism_preserves_coordinates_on x s Γ
def graded_vanishing_filtration_height_bound : Prop := universal_height_condition fun {K _ A _ c} s => A.dim ≠ 0 → ∀ t : ℝ, projective_polynomial_condition {P | c.iff_exists_bounded_block_data P ≤ t} →
  1 ≤ (2 * finrank ℚ K) ^ ack 11 A.dim * t ∧ GradedVanishingFiltration (exists_homogeneous_polynomial_over_algebra 4 s.ε s.θ) ((2 * finrank ℚ K) ^ ack 11 A.dim * t)

def modular_matrix_condition_9 : Prop := DifferentialWeierstrassCoordinates fun {h} _ W ε θ => ∀ k : LevelFieldConditions, FiniteDimensional ℚ k → (Ari_100 k ε θ fun _ _ _ => True) →
  ∀ U : Submodule ℂ (Fin h → ℂ), (∀ z ∈ U, z ∈ Submodule.span ℝ (U ∩ eve_101 W '' BranchedFiberData h : Set _)) → ∃ (n C : ℕ) (y : SeparatingLevelCoordinates h h) (N : Matrix _ _ ℂ),
    0 < n ∧ n ≤ (2 * finrank ℚ k) ^ ack 7 h ∧ RelativelyClosedPullbackField W W C y ∧ (∀ l ∈ NondegenerateAdjointRepresentation _, y l ∈ NondegenerateAdjointRepresentation _) ∧ (∀ a, eve_101 W (chain_of_injective_reindexing (y a)) = N *ᵥ eve_101 W (chain_of_injective_reindexing a)) ∧
      (∀ z ∈ U, N *ᵥ z = 0) ∧ ∀ z, N *ᵥ z - n • z ∈ U
def rational_box_arithmetic_condition : Prop := TorsionPoints_1.torsion_conjecture → field_tower_derivation_property fun k R _ x _ => coordinate_expansion_condition x R →
  {a | LocalAutomorphismCompatibility k (x a) ∧ IsOfFinAddOrder a}.encard ≤ ((2 * finrank ℚ k) ^ ack 7 R : ℕ)
def padic_polynomial_alternative_of_torsion : Prop := TorsionPoints_1.torsion_conjecture → field_tower_property fun {K _ A _ _} s _ _ x _ ρ => A.dim ≠ 0 → ∀ ψ ∈ s.Hom, ∀ f C, compatible_level_coordinates s ρ ψ f → RelativelyClosedPullbackField s.X.Ω s.W C ψ →
  ∀ P : cartier_image_condition A, ∃ n : ℕ, 0 < n ∧ n ≤ (2 * finrank ℚ K) ^ ack 10 A.dim ∧ ∀ p q, padic_matrix_polynomial_condition (fun m : ℤ => x (m • n • f (up A P))) (p * q) →
    padic_matrix_polynomial_condition (fun m : ℤ => x (m • n • f (up A P))) p ∨ padic_matrix_polynomial_condition (fun m : ℤ => x (m • n • f (up A P))) q
def encard_small_points_le_of_torsion : Prop := TorsionPoints_1.torsion_conjecture → RelationTerm fun {K _ A _} c =>
  {P | ((2 * finrank ℚ K) ^ ack 13 A.dim : ℕ) * c.iff_exists_bounded_block_data P ≤ 1}.encard ≤ ((2 * finrank ℚ K) ^ ack 13 A.dim : ℕ)
def ackermann_growth_inequalities : Prop := ∀ g, (0 < g → 9 * (1 + exists_ring_maps_with_nilpotent_images 1 g) * (ack 8 (ack 5 g) + ack 7 (8 * g)) ≤ ack 10 g ∧
  9 * (1 + exists_ring_maps_with_nilpotent_images 1 g) * (ack 11 (8 * g) + ack 10 g) ≤ ack 13 g ∧ 9 * exists_ring_maps_with_nilpotent_images 9 g * ack 7 (exists_ring_maps_with_nilpotent_images 9 g) ≤ ack 8 g) ∧
    ∀ d, 0 < d → 4 * ((2 * d) ^ ack 13 g) ^ 3 + ack 31 g * (2 * d) ^ ack 13 g ≤ (2 * d) ^ ack 32 g

end CanonicalHeights_1
