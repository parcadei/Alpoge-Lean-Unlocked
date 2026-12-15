import P.WeightedIrreducibilityBounds_M97843

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.prime_finset_condition_6
open finite_scale_index Matrix Finset
open finite_scale_index.bounded_affine_hypersurface_realization hiding WeightedIrreducibilityBounds ValuationPullbackBounds parabolic_automorphism_condition BoundedLieFiltration
open finite_scale_index.Top (BoundedLieFiltration)
open finite_scale_index.W (aeval_eq_zero_iff_of_prime_relation)
open finite_scale_index.polynomial_differentiation_condition_1 (com_124 com_120)
section
variable (R : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι] (E : BoundedLieFiltration) (h : ι → ℂ) (ν : InvariantTensorStabilizer → ι → ℤ) (𝔪 h_arg_1812 h_arg_5762 : Submodule ℂ (InvolutionPreservingRepresentation ι))
def PlaneCurveParametrizationData : Prop := ∃ (k : ℕ) (B : FiniteReductionBounds k) (e : Fin k → InvolutionPreservingRepresentation ι) (c : Fin k → ℂ) (μ : InvariantTensorStabilizer → Fin k → ℤ), (∀ i, WeightedIrreducibilityBounds R (e i)) ∧ 2 ≤ k ∧ Bᵀ = B ∧
  B.PosDef ∧ (∀ S : Set (Fin k), S.Nonempty → (∀ i ∈ S, ∀ j, B i j ≠ 0 → j ∈ S) → S = Set.univ) ∧ (∃ σ, μ σ ≠ 0) ∧
  (∀ i, B i i = 2 ∧ e i ≠ 0 ∧ complex_matrix_condition_9 E (e i) ∧ (e i)ᴴ * diagonal h + c i • (diagonal h * (e i)ᵀ) = 0 ∧
    (∀ σ, e i * coefficient_bound_of_algebraic_independence (ν σ) - coefficient_bound_of_algebraic_independence (ν σ) * e i = μ σ i • e i) ∧ ∀ j, (i ≠ j → B i j ≤ 0 ∧ e i * (e j)ᵀ = (e j)ᵀ * e i) ∧
      (e j * (e j)ᵀ - (e j)ᵀ * e j) * e i - e i * (e j * (e j)ᵀ - (e j)ᵀ * e j) = B i j • e i) ∧
  IsLeast {W : Submodule ℂ (InvolutionPreservingRepresentation ι) | (∀ X ∈ W, RationalBoxApproximation X W) ∧ ∀ i, e i ∈ W ∧ (e i)ᵀ ∈ W} h_arg_1812
def compatible_monomial_supports (U U' : Finset ι) : Prop := PeriodIsogenyData h ν h_arg_1812 h_arg_5762 U U' ∧ ∃ Ψ : Matrix ι ι (MvPolynomial (ι × ι) ℤ), (∀ p q, PolynomialExpressionBound R (Ψ p q)) ∧
  let G := fun g : InvolutionPreservingRepresentation ι => Ψ.map (MvPolynomial.aeval fun i => g i.1 i.2)
  G 1 = 1 ∧ ∀ g : InvolutionPreservingRepresentation ι, g * (1 - weighted_derivative_sequence U') = 1 - weighted_derivative_sequence U' → (∀ C, FilteredCoefficientConditions h_arg_5762 C → weighted_derivative_sequence U' * C * weighted_derivative_sequence U' * g = g * (weighted_derivative_sequence U' * C * weighted_derivative_sequence U')) →
    g.det = 1 → (∀ ζ ∈ Submonoid.closure (spectrum ℂ g), IsOfFinOrder ζ → ζ = 1) → G g * weighted_derivative_sequence U' = g * weighted_derivative_sequence U' ∧
      (∀ C, FilteredCoefficientConditions h_arg_5762 C → C * G g = G g * C) ∧ (∀ W : Submodule ℂ (InvolutionPreservingRepresentation ι), (∀ X ∈ h_arg_5762, RationalBoxApproximation X W) → ∃ G', G' * G g = 1 ∧
        ∀ X ∈ W, G g * X * G' ∈ W) ∧ ∀ g', g'ᵀ * diagonal h * g = diagonal h → (G g')ᵀ * diagonal h * G g = diagonal h
def RationalSymplecticTransport (D : IsHypersurfacePresentation) (J : complex_coordinate_condition D.n ℝ) (ρ : complex_coordinate_condition D.n ℂ →ₗ[ℂ] InvolutionPreservingRepresentation ι) : Prop :=
  HeightGrowthBounds D R ∧ valuation_tuple_equivalent R J ∧ lowering_eq_inv_smul_raising R E ∧ Fintype.card ι ≤ R ∧ ∀ k, WeightedIrreducibilityBounds R (ρ (Pi.single k 1))
end
variable (F : Sc)
def residue_specialization_mem_principle : Prop := field_tower_derivation_property fun {r} A 𝓜 _ s E h ν 𝔪 => ∀ R, ContainsSpecialLinear_1 R → r ≤ R → #s ≤ F R ∧ (∀ p ∈ s, ∀ i, |p i| ≤ F R) ∧
  ∀ I I' β, OrthogonalParitySystem A 𝓜 I I' β → ∀ i, PlaneCurveParametrizationData R E h ν (𝔪 (I' i))
def period_isogeny_of_orthogonal_parity : Prop := field_tower_derivation_property fun A 𝓜 ϖ s E h ν 𝔪 => ∀ R I I' β π, ContainsSpecialLinear_1 R → #s ≤ R → valuation_tuple_equivalent R h → OrthogonalParitySystem A 𝓜 I I' β → ∃ K K', WeightedIrreducibilityBounds (F R) K ∧ WeightedIrreducibilityBounds (F R) K' ∧
  (∀ I₁, I ⊆ I₁ → WeightedUnitaryPair E h ν (𝔪 I₁) K K') ∧ (∀ C, FilteredCoefficientConditions (𝔪 I) C → C * K = K * C) ∧ lift_residue_array ν (𝔪 I) (fun i => bounded_lattice_pairs_of_mem s (I' i) (π i)) K K' ∧
  ∀ col, WeightedColumnData A 𝓜 ϖ s col I' β π → bounded_affine_hypersurface_realization.ValuationPullbackBounds (fun i => bounded_lattice_pairs_of_mem s (I' i) (π i)) K'
def sized_presentation_condition : Prop := field_tower_derivation_property fun A 𝓜 ϖ s _ h ν 𝔪 => ∀ R I' π n (g : Fin n → _), ContainsSpecialLinear_1 R → #s ≤ R → n ≤ R → ScaledLaurentMonomialData A 𝓜 ϖ s I' π g → weighted_complex_coordinate_condition A (univ.image g) →
  ∃ U', compatible_monomial_supports (F R) h ν (𝔪 I') (𝔪 (univ.image g)) (bounded_lattice_pairs_of_mem s I' π) U'
def signed_cartan_span_certificate_condition : Prop := ∀ (D : IsHypersurfacePresentation) R J E r A (P : Lie.ComplexVectorPairData D.L J E (r := r) A ⊤) ϖ (s : Finset (coefficient_family_condition_1 r)) col (n : InvariantTensorStabilizer → ℤ), HeightGrowthBounds D R → GermExpressionBound R P → #s ≤ R →
  (∀ p ∈ s, ∀ i, |p i| ≤ (R : ℕ)) → (∀ σ, |n σ| ≤ R) → J ∈ D.X → Lie.complex_matrix_function_condition E → P.Full_1 → PositiveCartanMatrix A ϖ s col →
  (∀ σ τ : InvariantTensorStabilizer, ((∀ x ∈ E, τ x = σ x) → n τ = n σ) ∧ ((∀ x ∈ E, τ x = star (σ x)) → n τ = -n σ - 1)) →
  ∃ η : Fin r → ℝ, (∀ i, (η i : ℂ) ∈ E ∧ 0 < η i * (-1) ^ P.μ (.refl ℂ) i) ∧ ∃ ρ, ∃ m ≤ F R, ∃ β ϱ ψ a z,
    PadicComplexRealization (m := m) J E (fun p : s => ∏ i, (η i : ℂ) ^ p.1 i) (fun σ p => p.1 ⬝ᵥ P.μ σ) (local_number_field_estimate A ϖ s col univ) ρ β ϱ ψ a z n ∧ RationalSymplecticTransport (F R) E D J ρ ∧
      (valuation_tuple_equivalent (F R) fun p : s => ∏ i, (η i : ℂ) ^ p.1 i) ∧ WeightedIrreducibilityBounds (F R) β ∧ IteratedIdealBounds (F R) ψ ∧ IteratedIdealBounds (F R) a ∧ WeightedIrreducibilityBounds (F R) z
def valuation_bound_apply_pair : Prop := (representation_family_condition fun D J E _ _ _ _ _ _ ρ => ∀ R U t, RationalSymplecticTransport R E D J ρ → period_map_absolute_value_bound ρ (valuation_bound_weighted_family U) t → IteratedIdealBounds (F R) t) ∧
  indexed_derivation_family_condition fun _ _ _ ι _ _ _ _ _ _ m β _ _ _ _ _ => ∀ R X c, ContainsSpecialLinear_1 R → Fintype.card ι ≤ R → m ≤ R → WeightedIrreducibilityBounds R β → WeightedIrreducibilityBounds R X → derivation_order_submodule β X c → IteratedIdealBounds (F R) c
def matrix_action_bound : Prop := representation_family_condition fun D J E _ _ _ h ν 𝔪 ρ => ∀ R h_arg_1812 U t, RationalSymplecticTransport R E D J ρ → bounded_affine_hypersurface_realization.Ari_100 E h ν 𝔪 h_arg_1812 U → PlaneCurveParametrizationData R E h ν h_arg_1812 → period_map_absolute_value_bound ρ (valuation_bound_weighted_family U) t → D.OrderedFamilyIso D t →
  aeval_eq_zero_iff_of_prime_relation t J = J → polynomial_differentiation_condition_1.ContainsSpecialLinear_1 D → ∃ H φ c J', presentation_transform_compatible (F R) D t H φ c ∧ aeval_eq_zero_iff_of_prime_relation φ J' + c = J ∧ polynomial_differentiation_condition_1.ContainsSpecialLinear_1 H ∧ valuation_differential_condition_1 (F R) H ∧
    HermitianLieRepresentation H J' E h ν h_arg_1812 (ρ ∘ₗ (com_124 φ).mulVecLin) ∧ RationalSymplecticTransport (F R) E H J' (ρ ∘ₗ (com_124 φ).mulVecLin)
def parabolic_automorphism_condition_1 : Prop := indexed_derivation_family_condition fun D J E ι _ _ h ν _ ρ m β ϱ ψ a _ _ => ∀ R (H H' : IsHypersurfacePresentation) (φ : Matrix (Fin D.n) (Fin H.n) ℚ)
  (φ' : Matrix (Fin D.n) (Fin H'.n) ℚ) J' invariant_pair_approx h_arg_1812 h_arg_5762 U U' e, ContainsSpecialLinear_1 R → Fintype.card ι ≤ R → m ≤ R → WeightedIrreducibilityBounds R β →
  HermitianLieRepresentation H J' E h ν h_arg_1812 (ρ ∘ₗ (com_124 φ).mulVecLin) → HermitianLieRepresentation H' invariant_pair_approx E h ν h_arg_5762 (ρ ∘ₗ (com_124 φ').mulVecLin) → compatible_monomial_supports R h ν h_arg_1812 h_arg_5762 U U' → derivation_order_submodule β (weighted_derivative_sequence U) e →
  ∃ e', e' * e = e' ∧ (∀ b ∈ com_120 ϱ a φ, b * com_124 e' = com_124 e' * b) ∧ compatible_coordinate_embedding (F R) ϱ ψ a J φ' e'
def minpoly_intermediate_field_condition : Prop := ∀ F, GradedFractionGenerators F → is_admissible_sequence F → valuation_subring_extension_condition F → residue_specialization_mem_principle F → period_isogeny_of_orthogonal_parity F → sized_presentation_condition F → signed_cartan_span_certificate_condition F → valuation_bound_apply_pair F → matrix_action_bound F → parabolic_automorphism_condition_1 F → matrix_extension_hypothesis (mem_succ_of_bounded_iteration F)
end PolynomialMethods.prime_finset_condition_6
