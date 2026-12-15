import P.NormalizedWeightCoordinates_M71329
import P.ExistsAlgEquivOfFixedValues_M32383
import P.SubmoduleLimitModel_M97263
import P.PadicComplexValuation_M34871
import P.NumberFieldCoordinateConditions_M41079

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.prime_finset_condition_6
open finite_scale_index Matrix MvPolynomial
open finite_scale_index.Lie (ComplexVectorPairData complex_matrix_function_condition TaggedMatrixPreservation graph_coordinates integer_weight_condition complex_parameter_condition_1)
open finite_scale_index.Top (BoundedLieFiltration FermionicVacuumRelations AffineLieMorphism WeightFiltrationSplitting)
open finite_scale_index.W (aeval_eq_zero_iff_of_prime_relation bifiltration_and_deriv_compatibility_of_over valuative_differential_condition bounded_presentation_embedding)
open finite_scale_index.polynomial_differentiation_condition_1 (com_124 eval_comp_const com_120 RationalLieEmbedding ModularDivisibilityData)
abbrev Sc := ℕ → ℕ
abbrev InvariantTensorStabilizer := ℂ ≃+* ℂ
abbrev FiniteReductionBounds (r : ℕ) := Matrix (Fin r) (Fin r) ℤ
def scale_predicate_condition (X : Sc → Prop) : Prop := ∀ F, GradedFractionGenerators F → X (mem_succ_of_bounded_iteration F)

section
variable (R : ℕ) {n : ℕ}
def valuation_tuple_equivalent {σ K : Type} [CommRing K] (x : σ → K) : Prop := ∀ i, is_dependent_over_set R (x i)
def WeightedIrreducibilityBounds {σ τ K : Type} [CommRing K] (M : Matrix σ τ K) : Prop := ∀ i j, is_dependent_over_set R (M i j)
def EvenHeightInequalities (L : IntegralLieBracket n) : Prop := ContainsSpecialLinear_1 R ∧ projective_point_field_condition L R
def InvariantLieSubalgebra (U : RootCorootAxioms n) : Prop := U ≤ Submodule.span ℚ {x ∈ U | valuation_tuple_equivalent R x}
def lowering_eq_inv_smul_raising (E : BoundedLieFiltration) : Prop := E ≤ IntermediateField.adjoin ℚ {z ∈ E | is_dependent_over_set R z}
def GermExpressionBound {L : IntegralLieBracket n} {J E r U} {A : FiniteReductionBounds r} (P : ComplexVectorPairData L J E A U) : Prop := lowering_eq_inv_smul_raising R E ∧ ∀ i, valuation_tuple_equivalent R (P.e i) ∧ valuation_tuple_equivalent R (P.f i)
def BasePointFreeForms {L : IntegralLieBracket n} {J E} {ι : Type} [Fintype ι] [DecidableEq ι] (Q : LT.M.SubmoduleLimitModel L J E ι) : Prop :=
  Fintype.card ι ≤ R ∧ valuation_tuple_equivalent R Q.h ∧ ∀ k, WeightedIrreducibilityBounds R (Q.ρ (Pi.single k 1))
variable (D : IsHypersurfacePresentation)
def lie_filtration_relations_condition (E : BoundedLieFiltration) (P : FermionicVacuumRelations D E → Prop) : Prop := HeightGrowthBounds D R ∧ lowering_eq_inv_smul_raising R E ∧ ∃ p : FermionicVacuumRelations D E, P p ∧ ∀ j, GermExpressionBound R (p.P j)
def hypersurface_root_condition (U₀ : RootCorootAxioms D.n) : Prop := InvariantLieSubalgebra R U₀ ∧ Top.CommonFormallyEtaleHypersurfaceChart D U₀ ∧ ∃ E, lie_filtration_relations_condition R D E FermionicVacuumRelations.box_parametrization_principle ∧
  ∃ r ≤ R, r.Prime ∧ 3 < r ∧ WeightFiltrationSplitting r (Module.finrank ℚ U₀) E
def valuation_differential_condition_1 : Prop := HeightGrowthBounds D R ∧ ∃ J ∈ D.X, ∃ (E : _) (r : ℕ) (A : FiniteReductionBounds r) (P : ComplexVectorPairData D.L J E A ⊤), complex_matrix_function_condition E ∧ P.Full_1 ∧ Aᵀ = A ∧ 2 ≤ r ∧ GermExpressionBound R P
def root_coordinate_condition_1 (c : complex_coordinate_condition D.n ℝ) (𝔱 : RootCorootAxioms D.n) : Prop := HeightGrowthBounds D R ∧ integral_matrix_polynomial_bound.ContainsSpecialLinear_1 D c 𝔱 ∧ InvariantLieSubalgebra R 𝔱 ∧ valuation_tuple_equivalent R c
def matrix_pair_coordinate_condition (y : complex_coordinate_condition D.n ℝ) (t : Fin 2 → transform_compatible D.n ℚ) : Prop := polynomial_differentiation_condition_1.CutOutInWeight_1 D y t ∧ valuation_differential_condition_1 R D ∧ valuation_tuple_equivalent R y ∧ ∀ i, IteratedIdealBounds R (t i)
def presentation_transform_compatible (t : transform_compatible D.n ℚ) (H : IsHypersurfacePresentation) (φ : Matrix (Fin D.n) (Fin H.n) ℚ) (c : complex_coordinate_condition D.n ℝ) : Prop := RationalLieEmbedding D t H φ c ∧ HeightGrowthBounds H R ∧ IteratedIdealBounds R φ ∧ valuation_tuple_equivalent R c
variable {D} {m k : ℕ} (ρ : Fin D.n → transform_compatible m ℚ) (ψ a : transform_compatible m ℚ)
def compatible_coordinate_embedding (y : complex_coordinate_condition D.n ℝ) (φ : Matrix (Fin D.n) (Fin k) ℚ) (e : transform_compatible m ℚ) : Prop := polynomial_differentiation_condition_1.EquivariantThetaMap ρ ψ a y φ e ∧ IteratedIdealBounds R e ∧
  ∃ Ψ : transform_compatible m (MvPolynomial (Fin m × Fin m) ℚ), (∀ i j, ZeroFreePolydisc R (Ψ i j)) ∧ ∀ g G : transform_compatible m ℂ, G = Ψ.map (aeval fun i => g i.1 i.2) →
    gᵀ * com_124 ψ * g = com_124 ψ → g * (1 - com_124 e) = 1 - com_124 e → (∀ c ∈ com_120 ρ a φ, com_124 e * c * com_124 e * g = g * (com_124 e * c * com_124 e)) →
    (∀ p ∈ Algebra.adjoin ℂ {com_124 a}, p * p = p → (1 - p + p * g).det = 1) →
    (∀ ζ ∈ Submonoid.closure (spectrum ℂ g), IsOfFinOrder ζ → ζ = 1) → (g = 1 → G = 1) ∧ G * com_124 e = g * com_124 e ∧
      Gᵀ * com_124 ψ * G = com_124 ψ ∧ (∀ c ∈ com_120 ρ a φ, c * G = G * c) ∧ (∀ x, ∃ x', G * eval_comp_const ρ x = eval_comp_const ρ x' * G) ∧
      ∀ x, ∃ x', G * eval_comp_const ρ (com_124 φ *ᵥ x) = eval_comp_const ρ (com_124 φ *ᵥ x') * G
structure BoundedModularDivisibility (y : complex_coordinate_condition D.n ℝ) (z : transform_compatible m ℝ) (t : Fin 2 → transform_compatible D.n ℚ) (e : Fin 2 → transform_compatible m ℚ) : Prop where
  exists_limit_polynomial_system : ModularDivisibilityData ρ ψ a y z t e ∧ matrix_pair_coordinate_condition R D y t
  sz : m ≤ R ∧ (∀ i, IteratedIdealBounds R (ρ i)) ∧ IteratedIdealBounds R ψ ∧ IteratedIdealBounds R a ∧ WeightedIrreducibilityBounds R z ∧ ∀ i, IteratedIdealBounds R (e i)
  sub : ∀ i, ∃ H φ c y' t', presentation_transform_compatible R D (t i) H φ c ∧ matrix_pair_coordinate_condition R H y' t' ∧ ∀ j, ∃ H' φ' c' e', presentation_transform_compatible R H (t' j) H' φ' c' ∧ e' * e i = e' ∧
    (∀ b ∈ com_120 ρ a φ, b * com_124 e' = com_124 e' * b) ∧ compatible_coordinate_embedding R ρ ψ a (aeval_eq_zero_iff_of_prime_relation φ y' + c) (φ * φ') e'
variable (D)
def ValuationPullbackBounds (y : complex_coordinate_condition D.n ℝ) (t : Fin 2 → transform_compatible D.n ℚ) : Prop := ∃ m ρ ψ a z e, BoundedModularDivisibility (m := m) R ρ ψ a y z t e
def has_valuation_pullback_bounds : Prop := ∃ y t, ValuationPullbackBounds R D y t
end
variable (F : Sc)

def intermediate_field_elimination_condition_1 : Prop := ∀ R (σ τ : Type) [Fintype σ] (M : Matrix τ σ ℂ) (b : τ → ℂ) (E : BoundedLieFiltration), ContainsSpecialLinear_1 R → Fintype.card σ ≤ R → WeightedIrreducibilityBounds R M → valuation_tuple_equivalent R b →
  ((∀ i, b i ∈ E ∧ ∀ j, M i j ∈ E) → (∀ x, M *ᵥ x = 0 → x ∈ Submodule.span ℂ {y | M *ᵥ y = 0 ∧ valuation_tuple_equivalent (F R) y ∧ ∀ j, y j ∈ E}) ∧
    ∀ x, M *ᵥ x = b → ∃ y, M *ᵥ y = b ∧ valuation_tuple_equivalent (F R) y ∧ ∀ j, y j ∈ E) ∧
  ∀ x : σ → ℚ, M *ᵥ (fun j => (x j : ℂ)) = b → ∃ y : σ → ℚ, M *ᵥ (fun j => (y j : ℂ)) = b ∧ valuation_tuple_equivalent (F R) y
def rel_101 : Prop := ∀ (D : IsHypersurfacePresentation) R (U V : RootCorootAxioms D.n), EvenHeightInequalities R D.L → (exists_uniform_bound_of_small_sq_integral U ≤ Submodule.span ℂ {x ∈ exists_uniform_bound_of_small_sq_integral U | valuation_tuple_equivalent R x} → InvariantLieSubalgebra (F R) U) ∧
  ((∀ x, ∀ y ∈ U, ad D.L ℚ x *ᵥ y ∈ U) → InvariantLieSubalgebra (F R) U) ∧ (∀ y, D.complex_matrix_function_condition y → valuation_tuple_equivalent R y → InvariantLieSubalgebra (F R) (D.subobject_of_weighted_submodule y)) ∧ (InvariantLieSubalgebra R U → (InvariantLieSubalgebra R V → InvariantLieSubalgebra (F R) (U ⊓ V)) ∧
    InvariantLieSubalgebra (F R) (D.exists_common_valuation_denominator U) ∧ InvariantLieSubalgebra (F R) (D.aev_100 U) ∧ (∀ N, D.subalgebra_compatibility U N → ∃ N' ≤ F R, D.subalgebra_compatibility U N') ∧ (∀ y, D.SmallRangeSequence U y → U ≤ D.exists_common_valuation_denominator U → valuation_tuple_equivalent (F R) y) ∧
    ∃ (m : ℕ) (φ : Matrix (Fin D.n) (Fin m) ℤ), φ.rank = m ∧ WeightedIrreducibilityBounds (F R) φ ∧ ∀ x, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero x ∈ U ↔ ∃ y, x = φ *ᵥ y)
def siegel_family_number_field_valuation_condition : Prop := ∀ (D : IsHypersurfacePresentation) R k N (j : complex_coordinate_condition D.n ℚ →ₗ[ℚ] transform_compatible k ℂ) (v : Fin N → complex_coordinate_condition D.n ℚ), ContainsSpecialLinear_1 R → k ≤ R → N ≤ R → Function.Injective j →
  (∀ x y, j (ad D.L ℚ x *ᵥ y) = j x * j y - j y * j x) → ⊤ ≤ Submodule.span ℚ (Set.range v) → (∀ a, WeightedIrreducibilityBounds R (j (v a))) →
  let Λ := Submodule.span ℤ (Set.range v)
  ∃ (D' : IsHypersurfacePresentation) (β : _) (β' : _), D'.OrderedFamilyIso D β ∧ D.OrderedFamilyIso D' β' ∧ β * β' = 1 ∧ aeval_eq_zero_iff_of_prime_relation β D'.y₀ = D.y₀ ∧ EvenHeightInequalities (F R) D'.L ∧
    (∀ x, WeightedIrreducibilityBounds R (j x) → valuation_tuple_equivalent (F R) (β' *ᵥ x)) ∧ (∀ i, WeightedIrreducibilityBounds (F R) (j (β *ᵥ Pi.single i 1))) ∧
    ((∀ x ∈ Λ, ∀ y ∈ Λ, ad D.L ℚ x *ᵥ y ∈ Λ) → ∀ x, x ∈ Λ ↔ ∃ z, x = β *ᵥ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero z)
def hypersurface_action_compatibility : Prop := ∀ (D D' : IsHypersurfacePresentation) β J E r (A : FiniteReductionBounds r) U (P : ComplexVectorPairData D.L J E A U), D.OrderedFamilyIso D' β →
  ∃ P' : ComplexVectorPairData D'.L (aeval_eq_zero_iff_of_prime_relation β J) E A (U.map β.mulVecLin), P'.μ = P.μ ∧ (P.Full_1 → P'.Full_1) ∧ ∀ i, P'.e i = com_124 β *ᵥ P.e i ∧ P'.f i = com_124 β *ᵥ P.f i

def is_admissible_sequence : Prop := ∀ (D : IsHypersurfacePresentation) R J E r (A : FiniteReductionBounds r) U (P : ComplexVectorPairData D.L J E A U), EvenHeightInequalities R D.L → J ∈ D.X → complex_matrix_function_condition E → GermExpressionBound R P →
  r ≤ D.n ∧ valuation_tuple_equivalent (F R) P.c ∧ InvariantLieSubalgebra (F R) U ∧ (J ∈ derivation_residue_set U → valuation_tuple_equivalent (F R) J)
def mv_polynomial_relation_condition : Prop := ∀ (D : IsHypersurfacePresentation) R J E r (A : FiniteReductionBounds r) U (P : ComplexVectorPairData D.L J E A U) 𝔱 E₀, EvenHeightInequalities R D.L → D.SmallRangeSequence 𝔱 J → D.exists_common_valuation_denominator 𝔱 = 𝔱 → InvariantLieSubalgebra R 𝔱 → lowering_eq_inv_smul_raising R E₀ →
  (∀ a ∈ 𝔱, ∀ i, ∃ l ∈ E₀, ad D.L ℂ (block_mem_lie_algebra_iff (cartier_operator_of_perfect_field a)) *ᵥ P.e i = l • P.e i) →
  ∃ P' : ComplexVectorPairData D.L J E₀ A U, GermExpressionBound (F R) P' ∧ P'.μ = P.μ ∧ ∀ i, ∃ l : ℂ, P'.e i = l • P.e i ∧ P.f i = l • P'.f i
def scale_valuation_restriction_condition : Prop := ∀ (D : IsHypersurfacePresentation) R, HeightGrowthBounds D R → Top.is_admissible_form D → (∃ 𝔱, root_coordinate_condition_1 (F R) D D.y₀ 𝔱) ∧ (∀ 𝔱, integral_matrix_polynomial_bound.ContainsSpecialLinear_1 D D.y₀ 𝔱 → root_coordinate_condition_1 (F R) D D.y₀ 𝔱) ∧
  (∃ E, lie_filtration_relations_condition (F R) D E FermionicVacuumRelations.box_parametrization_principle) ∧ ∀ E (p : FermionicVacuumRelations D E), p.box_parametrization_principle → 0 < D.n → lie_filtration_relations_condition (F R) D E FermionicVacuumRelations.box_parametrization_principle
def local_conjugate_weight_compatibility : Prop := ∀ (D : IsHypersurfacePresentation) R, HeightGrowthBounds D R → PointedDifferentialAlgebra (F R) (· ∈ D.X)
def rational_box_arithmetic_condition : Prop := ∀ (D : IsHypersurfacePresentation) R (O : Set (complex_coordinate_condition D.n ℝ)), HeightGrowthBounds D R → IsOpen O → PointedDifferentialAlgebra R (· ∈ O) → (O ∩ D.X).Nonempty →
  ∃ y ∈ O, ∃ 𝔱, D.SmallRangeSequence 𝔱 y ∧ D.exists_common_valuation_denominator 𝔱 = 𝔱 ∧ InvariantLieSubalgebra (F R) 𝔱 ∧ valuation_tuple_equivalent (F R) y
def matrix_extension_condition_4 : Prop := ∀ (D : IsHypersurfacePresentation) R, HeightGrowthBounds D R → Lie.Isn_100 D.L → ∃ J ∈ D.X, ∃ E r A, complex_matrix_function_condition E ∧ ∃ P : ComplexVectorPairData D.L J E (r := r) A ⊤,
  (∀ σ, integer_weight_condition A (P.μ σ)) ∧ GermExpressionBound (F R) P ∧ valuation_tuple_equivalent (F R) J
def derivation_bound_principle (Q : ∀ (D : IsHypersurfacePresentation) (E : BoundedLieFiltration) {r : ℕ} (A : FiniteReductionBounds r), ComplexVectorPairData D.L D.y₀ E A ⊤ → ℕ → Prop) : Prop :=
  ∀ (D : IsHypersurfacePresentation) E r (A : FiniteReductionBounds r) (P : ComplexVectorPairData D.L D.y₀ E A ⊤) R, HeightGrowthBounds D R → complex_matrix_function_condition E → GermExpressionBound R P → Q D E A P R
def number_field_mv_polynomial_condition : Prop := derivation_bound_principle fun D E _ A P R => P.Full_1 → ∀ (σ₀ : InvariantTensorStabilizer) i, ∃ J ∈ D.X, ∃ P' : ComplexVectorPairData D.L J E A ⊤, P'.Full_1 ∧ GermExpressionBound (F R) P' ∧ valuation_tuple_equivalent (F R) J ∧
  (∀ j, P'.μ σ₀ j = P.μ σ₀ j - A j i * P.μ σ₀ i) ∧ ∀ σ, ¬ LT.A.PadicComplexValuation E σ σ₀ → P'.μ σ = P.μ σ
def valuation_subring_extension_condition : Prop := derivation_bound_principle fun D E r A P R => P.Full_1 → ∀ μ : InvariantTensorStabilizer → Fin r → ℤ, (∀ σ, complex_parameter_condition_1 A (P.μ σ) (μ σ)) →
  (∀ σ σ', (∀ a ∈ E, σ' a = star (σ a)) → μ σ' = -μ σ) → ∃ J ∈ D.X, ∃ P' : ComplexVectorPairData D.L J E A ⊤, P'.Full_1 ∧ P'.μ = μ ∧ GermExpressionBound (F R) P' ∧ valuation_tuple_equivalent (F R) J
def valuation_extension_of_residue_and_polynomial : Prop := ∀ F, GradedFractionGenerators F → number_field_mv_polynomial_condition F → valuation_subring_extension_condition (derivation_finset_prod (mem_succ_of_bounded_iteration F))
def intermediate_field_matrix_condition_4 : Prop := derivation_bound_principle fun D E' _ A P' R => ∀ E, complex_matrix_function_condition E → E' ≤ E → lowering_eq_inv_smul_raising R E → ∃ (D' : IsHypersurfacePresentation) (φ : Matrix (Fin D'.n) (Fin D.n) ℤ), HeightGrowthBounds D' (F R) ∧
  WeightedIrreducibilityBounds (F R) φ ∧ TaggedMatrixPreservation D'.L D.L φ ∧ D'.y₀ = graph_coordinates φ *ᵥ D.y₀ ∧
  (⊤ ≤ Submodule.span ℚ {v | ∃ ω ∈ W.matrix_sequence_congruence D', ∃ x, v = ω *ᵥ φ.map (Int.cast : ℤ → ℚ) *ᵥ x}) ∧
  ∃ P : ComplexVectorPairData D'.L D'.y₀ E A ⊤, P.Full_1 ∧ P.μ = P'.μ ∧ GermExpressionBound (F R) P
def intermediate_field_polynomial_condition_22 : Prop := derivation_bound_principle fun D E r A P R => Lie.Ab A (Set.range P.μ) → ∃ s : Finset (Fin r → ℤ), s.Nonempty ∧ ∃ Q : LT.M.SubmoduleLimitModel D.L D.y₀ E s, BasePointFreeForms (F R) Q
def hypersurface_size_condition_2 : Prop := derivation_bound_principle fun D E _ A P R => D.y₀ ≠ 0 → Lie.Ab A (Set.range P.μ) → ∃ D' α, AffineLieMorphism D D' α 0 ∧ IteratedIdealBounds (F R) α ∧ lie_filtration_relations_condition (F R) D' E fun _ => True
def matrix_growth_condition_1 : Prop := derivation_bound_principle fun D _ _ A P R => D.y₀ = 0 ∨ Lie.Ab A (Set.range P.μ) → ∃ g ≤ F R, ∃ m ≤ F R, ∃ c : Sym_100.SeparatingFormFamily D.L D.y₀ g m,
  (∀ i, IteratedIdealBounds (F R) (c.ρ i)) ∧ (∀ i, IteratedIdealBounds (F R) (c.z i)) ∧ valuation_tuple_equivalent (F R) c.t

def parabolic_automorphism_condition : Prop := ∀ (D H : IsHypersurfacePresentation) R (φ : Matrix (Fin D.n) (Fin H.n) ℚ) y, EvenHeightInequalities R D.L → φ.rank = H.n →
  (∀ x, φ * ad H.L ℚ x = ad D.L ℚ (φ *ᵥ x) * φ) → InvariantLieSubalgebra R (LinearMap.range φ.mulVecLin) → valuation_tuple_equivalent R y → ad D.L ℝ (y - aeval_eq_zero_iff_of_prime_relation φ H.y₀) * exists_positive_trace_ratio φ = 0 →
  ∃ (H' : IsHypersurfacePresentation) (β : _) (φ' : Matrix (Fin D.n) (Fin H'.n) ℤ), H'.OrderedFamilyIso H β ∧ aeval_eq_zero_iff_of_prime_relation β H'.y₀ = H.y₀ ∧ HeightGrowthBounds H' (F R) ∧ WeightedIrreducibilityBounds (F R) φ' ∧
    φ'.map (Int.cast : ℤ → ℚ) = φ * β ∧ ∀ x, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero x ∈ LinearMap.range φ.mulVecLin ↔ ∃ z, x = φ' *ᵥ z
def polynomial_method_hypothesis : Prop := ∀ (D : IsHypersurfacePresentation) R, HeightGrowthBounds D R → ∃ m ≤ F R, ∃ (H : Fin m → IsHypersurfacePresentation) (π : ∀ j, Matrix (Fin (H j).n) (Fin D.n) ℚ),
  (∀ j, Lie.Isn_100 (H j).L ∧ (H j).y₀ ≠ 0 ∧ D.Hom (H j) (π j) ∧ (π j).rank = (H j).n ∧ HeightGrowthBounds (H j) (F R) ∧ IteratedIdealBounds (F R) (π j)) ∧
    ∀ x, (∀ j, π j *ᵥ x = 0) → ∀ y ∈ D.X, ad D.L ℝ y *ᵥ cartier_operator_of_perfect_field x = 0
def intermediate_field_valuation_condition_22 : Prop := ∀ R m (H : Fin m → IsHypersurfacePresentation), ContainsSpecialLinear_1 R → m ≤ R → (∀ j, HeightGrowthBounds (H j) R) → ∃ (D : IsHypersurfacePresentation) (ι : ∀ j, Matrix (Fin D.n) (Fin (H j).n) ℚ),
  HeightGrowthBounds D (F R) ∧ (∀ j, IteratedIdealBounds (F R) (ι j)) ∧ D.y₀ = ∑ j, exists_positive_trace_ratio (ι j) *ᵥ (H j).y₀ ∧
  (∀ j x, ι j * ad (H j).L ℚ x = ad D.L ℚ (ι j *ᵥ x) * ι j ∧ ∀ i, i ≠ j → ad D.L ℚ (ι j *ᵥ x) * ι i = 0) ∧
  Function.Bijective (fun x : ∀ j, complex_coordinate_condition (H j).n ℚ => ∑ j, ι j *ᵥ x j) ∧
  (∀ y : ∀ j, complex_coordinate_condition (H j).n ℝ, ∑ j, exists_positive_trace_ratio (ι j) *ᵥ y j ∈ D.X ↔ ∀ j, y j ∈ (H j).X) ∧
  ∀ E, complex_matrix_function_condition E → (∀ j, ∃ p : FermionicVacuumRelations (H j) E, p.box_parametrization_principle) → ∃ p : FermionicVacuumRelations D E, p.box_parametrization_principle
def eventual_linear_change_height_criterion : Prop := ∀ R (s : Finset BoundedLieFiltration) n, ContainsSpecialLinear_1 R → n ≤ R → (∀ E ∈ s, complex_matrix_function_condition E ∧ lowering_eq_inv_smul_raising R E) → ∃ r ≤ F R, ∃ E, r.Prime ∧ 3 < r ∧ complex_matrix_function_condition E ∧ lowering_eq_inv_smul_raising (F R) E ∧
  WeightFiltrationSplitting r n E ∧ ∀ E' ∈ s, E' ≤ E ∧ n * Module.finrank ℚ E' ≤ Module.finrank ℚ E
def absolute_value_extension_condition : Prop := ∀ (D : IsHypersurfacePresentation) R, HeightGrowthBounds D R → ∃ D' α z U₀, AffineLieMorphism D D' α z ∧ hypersurface_root_condition (F R) D' U₀ ∧ IteratedIdealBounds (F R) α ∧ valuation_tuple_equivalent (F R) z ∧
  ∀ y ∈ D.X, exists_positive_trace_ratio α *ᵥ y + z ∈ derivation_residue_set U₀
def absolute_value_extension_of_ultraproduct : Prop := ∀ F, GradedFractionGenerators F → is_admissible_sequence F → scale_valuation_restriction_condition F → matrix_extension_condition_4 F → valuation_subring_extension_condition F → intermediate_field_matrix_condition_4 F → hypersurface_size_condition_2 F → parabolic_automorphism_condition F → polynomial_method_hypothesis F → intermediate_field_valuation_condition_22 F → eventual_linear_change_height_criterion F → absolute_value_extension_condition (mem_succ_of_bounded_iteration F)
def matrix_extension_hypothesis : Prop := ∀ (D : IsHypersurfacePresentation) R, valuative_differential_condition D → polynomial_differentiation_condition_1.ContainsSpecialLinear_1 D → valuation_differential_condition_1 R D → ∃ y t m ϱ ψ a z e, BoundedModularDivisibility (D := D) (m := m) (F R) ϱ ψ a y z t e ∧
  (bifiltration_and_deriv_compatibility_of_over ψ * NormedSpace.exp ((Real.pi / 2) • bounded_affine_hypersurface_realization.automorphy_factor_norm_bounds ϱ z y)).PosDef ∧ ∃ q : ℚ, 0 < q ∧ is_dependent_over_set (F R) q ∧ ∀ i, ∀ y ∈ D.X, aeval_eq_zero_iff_of_prime_relation (t i) y = y →
    ∀ v ∈ D.pp y, aeval_eq_zero_iff_of_prime_relation (t i) v = v → ((∑ k, v k • bifiltration_and_deriv_compatibility_of_over (ϱ k)) ^ 2 * bifiltration_and_deriv_compatibility_of_over (e i)).trace = q * (v ⬝ᵥ scaled_mul_mem_filtration D.L ℝ *ᵥ v)
def exists_bounded_embedding_with_ideal_bounds : Prop := ∀ (D₁ : IsHypersurfacePresentation) R, HeightGrowthBounds D₁ R → valuative_differential_condition D₁ → (¬ ∃ g m, Nonempty (Sym_100.SeparatingFormFamily D₁.L D₁.y₀ g m)) →
  ∃ (D : IsHypersurfacePresentation) (ι : Matrix (Fin D.n) (Fin D₁.n) ℚ), ∃ X ≤ F R, hypersurface_root_condition (F R) D (LinearMap.range ι.mulVecLin) ∧ has_valuation_pullback_bounds (F R) D ∧ bounded_presentation_embedding D₁ D ι 1 X ∧ IteratedIdealBounds (F R) ι
def scale_polynomial_condition : Prop := ∀ F, GradedFractionGenerators F → matrix_extension_condition_4 F → valuation_subring_extension_condition F → intermediate_field_matrix_condition_4 F → eventual_linear_change_height_criterion F → matrix_extension_hypothesis F → exists_bounded_embedding_with_ideal_bounds (mem_succ_of_bounded_iteration F)
def arithmetic_valuation_hypothesis_1 : Prop := ∀ R D U₀, hypersurface_root_condition R D U₀ → ∃ r₀ ≤ R, ∃ _ : Fact r₀.Prime, 2 < r₀ ∧ ∀ y ∈ D.X, y ∈ derivation_residue_set U₀ → MatrixReduction.WeightedIrreducibilityBounds D r₀ y

def repeated_block_matrix : Prop := ∀ D c 𝔱 R, root_coordinate_condition_1 R D c 𝔱 → (∀ U, integral_matrix_polynomial_bound.root_coroot_compatibility c 𝔱 U → InvariantLieSubalgebra (F R) U) ∧ {U | integral_matrix_polynomial_bound.root_coroot_compatibility c 𝔱 U}.ncard ≤ F R ∧
  ∃ e : Module.Basis (Fin D.n) ℂ (complex_coordinate_condition D.n ℂ), (∀ i, valuation_tuple_equivalent (F R) (e i)) ∧ ∀ i, (∀ h ∈ exists_uniform_bound_of_small_sq_integral 𝔱, ∃ l : ℂ, ad D.L ℂ h *ᵥ e i = l • e i) ∧
    ∀ g : transform_compatible D.n ℂ, (∀ x, g * ad D.L ℂ x = ad D.L ℂ (g *ᵥ x) * g) → (∀ h ∈ exists_uniform_bound_of_small_sq_integral 𝔱, g *ᵥ h = h) → ∃ l : ℂ, g *ᵥ e i = l • e i
end PolynomialMethods.prime_finset_condition_6
