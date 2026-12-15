import P.ValuationParameterIff_M45628
import P.RationalSymplecticTransport_M64438
import P.ExistsLimitPolynomialSystem_M02621

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.prime_finset_condition_6
open finite_scale_index Matrix MvPolynomial Finset
open finite_scale_index.Lie (ComplexVectorPairData complex_matrix_function_condition)
open finite_scale_index.Top (BoundedLieFiltration AffineLieMorphism)
open finite_scale_index.W (aeval_eq_zero_iff_of_prime_relation valuative_differential_condition bounded_presentation_embedding)
open finite_scale_index.polynomial_differentiation_condition_1 (com_124)
open finite_scale_index.LT.M (NormalLevelSubgroup)
def domain_vector_condition (F G : Sc) : Prop := GradedFractionGenerators F ∧ ∀ R, mem_succ_of_bounded_iteration F R ≤ G R
def LocalSubgroupData (F G : Sc) : Prop := GradedFractionGenerators F ∧ ∀ R, derivation_finset_prod (mem_succ_of_bounded_iteration F) R ≤ G R
variable (F : Sc)
def intermediate_field_continuity_condition_3 : Prop := ∀ R (σ : Type) [Fintype σ] [DecidableEq σ], ContainsSpecialLinear_1 R → Fintype.card σ ≤ R → (∀ (𝓔 : Set (MvPolynomial σ ℂ)) x, (∀ P ∈ 𝓔, ZeroFreePolydisc R P) →
  {y | ∀ P ∈ 𝓔, eval y P = 0}.Countable → (∀ P ∈ 𝓔, eval x P = 0) → valuation_tuple_equivalent (F R) x) ∧
  ∀ (M : Matrix σ σ ℂ) (l : ℂ) x, WeightedIrreducibilityBounds R M → x ≠ 0 → M *ᵥ x = l • x → is_dependent_over_set (F R) l
def prime_power_window_extension_condition : Prop := ∀ R (E : BoundedLieFiltration), ContainsSpecialLinear_1 R → lowering_eq_inv_smul_raising R E → FiniteDimensional ℚ E ∧ Module.finrank ℚ E ≤ F R ∧
  (∃ K : NormalLevelSubgroup E, K.d ≤ F R ∧ valuation_tuple_equivalent (F R) K.a ∧ valuation_tuple_equivalent (F R) K.b) ∧
  (∀ (K : NormalLevelSubgroup E) (w : Fin K.d → ℝ), (∀ t, ∀ x ∈ E, (K.s t x).im = 0) → (∀ t, w t ≠ 0) → ∃ x ∈ E, is_dependent_over_set (F R) x ∧ ∀ t, 0 < w t * (K.s t x).re) ∧
  (complex_matrix_function_condition E → (∀ E' : BoundedLieFiltration, (∀ x, x ∈ E' ↔ x ∈ E ∧ star x = x) → lowering_eq_inv_smul_raising (F R) E') ∧
    (∃ α ∈ E, is_dependent_over_set (F R) α ∧ star α = -α ∧ ∀ σ τ : InvariantTensorStabilizer, σ α = τ α → ∀ x ∈ E, σ x = τ x) ∧
    ∃ θ ∈ E, is_dependent_over_set (F R) θ ∧ IsIntegral ℤ θ ∧ star θ = θ ∧ (∀ σ ρ : InvariantTensorStabilizer, σ θ = ρ θ → LT.A.PadicComplexValuation E σ ρ) ∧
      ∃ T : Finset InvariantTensorStabilizer, #T ≤ F R ∧ (∀ ρ : InvariantTensorStabilizer, ∃ σ ∈ T, σ θ = ρ θ) ∧ ∀ σ ∈ T, ∀ ρ ∈ T, σ θ = ρ θ → σ = ρ)
def integral_polynomial_principle : Prop := ∀ (D : IsHypersurfacePresentation) 𝔱 y, D.SmallRangeSequence 𝔱 y → D.exists_common_valuation_denominator 𝔱 = 𝔱 →
  let W := fun (l : complex_coordinate_condition D.n ℚ → ℂ) (x : complex_coordinate_condition D.n ℂ) => ∀ a ∈ 𝔱, ad D.L ℂ (block_mem_lie_algebra_iff (cartier_operator_of_perfect_field a)) *ᵥ x = l a • x
  (∀ x, W 0 x ↔ x ∈ exists_uniform_bound_of_small_sq_integral 𝔱) ∧ ⊤ ≤ Submodule.span ℂ {x | ∃ l, W l x} ∧ ∀ l x, W l x → x ≠ 0 → (∀ a ∈ 𝔱, star (l a) = -l a) ∧
    (x ∉ exists_uniform_bound_of_small_sq_integral 𝔱 → ∀ x', W l x' → ∃ c : ℂ, x' = c • x)
def valuation_tuple_of_ad_cube_eq_neg : Prop := ∀ (D : IsHypersurfacePresentation) R (U : RootCorootAxioms D.n), EvenHeightInequalities R D.L → InvariantLieSubalgebra R U → U ≤ D.exists_common_valuation_denominator U → ∀ x ∈ exists_uniform_bound_of_small_sq_integral U, ad D.L ℂ x ^ 3 = -ad D.L ℂ x → valuation_tuple_equivalent (F R) x
def integral_multivariate_polynomial_condition_2 : Prop := ∀ n m (L : IntegralLieBracket n) (L' : IntegralLieBracket m) (α : Matrix (Fin m) (Fin n) ℚ) J J' E r (A : FiniteReductionBounds r) U (P : ComplexVectorPairData L J E A U),
  (∀ x, α * ad L ℚ x = ad L' ℚ (α *ᵥ x) * α) → exists_positive_trace_ratio α * ad L ℝ J = ad L' ℝ J' * exists_positive_trace_ratio α → (∀ i, com_124 α *ᵥ P.e i ≠ 0) → ∀ U', U.map α.mulVecLin = U' →
  ∃ P' : ComplexVectorPairData L' J' E A U', P'.μ = P.μ ∧ (P.Full_1 → P'.Full_1) ∧ ∀ i, P'.e i = com_124 α *ᵥ P.e i ∧ P'.f i = com_124 α *ᵥ P.f i
def integral_polynomial_condition_21 : Prop := ∀ (D H : IsHypersurfacePresentation) R (φ : Matrix (Fin D.n) (Fin H.n) ℚ) y, EvenHeightInequalities R D.L → φ.rank = H.n →
  (∀ x, φ * ad H.L ℚ x = ad D.L ℚ (φ *ᵥ x) * φ) → InvariantLieSubalgebra R (LinearMap.range φ.mulVecLin) → valuation_tuple_equivalent R y → ad D.L ℝ (y - aeval_eq_zero_iff_of_prime_relation φ H.y₀) * exists_positive_trace_ratio φ = 0 →
  ∃ (H' : IsHypersurfacePresentation) (β : _) (β' : _) (φ' : Matrix (Fin D.n) (Fin H'.n) ℤ), H'.OrderedFamilyIso H β ∧ H.OrderedFamilyIso H' β' ∧ β * β' = 1 ∧ β' * β = 1 ∧ aeval_eq_zero_iff_of_prime_relation β H'.y₀ = H.y₀ ∧
    HeightGrowthBounds H' (F R) ∧ WeightedIrreducibilityBounds (F R) φ' ∧ φ'.map (Int.cast : ℤ → ℚ) = φ * β ∧ ∀ x, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero x ∈ LinearMap.range φ.mulVecLin ↔ ∃ z, x = φ' *ᵥ z
def bounded_lie_direct_sum_decomposition : Prop := ∀ R m (H : Fin m → IsHypersurfacePresentation), ContainsSpecialLinear_1 R → m ≤ R → (∀ j, HeightGrowthBounds (H j) R) → ∃ D ι π, Top.U.LieDirectSumDecomposition D H ι π ∧ HeightGrowthBounds D (F R) ∧
  ∀ j, IteratedIdealBounds (F R) (ι j) ∧ IteratedIdealBounds (F R) (π j)
def integral_polynomial_presentation : Prop := derivation_bound_principle fun D E _ A P R => D.y₀ ≠ 0 → Lie.Ab A (Set.range P.μ) → ∃ D' α, AffineLieMorphism D D' α 0 ∧ IteratedIdealBounds (F R) α ∧ HeightGrowthBounds D' (F R) ∧
  ∃ r', 2 ≤ r' ∧ ∃ P' : ComplexVectorPairData D'.L D'.y₀ E (CartanMatrix.A r') ⊤, P'.Full_1 ∧ (∃ σ, P'.μ σ ≠ 0) ∧ GermExpressionBound (F R) P'
def root_coroot_compatible_card_bound : Prop := repeated_block_matrix F ∧ ∀ D c 𝔱 R, root_coordinate_condition_1 R D c 𝔱 → {U | integral_matrix_polynomial_bound.root_coroot_compatibility c 𝔱 U}.encard ≤ F R
open finite_scale_index.bounded_affine_hypersurface_realization hiding WeightedIrreducibilityBounds ValuationPullbackBounds in
def weighted_column_valuation_pullback : Prop := field_tower_derivation_property fun {r} A 𝓜 ϖ s E h ν 𝔪 => ∀ R I I' β π, ContainsSpecialLinear_1 R → r ≤ R → #s ≤ R → valuation_tuple_equivalent R h → OrthogonalParitySystem A 𝓜 I I' β → ∃ K K', WeightedIrreducibilityBounds (F R) K ∧
  WeightedIrreducibilityBounds (F R) K' ∧ (∀ I₁, I ⊆ I₁ → WeightedUnitaryPair E h ν (𝔪 I₁) K K') ∧ (∀ C, FilteredCoefficientConditions (𝔪 I) C → C * K = K * C) ∧ lift_residue_array ν (𝔪 I) (fun i => bounded_lattice_pairs_of_mem s (I' i) (π i)) K K' ∧
  ∀ col, WeightedColumnData A 𝓜 ϖ s col I' β π → bounded_affine_hypersurface_realization.ValuationPullbackBounds (fun i => bounded_lattice_pairs_of_mem s (I' i) (π i)) K'
def bounded_hypersurface_condition (R : ℕ) (D : IsHypersurfacePresentation) : Prop := ∃ g ≤ R, ∃ m ≤ R, ∃ c : Sym_100.SeparatingFormFamily D.L D.y₀ g m, (∀ i, IteratedIdealBounds R (c.ρ i)) ∧ (∀ i, IteratedIdealBounds R (c.z i)) ∧ valuation_tuple_equivalent R c.t
def hypersurface_bound_of_invariant_family : Prop := exists_bounded_embedding_with_ideal_bounds F ∧ ∀ (D : IsHypersurfacePresentation) R, HeightGrowthBounds D R → valuative_differential_condition D → (∃ g m, Nonempty (Sym_100.SeparatingFormFamily D.L D.y₀ g m)) → bounded_hypersurface_condition (F R) D
end PolynomialMethods.prime_finset_condition_6
