import P.SeparatingFormFamily_M91941
import P.ExistsIntermediateFieldWithIndepGenera_M33801
import P.FgAdjoinAndIsTranscendenceBasis_M38759

set_option autoImplicit false
noncomputable section
namespace UniformBounds_1
open IntermediateField GT ValuedFieldExtensions_6 ValuedFieldExtensions_3.DifferentialGeneratingSystem.J Submodule Set
section differential_membership_iff
variable {k K σ ι : Type} [Field k] [Field K] [Algebra k K] [Fintype σ] [DecidableEq σ]
structure OrthogonalTripotentDecomposition (z : σ → K) (D : σ → Derivation k K K) : Prop where
  fg : (⊤ : IntermediateField k K).FG
  tb : IsTranscendenceBasis k z
  dual : ∀ a b, D a (z b) = if a = b then 1 else 0
def EtaleSolution (D : σ → Derivation k K K) (O : ValuationSubring K) (m : ℕ) (g : K) (γ : O.ValueGroup) : Prop :=
  ∃ u : σ → K, (∀ i, u i ∈ O) ∧ O.valuation g ≤ γ * O.valuation (eval_complexity_bound D u) ^ m
variable (k) in
def DualDerivationBasis (O : ValuationSubring K) : Prop := IsDiscreteValuationRing O ∧ Over k O
def PairedRepresentationBounds (D : σ → Derivation k K K) (m : ℕ) (w : ∀ O : ValuationSubring K, O.ValueGroup) (g : K) : Prop := ∀ O, DualDerivationBasis k O → EtaleSolution D O m g (w O)
def ht [Fintype ι] (b : ι → K) (O : ValuationSubring K) : O.ValueGroup := max 1 (sup_coordinate_valuation O b)
variable (k) in
def is_valuation_minimal (O : ValuationSubring K) (u : σ → K) (i : σ) : Prop := IsTranscendenceBasis k u ∧ O.valuation (u i) < 1 ∧
  ∀ P : MvPolynomial σ k, P ≠ 0 → i ∉ P.vars → O.valuation (MvPolynomial.aeval u P) = 1
def siegel_uniformization_1 (O : ValuationSubring K) (π : K) : Prop := π ≠ 0 ∧ O.valuation π < 1 ∧ ∀ a, O.valuation a < 1 → O.valuation a ≤ O.valuation π
def weighted_witt_matrix_condition (δ : K → K) (O : ValuationSubring K) (S : Set K) : Prop := ∀ a ∈ S, a ∈ O → δ a ∈ O
def SplitInvariantFrame (O : ValuationSubring K) (θ : K) (χ : Polynomial k) : Prop := χ.Monic ∧ Polynomial.aeval θ χ = 0 ∧
  (∀ n, algebraMap k K (χ.coeff n) ∈ O) ∧ O.valuation (Polynomial.aeval θ χ.derivative) = 1
variable (k K) in
def TorusCoordinateRealization : Prop := ∀ S : Finset K, Nonempty (Algebra.adjoin k (S : Set K) →ₐ[k] k)
def IndependentTriple (F : Type) {L : Type} [Field F] [Field L] [Algebra F L] [Algebra k L] (j : K →ₐ[k] L) : Prop :=
  adjoin F (range j) = ⊤ ∧ Algebra.trdeg F L = Algebra.trdeg k K
end differential_membership_iff
abbrev extension_valuation_condition (k K : Type) [Field k] [Field K] [Algebra k K] : Prop := (⊤ : IntermediateField k K).FG
def lie_valuation_induction (p : ∀ (k K : Type) [Field k] [Field K] [Algebra k K], Prop) : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K], p k K
def universal_height_condition (p : ∀ (k K σ : Type) [Field k] [Field K] [Algebra k K] [Fintype σ] [DecidableEq σ], Prop) : Prop :=
  lie_valuation_induction fun k K _ _ _ => extension_valuation_condition k K → ∀ (σ : Type) [Fintype σ] [DecidableEq σ], p k K σ
def uniform_local_cover_condition (p : ∀ (k K σ : Type) [Field k] [Field K] [Algebra k K] [Fintype σ] [DecidableEq σ], (σ → K) → (σ → Derivation k K K) → Prop) : Prop :=
  universal_height_condition fun k K σ _ _ _ _ _ => ∀ z D, OrthogonalTripotentDecomposition z D → p k K σ z D
def valuative_chart_principle (p : ∀ (k F L K : Type) [Field k] [Field F] [Field L] [Field K] [Algebra k F] [Algebra F L] [Algebra k L] [Algebra k K], (K →ₐ[k] L) → Prop) : Prop :=
  PrimeFamilyCompatibility fun k F L _ _ _ _ _ _ => ∀ (K : Type) [Field K] [Algebra k K] j, p k F L K j

def dehomogenization_coeff_spec_1 : Prop := universal_height_condition fun k K σ _ _ _ _ _ => ∀ z : σ → K, IsTranscendenceBasis k z → (∃! D, OrthogonalTripotentDecomposition (k := k) z D) ∧
  ∀ z' D, OrthogonalTripotentDecomposition (k := k) z' D → eval_complexity_bound D z ≠ 0 ∧ ∀ D', OrthogonalTripotentDecomposition (k := k) z D' → ∀ u, eval_complexity_bound D u = eval_complexity_bound D z * eval_complexity_bound D' u
def valuation_minimal_transcendence_basis_criterion : Prop := universal_height_condition fun k K σ _ _ _ _ _ => ∀ O (u : σ → K) i, is_valuation_minimal k O u i → DualDerivationBasis k O ∧ (∀ j, u j ∈ O) ∧ (∃ π, siegel_uniformization_1 O π) ∧ (∀ π, siegel_uniformization_1 O π → is_valuation_minimal k O (Function.update u i π) i) ∧
  (∀ D, OrthogonalTripotentDecomposition (k := k) u D → ∀ z : σ → K, O.valuation (eval_complexity_bound D z * u i) ≤ ∏ j, O.valuation (z j) ∧ ((∀ j, z j ∈ O) → O.valuation (eval_complexity_bound D z * u i) < 1)) ∧
  ∀ (S : Type) [Field S] [Algebra k S] (φ : O →+* S) (w : {j // j ≠ i} → S), Function.Surjective φ → IsLocalHom φ →
    (∀ c : k, ∃ h, φ ⟨algebraMap k K c, h⟩ = algebraMap k S c) → (∀ j, ∃ h, φ ⟨u j.1, h⟩ = w j) → extension_valuation_condition k S ∧ IsTranscendenceBasis k w
def valuation_comparison_principle_1 : Prop := uniform_local_cover_condition fun k K σ _ _ _ _ _ _ D => ∀ O, DualDerivationBasis k O → (∀ a, EtaleSolution D O 1 a 1) ∨ ∃ (u : σ → K) (i : σ), is_valuation_minimal k O u i ∧ siegel_uniformization_1 O (u i)
def differential_measure_bound_by_function : Prop := lie_valuation_induction fun k K _ _ _ => ∀ (O : ValuationSubring K) θ (χ : Polynomial k) (δ : Derivation ℤ K K), SplitInvariantFrame O θ χ →
  weighted_witt_matrix_condition δ O (range (algebraMap k K)) → weighted_witt_matrix_condition δ O (adjoin k {θ})
def theta_integrality_condition : Prop := universal_height_condition fun k K σ _ _ _ _ _ => ∀ O (u : σ → K) i, is_valuation_minimal k O u i → (∃ h, IsIntegral (O.comap (algebraMap (adjoin k (range u)) K)) h ∧ O.valuation h = 1 ∧
    ∀ O', is_valuation_minimal k O' u i → O' = O ∨ O'.valuation h < 1) ∧
  (siegel_uniformization_1 O (u i) → ∃ (θ : K) (χ : Polynomial (adjoin k (range u))), adjoin (adjoin k (range u)) {θ} = ⊤ ∧ SplitInvariantFrame O θ χ)
def coordinate_ratio_analyticity_and_matrix_ode : Prop := universal_height_condition fun k K σ _ _ _ _ _ => ∀ O (u : σ → K) i (δ : Derivation ℤ K K), is_valuation_minimal k O u i → siegel_uniformization_1 O (u i) →
  weighted_witt_matrix_condition δ O (range (algebraMap k K) ∪ range u) → weighted_witt_matrix_condition δ O univ
def etale_solution_closure_laws : Prop := uniform_local_cover_condition fun k K σ _ _ _ _ _ z D => ∀ O, DualDerivationBasis k O → EtaleSolution D O 1 1 (ht z O ^ (2 * Fintype.card σ)) ∧
  (∀ (u : σ → K) i m g γ, is_valuation_minimal k O u i → siegel_uniformization_1 O (u i) → (EtaleSolution D O m g γ ↔ O.valuation g ≤ γ * O.valuation (eval_complexity_bound D u) ^ m)) ∧
  ∀ m g γ, EtaleSolution D O m g γ → (∀ g', EtaleSolution D O m g' γ → EtaleSolution D O m (g + g') γ) ∧ (∀ m' g' γ', EtaleSolution D O m' g' γ' → EtaleSolution D O (m + m') (g * g') (γ * γ')) ∧
    ∀ a γ', O.valuation a * γ ≤ γ' → EtaleSolution D O m (a * g) γ'
def intermediate_field_continuity_condition_4 : Prop := valuative_chart_principle fun k F L K _ _ _ _ _ _ _ _ j => ∀ (σ τ : Type) [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ] (z : σ → K) D (y : τ → L) D',
  OrthogonalTripotentDecomposition (k := k) z D → OrthogonalTripotentDecomposition (k := F) y D' → Algebra.IsAlgebraic (adjoin F (range j)) L →
    ∃ φ ≠ 0, ∀ O, DualDerivationBasis F O → ∀ u, (∀ i, j (u i) ∈ O) → EtaleSolution D' O 1 (φ * j (eval_complexity_bound D u)) 1
def siegel_family_number_field_valuation_condition : Prop := PrimeFamilyCompatibility fun k F L _ _ _ _ _ _ => ∀ (σ τ : Type) [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ] (z : σ → L) D D' (e : τ ↪ σ),
  OrthogonalTripotentDecomposition (k := k) z D → OrthogonalTripotentDecomposition (k := F) (z ∘ e) D' → (∀ i ∉ range e, z i ∈ range (algebraMap F L)) →
    (∀ i a, D (e i) a = D' i a) ∧ ∀ O, DualDerivationBasis F O → ∀ m g γ, EtaleSolution D O m g γ ↔ EtaleSolution D' O m g γ
def multivariate_polynomial_condition_14 : Prop := lie_valuation_induction fun k K _ _ _ => ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (z : ι → K) (x : κ → K), (∀ i, IsAlgebraic (adjoin k (range z)) (x i)) →
  ∃ d ≠ 0, ∃ l, ∀ O : ValuationSubring K, Over k O → O.valuation d * ht x O ≤ ht z O ^ l
def eventual_linear_change_height_criterion : Prop := uniform_local_cover_condition fun k K _ _ _ _ _ _ _ D => ∀ (ι : Type) [Fintype ι] (x : ι → K), (GeneralType_1 k K → ∃ m > 0, ∃ g ≠ 0, PairedRepresentationBounds D m (fun O => (ht x O)⁻¹) g) ∧
  (Algebra.IsAlgebraic (adjoin k (range x)) K → ∀ m > 0, ∀ g ≠ 0, PairedRepresentationBounds D m (fun O => (ht x O)⁻¹) g → GeneralType_1 k K)
def parabolic_automorphism_condition : Prop := valuative_chart_principle fun k F L K _ _ _ _ _ _ _ _ j => GeneralType_1 k K → extension_valuation_condition F L → Algebra.IsAlgebraic (adjoin F (range j)) L → GeneralType_1 F L
def matrix_descent_1 : Prop := lie_valuation_induction fun K L _ _ _ => Algebra.IsAlgebraic K L → ∀ g ≠ (0 : L), ∃ e > 0, ∃ N ≠ (0 : K), ∀ (h_loc_21430 : ValuationSubring K) (a : K),
  (∀ O : ValuationSubring L, O.comap (algebraMap K L) = h_loc_21430 → O.valuation g ≤ O.valuation (algebraMap K L a)) → h_loc_21430.valuation N ≤ h_loc_21430.valuation a ^ e
def scalar_extension_hypothesis : Prop := PrimeFamilyCompatibility fun k K L _ _ _ _ _ _ => ∀ (σ ι κ : Type) [Fintype σ] [DecidableEq σ] [Fintype ι] [Fintype κ] (z : σ → L) D (x : κ → K) M (w : Fin M → ι → K) g,
  OrthogonalTripotentDecomposition (k := k) z D → Algebra.IsAlgebraic (adjoin k (range x)) K → Algebra.IsAlgebraic K L → 0 < M → g ≠ 0 →
  (∀ l, ∃ (θ : L) (χ : Polynomial K), adjoin K {θ} = ⊤ ∧ ∀ O, Over k O → (∀ i, algebraMap K L (w l i) ∈ O) → SplitInvariantFrame O θ χ) →
  PairedRepresentationBounds D M (fun O => (ht (algebraMap K L ∘ x) O * ∏ l, ht (algebraMap K L ∘ w l) O)⁻¹) g → GeneralType_1 k K
def general_type_descent_of_valuation : Prop := valuative_chart_principle fun k F L K _ _ _ _ _ _ _ _ j => ∀ n (s : Fin n → F), AlgebraicIndependent k s → adjoin k (range s) = ⊤ → extension_valuation_condition k K → IndependentTriple F j →
  GeneralType_1 F L → GeneralType_1 k K
def mv_polynomial_elimination_condition : Prop := valuative_chart_principle fun k F L K _ _ _ _ _ _ _ _ j => extension_valuation_condition k K → IndependentTriple F j → GeneralType_1 F L → GeneralType_1 k K
def theta_valuation_condition : Prop := lie_valuation_induction fun K L _ _ _ => ∀ t : L, Transcendental K t → adjoin K {t} = ⊤ → ¬ GeneralType_1 K L
def coordinate_projection_polynomial_condition : Prop := lie_valuation_induction fun k K _ _ _ => ∀ (ι : Type) [Fintype ι] (s : ι → K) (u : K) (m : ℕ), Transcendental k u → ∃ W ≤ span k (range s),
  (∀ f ∈ W, ∀ O : ValuationSubring K, Over k O → O.valuation (u ^ m * f) ≤ sup_coordinate_valuation O s) ∧
  Module.finrank k (span k (range s)) ≤ Module.finrank k W + m * Module.finrank k⟮u⟯ (span k⟮u⟯ (range s))
def prime_arithmetic_condition : Prop := (valuative_chart_principle fun k F L K _ _ _ _ _ _ _ _ j => extension_valuation_condition k K → GeometricReductionHypotheses k K → IndependentTriple F j → GeometricReductionHypotheses F L ∧
    (∀ (ι : Type) (ψ : ι → K), LinearIndependent k ψ → LinearIndependent F (j ∘ ψ)) ∧
    ∀ (F' L' : Type) [Field F'] [Field L'] [Algebra k F'] [Algebra F' L'] [Algebra k L'] [IsScalarTower k F' L'] (j' : K →ₐ[k] L') (s : F →ₐ[k] F'),
      IndependentTriple F' j' → ∃ α : L →ₐ[k] L', (∀ a, α (j a) = j' a) ∧ ∀ c, α (algebraMap F L c) = algebraMap F' L' (s c)) ∧
  lie_valuation_induction fun k K _ _ _ => extension_valuation_condition k K → ∀ (F : Type) [Field F] [Algebra k F], ∃ (L : Type) (_ : Field L) (_ : Algebra F L) (_ : Algebra k L) (_ : IsScalarTower k F L)
    (j : K →ₐ[k] L), IndependentTriple F j
def derivation_bound_principle (p : ∀ (Ω R L I : Type) [Field Ω] [Field R] [Field L] [Algebra Ω R] [Algebra Ω L] [Fintype I] [DecidableEq I], (I → R →ₐ[Ω] L) → Prop) : Prop :=
  lie_valuation_induction fun Ω R _ _ _ => extension_valuation_condition Ω R → GeometricReductionHypotheses Ω R → ∀ (L I : Type) [Field L] [Algebra Ω L] [Fintype I] [DecidableEq I] ι, DerivationEmbeddingFamily ι → p Ω R L I ι
def differential_span_height_comparison : Prop := (lie_valuation_induction fun Ω R _ _ _ => extension_valuation_condition Ω R → ∀ (I : Type) [Fintype I], ∃ (L : Type) (_ : Field L) (_ : Algebra Ω L) (ι : I → R →ₐ[Ω] L), DerivationEmbeddingFamily ι) ∧
  derivation_bound_principle fun Ω R L I _ _ _ _ _ _ _ ι => extension_valuation_condition Ω L ∧ GeometricReductionHypotheses Ω L ∧ (TorusCoordinateRealization Ω R → TorusCoordinateRealization Ω L) ∧
    (∀ (κ : Type) (y : κ → R), IsTranscendenceBasis Ω y → IsTranscendenceBasis Ω fun p : I × κ => ι p.1 (y p.2)) ∧
    (∀ (κ : Type) (ψ : κ → R), LinearIndependent Ω ψ → LinearIndependent Ω fun J : I → κ => ∏ i, ι i (ψ (J i))) ∧
    (∀ i, IndependentTriple (⨆ j : {j // j ≠ i}, (ι j.1).fieldRange :) (ι i)) ∧
    ∀ (L' I' : Type) [Field L'] [Algebra Ω L'] [Fintype I'] (ι' : I' → R →ₐ[Ω] L') (e : I ↪ I'), DerivationEmbeddingFamily ι' → ∃ α : L →ₐ[Ω] L', ∀ i a, α (ι i a) = ι' (e i) a
def scalar_matrix_of_derivation_relations : Prop := lie_valuation_induction fun F K _ _ _ => ∀ r (ψ : Fin r → K) (B : Matrix (Fin r) (Fin r) F) (μ : K) (δ : Derivation F K K), GeneralType_1 F K → GeometricReductionHypotheses F K →
  LinearIndependent F ψ → adjoin F {a | ∃ i j, a = ψ i / ψ j} = ⊤ → (∀ i, δ (ψ i) = ∑ j, B i j • ψ j + μ * ψ i) → ∃ c : F, B = Matrix.scalar _ c
def general_type_finite_sup_condition : Prop := lie_valuation_induction fun k L _ _ _ => ∀ (ι : Type) [Finite ι] (W : ι → IntermediateField k L), (∀ i, GeneralType_1 k (W i)) → GeneralType_1 k (⨆ i, W i :)
def number_field_prime_condition_16 : Prop := valuative_chart_principle fun k F L K _ _ _ _ _ _ _ _ j => IsAlgClosed F → extension_valuation_condition k K → GeometricReductionHypotheses k K → IndependentTriple F j → ∀ W : IntermediateField F L, GeneralType_1 F W →
  ∃ C : IntermediateField k K, GeneralType_1 k C ∧ W ≤ adjoin F (j '' C)
def tripotent_valuation_extension_condition : Prop := universal_height_condition fun k K σ _ _ _ _ _ => ∀ (z : σ → K) (A : Subalgebra k K) (a : K), IsTranscendenceBasis k z → A.FG → a ∈ A → a ≠ 0 → a⁻¹ ∉ A →
  ∃ (O : ValuationSubring K) (u : σ → K) (i : σ), is_valuation_minimal k O u i ∧ (A : Set K) ⊆ O ∧ O.valuation a < 1
def valuation_minimality_under_restriction : Prop := PrimeFamilyCompatibility fun k Ω R _ _ _ _ _ _ => extension_valuation_condition k R → ∀ (τ κ : Type) [Fintype τ] [DecidableEq τ] [Fintype κ] [DecidableEq κ] (t : τ → Ω) (u : τ ⊕ κ → R) O i,
  IsTranscendenceBasis k t → is_valuation_minimal k O u i → Over Ω O ∨ ∃ (u₀ : τ → Ω) (w : κ → R) (i₀ : τ), is_valuation_minimal k O (Sum.elim (algebraMap Ω R ∘ u₀) w) (.inl i₀) ∧
    is_valuation_minimal k (O.comap (algebraMap Ω R)) u₀ i₀ ∧ siegel_uniformization_1 (O.comap (algebraMap Ω R)) (u₀ i₀) ∧ IsTranscendenceBasis Ω w
def valuation_extension_hypothesis_7 : Prop := uniform_local_cover_condition fun k _ _ _ _ _ _ _ _ D => ∀ m > 0, ∀ g, PairedRepresentationBounds D m (fun _ => 1) g → ∀ O, Over k O → EtaleSolution D O m g 1
end UniformBounds_1
