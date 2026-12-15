import P.ScaledAdjointPair_M33133
import P.WeightedSequenceRelations_M45545

set_option autoImplicit false
noncomputable section
namespace UniformPoints_1.C
open IntermediateField Set GT Module Submodule Filter
open UniformBounds_1 (lie_valuation_induction universal_height_condition uniform_local_cover_condition valuative_chart_principle power_series_submodule_principle field_tower_property PrimeFamilyCompatibility OrthogonalTripotentDecomposition extension_valuation_condition EtaleSolution ConvexEquivariantParametrization derivation_order_condition DualDerivationBasis is_valuation_minimal siegel_uniformization_1 Box subspace_bound_condition bounded_span_condition ideal_set_condition GeometricReductionHypotheses IndependentTriple ht exi_111 map_aeval_eq_zero_of_ker_le exists_residue_specialization)
open UniformPoints_1.P (fin_100 coordinate_pair_subspace)
open ValuedFieldExtensions_6 (Over)
open ValuedFieldExtensions_3.DifferentialGeneratingSystem.J (eval_complexity_bound)
open Fintype (card)
open DynamicalSetting_1 (base_field)
open scoped Classical
section differential_membership_iff
variable {k K M σ ι κ : Type} [Field k] [Field K] [Field M] [Algebra k K] [Fintype σ] [DecidableEq σ] (D : σ → Derivation k K K) (μ : ValuationSubring K → ℕ)
def valuation_filtration_piece (m : ℕ) : Submodule k K := span k {g | ConvexEquivariantParametrization D μ m (fun _ => 1) g}
def Lw (m : ℕ) : Prop := 0 < m ∧ ∃ (y : σ → K) (g : K), IsTranscendenceBasis k y ∧ g ≠ 0 ∧ ∀ a ∈ insert 1 (range y), g * a ∈ valuation_filtration_piece D μ m
def combine_algebra_blocks (w : ℕ) (b : ι → K) (O : ValuationSubring K) : ℕ := max 1 (sInf {r | 0 < r ∧ ∀ i, fin_100 D (fun _ => r) O w (b i) 1})
def power_span [Algebra K M] [Algebra k M] (y : M) (c : ℕ) : Submodule k M := span k {f | ∃ a ≤ c, ∃ g ∈ valuation_filtration_piece D μ a, f = algebraMap K M g * y ^ a}
def valuation_scale_dominates (Θ : K) (O : ValuationSubring K) : Prop := DualDerivationBasis k O ∧ ∀ g, EtaleSolution D O 1 g 1 → O.valuation g ≤ O.valuation Θ
def bounded_field_representation (F : Type) [Field F] [Algebra F K] (Θ : K) (b : ι → K) (m : ℕ) (f : κ → K) : Prop := ∀ O, DualDerivationBasis F O → ∀ j, 1 ≤ O.valuation (f j) →
  fin_100 D 0 O m (f j * Θ ^ m) 1 ∧ ((∀ i, b i ∈ O) → EtaleSolution D O m (f j * Θ ^ m) 1)
def euler_derivation_extension (h : σ → K) : K := eval_complexity_bound D h / ∏ i, h i
def has_scaled_derivative_denominators (Θ : K) (b : ι → K) (m : ℕ) (f : κ → K) (A : Set K) : Prop := range f ⊆ A ∨ ∃ (ε l : K) (h : σ → K) (B : ℕ), eval_complexity_bound D h ≠ 0 ∧ l ≠ 0 ∧ l ∈ A ∧ (ε = l ∨ ε = 1 ∧ l⁻¹ ∈ range b) ∧
  (∀ i, l ^ B * h i ∈ A ∧ l ^ B / h i ∈ A) ∧ ∀ a ∈ insert 1 (range f), a / (ε * euler_derivation_extension D h / Θ) ^ m ∈ A
def bounded_coordinate_representation (Θ : K) (b : ι → K) (m : ℕ) (f : κ → K) {N : ℕ} (x : Fin N → K) : Prop := 1 ∈ range x ∧ adjoin k (range x) = ⊤ ∧ ∃ (q : ℕ) (X : Fin q → K),
  (∀ i, X i ≠ 0 ∧ X i ∈ range x ∧ has_scaled_derivative_denominators D Θ b m f ((· / X i) '' range x)) ∧ ∀ c, ∃ e, map_aeval_eq_zero_of_ker_le k x ^ (c + e) ≤ map_aeval_eq_zero_of_ker_le k (X ^ c) * map_aeval_eq_zero_of_ker_le k x ^ e
structure MultiplicativeBifiltration {F : Type} [Field F] [Algebra F K] (Θ : K) (x : ι → K) (Ψ : ℕ → ℕ → Submodule F K) : Prop where
  one : 1 ∈ Ψ 0 0 ∧ 1 ∈ Ψ 1 0 ∧ ∀ i, x i ∈ Ψ 0 1
  mul : ∀ c d c' d', Ψ c d * Ψ c' d' ≤ Ψ (c + c') (d + d')
  ext : ∀ (v : σ → K) (P : MvPolynomial σ k) g n r c c' d, eval_complexity_bound D v ≠ 0 → 0 < n → r % n = 1 % n → ∀ γ ∈ P.support, g ^ n ∈ Ψ (n * c) (n * d) →
    g ^ r * MvPolynomial.aeval v P / (∏ i, v i ^ γ i) * euler_derivation_extension D v / Θ ∈ Ψ c' (r * d) → g * euler_derivation_extension D v / Θ ∈ Ψ (c + 1) d
def pull (j : K →+* M) (O : ValuationSubring M) : ℕ := if ∀ a, j a ∈ O then 1 else μ (O.comap j)
variable (k)
def coordinate_expansion_condition : Prop := ∃ T : Finset K, ∀ O, DualDerivationBasis k O → (∀ t ∈ T, t ∈ O) → μ O = 1
def ScaleDominates (A : Finset K) (u : σ → K) (i : σ) (O : ValuationSubring K) : Prop := is_valuation_minimal k O u i ∧ siegel_uniformization_1 O (u i) ∧ coordinate_pair_subspace k A u ∧ (∀ a ∈ A, a ∈ O) ∧ ∀ O', (∀ a ∈ A, a ∈ O') → is_valuation_minimal k O' u i → O' = O
end differential_membership_iff
def local_section_map_property (p : ∀ (k K M σ : Type) [Field k] [Field K] [Field M] [Algebra k K] [Algebra K M] [Algebra k M] [Fintype σ] [DecidableEq σ], (σ → Derivation k K K) → M →
    (Option σ → Derivation k M M) → Prop) : Prop := PrimeFamilyCompatibility fun k K M _ _ _ _ _ _ => ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (z : σ → K) D (y : M) E, OrthogonalTripotentDecomposition (k := k) z D →
  adjoin K {y} = ⊤ → OrthogonalTripotentDecomposition (k := k) (Option.elim · y (algebraMap K M ∘ z)) E → p k K M σ D y E
def indexed_derivation_family_condition (k : Type) [Field k] (p : ∀ (L S σ τ : Type) [Field L] [Field S] [Algebra k L] [Algebra k S] [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ] (O : ValuationSubring L), (O →+* S) →
    (σ → L) → σ → (σ → Derivation k L L) → (τ → Derivation k S S) → Prop) : Prop := ∀ (L S σ τ : Type) [Field L] [Field S] [Algebra k L] [Algebra k S] [Fintype σ] [DecidableEq σ] [Fintype τ]
  [DecidableEq τ] (O : ValuationSubring L) (φ : O →+* S) u i E (ε : {j // j ≠ i} ≃ τ) (w : τ → S) Δ, Function.Surjective φ → IsLocalHom φ →
    (∀ c : k, ∃ h, φ ⟨algebraMap k L c, h⟩ = algebraMap k S c) → OrthogonalTripotentDecomposition (k := k) u E → is_valuation_minimal k O u i → siegel_uniformization_1 O (u i) → (∀ j, ∃ h, φ ⟨u j.1, h⟩ = w (ε j)) → OrthogonalTripotentDecomposition (k := k) w Δ → p L S σ τ O φ u i E Δ
def bounded_complex_family (v : Prop) (n B : ℕ) : Prop := uniform_local_cover_condition fun k K σ _ _ _ _ _ _ D => ∀ [Algebra base_field k] μ l, extension_valuation_condition base_field k → (v → GeometricReductionHypotheses k K) → card σ = n → (∀ O, 0 < μ O) → coordinate_expansion_condition k μ → Lw D μ l → ∃ m ≤ B, Lw D μ m

def intermediate_field_valuation_condition_43 : Prop := uniform_local_cover_condition fun k K _ _ _ _ _ _ _ D => (∀ μ m, (∀ g, g ∈ valuation_filtration_piece D μ m ↔ ConvexEquivariantParametrization D μ m (fun _ => 1) g) ∧ (coordinate_expansion_condition k μ → (valuation_filtration_piece D μ m).FG) ∧ ((∀ O, 0 < μ O) → ∀ g ∈ valuation_filtration_piece D μ m, derivation_order_condition D m g) ∧
    (0 < m → valuation_filtration_piece D μ m ≠ ⊥ → Algebra.IsAlgebraic (adjoin k {a | ∃ g ∈ valuation_filtration_piece D μ m, ∃ g' ∈ valuation_filtration_piece D μ m, a = g / g'}) K → Lw D μ m)) ∧
  (∀ (ι : Type) [Finite ι] (b : ι → K), ∀ w > 0, coordinate_expansion_condition k (combine_algebra_blocks D w b) ∧ ((∀ i, derivation_order_condition D w (b i)) → ∀ i, b i ∈ valuation_filtration_piece D (combine_algebra_blocks D w b) w)) ∧
  ∀ (F τ : Type) [Field F] [Algebra k F] [Algebra F K] [IsScalarTower k F K] [Fintype τ] [DecidableEq τ] (y : τ → K) D', OrthogonalTripotentDecomposition (k := F) y D' →
    ∃ c ≠ (0 : K), ∀ O, DualDerivationBasis F O → ∀ m g γ, EtaleSolution D' O m (g * c ^ m) γ ↔ EtaleSolution D O m g γ
def bounded_complex_family_false_of_true : Prop := ∀ n B, bounded_complex_family True n B → bounded_complex_family False n B
def intertwining_dedekind_field_condition : Prop := valuative_chart_principle fun k F _ K _ _ _ _ _ _ _ _ j => GeometricReductionHypotheses k K → IndependentTriple F j → ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (z : σ → K) D D', OrthogonalTripotentDecomposition (k := k) z D → OrthogonalTripotentDecomposition (k := F) (j ∘ z) D' →
  (∀ μ m, coordinate_expansion_condition k μ → valuation_filtration_piece D' (pull μ j.toRingHom) m = span F (j '' valuation_filtration_piece D μ m)) ∧ ∀ (ι : Type) [Finite ι] (b : ι → K) μ', ∀ w > 0, (∀ O, 0 < μ' O) → (∀ i, j (b i) ∈ valuation_filtration_piece D' μ' w) →
    (∀ i, derivation_order_condition D w (b i)) ∧ ∀ m, ∀ g ∈ valuation_filtration_piece D (combine_algebra_blocks D w b) m, j g ∈ valuation_filtration_piece D' μ' m
def local_valuation_representation_spec : Prop := local_section_map_property fun _ _ M _ _ _ _ _ _ _ _ _ D y E => ∀ μ, ∃ (𝒱 : Set (ValuationSubring M)) (I : ValuationSubring M), (∀ O ∈ insert I 𝒱, valuation_scale_dominates E (y ^ 2)⁻¹ O) ∧ siegel_uniformization_1 I y⁻¹ ∧
  ∀ c f, f ∈ power_span D μ y c ↔ (∀ O ∈ 𝒱, f ∈ O) ∧ I.valuation f ≤ I.valuation y ^ c
def derivation_order_representation_spec : Prop := local_section_map_property fun k K M _ _ _ _ _ _ _ _ _ D y E => ∀ w > 0, (∀ g, derivation_order_condition D w g → ∀ O, DualDerivationBasis k O → (∃ a, algebraMap K M a ∉ O) → fin_100 E (fun _ => w) O w (algebraMap K M g * y ^ w * (y ^ 2)⁻¹ ^ w) 1) ∧
  ∀ (ι κ : Type) [Finite ι] (b : ι → K) (g : κ → K), ∀ m > 0, b ≠ 0 → (∀ i, derivation_order_condition D w (b i)) → (∀ j, g j ∈ valuation_filtration_piece D (combine_algebra_blocks D w b) m) →
    bounded_field_representation E k (y ^ 2)⁻¹ (fun i => algebraMap K M (b i) * y ^ w) m fun j => algebraMap K M (g j) * y ^ m

def scaled_span_power_containment : Prop := indexed_derivation_family_condition base_field fun L S _ _ _ _ _ _ _ _ _ _ O φ u i E Δ => ∀ (𝒱 : Set (ValuationSubring L)) (I : ValuationSubring L) (Θ y : L) (h : u i * Θ ∈ O) (F ι : Type) [Field F] [Algebra F S]
  [Fintype ι] (x : ι → O), (∀ U ∈ insert I 𝒱, valuation_scale_dominates E Θ U) → siegel_uniformization_1 I y⁻¹ → φ ⟨u i * Θ, h⟩ ≠ 0 → range (algebraMap F S) ⊆ exists_residue_specialization φ {a | ∀ U ∈ insert I 𝒱, a ∈ U} → ∃ Ψ : ℕ → ℕ → Submodule F S,
    MultiplicativeBifiltration Δ (φ ⟨_, h⟩) (φ ∘ x) Ψ ∧ ∀ c d, (Ψ c d : Set S) = exists_residue_specialization φ {f | (∀ U ∈ 𝒱, U.valuation f ≤ ht (fun i => (x i : L)) U ^ d) ∧ I.valuation f ≤ I.valuation y ^ c * ht (fun i => (x i : L)) I ^ d}
def intermediate_field_valuation_extension_condition_4 : Prop := field_tower_property fun F K S _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ξ _ D Δ => ∀ N (x : Fin N → K) (Ψ : ℕ → ℕ → Submodule F S) (ι κ : Type) (Θ a : K) (b : ι → K) (f : κ → K) m w lam W,
  MultiplicativeBifiltration Δ (algebraMap K S Θ) (algebraMap K S ∘ x) Ψ → Θ ≠ 0 → bounded_coordinate_representation D Θ b m f x → (∀ i, algebraMap K S (b i) ∈ Ψ w 0) → bounded_span_condition (Ψ (lam * W) 0) (algebraMap K S a) ξ W →
    ∃ d, ∀ J, ∀ g ∈ span F (insert 1 (range f)) ^ (W * J), algebraMap K S (a ^ (m * J) * g) ∈ Ψ ((lam + 1) * m * W * J) d
def scale_dominance_valuation_extension : Prop := uniform_local_cover_condition fun F K _ _ _ _ _ _ _ D => ∀ (ι κ : Type) [Finite ι] [Finite κ] (Θ : K) (b : ι → K) (f : κ → K), ∀ m > 0, Θ ≠ 0 → bounded_field_representation D F Θ b m f → ∀ O : ValuationSubring K, Over F O → has_scaled_derivative_denominators D Θ b m f O
def residue_specialization_principle : Prop := uniform_local_cover_condition fun F K _ _ _ _ _ _ _ D => ∀ (ι κ : Type) [Finite κ] (Θ : K) (b : ι → K) (f : κ → K) m, (∀ O : ValuationSubring K, Over F O → has_scaled_derivative_denominators D Θ b m f O) → ∃ (N : ℕ) (x : Fin N → K), bounded_coordinate_representation D Θ b m f x
def derivation_bound_principle (p : ∀ (k K M σ F : Type) [Field k] [Field K] [Field M] [Field F] [Algebra k K] [Algebra K M] [Algebra k M] [Algebra k F] [Algebra F M] [Fintype σ] [DecidableEq σ],
    (σ → Derivation k K K) → (ValuationSubring K → ℕ) → M → (Option σ → Derivation k M M) → Prop) : Prop := local_section_map_property fun k K M σ _ _ _ _ _ _ _ _ D y E => ∀ [Algebra base_field k] μ l (F : Type) [Field F]
  [Algebra k F] [Algebra F M] [IsScalarTower k F M], extension_valuation_condition base_field k → GeometricReductionHypotheses k K → (∀ O, 0 < μ O) → coordinate_expansion_condition k μ → Lw D μ l → p k K M σ F D μ y E
def padic_complex_absolute_value_condition : Prop := local_section_map_property fun k _ M σ _ _ _ _ _ _ _ _ D y _ => ∀ μ l, coordinate_expansion_condition k μ → Lw D μ l → (∀ c c', (power_span D μ y c).FG ∧ power_span D μ y c * power_span D μ y c' ≤ power_span D μ y (c + c')) ∧ ∃ J > 0,
  ideal_set_condition k (power_span D μ y (2 * l * J) : Set M) ∧ ∀ i > 0, l * (i * J) ^ (card σ + 1) ≤ (card σ + 1).factorial * finrank k (power_span D μ y (2 * l * J) ^ i :)
def scaled_span_pow_le_power_span : Prop := derivation_bound_principle fun k _ M _ F _ _ _ _ _ _ _ _ _ _ _ D μ y E => ∀ lam, ∀ W > 0, Box k F (power_span D μ y (lam * W) : Set M) (2 * W) →
  (Function.Surjective (algebraMap F M) → Algebra.IsAlgebraic (adjoin k (power_span D μ y (lam + 1) : Set M)) M) ∧ ∀ (ι κ : Type) [Finite ι] [Finite κ] (b : ι → M) (f : κ → M) w, ∀ m > 0,
    (∀ i, b i ∈ power_span D μ y w) → bounded_field_representation E F (y ^ 2)⁻¹ b m f → ∃ w', ∀ J, ∃ θ ≠ (0 : M), ∀ g ∈ span F (insert 1 (range f)) ^ (W * J), θ * g ∈ span F (power_span D μ y ((lam + 1) * m * W * J + w') : Set M)

def local_cover_filtration_membership_criterion : Prop := uniform_local_cover_condition fun k K σ _ _ _ _ _ _ D => ∀ (ι : Type) [Finite ι] (b : ι → K) μ (w : ℕ), coordinate_expansion_condition k μ → (∀ O : ValuationSubring K, if ∀ i, b i ∈ O then 0 < μ O ∧ μ O ≤ w else μ O = 0) → ∃ (N : ℕ) (x : Fin N → K)
  (𝒢 : Set (ValuationSubring K)), (∀ O ∈ 𝒢, ∃ c, BoundedMatrixComparison k x σ O c) ∧ {O ∈ 𝒢 | μ O = 0}.Finite ∧ ∀ m g, (∀ O ∈ 𝒢, fin_100 D μ O m g 1) → g ∈ valuation_filtration_piece D μ m
def scale_domination_and_valuation_finiteness : Prop := universal_height_condition fun k K σ _ _ _ _ _ => (∀ O (u : σ → K) i (T : Finset K), is_valuation_minimal k O u i → siegel_uniformization_1 O (u i) → (∀ t ∈ T, t ∈ O) → ∃ A ⊇ T, ScaleDominates k A u i O) ∧
  ∀ N (x : Fin N → K), ∀ a ≠ (0 : K), {O : ValuationSubring K | O.valuation a < 1 ∧ ∃ c, BoundedMatrixComparison k x σ O c}.Finite
def scale_valuation_restriction_condition : Prop := uniform_local_cover_condition fun k K σ _ _ _ _ _ _ D => ∀ (ι : Type) [Finite ι] (b : ι → K) μ (w l e : ℕ) (T : ValuationSubring K → Finset K), coordinate_expansion_condition k μ → (∀ O : ValuationSubring K, if ∀ i, b i ∈ O then 0 < μ O ∧ μ O ≤ w else μ O = 0) →
  Lw D μ l → (∃ i, Transcendental k (b i)) → (∀ O, ∀ t ∈ T O, t ∈ O) → ∃ (O : ValuationSubring K) (u : σ → K) (i : σ) (A : Finset K) (m : ℕ) (t : K), 0 < m ∧ μ O = 0 ∧ ScaleDominates k A u i O ∧ T O ⊆ A ∧
    (∀ U, DualDerivationBasis k U → (∀ a ∈ A, a ∈ U) → U.valuation (u i) = 1 → μ U = 1) ∧ ConvexEquivariantParametrization D μ m (fun U => (ht (Subtype.val : A → K) U)⁻¹ ^ e) t ∧ O.valuation (t * u i ^ m) = O.valuation (eval_complexity_bound D u) ^ m
def coefficient_compatibility_and_derivation_order : Prop := ∀ (k : Type) [Field k] [CharZero k], indexed_derivation_family_condition k fun L _ _ _ _ _ _ _ _ _ _ _ O φ u i E Δ => ∀ (A : Finset L) μ g, ∀ m > 0, ScaleDominates k A u i O → coordinate_expansion_condition k μ → (∀ U, DualDerivationBasis k U → (∀ a ∈ A, a ∈ U) → U.valuation (u i) = 1 → μ U = 1) →
  ConvexEquivariantParametrization E μ m (fun U => (ht (Subtype.val : A → L) U)⁻¹) g → (∀ U ≠ O, DualDerivationBasis k U → fin_100 E (fun _ => m) U m g 1 ∧ ((∀ a ∈ A, a ∈ U) → EtaleSolution E U 1 (u i)⁻¹ 1)) ∧ ∃ h, derivation_order_condition Δ m (φ ⟨u i ^ m * g, h⟩)
def derivation_residue_set {k L S σ : Type} [Field k] [Field L] [Field S] [Algebra k L] [Fintype σ] [DecidableEq σ] {O : ValuationSubring L} (φ : O →+* S) (π : L) (E : σ → Derivation k L L)
    (μ : ValuationSubring L → ℕ) (m : ℕ) : Set S := exists_residue_specialization φ ((π ^ m * ·) '' valuation_filtration_piece E μ m)
def bounded_transcendence_basis_spec : Prop := ∀ (L S : Type) [Field L] [Field S] (O : ValuationSubring L) (φ : O →+* S), Function.Surjective φ → IsLocalHom φ → ∃ (O' : ValuationSubring (RatFunc L)) (φ' : O' →+* RatFunc S),
  Function.Surjective φ' ∧ IsLocalHom φ' ∧ O'.comap (algebraMap L (RatFunc L)) = O ∧ (∀ π, siegel_uniformization_1 O π → siegel_uniformization_1 O' (algebraMap L (RatFunc L) π)) ∧ (∃ h, φ' ⟨RatFunc.X, h⟩ = RatFunc.X) ∧
    ∀ a : O, ∃ h, φ' ⟨algebraMap L (RatFunc L) (a : L), h⟩ = algebraMap S (RatFunc S) (φ a)
def intermediate_field_matrix_condition_4 : Prop := ∀ (k : Type) [Field k] [Algebra base_field k], indexed_derivation_family_condition k fun _ S _ _ _ _ _ _ _ _ _ _ O φ u i E Δ => ∀ μ (ι κ : Type) [Finite ι] [Finite κ] (b : ι → S) (g : κ → S), ∀ w > 0, ∀ m > 0, extension_valuation_condition base_field k → μ O = 0 → b ≠ 0 →
  (∀ j, b j ∈ derivation_residue_set φ (u i) E μ w ∧ derivation_order_condition Δ w (b j)) → ideal_set_condition k (range b) → (∃ c ≠ 0, c ∈ derivation_residue_set φ (u i) E μ (w + 1)) → (∀ j, g j ∈ valuation_filtration_piece Δ (combine_algebra_blocks Δ w b) m) →
    ∃ c ≠ 0, ∃ a, ∀ J, ∀ p ∈ map_aeval_eq_zero_of_ker_le k g ^ J, c * p ∈ derivation_residue_set φ (u i) E μ (a + m * J)
def algebraic_dependence_condition_2 : Prop := ∀ (k : Type) [Field k] [Algebra base_field k], indexed_derivation_family_condition k fun _ S _ τ _ _ _ _ _ _ _ _ O φ u i E _ => ∀ μ (z : τ → S) (g c : S) a w, ∀ m > 0, extension_valuation_condition base_field k → μ O = 0 → (∀ U ≠ O, 0 < μ U) → IsTranscendenceBasis k z → g ≠ 0 → c ≠ 0 →
  (∀ j ≤ 1, ∃ c' ≠ 0, c' ∈ derivation_residue_set φ (u i) E μ (w + j)) → (∀ J, ∀ p ∈ span k (insert 1 (range z)) ^ J, c * (g ^ J * p) ∈ derivation_residue_set φ (u i) E μ (a + m * J)) →
    ∃ h ≠ 0, ∀ p ∈ insert 1 (range z), h * p ∈ derivation_residue_set φ (u i) E μ ((card τ + 3) * m + 1)
def intermediate_field_valuation_bound : Prop := ∀ d B, bounded_complex_family False d B → uniform_local_cover_condition fun k K σ _ _ _ _ _ _ D => ∀ [Algebra base_field k] (Θ : K) (b : Option σ → K), ∀ w > 0, extension_valuation_condition base_field k → card σ = d + 1 → Θ ≠ 0 → (∀ o, derivation_order_condition D w (b o * Θ ^ w)) →
  (IsTranscendenceBasis k fun i => b (some i) / b none) → ∃ m > 0, m ≤ (d + 4) * B ∧ ∃ f : σ → K, IsTranscendenceBasis k f ∧ bounded_field_representation D k Θ b m f

def analytic_continuation_hypothesis_1 : Prop := derivation_bound_principle fun _ _ M σ F _ _ _ _ _ _ _ _ _ _ _ D μ y E => ∀ d B : ℕ, bounded_complex_family False d B → d < card σ → Algebra.trdeg F M = (d + 1 : ℕ) → ∃ (w q : ℕ) (b : Fin q → M) (f : Fin (d + 1) → M),
  ∃ m > 0, m ≤ (d + 4) * B ∧ (∀ i, b i ∈ power_span D μ y w) ∧ IsTranscendenceBasis F f ∧ bounded_field_representation E F (y ^ 2)⁻¹ b m f
def integer_relation_log_derivatives : Prop := uniform_local_cover_condition fun k K σ _ _ _ _ _ ξ D => ∀ J ≠ (0 : K), ∀ i₀, let γ := fun i => ξ i * D i J / J; 2 ≤ Algebra.trdeg (adjoin k (range γ)) K →
  ∃ a ≠ (0 : σ → ℤ), ∃ c : ℤ, a i₀ = 0 ∧ ∑ i, (a i : K) * γ i = c
def projective_box_power_comparison : Prop := local_section_map_property fun k _ M σ _ _ _ _ _ _ _ _ D y _ => ∀ μ c, (∀ O, 0 < μ O) → Algebra.IsAlgebraic (adjoin k (power_span D μ y c : Set M)) M → ∃ m ≤ 2 * (1 + (card σ + 1) * c), Lw D μ m
def siegel_family_number_field_valuation_condition_1 : Prop := uniform_local_cover_condition fun k K σ _ _ _ _ _ f _ => ∀ N (V : Set K), ∀ θ ≠ (0 : K), (∀ g ∈ span k (insert 1 (range f)) ^ (card σ * N), θ * g ∈ V) → Box k K V N
def number_field_mv_polynomial_condition : Prop := derivation_bound_principle fun k _ M σ F _ _ _ _ _ _ _ _ _ _ _ D μ y _ => ∀ d B t w N : ℕ, GeometricReductionHypotheses F M → Algebra.trdeg F M = d → d ≤ card σ → 0 < B → (∀ d', d = d' + 1 → bounded_complex_family False d' B) → 0 < w → w ≤ t * N →
  Box k F (power_span D μ y w : Set M) N → ∃ m ≤ 32 * (card σ + 3) ^ 3 * B * t, Lw D μ m
def PeriodGrowthBounds {k K : Type} [Field k] [Field K] [Algebra k K] (U : Submodule k K) (T : ℕ) : Prop := ∀ (E : IntermediateField k K) (q : ℕ), Algebra.trdeg k E = q → ∀ i > 0,
  finrank k (U ^ i :) ≤ (T * i + 1) ^ q * exi_111 E ((U ^ i :) : Set K)
def period_growth_of_subspace_bound : Prop := power_series_submodule_principle fun _ _ _ _ _ _ τ U => ∀ T, subspace_bound_condition τ U T → PeriodGrowthBounds U T
def period_growth_and_box_induction : Prop := lie_valuation_induction fun k K _ _ _ => extension_valuation_condition k K → GeometricReductionHypotheses k K → ∀ n : ℕ, Algebra.trdeg k K = n → 0 < n → ∀ U : Submodule k K, U.FG → ideal_set_condition k (U : Set K) → ∃ F : IntermediateField k K, F ≠ ⊥ ∧
  GeometricReductionHypotheses F K ∧ ∃ j > 0, ∃ T > 0, ∃ j' > 0, ∃ N, PeriodGrowthBounds (U ^ j) T ∧ Box k F ((U ^ (j * j') :) : Set K) N ∧ T * j' ≤ 2 ^ (2 * (n + 2) ^ 2) * N
def absolute_value_bound_statement : Prop := lie_valuation_induction fun k K _ _ _ => extension_valuation_condition k K → GeometricReductionHypotheses k K → ∀ n : ℕ, Algebra.trdeg k K = n → ∀ (U : Submodule k K) (τ : ℕ → ℝ), U.FG → U ≠ ⊥ → ideal_set_condition k (U : Set K) → (∀ d, 0 < τ d) → Antitone τ →
  (∀ (F : IntermediateField k K) (d j N : ℕ), GeometricReductionHypotheses F K → Algebra.trdeg F K = d → d < n → 0 < j → Box k F ((U ^ j :) : Set K) N → τ d * N ≤ j) →
    ∃ᶠ i : ℕ in atTop, (finrank k (U ^ i :) : ℝ) ≤ ∏ d ∈ Finset.range n, (n * 2 ^ (2 * (n + 2) ^ 2) * i / τ d + 1)
def valuation_bound_principle : Prop := ∀ (n : ℕ) (b : ℕ → ℕ), Monotone b → 0 < b 0 → (∀ d < n, bounded_complex_family False d (b d)) → bounded_complex_family True n (2 ^ (4 * (n + 3) ^ 3) * ∏ d ∈ Finset.range n, b d)
def square_corner_polynomial_condition : Prop := ∀ n, bounded_complex_family False n (2 ^ 2 ^ (n + 10))
def valuation_filtration_ideal_criterion : Prop := uniform_local_cover_condition fun k K σ _ _ _ _ _ _ D => ∀ [Algebra base_field k] μ l, extension_valuation_condition base_field k → (∀ O, 0 < μ O) → Lw D μ l → ∀ m ≥ (card σ + 2) * (l + 1) ^ 2, ideal_set_condition k (valuation_filtration_piece D μ m : Set K)
def descends_to_subfield : Prop := ValuedFieldPolynomials_2.WeightedSequenceRelations
def valuation_extension_of_weighted_sequences : Prop := ValuedFieldPolynomials_2.WeightedSequenceRelations → ValuedFieldPolynomials_2.weighted_sequence_valuation_extension_condition
def root_coroot_compatibility_3 : Prop := UniformBounds_1.PrimitiveElementPresentation → ValuedFieldPolynomials_2.WeightedSequenceRelations → ValuedFieldPolynomials_2.dedekind_arithmetic_condition_2
end UniformPoints_1.C
