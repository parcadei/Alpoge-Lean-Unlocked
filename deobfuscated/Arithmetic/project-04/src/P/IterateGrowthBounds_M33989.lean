import P.WeightedIrreducibilityBounds_M55354
import P.ExplicitConstantsForm_M71412
import P.ContDiffAtComplexLinearApply_M90400

set_option autoImplicit false
noncomputable section
namespace UniformPoints_1.W
open MvPolynomial IntermediateField Set GT Module
open UniformBounds_1 (lie_valuation_induction uniform_hypersurface_condition universal_height_condition uniform_local_cover_condition PrimeFamilyCompatibility OrthogonalTripotentDecomposition extension_valuation_condition EtaleSolution PairedRepresentationBounds DualDerivationBasis is_valuation_minimal siegel_uniformization_1 weighted_witt_matrix_condition ThetaAdditionLaw Ari_100 GeometricReductionHypotheses ht valuation_bounded_submodule)
open ValuedFieldExtensions_6 (eval_eq_zero_of_mapped_theta_vanishing Over sup_coordinate_valuation)
open ValuedFieldExtensions_3.DifferentialGeneratingSystem.J (eval_complexity_bound)
open Fintype (card)
open DynamicalSetting_1 (base_field)
open scoped Classical
def directional_polynomial_function_condition (d : ℕ) (P : ℕ → ℕ → Prop) : Prop := ∃ c : ℕ → ℕ, (∀ s, c s ≤ E (100 ^ d) s) ∧ ∀ s, P s (c s)
section differential_membership_iff
variable (k : Type) {K ι κ : Type} [Field k] [Field K] [Algebra k K] [Fintype ι] [Fintype κ]
def auxiliary_matrix_minor (z : ι → K) (c : ℕ) (x : κ → K) : Prop := ∃ φ ≠ (0 : K), ∀ O, Over k O → O.valuation φ * ht x O ≤ ht z O ^ c
def GeneratedFunctionAlgebra (A : Finset K) (a : K) : Prop := ∀ O : ValuationSubring K, Over k O → (∀ b ∈ A, b ∈ O) → a ∈ O
def PeriodIsogenyData (F : Set K) (O : ValuationSubring K) : Prop := ∀ δ : Derivation ℤ K K, weighted_witt_matrix_condition δ O F → weighted_witt_matrix_condition δ O univ
variable (σ : Type) [Fintype σ] [DecidableEq σ]
def has_bounded_polynomial_representation (A : Finset K) (O : ValuationSubring K) : Prop := (∀ b ∈ A, b ∈ O) ∧ ∃ (u : σ → K) (i : σ), is_valuation_minimal k O u i ∧ ∀ j ≠ i, u j ∈ A
variable {σ}
structure OrthogonalParitySystem (T : Set K) (A : Finset K) (β : K) (h : σ → K) : Prop where
  mem : β ∈ A ∧ β ≠ 0 ∧ ∀ i, h i ∈ A
  unit : ∀ O : ValuationSubring K, Over k O → (∀ b ∈ A, b ∈ O) → O.valuation β = 1 → ∀ τ ∈ T ∪ range h, O.valuation τ = 1
  aev_100 : ∃ D, OrthogonalTripotentDecomposition (k := k) h D ∧ ∀ i, GeneratedFunctionAlgebra k A (h i * D i β / β) ∧ ∀ a, GeneratedFunctionAlgebra k A a → GeneratedFunctionAlgebra k A (h i * D i a)
variable (σ) in
def IterateGrowthBounds (T Ξ : Set K) : Prop := ∀ O : ValuationSubring K, Over k O → ∃ (A : Finset K) (β : K) (h : σ → K), ↑A ⊆ Ξ ∧ (∀ b ∈ A, b ∈ O) ∧ OrthogonalParitySystem k T A β h
def differential_height_operator_expansion (x : ι → K) (O : ValuationSubring K) (b : ι) (J : σ → ι) : Prop := let y := fun a => x (J a) / x b; BoundedMatrixComparison k x σ O b ∧ (valuation_subring_tuple_condition k O y ∨ range y ⊆ range x ∧ ∃ i, is_valuation_minimal k O y i)
variable {k}
def IsTerm (D : σ → Derivation k K K) (x : ι → K) : Prop := ∀ m g, (∀ O b (J : σ → ι), differential_height_operator_expansion k x O b J → EtaleSolution D O m g 1) → g ∈ ThetaAdditionLaw D m
end differential_membership_iff

def iterate_growth_valuation_restriction_condition : Prop := lie_valuation_induction fun k K _ _ _ => ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (z : ι → K) (x : κ → K) c c', (range x ⊆ insert 1 (range z) → auxiliary_matrix_minor k z 1 x) ∧ (auxiliary_matrix_minor k z c x → (c ≤ c' → auxiliary_matrix_minor k z c' x) ∧
  (∀ i, auxiliary_matrix_minor k z c ![x i]) ∧ ∀ (μ : Type) [Fintype μ] (w : μ → K), auxiliary_matrix_minor k x c' w → auxiliary_matrix_minor k z (c * c') w) ∧ ((∀ i, auxiliary_matrix_minor k z c ![x i]) → auxiliary_matrix_minor k z (card κ * c) x ∧ auxiliary_matrix_minor k z (card κ * c) fun I : Finset κ => ∏ i ∈ I, x i) ∧
  ∀ a b, auxiliary_matrix_minor k z c ![a] → auxiliary_matrix_minor k z c' ![b] → auxiliary_matrix_minor k z (c + c') ![a * b] ∧ auxiliary_matrix_minor k z (c + c') ![a / b] ∧ auxiliary_matrix_minor k z (c + c') ![a - b] ∧ ∀ p, auxiliary_matrix_minor k z (p * c) ![a ^ p]
def valuation_restriction_condition_6 : Prop := uniform_local_cover_condition fun k K σ _ _ _ _ _ _ _ => ∀ A : Finset K, Algebra.IsAlgebraic (adjoin k (A : Set K)) K → ∀ a, (∀ O, has_bounded_polynomial_representation k σ A O → a ∈ O) → GeneratedFunctionAlgebra k A a
def stabilizer_index_and_conjugate_bounds : Prop := universal_height_condition fun k K σ _ _ _ _ _ => ∀ A O (δ : Derivation k K K), has_bounded_polynomial_representation k σ A O → (∀ R : Subalgebra k K, (∀ b ∈ A, b ∈ R) → adjoin k (R : Set K) = ⊤ → (∀ a ∈ R, a ∈ O ∧ δ a ∈ R) → weighted_witt_matrix_condition δ O univ) ∧
  ∀ β ≠ (0 : K), O.valuation β < 1 → (∀ b ∈ A, δ b ∈ O) → δ β / β ∈ O → ∀ c, O.valuation (δ c) ≤ O.valuation c
def valued_intermediate_field_condition_for_iterates : Prop := uniform_local_cover_condition fun k _ σ _ _ _ _ _ h D => ∀ T A β, OrthogonalParitySystem k T A β h → (∀ i, ∀ τ ∈ T, GeneratedFunctionAlgebra k A (h i * D i τ / τ)) ∧
  ∀ O, has_bounded_polynomial_representation k σ A O → (O.valuation β = 1 → valuation_subring_tuple_condition k O h) ∧ (O.valuation β < 1 → ∀ i c, O.valuation (h i * D i c) ≤ O.valuation c)
def branched_fibers_and_lang_failure : Prop := PrimeFamilyCompatibility fun k F K _ _ _ _ _ _ => ∀ n (t : K) (S : Finset F) (T Ξ : Set F), Transcendental F t → adjoin F {t} = ⊤ → S.Nonempty → (∀ a ∈ S, ∀ a' ∈ S, a ≠ a' → a - a' ∈ T) →
  IterateGrowthBounds k (Fin n) T Ξ → let j := algebraMap F K; let G := insert 1 ((fun a => t - j a) '' S ∪ image2 (fun a a' => j (a - a')) S S)
    IterateGrowthBounds k (Fin (n + 1)) (j '' T ∪ (fun a => t - j a) '' S) {w | ∃ c ∈ insert 1 Ξ, ∃ p ∈ G, ∃ q ∈ G, w = j c * p / q}
def matrix_growth_condition_1 : Prop := PrimeFamilyCompatibility fun k F K _ _ _ _ _ _ => FiniteDimensional F K → ∀ n (T₀ Ξ : Set F) (T : Set K), IterateGrowthBounds k (Fin n) T₀ Ξ → (∀ O : ValuationSubring K, Over k O →
  (∀ τ ∈ T₀, O.valuation (algebraMap F K τ) = 1) → PeriodIsogenyData (range (algebraMap F K)) O ∧ ∀ τ ∈ T, O.valuation τ = 1) → IterateGrowthBounds k (Fin n) T (algebraMap F K '' Ξ)
def filtered_model_lift_of_affine_height_bounds : Prop := lie_valuation_induction fun k F _ _ _ => ∀ (d : ℕ) (Δ : Polynomial F), Δ.Monic → Δ.natDegree ≤ d → ∃ (f : Polynomial F) (S : Finset F) (N : ℕ), f.Monic ∧ 0 < f.natDegree ∧ f.natDegree ≤ d.factorial ∧
  S.Nonempty ∧ S.card ≤ d + 1 ∧ Δ * f.derivative ∣ (∏ a ∈ S, (f - Polynomial.C a)) ^ N ∧ ∀ O : ValuationSubring F, Over k O → ∀ γ ≥ 1, (∀ i, O.valuation (Δ.coeff i) ≤ γ) →
    ∀ a ∈ ↑S ∪ range f.coeff, O.valuation a ≤ γ ^ (d + 1) ^ (3 * d)
def bounded_transcendence_basis_and_generators (k : Type) {K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ} (s : ℕ) (z : Fin n → K) (θ : K) (T : Finset K) : Prop := n ≤ s ∧ IsTranscendenceBasis k z ∧
  adjoin k (insert θ (range z)) = ⊤ ∧ finrank (adjoin k (range z)) K ≤ s ∧ T.card ≤ s ∧ 0 ∉ T ∧ ∀ τ ∈ insert θ T, auxiliary_matrix_minor k z s ![τ]
def exists_period_isogeny_test_polynomial : Prop := lie_valuation_induction fun k K _ _ _ => ∀ n s (z : Fin (n + 1) → K) θ T, bounded_transcendence_basis_and_generators k s z θ T → ∃ p ≠ (0 : MvPolynomial (Fin (n + 1)) k), p.totalDegree ≤ (s + 2) ^ 4 ∧
  ∀ O, Over k O → (∀ i, z i ∈ O) → O.valuation (aeval z p) = 1 → PeriodIsogenyData (adjoin k (range z) : Set K) O ∧ ∀ τ ∈ T, O.valuation τ = 1
def is_dependent_over_set (n s B : ℕ) : Prop := lie_valuation_induction fun k K _ _ _ => ∀ (z : Fin n → K) θ T, bounded_transcendence_basis_and_generators k s z θ T → ∃ Ξ : Finset K, Ξ.card ≤ B ∧ (∀ ξ ∈ Ξ, auxiliary_matrix_minor k z B ![ξ]) ∧ IterateGrowthBounds k (Fin n) (T : Set K) Ξ
def successor_growth_step : Prop := ∀ n s B, is_dependent_over_set n ((s + 2) ^ (s + 2) ^ 9) B → is_dependent_over_set (n + 1) s ((B + (s + 2) ^ (s + 2) ^ 9) ^ 2)
def valued_field_extension_condition : Prop := directional_polynomial_function_condition 1 fun s B => ∀ n, is_dependent_over_set n s B

def bounded_correspondence_of_valuation_approximation : Prop := directional_polynomial_function_condition 1 fun s C => local_section_map_property fun k _ σ _ _ _ _ _ _ _ D x => card σ ≤ s → ∀ l u, tuple_valuation_approximation_condition D s l x u → Bou_100 k C x
def theta_locus_cardinality_criterion : Prop := local_section_map_property fun k K σ _ _ _ _ _ _ _ D x => ∀ s (y : σ → K) i, 1 ∈ range x → Bou_100 k s x → range y ⊆ range x → {O | is_valuation_minimal k O y i}.encard ≤ s ∧ ∀ O π, is_valuation_minimal k O y i → siegel_uniformization_1 O π →
  (∀ p ≠ (0 : MvPolynomial σ k), O.valuation π ^ (s * p.totalDegree) ≤ O.valuation (aeval y p)) ∧ (∀ l, x l ≠ 0 → O.valuation π ^ (s * s) ≤ O.valuation (x l)) ∧
    ∀ u : σ → K, (∀ j, u j ∈ O) → O.valuation (π ^ s * eval_complexity_bound D u) ≤ O.valuation (eval_complexity_bound D y)
def polynomial_relation_condition_18 : Prop := uniform_local_cover_condition fun k K σ _ _ _ _ _ _ D => ∀ O (v h : σ → K) i N, is_valuation_minimal k O v i → siegel_uniformization_1 O (v i) → (∀ j, h j ∈ O ∧ O.valuation (v i) ^ N ≤ O.valuation (h j)) →
  O.valuation (eval_complexity_bound D h) ≤ O.valuation (eval_complexity_bound D v * ∏ j, h j) ∨ ∃ (i₀ : σ) (y : σ → K), is_valuation_minimal k O y i₀ ∧ y i₀ = h i₀ ∧ ∀ j ≠ i₀, ∃ p ≤ N, ∃ q ≤ N, y j = h j ^ p / h i₀ ^ q
def theta_addition_law_of_etale_solutions : Prop := local_section_map_property fun k K σ _ _ _ _ _ _ _ D ξ => ∀ s m g, 1 ∈ range ξ → Bou_100 k s ξ → IterateGrowthBounds k σ ∅ (range ξ) → (∀ O (u y : σ → K) i, is_valuation_minimal k O u i →
  ((∀ j ≠ i, u j ∈ range ξ) ∧ range y ⊆ range ξ ∧ valuation_subring_tuple_condition k O y) ∨ (∀ j, ∃ a b, ∃ p ≤ s ^ 4, ∃ q ≤ s ^ 4, u j = ξ a ^ p / ξ b ^ q) → EtaleSolution D O m g 1) → g ∈ ThetaAdditionLaw D m
def valuation_over_condition : Prop := directional_polynomial_function_condition 1 fun s C => local_section_map_property fun k K σ ι _ _ _ _ _ _ D ξ => card ι ≤ s → 1 ∈ range ξ → Bou_100 k s ξ → IterateGrowthBounds k σ ∅ (range ξ) →
  ∃ M ≤ C, ∃ x : Fin M → K, range ξ ⊆ range x ∧ auxiliary_matrix_minor k ξ C x ∧ IsTerm D x

def siegel_family_number_field_valuation_condition : Prop := directional_polynomial_function_condition 1 fun σ C => uniform_hypersurface_condition fun k _ => ∀ N ≤ σ, ∀ (X : Set (Fin N → k)) (L : Type) [Field L] [Algebra k L] (ξ : Fin N → L) (a : Fin σ → MvPolynomial (Fin N) k) (b : MvPolynomial (Fin N) k),
  UniformBounds_1.GeneralPosition_1.CutOutInWeight_1 σ X → (∀ P, aeval ξ P = 0 ↔ ∀ x ∈ X, eval x P = 0) → (∀ i, (a i).totalDegree ≤ σ) → b.totalDegree ≤ σ → Bou_100 k C fun i => aeval ξ (a i) / aeval ξ b
def number_field_polynomial_bound_16 : Prop := directional_polynomial_function_condition 1 fun σ c => ∀ N ≤ σ, ∀ m ≤ σ, uniform_local_cover_condition fun k K κ _ _ _ _ _ y D => ∀ ξ : Fin N → K, range y ⊆ range ξ → adjoin k (range ξ) = ⊤ →
  (∀ θ ∈ UniformBounds_1.map_aeval_eq_zero_of_ker_le k ξ, ∃ P ≠ (0 : MvPolynomial (Option κ) k), P.totalDegree ≤ σ ∧ aeval (Option.elim · θ y) P = 0) →
    ∃ d ≠ 0, ∀ g, PairedRepresentationBounds D m (fun O => UniformBounds_1.ht ξ O ^ (2 * N * m)) g → d * g ∈ Submodule.span k (insert 1 (range ξ)) ^ c
def general_type_finite_sup_condition : Prop := directional_polynomial_function_condition 2 fun σ B => uniform_hypersurface_condition fun k _ => Uncountable k → ∀ N ≤ σ, ∀ X : Set (Fin N → k), UniformBounds_1.GeneralPosition_1.CutOutInWeight_1 σ X → ∃ 𝒵 : Set (Set _), 𝒵.encard ≤ B ∧ ⋃₀ 𝒵 = X ∧ ∀ Z ∈ 𝒵, DynamicalSetting_1.Irred_1 X Z ∧ UniformBounds_1.GeneralPosition_1.CutOutInWeight_1 B Z
def period_tuple_condition : Prop := directional_polynomial_function_condition 3 fun σ B => uniform_hypersurface_condition fun k _ => Uncountable k → ∀ N ≤ σ, ∀ X : Set (Fin N → k), UniformBounds_1.GeneralPosition_1.CutOutInWeight_1 σ X → ∃ S : Set (Fin N → k), S.encard ≤ B ∧ ∀ x ∈ X, ∃ s ∈ S, x = s ∨ ProjectiveBoxChart X x s
def valuation_extension_condition_17 : Prop := directional_polynomial_function_condition 1 fun σ B => uniform_hypersurface_condition fun k _ => ∀ (τ ι ν : Type) [Fintype τ] [Fintype ι] [Fintype ν] (N : MvPolynomial (τ ⊕ ι ⊕ ν) k), card τ + card ι + card ν ≤ σ → N.totalDegree ≤ σ → ∀ δ,
  ∃ M ≤ B, ∃ (X : Set (Fin M → k)) (e : ν ↪ Fin M), UniformBounds_1.GeneralPosition_1.CutOutInWeight_1 B X ∧ (· ∘ e) '' X = {t | ∃ c ≠ (0 : MvPolynomial ι k), ∃ P : MvPolynomial τ (MvPolynomial ι k), coefficient_degree_condition δ P ∧ exists_subst_hom_preserving_constant t N = C c * P}
def integer_matrix_family_condition : Prop := directional_polynomial_function_condition 4 fun s B => universal_height_condition fun k K σ _ _ _ _ _ => IsAlgClosed k → Uncountable k → ∀ M ≤ s, ∀ x : Fin M → K, 1 ∈ range x → adjoin k (range x) = ⊤ → Bou_100 k s x → ∀ U : Fin (B + 1) → Fin s → K,
  (∀ i, U i ≠ 0 ∧ ∀ l, U i l ∈ UniformBounds_1.map_aeval_eq_zero_of_ker_le k x ^ s) → ∃ i j, i < j ∧ ∃ g, ∀ J, ∃ φ ≠ (0 : K), ∀ O b, BoundedMatrixComparison k x σ O b → O.valuation φ * sup_coordinate_valuation O (U j) ^ J ≤ sup_coordinate_valuation O (U i) ^ J * ht x O ^ g
def intermediate_field_valuation_extension_property : Prop := directional_polynomial_function_condition 1 fun s a => uniform_local_cover_condition fun k K σ _ _ _ _ _ _ D => card σ ≤ s → ∀ (ι : Type) [Fintype ι] (x : ι → K) l u b (J : σ → ι), tuple_valuation_approximation_condition D s l x u → let y := fun i => x (J i) / x b
  AlgebraicIndependent k y → ∀ j > 0, ∀ t ∈ ThetaAdditionLaw D (l * j), ∀ t' ∈ ThetaAdditionLaw D (l * j), ∃ p ≠ (0 : MvPolynomial σ k), p.totalDegree ≤ a * j ∧ ∀ O, Over k O → O.valuation (aeval y p * (t / t')) ≤ ht y O ^ (a * j)
def field_tower_derivation_property (s : ℕ) (p : ∀ (k K σ : Type) [Field k] [Field K] [Algebra k K] [Fintype σ] [DecidableEq σ], (σ → Derivation k K K) → ∀ M, (Fin M → K) → ℕ → Prop) : Prop :=
  uniform_local_cover_condition fun k K σ _ _ _ _ _ _ D => IsAlgClosed k → Uncountable k → Nonempty σ → ∀ M ≤ s, ∀ (x : Fin M → K) l u, 1 ∈ range x → adjoin k (range x) = ⊤ → IsTerm D x → Bou_100 k s x → tuple_valuation_approximation_condition D s l x u → padic_matrix_condition D s x →
    p k K σ D M x l
def valuation_bound_for_powered_evaluation : Prop := directional_polynomial_function_condition 2 fun s e => field_tower_derivation_property s fun k K σ _ _ _ _ _ D M x l => ∀ m > 0, m < l → ∀ O b (J : σ → Fin M) π, differential_height_operator_expansion k x O b J → siegel_uniformization_1 O π → map_111 D (l * (2 * s + 1)) O π ∨
  ∃ r ≤ e * (2 * s + 1), ((valuation_subring_tuple_condition k O fun a => x (J a) / x b) → r = 0) ∧ ∃ g, PairedRepresentationBounds D (m + 2 * e) (fun O => ht x O ^ (s + 4 * card σ * e)) g ∧
    ∀ u : σ → K, (∀ j, u j ∈ O) → O.valuation (π ^ r * x b ^ (s + 4 * card σ * e) * eval_complexity_bound D u ^ (m + 2 * e)) ≤ O.valuation g
def valuation_extension_assumption : Prop := directional_polynomial_function_condition 2 fun s B => field_tower_derivation_property s fun k K _ _ _ _ _ _ D _ x l => ∀ m < l, ∀ c ≤ s, ∃ ψ ≠ (0 : K), ∃ U : Fin B → K, UniformBounds_1.map_aeval_eq_zero_of_ker_le k U = valuation_bounded_submodule D m (fun O => ht x O ^ c) ∧ ∀ i, ψ * U i ∈ UniformBounds_1.map_aeval_eq_zero_of_ker_le k x ^ B
def valuation_extension_hypothesis_5 : Prop := ∀ s, field_tower_derivation_property s fun k K σ _ _ _ _ _ D M x l => ∀ j, ∀ f : K, (∀ O b (J : σ → Fin M) π, differential_height_operator_expansion k x O b J → siegel_uniformization_1 O π → map_111 D (l * j) O π ∨ f ∈ O) → IsAlgebraic k f
def bounded_hypersurface_condition_2 : Prop := directional_polynomial_function_condition 5 fun s B => field_tower_derivation_property s fun _ _ _ _ _ _ _ _ _ _ _ l => l ≤ B
def valuation_extension_condition_13 : Prop := directional_polynomial_function_condition 6 fun s B => finite_place_sum s B True ℂ
def local_valuation_bound_1 : Prop := directional_polynomial_function_condition 7 fun s B => ∀ (k : Type) [Field k] [Algebra base_field k], extension_valuation_condition base_field k → finite_place_sum s B False k
def residue_valuation_condition : Prop := ∃ C : ℕ → ℕ → ℕ, (∀ n m, C n m ≤ E 100 (n + m)) ∧ ∀ n, ∀ m > 0, (∀ d < n, SurjectiveParabolicLieEndomorphism d m) → uniform_local_cover_condition fun k K σ _ _ _ _ _ _ D => ∀ [Algebra base_field k], extension_valuation_condition base_field k → GeometricReductionHypotheses k K → GeneralType_1 k K → card σ = n →
  ∀ μ > 0, ∀ w, ∀ b > 0, w ≤ μ * b → b ^ n < finrank k (ThetaAdditionLaw D w) → ∃ l > 0, l ≤ C n m * μ ∧ Ari_100 k K l
def com_125 : Prop := ∃ f : ℕ → ℕ → ℕ, (∀ n m, f n m ≤ E (100 ^ 8) (n + m)) ∧ ∀ n, ∀ m > 0, (∀ d < n, SurjectiveParabolicLieEndomorphism d m) → 0 < f n m ∧ SurjectiveParabolicLieEndomorphism n (f n m)
def polynomial_filtration_condition_2 : Prop := com_125 → ExplicitConstantsForm_1
end UniformPoints_1.W
