import P.IterateGrowthBounds_M33989
import P.DerivationEmbeddingInvariance_M29818

set_option autoImplicit false
noncomputable section
namespace UniformPoints_1.P
open MvPolynomial IntermediateField Set Module
open UniformBounds_1 (lie_valuation_induction universal_height_condition uniform_local_cover_condition OrthogonalTripotentDecomposition EtaleSolution ConvexEquivariantParametrization DualDerivationBasis is_valuation_minimal siegel_uniformization_1 ht)
open UniformPoints_1.W (auxiliary_matrix_minor GeneratedFunctionAlgebra has_bounded_polynomial_representation)
open SmoothHypersurfaces_1.EffectiveForm_1 (val_166)
open ValuedFieldExtensions_6 (eval_eq_zero_of_mapped_theta_vanishing Over)
open ValuedFieldExtensions_3.DifferentialGeneratingSystem.J (eval_complexity_bound)
open Fintype (card)
open estimate_le_of_index_le.ConvexCoordinateChart
section differential_membership_iff
variable (k : Type) {K ι κ σ : Type} [Field k] [Field K] [Algebra k K] [Fintype ι] [Fintype κ] [Fintype σ] [DecidableEq σ]
def sum_109 (O : ValuationSubring K) (a : K) : ℕ := sSup {e | ∀ π, siegel_uniformization_1 O π → O.valuation a ≤ O.valuation π ^ e}
def coordinate_pair_subspace (A : Finset K) (h : σ → K) : Prop := (∀ i, h i ∈ A) ∧ ∃ D, OrthogonalTripotentDecomposition (k := k) h D ∧ ∀ i a, GeneratedFunctionAlgebra k A a → GeneratedFunctionAlgebra k A (D i a)
def Sc (z : ι → K) (p : K) (A : Finset K) (h : σ → K) (η : K) : Prop := coordinate_pair_subspace k A h ∧ η ∈ range z ∧ ∀ O : ValuationSubring K, Over k O → (∀ a ∈ A, a ∈ O) →
  O.valuation η = ht z O ∧ ((∀ i, O.valuation (h i) = 1) → O.valuation η = 1 ∧ O.valuation p = 1)
variable (σ) in
def valuative_approximation (z : ι → K) (p : K) (Ξ : Set K) : Prop := ∀ O : ValuationSubring K, Over k O → ∃ (A : Finset K) (h : σ → K) (η : K), ↑A ⊆ Ξ ∧ (∀ a ∈ A, a ∈ O) ∧ Sc k z p A h η
def analytic_transition_condition (O : ValuationSubring K) (h : σ → K) : Prop := ∃ (i : σ) (y : σ → K), is_valuation_minimal k O y i ∧ y i = h i ∧ ∀ j ≠ i, y j = h j ^ sum_109 O (h i) / h i ^ sum_109 O (h j)
def GradedFractionGenerators (n s : ℕ) (Λ : ℕ → Submodule k K) (x : ι → K) : Prop := (∀ i j, Λ i * Λ j ≤ Λ (i + j)) ∧ (∃ u ≠ 0, ∀ i, u * x i ∈ Λ 1) ∧ 1 ∈ Λ 0 ∧ ∀ j > 0, (Λ j).FG ∧ finrank k (Λ j) ≤ (s * j) ^ n
variable {k} (D : σ → Derivation k K K) (μ : ValuationSubring K → ℕ)
def fin_100 (O : ValuationSubring K) (m : ℕ) (g : K) (γ : O.ValueGroup) : Prop := ∀ π, siegel_uniformization_1 O π → EtaleSolution D O m (g * π ^ (m - m ⌈/⌉ μ O)) γ
def valuation_bound_of_derivation_stability (z : ι → K) (m c : ℕ) : Submodule k K := Submodule.span k {g | ConvexEquivariantParametrization D μ m (fun O => ht z O ^ c) g}
def padic_matrix_condition (c : ℕ) (z : ι → K) : Prop := ∀ m > 0, valuation_bound_of_derivation_stability D μ z m c ≠ ⊥
def ContainsSpecialLinear_1 (l : ℕ) (z : ι → K) : Prop := 0 < l ∧ ∃ u ≠ 0, ConvexEquivariantParametrization D μ l (fun O => (ht z O)⁻¹) u
variable (k) in
def differential_height_operator_expansion (s : ℕ) (x : ι → K) (O : ValuationSubring K) (b : ι) (J : σ → ι) : Prop := let y := fun a => x (J a) / x b
  BoundedMatrixComparison k x σ O b ∧ (valuation_subring_tuple_condition k O y ∧ μ O = 1 ∨ μ O ≤ s ∧ range y ⊆ range x ∧ ∃ i, is_valuation_minimal k O y i)
def IsTerm (s : ℕ) (z : κ → K) (x : ι → K) : Prop := (∀ O, Over k O → ∃ e, O.valuation e * ht z O = ht x O ∧ ∀ O', Over k O' → O'.valuation e * ht z O' ≤ ht x O') ∧
  ∀ m c g, (∀ O b (J : σ → ι), differential_height_operator_expansion k μ s x O b J → fin_100 D μ O m g (ht z O ^ c)) → g ∈ valuation_bound_of_derivation_stability D μ z m c
end differential_membership_iff

def local_cover_coefficient_compatibility : Prop := uniform_local_cover_condition fun k K σ _ _ _ _ _ _ D => ∀ μ O (h : σ → K) D' m g (e : K), DualDerivationBasis k O → OrthogonalTripotentDecomposition (k := k) h D' → (∀ i, h i ∈ O) → e ≠ 0 → let G := g * ((∏ i, h i) / eval_complexity_bound D h) ^ m / e
  (¬ analytic_transition_condition k O h → G ∈ O → fin_100 D μ O m g (O.valuation e)) ∧ (analytic_transition_condition k O h → (∀ i c, O.valuation (h i * D' i c) ≤ O.valuation c) ∧
    (fin_100 D μ O m g (O.valuation e) ↔ G ∈ O ∧ (G ≠ 0 → m ⌈/⌉ μ O ≤ sum_109 O G)))
def exists_valuation_preserving_comparisons : Prop := universal_height_condition fun k K σ _ _ _ _ _ => ∀ A (h : σ → K) O O' (r r' : ℕ), coordinate_pair_subspace k A h → (∀ a ∈ A, a ∈ O ∧ a ∈ O') → analytic_transition_condition k O h → analytic_transition_condition k O' h →
  (∀ G, GeneratedFunctionAlgebra k A G → O.valuation G < 1 → O'.valuation G < 1) → (∀ i, r * sum_109 O (h i) ≤ r' * sum_109 O' (h i)) → ∀ G ≠ 0, GeneratedFunctionAlgebra k A G → r * sum_109 O G ≤ r' * sum_109 O' G
def valuation_subring_encard_bound : Prop := universal_height_condition fun k K σ _ _ _ _ _ => ∀ A (h : σ → K), coordinate_pair_subspace k A h →
  ((fun O : ValuationSubring K => {G | GeneratedFunctionAlgebra k A G ∧ O.valuation G < 1}) '' {O | (∀ a ∈ A, a ∈ O) ∧ analytic_transition_condition k O h}).encard ≤ (2 ^ card σ * finrank (adjoin k (range h)) K : ℕ)
def valuation_extension_condition_134 : Prop := uniform_local_cover_condition fun k K σ _ _ _ _ _ _ D => ∀ μ (ι : Type) [Fintype ι] (z : ι → K) p A (h : σ → K) η, Sc k z p A h η → (∀ O, has_bounded_polynomial_representation k σ A O → valuation_subring_tuple_condition k O h ∧ ((∀ i, O.valuation (h i) = 1) ∨ analytic_transition_condition k O h)) ∧
  ∀ m c g, (∀ O, has_bounded_polynomial_representation k σ A O → fin_100 D μ O m g (ht z O ^ c) ∧ ((∀ i, O.valuation (h i) = 1) → μ O = 1)) → GeneratedFunctionAlgebra k A (g * ((∏ i, h i) / eval_complexity_bound D h) ^ m / η ^ c)
def valuation_restriction_condition_2 : Prop := ∀ F : ℕ → ℕ, Computable F → val_166 fun s T => ∀ (ι : Type) (col : ι → Fin s) (v : ι → Fin s → ℕ), ∃ N, s ≤ N ∧ F N ≤ T ∧
  ∀ i, ∑ a, v i a ≤ F N → ∃ j, col j = col i ∧ v j ≤ v i ∧ ∑ a, v j a ≤ N
def valuation_restriction_principle : Prop := val_166 fun s C => local_section_map_property fun k K σ ι _ _ _ _ _ _ D ξ => ∀ μ (κ : Type) [Fintype κ] (z : κ → K) p, card ι + card κ ≤ s → 1 ∈ range z → range z ⊆ range ξ → valuative_approximation k σ z p (range ξ) →
  (∀ A (h : σ → K) η O, ↑A ⊆ range ξ → Sc k z p A h η → (∀ a ∈ A, a ∈ O) → (has_bounded_polynomial_representation k σ A O → (∀ i, O.valuation (h i) = 1) → μ O = 1) ∧ (analytic_transition_condition k O h → ∀ i, μ O * sum_109 O (h i) ≤ s)) →
    ∃ M ≤ C, ∃ x : Fin M → K, range ξ ⊆ range x ∧ auxiliary_matrix_minor k ξ C x ∧ IsTerm D μ s z x

def intermediate_field_valuation_bound_5 : Prop := val_166 fun s a => uniform_local_cover_condition fun k K σ _ _ _ _ _ _ _ => ∀ (ι : Type) [Fintype ι] (x : ι → K) Λ, card σ ≤ s → 1 ∈ range x → GradedFractionGenerators k (card σ) s Λ x →
  (∀ b (J : σ → ι), let y := fun i => x (J i) / x b; AlgebraicIndependent k y → ∀ j > 0, ∀ t ∈ Λ j, ∀ t' ∈ Λ j, ∃ p ≠ (0 : MvPolynomial σ k), p.totalDegree ≤ a * j ∧
    ∀ O, Over k O → O.valuation (aeval y p * (t / t')) ≤ ht y O ^ (a * j)) ∧ (adjoin k (range x) = ⊤ → Bou_100 k a x ∧ (card ι ≤ s → ∀ j ≤ s, 0 < j → ∀ (V : Submodule k K), ∀ φ ≠ (0 : K),
      (∀ g ∈ V, φ * g ∈ Λ j) → ∃ ψ ≠ (0 : K), ∃ U : Fin a → K, UniformBounds_1.map_aeval_eq_zero_of_ker_le k U = V ∧ ∀ i, ψ * U i ∈ UniformBounds_1.map_aeval_eq_zero_of_ker_le k x ^ a))
def valuation_compatibility_condition_6 : Prop := uniform_local_cover_condition fun _ K σ _ _ _ _ _ _ D => ∀ μ (ι : Type) [Fintype ι] (x : ι → K) b (y u : σ → K) i m c, x b ≠ 0 → (∀ j, y j ∈ range fun l => x l / x b) → (∀ j ≠ i, u j ∈ range fun l => x l / x b) →
  eval_complexity_bound D y ≠ 0 → ∀ g ∈ valuation_bound_of_derivation_stability D μ x m c, x b ^ (c + 4 * card σ) * eval_complexity_bound D y ^ (m + 1) * eval_complexity_bound D (Function.update u i (g / (x b ^ c * eval_complexity_bound D y ^ m))) ∈ valuation_bound_of_derivation_stability D μ x (m + 2) (c + 4 * card σ)
def scaled_expansion_embedding_bound : Prop := uniform_local_cover_condition fun k K σ _ _ _ _ _ _ D => ∀ μ (ι : Type) [Fintype ι] (x : ι → K) O b (J : σ → ι) π m c e g, let w := eval_complexity_bound D fun a => x (J a) / x b
  1 ∈ range x → BoundedMatrixComparison k x σ O b → (valuation_subring_tuple_condition k O fun a => x (J a) / x b) → siegel_uniformization_1 O π → g ∈ valuation_bound_of_derivation_stability D μ x m c → O.valuation (π ^ (e + 1) * x b ^ c * w ^ m) ≤ O.valuation g →
    ∃ g' ∈ valuation_bound_of_derivation_stability D μ x (m + 2) (c + 4 * card σ), O.valuation (π ^ e * x b ^ (c + 4 * card σ) * w ^ (m + 2)) ≤ O.valuation g'
def field_tower_derivation_property (s : ℕ) (p : ∀ (k K σ : Type) [Field k] [Field K] [Algebra k K] [Fintype σ] [DecidableEq σ], (σ → Derivation k K K) → (ValuationSubring K → ℕ) → ∀ M, (Fin M → K) → ℕ → ℕ →
    (ValuationSubring K → K → Prop) → Prop) : Prop :=
  uniform_local_cover_condition fun k K σ _ _ _ _ _ _ D => IsAlgClosed k → Nonempty σ → ∀ μ (κ : Type) [Fintype κ] (z : κ → K), ∀ M ≤ s, ∀ c ≤ s, ∀ (x : Fin M → K) l l', 1 ∈ range x → adjoin k (range x) = ⊤ → IsTerm D μ s z x → Bou_100 k s x →
    auxiliary_matrix_minor k z c x → padic_matrix_condition D μ c z → ContainsSpecialLinear_1 D μ l' z → (∀ j > 0, (valuation_bound_of_derivation_stability D μ z (l * j) (2 * c * j)).FG ∧ finrank k (valuation_bound_of_derivation_stability D μ z (l * j) (2 * c * j)) ≤ (s * j) ^ card σ) → 0 < l →
      p k K σ D μ M x l c fun O π => ∀ j, ∀ t ∈ valuation_bound_of_derivation_stability D μ z (l * j) (2 * c * j), fin_100 D μ O (l * j) t (O.valuation π ^ j * ht z O ^ (2 * c * j))
def valuation_bound_for_powered_evaluation : Prop := val_166 fun s e => field_tower_derivation_property s fun k K σ _ _ _ _ _ D μ M x l c Γ => ∀ m > 0, m < l → ∀ O b (J : σ → Fin M) π, differential_height_operator_expansion k μ s x O b J → siegel_uniformization_1 O π → Γ O π ∨
  ∃ r ≤ (e + 1) * (2 * s + 3), ((valuation_subring_tuple_condition k O fun a => x (J a) / x b) → μ O = 1 → r = 0) ∧ ∃ g ∈ valuation_bound_of_derivation_stability D μ x (m + 2 * e) (c + 4 * card σ * e), ∀ u : σ → K, (∀ j, u j ∈ O) →
    O.valuation (π ^ r * x b ^ (c + 4 * card σ * e) * eval_complexity_bound D u ^ (m + 2 * e)) ≤ O.valuation (g * π ^ (m + 2 * e - (m + 2 * e) ⌈/⌉ μ O))
def valuation_extension_hypothesis_5 : Prop := ∀ s, field_tower_derivation_property s fun k K σ _ _ _ _ _ _ μ M x _ _ Γ => ∀ f : K, (∀ O b (J : σ → Fin M) π, differential_height_operator_expansion k μ s x O b J → siegel_uniformization_1 O π → Γ O π ∨ f ∈ O) → IsAlgebraic k f
def bounded_hypersurface_condition_2 : Prop := val_166 fun s B => field_tower_derivation_property s fun _ _ _ _ _ _ _ _ _ _ _ _ l _ _ => l ≤ B
def IrreducibleChartCriterion (s l : ℕ) {k K σ ι : Type} [Field k] [Field K] [Algebra k K] [Fintype σ] [DecidableEq σ] [Fintype ι] (D : σ → Derivation k K K) (μ : ValuationSubring K → ℕ) (z : ι → K) (p : K) : Prop :=
  ContainsSpecialLinear_1 D μ l z ∧ padic_matrix_condition D μ s z ∧ (∀ j > 0, (valuation_bound_of_derivation_stability D μ z (l * j) 0).FG ∧ finrank k (valuation_bound_of_derivation_stability D μ z (l * j) 0) ≤ (s * j) ^ card σ) ∧ ∀ O, (∀ i, z i ∈ O) → O.valuation p = 1 → μ O = 1
def valuation_extension_condition_181 : Prop := val_166 fun s B => local_section_map_property fun k K σ ι _ _ _ _ _ _ D ξ => IsAlgClosed k → Nonempty σ → ∀ μ (κ : Type) [Fintype κ] (z : κ → K) p l, card ι + card κ ≤ s → 1 ∈ range z → range z ⊆ range ξ →
  (∀ i, ξ i ≠ 0) → auxiliary_matrix_minor k z s ξ → valuative_approximation k σ z p (range ξ) → IrreducibleChartCriterion s l D μ z p → l ≤ B

def ind_102 {L : Type} [Field L] [Algebra ℂ L] {n M b : ℕ} (r : ℕ) (a : Fin b → Fin b → Fin M) (h : Fin b → Fin n → Fin b) (η : Fin b → Option (Fin (n + 1))) (R : Fin b → Fin b → MvPolynomial (Option (Fin n)) ℂ)
    (V : Fin b → Fin b → Fin n → MvPolynomial (Fin b) ℂ) (Q : (Fin b → Fin b) → Fin b → MvPolynomial (Fin b) ℂ) (z : Fin (n + 1) → L) (p : L) (ξ : Fin M → L) : Prop :=
  (∀ i, ξ i ≠ 0) ∧ (∀ w : Fin b → Fin b, ∑ c, (ξ (a c (w c)))⁻¹ * aeval (fun c => (ξ (a c (w c)))⁻¹) (Q w c) = 1) ∧ ∀ c, let e := (η c).elim 1 z; let β := (∏ i, ξ (a c (h c i))) ^ r
    (∀ o : Option (Fin (n + 1)), ∃ l, ξ (a c l) * e = o.elim 1 z) ∧ (∃ l, ξ (a c l) = β * e) ∧ (∃ l, ξ (a c l) * p = β) ∧ ∀ l, let y := fun o : Option (Fin n) => ξ (a c (o.elim l (h c)))
      aeval y (R c l) = 0 ∧ aeval y (pderiv none (R c l)) ≠ 0 ∧ ∀ i, aeval y (pderiv (some i) (R c l)) + aeval (ξ ∘ a c) (V c l i) * aeval y (pderiv none (R c l)) = 0
def RationalSymplecticTransport (b : ℕ) {n : ℕ} (P p : MvPolynomial (Fin (n + 1)) ℂ) : Prop := ∃ M ≤ b, ∃ r ≤ b, ∃ (A : Option (Fin M) → MvPolynomial (Fin (n + 1)) ℂ) (a : Fin b → Fin b → Fin M) (h : _) (η : _) (R : _) (V : _) (Q : _),
  (∀ o, (A o).totalDegree ≤ b) ∧ (∀ c l, (R c l).totalDegree ≤ b ∧ ∀ i, (V c l i).totalDegree ≤ b) ∧ (∀ w c, (Q w c).totalDegree ≤ b) ∧ (∃ z, eval z P = 0 ∧ eval z (A none) ≠ 0) ∧
    ∀ z ξ, eval z P = 0 → eval z (A none) ≠ 0 → (∀ i, eval z (A none) * ξ i = eval z (A (some i))) → ind_102 r a h η R V Q z (eval z p) ξ
def valuation_integrality_condition_1 : Prop := uniform_local_cover_condition fun k K σ _ _ _ _ _ _ _ => ∀ N (z : Fin N → K) (p : MvPolynomial (Fin N) k), adjoin k (range z) = ⊤ → (∀ i, z i ≠ 0) → aeval z p ≠ 0 → ∃ 𝒜 : Finset (Finset K),
  (∀ O, Over k O → ∃ A ∈ 𝒜, ∀ a ∈ A, a ∈ O) ∧ ∀ A ∈ 𝒜, ∃ (h : σ → K) (D : _) (e : ℕ), ∃ η ∈ insert 1 (range z), OrthogonalTripotentDecomposition (k := k) h D ∧
    ∀ a ∈ range h ∪ image2 (fun i a => D i a) univ A ∪ (· / η) '' insert 1 (range z) ∪ {(∏ i, h i) ^ e * η, (∏ i, h i) ^ e / aeval z p}, a ∈ Algebra.adjoin k (A : Set K)
def holds_in_bounded_towers (q : ∀ {n : ℕ}, MvPolynomial (Fin (n + 1)) ℂ → MvPolynomial (Fin (n + 1)) ℂ → Prop) {n : ℕ} (P p : MvPolynomial (Fin (n + 1)) ℂ) : Prop :=
  Irreducible P → (∃ z, eval z P = 0 ∧ eval z p ≠ 0 ∧ ∀ i, z i ≠ 0) → q P p
def symplectic_transport_of_irreducible : Prop := ∀ n (P p : MvPolynomial (Fin (n + 1)) ℂ), ∃ b, holds_in_bounded_towers (RationalSymplecticTransport b) P p
def valuation_extension_hypothesis_20 : Prop := ∀ (Γ : BoundedCoefficientFamily) b n (P p : ∀ a, MvPolynomial (Fin (n a + 1)) ℂ), GeometricallyPrimeLinearPresentation Γ b → GeometricallyPrimeLinearPresentation Γ n → complex_coordinate_families_condition Γ P → complex_coordinate_families_condition Γ p → DefinableFormula Γ fun a => holds_in_bounded_towers (RationalSymplecticTransport (b a)) (P a) (p a)
def irreducibility_valuation_extension_condition : Prop := val_166 fun s c => ∀ n ≤ s, ∀ P p : MvPolynomial (Fin (n + 1)) ℂ, P.totalDegree ≤ s → p.totalDegree ≤ s → ∃ b ≤ c, holds_in_bounded_towers (RationalSymplecticTransport b) P p
def weighted_chart_height_transfer : Prop := ∀ (K : Type) [Field K] [Algebra ℂ K] n b (z : Fin (n + 1) → K) P p, IsTranscendenceBasis ℂ (z ∘ Fin.succ) → adjoin ℂ (range z) = ⊤ → eval_eq_zero_of_mapped_theta_vanishing ℂ z = Ideal.span {P} → RationalSymplecticTransport b P p →
  ∃ M ≤ b, ∃ ξ : Fin M → K, (∀ i, ξ i ≠ 0) ∧ auxiliary_matrix_minor ℂ z b ξ ∧ valuative_approximation ℂ (Fin n) (Option.elim · 1 z) (aeval z p) (range ξ)
def valuation_extension_condition_13 : Prop := val_166 fun s B => ∀ (K : Type) [Field K] [Algebra ℂ K], ∀ n ≤ s, ∀ (z : Fin (n + 1) → K) D μ (p : MvPolynomial (Fin (n + 1)) ℂ) l, 0 < n → OrthogonalTripotentDecomposition (k := ℂ) (z ∘ Fin.succ) D → z 0 ≠ 0 →
  adjoin ℂ (range z) = ⊤ → (∃ P ≠ (0 : MvPolynomial _ ℂ), P.totalDegree ≤ s ∧ aeval z P = 0) → p.totalDegree ≤ s → aeval z p ≠ 0 → IrreducibleChartCriterion s l D μ z (aeval z p) → l ≤ B
end UniformPoints_1.P
