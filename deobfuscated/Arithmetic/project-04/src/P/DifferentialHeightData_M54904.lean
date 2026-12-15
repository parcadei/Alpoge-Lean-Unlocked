import P.NumberFieldCoordinateConditions_M69038

set_option autoImplicit false
noncomputable section
namespace ValuedSubmodule_1
open IntermediateField GT ValuedFieldExtensions_6 ValuedFieldExtensions_3.DifferentialGeneratingSystem.J Submodule Set UniformBounds_1 Classical Pointwise
open DynamicalSetting_1 (base_field)
section differential_membership_iff
variable {k Ω R L κ τ ι I : Type} [Field k] [Field Ω] [Field R] [Field L] [Algebra Ω R] [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ]
def polynomial_family_relation (T : Finset R) : Prop := ∃ a ∈ T, a ≠ 0
def homogeneous_eval_ne_zero_and_place (O : ValuationSubring R) (T : Finset R) : O.ValueGroup := T.sup O.valuation
variable (Ω) in
structure DifferentialSpanCertificate (y : κ → R) (D : κ → R → R) (x : ι → R) (θ : R) (e N : ℕ) (U : Submodule Ω R) : Prop where
  mem : insert 1 (range y) ⊆ range x
  ne : θ ≠ 0
  cert : span Ω {θ} * map_aeval_eq_zero_of_ker_le Ω x ^ (N + e * (Fintype.card κ + 1) + 1) ≤ directional_polynomial_function_condition Ω D x ^ e * U * map_aeval_eq_zero_of_ker_le Ω x ^ N
def TorsionUniformization_1 (D : κ → Derivation Ω R R) (T : Finset R) (e : ℕ) : Prop := 0 < e ∧ polynomial_family_relation T ∧ ∃ θ ≠ 0, ∃ S : Finset R, 1 ∈ S ∧ adjoin Ω (S : Set R) = ⊤ ∧ ∀ a ∈ S, PairedRepresentationBounds D e (homogeneous_eval_ne_zero_and_place · T) (θ * a)
def section_coordinate_condition [Algebra k L] (D : τ → Derivation k L L) (s : ℕ) (w : ∀ O : ValuationSubring L, O.ValueGroup) (q : ValuationSubring L → Prop) (g : L) : Prop :=
  ∀ O, DualDerivationBasis k O → (∀ β, w O < O.valuation β ^ s → EtaleSolution D O 1 g (O.valuation β)) ∧ (q O → EtaleSolution D O 1 g 1)
variable [Algebra Ω L] [Fintype I] [DecidableEq I] [Algebra k L] (t : τ → Ω) (y : κ → R) (j : I → R →ₐ[Ω] L)
variable (k) in
def chart_arithmetic_condition (m : ℕ) (b : Finset Ω) (T : Finset R) (g : L) : Prop :=
  ∀ D, OrthogonalTripotentDecomposition (k := k) (Z t y j) D → PairedRepresentationBounds D m (fun O => homogeneous_eval_ne_zero_and_place O (b.image (algebraMap Ω L)) * ∏ i, homogeneous_eval_ne_zero_and_place O (T.image (j i))) g
variable (k) in
def lie_germ_condition (s : ℕ) (b₀ : Finset Ω) (w a b : Finset R) (g : L) : Prop := ∀ D, OrthogonalTripotentDecomposition (k := k) (Z t y j) D →
  section_coordinate_condition D s (fun O => ht (algebraMap Ω L ∘ t) O ^ (Fintype.card τ * s) * ∏ i, homogeneous_eval_ne_zero_and_place O (w.image (j i)))
    (fun O => (∀ c ∈ b₀, algebraMap Ω L c ∈ O) ∧ ∀ i, homogeneous_eval_ne_zero_and_place O (b.image (j i)) ≤ homogeneous_eval_ne_zero_and_place O (a.image (j i))) g
variable (Ω) in
structure DifferentialHeightData (D : κ → Derivation Ω R R) (s : ℕ) (w a b : Finset R) (V : Submodule Ω R) : Prop where
  top : adjoin Ω (range y) = ⊤
  pos : 0 < s
  gen : adjoin Ω {c | ∃ g ∈ w, ∃ g' ∈ w, c = g / g'} = ⊤
  exi_138 : ∃ ρ ≠ 0, ∀ O, Over Ω O → O.valuation ρ * ht y O ^ ((Fintype.card κ + 3) * s) ≤ homogeneous_eval_ne_zero_and_place O w
  off : ∃ ρ ≠ 0, ∀ O, Over Ω O → homogeneous_eval_ne_zero_and_place O b ≤ homogeneous_eval_ne_zero_and_place O a → homogeneous_eval_ne_zero_and_place O w ≤ 1 ∧ O.valuation ρ * ht y O ≤ 1
  fg : V.FG
  mem : ∀ g, section_coordinate_condition D s (homogeneous_eval_ne_zero_and_place · w) (fun O => homogeneous_eval_ne_zero_and_place O b ≤ homogeneous_eval_ne_zero_and_place O a) g → g ∈ V
end differential_membership_iff
def derivation_tower_condition_1 (k : Type) [Field k] (p : ∀ (Ω R τ κ : Type) [Field Ω] [Field R] [Algebra k Ω] [Algebra Ω R] [Algebra k R] [IsScalarTower k Ω R] [Fintype τ] [DecidableEq τ]
    [Fintype κ] [DecidableEq κ], (τ → Ω) → (κ → R) → (κ → Derivation Ω R R) → Prop) : Prop :=
  ∀ (Ω R τ κ : Type) [Field Ω] [Field R] [Algebra k Ω] [Algebra Ω R] [Algebra k R] [IsScalarTower k Ω R] [Fintype τ] [DecidableEq τ] [Fintype κ] [DecidableEq κ]
    t y D, extension_valuation_condition k Ω → IsTranscendenceBasis k t → OrthogonalTripotentDecomposition y D → GeometricReductionHypotheses Ω R → p Ω R τ κ t y D

def divisorial_valuation_condition : Prop := uniform_local_cover_condition fun k _ _ _ _ _ _ _ _ D => ∀ m w g, polynomial_family_relation w → PairedRepresentationBounds D m (homogeneous_eval_ne_zero_and_place · w) g → ∀ O, Over k O → EtaleSolution D O m g (homogeneous_eval_ne_zero_and_place O w)
def local_coordinate_bound_of_large_subset : Prop := PrimeFamilyCompatibility fun k Ω R _ _ _ _ _ _ => ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (y : κ → R) D, OrthogonalTripotentDecomposition (k := Ω) y D → ∀ m w (G : Finset R), polynomial_family_relation w → (∀ g ∈ G, PairedRepresentationBounds D m (homogeneous_eval_ne_zero_and_place · w) g) →
  ∃ b : Finset Ω, 1 ∈ b ∧ ∀ O, Over k O → ∀ g ∈ G, EtaleSolution D O m g (homogeneous_eval_ne_zero_and_place O (b.image (algebraMap Ω R)) * homogeneous_eval_ne_zero_and_place O w)
def intermediate_field_valuation_condition_22 : Prop := differential_certificate_induction fun k _ => derivation_tower_condition_1 k fun Ω R τ _ _ _ _ _ _ _ _ _ _ _ t y D => ∀ (I : Type) [Fintype I] [DecidableEq I], embedding_family_condition k Ω R I fun L _ _ _ _ j =>
  ∀ D', OrthogonalTripotentDecomposition (k := k) (Z t y j) D' → ∀ (O : ValuationSubring L) m (g a : I → R), (∀ i, EtaleSolution D (O.comap (j i : R →+* L)) m (g i) ((O.comap (j i : R →+* L)).valuation (a i))) →
    EtaleSolution D' O m (∏ i, j i (g i)) (ht (algebraMap Ω L ∘ t) O ^ (2 * Fintype.card τ * m) * O.valuation (∏ i, j i (a i)))
def measure_continuity_condition_5 : Prop := valuative_chart_principle fun k F _ K _ _ _ _ _ _ _ _ j => GeometricReductionHypotheses k K → IndependentTriple F j → ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (z : σ → K) D D', OrthogonalTripotentDecomposition (k := k) z D → OrthogonalTripotentDecomposition (k := F) (j ∘ z) D' →
  ∀ m T, (∀ g, PairedRepresentationBounds D' m (homogeneous_eval_ne_zero_and_place · (T.image j)) (j g) ↔ PairedRepresentationBounds D m (homogeneous_eval_ne_zero_and_place · T) g) ∧ ∀ g, PairedRepresentationBounds D' m (homogeneous_eval_ne_zero_and_place · (T.image j)) g → g ∈ span F (j '' {g | PairedRepresentationBounds D m (homogeneous_eval_ne_zero_and_place · T) g})
def analytic_polynomial_bounds : Prop := differential_certificate_induction fun k _ => derivation_tower_condition_1 k fun Ω R _ _ _ _ _ _ _ _ _ _ _ _ t y D => ∀ (I : Type) [Fintype I] [DecidableEq I], embedding_family_condition k Ω R I fun _ _ _ _ _ j =>
  ∀ m b T g, chart_arithmetic_condition k t y j m b T g → g ∈ ∏ i, (span Ω {g | PairedRepresentationBounds D m (homogeneous_eval_ne_zero_and_place · T) g}).map (j i).toLinearMap
def intermediate_valuation_condition_36 : Prop := uniform_local_cover_condition fun Ω R _ _ _ _ _ _ y D => ∀ T e, TorsionUniformization_1 D T e → ∃ l > 0, ∃ (M : ℕ) (x : Fin M → R) (θ : R) (N : ℕ), DifferentialSpanCertificate Ω y (D ·) x θ (e * l) N (span Ω T ^ l)
def intermediate_valuation_bound_16 : Prop := uniform_local_cover_condition fun Ω R κ _ _ _ _ _ y D => ∀ M (x : Fin M → R) θ e N (T : Finset R), DifferentialSpanCertificate Ω y (D ·) x θ e N (span Ω T) → ∀ a, Fintype.card κ + 1 ≤ a →
  GermExpressionBound Ω (D ·) x θ a 1 ≠ ⊥ ∧ ∀ g ∈ GermExpressionBound Ω (D ·) x θ a 1, PairedRepresentationBounds D (e * a + 1) (homogeneous_eval_ne_zero_and_place · (T ^ a)) g
def intermediate_valuation_extension_condition_1 : Prop := derivation_tower_condition_1 base_field fun Ω R _ _ _ _ _ _ _ _ _ _ _ _ t y D => ∀ T e, TorsionUniformization_1 D T e → ∃ A > 0, ∃ b : Finset Ω,
  ∀ (I : Type) [Fintype I] [DecidableEq I], embedding_family_condition base_field Ω R I fun _ _ _ _ _ j => ∃ g ≠ 0, chart_arithmetic_condition base_field t y j (e * A + 1) b (T ^ A) g
def kronecker_local_valuation_condition : Prop := uniform_local_cover_condition fun Ω R κ _ _ _ _ _ y D => ∀ s w a b V, DifferentialHeightData Ω y D s w a b V → ∃ N > 1, ∃ ρ ≠ 0,
  span Ω {ρ} * span Ω (insert 1 (range y)) ^ ((Fintype.card κ + 2) * (s * N)) ≤ span Ω (w : Set R) ^ N
def intermediate_valuation_degree_condition : Prop := uniform_local_cover_condition fun Ω R _ _ _ _ _ _ y _ => adjoin Ω (range y) = ⊤ → ∀ (τ : Type) [Fintype τ] (δ : τ → Derivation ℤ R R) (W : Submodule Ω R) (ρ : R) n c,
  (∀ a c, δ a (algebraMap Ω R c) ∈ range (algebraMap Ω R)) → W.FG → ρ ≠ 0 → ∃ (A : ℕ) (K : ℕ → Submodule Ω R), ProjectiveKobayashiChain (δ ·) W K n ∧
    ∀ i ≤ n, K i ≠ ⊥ ∧ K i ≤ span Ω {ρ ^ (A + c)} * span Ω (insert 1 (range y)) ^ A
def intermediate_valuation_specialization_condition : Prop := derivation_tower_condition_1 base_field fun Ω R _ _ _ _ _ _ _ _ _ _ _ _ t y D => ∀ s w a b V, DifferentialHeightData Ω y D s w a b V → ∃ (r : ℕ) (ψ : Fin r → R) (h : R) (b₀ : Finset Ω),
  LinearIndependent Ω ψ ∧ (∀ i, ψ i ∈ V) ∧ h ≠ 0 ∧ (∀ c ∈ insert 1 (range y), h * c ∈ map_aeval_eq_zero_of_ker_le Ω ψ) ∧
    ∀ (Λ : Type) [Fintype Λ] [DecidableEq Λ], ∃ g ≠ (0 : Ω), embedding_family_condition base_field Ω R (Λ × Fin r) fun _ _ _ _ _ j => lie_germ_condition base_field t y j s b₀ w a b (g • exists_integral_commutator_expansion ψ j)
def piecewise_vanishing_card_bound : Prop := differential_certificate_induction fun k _ => derivation_tower_condition_1 k fun Ω R _ _ _ _ _ _ _ _ _ _ _ _ t y _ => ∀ s > 0, ∀ (b₀ : Finset Ω) (w a b a' b' : Finset R), polynomial_family_relation w → a ⊆ b → a' ⊆ b' →
  (∀ O, Over Ω O → homogeneous_eval_ne_zero_and_place O b ≤ homogeneous_eval_ne_zero_and_place O a → homogeneous_eval_ne_zero_and_place O a' ≤ homogeneous_eval_ne_zero_and_place O w * homogeneous_eval_ne_zero_and_place O b') → ∃ b₁ : Finset Ω, 1 ∈ b₁ ∧ ∀ (I : Type) [Fintype I] [DecidableEq I], embedding_family_condition k Ω R I fun _ _ _ _ _ j =>
    ∀ g, lie_germ_condition k t y j s b₀ w a b g → ∀ c : I → R, (∀ i, c i ∈ a ^ s * a') → chart_arithmetic_condition k t y j s b₁ (w * b ^ s * b') (g ^ s * ∏ i, j i (c i))
def polynomial_degree_condition_11 : Prop := differential_certificate_induction fun k _ => derivation_tower_condition_1 k fun Ω R _ _ _ _ _ _ _ _ _ _ _ _ t y D => ∀ m (b₀ : Finset Ω) (T a b : Finset R), polynomial_family_relation T → polynomial_family_relation a → a ⊆ b →
  (∀ g, PairedRepresentationBounds D m (homogeneous_eval_ne_zero_and_place · T) g → ∀ c ∈ b, PairedRepresentationBounds D m (homogeneous_eval_ne_zero_and_place · (T * a)) (g * c)) → ∀ (I : Type) [Fintype I] [DecidableEq I], embedding_family_condition k Ω R I fun _ _ _ _ _ j => ∀ g, chart_arithmetic_condition k t y j m b₀ T g →
    ∃ b₁ : Finset Ω, 1 ∈ b₁ ∧ ∀ c : I → R, (∀ i, c i ∈ b ∪ a * b₁.image (algebraMap Ω R)) → chart_arithmetic_condition k t y j m (insert 1 b₀) (T * (a * b₁.image (algebraMap Ω R))) (g * ∏ i, j i (c i))
end ValuedSubmodule_1
