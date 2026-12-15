import P.ExistsSubstHomPreservingConstant_M19671
import P.IntegralExtensionCondition_M39647
import P.DifferentialValuationEstimate_M36587
import P.Bounded_M86236

set_option autoImplicit false
noncomputable section
namespace UniformPoints_1
open MvPolynomial IntermediateField Set GT Module
open UniformBounds_1 (lie_valuation_induction uniform_hypersurface_condition universal_height_condition uniform_local_cover_condition OrthogonalTripotentDecomposition extension_valuation_condition EtaleSolution PairedRepresentationBounds is_valuation_minimal siegel_uniformization_1 weighted_witt_matrix_condition ThetaAdditionLaw Ari_100 GeometricReductionHypotheses ht valuation_bounded_submodule)
open SmoothHypersurfaces_1.EffectiveForm_1 (val_166)
open ValuedFieldExtensions_6 (eval_eq_zero_of_mapped_theta_vanishing Over)
open ValuedFieldExtensions_3.DifferentialGeneratingSystem.J (eval_complexity_bound)
open Fintype (card)
open DynamicalSetting_1 (base_field)
open estimate_le_of_index_le.ConvexCoordinateChart
section differential_membership_iff
variable (k : Type) {K ι : Type} (σ : Type) [Field k] [Field K] [Algebra k K] [Fintype ι]
def FiniteComparisonData (ξ : ι → K) : Prop := ∀ q : ι → k, eval_eq_zero_of_mapped_theta_vanishing k ξ ≤ eval_eq_zero_of_mapped_theta_vanishing k q → ∃ J : σ → ι, ∀ w : ι → k, (∀ F ∈ eval_eq_zero_of_mapped_theta_vanishing k ξ, ∑ i, w i * eval q (pderiv i F) = 0) → w ∘ J = 0 → w = 0
def WeightedIrreducibilityBounds (x : ι → K) : Prop := ∀ b, x b ≠ 0 ∧ FiniteComparisonData k σ fun l => x l / x b
variable {σ} [Fintype σ] [DecidableEq σ]
def action_order_condition (ξ : ι → K) (J : σ → ι) (Δ : K) : Prop := Δ ∈ Algebra.adjoin k (range ξ) ∧ ∀ i ∉ range J, ∃ F ∈ eval_eq_zero_of_mapped_theta_vanishing k ξ, aeval ξ (pderiv i F) = Δ ∧ ∀ l ∉ range J, l ≠ i → aeval ξ (pderiv l F) = 0
def valuation_subring_tuple_condition (O : ValuationSubring K) (y : σ → K) : Prop := (∀ i, y i ∈ O) ∧ ∃ D', OrthogonalTripotentDecomposition (k := k) y D' ∧ ∀ a, weighted_witt_matrix_condition (D' a) O univ
variable {k} (D : σ → Derivation k K K)
def tuple_valuation_approximation_condition (s l : ℕ) (x : ι → K) (u : K) : Prop := 0 < l ∧ u ≠ 0 ∧ PairedRepresentationBounds D l (fun O => (ht x O)⁻¹) u ∧ ∀ b > 0, finrank k (ThetaAdditionLaw D (l * b)) ≤ (s * b) ^ card σ
def padic_matrix_condition (c : ℕ) (x : ι → K) : Prop := ∀ m > 0, ∃ g ≠ 0, PairedRepresentationBounds D m (fun O => ht x O ^ c) g
def map_111 (l : ℕ) (O : ValuationSubring K) (π : K) : Prop := ∀ j, ∀ t ∈ ThetaAdditionLaw D (l * j), EtaleSolution D O (l * j) t (O.valuation π ^ j)
end differential_membership_iff
def field_tower_derivation_property (s : ℕ) (p : ∀ (k K σ : Type) [Field k] [Field K] [Algebra k K] [Fintype σ] [DecidableEq σ], (σ → Derivation k K K) → ∀ M, (Fin M → K) → ℕ → Prop) : Prop :=
  uniform_local_cover_condition fun k K σ _ _ _ _ _ _ D => IsAlgClosed k → Nonempty σ → ∀ M ≤ s, ∀ (x : Fin M → K) l u, 1 ∈ range x → adjoin k (range x) = ⊤ → WeightedIrreducibilityBounds k σ x → Bou_100 k s x → tuple_valuation_approximation_condition D s l x u → padic_matrix_condition D s x → p k K σ D M x l
def local_section_map_property (p : ∀ (k K σ ι : Type) [Field k] [Field K] [Algebra k K] [Fintype σ] [DecidableEq σ] [Fintype ι], (σ → Derivation k K K) → (ι → K) → Prop) : Prop :=
  uniform_local_cover_condition fun k K σ _ _ _ _ _ _ D => ∀ (ι : Type) [Fintype ι] (ξ : ι → K), adjoin k (range ξ) = ⊤ → p k K σ ι D ξ

def finite_comparison_of_smooth_adjoin : Prop := local_section_map_property fun k _ σ _ _ _ _ _ _ _ _ ξ => Algebra.Smooth k (Algebra.adjoin k (range ξ)) → FiniteComparisonData k σ ξ
def polynomial_boundedness : Prop := local_section_map_property fun k _ σ ι _ _ _ _ _ _ _ ξ => IsAlgClosed k → FiniteComparisonData k σ ξ → ∀ O, Over k O → (∀ l, ξ l ∈ O) →
  ∃ (J : σ → ι) (Δ : _), action_order_condition k ξ J Δ ∧ O.valuation Δ = 1 ∧ IsTranscendenceBasis k (ξ ∘ J)
def valuation_tuple_of_minimality_and_basis : Prop := local_section_map_property fun k K σ ι _ _ _ _ _ _ _ ξ => ∀ (J : σ → ι) Δ O (u : σ → K) i, action_order_condition k ξ J Δ → IsTranscendenceBasis k (ξ ∘ J) → (∀ l, ξ l ∈ O) → O.valuation Δ = 1 →
  is_valuation_minimal k O u i → (∀ j ≠ i, u j ∈ range ξ) → valuation_subring_tuple_condition k O (ξ ∘ J)
def even_theta_relation_condition_2 : Prop := local_section_map_property fun k K σ _ _ _ _ _ _ _ _ ξ => ∀ Δ ∈ Algebra.adjoin k (range ξ), ∀ a, let p := fun O : ValuationSubring K => (∀ l, ξ l ∈ O) ∧ O.valuation Δ = 1 ∧ a ∉ O
  (∃ O, Over k O ∧ p O) → ∃ (O : _) (u : σ → K) (i : σ), is_valuation_minimal k O u i ∧ (∀ j ≠ i, u j ∈ range ξ) ∧ p O
def intermediate_field_descent_condition_4 : Prop := uniform_local_cover_condition fun k K σ _ _ _ _ _ _ D => ∀ O (y : σ → K), Over k O → valuation_subring_tuple_condition k O y → eval_complexity_bound D y ≠ 0 ∧ (∀ m g γ, EtaleSolution D O m g γ ↔ O.valuation g ≤ γ * O.valuation (eval_complexity_bound D y) ^ m) ∧
  ∀ π, siegel_uniformization_1 O π → ∀ p ≠ (0 : MvPolynomial σ k), O.valuation π ^ p.totalDegree ≤ O.valuation (aeval y p)
def valuation_extension_condition_9 : Prop := local_section_map_property fun k _ σ ι _ _ _ _ _ _ D x => IsAlgClosed k → 1 ∈ range x → WeightedIrreducibilityBounds k σ x → (∀ O b, BoundedMatrixComparison k x σ O b → ∃ J : σ → ι, valuation_subring_tuple_condition k O fun a => x (J a) / x b) ∧
  ∀ m g, (∀ O b, BoundedMatrixComparison k x σ O b → EtaleSolution D O m g 1) → g ∈ ThetaAdditionLaw D m
def RationalSymplecticTransport (b : ℕ) {n : ℕ} (P : MvPolynomial (Fin (n + 1)) ℂ) : Prop := ∃ M ≤ b, ∃ (A : Fin (M + 1) → MvPolynomial (Fin (n + 1)) ℂ) (Q : Option (Fin (n + 1)) → MvPolynomial (Fin (M + 1)) ℂ)
  (F : Fin (M + 1) → Fin b → MvPolynomial (Fin (M + 1)) ℂ), (∀ i, (A i).totalDegree ≤ b) ∧ (∀ o, (Q o).totalDegree ≤ b) ∧ (∀ c l, (F c l).totalDegree ≤ b) ∧
  let im := fun z c q => eval z P = 0 ∧ eval z (A c) ≠ 0 ∧ ∀ i, eval z (A c) * q i = eval z (A i)
  (∃ z q, im z 0 q ∧ (∀ i, q i ≠ 0) ∧ eval q (Q none) ≠ 0) ∧ (∀ z q, im z 0 q → ∀ i, eval q (Q (some i)) = z i * eval q (Q none)) ∧ (∀ z c q, im z c q → ∀ l, eval q (F c l) = 0) ∧
    ∀ c q, (∀ l, eval q (F c l) = 0) → ∃ J : Fin n → Fin (M + 1), ∀ w : Fin (M + 1) → ℂ, (∀ l, ∑ i, w i * eval q (pderiv i (F c l)) = 0) → w ∘ J = 0 → w = 0
def symplectic_transport_of_irreducible : Prop := ∀ n (P : MvPolynomial (Fin (n + 1)) ℂ), Irreducible P → ∃ b, RationalSymplecticTransport b P
def valuation_extension_hypothesis_20 : Prop := ∀ (Γ : BoundedCoefficientFamily) b n (P : ∀ a, MvPolynomial (Fin (n a + 1)) ℂ), GeometricallyPrimeLinearPresentation Γ b → GeometricallyPrimeLinearPresentation Γ n → complex_coordinate_families_condition Γ P → DefinableFormula Γ fun a => Irreducible (P a) → RationalSymplecticTransport (b a) (P a)
def irreducibility_valuation_extension_condition : Prop := val_166 fun s c => ∀ n ≤ s, ∀ P : MvPolynomial (Fin (n + 1)) ℂ, P.totalDegree ≤ s → Irreducible P → ∃ b ≤ c, RationalSymplecticTransport b P
def valuation_extension_of_transfer : Prop := symplectic_transport_of_irreducible → valuation_extension_hypothesis_20 → irreducibility_valuation_extension_condition
def weighted_chart_height_transfer : Prop := ∀ (K : Type) [Field K] [Algebra ℂ K] n b (z : Fin (n + 1) → K) P, eval_eq_zero_of_mapped_theta_vanishing ℂ z = Ideal.span {P} → RationalSymplecticTransport b P → ∃ M ≤ b, ∃ A : Fin (M + 1) → MvPolynomial (Fin (n + 1)) ℂ, (∀ i, (A i).totalDegree ≤ b) ∧
  let x := fun i => aeval z (A i) / aeval z (A 0); WeightedIrreducibilityBounds ℂ (Fin n) x ∧ (∀ i, z i ∈ adjoin ℂ (range x)) ∧ ∃ φ ≠ (0 : K), ∀ O, Over ℂ O → O.valuation φ * ht z O ≤ ht x O ^ b

def intermediate_field_valuation_extension_property : Prop := val_166 fun s a => uniform_local_cover_condition fun k K σ _ _ _ _ _ _ D => card σ ≤ s → ∀ (ι : Type) [Fintype ι] (x : ι → K) l u b (J : σ → ι), tuple_valuation_approximation_condition D s l x u → let y := fun i => x (J i) / x b
  AlgebraicIndependent k y → ∀ j > 0, ∀ t ∈ ThetaAdditionLaw D (l * j), ∀ t' ∈ ThetaAdditionLaw D (l * j), ∃ p ≠ (0 : MvPolynomial σ k), p.totalDegree ≤ a * j ∧ ∀ O, Over k O → O.valuation (aeval y p * (t / t')) ≤ ht y O ^ (a * j)
def valuation_extension_neighborhood_principle : Prop := uniform_local_cover_condition fun k K σ _ _ _ _ _ _ D => ∀ (ι : Type) [Fintype ι] (x : ι → K) O b (J : σ → ι) π m c e g, let w := eval_complexity_bound D fun a => x (J a) / x b
  1 ∈ range x → BoundedMatrixComparison k x σ O b → (valuation_subring_tuple_condition k O fun a => x (J a) / x b) → siegel_uniformization_1 O π → PairedRepresentationBounds D m (fun O => ht x O ^ c) g → O.valuation (π ^ (e + 1) * x b ^ c * w ^ m) ≤ O.valuation g →
    ∃ g', PairedRepresentationBounds D (m + 2) (fun O => ht x O ^ (c + 4 * card σ)) g' ∧ O.valuation (π ^ e * x b ^ (c + 4 * card σ) * w ^ (m + 2)) ≤ O.valuation g'
def valuation_bound_for_powered_evaluation : Prop := val_166 fun s e => field_tower_derivation_property s fun k _ σ _ _ _ _ _ D M x l => ∀ m > 0, m < l → ∀ O b (J : σ → Fin M) π, BoundedMatrixComparison k x σ O b → (valuation_subring_tuple_condition k O fun a => x (J a) / x b) → siegel_uniformization_1 O π → map_111 D (l * (2 * s + 1)) O π ∨
  ∃ g, PairedRepresentationBounds D (m + 2 * e) (fun O => ht x O ^ (s + 4 * card σ * e)) g ∧ O.valuation (x b ^ (s + 4 * card σ * e) * (eval_complexity_bound D fun a => x (J a) / x b) ^ (m + 2 * e)) ≤ O.valuation g
def valuation_extension_assumption : Prop := val_166 fun s B => field_tower_derivation_property s fun k K _ _ _ _ _ _ D _ x l => ∀ m < l, ∀ c ≤ s, ∃ ψ ≠ (0 : K), ∃ U : Fin B → K, UniformBounds_1.map_aeval_eq_zero_of_ker_le k U = valuation_bounded_submodule D m (fun O => ht x O ^ c) ∧ ∀ i, ψ * U i ∈ UniformBounds_1.map_aeval_eq_zero_of_ker_le k x ^ B
def valuation_extension_hypothesis_5 : Prop := ∀ s, field_tower_derivation_property s fun k K σ _ _ _ _ _ D _ x l => ∀ j, ∀ f : K, (∀ O b π, BoundedMatrixComparison k x σ O b → siegel_uniformization_1 O π → map_111 D (l * j) O π ∨ f ∈ O) → IsAlgebraic k f
def bounded_hypersurface_condition_2 : Prop := val_166 fun s B => field_tower_derivation_property s fun _ _ _ _ _ _ _ _ _ _ _ l => l ≤ B
def arithmetic_polynomial_hypothesis_2 : Prop := integer_matrix_family_condition → valuation_bound_for_powered_evaluation → valuation_extension_assumption → valuation_extension_hypothesis_5 → bounded_hypersurface_condition_2

def finite_place_sum (s B : ℕ) (v : Prop) (k : Type) [Field k] : Prop := ∀ (K : Type) [Field K] [Algebra k K], GeometricReductionHypotheses k K → ∀ n ≤ s, ∀ (z : Fin (n + 1) → K) D l u, 0 < n → OrthogonalTripotentDecomposition (k := k) (z ∘ Fin.succ) D →
  adjoin k (range z) = ⊤ → (∃ P ≠ (0 : MvPolynomial _ k), P.totalDegree ≤ s ∧ aeval z P = 0) → tuple_valuation_approximation_condition D s l z u → (v → padic_matrix_condition D (n + 1) z) → l ≤ B
def valuation_extension_condition_13 : Prop := val_166 fun s B => finite_place_sum s B True ℂ
def local_valuation_bound_1 : Prop := val_166 fun s B => ∀ (k : Type) [Field k] [Algebra base_field k], extension_valuation_condition base_field k → finite_place_sum s B False k
def valuation_extension_of_chart_and_hypersurface : Prop := irreducibility_valuation_extension_condition → weighted_chart_height_transfer → bounded_hypersurface_condition_2 → valuation_extension_condition_13
def padic_matrix_condition_of_theta_addition : Prop := uniform_local_cover_condition fun k _ σ _ _ _ _ _ z D => ∀ [Algebra base_field k], extension_valuation_condition base_field k → ∀ l > 0, ThetaAdditionLaw D l ≠ ⊥ → padic_matrix_condition D (card σ + 1) z
def local_valuation_bound_of_extension : Prop := padic_matrix_condition_of_theta_addition → valuation_extension_condition_13 → local_valuation_bound_1
def SurjectiveParabolicLieEndomorphism (n m : ℕ) : Prop := lie_valuation_induction fun k K _ _ _ => ∀ [Algebra base_field k], extension_valuation_condition base_field k → GeometricReductionHypotheses k K → Algebra.trdeg k K = n → GeneralType_1 k K → Ari_100 k K m
def residue_valuation_condition : Prop := ∃ C : ℕ → ℕ → ℕ, Computable₂ C ∧ ∀ n, ∀ m > 0, (∀ d < n, SurjectiveParabolicLieEndomorphism d m) → uniform_local_cover_condition fun k K σ _ _ _ _ _ _ D => ∀ [Algebra base_field k], extension_valuation_condition base_field k → GeometricReductionHypotheses k K → GeneralType_1 k K → card σ = n →
  ∀ μ > 0, ∀ w, ∀ b > 0, w ≤ μ * b → b ^ n < finrank k (ThetaAdditionLaw D w) → ∃ l > 0, l ≤ C n m * μ ∧ Ari_100 k K l
def com_125 : Prop := ∃ f : ℕ → ℕ → ℕ, Computable₂ f ∧ ∀ n, ∀ m > 0, (∀ d < n, SurjectiveParabolicLieEndomorphism d m) → 0 < f n m ∧ SurjectiveParabolicLieEndomorphism n (f n m)
def induction_bound_of_local_valuations : Prop := residue_valuation_condition → local_valuation_bound_1 → com_125
def multivariate_polynomial_condition_14 : Prop := val_166 fun n m => 0 < m ∧ lie_valuation_induction fun k K _ _ _ => GeometricReductionHypotheses k K → Algebra.trdeg k K ≤ n → GeneralType_1 k K → Ari_100 k K m
def polynomial_condition_of_valuation : Prop := com_125 → multivariate_polynomial_condition_14
def admissible_local_sections : Prop := multivariate_polynomial_condition_14 → intermediate_field_count_bound → PrimitiveElementPresentation → GeneralPosition_1.CompatibleThresholdExtension
def descends_to_subfield : Prop := multivariate_polynomial_condition_14 → complex_realization_of_matrix_row → homogeneous_separator_condition → Count_1 → GeneralPosition_1.FieldPointFunctor
def period_lattice_pairing_1 : Prop := multivariate_polynomial_condition_14 → Hyperbolic_1 → number_field_subfield_condition → RankLevelSizeBounds → GeneralPosition_1.number_field_zeta_condition
theorem hom_congruence_of_trace_nondegenerate (tb : integer_matrix_family_condition) (recursive_weight_bound : valuation_bound_for_powered_evaluation) (emb : valuation_extension_assumption) (fix : valuation_extension_hypothesis_5) (co : arithmetic_polynomial_hypothesis_2) (rc : symplectic_transport_of_irreducible) (weierstrass_invariants_and_torsion_mem : valuation_extension_hypothesis_20) (derivation_residue_set : valuation_extension_of_transfer) (weighted_product_pos_and_bound : weighted_chart_height_transfer) (lc : valuation_extension_of_chart_and_hypersurface) (integral_field_realization_norm_of_coords : padic_matrix_condition_of_theta_addition) (lq : local_valuation_bound_of_extension) (cl : residue_valuation_condition) (st : induction_bound_of_local_valuations)
    (le : polynomial_condition_of_valuation) : multivariate_polynomial_condition_14 := le (st cl (lq integral_field_realization_norm_of_coords (lc (derivation_residue_set rc weierstrass_invariants_and_torsion_mem) weighted_product_pos_and_bound (co tb recursive_weight_bound emb fix))))
end UniformPoints_1
