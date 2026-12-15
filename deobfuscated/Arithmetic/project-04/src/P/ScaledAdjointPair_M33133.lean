import P.ContainsSpecialLinear_M33025
import P.OrbitLabelCondition_M59243
import P.PrimitiveElementPresentation_M89957

set_option autoImplicit false
noncomputable section
namespace UniformPoints_1.P
open MvPolynomial IntermediateField Set GT Module
open UniformBounds_1 (uniform_local_cover_condition PrimeFamilyCompatibility OrthogonalTripotentDecomposition extension_valuation_condition PairedRepresentationBounds ConvexEquivariantParametrization ThetaAdditionLaw Box ideal_set_condition GeometricReductionHypotheses IndependentTriple ht exi_111)
open SmoothHypersurfaces_1.EffectiveForm_1 (val_166)
open ValuedFieldExtensions_6 (Over)
open Fintype (card)
open DynamicalSetting_1 (base_field)
section differential_membership_iff
variable {k : Type} (K : Type) {N σ : Type} [Field k] [Field K] [Field N] [Algebra k K] [Algebra K N] [Algebra k N]
def derivation_order_submodule [Fintype σ] [DecidableEq σ] (D : σ → Derivation k N N) (m : ℕ) : Submodule k K := Submodule.span k {g | algebraMap K N g ∈ ThetaAdditionLaw D m}
variable (k N)
def ScaledAdjointPair_1 (m : ℕ) : Prop := ∃ (σ : Type) (_ : Fintype σ) (_ : DecidableEq σ) (z : σ → K) (D : _), OrthogonalTripotentDecomposition (k := k) (algebraMap K N ∘ z) D ∧
  ∃ g ≠ (0 : K), PairedRepresentationBounds D m (fun O => (ht (algebraMap K N ∘ z) O)⁻¹) (algebraMap K N g)
end differential_membership_iff
def bounded_product_principle (p : ∀ (k K N : Type) [Field k] [Field K] [Field N] [Algebra k K] [Algebra K N] [Algebra k N], Prop) : Prop := PrimeFamilyCompatibility fun k K N _ _ _ _ _ _ => IsGalois K N → p k K N
def valuation_derivation_principle (p : ∀ (k K N σ : Type) [Field k] [Field K] [Field N] [Algebra k K] [Algebra K N] [Algebra k N] [Fintype σ] [DecidableEq σ], (σ → K) → (σ → Derivation k N N) → Prop) : Prop :=
  bounded_product_principle fun k K N _ _ _ _ _ _ => ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (z : σ → K) D, OrthogonalTripotentDecomposition (k := k) (algebraMap K N ∘ z) D → p k K N σ z D
def field_polynomial_compatibility_1 : Prop := valuation_derivation_principle fun k K N _ _ _ _ _ _ _ _ _ z D => ∃ D₀ μ, OrthogonalTripotentDecomposition (k := k) z D₀ ∧ (∀ O, 0 < μ O) ∧ ∀ (ι : Type) [Fintype ι] (x : ι → K) (c : ℤ) m g,
  ConvexEquivariantParametrization D₀ μ m (fun O => ht x O ^ c) g ↔ PairedRepresentationBounds D m (fun O => ht (algebraMap K N ∘ x) O ^ c) (algebraMap K N g)
def derivation_order_and_paired_bounds : Prop := valuation_derivation_principle fun k K N _ _ _ _ _ _ _ _ _ _ D => (∀ m, (∀ g ∈ ThetaAdditionLaw D m, Algebra.trace K N g ∈ derivation_order_submodule K D m) ∧ (derivation_order_submodule K D m).FG ∧ (∀ j > 0, ScaledAdjointPair_1 k K N m → ScaledAdjointPair_1 k K N (j * m)) ∧
  (ScaledAdjointPair_1 k K N m ↔ derivation_order_submodule K D m ≠ ⊥ ∧ Algebra.IsAlgebraic (adjoin k {a | ∃ g ∈ derivation_order_submodule K D m, ∃ g' ∈ derivation_order_submodule K D m, a = g / g'}) K)) ∧
    (GeneralType_1 k N → ∀ (ι : Type) [Fintype ι] (x : ι → N), ∃ m > 0, ∃ g ≠ (0 : K), PairedRepresentationBounds D m (fun O => (ht x O)⁻¹) (algebraMap K N g))
def polynomial_relation_condition_62 : Prop := valuation_derivation_principle fun k K N _ _ _ _ _ _ _ _ _ _ D => ∀ (F : Type) [Field F] [Algebra k F] [Algebra F K] [Algebra F N] [IsScalarTower k F K] [IsScalarTower F K N] [Algebra base_field k] lam W, extension_valuation_condition base_field k →
  GeometricReductionHypotheses k N → 0 < W → Box k F (derivation_order_submodule K D (lam * W) : Set K) (2 * W + 1) → (Function.Surjective (algebraMap F K) → ScaledAdjointPair_1 k K N (lam + 1)) ∧ (GeneralType_1 k N → ∀ m > 0, ∀ d : ℕ, ScaledAdjointPair_1 F K N m →
    Algebra.trdeg F K = d → ∃ w, ∀ J, (W * J + d).choose d ≤ exi_111 F (derivation_order_submodule K D ((lam + 1) * m * W * J + w) : Set K))
def tangent_size (v : Prop) (n m : ℕ) : Prop := bounded_product_principle fun k K N _ _ _ _ _ _ => ∀ [Algebra base_field k], extension_valuation_condition base_field k → (v → GeometricReductionHypotheses k N) → Algebra.trdeg k N = n → GeneralType_1 k N → ScaledAdjointPair_1 k K N m
def piecewise_vanishing_card_bound : Prop := ∀ n m, tangent_size True n m → tangent_size False n m
def residue_valuation_condition : Prop := ∃ C : ℕ → ℕ → ℕ, Computable₂ C ∧ ∀ n, ∀ m > 0, (∀ d < n, tangent_size True d m) → valuation_derivation_principle fun k K N σ _ _ _ _ _ _ _ _ _ D => ∀ [Algebra base_field k], extension_valuation_condition base_field k → GeometricReductionHypotheses k N → GeneralType_1 k N →
  card σ = n → ∀ μ > 0, ∀ w, ∀ b > 0, w ≤ μ * b → b ^ n < finrank k (derivation_order_submodule K D w) → ∃ l > 0, l ≤ C n m * μ ∧ ScaledAdjointPair_1 k K N l
def polynomial_specialization_condition_63 : Prop := uniform_local_cover_condition fun k _ σ _ _ _ _ _ z D => ∀ [Algebra base_field k] μ, extension_valuation_condition base_field k → (∀ O, 0 < μ O) → ∀ l > 0, valuation_bound_of_derivation_stability D μ z l 0 ≠ ⊥ → padic_matrix_condition D μ (card σ + 1) z
def theta_stabilizer_action_norm_bound : Prop := val_166 fun s a => uniform_local_cover_condition fun k K σ _ _ _ _ _ z D => ∀ μ, ∀ l > 2, ∀ u ≠ (0 : K), card σ ≤ s → ConvexEquivariantParametrization D μ l (fun O => (ht z O)⁻¹) u → padic_matrix_condition D μ s z →
  (∀ j > 0, (valuation_bound_of_derivation_stability D μ z (l * j) 0).FG ∧ finrank k (valuation_bound_of_derivation_stability D μ z (l * j) 0) ≤ (s * j) ^ card σ) → ∃ p ≠ (0 : MvPolynomial σ k), p.totalDegree ≤ a ∧
    ∀ O, Over k O → (∀ i, z i ∈ O) → O.valuation (aeval z p) = 1 → u ∈ O
def polynomial_independence_condition_1 : Prop := valuation_derivation_principle fun k K N σ _ _ _ _ _ _ _ _ z D => GeometricReductionHypotheses k N → ∀ (F L : Type) [Field F] [Field L] [Algebra k F] [Algebra F L] [Algebra k L] [IsScalarTower k F L] (j : N →ₐ[k] L), IndependentTriple F j →
  ∀ K' : IntermediateField F L, K' = adjoin F (range (j ∘ algebraMap K N)) → IsGalois K' L ∧ (∀ m, ScaledAdjointPair_1 F K' L m ↔ ScaledAdjointPair_1 k K N m) ∧ ∀ D' : σ → Derivation F L L, OrthogonalTripotentDecomposition (j ∘ algebraMap K N ∘ z) D' → ∀ m,
    (derivation_order_submodule K' D' m).map K'.val.toLinearMap = Submodule.span F (j ∘ algebraMap K N '' derivation_order_submodule K D m) ∧ (ideal_set_condition F (derivation_order_submodule K' D' m : Set K') ↔ ideal_set_condition k (derivation_order_submodule K D m : Set K))
def local_valuation_bound_1 : Prop := val_166 fun s B => bounded_product_principle fun k K N _ _ _ _ _ _ => ∀ [Algebra base_field k], extension_valuation_condition base_field k → GeometricReductionHypotheses k N → ∀ n ≤ s, ∀ (z : Fin (n + 1) → K) D, ∀ l > 0, ∀ u ≠ (0 : K), 0 < n →
  OrthogonalTripotentDecomposition (k := k) (algebraMap K N ∘ z ∘ Fin.succ) D → z 0 ≠ 0 → adjoin k (range z) = ⊤ → (∃ P ≠ (0 : MvPolynomial _ k), P.totalDegree ≤ s ∧ aeval z P = 0) →
    PairedRepresentationBounds D l (fun O => (ht (algebraMap K N ∘ z) O)⁻¹) (algebraMap K N u) → (∀ b > 0, finrank k (derivation_order_submodule K D (l * b)) ≤ (s * b) ^ n) → l ≤ B
def multivariate_polynomial_condition_14 : Prop := val_166 fun n m => 0 < m ∧ tangent_size True n m
def polynomial_extension_condition_20 : Prop := bounded_product_principle fun k K N _ _ _ _ _ _ => ∀ [Algebra base_field k] [Algebra base_field N] [IsScalarTower base_field k N], extension_valuation_condition k N → GeometricReductionHypotheses k N → ∃ (k₁ : IntermediateField base_field k) (N₁ : IntermediateField k₁ N)
  (K₁ : IntermediateField k₁ N₁), extension_valuation_condition base_field k₁ ∧ extension_valuation_condition k₁ N₁ ∧ GeometricReductionHypotheses k₁ N₁ ∧ IndependentTriple k N₁.val ∧ IsGalois K₁ N₁ ∧ (adjoin k (range (N₁.val ∘ algebraMap K₁ N₁)) : Set N) = range (algebraMap K N)
def fin_110 : Prop := multivariate_polynomial_condition_14 → orbit_label_condition
def root_coroot_compatibility_3 : Prop := UniformBounds_1.PrimitiveElementPresentation → orbit_label_condition → dedekind_arithmetic_condition_2
end UniformPoints_1.P
