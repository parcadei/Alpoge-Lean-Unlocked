import P.DegreeHeightCondition_M54094
import P.ExistsAlgClosedValuationExtension_M94603
import P.InvariantSiegelFamily_M34407
import P.IndependentFieldPresentation_M16595
import P.CoordinateMinor_M82343

noncomputable section
namespace ExplicitBounds_1.MultivariateArithmetic
open w_arith w_arith.V w_arith.V.EffectiveHeightBounds _root_.AbcStatement_1 NumberField MvPolynomial Module Matrix w_arith.V.EffectiveForm_1
  LocalArithmetic_1
open LocalArithmetic_1.is_surjective_mod_prime (exists_alg_closed_valuation_extension)
open Fintype (card)

def ChartedDeformationData {K F : Type} [Field K] [Field F] (z : w_arith.V.FieldValuedPoint K F) : Prop :=
  ∀ f ∈ z.A, z.val f ≠ 0 → f⁻¹ ∈ z.A

def point_complexity_bound (e : ℕ) {τ K F : Type} [Field K] [Field F] (y : τ → K)
    (z : w_arith.V.FieldValuedPoint K F) : Prop :=
  ∀ f, Alg_102 e y f → f ∈ z.A

structure AnalyticLocalSection : Type 1 extends FieldWithIntermediateField where
  γ : Type
  ι : Type
  [h_arg_10011 : Fintype γ]
  [h_arg_13064 : Fintype ι]
  c : γ → K
  w : ι → K
  m : ℕ
  j : Fin m → γ
  z : w_arith.V.FieldValuedPoint K ℚ
  isLocal : ChartedDeformationData z
  mem : (∀ k, c k ∈ z.A) ∧ (∀ l, w l ∈ z.A) ∧ ∀ i, T i ∈ z.A

attribute [instance] AnalyticLocalSection.h_arg_10011 AnalyticLocalSection.h_arg_13064

def bound (Λ : ℝ) (w : Option Nat.Primes) : ℝ := w.elim (Real.exp Λ) fun _ => 1

def paired_integrals_eq_diagonal (E : Finset Nat.Primes) : ℝ := ∑ q ∈ E, Real.log (q : ℕ)

namespace AnalyticLocalSection
variable (X : AnalyticLocalSection)

def y : Fin X.m ⊕ Fin X.s → X.K := Sum.elim (X.c ∘ X.j) X.T

def Pol_100 (g : ℕ) : Prop :=
  ArithmeticPolynomials.Field.IndependentFieldPresentation g X.toFieldWithIntermediateField X.y X.c X.w

def genus_height_bound_2 (g : ℕ) (J : ℝ) : Prop := (∀ l, ht (X.z.val (X.w l)) ≤ g * J) ∧ ∀ i,
    ht (X.z.val (X.T i)) ≤ g * J

def has_negligible_height (N : ℕ) (J : ℝ) : Prop := N ≤ J ∧ ∀ k, N * ht (X.z.val (X.c k)) ≤ J

def degree_radius_condition (e : ℕ) (r : ℝ) : Prop := Exceptional_1 e (X.z.val ∘ X.y) ∨ tuple_height_bound_1 e r (X.z.val
    ∘ X.T)

def Wro_100 (G : ℕ → ℕ) (g : ℕ) (J : ℝ) : Prop :=
  X.Pol_100 g ∧ X.genus_height_bound_2 g J ∧ ∃ g' ≥ g, X.has_negligible_height (G g') J ∧ ¬ X.degree_radius_condition (G g) (J / (g' + 1))

def ArithmeticScaleConditions (g e : ℕ) (J : ℝ) : Prop := X.Pol_100 g ∧ X.genus_height_bound_2 g J ∧ X.has_negligible_height e J ∧ point_complexity_bound e X.y X.z

def PrimePowerFiberScaling (g : ℕ) (Φ : Finset X.K) : Prop :=
  w_arith.V.EffectiveForm_1.Field.subgroup_growth_condition g X.y Φ ∧ (∀ f ∈ Φ, f ≠ 0) ∧ ∀ i, X.T i ∈ Φ ∧ 1 + X.T i ∈ Φ ∧ 1 +
      (X.T i)⁻¹ ∈ Φ

def SeparatedBasisData (g : ℕ) {κ : Type} (v : κ → Derivation ℚ X.K X.K) : Prop :=
  (∀ a, ∀ x ∈ X.κ, v a x = 0) ∧ LinearIndependent X.K v ∧ ∀ a i, Alg_102 g X.y (v a (X.T i))

def rational_derivation_family_condition (g : ℕ) {r : ℕ} (v : Fin r → Derivation ℚ X.K X.K) : Prop :=
  X.SeparatedBasisData g v ∧ ∀ a b, ⁅v a, v b⁆ ∈ Submodule.span X.K (Set.range v)

def parametrization_support_condition (E : Finset Nat.Primes) (w : Option Nat.Primes) (f : X.K) : Prop :=
  ∀ q, w = some q → q ∉ E → LocalArithmetic_1.rational_place_norm w (X.z.val f) = 1

def row {κ : Type} (v : κ → Derivation ℚ X.K X.K) (f : X.K) : κ → ℚ :=
    fun a => X.z.val (v a f / f)

open Classical in
def local_derivation_bound_1 (E : Finset Nat.Primes) (Φ : Finset X.K) {κ : Type} [Fintype κ] [DecidableEq κ]
    (v : κ → Derivation ℚ X.K X.K) (w : Option Nat.Primes) : ℝ :=
  LocalArithmetic_1.hilbert_growth_and_card_bound (LocalArithmetic_1.is_surjective_mod_prime.exists_alg_closed_valuation_extension w)
      fun f : Φ => if X.parametrization_support_condition E w f then X.row v f else 0

def compact_chart_density_gluing (E : Finset Nat.Primes) (Φ : Finset X.K) {κ : Type} [Fintype κ] [DecidableEq κ]
    (v : κ → Derivation ℚ X.K X.K) : ℝ := ∑ᶠ w, Real.log (X.local_derivation_bound_1 E Φ v w)

def exists_large_parameter_threshold (E : Finset Nat.Primes) (Φ : Finset X.K) {r : ℕ}
    (v : Fin r → Derivation ℚ X.K X.K) : ℝ :=
  X.compact_chart_density_gluing E Φ X.D - X.compact_chart_density_gluing E Φ v

def derivation_bound_condition (E : Finset Nat.Primes) (Φ : Finset X.K) {r : ℕ}
    (v : Fin r → Derivation ℚ X.K X.K) (Λ : ℝ) : Prop :=
  ∃ e : Matrix (Fin r) (Fin r) ℚ, e.det ≠ 0 ∧
    ∀ w, ∀ f ∈ Φ, X.parametrization_support_condition E w f → ∀ a, LocalArithmetic_1.rational_place_norm w ((e *ᵥ X.row v f) a) ≤ bound Λ w

def derivation_system_bound (E : Finset Nat.Primes) (Φ : Finset X.K) {r : ℕ} (v : Fin r → Derivation ℚ X.K X.K)
    (Λ : ℝ) : Prop :=
  ∃ θ : Fin r → ℚ, θ ≠ 0 ∧ ∀ w, ∃ (f : Fin r → X.K) (c : Fin r → ℚ),
    (∀ k, f k ∈ Φ ∧ X.parametrization_support_condition E w (f k) ∧ LocalArithmetic_1.rational_place_norm w (c k) ≤ bound (-Λ) w) ∧ der_117 v
        f ≠ 0 ∧
      ∀ a, θ a = ∑ k, c k * X.row v (f k) a

def genus_indexed_derivation_family_condition (g : ℕ) {r : ℕ} (v : Fin r → Derivation ℚ X.K X.K) : Prop :=
  ∃ (b : ℕ) (t : Fin b → X.K), b + r = X.s ∧ AlgebraicIndependent X.κ t ∧
    (∀ k, Alg_102 g X.y (t k)) ∧ ∀ a k, v a (t k) = 0

structure GermEmbedding (X X' : AnalyticLocalSection) where
  j : X.K →+* X'.K
  e : Fin X.s ↪ Fin X'.s
  coord : ∀ i, X'.T (e i) = j (X.T i)
  const : ∀ x ∈ X.κ, j x ∈ X'.κ
  size : ∀ g x, Alg_102 g X.y x → Alg_102 g X'.y (j x)
  val : ∀ x ∈ X.z.A, j x ∈ X'.z.A ∧ X'.z.val (j x) = X.z.val x

def GermEmbedding.germ_weight_compatibility {X X' : AnalyticLocalSection} (ε : GermEmbedding X X') {τ : Type} (ω : τ → ℚ) : Prop :=
  ∃ a : τ → X'.ι, (∀ t, X'.z.val (X'.w (a t)) = ω t) ∧ ∀ u : Derivation ℚ X'.K X'.K,
    (∀ x ∈ X'.κ, u x = 0) → (∀ x, u (ε.j x) = 0) → (∀ t, u (X'.w (a t)) = 0) → u = 0

def rational_weight_growth_condition (G : ℕ → ℕ) {τ : Type} (ω : τ → ℚ) (g e : ℕ) (J : ℝ) : Prop :=
  ∃ (X' : AnalyticLocalSection) (ε : GermEmbedding X X') (g₁ : ℕ), ε.germ_weight_compatibility ω ∧ g ≤ g₁ ∧ g₁ ≤ e ∧ X'.Wro_100 G g₁ J
end AnalyticLocalSection

variable (G G' : ℕ → ℕ)

def wronskian_product_bounds_transfer : Prop := ∀ (G G' : ℕ → ℕ) (X : AnalyticLocalSection) (g g₁ k : ℕ) (J : ℝ), Num_100 G → g ≤ g₁ → g₁ ≤
  G^[k] g → (∀ b ≥ g, G^[k + 3] b ≤ G' b) → X.Wro_100 G' g J → X.Wro_100 G g₁ J

def ded_100 : Prop := ∀ (X : AnalyticLocalSection) (g : ℕ) (J : ℝ), (X.Wro_100 G g J → X.ArithmeticScaleConditions g g J) ∧
  (X.ArithmeticScaleConditions g (G g) J → ∀ f, Alg_102 g X.y f → (f ≠ 0 → X.z.val f ≠ 0) ∧ ht (X.z.val f) ≤ G g *
      J ∧
    (f ∈ X.κ → ht (X.z.val f) ≤ G g * (1 + ∑ k, ht (X.z.val (X.c k)))))

def _root_.w_arith.V.EffectiveHeightBounds.arithmetic_polynomial_condition : Prop :=
  ∀ (X : AnalyticLocalSection) (g : ℕ) (J : ℝ) (τ : Type) [Fintype τ] (ω : τ → ℚ), card τ ≤ g →
  (∀ t, ht (ω t) ≤ g * J) → X.Wro_100 G' g J → X.rational_weight_growth_condition G ω g (G' g) J

def polynomial_system_elimination_condition : Prop := ∀ (X : AnalyticLocalSection) (E : Finset Nat.Primes) (Φ : Finset X.K) (r g : ℕ)
  (v : Fin r → Derivation ℚ X.K X.K) (Λ J : ℝ), X.ArithmeticScaleConditions g (G g) J → X.PrimePowerFiberScaling g Φ → X.SeparatedBasisData g v →
    X.derivation_system_bound E Φ v Λ ∨ X.derivation_bound_condition E Φ v (Λ + G g)

def field_tower_condition_4 : Prop := ∀ (X : AnalyticLocalSection) (E : Finset Nat.Primes) (Φ Φ' : Finset X.K) (r g : ℕ)
  (v : Fin r → Derivation ℚ X.K X.K) (J : ℝ), X.ArithmeticScaleConditions g (G g) J → X.PrimePowerFiberScaling g Φ → X.PrimePowerFiberScaling g Φ' →
    Φ ⊆ Φ' → X.SeparatedBasisData g v → X.exists_large_parameter_threshold E Φ v ≤ X.exists_large_parameter_threshold E Φ' v + G g

def derivation_family_rank_reduction : Prop := ∀ (X : AnalyticLocalSection) (E : Finset Nat.Primes) (Φ : Finset X.K) (r g : ℕ)
  (v : Fin r → Derivation ℚ X.K X.K) (Λ J : ℝ), X.Wro_100 G' g J → X.PrimePowerFiberScaling g Φ → X.rational_derivation_family_condition g v →
    -(g * J) ≤ Λ → X.derivation_system_bound E Φ v Λ →
      ∃ (X' : AnalyticLocalSection) (Φ' : Finset X'.K) (r' g₁ : ℕ) (v' : Fin r' → Derivation ℚ X'.K X'.K), r' < r ∧
        g ≤ g₁ ∧ X'.Wro_100 G g₁ J ∧ X'.PrimePowerFiberScaling g₁ Φ' ∧ X'.rational_derivation_family_condition g₁ v' ∧
            X.exists_large_parameter_threshold E Φ v + min Λ (r * Λ) ≤ X'.exists_large_parameter_threshold E Φ' v' + J / (g + 1)

def number_field_extension_condition_15 : Prop := ∀ (X : AnalyticLocalSection) (E : Finset Nat.Primes) (Φ : Finset X.K) (r g : ℕ)
  (v : Fin r → Derivation ℚ X.K X.K) (J : ℝ), X.ArithmeticScaleConditions g (G g) J → X.PrimePowerFiberScaling g Φ →
    X.rational_derivation_family_condition g v → (∀ Φ', X.PrimePowerFiberScaling (G g) Φ' → Φ ⊆ Φ' →
        X.derivation_bound_condition E Φ' v (-(J / (g + 1)))) → X.genus_indexed_derivation_family_condition (G g) v

def chart_gluing_field_extension_condition : Prop := ∀ (X : AnalyticLocalSection) (E : Finset Nat.Primes) (Φ : Finset X.K) (r g : ℕ)
  (v : Fin r → Derivation ℚ X.K X.K) (J : ℝ), X.Wro_100 G g J → X.PrimePowerFiberScaling g Φ → X.SeparatedBasisData g v →
    X.genus_indexed_derivation_family_condition g v → X.exists_large_parameter_threshold E Φ v ≤ paired_integrals_eq_diagonal E + J / (g + 1)

def degree_condition_3 (n : ℕ) : Prop := ∀ (X : AnalyticLocalSection) (E : Finset Nat.Primes) (Φ : Finset X.K) (r g : ℕ)
  (v : Fin r → Derivation ℚ X.K X.K) (J : ℝ), r < n → X.Wro_100 G g J → X.PrimePowerFiberScaling g Φ →
    X.rational_derivation_family_condition g v → X.exists_large_parameter_threshold E Φ v ≤ paired_integrals_eq_diagonal E + J / (g + 1)

def _root_.w_arith.V.EffectiveHeightBounds.admissible_degree_predicate (q : ℕ → Prop) : Prop :=
  ∀ (X : AnalyticLocalSection) (E : Finset Nat.Primes) (Φ : Finset X.K) (g : ℕ) (J : ℝ), q X.s →
    X.Wro_100 G g J → X.PrimePowerFiberScaling g Φ → X.derivation_bound_condition E Φ X.D (paired_integrals_eq_diagonal E + J / (g + 1))

def height_discriminant_specialization_criterion : Prop :=
  ∀ (g : ℕ) (σ ν : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]
    (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ), card (σ ⊕ ν) ≤ g → (∀ i, Bounded_1 g (ρ i)) →
        ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ g →
    ∀ (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F) (a : InfinitePlace F → σ → σ ⊕ ν)
      (b : FinitePlace F → σ → σ ⊕ ν), w_arith.V.EffectiveForm_1.Tangent_1 ρ x v → G g ≤ ∑ l, ht (x l) →
          (∀ w, w_arith.V.EffectiveForm_1.coordinate_minor x v (a w) ≠ 0) → (∀ w, w_arith.V.EffectiveForm_1.coordinate_minor
              x v (b w) ≠ 0) →
      (1 / (g + 1) : ℝ) * ∑ l, Height.logHeight₁ (x l) + Real.log |(discr F : ℝ)| <
        w_arith.V.adelic_height (w_arith.V.EffectiveForm_1.coordinate_minor x v)
            (fun I s => x (I s)) a b → Exceptional_1 (G g) (x ∘ .inl)

def PadicSectionData (G G₁ H G' : ℕ → ℕ) : Prop := Lift G G₁ ∧ (∀ b, G₁ b ≤ H b) ∧ Lift H G'

def exists_uniform_bound_of_induction (G : ℕ → ℕ) (b : ℕ) : ℕ := jump_1^[4 * b + 8] G b

def admissibility_core_hypothesis_1 : Prop := ∀ G G', Lift G G' → Pol_100.EquivariantRadialContraction G → w_arith.V.EffectiveForm_1.quot_of_size_height_bound G →
    ded_100 G'
def field_model_condition_1 : Prop := wronskian_product_bounds_transfer → ∀ n G G₁ H G', PadicSectionData G G₁ H G' → ded_100 G → polynomial_system_elimination_condition G →
  field_tower_condition_4 G → number_field_extension_condition_15 G → chart_gluing_field_extension_condition G → derivation_family_rank_reduction G H → degree_condition_3 G n →
      degree_condition_3 G' (n + 1)
def height_growth_condition_4 : Prop := wronskian_product_bounds_transfer → LocalArithmetic_1.directional_derivative_nonneg_criterion.arithmetic_field_extension_condition → ∀ n G G₁ H G',
  PadicSectionData G G₁ H G' → ded_100 G → polynomial_system_elimination_condition G → derivation_family_rank_reduction G H → degree_condition_3 G n →
    w_arith.V.EffectiveHeightBounds.admissible_degree_predicate G' (· ≤ n)
def evaluation_height_bound_1 : Prop := wronskian_product_bounds_transfer → ∀ G, Num_100 G → Num_100 (exists_uniform_bound_of_induction G) ∧ (∀ b, G b ≤ exists_uniform_bound_of_induction G b) ∧
  ((∀ n, w_arith.V.EffectiveHeightBounds.admissible_degree_predicate (jump_1^[4 * n + 4] G) (· ≤ n)) → StableLiftFamily (exists_uniform_bound_of_induction G) fun G' =>
      w_arith.V.EffectiveHeightBounds.admissible_degree_predicate G' fun _ => True)
def number_field_polynomial_condition_192 : Prop := ∀ e C, degree_height_condition_1 e C → chart_fiber_height_condition

end ExplicitBounds_1.MultivariateArithmetic
