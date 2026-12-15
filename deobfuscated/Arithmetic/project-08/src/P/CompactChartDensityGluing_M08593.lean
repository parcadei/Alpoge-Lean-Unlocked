module
public import P.FieldValuedPoint_M53298

@[expose] public section

noncomputable section
namespace w_arith.V.weighted_order_bound
open NumberField Module AbcStatement_1 Filter Matrix

structure NumberFieldLimitModel (U : Ultrafilter ℕ) (J : ℕ → ℝ) (F : ℕ → Type) [∀ i, Field (F i)] [∀ i, NumberField (F i)] :
    Type 1 where
  L : Type
  [field : Field L]
  [charZero : CharZero L]
  val : ∀ i, L → F i
  val_one : ∀ᶠ i in U, val i 1 = 1
  val_add : ∀ x y, ∀ᶠ i in U, val i (x + y) = val i x + val i y
  val_mul : ∀ x y, ∀ᶠ i in U, val i (x * y) = val i x * val i y
  bounded : ∀ x, ∃ C : ℝ, ∀ᶠ i in U, ht (val i x) ≤ C * J i
  complete : ∀ (a : ∀ i, F i) (C : ℝ), (∀ᶠ i in U, ht (a i) ≤ C * J i) → ∃ x, ∀ᶠ i in U, val i x = a i

attribute [instance] NumberFieldLimitModel.field NumberFieldLimitModel.charZero

def NumberFieldLimitModel.has_negligible_height {U : Ultrafilter ℕ} {J : ℕ → ℝ} {F : ℕ → Type} [∀ i, Field (F i)] [∀ i, NumberField (F i)]
    (𝔸 : NumberFieldLimitModel U J F) (x : 𝔸.L) : Prop := ∀ ε > (0 : ℝ), ∀ᶠ i in U, ht (𝔸.val i x) ≤ ε * J i

def rational_place_norm (w : Option Nat.Primes) (x : ℚ) : ℝ := w.elim |(x : ℝ)| fun q => (padicNorm q x : ℚ)

structure SmoothHomogeneousPresentation : Type 1 where
  U : Ultrafilter ℕ
  J : ℕ → ℝ
  tendsto : Tendsto J U atTop
  𝔸 : NumberFieldLimitModel U J fun _ => ℚ
  E : ℕ → Finset Nat.Primes
  η : ℝ
  mass : ∀ᶠ i in U, ∑ q ∈ E i, Real.log (q : ℕ) ≤ η * J i

structure MonicPolynomialSystem (𝒮 : SmoothHomogeneousPresentation) : Type 1 where
  K : Type
  [field : Field K]
  [charZero : CharZero K]
  ι : K →+* 𝒮.𝔸.L
  κ : IntermediateField ℚ K
  mem_iff : ∀ x, x ∈ κ ↔ 𝒮.𝔸.has_negligible_height (ι x)
  exists_theta_mem_mul_with_smul_identity : ∀ y, 𝒮.𝔸.has_negligible_height y → ∃ x, ι x = y
  fg : (⊤ : IntermediateField κ K).FG
  s : ℕ
  T : Fin s → K
  basis : IsTranscendenceBasis κ T
  D : Fin s → Derivation ℚ K K
  vertical : ∀ i, ∀ x ∈ κ, D i x = 0
  dual : ∀ i j, D i (T j) = if i = j then 1 else 0

attribute [instance] MonicPolynomialSystem.field MonicPolynomialSystem.charZero

namespace MonicPolynomialSystem
variable {𝒮 : SmoothHomogeneousPresentation} (X : MonicPolynomialSystem 𝒮)

def PrimePowerFiberScaling (Φ : Finset X.K) : Prop :=
  (∀ f ∈ Φ, f ≠ 0) ∧ ∀ i, X.T i ∈ Φ ∧ 1 + X.T i ∈ Φ ∧ 1 + (X.T i)⁻¹ ∈ Φ

def parametrization_support_condition (i : ℕ) (w : Option Nat.Primes) (f : X.K) : Prop :=
  ∀ q, w = some q → q ∉ 𝒮.E i → rational_place_norm w (𝒮.𝔸.val i (X.ι f)) = 1

def derivation_eval_quotient {r : ℕ} (v : Fin r → Derivation ℚ X.K X.K) (f : X.K) : Fin r → 𝒮.𝔸.L := fun a => X.ι (v a f / f)

def local_derivation_bound_1 {r : ℕ} (Φ : Finset X.K) (m : X.K → Fin r → 𝒮.𝔸.L) (i : ℕ) (w : Option Nat.Primes) : ℝ :=
  ⨆ f : {f : Fin r → X.K // ∀ k, f k ∈ Φ ∧ X.parametrization_support_condition i w (f k)},
    rational_place_norm w (𝒮.𝔸.val i (Matrix.of fun a k => m (f.1 k) a).det)

def compact_chart_density_gluing {r : ℕ} (Φ : Finset X.K) (m : X.K → Fin r → 𝒮.𝔸.L) : ℝ :=
  limsup (fun i => (∑ᶠ w, Real.log (X.local_derivation_bound_1 Φ m i w)) / 𝒮.J i) 𝒮.U

def bounded_embedding_set {r : ℕ} (Φ : Finset X.K) (m : X.K → Fin r → 𝒮.𝔸.L) (a : Fin r) (μ : ℝ) : Prop :=
  ∀ᶠ i in 𝒮.U, ∀ w, ∀ f ∈ Φ, X.parametrization_support_condition i w f →
    rational_place_norm w (𝒮.𝔸.val i (m f a)) ≤ w.elim (Real.exp (μ * 𝒮.J i)) fun _ => 1

def derivation_bound_condition {r : ℕ} (Φ : Finset X.K) (v : Fin r → Derivation ℚ X.K X.K) (μ : ℝ) : Prop :=
  ∃ e : Matrix (Fin r) (Fin r) 𝒮.𝔸.L, e.det ≠ 0 ∧ ∀ a, X.bounded_embedding_set Φ (fun f => e *ᵥ X.derivation_eval_quotient v f) a μ

def SeparatedBasisData {r : ℕ} (v : Fin r → Derivation ℚ X.K X.K) : Prop :=
  (∀ a, ∀ x ∈ X.κ, v a x = 0) ∧ LinearIndependent X.K v

def rational_derivation_family_condition {r : ℕ} (v : Fin r → Derivation ℚ X.K X.K) : Prop :=
  X.SeparatedBasisData v ∧ ∀ a b, ⁅v a, v b⁆ ∈ Submodule.span X.K (Set.range v)

def exists_large_parameter_threshold {r : ℕ} (Φ : Finset X.K) (v : Fin r → Derivation ℚ X.K X.K) : ℝ :=
  X.compact_chart_density_gluing Φ (X.derivation_eval_quotient X.D) - X.compact_chart_density_gluing Φ (X.derivation_eval_quotient v)

def genus_indexed_derivation_family_condition {r : ℕ} (v : Fin r → Derivation ℚ X.K X.K) : Prop :=
  ∃ (b : ℕ) (t : Fin b → X.K), b + r = X.s ∧ AlgebraicIndependent X.κ t ∧ ∀ a k, v a (t k) = 0
end MonicPolynomialSystem

def subfield_degree_condition : Prop := ∀ (U : Ultrafilter ℕ) (J : ℕ → ℝ) (F : ℕ → Type) [∀ i, Field (F i)]
  [∀ i, NumberField (F i)], Tendsto J U atTop → Nonempty (NumberFieldLimitModel U J F)

def chart_number_field_extension_condition : Prop := ∀ 𝒮 : SmoothHomogeneousPresentation, (∀ y : Finset 𝒮.𝔸.L, ∃ X : MonicPolynomialSystem 𝒮,
    X.ι.fieldRange = Subfield.closure ({x | 𝒮.𝔸.has_negligible_height x} ∪ y)) ∧ ∀ X : MonicPolynomialSystem 𝒮, X.rational_derivation_family_condition X.D

open Classical in
def weighted_jacobian_log_norm_bound : Prop := ∀ (𝒮 : SmoothHomogeneousPresentation) (X : MonicPolynomialSystem 𝒮) (B : Type) [Fintype B] (ξ : B → Fin X.s → X.K),
  (∀ β, der_108 X.D (ξ β) ≠ 0) → ∀ ε > (0 : ℝ), ∀ᶠ i in 𝒮.U, ∀ b : Option Nat.Primes → B,
    ∑ᶠ w, (Real.log (rational_place_norm w (𝒮.𝔸.val i (X.ι (der_108 X.D (ξ (b w)))))) -
      w.elim 0 fun q => if ∃ k, rational_place_norm w (𝒮.𝔸.val i (X.ι (ξ (b w) k))) ≠ 1 then Real.log (q : ℕ) else 0) ≤ ε * 𝒮.J i

def field_tower_condition_4 : Prop := ∀ (𝒮 : SmoothHomogeneousPresentation) (X : MonicPolynomialSystem 𝒮) (Φ Φ' : Finset X.K) (r : ℕ) (v : Fin r → Derivation ℚ X.K X.K),
  X.PrimePowerFiberScaling Φ → X.PrimePowerFiberScaling Φ' → Φ ⊆ Φ' → X.SeparatedBasisData v → X.exists_large_parameter_threshold Φ v ≤ X.exists_large_parameter_threshold Φ' v

def number_field_extension_condition_15 : Prop := ∀ (𝒮 : SmoothHomogeneousPresentation) (X : MonicPolynomialSystem 𝒮) (Φ : Finset X.K) (r : ℕ)
  (v : Fin r → Derivation ℚ X.K X.K) (lam : ℝ), 0 < lam → X.PrimePowerFiberScaling Φ → X.rational_derivation_family_condition v →
    (∀ Φ', X.PrimePowerFiberScaling Φ' → Φ ⊆ Φ' → X.derivation_bound_condition Φ' v (-lam)) → X.genus_indexed_derivation_family_condition v

def chart_gluing_field_extension_condition : Prop := ∀ (𝒮 : SmoothHomogeneousPresentation) (X : MonicPolynomialSystem 𝒮) (Φ : Finset X.K) (r : ℕ) (v : Fin r → Derivation ℚ X.K X.K),
  X.PrimePowerFiberScaling Φ → X.SeparatedBasisData v → X.genus_indexed_derivation_family_condition v → X.exists_large_parameter_threshold Φ v ≤ 𝒮.η

def admissible_degree_predicate : Prop := ∀ (𝒮 : SmoothHomogeneousPresentation) (X : MonicPolynomialSystem 𝒮) (Φ : Finset X.K), X.PrimePowerFiberScaling Φ →
  ∀ ε > (0 : ℝ), X.derivation_bound_condition Φ X.D (𝒮.η + ε)

def intermediate_field_arithmetic_condition_4 : Prop := number_field_arithmetic_condition_7 → FiniteIndexData {1} → weighted_jacobian_log_norm_bound

end w_arith.V.weighted_order_bound
