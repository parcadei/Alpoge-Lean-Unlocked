import P.ArithmeticAction_M21270

set_option autoImplicit false
noncomputable section
namespace TorsionPoints_1
open AbelianSetting_1 CategoryTheory AlgebraicGeometry MonObj Module Matrix Multiplicative
open scoped MatrixGroups
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {K : Ground_1} (X : ℕ) (A B : AbelianVariety_1 K)

def LaurentExponentData : Prop := ∃ l : List (AbelianVariety_1 K), l.length ≤ X ∧ ∀ B : AbelianVariety_1 K, B.relative_dimension_eq_one = A.relative_dimension_eq_one →
  (∃ f : A.toGrp ⟶ B.toGrp, (kernel (algebraMap K Algebraic_1) f).Finite) → ∃ C ∈ l, Nonempty (B.toGrp ≅ C.toGrp)

def vanishing_relation_or_matrix_point_bound : Prop := ∃ N, 0 < N ∧ N ≤ X ∧ ∀ f : A.toGrp ⟶ B.toGrp, kernel (algebraMap K Algebraic_1) f ⊆ {1} →
  ∃ f' : B.toGrp ⟶ A.toGrp, (f ≫ f').hom.hom = 𝟙 A.X ^ N

def congruent_mod_valuation : Prop := ∀ n, X < n → ∀ φ : TranslatedThresholdFamily A → TranslatedThresholdFamily B, preserves_translated_thresholds n φ →
  (∀ s P, P ^ n = 1 → φ (arithmeticAction_1 s P) = arithmeticAction_1 s (φ P)) → (∀ P, P ^ n = 1 → φ P = 1 → P = 1) →
    ∃ f : A.toGrp ⟶ B.toGrp, (kernel (algebraMap K Algebraic_1) f).Finite

section
variable {A} {σ : K →+* ℂ} (u : (Fin A.relative_dimension_eq_one → ℂ) →+ Additive (A.FieldValuedPoint σ))
def AbelianExponentialMap : Prop := ∃ (U : _) (t : Fin A.relative_dimension_eq_one → Γ(A.X.left, U)), Function.Surjective u ∧
  (∀ V s, IsOpen {z | ⊤ ≤ (u z).toMul.left ⁻¹ᵁ V} ∧
    DifferentiableOn ℂ (fun z => value_1 (u z).toMul.left V s) {z | ⊤ ≤ (u z).toMul.left ⁻¹ᵁ V}) ∧
  ⊤ ≤ (u 0).toMul.left ⁻¹ᵁ U ∧ HasFDerivAt (fun z i => value_1 (u z).toMul.left U (t i)) (ContinuousLinearMap.id ℂ _) 0

theorem exists_surjective_section_parametrization (Λ) : A.is_period_lattice σ Λ ↔
    ∃ u : _ →+ Additive (A.FieldValuedPoint σ), u.ker = Λ ∧ AbelianExponentialMap u :=
  ⟨fun ⟨u, U, t, a, b⟩ => ⟨u, a, U, t, b⟩, fun ⟨u, a, U, t, b⟩ => ⟨u, U, t, a, b⟩⟩

def is_period_pairing {I : Type} [Fintype I] (P : Matrix (Fin A.relative_dimension_eq_one) I ℂ) (E : Matrix I I ℤ) : Prop :=
  ∀ τ : ℂ ≃+* ℂ, (∀ x, τ (σ x) = σ x) → ∀ n : ℕ, n ≠ 0 → ∀ m q : Fin 2 → I → ℤ,
    (∀ k, (u (P *ᵥ fun i => q k i / n)).toMul.left = specMap_1 (τ : ℂ →+* ℂ) ≫ (u (P *ᵥ fun i => m k i / n)).toMul.left) →
      τ (Complex.exp (2 * Real.pi * Complex.I * ((m 0 ⬝ᵥ E *ᵥ m 1 : ℤ) / n))) =
        Complex.exp (2 * Real.pi * Complex.I * ((q 0 ⬝ᵥ E *ᵥ q 1 : ℤ) / n))
end

def arithmetic_scheme_condition_1 : Prop := ∀ σ (u : _ →+ Additive (A.FieldValuedPoint σ)), AbelianExponentialMap u →
  ∃ (P : _) (j : IteratedIdealBounds A.relative_dimension_eq_one ℝ) (E : _), Dua_100 u.ker P j ∧ is_compatible_complex_structure j E ∧ E.det ≤ X ∧ is_period_pairing u P E

def laurent_arithmetic_geometry_condition : Prop := ∀ g d (K : Ground_1) [NumberField K] (A B : AbelianVariety_1 K), finrank ℚ K ≤ d → A.relative_dimension_eq_one ≤ g →
  B.relative_dimension_eq_one ≤ g → LaurentExponentData (bound g d) A ∧ vanishing_relation_or_matrix_point_bound (bound g d) A B ∧ congruent_mod_valuation (bound g d) A B ∧
    arithmetic_scheme_condition_1 (bound g d) A

def number_field_geometry_condition_1 : Prop := ∀ g d, ∃ S : Finset (IteratedIdealBounds g ℝ), S.card ≤ bound g d ∧
  ∀ (K : Ground_1) [NumberField K] (A : AbelianVariety_1 K), finrank ℚ K ≤ d → A.relative_dimension_eq_one = g → ∀ σ Λ P (j : IteratedIdealBounds g ℝ),
    A.is_period_lattice σ Λ → Dua_100 Λ P j → IsLieAbelian (congruence_orbit_bound j) → ∃ P', ∃ j' ∈ S, Dua_100 Λ P' j'

variable {A} in
def torsion_galois_action_2 {n : ℕ} (e : Multiplicative (Fin 2 → ZMod n) →* TranslatedThresholdFamily A) (s : Algebraic_1 ≃ₐ[K] Algebraic_1)
    (a : Matrix (Fin 2) (Fin 2) (ZMod n)) : Prop := ∀ v, arithmeticAction_1 s (e (ofAdd v)) = e (ofAdd (a *ᵥ v))

def arithmetic_model_condition : Prop := ∃ M, 0 < M ∧ M ≤ X ∧ ∀ n ≠ 0, ∀ e : Multiplicative (Fin 2 → ZMod n) →* TranslatedThresholdFamily A, Function.Injective e →
  (∀ a : SL(2, ZMod n), (∃ Y : Matrix (Fin 2) (Fin 2) (ZMod n), a.1 = 1 + M • Y) → ∃ s ∈ commutator _, torsion_galois_action_2 e s a.1) ∧
    Nat.card (GL (Fin 2) (ZMod n)) ≤ X * Nat.card {a : GL (Fin 2) (ZMod n) | ∃ s, torsion_galois_action_2 e s a.1}

def dimension_one_bound : Prop := ∀ d (K : Ground_1) [NumberField K] (A : AbelianVariety_1 K), finrank ℚ K ≤ d → A.relative_dimension_eq_one = 1 →
  has_ring_endomorphism_presentation (disjoint_average_norm_dist_bounds A) ℤ → arithmetic_model_condition (bound 1 d) A

end TorsionPoints_1
