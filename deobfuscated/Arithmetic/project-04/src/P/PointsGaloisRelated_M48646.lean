module
public import P.RootTranslationCondition_M10717

@[expose] public section

namespace Corollaries_1.zilber_pink_conjecture_1.LinearRelations

open AbcStatement_1 Module Matrix
open scoped Classical

def elliptic_field_condition : Prop :=
  ∀ (W : WeierstrassCurve ℂ) (L : PeriodPair), is_period_pair W L →
    ∃ φ : ℂ →+ W.toAffine.Point, Function.Surjective φ ∧ (∀ z, φ z = 0 ↔ z ∈ L.lattice) ∧
      ∀ z ∉ L.lattice, ∃ h, φ z = .some (L.weierstrassP z - W.b₂ / 12)
        ((L.derivWeierstrassP z - W.a₁ * (L.weierstrassP z - W.b₂ / 12) - W.a₃) / 2) h

def weierstrass_period_condition_6 : Prop := serre_uniformity_question_1 → elliptic_field_condition

def period_pair_scaling_laws : Prop :=
  ∀ (L : PeriodPair) (u : ℂ), u ≠ 0 → ∃ Λ : PeriodPair, Λ.ω₁ = u * L.ω₁ ∧ Λ.ω₂ = u * L.ω₂ ∧
    (∀ z, z ∈ Λ.lattice ↔ u⁻¹ * z ∈ L.lattice) ∧
    (∀ z, Λ.weierstrassP z = u⁻¹ ^ 2 * L.weierstrassP (u⁻¹ * z)) ∧
    (∀ z, Λ.derivWeierstrassP z = u⁻¹ ^ 3 * L.derivWeierstrassP (u⁻¹ * z)) ∧
    Λ.g₂ = u⁻¹ ^ 4 * L.g₂ ∧ Λ.g₃ = u⁻¹ ^ 6 * L.g₃

def weierstrass_number_field_hypothesis : Prop :=
  ∀ L : PeriodPair, ∃ Λ : PeriodPair, WeightedLatticeBasis Λ ∧ Λ.lattice = L.lattice ∧
    (∀ z, Λ.weierstrassP z = L.weierstrassP z) ∧ (∀ z, Λ.derivWeierstrassP z = L.derivWeierstrassP z) ∧
    Λ.g₂ = L.g₂ ∧ Λ.g₃ = L.g₃

def points_galois_related {W : WeierstrassCurve Algebraic_1} (σ : Algebraic_1 ≃ₐ[ℚ] Algebraic_1)
    (P Q : W.toAffine.Point) : Prop :=
  (P = 0 ∧ Q = 0) ∨ ∃ x y h h', P = .some x y h ∧ Q = .some (σ x) (σ y) h'

def galois_related_points_add : Prop :=
  ∀ (W : WeierstrassCurve Algebraic_1) (σ : Algebraic_1 ≃ₐ[ℚ] Algebraic_1), W.map (σ : Algebraic_1 →+* Algebraic_1) = W →
    ∀ P Q P' Q' : W.toAffine.Point, points_galois_related σ P P' → points_galois_related σ Q Q' → points_galois_related σ (P + Q) (P' + Q')

def weierstrass_descent_condition : Prop :=
  ∀ (W : WeierstrassCurve Algebraic_1) (p : ℕ) (x y : ℂ) (h), W.Δ ≠ 0 → p.Prime →
    p • (.some x y h : (W.map (algebraMap Algebraic_1 ℂ)).toAffine.Point) = 0 →
      (∃ x' : Algebraic_1, (x' : ℂ) = x) ∧ ∃ y' : Algebraic_1, (y' : ℂ) = y

def torsion_coordinates_algebraic_1 : Prop := sharp_szpiro_conjecture_4 → serre_uniformity_question_1 → torsion_basis_product_formula → weierstrass_descent_condition

def elliptic_height_condition_1 : Prop :=
  ∀ (W : WeierstrassCurve Algebraic_1) (Λ : PeriodPair) (p : ℕ) [Fact p.Prime], W.Δ ≠ 0 → 3 ≤ p →
    is_period_pair (W.map (algebraMap Algebraic_1 ℂ)) Λ →
    ∃ (e : (Fin 2 → ZMod p) →+ W.toAffine.Point) (x y : (Fin 2 → ZMod 2) → (Fin 2 → ZMod p) → Algebraic_1),
      Function.Injective e ∧ (∀ T, p • T = 0 → T ∈ e.range) ∧
      (∀ h a, (x h a : ℂ) = Λ.weierstrassP (torsion_period_value Λ h a) ∧
        (y h a : ℂ) = Λ.derivWeierstrassP (torsion_period_value Λ h a)) ∧
      ∀ (σ : Algebraic_1 ≃ₐ[ℚ] Algebraic_1) (g : Matrix (Fin 2) (Fin 2) (ZMod p)),
        W.map (σ : Algebraic_1 →+* Algebraic_1) = W →
        (∀ (u v : Algebraic_1) (hT), 2 • (.some u v hT : W.toAffine.Point) = 0 → σ u = u ∧ σ v = v) →
        (∀ a, points_galois_related σ (e a) (e (a ᵥ* g))) →
          ∀ h a, σ (x h a) = x h (a ᵥ* g) ∧ σ (y h a) = y h (a ᵥ* g)

def galois_action_on_torsion_coordinates : Prop :=
  elliptic_field_condition → weierstrass_descent_condition → galois_related_points_add → elliptic_height_condition_1

def elliptic_degree_condition : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (ι : F →+* Algebraic_1) (W : WeierstrassCurve F) (p : ℕ)
    [Fact p.Prime] (e : (Fin 2 → ZMod p) →+ (W.map ι).toAffine.Point), 5 ≤ p → Function.Injective e →
    (∀ T, p • T = 0 → T ∈ e.range) → ¬ mod_prime_surjectivity W p →
      ∃ (K : IntermediateField ℚ Algebraic_1) (A : Set (Matrix (Fin 2) (Fin 2) (ZMod p))),
        (∀ t, ι t ∈ K) ∧ FiniteDimensional ℚ K ∧ finrank ℚ K ≤ 60 * finrank ℚ F ∧ matrix_subset_condition A ∧
        ∀ σ ∈ K.fixingSubgroup, ∃ g ∈ A, IsUnit g ∧ ∀ a, points_galois_related σ (e a) (e (a ᵥ* g))

def weierstrass_period_bound : Prop := weierstrass_arithmetic_hypothesis_1 → elliptic_degree_condition

def bounded_extension_containing_delta_and_roots : Prop :=
  ∀ (K : IntermediateField ℚ Algebraic_1) (δ : Algebraic_1) (f : Polynomial Algebraic_1), FiniteDimensional ℚ K →
    δ ^ 12 ∈ K → f ≠ 0 → f.natDegree ≤ 3 → (∀ i, f.coeff i ∈ K) →
      ∃ L : IntermediateField ℚ Algebraic_1, K ≤ L ∧ FiniteDimensional ℚ L ∧
        finrank ℚ L ≤ 72 * finrank ℚ K ∧ δ ∈ L ∧ ∀ r, f.IsRoot r → r ∈ L

def weierstrass_torsion_condition : Prop :=
  sharp_szpiro_conjecture_4 → period_pair_scaling_laws → weierstrass_number_field_hypothesis → elliptic_degree_condition → bounded_extension_containing_delta_and_roots →
    elliptic_height_condition_1 → elliptic_number_field_condition_2

end Corollaries_1.zilber_pink_conjecture_1.LinearRelations
