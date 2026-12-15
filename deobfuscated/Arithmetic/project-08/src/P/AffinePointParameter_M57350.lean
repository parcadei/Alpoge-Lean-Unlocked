module
public import P.LocalWeierstrassOfUniformityAndReducti_M94103
public import P.CurveOfJ_M57101

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 IsDedekindDomain NumberField Module WeierstrassCurve
open scoped Classical

noncomputable def affine_point_parameter {L : Type} [Field L] (W : WeierstrassCurve L) (δ : L)
    (P : W.toAffine.Point) : L :=
  (36 * P.xRep 0 + 3 * W.b₂) / δ ^ 2

def absolute_value_preserving {F : Type} [Field F] (K : IntermediateField F (AlgebraicClosure F))
    (v : AbsoluteValue (AlgebraicClosure F) ℝ)
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) : Prop :=
  σ ∈ K.fixingSubgroup ∧ ∀ x, v x ≤ 1 → v (σ x - x) < 1

def weierstrass_order_condition : Prop :=
  ∀ (L : Type) [Field L] (v : AbsoluteValue L ℝ) (W : WeierstrassCurve L) (δ : L) (p : ℕ)
    (T : W.toAffine.Point), IsNonarchimedean v → W.Δ ≠ 0 → p.Prime → 5 ≤ p → v (p : L) < 1 →
    v W.c₄ ^ 3 ≤ v W.Δ → δ ^ 12 = W.Δ → addOrderOf T = p →
      v (torsion_point_invariant W p T) =
        ∏ k ∈ Finset.Ico 1 p, max 1 (v (affine_point_parameter W δ (k • T))) ^ 6

def weierstrass_arithmetic_condition_1 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime]
    (K : IntermediateField F (AlgebraicClosure F)) (w : HeightOneSpectrum (𝓞 F))
    (v : AbsoluteValue (AlgebraicClosure F) ℝ)
    (D : Set (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F))
    (e : (Fin 2 → ZMod p) →+ weierstrass_representation_space W), W.Δ ≠ 0 → 5 ≤ p → FiniteDimensional F K →
    w.valuation F (p : F) < 1 → absolute_value_matches_prime w v D → torsion_basis_condition_1 W p e →
    (p : AlgebraicClosure F) ^ (12 * (p - 1)) *
      ∏ a ∈ Finset.univ.erase (0 : Fin 2 → ZMod p), torsion_point_invariant _ p (e a) = 1 →
    (∀ σ ∈ K.fixingSubgroup, ∀ T : weierstrass_representation_space W, p • T = 0 →
      galois_action_on_points W σ T ∈ AddSubgroup.zmultiples T) →
    (∀ T : weierstrass_representation_space W, addOrderOf T = p →
      1 ≤ v (torsion_point_invariant (W.baseChange (AlgebraicClosure F)) p T)) →
    12 * finrank F K * finrank ℚ F < p →
      ∃ T : weierstrass_representation_space W, addOrderOf T = p ∧
        v (torsion_point_invariant (W.baseChange (AlgebraicClosure F)) p T) ≤ 1

def weierstrass_norm_condition : Prop :=
  ∀ (L : Type) [Field L] (v : AbsoluteValue L ℝ) (W : WeierstrassCurve L) (δ : L) (p : ℕ)
    (T : W.toAffine.Point), IsNonarchimedean v → W.Δ ≠ 0 → p.Prime → 5 ≤ p → v (p : L) < 1 →
    v W.c₄ ^ 3 ≤ v W.Δ → δ ^ 12 = W.Δ → addOrderOf T = p →
    (∀ k ∈ Finset.Ico 1 p, v (affine_point_parameter W δ (k • T)) ≤ 1) →
    ∀ a b : ℤ, a • T ≠ 0 → b • T ≠ 0 →
      v (affine_point_parameter W δ (a • T) - affine_point_parameter W δ (b • T)) < 1 →
        a • T = b • T ∨ a • T = -(b • T)

def weierstrass_reduction_condition_29 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F)
    (v : AbsoluteValue (AlgebraicClosure F) ℝ) (δ : AlgebraicClosure F) (p : ℕ)
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (P : weierstrass_representation_space W) (c : ℤ),
    IsNonarchimedean v → W.Δ ≠ 0 → p.Prime → 5 ≤ p → v (p : AlgebraicClosure F) < 1 →
    δ ^ 12 = (W.baseChange (AlgebraicClosure F)).Δ → (∀ x, v x ≤ 1 → v (σ x - x) < 1) →
    galois_action_on_points W σ P = c • P → v (affine_point_parameter (W.baseChange (AlgebraicClosure F)) δ P) ≤ 1 →
      v (affine_point_parameter (W.baseChange (AlgebraicClosure F)) δ ((c ^ 6) • P) -
        affine_point_parameter (W.baseChange (AlgebraicClosure F)) δ P) < 1

def weierstrass_radical_condition : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ)
    (K : IntermediateField F (AlgebraicClosure F)) (w : HeightOneSpectrum (𝓞 F))
    (v : AbsoluteValue (AlgebraicClosure F) ℝ)
    (D : Set (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)) (T : weierstrass_representation_space W),
    W.Δ ≠ 0 → p.Prime → 20 ≤ p → FiniteDimensional F K → w.valuation F (p : F) < 1 →
    absolute_value_matches_prime w v D →
    (∀ σ ∈ K.fixingSubgroup, ∀ T : weierstrass_representation_space W, p • T = 0 →
      galois_action_on_points W σ T ∈ AddSubgroup.zmultiples T) → addOrderOf T = p →
    (∀ σ, absolute_value_preserving K v σ → ∃ c : ℤ, galois_action_on_points W σ T = c • T ∧ (c : ZMod p) ^ 12 = 1) →
      p - 1 ≤ 6 * finrank F K * finrank ℚ F

def local_arithmetic_condition_1 : Prop :=
  weierstrass_order_condition → weierstrass_arithmetic_condition_1 → weierstrass_norm_condition → weierstrass_reduction_condition_29 →
    weierstrass_radical_condition → elliptic_place_condition → torsion_basis_product_formula → weierstrass_place_condition

def elliptic_multiplication_condition : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (K : IntermediateField F (AlgebraicClosure F))
    (w : HeightOneSpectrum (𝓞 F)) (v : AbsoluteValue (AlgebraicClosure F) ℝ)
    (D : Set (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)) (p : ℕ) (ζ : AlgebraicClosure F),
    p.Prime → FiniteDimensional F K → w.valuation F (p : F) < 1 → absolute_value_matches_prime w v D →
    IsPrimitiveRoot ζ p →
      p - 1 ≤ finrank F K * finrank ℚ F * {y | ∃ σ, absolute_value_preserving K v σ ∧ σ ζ = y}.ncard

def dedekind_curve_hypothesis : Prop :=
  elliptic_reduction_condition_5 → selected_levels_weight_existence → local_number_field_valuation_condition → weierstrass_reduction_hypothesis_3 → elliptic_multiplication_condition →
    weierstrass_radical_condition

def weierstrass_product_condition : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (K : IntermediateField F (AlgebraicClosure F))
    (w : HeightOneSpectrum (𝓞 F)) (v : AbsoluteValue (AlgebraicClosure F) ℝ)
    (D : Set (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)), FiniteDimensional F K →
    absolute_value_matches_prime w v D → ∀ x : AlgebraicClosure F,
      ∃ (s : Finset (AlgebraicClosure F)) (c : F) (e : ℕ),
        (∀ y, y ∈ s ↔ ∃ σ, absolute_value_preserving K v σ ∧ σ x = y) ∧ 1 ≤ e ∧ e ≤ finrank F K ∧
          v (∏ y ∈ s, y) ^ e = v (algebraMap F _ c)

def dedekind_curve_hypothesis_3 : Prop := weierstrass_product_condition → elliptic_multiplication_condition

end Corollaries_1
