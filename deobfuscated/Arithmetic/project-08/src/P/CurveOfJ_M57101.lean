module
public import P.SubgroupFunctionTransform_M03204
public import P.TorsionValue_M53530

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 IsDedekindDomain NumberField Real Module WeierstrassCurve
open scoped MatrixGroups Classical

def curve_of_j_1 {K : Type} [Field K] (j : K) : WeierstrassCurve K :=
  ⟨1, 0, 0, -36 / (j - 1728), -1 / (j - 1728)⟩

def absolute_value_matches_prime {F : Type} [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F))
    (v : AbsoluteValue (AlgebraicClosure F) ℝ)
    (D : Set (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)) : Prop :=
  IsNonarchimedean v ∧ (1 : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) ∈ D ∧
    (∀ x : F, x ≠ 0 → v (algebraMap F _ x) = (Ideal.absNorm w.asIdeal : ℝ) ^ (-finite_place_order w x)) ∧
    (∀ σ ∈ D, ∀ x, v (σ x) = v x) ∧
    ∀ x : AlgebraicClosure F, ∃ (s : Finset (AlgebraicClosure F)) (c : F),
      (∀ y, y ∈ s ↔ ∃ σ ∈ D, σ x = y) ∧ v (∏ y ∈ s, y) = v (algebraMap F _ c)

def elliptic_place_condition : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F)),
    ∃ v D, absolute_value_matches_prime w v D

def weierstrass_valuation_condition_4 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F)) (p : ℕ)
    (v : AbsoluteValue (AlgebraicClosure F) ℝ)
    (D : Set (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)) (ζ : AlgebraicClosure F),
    p.Prime → absolute_value_matches_prime w v D → w.valuation F (p : F) < 1 → IsPrimitiveRoot ζ p →
      p - 1 ≤ finrank ℚ F * {y | ∃ σ ∈ D, σ ζ = y}.ncard

def local_invariant_condition : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F), W.Δ ≠ 0 → jInv_1 W ≠ 0 →
    jInv_1 W ≠ 1728 → (curve_of_j_1 (jInv_1 W)).Δ ≠ 0 ∧ jInv_1 (curve_of_j_1 (jInv_1 W)) = jInv_1 W ∧
      ∃ φ : weierstrass_representation_space W ≃+ weierstrass_representation_space (curve_of_j_1 (jInv_1 W)),
        (∀ σ, ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
          ∀ P, φ (galois_action_on_points W σ P) = s • galois_action_on_points (curve_of_j_1 (jInv_1 W)) σ (φ P)) ∧
        ∀ (p : ℕ) (T : weierstrass_representation_space W), addOrderOf T = p →
          torsion_point_invariant (W.baseChange (AlgebraicClosure F)) p T =
          torsion_point_invariant ((curve_of_j_1 (jInv_1 W)).baseChange (AlgebraicClosure F)) p (φ T)

def local_discriminant_bound : Prop :=
  ∀ (K : Type) [Field K] (v : AbsoluteValue K ℝ) (W : WeierstrassCurve K) (p : ℕ) [Fact p.Prime]
    (e : (Fin 2 → ZMod p) →+ W.toAffine.Point), IsNonarchimedean v → absolute_value_weierstrass_curve_condition v W → 3 ≤ p →
    Function.Injective e → (∀ a, local_point_height v W (e a) = 1) ∨
      ∃ u : Fin 2 → ZMod p, u ≠ 0 ∧ (∀ c : ZMod p, local_point_height v W (e (c • u)) = 1) ∧
        ∀ a b, local_point_height v W (e a) = local_point_height v W (e b) →
        (∃ c : ZMod p, a - b = c • u) ∨ ∃ c : ZMod p, a + b = c • u

def weierstrass_integral_condition : Prop := serre_uniformity_4 → local_discriminant_bound

def local_reduction_bound : Prop :=
  ∀ (K : Type) [Field K] (v : AbsoluteValue K ℝ) (W : WeierstrassCurve K) (p : ℕ)
    (T : W.toAffine.Point), IsNonarchimedean v → absolute_value_weierstrass_curve_condition v W → p.Prime → 5 ≤ p →
    v (p : K) < 1 → addOrderOf T = p → (∀ k : ℕ, local_point_height v W (k • T) = 1) →
      1 ≤ v (torsion_point_invariant W p T) * v W.b₈ ^ (p - 1)

def local_torsion_bound : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime]
    (w : HeightOneSpectrum (𝓞 F)) (e : (Fin 2 → ZMod p) →+ weierstrass_representation_space W), W.Δ ≠ 0 →
    5 ≤ p → w.valuation F (p : F) < 1 → torsion_basis_condition_1 W p e →
    12 * finite_place_order w (p : F) < -((p : ℤ) ^ 2 - 1) * finite_place_order w (jInv_1 W) →
      ∃ (v : AbsoluteValue (AlgebraicClosure F) ℝ)
        (D : Set (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)) (u : Fin 2 → ZMod p),
        absolute_value_matches_prime w v D ∧ u ≠ 0 ∧
        v (algebraMap F _ (jInv_1 W)) ^ (p - 1) ≤
          v (torsion_point_invariant (W.baseChange (AlgebraicClosure F)) p (e u)) ∧
        (∀ σ ∈ D, ∃ s : ZMod p, (s = 1 ∨ s = -1) ∧
          ∀ a, ∃ c : ZMod p, galois_action_on_points W σ (e a) = e (s • a + c • u)) ∧
        ∀ ζ : AlgebraicClosure F, IsPrimitiveRoot ζ p →
          p - 1 ≤ finrank ℚ F * {y | ∃ σ ∈ D, σ ζ = y}.ncard

def curve_integrality_condition_1 : Prop :=
  elliptic_place_condition → weierstrass_valuation_condition_4 → local_invariant_condition → local_discriminant_bound → local_reduction_bound →
    torsion_basis_product_formula → local_torsion_bound

def elliptic_modular_condition : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime]
    (w : HeightOneSpectrum (𝓞 F)) (e : (Fin 2 → ZMod p) →+ weierstrass_representation_space W), W.Δ ≠ 0 →
    20 ≤ p → w.valuation F (p : F) < 1 → torsion_basis_condition_1 W p e →
    12 * finite_place_order w (p : F) < -((p : ℤ) ^ 2 - 1) * finite_place_order w (jInv_1 W) →
    ∀ S : Finset (ZMod p), finrank ℚ F * S.card < p - 1 →
      ∃ (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (u : Fin 2 → ZMod p) (t s : ZMod p),
        u ≠ 0 ∧ t ∉ S ∧ (s = 1 ∨ s = -1) ∧ galois_action_on_points W σ (e u) = e ((t * s) • u) ∧
        (∀ a, ∃ c : ZMod p, galois_action_on_points W σ (e a) = e (s • a + c • u)) ∧
        ∀ x y : F, w.valuation F x < 1 → w.valuation F y < 1 →
          torsion_point_invariant (W.baseChange (AlgebraicClosure F)) p (e u) ^ 2 -
            algebraMap F _ x * torsion_point_invariant (W.baseChange (AlgebraicClosure F)) p (e u) +
              algebraMap F _ y ≠ 0

def weierstrass_valuation_condition_13 : Prop :=
  local_torsion_bound → elliptic_reduction_condition_5 → selected_levels_weight_existence → local_number_field_valuation_condition → weierstrass_reduction_hypothesis_3 →
    elliptic_modular_condition

def elliptic_place_condition_1 : Prop := elliptic_modular_condition → weierstrass_local_integrality

def weierstrass_height_condition_9 : Prop := elliptic_modular_condition → torsion_basis_product_formula → torsion_action_condition_1

end Corollaries_1
