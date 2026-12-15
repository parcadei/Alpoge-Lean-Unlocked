module
public import P.MatrixOrbitCondition_M22951

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 IsDedekindDomain NumberField Real Module WeierstrassCurve
open scoped Classical

noncomputable def affine_point_value_1 {K : Type} [Field K] (W : WeierstrassCurve K) (p : ℕ)
    (T : W.toAffine.Point) : K :=
  ∑ k ∈ Finset.Ico 1 p, (6 * (k • T).xRep 0 ^ 2 + W.b₂ * (k • T).xRep 0 + W.b₄)

noncomputable def torsion_point_parameter {K : Type} [Field K] (W : WeierstrassCurve K) (p : ℕ)
    (T : W.toAffine.Point) : K :=
  ∑ k ∈ Finset.Ico 1 p,
    (10 * (k • T).xRep 0 ^ 3 + 2 * W.b₂ * (k • T).xRep 0 ^ 2 + 3 * W.b₄ * (k • T).xRep 0 + W.b₆)

noncomputable def quotient_weierstrass_curve {K : Type} [Field K] (W : WeierstrassCurve K) (p : ℕ)
    (T : W.toAffine.Point) : WeierstrassCurve K where
  a₁ := W.a₁
  a₂ := W.a₂
  a₃ := W.a₃
  a₄ := W.a₄ - 5 * affine_point_value_1 W p T / 2
  a₆ := W.a₆ - W.b₂ * affine_point_value_1 W p T / 2 - 7 * torsion_point_parameter W p T / 2

def elliptic_discriminant_condition : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (W : WeierstrassCurve L) (p : ℕ) (T : W.toAffine.Point),
    W.Δ ≠ 0 → p.Prime → 5 ≤ p → addOrderOf T = p →
      (quotient_weierstrass_curve W p T).Δ * (∏ k ∈ Finset.Ico 1 p, twoCubic_1 W ((k • T).xRep 0)) ^ 2 =
        W.Δ ^ p

def shifted_x_coord_sixth_pow_bound : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (W : WeierstrassCurve L) (p : ℕ) (T : W.toAffine.Point),
    W.Δ ≠ 0 → p.Prime → 5 ≤ p → addOrderOf T = p → ∀ k ∈ Finset.Ico 1 p, ∀ v : InfinitePlace L,
      v ((k • T).xRep 0 + W.b₂ / 12) ^ 6 ≤ (p : ℝ) ^ 12 * max (v W.c₄ ^ 3) (v W.c₆ ^ 2)

def elliptic_degree_condition_1 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (W : WeierstrassCurve L) (p : ℕ) (T : W.toAffine.Point),
    W.Δ ≠ 0 → p.Prime → 5 ≤ p → addOrderOf T = p → ∀ k ∈ Finset.Ico 1 p, ∀ v : FinitePlace L,
      (v (36 * (p : L) ^ 2) * v ((k • T).xRep 0 + W.b₂ / 12)) ^ 6 ≤ max (v W.c₄ ^ 3) (v W.c₆ ^ 2)

def quotient_curve_condition : Prop :=
  sharp_szpiro_conjecture_4 → serre_uniformity_question_1 → weierstrass_representation_uniformity_condition → elliptic_discriminant_condition

def period_bound_condition : Prop :=
  sharp_szpiro_conjecture_4 → serre_uniformity_question_1 → sharp_szpiro_conjecture → shifted_x_coord_sixth_pow_bound

def dedekind_growth_of_lift_and_prime_weight : Prop :=
  elliptic_discriminant_condition → shifted_x_coord_sixth_pow_bound → elliptic_degree_condition_1 → rational_function_height_lower_bound

end Corollaries_1
