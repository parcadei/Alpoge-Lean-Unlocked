module

public import P.WeierstrassRepresentationSpace_M92196

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 IsDedekindDomain NumberField Real Module WeierstrassCurve
open scoped MatrixGroups Classical

def weierstrass_expression {K : Type} [Field K] (W : WeierstrassCurve K) (x y : K) : K :=
  (x * y) ^ 2 - W.b₄ * (x * y) - W.b₆ * (x + y) - W.b₈

def weierstrass_value {K : Type} [Field K] (W : WeierstrassCurve K) (x y : K) : K :=
  2 * (x + y) * (x * y) + W.b₂ * (x * y) + W.b₄ * (x + y) + W.b₆

def modular_lattice_condition : Prop :=
  ∀ (K : Type) [Field K] (v : AbsoluteValue K ℝ) (W : WeierstrassCurve K), IsNonarchimedean v →
    ∀ (P Q : W.toAffine.Point), P ≠ 0 → Q ≠ 0 → ∀ s t u a b : ℝ,
      s = v (weierstrass_expression W (P.xRep 0) (Q.xRep 0)) → t = v (weierstrass_value W (P.xRep 0) (Q.xRep 0)) →
      u = v (P.xRep 0 - Q.xRep 0) ^ 2 → a = v ((P + Q).xRep 0) → b = v ((P - Q).xRep 0) →
        (∀ r : ℝ, 0 < r → 0 < u → s = r ^ 2 * u → t ≤ r * u → a = r ∧ b = r) ∧
        (∀ r : ℝ, 0 < r → 0 < u → s ≤ r ^ 2 * u → t ≤ r * u → a ≤ r ∧ b ≤ r) ∧
        (0 < u → s * u < t ^ 2 → ({a, b} : Multiset ℝ) = {t / u, s / t}) ∧
        (u = 0 → 0 < t → ({a, b} : Multiset ℝ) = {1, s / t}) ∧
        (0 < s → t ≤ s → u ≤ s → 1 ≤ a ∧ 1 ≤ b)

def local_point_pair_condition {K : Type} [Field K] (v : AbsoluteValue K ℝ) (W : WeierstrassCurve K)
    (P Q : W.toAffine.Point) : Prop :=
  ({local_point_height v W (P + Q), local_point_height v W (P - Q)} : Multiset ℝ) =
    {min (local_point_height v W P) (local_point_height v W Q) / max (local_point_height v W P) (local_point_height v W Q),
      max (local_point_height v W P * local_point_height v W Q)
        (v W.b₈ / (local_point_height v W P * local_point_height v W Q))}

def local_point_pair_of_x_bounds : Prop :=
  ∀ (K : Type) [Field K] (v : AbsoluteValue K ℝ) (W : WeierstrassCurve K), IsNonarchimedean v →
    absolute_value_weierstrass_curve_condition v W → ∀ P Q : W.toAffine.Point, 1 ≤ v (P.xRep 0) → v (Q.xRep 0) < 1 →
      local_point_pair_condition v W P Q

def weierstrass_local_hypothesis_1 : Prop :=
  ∀ (K : Type) [Field K] (v : AbsoluteValue K ℝ) (W : WeierstrassCurve K), IsNonarchimedean v →
    absolute_value_weierstrass_curve_condition v W → ∀ P Q : W.toAffine.Point, v (P.xRep 0) < 1 → v (Q.xRep 0) ≤ √(v W.b₈) →
      local_point_pair_condition v W P Q

def weierstrass_local_condition_12 : Prop :=
  ∀ (K : Type) [Field K] (v : AbsoluteValue K ℝ) (W : WeierstrassCurve K), IsNonarchimedean v →
    absolute_value_weierstrass_curve_condition v W → ∀ P Q : W.toAffine.Point, √(v W.b₈) < v (Q.xRep 0) →
      v (Q.xRep 0) ≤ v (P.xRep 0) → v (P.xRep 0) < 1 → local_point_pair_condition v W P Q

def weierstrass_model_hypothesis_1 : Prop := modular_lattice_condition → local_point_pair_of_x_bounds

def weierstrass_global_condition_2 : Prop := modular_lattice_condition → weierstrass_local_hypothesis_1

def weierstrass_prime_hypothesis_1 : Prop := modular_lattice_condition → weierstrass_local_condition_12

def weierstrass_torsion_hypothesis : Prop := local_point_pair_of_x_bounds → weierstrass_local_hypothesis_1 → weierstrass_local_condition_12 → serre_uniformity_4

def weierstrass_integrality_condition_7 : Prop :=
  ∀ (n : ℝ) (p : ℕ) (i : ℕ → ℝ), 0 < n → p.Prime → 3 ≤ p → i 0 = 0 → i p = 0 → 0 ≤ i 1 →
    i 1 ≤ n / 2 → (∀ k, ({i (k + 2), i k} : Multiset ℝ) =
      {|i (k + 1) - i 1|, min (i (k + 1) + i 1) (n - (i (k + 1) + i 1))}) →
      (∀ k, i k = 0) ∨ ((∀ k ∈ Finset.Ico 1 p, 0 < i k ∧ i k < n / 2) ∧
        4 * p * ∑ k ∈ Finset.Ico 1 p, i k = ((p : ℝ) ^ 2 - 1) * n)

def weierstrass_discriminant_bound : Prop :=
  ∀ (β : ℝ) (p : ℕ) (f : ℕ → ℝ), 0 < β → β < 1 → p.Prime → 3 ≤ p → f 0 = 1 → f p = 1 →
    (∀ k, √β ≤ f k ∧ f k ≤ 1) → (∀ k, ({f (k + 2), f k} : Multiset ℝ) =
      {min (f (k + 1)) (f 1) / max (f (k + 1)) (f 1),
        max (f (k + 1) * f 1) (β / (f (k + 1) * f 1))}) →
      (∀ k, f k = 1) ∨ ((∀ k ∈ Finset.Ico 1 p, √β < f k ∧ f k < 1) ∧
        (∏ k ∈ Finset.Ico 1 p, f k) ^ (4 * p) = β ^ (p ^ 2 - 1))

def weierstrass_height_hypothesis_2 : Prop := weierstrass_integrality_condition_7 → weierstrass_discriminant_bound

def weierstrass_local_condition_17 : Prop := serre_uniformity_4 → weierstrass_discriminant_bound → torsion_invariant_abs_value_dichotomy

def torsion_invariant_map_compatibility : Prop :=
  ∀ (F K K' : Type) [Field F] [Field K] [Field K'] [Algebra F K] [Algebra F K']
    (W : WeierstrassCurve F) (f : K →ₐ[F] K') (p : ℕ) (T : (W.baseChange K).toAffine.Point),
      torsion_point_invariant (W.baseChange K') p (Affine.Point.map (W' := W) f T) =
        f (torsion_point_invariant (W.baseChange K) p T)

def torsion_invariant_under_variable_change : Prop :=
  ∀ (K : Type) [Field K] (W : WeierstrassCurve K) (C : VariableChange K),
    ∃ e : (C • W).toAffine.Point ≃+ W.toAffine.Point, ∀ (p : ℕ) (T : (C • W).toAffine.Point),
      p.Prime → addOrderOf T = p → torsion_point_invariant W p (e T) = torsion_point_invariant (C • W) p T

def weierstrass_discriminant_hypothesis : Prop := serre_uniformity_statement → torsion_invariant_under_variable_change

def weierstrass_local_height_bound : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] [CharZero K] (v : AbsoluteValue K ℝ)
    (W : WeierstrassCurve K), IsNonarchimedean v → W.Δ ≠ 0 →
    ∀ (p : ℕ) (T : W.toAffine.Point), p.Prime → 3 ≤ p → addOrderOf T = p →
      (v (jInv_1 W) ≤ 1 → v 6 ^ (12 * (p - 1)) ≤ v (torsion_point_invariant W p T)) ∧
      (1 < v (jInv_1 W) → v (jInv_1 W) ^ (p - 1) ≤ v (torsion_point_invariant W p T) ∨
        v (torsion_point_invariant W p T) ^ p * v (jInv_1 W) ^ (p - 1) = 1)

def weierstrass_reduction_hypothesis : Prop := torsion_invariant_under_variable_change → torsion_invariant_abs_value_dichotomy → torsion_invariant_dominates_discriminant_pow → weierstrass_local_height_bound

def weierstrass_global_height_bound : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F)),
    ∃ (v : AbsoluteValue (AlgebraicClosure F) ℝ) (q : ℝ), IsNonarchimedean v ∧ 1 < q ∧
      ∀ x : F, x ≠ 0 → v (algebraMap F (AlgebraicClosure F) x) = q ^ (-finite_place_order w x)

def local_residue_condition {F : Type} [Field F] [NumberField F] (p : ℕ) (j ρ : F)
    (w : HeightOneSpectrum (𝓞 F)) : Prop :=
  (0 ≤ finite_place_order w j → finite_place_order w ρ ≤ 12 * (p - 1) * finite_place_order w (6 : F)) ∧
  (finite_place_order w j < 0 → finite_place_order w ρ ≤ (p - 1) * finite_place_order w j ∨ p * finite_place_order w ρ = -(p - 1) * finite_place_order w j)

def torsion_invariant_nonzero_and_local_residue : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ) (T : weierstrass_representation_space W)
    (ρ : F), W.Δ ≠ 0 → p.Prime → 3 ≤ p → addOrderOf T = p →
    algebraMap F (AlgebraicClosure F) ρ = torsion_point_invariant (W.baseChange (AlgebraicClosure F)) p T →
      ρ ≠ 0 ∧ ∀ w, local_residue_condition p (jInv_1 W) ρ w

def weierstrass_degree_hypothesis : Prop := weierstrass_global_height_bound → torsion_invariant_dominates_discriminant_pow → weierstrass_local_height_bound → torsion_invariant_nonzero_and_local_residue

def weierstrass_global_hypothesis : Prop := torsion_invariant_map_compatibility → torsion_invariant_nonzero_and_local_residue → serre_uniformity_question_3

end Corollaries_1
