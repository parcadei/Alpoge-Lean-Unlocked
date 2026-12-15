module

public import P.WeierstrassValue_M10332
public import P.WeierstrassUniformizationCoordinate_M78254

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 IsDedekindDomain NumberField Real Module WeierstrassCurve
open scoped MatrixGroups Classical

def elliptic_reduction_condition_1 : Prop :=
  ∀ (K E : Type) [Field K] [Field E] [Algebra K E] [IsAlgClosed E] [CharZero E] (S : Set E),
    S.Finite → (∀ f : E →ₐ[K] E, ∀ x ∈ S, f x ∈ S) → ∀ x ∈ S, IsAlgebraic K x

def torsion_integrality_condition : Prop :=
  ∀ (F : Type) [Field F] [Algebra F ℂ] (ι : AlgebraicClosure F →ₐ[F] ℂ) (W : WeierstrassCurve F)
    (n : ℕ), {T : (W.baseChange ℂ).toAffine.Point | n • T = 0}.Finite →
    ∀ T : (W.baseChange ℂ).toAffine.Point, n • T = 0 → T ∈ (Affine.Point.map (W' := W) ι).range

def weierstrass_inertia_condition : Prop := elliptic_reduction_condition_1 → torsion_integrality_condition

def local_curve_condition_5 : Prop :=
  ∀ (A : Type) [AddCommGroup A] (p : ℕ) [Fact p.Prime], Nat.card {T : A // p • T = 0} = p ^ 2 →
    ∃ e : (Fin 2 → ZMod p) →+ A, Function.Injective e ∧ ∀ T, p • T = 0 → T ∈ e.range

def weierstrass_reduction_condition_31 : Prop :=
  torsion_invariant_map_compatibility → torsion_integrality_condition → local_curve_condition_5 → torsion_invariant_product_condition → torsion_basis_product_formula

def dedekind_field_bound : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x : F),
    (Function.support fun v : HeightOneSpectrum (𝓞 F) => finite_place_order v x).Finite ∧
    (x ≠ 0 → ∑ᶠ v : HeightOneSpectrum (𝓞 F), (finite_place_order v x : ℝ) * log (Ideal.absNorm v.asIdeal) =
      ∑ σ : F →+* ℂ, log ‖σ x‖) ∧
    Height.logHeight₁ x =
      ∑ᶠ v : HeightOneSpectrum (𝓞 F), max (-(finite_place_order v x : ℝ)) 0 * log (Ideal.absNorm v.asIdeal) +
        ∑ σ : F →+* ℂ, log (max 1 ‖σ x‖)

def dedekind_curve_condition_4 : Prop :=
  ∀ (K : Type) [Field K] (W : WeierstrassCurve K) (p : ℕ) (T T' : W.toAffine.Point), p.Prime →
    addOrderOf T = p → addOrderOf T' = p → T' ∈ AddSubgroup.zmultiples T →
      torsion_point_invariant W p T' = torsion_point_invariant W p T

def dedekind_curve_bound_2 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ) (T : weierstrass_representation_space W),
    p.Prime → addOrderOf T = p → (∀ σ, galois_action_on_points W σ T ∈ AddSubgroup.zmultiples T) →
      ∃ ρ : F, algebraMap F (AlgebraicClosure F) ρ =
        torsion_point_invariant (W.baseChange (AlgebraicClosure F)) p T

def weierstrass_ramification_condition : Prop := torsion_invariant_map_compatibility → dedekind_curve_condition_4 → dedekind_curve_bound_2

def weierstrass_isogeny_condition : Prop :=
  ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ)
    (T : weierstrass_representation_space W) (ρ : F), W.Δ ≠ 0 → p.Prime → 3 ≤ p → addOrderOf T = p →
    algebraMap F (AlgebraicClosure F) ρ = torsion_point_invariant (W.baseChange (AlgebraicClosure F)) p T →
      ∀ σ : F →+* ℂ, 1 ≤ C * (p : ℝ) ^ 12 * max 1 ‖σ (jInv_1 W)‖ * ‖σ ρ‖

def weierstrass_dedekind_condition_9 : Prop := torsion_invariant_map_compatibility → period_uniformization_hypothesis → weierstrass_isogeny_condition

def weierstrass_isogeny_bound : Prop :=
  ∀ B : ℝ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] (p : ℕ) (j ρ : F), p.Prime → 3 ≤ p →
    ρ ≠ 0 → (∀ w, local_residue_condition p j ρ w) →
    (∀ σ : F →+* ℂ, 1 ≤ B * (p : ℝ) ^ 12 * max 1 ‖σ j‖ * ‖σ ρ‖) →
      arithmetic_height j ≤ 2 / (p + 1) * ht j + C

def local_weierstrass_reduction_condition : Prop := dedekind_field_bound → weierstrass_isogeny_bound

def good_reduction_criterion : Prop :=
  ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
    (v : HeightOneSpectrum (𝓞 F)), ∃ (w : HeightOneSpectrum (𝓞 L)) (e : ℕ), 0 < e ∧
      (∀ x : F, finite_place_order w (algebraMap F L x) = e * finite_place_order v x) ∧ (IsGalois F L → e ∣ finrank F L)

def weierstrass_reduction_condition_15 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F)
    (L : IntermediateField F (AlgebraicClosure F)) (T : weierstrass_representation_space W),
    (∀ σ ∈ L.fixingSubgroup, galois_action_on_points W σ T = T) → T ∈ (Affine.Point.map (W' := W) L.val).range

def dedekind_curve_principle : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ)
    (L : IntermediateField F (AlgebraicClosure F)), W.Δ ≠ 0 → p.Prime → 3 ≤ p →
    FiniteDimensional F L → IsGalois F L → ¬ p ∣ finrank F L →
    (∀ σ ∈ L.fixingSubgroup, ∀ T : weierstrass_representation_space W, p • T = 0 → galois_action_on_points W σ T = T) →
      ∀ v : HeightOneSpectrum (𝓞 F), finite_place_order v (jInv_1 W) < 0 → (p : ℤ) ∣ finite_place_order v (jInv_1 W) ∨
        -((p : ℤ) ^ 2 - 1) * finite_place_order v (jInv_1 W) ≤ 12 * finite_place_order v (p : F)

def weierstrass_local_condition_11 : Prop :=
  torsion_invariant_map_compatibility → good_reduction_criterion → weierstrass_reduction_condition_15 → serre_uniformity_question_3 → torsion_basis_product_formula → dedekind_curve_principle

def arithmetic_height_bound_of_order_conditions : Prop :=
  ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] (p : ℕ) (j : F), p.Prime →
    (∀ v : HeightOneSpectrum (𝓞 F), finite_place_order v j < 0 → (p : ℤ) ∣ finite_place_order v j ∨
      -((p : ℤ) ^ 2 - 1) * finite_place_order v j ≤ 12 * finite_place_order v (p : F)) →
      arithmetic_height j ≤ 1 / p * ht j + C

def weierstrass_global_of_dedekind_bound : Prop := dedekind_field_bound → arithmetic_height_bound_of_order_conditions

def dedekind_curve_hypothesis_2 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime]
    (e : (Fin 2 → ZMod p) →+ weierstrass_representation_space W), torsion_basis_condition_1 W p e →
      ∃ r : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) →* GL (Fin 2) (ZMod p), ∀ σ v,
        galois_action_on_points W σ (e v) = e ((r σ : Matrix (Fin 2) (Fin 2) (ZMod p)).mulVec v)

def arithmetic_geometry_condition_30 : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (G : Type) [Group G]
    (r : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) →* G) (S : Set (AlgebraicClosure F)),
    S.Finite → (∀ σ, r σ = 1 ↔ ∀ x ∈ S, σ x = x) →
      ∃ L : IntermediateField F (AlgebraicClosure F), FiniteDimensional F L ∧ IsGalois F L ∧
        finrank F L = Nat.card r.range ∧ L.fixingSubgroup = r.ker

def elliptic_valuation_condition_1 : Prop := dedekind_curve_hypothesis_2 → arithmetic_geometry_condition_30 → serre_uniformity_condition_2

def galois_torsion_condition : Prop :=
  ∀ a b : ℤ, b ≠ 0 → IsCoprime a b → log (naturalRadical_1 b.natAbs) ≤ arithmetic_height ((a : ℚ) / b) ∧
    ht ((a : ℚ) / b) ≤ log ((max |a| |b| : ℤ) : ℝ)

def weierstrass_period_condition_5 : Prop := galois_torsion_condition → serre_uniformity_question

end Corollaries_1
