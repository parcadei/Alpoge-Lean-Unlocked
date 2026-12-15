module
public import P.TwoCubic_M22568

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 IsDedekindDomain NumberField Real Module WeierstrassCurve
open scoped MatrixGroups Classical

section NumberField

variable {F : Type} [Field F] [NumberField F]

abbrev weierstrass_representation_space (W : WeierstrassCurve F) : Type :=
  (W.baseChange (AlgebraicClosure F)).toAffine.Point

noncomputable def galois_action_on_points (W : WeierstrassCurve F) (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) :
    weierstrass_representation_space W →+ weierstrass_representation_space W :=
  Affine.Point.map (W' := W) (σ : AlgebraicClosure F →ₐ[F] AlgebraicClosure F)

def torsion_basis_condition_1 (W : WeierstrassCurve F) (p : ℕ) (e : (Fin 2 → ZMod p) →+ weierstrass_representation_space W) : Prop :=
  Function.Injective e ∧ ∀ T, p • T = 0 → T ∈ e.range

def mod_prime_surjectivity (W : WeierstrassCurve F) (p : ℕ) : Prop :=
  ∃ e, torsion_basis_condition_1 W p e ∧ ∀ g : SL(2, ZMod p), ∃ σ, ∀ v,
    galois_action_on_points W σ (e v) = e ((g : Matrix (Fin 2) (Fin 2) (ZMod p)).mulVec v)

noncomputable def arithmetic_height (x : F) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : 1 < v.valuation F x), log (Ideal.absNorm v.asIdeal)) /
    finrank ℚ F

noncomputable def elliptic_curve_height (W : WeierstrassCurve F) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : condExp_1 v W = 2), log (Ideal.absNorm v.asIdeal)) /
    finrank ℚ F

end NumberField

def j_denominator_radical_height_bound : Prop :=
  ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 → p.Prime →
    3 ≤ p → ¬ mod_prime_surjectivity W p → arithmetic_height (jInv_1 W) ≤ 2 / (p + 1) * ht (jInv_1 W) + C

def uniform_serre_bound : Prop :=
  ∀ d : ℕ, ∃ A : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 → p.Prime → 13 ≤ p → ¬ mod_prime_surjectivity W p →
      ht (jInv_1 W) ≤ 85 * elliptic_curve_height W + A * (1 + log |(discr F : ℝ)|)

def finite_j_invariants_of_nonsurjective_mod_prime : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (S : Finset (HeightOneSpectrum (𝓞 F))),
    {j : F | ∃ (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 ∧ j = jInv_1 W ∧ (∀ v ∉ S, condExp_1 v W ≤ 1) ∧
      p.Prime ∧ 13 ≤ p ∧ ¬ mod_prime_surjectivity W p}.Finite

def serre_uniformity_7 : Prop := Uniform_1 → uniform_serre_bound ∧ finite_j_invariants_of_nonsurjective_mod_prime

noncomputable def torsion_point_invariant {K : Type} [Field K] (W : WeierstrassCurve K) (p : ℕ)
    (T : W.toAffine.Point) : K :=
  (∏ k ∈ Finset.Ico 1 p, twoCubic_1 W ((k • T).xRep 0)) ^ 2 / W.Δ ^ (p - 1)

def serre_uniformity_statement : Prop :=
  ∀ (K : Type) [Field K] (W : WeierstrassCurve K) (C : VariableChange K),
    ∃ e : (C • W).toAffine.Point ≃+ W.toAffine.Point, ∀ P, P ≠ 0 →
      (e P).xRep 0 = (C.u : K) ^ 2 * P.xRep 0 + C.r

noncomputable def local_point_height {K : Type} [Field K] (v : AbsoluteValue K ℝ) (W : WeierstrassCurve K)
    (P : W.toAffine.Point) : ℝ := max (min (v (P.xRep 0)) 1) √(v W.b₈)

def absolute_value_weierstrass_curve_condition {K : Type} [Field K] (v : AbsoluteValue K ℝ) (W : WeierstrassCurve K) : Prop :=
  v W.b₂ = 1 ∧ v W.b₄ ≤ v W.b₈ ∧ v W.b₆ ≤ v W.b₈ ∧ v W.b₈ < 1 ∧ W.b₈ ≠ 0

def serre_uniformity_4 : Prop :=
  ∀ (K : Type) [Field K] (v : AbsoluteValue K ℝ) (W : WeierstrassCurve K), IsNonarchimedean v →
    absolute_value_weierstrass_curve_condition v W → ∀ (P Q : W.toAffine.Point) (s t : ℝ), s = local_point_height v W P →
      t = local_point_height v W Q → ({local_point_height v W (P + Q), local_point_height v W (P - Q)} : Multiset ℝ) =
        {min s t / max s t, max (s * t) (v W.b₈ / (s * t))}

def torsion_invariant_abs_value_dichotomy : Prop :=
  ∀ (K : Type) [Field K] (v : AbsoluteValue K ℝ) (W : WeierstrassCurve K), IsNonarchimedean v →
    absolute_value_weierstrass_curve_condition v W → ∀ (p : ℕ) (T : W.toAffine.Point), p.Prime → 3 ≤ p → addOrderOf T = p →
      1 ≤ v (torsion_point_invariant W p T) * v W.b₈ ^ (p - 1) ∨ v (torsion_point_invariant W p T) ^ p = v W.b₈ ^ (p - 1)

def serre_uniformity_condition : Prop := serre_uniformity_4 → torsion_invariant_abs_value_dichotomy

def torsion_invariant_dominates_discriminant_pow : Prop :=
  ∀ (K : Type) [Field K] (v : AbsoluteValue K ℝ) (W : WeierstrassCurve K), IsNonarchimedean v →
    W.Δ ≠ 0 → v W.b₂ ≤ 1 → v W.b₄ ≤ 1 → v W.b₆ ≤ 1 → v W.b₈ ≤ 1 →
    ∀ (p : ℕ) (T : W.toAffine.Point), p.Prime → 3 ≤ p → addOrderOf T = p →
      v W.Δ ^ (p - 1) ≤ v (torsion_point_invariant W p T)

def serre_uniformity_question_3 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (W : WeierstrassCurve L) (p : ℕ) (T : W.toAffine.Point),
    W.Δ ≠ 0 → p.Prime → 3 ≤ p → addOrderOf T = p → torsion_point_invariant W p T ≠ 0 ∧
      ∀ w : HeightOneSpectrum (𝓞 L),
        (0 ≤ finite_place_order w (jInv_1 W) → finite_place_order w (torsion_point_invariant W p T) ≤ 12 * (p - 1) * finite_place_order w (6 : L)) ∧
        (finite_place_order w (jInv_1 W) < 0 → finite_place_order w (torsion_point_invariant W p T) ≤ (p - 1) * finite_place_order w (jInv_1 W) ∨
          p * finite_place_order w (torsion_point_invariant W p T) = -(p - 1) * finite_place_order w (jInv_1 W))

def serre_uniformity_bound_1 : Prop := serre_uniformity_statement → torsion_invariant_abs_value_dichotomy → torsion_invariant_dominates_discriminant_pow → serre_uniformity_question_3

def serre_uniformity_question_1 : Prop :=
  ∀ (W : WeierstrassCurve ℂ) (L : PeriodPair), is_period_pair W L →
    ∃ φ : ℂ →+ W.toAffine.Point, Function.Surjective φ ∧ (∀ z, φ z = 0 ↔ z ∈ L.lattice) ∧
      ∀ z ∉ L.lattice, (φ z).xRep 0 = L.weierstrassP z - W.b₂ / 12

def serre_uniformity_condition_1 : Prop := sharp_szpiro_conjecture_3 → serre_uniformity_question_1

def weierstrass_representation_uniformity_condition : Prop :=
  ∀ (L L' : PeriodPair) (s : Finset ℂ), L.lattice ≤ L'.lattice → Even s.card →
    (∀ t ∈ s, t ∈ L'.lattice ∧ t ∉ L.lattice) → (∀ t ∈ s, ∀ t' ∈ s, t - t' ∈ L.lattice → t = t') →
    (∀ z ∈ L'.lattice, z ∈ L.lattice ∨ ∃ t ∈ s, z - t ∈ L.lattice) →
      (L'.g₂ ^ 3 - 27 * L'.g₃ ^ 2) * (∏ t ∈ s, L.derivWeierstrassP t) ^ 4 =
        (L.g₂ ^ 3 - 27 * L.g₃ ^ 2) ^ (s.card + 1)

def serre_uniformity_bound : Prop := sharp_szpiro_conjecture_3 → weierstrass_representation_uniformity_condition

def lattice_discriminant_norm_bound : Prop :=
  ∃ C : ℝ, ∀ (L : PeriodPair) (ρ : ℝ), 0 < ρ → (∀ ω ∈ L.lattice, ω ≠ 0 → ρ ≤ ‖ω‖) →
    ‖L.g₂ ^ 3 - 27 * L.g₃ ^ 2‖ ≤ C / ρ ^ 12

def torsion_invariant_product_condition : Prop :=
  ∃ C : ℝ, ∀ (W : WeierstrassCurve ℂ) (p : ℕ), W.Δ ≠ 0 → p.Prime → 3 ≤ p →
    (∀ T : W.toAffine.Point, addOrderOf T = p →
      1 ≤ C * (p : ℝ) ^ 12 * max 1 ‖W.c₄ ^ 3 / W.Δ‖ * ‖torsion_point_invariant W p T‖) ∧
    ∃ s : Finset W.toAffine.Point, (∀ T, T ∈ s ↔ addOrderOf T = p) ∧ s.card = p ^ 2 - 1 ∧
      (p : ℂ) ^ (12 * (p - 1)) * ∏ T ∈ s, torsion_point_invariant W p T = 1

def serre_uniformity_prime_condition : Prop :=
  sharp_szpiro_conjecture_4 → serre_uniformity_question_1 → weierstrass_representation_uniformity_condition → lattice_discriminant_norm_bound → sharp_szpiro_conjecture →
    torsion_invariant_product_condition

def torsion_basis_product_formula : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime], W.Δ ≠ 0 →
    3 ≤ p → ∃ e, torsion_basis_condition_1 W p e ∧ (p : AlgebraicClosure F) ^ (12 * (p - 1)) *
      ∏ v ∈ Finset.univ.erase (0 : Fin 2 → ZMod p), torsion_point_invariant _ p (e v) = 1

def serre_uniformity_degree_condition : Prop := torsion_invariant_product_condition → torsion_basis_product_formula

def serre_uniformity_question_2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (G : Subgroup (GL (Fin 2) (ZMod p))), p ∣ Nat.card G →
    (∃ v : Fin 2 → ZMod p, v ≠ 0 ∧ ∀ g ∈ G, ∃ c : ZMod p,
      (g : Matrix (Fin 2) (Fin 2) (ZMod p)).mulVec v = c • v) ∨
    ∀ g : SL(2, ZMod p), (g : GL (Fin 2) (ZMod p)) ∈ G

def j_height_bound_of_stable_torsion_subgroup : Prop :=
  ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ)
    (T : weierstrass_representation_space W), W.Δ ≠ 0 → p.Prime → 3 ≤ p → addOrderOf T = p →
    (∀ σ, galois_action_on_points W σ T ∈ AddSubgroup.zmultiples T) →
      arithmetic_height (jInv_1 W) ≤ 2 / (p + 1) * ht (jInv_1 W) + C

def serre_uniformity_image_condition : Prop := serre_uniformity_question_3 → torsion_invariant_product_condition → j_height_bound_of_stable_torsion_subgroup

def serre_uniformity_hypothesis : Prop :=
  ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ)
    (L : IntermediateField F (AlgebraicClosure F)), W.Δ ≠ 0 → p.Prime → 3 ≤ p →
    FiniteDimensional F L → IsGalois F L → ¬ p ∣ finrank F L →
    (∀ σ ∈ L.fixingSubgroup, ∀ T : weierstrass_representation_space W, p • T = 0 → galois_action_on_points W σ T = T) →
      arithmetic_height (jInv_1 W) ≤ 1 / p * ht (jInv_1 W) + C

def serre_uniformity_exceptional_set : Prop := serre_uniformity_question_3 → torsion_basis_product_formula → serre_uniformity_hypothesis

def serre_uniformity_condition_2 : Prop :=
  torsion_basis_product_formula → serre_uniformity_question_2 → j_height_bound_of_stable_torsion_subgroup → serre_uniformity_hypothesis → j_denominator_radical_height_bound

def log_tame_conductor_le_and_height_nonneg : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F), W.Δ ≠ 0 →
    logTameCond_1 W ≤ arithmetic_height (jInv_1 W) + 2 * elliptic_curve_height W ∧ 0 ≤ elliptic_curve_height W

def serre_uniformity_question_7 : Prop :=
  j_denominator_radical_height_bound → log_tame_conductor_le_and_height_nonneg → bilinear_comparison_condition → uniform_serre_bound ∧ finite_j_invariants_of_nonsurjective_mod_prime

def serre_uniformity_question_8 : Prop :=
  ∃ N₁ : ℕ, ∀ (W : WeierstrassCurve ℤ) (p : ℕ), W.Δ ≠ 0 → IsCoprime W.Δ W.c₄ → N₁ ≤ weierstrass_conductor_1 W →
    p.Prime → 13 ≤ p → mod_prime_surjectivity (W.baseChange ℚ) p

def serre_uniformity_question : Prop := j_denominator_radical_height_bound → szpiro_growth_property → serre_uniformity_question_8

def uniform_galois_image : Prop := SmoothHypersurfaceEstimates → serre_uniformity_question_8

end Corollaries_1
