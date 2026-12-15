module
public import P.RootTranslationCondition_M10717

@[expose] public section

namespace Corollaries_1.zilber_pink_conjecture_1.WeierstrassPlaces

open AbcStatement_1 Real Module NumberField
open scoped Classical

def curve_of_invariants {K : Type} [Field K] (c₄ c₆ : K) : WeierstrassCurve K := ⟨0, 0, 0, -27 * c₄, -54 * c₆⟩

def log_norm_le_degree_height : Prop :=
  ∀ (L : IntermediateField ℚ Algebraic_1) [NumberField L] (x : L),
    Real.log (max 1 ‖((x : Algebraic_1) : ℂ)‖) ≤ finrank ℚ L * ht x

def log_height_polynomial_eval_le : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (ι : Type) [Fintype ι] (α : ι → K) (P : MvPolynomial ι ℤ),
    Height.logHeight₁ (MvPolynomial.aeval α P) ≤
      finrank ℚ K * Real.log (∑ m ∈ P.support, |(P.coeff m : ℝ)|) +
        P.totalDegree * Height.logHeight (fun i : Option ι => i.elim 1 α)

def tuple_height_bound : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (ι : Type) [Fintype ι] (x : ι → K) (c : K) (N : ℕ) (C : ℝ),
    1 ≤ N → 1 ≤ C → (∀ (v : InfinitePlace K) (i : ι), v (x i) ≤ C * N ^ 3 * max 1 (v c) ^ 2) →
    (∀ (v : FinitePlace K) (i : ι), v (x i) ≤ (v (N : K))⁻¹ ^ 3 * max 1 (v c) ^ 2) →
      Height.logHeight (fun i : Option ι => i.elim 1 x) ≤
        finrank ℚ K * (Real.log C + 6 * Real.log N) + 2 * Height.logHeight₁ c

def weierstrass_height_condition_24 : Prop :=
  ∀ (K : Type) [Field K] (v : AbsoluteValue K ℝ) (c₄ c₆ x y : K) (m : ℕ) (h),
    IsNonarchimedean v → c₄ ^ 3 - c₆ ^ 2 = 1728 → 1 ≤ m →
    m • (.some x y h : (curve_of_invariants c₄ c₆).toAffine.Point) = 0 → v ((m : K) ^ 2 * x) ≤ max 1 (v c₄)

def torsion_abscissa_bound : Prop := elliptic_height_condition → weierstrass_height_condition_24

def weierstrass_point_torsion_of_period_mul : Prop :=
  ∀ (Λ : PeriodPair) (z : ℂ) (n : ℕ), Λ.g₂ ^ 3 - 27 * Λ.g₃ ^ 2 ≠ 0 → z ∉ Λ.lattice →
    (n : ℂ) * z ∈ Λ.lattice → ∃ h, n • (.some (Λ.weierstrassP z) (Λ.derivWeierstrassP z / 2) h :
      (curve_of_invariants (Λ.g₂ / 108) (Λ.g₃ / 216)).toAffine.Point) = 0

def weierstrass_arithmetic_condition_4 : Prop := serre_uniformity_question_1 → weierstrass_point_torsion_of_period_mul

def weierstrass_degree_condition_1 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (L : IntermediateField ℚ Algebraic_1) [NumberField L] (j : L) (Λ : PeriodPair)
    (A : Set (Matrix (Fin 2) (Fin 2) (ZMod p))), 3 ≤ p → period_pair_residue_matrix_condition L j Λ A →
    ∃ (M : IntermediateField ℚ Algebraic_1) (_ : NumberField M) (c₄ c₆ : M), L ≤ M ∧
      ((c₄ : Algebraic_1) : ℂ) = Λ.g₂ / 108 ∧ ((c₆ : Algebraic_1) : ℂ) = Λ.g₃ / 216 ∧
      ∀ (h : Fin 2 → ZMod 2) (a : Fin 2 → ZMod p), torsion_period_value Λ h a ∉ Λ.lattice →
        ∃ (x y : M) (hP : (curve_of_invariants c₄ c₆).toAffine.Nonsingular x y),
          ((x : Algebraic_1) : ℂ) = Λ.weierstrassP (torsion_period_value Λ h a) ∧
          ((y : Algebraic_1) : ℂ) = Λ.derivWeierstrassP (torsion_period_value Λ h a) / 2 ∧
          (2 * p) • (.some x y hP : (curve_of_invariants c₄ c₆).toAffine.Point) = 0

def period_point_is_torsion : Prop := weierstrass_point_torsion_of_period_mul → weierstrass_degree_condition_1

def bounded_number_field_period_data : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (L : IntermediateField ℚ Algebraic_1) [NumberField L] (j : L) (Λ : PeriodPair)
    (A : Set (Matrix (Fin 2) (Fin 2) (ZMod p))), 3 ≤ p → period_pair_residue_matrix_condition L j Λ A →
    ∃ (M : IntermediateField ℚ Algebraic_1) (_ : NumberField M) (c : M) (β : Finset M), L ≤ M ∧
      ((c : Algebraic_1) : ℂ) = Λ.g₂ / 108 ∧
      (∀ w : ℂ, (w = Λ.g₂ / 2 ∨ ∃ (h : Fin 2 → ZMod 2) (a : Fin 2 → ZMod p),
        w = Λ.weierstrassP (torsion_period_value Λ h a) ∨ w = Λ.derivWeierstrassP (torsion_period_value Λ h a)) →
          ∃ b ∈ β, ((b : Algebraic_1) : ℂ) = w) ∧
      (∀ b ∈ β, ∀ v : InfinitePlace M, v b ≤ 10 ^ 16 * (2 * p) ^ 3 * max 1 (v c) ^ 2) ∧
      ∀ b ∈ β, ∀ v : FinitePlace M, v b ≤ (v ((2 * p : ℕ) : M))⁻¹ ^ 3 * max 1 (v c) ^ 2

def torsion_finite_place_bounds : Prop :=
  weierstrass_degree_condition_1 → weierstrass_height_condition_24 → elliptic_number_field_condition_1 → bounded_number_field_period_data

def weierstrass_uniformity_condition_2 : Prop :=
  ∀ Λ : PeriodPair,
    (6 * Λ.weierstrassP (Λ.ω₁ / 2) ^ 2 - Λ.g₂ / 2) * (6 * Λ.weierstrassP (Λ.ω₂ / 2) ^ 2 - Λ.g₂ / 2) *
      (6 * Λ.weierstrassP ((Λ.ω₁ + Λ.ω₂) / 2) ^ 2 - Λ.g₂ / 2) = -(Λ.g₂ ^ 3 - 27 * Λ.g₃ ^ 2) / 2

def weierstrass_arithmetic_reduction : Prop := serre_uniformity_question_1 → weierstrass_uniformity_condition_2

def period_ratio_lattice_norm_bounds : Prop :=
  ∀ Λ : PeriodPair, WeightedLatticeBasis Λ → Λ.g₂ ^ 3 - 27 * Λ.g₃ ^ 2 = 6 ^ 12 →
    ‖Λ.ω₂ / Λ.ω₁‖ ≤ 100 + 2 * Real.log (1 + ‖Λ.g₂‖) ∧ ‖Λ.ω₁‖⁻¹ ≤ 20 * (1 + ‖Λ.g₂‖) ^ (1 / 4 : ℝ)

def weierstrass_number_field_condition_11 : Prop :=
  sharp_szpiro_conjecture → weierstrass_field_condition_1 → elliptic_number_field_condition_1 → weierstrass_point_torsion_of_period_mul → weierstrass_uniformity_condition_2 →
    period_ratio_lattice_norm_bounds

def weierstrass_height_condition_14 : Prop :=
  log_norm_le_degree_height → log_height_polynomial_eval_le → tuple_height_bound → bounded_number_field_period_data → period_ratio_lattice_norm_bounds →
    weierstrass_height_condition_3

end Corollaries_1.zilber_pink_conjecture_1.WeierstrassPlaces
