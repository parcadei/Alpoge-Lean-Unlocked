import Mathlib
import P.WittCoordinateLift_M28223
import P.SmallParameterValuation_M38332
import P.ExistsNonzeroMinorAndLargerVanish_M83831

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace analytic_valuation_criterion

open NumberField MvPolynomial

noncomputable section

def polynomial_coordinate_value_1 {K σ : Type} [Field K] (F : MvPolynomial (Option σ) ℤ) (x y : Option σ → K) (i : Option σ) : K :=
  y i * aeval x (pderiv i F) / (y none * aeval x (pderiv none F))

def polynomial_coordinate_affine_height_bound : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (l : k), l ≠ 0 → l ≠ 1 →
    ∀ (σ : Type) [Fintype σ] (F : MvPolynomial (Option σ) ℤ) (ε : ℝ), 0 < ε →
    ∃ (G : MvPolynomial σ ℤ) (A : ℝ) (B : ℕ), G ≠ 0 ∧
      ∀ (K : Type) [Field K] [NumberField K] [Algebra k K] (x y : Option σ → K),
        (∀ i, y i ^ 2 = x i * (x i - 1) * (x i - algebraMap k K l)) → aeval x F = 0 →
        y none * aeval x (pderiv none F) ≠ 0 → aeval (fun s => x (some s)) G ≠ 0 → ∀ i,
          residue_matrix_condition_6.affineHeight_1 (polynomial_coordinate_value_1 F x y i) ≤ ε * ∑ j, residue_matrix_condition_6.affineHeight_1 (x j) +
            A * (residue_matrix_condition_6.weierstrass_field_constant K + (Module.finrank ℚ K : ℝ) ^ B)

structure ScaledPeriodPair where
  l : ℂ
  L : PeriodPair
  alg : IsAlgebraic ℚ l
  eventually_map_ne_zero : l ≠ 0
  nat_cast_add_one_ne_zero : l ≠ 1
  g2 : L.g₂ = 4 / 3 * (l ^ 2 - l + 1)
  lift_compatibility_of_intertwining : L.g₃ = 4 / 27 * ((l + 1) * (l - 2) * (2 * l - 1))

variable (E : ScaledPeriodPair)

def period_coordinate_eq_ratio (z : ℂ) : ℂ := E.L.weierstrassP z + (1 + E.l) / 3

def weierstrass_function_component (z : ℂ) : ℂ := E.L.derivWeierstrassP z / 2

def dependent_pair_germ_bound {n : ℕ} (z : Fin n → ℂ) : Fin (n + n) → ℂ := Fin.append (fun i => period_coordinate_eq_ratio E (z i)) fun i => weierstrass_function_component E (z i)

def complex_coordinate_condition_3 {n : ℕ} (Y : Set (Fin (n + n) → ℂ)) (α : Fin n → ℂ) : Prop :=
  (∀ i, ∀ w ∈ E.L.lattice, α i * w ∈ E.L.lattice) ∧
    ∀ z : Fin n → ℂ, (∀ i, z i ∉ E.L.lattice) → dependent_pair_germ_bound E z ∈ Y → ∑ i, α i * z i ∈ E.L.lattice

def locus_dimension {n : ℕ} (Y : Set (Fin (n + n) → ℂ)) : ℕ :=
  Module.finrank ℂ (Submodule.span ℂ {α : Fin n → ℂ | complex_coordinate_condition_3 E Y α})

def Sub (n : ℕ) (q : Ideal (MvPolynomial (Fin (n + n)) ℂ)) : Prop :=
  q.IsPrime ∧ ∀ i : Fin n, X (Fin.natAdd n i) ^ 2 -
    X (Fin.castAdd n i) * (X (Fin.castAdd n i) - 1) * (X (Fin.castAdd n i) - C E.l) ∈ q

def local_derivation_defect (n : ℕ) (q : Ideal (MvPolynomial (Fin (n + n)) ℂ)) : ℤ :=
  (n : ℤ) - (locus_dimension E (EllipticFunctionArithmetic.complex_zero_locus_of_ideal q) : ℤ) - (AnalyticFieldExtensions_1.polynomial_ideal_complexity q : ℤ)

def coordinate_field_polynomial_system_condition : Prop :=
  polynomial_coordinate_affine_height_bound → ∀ (E : ScaledPeriodPair) (n : ℕ) (p : Ideal (MvPolynomial (Fin (n + n)) ℂ)), Sub E n p → ∀ e : ℤ,
    ∃ Qs : Finset (Ideal (MvPolynomial (Fin (n + n)) ℂ)),
      (∀ q ∈ Qs, Sub E n q ∧ p ≤ q ∧ local_derivation_defect E n q < e) ∧
        ∀ q, Sub E n q → p ≤ q → local_derivation_defect E n q < e → ∃ q' ∈ Qs, q' ≤ q

def coordinate_field_polynomial_solution_condition : Prop :=
  polynomial_coordinate_affine_height_bound → ∀ (E : ScaledPeriodPair) (n : ℕ) (p : Ideal (MvPolynomial (Fin (n + n)) ℂ)), Sub E n p →
    {q | Sub E n q ∧ p ≤ q ∧ ∀ q', Sub E n q' → p ≤ q' → q' < q → local_derivation_defect E n q < local_derivation_defect E n q'}.Finite

def scaled_period_pair_of_algebraic_parameter : Prop := ∀ l : ℂ, IsAlgebraic ℚ l → l ≠ 0 → l ≠ 1 → ∃ E : ScaledPeriodPair, E.l = l

end

end analytic_valuation_criterion
