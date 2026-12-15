import P.AffineRatioCover_M57796
import P.LatticeMatrixCondition_M54520
import P.ExistsLatticePreimageOfIntegralPairing_M65890

namespace NumberFieldEmbeddings_1

open ComplexArithmetic.K Matrix Eff_100 Height

def ArithmeticComplexityBounds (B : ℝ) (z : ℂ) : Prop := ∃ (L : Type) (_ : Field L) (_ : NumberField L) (i : L →+* ℂ) (x : L),
  i x = z ∧ logHeight₁ x ≤ B * Module.finrank ℚ L

structure SeparatingFormFamily (g k : ℕ) (C : Type) [AddCommGroup C] (Γ : Subgroup (RingAut ℂ)) where
  Ω : Matrix (Fin g) (Fin g) ℂ
  map : V (Fin g) →+ C
  action : Γ →* Module.End ℤ C
  exi_130 : Adj_101 Ω
  ne_zero : k ≠ 0
  surjective : Function.Surjective map
  integral : ∀ a, map a = 0 → ∃ l, a = exists_kernel_vector_or_bounded_multiplier l
  exponent : ∀ l, map (k • exists_kernel_vector_or_bounded_multiplier l) = 0
  conjugate : ∀ σ : Γ, ∃ F, DifferentiablePointGerm Ω 1 F ∧ (∀ l, map l = 0 → trdeg_of_independent_coordinate_polynomials 1 (16 • l) F = F) ∧ ∀ n : ℕ, n ≠ 0 →
    ∃ (U : V (Fin g) →ₗ[ℝ] V (Fin g)) (d : ℂ), ∀ a, map (n • a) = 0 → action σ (map a) = map (U a) ∧
      σ.1 (EvenAutomorphicFunctionConditions Ω (4 • a)) = d * F (4 • U a) ∧
        ∀ b, map (n • b) = 0 → σ.1 (ex (16 * sym a b)) = ex (16 * sym (U a) (U b))

namespace SeparatingFormFamily
variable {g k : ℕ} {C : Type} [AddCommGroup C] {Γ : Subgroup (RingAut ℂ)} (X : SeparatingFormFamily g k C Γ)

def LatticeThetaFunction (F : V (Fin g) → ℂ) : Prop := DifferentiablePointGerm X.Ω 1 F ∧ ∀ l, X.map l = 0 → trdeg_of_independent_coordinate_polynomials 1 (16 • l) F = F

def mat_104 (σ : Γ) (F F' : V (Fin g) → ℂ) : Prop := ∀ (n : ℕ) a a', n ≠ 0 → X.map (n ^ 2 • a) = 0 →
  X.action σ (X.map a) = X.map a' → σ.1 (F ((16 * n) • a)) = F' ((16 * n) • a')

open Classical in
noncomputable def base_estimate_of_norm_transform (b : FiniteRelationWitnesses (Fin g) (16 * k)) : V (Fin g) → ℂ :=
  if derivation_coordinate_condition X.map.ker ((16 : ℝ) • field_range_le_of_ratios_generate b) then trdeg_of_independent_coordinate_polynomials 1 (field_range_le_of_ratios_generate b) (EvenAutomorphicFunctionConditions X.Ω) else 0

structure finite_lattice_configuration (M B : ℕ) (ω : ℂ) : Prop where
  low : ArithmeticComplexityBounds B ω
  orbit : (Set.range fun σ : Γ => σ.1 ω).encard ≤ B
  fixed : ∀ σ : Γ, σ.1 ω = ω → ∀ y, (16 * M) ^ 2 • y = 0 → X.action σ y = y

structure AlgebraicTorsionValues (M B : ℕ) (F : V (Fin g) → ℂ) : Prop where
  is_algebraic_of_is_integral_adjoin : ∀ (n : ℕ) x, n ≠ 0 → X.map (n • x) = 0 → IsAlgebraic ℚ (F x)
  low : ∀ x, X.map (M • x) = 0 → ArithmeticComplexityBounds B (F x)

structure TranslationInvariantForms {ι : Type} (ψ : ι → V (Fin g) → ℂ) : Prop where
  isTheta : ∀ i, X.LatticeThetaFunction (ψ i)
  form_transform_self : ∀ σ i, X.mat_104 σ (ψ i) (ψ i)
  integral_solution_of_inverse_matrices : ∀ b, X.base_estimate_of_norm_transform b ∈ Submodule.span ℂ (Set.range ψ)

structure IntegralProjectiveFamily {ι : Type} [Fintype ι] (ψ : ι → V (Fin g) → ℂ) (f : (Fin g → ℂ) → ι → ℂ)
    (Λ : AddSubgroup (Fin g → ℂ)) : Prop where
  embeds : Pro_100 f Λ
  mem_iff : ∀ a, eve_101 X.Ω a ∈ Λ ↔ X.map a = 0
  value : ∀ a, ∃ c : ℂ, c ≠ 0 ∧ f (eve_101 X.Ω a) = c • fun i => ψ i (16 • a)

end SeparatingFormFamily

def submodule_bound_of_finite_ring_bounds (B B' : ℕ) : ℕ := B * (B * B + B' + 1)

def Com_100.Isc_100 {K : Equ_100} {A : Abe_100 K} {e : Alg_100 →+* ℂ} {g k : ℕ} (F : Com_100 A e g)
    (X : SeparatingFormFamily g k (WittCoordinateLift A (e.comp (algebraMap K Alg_100))) (bou_100 (e '' K))) : Prop :=
  (∃ N : Matrix (Fin g) (Fin g) ℂ, N.det ≠ 0 ∧ ∀ a, X.map a = F.exp (N *ᵥ eve_101 X.Ω a)) ∧
    ∀ σ P, (X.action σ P).derivation_compatibility_of_realizations = CategoryTheory.CategoryStruct.comp (specMap_1 (σ.1 : ℂ →+* ℂ)) P.derivation_compatibility_of_realizations

variable (β : ℕ → ℕ)

def field_coordinate_relations : Prop := ∃ H : ℕ → ℕ, Computable H ∧ ∀ n, uniformization_principle (β n) n fun {_ _ _ g} F =>
  ∃ X : SeparatingFormFamily g (H n).factorial _ _, F.Isc_100 X

def computable_algebraic_torsion_value_bound : Prop := ∃ H : ℕ → ℕ → ℕ, Computable₂ H ∧ ∀ n t, uniformization_principle (β n) n fun {_ _ _ g} F =>
  ∀ k M (X : SeparatingFormFamily g k _ _), M ≠ 0 → M ≤ t → 16 * k ∣ M → F.Isc_100 X → ∃ c ω : ℂ, c ≠ 0 ∧
    X.finite_lattice_configuration M (H n t) ω ∧ ∀ b, X.AlgebraicTorsionValues M (H n t) (c • X.base_estimate_of_norm_transform b) ∧
      ∀ σ : RingAut ℂ, σ ω = ω → ∀ x, X.map (M • x) = 0 → σ (c * X.base_estimate_of_norm_transform b x) = c * X.base_estimate_of_norm_transform b x

end NumberFieldEmbeddings_1
