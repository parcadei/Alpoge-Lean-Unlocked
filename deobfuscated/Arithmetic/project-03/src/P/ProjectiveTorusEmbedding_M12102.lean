import P.NumberFieldIdealCondition_M38924
import P.ExistsAuxiliaryOfOrbitApproximation_M55780

namespace NumberFieldEmbeddings_1

open ComplexArithmetic.K Matrix MvPolynomial Filter Topology

variable {g M : ℕ} {ι : Type} [Fintype ι] {f f' : (Fin g → ℂ) → ι → ℂ} {Λ Λ' : AddSubgroup (Fin g → ℂ)}
  {Ω Ω' : Matrix (Fin g) (Fin g) ℂ}

def period_subgroup_locus (Ω : Matrix (Fin g) (Fin g) ℂ) : AddSubgroup (Fin g → ℂ) :=
  ((fromCols Ω (1 : Matrix (Fin g) (Fin g) ℂ)).mulVecLin.toAddMonoidHom.comp ((Int.castAddHom ℂ).compLeft _)).range

def lattice_relation (Λ Λ' : AddSubgroup (Fin g → ℂ)) : Prop :=
  ∃ T : (Fin g → ℂ) ≃ₗ[ℂ] (Fin g → ℂ), ∀ v, T v ∈ Λ' ↔ v ∈ Λ

structure Pro_100 (f : (Fin g → ℂ) → ι → ℂ) (Λ : AddSubgroup (Fin g → ℂ)) : Prop where
  differentiable : Differentiable ℂ f
  ne_zero : ∀ z, f z ≠ 0
  projective_derivative_injective : ∀ z t (c : ℂ), fderiv ℂ f z t = c • f z → t = 0
  fibre : ∀ z w, (∃ c : ℂ, f z = c • f w) ↔ z - w ∈ Λ
  compact : ∃ K, IsCompact K ∧ ∀ z, ∃ w ∈ K, z - w ∈ Λ

def differential_dimension_bound (g : ℕ) : ℕ := 2 * ((4 ^ g + 1) * genus_level_degree_bound g 2).factorial

def period_kernel_factorial_torsion_condition (n : ℕ) (Λ : AddSubgroup (Fin g → ℂ)) : Prop := open Eff_100 NumberField in
  ∃ (K : Equ_100) (_ : NumberField K) (A : Abe_100 K) (σ : K →+* ℂ) (U : _) (t : Fin (dim A) → _) (u : _ →+ WittCoordinateLift A σ)
    (Ω N : Matrix (Fin (dim A)) (Fin (dim A)) ℂ) (h : dim A = g), (Module.finrank ℚ K ≤ n ∧ (discr K).natAbs ≤ n) ∧
    (∀ (w : Pad_200 K) (E : TaggedMatrixPreservation w), n < E.p → iterated_derivative_bound A w) ∧ AbelianUniformizationCondition (U := U) t u ∧ Adj_101 Ω ∧ N.det ≠ 0 ∧
    (∀ z, u (N *ᵥ z) = 0 → z ∈ period_subgroup_locus Ω) ∧ (∀ z ∈ period_subgroup_locus Ω, n.factorial • u (N *ᵥ z) = 0) ∧ Λ = h ▸ u.ker

def number_field_differential_condition_4 : Prop := ∃ B : ℕ → ℕ, Computable B ∧ ∀ n, ∀ g ≤ n, ∃ S : Finset (AddSubgroup (Fin g → ℂ)),
  S.card ≤ B n ∧ ∀ Λ, period_kernel_factorial_torsion_condition n Λ → ∃ Λ' ∈ S, lattice_relation Λ Λ'

end NumberFieldEmbeddings_1
