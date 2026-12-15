import P.LocalSqErrorCutoffEstimate_M31250
import P.InitialTermMemWeightFiltration_M31552

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.ConstantTuple_1
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial
open submodule_growth_condition

namespace Place_1
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {L : Type} {dep : L → ℕ} {ω : L → ℝ}

def constant_arity_term (l : L) (h : 0 < dep l) : RelationTerm dep := ⟨(l, 0), h⟩

theorem universal_polynomial_coeff_zero (l : L) (h : 0 < dep l) : (exists_universal_support_polynomial p dep K l).coeff 0 = X (constant_arity_term l h) := by
  simp only [exists_universal_support_polynomial, WittVector.coeff_mk]
  exact dif_pos h

theorem var_pow_mem_weight_filtration {l : L} {m : ℕ} (h : 0 < dep l) (hl : dep l = m + 1) (j : ℕ) :
    ((X (constant_arity_term l h) ^ p ^ m) ^ j : Pol_101 K dep) ∈ weighted_polynomial_subspace p dep K ω (j * ω l) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have h1 := MultivariatePolynomials_1.weighted_coordinate_mem (p := p) (K := K) (ω := ω) (constant_arity_term l h) (p ^ m)
  have e : ((p ^ m : ℕ) : ℝ) * (ω l * exists_monic_division_degree_bound p (constant_arity_term l h)) = ω l := by
    show ((p ^ m : ℕ) : ℝ) * (ω l * ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ dep l)) = ω l
    rw [hl]
    push_cast
    field_simp
    ring
  exact pow_mem_weighted_polynomial_subspace (e ▸ h1) j

theorem mul_pow_mul_mem_weight_filtration_1 [Fintype L] [DecidableEq L] (hω : ∀ l, 0 ≤ ω l) {y : WittCoordinateLift p L K} {Q : Pol_101 K dep}
    (h : trdeg_of_independent_coordinate_polynomials dep K y Q ∈ weighted_polynomial_submodule_1 p dep K ω 1) {a : ℕ}
    {θ : ℝ} (hθ : θ < a) (R R' : Pol_101 K dep) : R * Q ^ a * R' ∈ weight_filtration_submodule dep K y ω θ := by
  rw [mul_comm R, mul_assoc]
  refine mul_mem_weight_filtration_of_left_mem hω ?_ _
  rw [weight_filtration_submodule, Submodule.mem_comap, AlgHom.toLinearMap_apply, map_pow]
  exact MultivariatePolynomials_1.mem_filtration_of_lt (pow_mem_weighted_submodule h a) (by rwa [mul_one])

variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {m s : ℕ}

end Place_1
open Place_1

end w_arith.ConstantTuple_1
