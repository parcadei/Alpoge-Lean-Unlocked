module
public import P.ExistsUniformAdjointResidualBound_M84161

@[expose] public section

open scoped BigOperators
noncomputable section
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis

structure PrimeBoundParameters where
  q₀ : Nat.Primes
  b : ℕ
  b₀ : ℕ
  b₁ : ℕ
  n : ℕ
  N : ℕ
  one_le_b : 1 ≤ b
  residue_scale_eq : 2 * b * n ≤ b₁
  residue_eq_2 : b₁ + 2 * b * n + b ≤ b₀
  level_eq : 2 * b * n + n + 4 * b ≤ b₀
  X : (k : ℕ) → characteristic_locus → ZMod ((q₀ : ℕ) ^ (b + 2 * b * (n - k - 1) + b₀))
  Z : characteristic_locus → ZMod ((q₀ : ℕ) ^ b₀)
  R : characteristic_locus → ZMod ((q₀ : ℕ) ^ b₁)
  admissible_parameter_pair : ℕ → characteristic_locus → ZMod ((q₀ : ℕ) ^ b₁)
  hypersurface_coefficient_family : ℕ → characteristic_locus → ZMod ((q₀ : ℕ) ^ b₀)
  eventually_norm_sub_fderiv_le_second_variable : siegel_uniformization_1 fun ω => ((fun k : Fin n => X k ω), Z ω, R ω, fun j : Fin N => (admissible_parameter_pair j ω, hypersurface_coefficient_family j ω))

namespace PrimeBoundParameters
variable (L : PrimeBoundParameters)

abbrev u : ℕ := (L.q₀ : ℕ) ^ L.b
abbrev s : ℕ := (L.q₀ : ℕ) ^ (2 * L.b)
abbrev B₀ : ℕ := (L.q₀ : ℕ) ^ L.b₀
abbrev M (k : ℕ) : ℕ := (L.q₀ : ℕ) ^ (2 * L.b * (L.n - k) + L.b₀)
abbrev MonotoneOrbitBounds (k : ℕ) : ℕ := (L.q₀ : ℕ) ^ (L.b + 2 * L.b * (L.n - k - 1) + L.b₀)

def recursive_residue_lift_1 : ℕ → characteristic_locus → ℤ
  | 0 => exists_uniform_adjoint_residual_bound L.Z
  | j + 1 => fun ω => (((exists_uniform_adjoint_residual_bound (L.X (L.n - (j + 1))) ω + (L.s : ℤ) * recursive_residue_lift_1 j ω : ℤ) :
      ZMod (L.M (L.n - (j + 1)))).val : ℤ)

def exi_138 (k : ℕ) : characteristic_locus → ℤ := L.recursive_residue_lift_1 (L.n - k)

def backward_lift (top : characteristic_locus → ℤ) : ℕ → characteristic_locus → ℤ
  | 0 => top
  | j + 1 => fun ω => (((exists_uniform_adjoint_residual_bound (L.X (L.n - (j + 1))) ω + (L.q₀ : ℤ) * backward_lift top j ω : ℤ) :
      ZMod (L.MonotoneOrbitBounds (L.n - (j + 1)))).val : ℤ)

def small (top : characteristic_locus → ℤ) (k : ℕ) : characteristic_locus → ℤ := L.backward_lift top (L.n - k)

def integral_coordinate_family (k j : ℕ) : characteristic_locus → ℤ := if j < k then exists_uniform_adjoint_residual_bound (L.X j) else L.exi_138 j

def witt_root_polynomial_bounds (c : ℤ) : characteristic_locus → ℤ := fun ω => c * exists_uniform_adjoint_residual_bound L.R ω

def integral_prime_coordinate (c : ℤ) (k j : ℕ) : characteristic_locus → ℤ :=
  if j < k then exists_uniform_adjoint_residual_bound (L.X j) else if j = L.n then exists_uniform_adjoint_residual_bound L.R else L.small (L.witt_root_polynomial_bounds c) j

end PrimeBoundParameters
end com_125
