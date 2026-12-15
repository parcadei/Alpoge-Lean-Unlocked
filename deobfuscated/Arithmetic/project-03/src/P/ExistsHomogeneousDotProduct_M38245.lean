module
public import Mathlib

@[expose] public section

noncomputable section

open Polynomial IntermediateField Module
open scoped Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1

structure Frame (F K : Type) [Field F] [Field K] [Algebra F K] where
  T : K
  μ : K
  transcendental : Transcendental F T
  finite : FiniteDimensional F⟮T⟯ K
  mu_ne_zero_1 : μ ≠ 0

namespace Frame

variable {F K : Type} [Field F] [Field K] [Algebra F K] (η : Frame F K)

instance : FiniteDimensional F⟮η.T⟯ K := η.finite

def residue_degree_eq_finrank_of_surjective : ℕ := finrank F⟮η.T⟯ K

def triv (k : ℕ) : K →ₗ[F] K := LinearMap.mulRight F (η.μ ^ k)

def plane_parametrization_condition (u : K) : Prop := IsIntegral (Algebra.adjoin F {η.T}) u

def local_value_condition (D : ℕ) (u : K) : Prop :=
  η.plane_parametrization_condition u ∧ IsIntegral (Algebra.adjoin F {η.T⁻¹}) (u / η.T ^ D)

def exists_homogeneous_dot_product (r : F⟮η.T⟯) : F[X] := Function.invFun (aeval (R := F) (AdjoinSimple.gen F η.T)) r

def polynomial_of_adjoin_element (u : K) : F[X] := η.exists_homogeneous_dot_product (Algebra.trace F⟮η.T⟯ K u)

def adjoin_relation_polynomial (u : K) : F[X][Y] :=
  ∑ j ∈ Finset.range (η.residue_degree_eq_finrank_of_surjective + 1), monomial j (η.exists_homogeneous_dot_product ((Algebra.lmul F⟮η.T⟯ K u).charpoly.coeff j))

@[simp] theorem triv_eq_mul_pow (k : ℕ) (s : K) : η.triv k s = s * η.μ ^ k := rfl

theorem triv_add_mul (k j : ℕ) (s t : K) : η.triv (k + j) (s * t) = η.triv k s * η.triv j t := by
  simp only [triv_eq_mul_pow, pow_add]; ring

theorem trivialization_injective (k : ℕ) : Function.Injective (η.triv k) :=
  mul_left_injective₀ (pow_ne_zero k η.mu_ne_zero_1)

theorem degree_pos_of_homogeneous_zero : 0 < η.residue_degree_eq_finrank_of_surjective := finrank_pos

end Frame

end w_arith.scalar_extension_condition_1
