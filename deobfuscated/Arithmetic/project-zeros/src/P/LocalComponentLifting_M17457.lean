module
public import P.Bounded_M58991
public import P.FieldRangeLeOfRatiosGenerate_M75980

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace com_125.Field.NumberFieldPrimeSets
open Ari_102 Ari_102.weighted_atlas_transform Polynomial

variable {𝔽 : Type} [Field 𝔽]

structure SubobjectRealization (M : Fin_101.{0} 𝔽) (T : Closed_1) where
  disjoint_average_norm_dist_bounds : ∀ {ι : Type} [Fintype ι], M.Sub ι →o T.Sub ι
  pure : ∀ {ι : Type} [Fintype ι] (S : M.Sub ι), T.PrincipalPartBasis (disjoint_average_norm_dist_bounds S) ∧ T.exi_111 (disjoint_average_norm_dist_bounds S) = Fin_101.eta_100 S
  bot : ∀ {ι : Type} [Fintype ι], disjoint_average_norm_dist_bounds (⊥ : M.Sub ι) = ⊥
  sum_index_submodule : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (S : M.Sub ι) (S' : M.Sub κ),
    disjoint_average_norm_dist_bounds (S.sum_index_submodule S' : M.Sub (ι ⊕ κ)) = (disjoint_average_norm_dist_bounds S).sum_index_submodule (disjoint_average_norm_dist_bounds S')
  comap : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : M.Sub ι) (S' : M.Sub κ),
    disjoint_average_norm_dist_bounds (S ⊓ S'.exi_108 (cast_int_matrix 𝔽 t)) = disjoint_average_norm_dist_bounds S ⊓ (disjoint_average_norm_dist_bounds S').exi_108 t
  map : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : M.Sub ι),
    (disjoint_average_norm_dist_bounds S).map t ≤ disjoint_average_norm_dist_bounds (S.map (cast_int_matrix 𝔽 t))

structure GradedWittAction (M : Fin_101.{0} 𝔽) where
  S : ∀ N : ℕ, M.Sub (Fin N)
  fib : ℤ → M.Sub Unit
  rk : ℝ
  dg : ℝ
  multiplier_le_cubic : ∀ N : ℕ, Fin_101.eta_100 (S N) ≤ N * rk
  value_le_lift : ∀ N : ℕ, N * rk - dg ≤ Fin_101.eta_100 (S N)
  succ_diff_le_rank : ∀ N : ℕ, Fin_101.eta_100 (S (N + 1)) - Fin_101.eta_100 (S N) ≤ rk
  eventually_ker_le_eval_ker : ∀ (N : ℕ) (u : ℤ), S (N + 1) ⊓ (⊥ : M.Sub Unit).exi_108 (cast_int_matrix 𝔽 (binary_monomial_row ((u, 1) : ℤ × ℤ) (N + 1))) =
    (S N).map (cast_int_matrix 𝔽 (linear_form_mul_matrix (1 : ℤ) (-u) N))
  absolute_value_comparison_of_extension_tests : ∀ (N : ℕ) (u : ℤ), (S N).map (cast_int_matrix 𝔽 (binary_monomial_row ((u, 1) : ℤ × ℤ) N)) ≤ fib u
  fiber_rank_eq : ∀ u : ℤ, Fin_101.eta_100 (fib u) = rk

variable {M : Fin_101.{0} 𝔽} {T : Closed_1}

def mat_100 (b : SubobjectRealization M T) (n : T.Sub Unit) (E : ℝ) {ι : Type} [Fintype ι] (S : M.Sub ι) : T.Sub ι :=
  n.pow ι ⊓ T.exists_uniform_valuation_bound_of_is_algebraic (-E) (b.disjoint_average_norm_dist_bounds S)

def subobject_realization_error (b : SubobjectRealization M T) (n : T.Sub Unit) (E : ℝ) {ι : Type} [Fintype ι] (S : M.Sub ι) : ℝ :=
  (T.rel (mat_100 b n E S) (mat_100 b T.o E S)).toReal

def lam (b : SubobjectRealization M T) (n : T.Sub Unit) (E : ℝ) (G : GradedWittAction M) (N : ℕ) (u : ℤ) (t : ℝ) : ℝ :=
  (T.rel ((mat_100 b n E (G.S N)).map (binary_monomial_row ((u, 1) : ℤ × ℤ) N)) (T.exists_uniform_valuation_bound_of_is_algebraic t n)).toReal

def local_component_lifting (b : SubobjectRealization M T) (n : T.Sub Unit) (E : ℝ) (G : GradedWittAction M) (N : ℕ) (u : ℤ) (t : ℝ) : ℝ :=
  t * G.rk - lam b n E G N u t

def weighted_root_polynomial (v : ℤ) (P J : ℕ) : ℤ[X] := ∏ j : Fin J, (X - C (v + (P : ℤ) * (j : ℕ)))

def int_polynomial_coefficient_matrix (b : ℤ[X]) (J N : ℕ) : Matrix (Fin J) (Fin N) ℤ := fun r i => (X ^ (i : ℕ) %ₘ b).coeff r

def monomial_div_by_monic_coeff_matrix (b : ℤ[X]) (k N : ℕ) : Matrix (Fin k) (Fin N) ℤ := fun r i => (X ^ (i : ℕ) /ₘ b).coeff r

def integral_coefficient_matrix (J N : ℕ) : Matrix (Fin N) (Fin J) ℤ := fun r i => if (r : ℕ) = i then 1 else 0

def integer_shift_matrix (v : ℤ) (P J N : ℕ) : Matrix (Fin J) (Fin N) ℤ := fun j i => (v + (P : ℤ) * (j : ℕ)) ^ (i : ℕ)

def pow_mul_factorial_pred (P J : ℕ) : ℕ := P ^ (J - 1) * (J - 1).factorial

end com_125.Field.NumberFieldPrimeSets
