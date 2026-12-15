import P.DerivationEmbeddingInvariance_M29818
import P.PrimeDvdOfDerivEqZeroOfResidueEqZero_M19154
set_option autoImplicit false

namespace UniformPoints_1.ValuedCoordinateSpace.C
open UniformBounds_1 Set ValuedFieldExtensions_3.DifferentialGeneratingSystem.J
variable {k K σ ι : Type} [Field k] [Field K] [Algebra k K] [Fintype σ] [DecidableEq σ] [Fintype ι] {z : σ → K}
  {D : σ → Derivation k K K} {μ : ValuationSubring K → ℕ} {m : ℕ} {w w' : ∀ O : ValuationSubring K, O.ValueGroup} {g : K}

theorem irreducibility_bounds_base_change (h : ConvexEquivariantParametrization D μ m w g) {a : K} (l : ∀ O, DualDerivationBasis k O → O.valuation a * w O ≤ w' O) : ConvexEquivariantParametrization D μ m w' (a * g) :=
  fun O o π u => mul_assoc a g _ ▸ (h O o π u).smul (l O o)

theorem symmetric_shear_conjugation : ConvexEquivariantParametrization D μ 0 (fun _ => 1) 1 := fun O _ π _ => vanishing_of_opposite_linear_forms.2 (by simp)

theorem low {y : ι → K} (h : ∀ a ∈ insert 1 (range y), ConvexEquivariantParametrization D μ m (fun _ => 1) (g * a)) :
    ConvexEquivariantParametrization D μ m (fun O => (ht y O)⁻¹) g := fun O o π u => by
  obtain ⟨β, a, b, c⟩ := exists_valuation_eq_height y O
  have := (h β a O o π u).smul (g' := β⁻¹) (γ' := (ht y O)⁻¹) (by rw [mul_one, map_inv₀, c])
  rwa [mul_right_comm, mul_comm β⁻¹, mul_inv_cancel_right₀ b] at this

variable [CharZero k] (intermediate_valuation_condition_holds_4 : intermediate_valuation_condition_7) (f : OrthogonalTripotentDecomposition z D)
include intermediate_valuation_condition_holds_4 f

theorem convex_equivariant_parametrization_mul {m' : ℕ} {g' : K} (h : ConvexEquivariantParametrization D μ m w g) (h' : ConvexEquivariantParametrization D μ m' w' g') : ConvexEquivariantParametrization D μ (m + m') (fun O => w O * w' O) (g * g') :=
  ((intermediate_valuation_condition_holds_4 k K f.fg σ z D f μ m w).2.2 g h).1 m' w' g' h'

theorem convex_equivariant_parametrization_pow (h : ConvexEquivariantParametrization D μ m w g) (n : ℕ) : ConvexEquivariantParametrization D μ (m * n) (fun O => w O ^ n) (g ^ n) := by
  induction n with
  | zero => simpa using symmetric_shear_conjugation
  | succ n ih => simpa only [← pow_succ, ← Nat.mul_succ] using convex_equivariant_parametrization_mul intermediate_valuation_condition_holds_4 f ih h

theorem exists_nonzero_unit_weight_parametrization (exists_homogeneous_of_bounded_polynomial : dehomogenization_coeff_spec_1) (finite_bound_of_analytic_condition : etale_solution_closure_laws) {y : σ → K} (tb : IsTranscendenceBasis k y) (n : g ≠ 0)
    (h : ConvexEquivariantParametrization D μ m (fun O => (ht y O)⁻¹) g) : ∃ c ≠ 0, ConvexEquivariantParametrization D μ (m * (2 * Fintype.card σ) + 1) (fun _ => 1) c := by
  obtain ⟨⟨D', f', -⟩, r⟩ := exists_homogeneous_of_bounded_polynomial k K f.fg σ y tb
  have := convex_equivariant_parametrization_mul intermediate_valuation_condition_holds_4 f (convex_equivariant_parametrization_pow intermediate_valuation_condition_holds_4 f h (2 * Fintype.card σ)) ((intermediate_valuation_condition_holds_4 k K f.fg σ z D f μ 1 fun O => ht y O ^ (2 * Fintype.card σ)).2.1
    (eval_complexity_bound D y) fun O o => ((finite_bound_of_analytic_condition k K f.fg σ y D' f' O o).1).imp fun u p => ⟨p.1, by
      rw [(r z D f).2 D' f' u, pow_one, map_mul, mul_left_comm]
      exact le_mul_of_one_le_right' (by simpa using p.2)⟩)
  exact ⟨_, mul_ne_zero one_ne_zero (mul_ne_zero (pow_ne_zero _ n) (r z D f).1), irreducibility_bounds_base_change this fun O _ => by
    rw [map_one, one_mul, ← mul_pow, inv_mul_cancel₀ (dot_one_pos_of_nonneg y O).ne', one_pow]⟩

theorem den (norm_kronecker_eq_mul : multivariate_polynomial_condition_14) {y : σ → K} (tb : IsTranscendenceBasis k y) (n : g ≠ 0) (h : ConvexEquivariantParametrization D μ m (fun O => (ht y O)⁻¹) g)
    (x : ι → K) : ∃ d ≠ 0, ∃ L, ∀ a ∈ insert 1 (range x), ConvexEquivariantParametrization D μ (m * L) (fun _ => 1) (d * a) := by
  obtain ⟨d, d0, L, hL⟩ := norm_kronecker_eq_mul k K σ ι y x fun i => tb.isAlgebraic_field.isAlgebraic _
  refine ⟨d * g ^ L, mul_ne_zero d0 (pow_ne_zero _ n), L, fun a m => mul_right_comm d a _ ▸ irreducibility_bounds_base_change (convex_equivariant_parametrization_pow intermediate_valuation_condition_holds_4 f h L) fun O o => ?_⟩
  rw [inv_pow, mul_inv_le_iff₀ (pow_pos (dot_one_pos_of_nonneg y O) L), one_mul, map_mul]
  refine le_trans (mul_le_mul' le_rfl ?_) (hL O o.2)
  obtain rfl | ⟨i, rfl⟩ := m
  exacts [(map_one _).trans_le (one_le_height x O), log_height_le_of_comparison x O i]

end UniformPoints_1.ValuedCoordinateSpace.C
