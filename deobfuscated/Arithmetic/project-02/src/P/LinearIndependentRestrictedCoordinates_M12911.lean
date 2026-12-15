import P.FgAdjoinAndIsTranscendenceBasis_M69025
import P.ProjectiveMatrixDescent_M46529

noncomputable section

open Set Filter Polynomial
open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.ArithmeticProducts
open Genus_1

variable {A : Subalgebra ℂ ℂ⸨X⸩} {γ k d : ℕ} {φ f : A} {b : Fin k → A} {u : GaloisEquivariantPlaneData k d}

private theorem Dua_100.linear_independent_restricted_coordinates (hb : Dua_100 φ b) (T : ℂ) :
    LinearIndependent ℂ fun (x : homogeneous_system_of_integral_extension φ T) (a : Fin k) => x.1 (b a) := by
  have hli := (linearIndependent_algHom_toLinearMap ℂ A ℂ).comp _ (Subtype.val_injective (p := (· ∈ homogeneous_system_of_integral_extension φ T)))
  rw [linearIndependent_iff'] at hli ⊢
  refine fun s l hl => hli s l (LinearMap.ext fun y => ?_)
  obtain ⟨q, hq⟩ := (hb y).exists
  have h1 : ∀ a, ∑ x ∈ s, l x * x.1 (b a) = 0 := fun a => by simpa using congrFun hl a
  have h2 : ∀ x : homogeneous_system_of_integral_extension φ T, x.1 y = ∑ a, (q a).eval T * x.1 (b a) := fun x => by rw [hq, map_sum_aeval_mul x.2]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, Function.comp_apply, AlgHom.toLinearMap_apply, smul_eq_mul,
    LinearMap.zero_apply, h2, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun a _ => ?_
  simp only [mul_left_comm _ ((q a).eval T)]
  rw [← Finset.mul_sum, h1, mul_zero]

theorem Dua_100.affine_open_field_points (hb : Dua_100 φ b) (T : ℂ) : (homogeneous_system_of_integral_extension φ T).Finite :=
  (hb.linear_independent_restricted_coordinates T).finite

theorem Dua_100.fiber_ncard_le_of_dual_tangent (hb : Dua_100 φ b) (T : ℂ) : (homogeneous_system_of_integral_extension φ T).ncard ≤ k := by
  have := (hb.affine_open_field_points T).fintype
  have h := (hb.linear_independent_restricted_coordinates T).fintype_card_le_finrank
  rwa [Module.finrank_fin_fun, ← Nat.card_eq_fintype_card] at h

end w_arith.PolynomialLinearAlgebra_1.ArithmeticProducts
