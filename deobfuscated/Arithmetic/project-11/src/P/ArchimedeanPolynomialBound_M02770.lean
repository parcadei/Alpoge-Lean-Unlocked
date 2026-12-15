import P.SublatticeShiftAndTailConditions_M88220

section

namespace ExplicitBounds_1.CountingFieldsBounds_1
open w_arith w_arith.V w_arith.V.AlgebraicSpecialization_1
namespace PolynomialNorms
open w_arith.V.AlgebraicSpecialization_1.PolynomialNorms
namespace separable_root_coordinate_interpolation
open Polynomial

theorem degree_lagrange_term_lt {F : Type} [Field F] {d : ℕ} (z : Fin d → F)
    (b : Fin d) (c : F) :
    degree (C c * ∏ a ∈ Finset.univ.erase b, (X - C (z a))) < d := by
  have h₁ : (C c * ∏ a ∈ Finset.univ.erase b, (X - C (z a))).natDegree ≤ d - 1 := by
    refine (natDegree_C_mul_le _ _).trans ((natDegree_prod_le _ _).trans ?_)
    simp [Finset.card_erase_of_mem]
  have h₂ : d - 1 < d := Nat.sub_lt b.pos one_pos
  exact degree_le_natDegree.trans_lt (by exact_mod_cast h₁.trans_lt h₂)

theorem interpolation_derivative_identity {F : Type} [Field F] {d : ℕ} (z : Fin d → F) (R : F[X]) :
    (∏ a, (X - C (z a))) ∣
      (∑ b, C (R.eval (z b)) * ∏ a ∈ Finset.univ.erase b, (X - C (z a))) - R * derivative
          (∏ a, (X - C (z a))) := by
  classical
  rw [derivative_prod_finset, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun b _ => ?_
  obtain ⟨k, hk⟩ := X_sub_C_dvd_sub_C_eval (a := z b) (p := R)
  refine ⟨-k, ?_⟩
  rw [← Finset.mul_prod_erase Finset.univ (fun a => X - C (z a)) (Finset.mem_univ b)]
  simp only [derivative_sub, derivative_X, derivative_C, sub_zero, mul_one]
  linear_combination (-(∏ a ∈ Finset.univ.erase b, (X - C (z a)))) * hk

end ExplicitBounds_1.CountingFieldsBounds_1.PolynomialNorms.separable_root_coordinate_interpolation

namespace ExplicitBounds_1.CountingFieldsBounds_1
open w_arith w_arith.V w_arith.V.AlgebraicSpecialization_1
namespace PolynomialNorms
open w_arith.V.AlgebraicSpecialization_1.PolynomialNorms
open Polynomial

theorem archimedean_polynomial_bound : PolynomialNorms.separable_root_coordinate_interpolation := by
  intro d P v hP
  obtain ⟨a, b, hab⟩ := hP
  let V : ℚ[X] := ∑ i : Fin d, C (v i) * X ^ (i : ℕ)
  refine ⟨-(V * b), ?_⟩
  intro F _ _ z hz
  let ScaledAdjointWitness : F[X] := ∑ i : Fin d, C ((v i : F)) * X ^ (i : ℕ)
  have hV : V.map (algebraMap ℚ F) = ScaledAdjointWitness := by
    simp [V, ScaledAdjointWitness, Polynomial.map_sum]
  have hab' : a.map (algebraMap ℚ F) * P.map (algebraMap ℚ F) + b.map (algebraMap ℚ F) * derivative
      (P.map (algebraMap ℚ F)) = 1 := by
    rw [derivative_map]
    simpa using congrArg (Polynomial.map (algebraMap ℚ F)) hab
  set Q : F[X] := ∏ a, (X - C (z a)) with hQ
  let S : F[X] := ∑ c, C ((-(V * b)).map (algebraMap ℚ F) |>.eval (z c)) * ∏ a ∈ Finset.univ.erase
      c, (X - C (z a))
  have hβ : (fun c => aeval (z c) (-(V * b))) = fun c
      => ((-(V * b)).map (algebraMap ℚ F)).eval (z c) := by
    funext c; rw [eval_map_algebraMap]
  have hdvd : Q ∣ S + ScaledAdjointWitness := by
    have h₁ := separable_root_coordinate_interpolation.interpolation_derivative_identity z ((-(V * b)).map (algebraMap ℚ F))
    have h₂ : S + ScaledAdjointWitness = (S - ((-(V * b)).map (algebraMap ℚ F)) * derivative Q) + ScaledAdjointWitness * a.map
        (algebraMap ℚ F) * Q := by
      rw [← hz]
      have : (-(V * b)).map (algebraMap ℚ F) = -(ScaledAdjointWitness * b.map (algebraMap ℚ F)) := by
        simp [Polynomial.map_neg, Polynomial.map_mul, hV]
      rw [this]
      linear_combination (-ScaledAdjointWitness) * hab'
    rw [h₂]
    exact dvd_add h₁ (dvd_mul_left _ _)
  have exists_weighted_homogeneous_monic_relation : degree (S + ScaledAdjointWitness) < degree Q := by
    have h_loc_7783 : degree Q = d := by simp [hQ, degree_prod]
    rw [h_loc_7783, ← mem_degreeLT]
    refine Submodule.add_mem _ (Submodule.sum_mem _ fun c _ => ?_) ?_
    · exact mem_degreeLT.mpr (separable_root_coordinate_interpolation.degree_lagrange_term_lt z c _)
    · exact mem_degreeLT.mpr (degree_sum_fin_lt _)
  have hS : -S = ScaledAdjointWitness := by
    have := eq_zero_of_dvd_of_degree_lt hdvd exists_weighted_homogeneous_monic_relation
    linear_combination -this
  funext i
  rw [hβ]
  change (-S).coeff i = (v i : F)
  rw [hS]
  simp [ScaledAdjointWitness, Fin.val_inj]

end ExplicitBounds_1.CountingFieldsBounds_1.PolynomialNorms
