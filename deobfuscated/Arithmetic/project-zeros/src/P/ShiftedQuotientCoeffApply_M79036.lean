module

public import P.PowMulModByMonic_M83759
public import Mathlib.Algebra.Polynomial.RingDivision

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.AdicLiftingConditions.PrimePolynomialReduction

open Ari_102 Ari_102.DenseRationalPlaceSystem Ari_102.weighted_atlas_transform Matrix Polynomial

variable {A : DenseRationalPlaceSystem} {k : ℕ} (F : IntegralNodeData A k)

def local_pair_block_matrix (m : ℕ) : Matrix (Fin (2 * F.local_pair_relation) × Fin k) (Fin (2 * F.local_pair_relation) × Fin k) ℤ :=
  Matrix.diagonal fun p => if (p.1 : ℕ) < m then 1 else 0

def local_block_matrix (m : ℕ) : Matrix (Fin (2 * F.local_pair_relation) × Fin k) (Fin (2 * F.local_pair_relation) × Fin k) ℤ :=
  Matrix.diagonal fun p => if m ≤ (p.1 : ℕ) then 1 else 0

def integer_block_matrix (b m : ℕ) : Matrix (Fin b × Fin k) (Fin (2 * F.local_pair_relation) × Fin k) ℤ :=
  Matrix.of fun transform_germ_unique h_arg_1647 => if transform_germ_unique.2 = h_arg_1647.2 ∧ m ≤ (h_arg_1647.1 : ℕ) then
    (((F.indexed_int_polynomial transform_germ_unique.2).comp (Polynomial.X + Polynomial.C (F.node transform_germ_unique.2))) ^ (2 * F.local_pair_relation - m) *
      (Polynomial.X : ℤ[X]) ^ ((h_arg_1647.1 : ℕ) - m)).coeff transform_germ_unique.1 else 0

def shifted_quotient_coeff (Q : ℤ[X]) (a : ℤ) (j : ℕ) : ℤ[X] →ₗ[ℤ] ℤ :=
  (Polynomial.lcoeff ℤ j) ∘ₗ (Polynomial.aeval (Polynomial.X + Polynomial.C a : ℤ[X])).toLinearMap ∘ₗ
    Polynomial.divByMonicHom Q

theorem shifted_quotient_coeff_apply (Q : ℤ[X]) (a : ℤ) (j : ℕ) (p : ℤ[X]) :
    shifted_quotient_coeff Q a j p = ((p /ₘ Q).comp (Polynomial.X + Polynomial.C a)).coeff j := by
  simp only [shifted_quotient_coeff, LinearMap.comp_apply, AlgHom.toLinearMap_apply, Polynomial.divByMonicHom_apply,
    Polynomial.lcoeff_apply, Polynomial.comp_eq_aeval]

theorem shifted_quotient_coeff_sum (Q : ℤ[X]) (a : ℤ) (j : ℕ) {N : ℕ} (P : ℤ[X]) (hP : P.natDegree < N) :
    ∑ n : Fin N, (((Polynomial.X : ℤ[X]) ^ (n : ℕ) /ₘ Q).comp (Polynomial.X + Polynomial.C a)).coeff j *
      P.coeff n = ((P /ₘ Q).comp (Polynomial.X + Polynomial.C a)).coeff j := by
  rw [← shifted_quotient_coeff_apply]
  conv_rhs => rw [P.as_sum_range' N hP]
  rw [map_sum, Fin.sum_univ_eq_sum_range (fun n => ((((Polynomial.X : ℤ[X]) ^ n /ₘ Q).comp
    (Polynomial.X + Polynomial.C a)).coeff j * P.coeff n))]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [← Polynomial.smul_X_eq_monomial, LinearMap.map_smul, shifted_quotient_coeff_apply, smul_eq_mul, mul_comm]

theorem prime_polynomial_monic : F.prime_polynomial.Monic :=
  Polynomial.monic_prod_of_monic _ _ fun w _ => Polynomial.monic_X_sub_C _

theorem prime_polynomial_factor (v : Fin k) : F.prime_polynomial = (Polynomial.X - Polynomial.C (F.node v)) * F.indexed_int_polynomial v := by
  rw [IntegralNodeData.prime_polynomial, IntegralNodeData.indexed_int_polynomial]
  exact (Finset.mul_prod_erase _ (fun w => Polynomial.X - Polynomial.C (F.node w)) (Finset.mem_univ v)).symm

theorem indexed_product_nat_degree_lt (j' : Fin (2 * F.local_pair_relation)) (v' : Fin k) :
    ((Polynomial.X - Polynomial.C (F.node v')) ^ (j' : ℕ) * F.indexed_int_polynomial v' ^ (2 * F.local_pair_relation)).natDegree <
      k * (2 * F.local_pair_relation) := by
  have hPi : (F.indexed_int_polynomial v').natDegree ≤ k - 1 := by
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    rw [Finset.sum_congr rfl fun x _ => Polynomial.natDegree_X_sub_C (F.node x)]
    simp [Finset.card_erase_of_mem]
  have h1 : ((Polynomial.X - Polynomial.C (F.node v')) ^ (j' : ℕ)).natDegree ≤ (j' : ℕ) :=
    Polynomial.natDegree_pow_le.trans (by rw [Polynomial.natDegree_X_sub_C, mul_one])
  have h2 : (F.indexed_int_polynomial v' ^ (2 * F.local_pair_relation)).natDegree ≤ 2 * F.local_pair_relation * (k - 1) :=
    Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left _ hPi)
  have val_151 : 1 ≤ k := by have := F.two_le; omega
  have e0 : ∀ r K : ℕ, 1 ≤ K → r * (K - 1) + r = K * r := by
    intro r K hK
    obtain ⟨K', rfl⟩ := Nat.exists_eq_add_of_le hK
    rw [Nat.add_sub_cancel_left]
    ring
  have e : 2 * F.local_pair_relation * (k - 1) + 2 * F.local_pair_relation = k * (2 * F.local_pair_relation) := e0 _ _ val_151
  have hj : (j' : ℕ) < 2 * F.local_pair_relation := j'.2
  calc _ ≤ (j' : ℕ) + 2 * F.local_pair_relation * (k - 1) := Polynomial.natDegree_mul_le.trans (add_le_add h1 h2)
    _ < k * (2 * F.local_pair_relation) := by rw [← e, add_comm (2 * F.local_pair_relation * (k - 1))]; exact Nat.add_lt_add_right hj _

theorem coordinate_transform_mul_matrix {b m : ℕ} (h : m + b ≤ 2 * F.local_pair_relation) :
    PolynomialMatrixMinors.block_coefficient_matrix_1 F b m * F.lie_coordinate_transform * local_block_matrix F m = integer_block_matrix F b m := by
  ext ⟨j, v⟩ ⟨j', v'⟩
  rw [local_block_matrix, Matrix.mul_diagonal, Matrix.mul_apply]
  simp only [PolynomialMatrixMinors.block_coefficient_matrix_1, IntegralNodeData.lie_coordinate_transform, integer_block_matrix, Matrix.of_apply]
  rw [shifted_quotient_coeff_sum _ _ _ _ (indexed_product_nat_degree_lt F j' v')]
  by_cases hj : m ≤ (j' : ℕ)
  · simp only [hj, if_true, mul_one, and_true]
    have hm : m ≤ 2 * F.local_pair_relation := by omega
    have hP : (Polynomial.X - Polynomial.C (F.node v')) ^ (j' : ℕ) * F.indexed_int_polynomial v' ^ (2 * F.local_pair_relation) =
        F.prime_polynomial ^ m * ((Polynomial.X - Polynomial.C (F.node v')) ^ ((j' : ℕ) - m) *
          F.indexed_int_polynomial v' ^ (2 * F.local_pair_relation - m)) := by
      rw [prime_polynomial_factor F v', mul_pow, ← pow_mul_pow_sub (Polynomial.X - Polynomial.C (F.node v')) hj,
        ← pow_mul_pow_sub (F.indexed_int_polynomial v') hm]
      ring
    rw [hP, Polynomial.mul_divByMonic_cancel_left _ ((prime_polynomial_monic F).pow m), Polynomial.mul_comp,
      Polynomial.pow_comp, Polynomial.pow_comp, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp]
    by_cases wed_100 : v = v'
    · subst wed_100
      rw [if_pos rfl, add_sub_cancel_right, mul_comm]
    · rw [if_neg wed_100]
      have hdvd : (Polynomial.X : ℤ[X]) ∣ (F.indexed_int_polynomial v').comp (Polynomial.X + Polynomial.C (F.node v)) := by
        have hX : (Polynomial.X - Polynomial.C (F.node v)).comp (Polynomial.X + Polynomial.C (F.node v)) =
            (Polynomial.X : ℤ[X]) := by simp
        rw [IntegralNodeData.indexed_int_polynomial, Polynomial.prod_comp]
        have hd : (Polynomial.X - Polynomial.C (F.node v)).comp (Polynomial.X + Polynomial.C (F.node v)) ∣
            ∏ w ∈ Finset.univ.erase v',
              (Polynomial.X - Polynomial.C (F.node w)).comp (Polynomial.X + Polynomial.C (F.node v)) :=
          Finset.dvd_prod_of_mem
            (fun w => (Polynomial.X - Polynomial.C (F.node w)).comp (Polynomial.X + Polynomial.C (F.node v)))
            (Finset.mem_erase.2 ⟨wed_100, Finset.mem_univ v⟩)
        rwa [hX] at hd
      obtain ⟨q, hq⟩ := hdvd
      have h_loc_6251 : (j : ℕ) < 2 * F.local_pair_relation - m := by have := j.2; omega
      rw [hq, mul_pow, show ∀ A B : ℤ[X], A * (Polynomial.X ^ (2 * F.local_pair_relation - m) * B) =
          Polynomial.X ^ (2 * F.local_pair_relation - m) * (A * B) from fun A B => by ring,
        Polynomial.coeff_X_pow_mul', if_neg (by omega)]
  · simp [hj]

end ExtendedRiemannHypothesis_1.AdicLiftingConditions.PrimePolynomialReduction
