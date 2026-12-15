module

public import P.ModelPairSubobject_M62985

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.AdicLiftingConditions.PolynomialMatrix_6

open Ari_102 Ari_102.DenseRationalPlaceSystem Ari_102.weighted_atlas_transform Polynomial

theorem coeff_comp_div_by_monic_sum (P q : ℤ[X]) (j N : ℕ) (g : ℤ[X]) (hg : g.natDegree < N) :
    ∑ n : Fin N, ((Polynomial.X ^ (n : ℕ) /ₘ P).comp q).coeff j * g.coeff n =
      ((g /ₘ P).comp q).coeff j := by
  let L : ℤ[X] →ₗ[ℤ] ℤ :=
    (lcoeff ℤ j).comp ((compRingHom q).toIntAlgHom.toLinearMap.comp (divByMonicHom P))
  have hL : ∀ p, L p = ((p /ₘ P).comp q).coeff j := fun p => rfl
  calc ∑ n : Fin N, ((Polynomial.X ^ (n : ℕ) /ₘ P).comp q).coeff j * g.coeff n
      = ∑ n ∈ Finset.range N, L (g.coeff n • Polynomial.X ^ n) := by
        rw [Fin.sum_univ_eq_sum_range (fun n => ((Polynomial.X ^ n /ₘ P).comp q).coeff j * g.coeff n)]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [map_smul, hL, smul_eq_mul, mul_comm]
    _ = L (∑ n ∈ Finset.range N, g.coeff n • Polynomial.X ^ n) := (map_sum L _ _).symm
    _ = L g := by
        congr 1
        conv_rhs => rw [g.as_sum_range' N hg]
        simp only [← C_mul_X_pow_eq_monomial, smul_eq_C_mul]
    _ = ((g /ₘ P).comp q).coeff j := hL g

theorem coeff_shift_eq_zero_of_pow_dvd {a : ℤ} {s j : ℕ} {p : ℤ[X]}
    (hp : (Polynomial.X - C a) ^ s ∣ p) (hj : j < s) : (p.comp (Polynomial.X + C a)).coeff j = 0 := by
  obtain ⟨h, rfl⟩ := hp
  rw [mul_comp, pow_comp, sub_comp, X_comp, C_comp, add_sub_cancel_right, coeff_X_pow_mul',
    ite_eq_right (by omega)]

variable {A : DenseRationalPlaceSystem} {k : ℕ} (F : IntegralNodeData A k)

theorem monic_auxiliary_int_polynomial : F.prime_polynomial.Monic :=
  monic_prod_of_monic _ _ fun w _ => monic_X_sub_C (F.node w)

theorem node_factor_dvd_prime_polynomial (v : Fin k) : (Polynomial.X - C (F.node v)) ∣ F.prime_polynomial :=
  Finset.dvd_prod_of_mem (fun w => Polynomial.X - C (F.node w)) (Finset.mem_univ v)

theorem nat_degree_auxiliary_polynomial_2 : F.prime_polynomial.natDegree = k := by
  unfold IntegralNodeData.prime_polynomial
  rw [natDegree_prod_of_monic]
  · simp only [natDegree_X_sub_C, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      mul_one]
  · intro w _
    exact monic_X_sub_C _

theorem nat_degree_remainder_lt (m c : ℕ) :
    ((F.prime_polynomial ^ m * Polynomial.X ^ c) %ₘ F.prime_polynomial ^ (2 * F.local_pair_relation)).natDegree < k * (2 * F.local_pair_relation) := by
  have exists_weighted_homogeneous_monic_relation : (F.prime_polynomial ^ (2 * F.local_pair_relation)).natDegree = k * (2 * F.local_pair_relation) := by
    rw [natDegree_pow, nat_degree_auxiliary_polynomial_2]
    ring
  have hpos : 0 < k * (2 * F.local_pair_relation) :=
    Nat.mul_pos (by have := F.two_le; omega) (by have := F.one_le_pair_relation; omega)
  rw [← exists_weighted_homogeneous_monic_relation]
  refine natDegree_modByMonic_lt _ ((monic_auxiliary_int_polynomial F).pow _) fun h => ?_
  rw [h, natDegree_one] at exists_weighted_homogeneous_monic_relation
  omega

theorem pow_mul_mod_by_monic (m c : ℕ) (h : m ≤ 2 * F.local_pair_relation) :
    (F.prime_polynomial ^ m * Polynomial.X ^ c) %ₘ F.prime_polynomial ^ (2 * F.local_pair_relation) =
      F.prime_polynomial ^ m * (Polynomial.X ^ c - F.prime_polynomial ^ (2 * F.local_pair_relation - m) *
        ((F.prime_polynomial ^ m * Polynomial.X ^ c) /ₘ F.prime_polynomial ^ (2 * F.local_pair_relation))) := by
  have hp : F.prime_polynomial ^ (2 * F.local_pair_relation) = F.prime_polynomial ^ m * F.prime_polynomial ^ (2 * F.local_pair_relation - m) := by
    rw [← pow_add]
    congr 1
    omega
  rw [Polynomial.modByMonic_eq_sub_mul_div]
  generalize (F.prime_polynomial ^ m * Polynomial.X ^ c) /ₘ F.prime_polynomial ^ (2 * F.local_pair_relation) = Q
  rw [hp]
  ring

theorem prime_polynomial_quotient_factor (m c : ℕ) (h : m ≤ 2 * F.local_pair_relation) :
    ((F.prime_polynomial ^ m * Polynomial.X ^ c) %ₘ F.prime_polynomial ^ (2 * F.local_pair_relation)) /ₘ F.prime_polynomial ^ m =
      Polynomial.X ^ c - F.prime_polynomial ^ (2 * F.local_pair_relation - m) *
        ((F.prime_polynomial ^ m * Polynomial.X ^ c) /ₘ F.prime_polynomial ^ (2 * F.local_pair_relation)) := by
  rw [pow_mul_mod_by_monic F m c h, mul_divByMonic_cancel_left _ ((monic_auxiliary_int_polynomial F).pow _)]

theorem prime_polynomial_pow_dvd_mod {m c d : ℕ} (hd : d ≤ m) :
    F.prime_polynomial ^ d ∣ (F.prime_polynomial ^ m * Polynomial.X ^ c) %ₘ F.prime_polynomial ^ (2 * F.local_pair_relation) := by
  rcases le_or_gt m (2 * F.local_pair_relation) with h | h
  · rw [pow_mul_mod_by_monic F m c h]
    exact (pow_dvd_pow _ hd).mul_right _
  · rw [(modByMonic_eq_zero_iff_dvd ((monic_auxiliary_int_polynomial F).pow _)).2 ((pow_dvd_pow _ h.le).mul_right _)]
    exact dvd_zero _

end ExtendedRiemannHypothesis_1.AdicLiftingConditions.PolynomialMatrix_6

namespace ExtendedRiemannHypothesis_1.AdicLiftingConditions.PolynomialMatrixMinors

open Ari_102 Ari_102.DenseRationalPlaceSystem Ari_102.weighted_atlas_transform Matrix Polynomial

variable {A : DenseRationalPlaceSystem} {k : ℕ} (F : IntegralNodeData A k)

def block_coefficient_matrix_1 (b m : ℕ) : Matrix (Fin b × Fin k) (Fin (k * (2 * F.local_pair_relation))) ℤ :=
  Matrix.of fun transform_germ_unique n => (((Polynomial.X : ℤ[X]) ^ (n : ℕ) /ₘ F.prime_polynomial ^ m).comp
    (Polynomial.X + Polynomial.C (F.node transform_germ_unique.2))).coeff transform_germ_unique.1

def lift (m e : ℕ) : Matrix (Fin (k * (2 * F.local_pair_relation))) (Fin e) ℤ :=
  Matrix.of fun n c => ((F.prime_polynomial ^ m * (Polynomial.X : ℤ[X]) ^ (c : ℕ)) %ₘ F.prime_polynomial ^ (2 * F.local_pair_relation)).coeff n

theorem polynomial_matrix_mul_lift {b m : ℕ} (h : m + b ≤ 2 * F.local_pair_relation) (e : ℕ) :
    block_coefficient_matrix_1 F b m * lift F m e = F.block_integer_matrix b e := by
  ext transform_germ_unique c
  rw [Matrix.mul_apply]
  simp only [block_coefficient_matrix_1, lift, Matrix.of_apply, IntegralNodeData.block_integer_matrix]
  rw [PolynomialMatrix_6.coeff_comp_div_by_monic_sum _ _ _ _ _ (PolynomialMatrix_6.nat_degree_remainder_lt F m c),
    PolynomialMatrix_6.prime_polynomial_quotient_factor F m c (by omega), sub_comp, coeff_sub, X_pow_comp,
    coeff_X_add_C_pow, PolynomialMatrix_6.coeff_shift_eq_zero_of_pow_dvd (s := b) ?_ transform_germ_unique.1.isLt, sub_zero, mul_comm]
  exact (pow_dvd_pow_of_dvd (PolynomialMatrix_6.node_factor_dvd_prime_polynomial F transform_germ_unique.2) b).trans
    ((pow_dvd_pow _ (by omega)).mul_right _)

theorem polynomial_matrix_mul_lift_eq_zero {b m m' : ℕ} (h : m' + b ≤ m) (e : ℕ) :
    block_coefficient_matrix_1 F b m' * lift F m e = 0 := by
  ext transform_germ_unique c
  rw [Matrix.mul_apply]
  simp only [block_coefficient_matrix_1, lift, Matrix.of_apply, Matrix.zero_apply]
  rw [PolynomialMatrix_6.coeff_comp_div_by_monic_sum _ _ _ _ _ (PolynomialMatrix_6.nat_degree_remainder_lt F m c)]
  obtain ⟨r, hr⟩ := PolynomialMatrix_6.prime_polynomial_pow_dvd_mod F (c := c) h
  rw [hr, pow_add, mul_assoc, mul_divByMonic_cancel_left _ ((PolynomialMatrix_6.monic_auxiliary_int_polynomial F).pow _)]
  exact PolynomialMatrix_6.coeff_shift_eq_zero_of_pow_dvd
    ((pow_dvd_pow_of_dvd (PolynomialMatrix_6.node_factor_dvd_prime_polynomial F transform_germ_unique.2) b).mul_right _) transform_germ_unique.1.isLt

end ExtendedRiemannHypothesis_1.AdicLiftingConditions.PolynomialMatrixMinors
