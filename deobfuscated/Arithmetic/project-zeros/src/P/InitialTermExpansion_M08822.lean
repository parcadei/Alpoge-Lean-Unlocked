module

public import P.ExistsAlgClosedValuationExtension_M10891
public import P.EvApplyEqEvProj_M54162
public import P.OpLeftInverse_M44294
public import P.FrobeniusDescentEqMap_M02088
public import P.FrobeniusDescentSupBound_M26687
public import P.ResidueCongrMul_M65960
public import P.ImageTopEqPower_M85652

@[expose] public section

noncomputable section
open Polynomial
namespace com_125.Field.PrimeIdealModel
open Ari_102
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : Fin_101.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} (B : PrimeIdealModel 𝔽 O M P 𝔓) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

theorem valuation_pow_1 {a : O} (ha : a ≠ 0) : ∀ k : ℕ, B.val (a ^ k) = k * B.val a
  | 0 => by
    have h := B.residue_congr_mul (a := 1) (b := 1) one_ne_zero one_ne_zero
    simp only [mul_one] at h
    simp only [pow_zero, zero_mul]
    omega
  | k + 1 => by
    rw [pow_succ, B.residue_congr_mul (pow_ne_zero k ha) ha, valuation_pow_1 ha k]
    ring

theorem frobenius_descent_zero_matrix (S : B.T.Sub ι) : B.frobenius_descent_of_stable (0 : Matrix κ ι O) S = ⊥ := by
  show B.iso κ _ = ⊥
  rw [int_102.Sub.map_zero_matrix, map_bot]

open Classical in
def coordinate_row {R : Type} [CommRing R] {J : Type} (j : J) : Matrix Unit J R :=
  fun _ i => if i = j then 1 else 0

omit [CharZero 𝔽] [IsDomain O] in
theorem to_field_basis_entry {n : ℕ} (j : Fin n) : toF (𝔽 := 𝔽) (coordinate_row (R := O) j) = coordinate_row j := by
  ext k i
  simp only [toF, Matrix.map_apply, coordinate_row]
  split_ifs <;> simp

omit [CharZero 𝔽] [IsDomain O] in
theorem to_field_identity (n : ℕ) : toF (𝔽 := 𝔽) (weighted_atlas_transform.rectangular_polynomial_matrix (X : O[X]) n n) = weighted_atlas_transform.rectangular_polynomial_matrix (X : 𝔽[X]) n n := by
  ext r i
  simp only [toF, Matrix.map_apply, weighted_atlas_transform.rectangular_polynomial_matrix, ← pow_succ', Polynomial.coeff_X_pow]
  split_ifs <;> simp

theorem initial_term_expansion (a : O) (n : ℕ) : weighted_atlas_transform.binary_monomial_row (a, 1) n =
    ∑ j : Fin n, a ^ (j : ℕ) • (coordinate_row j : Matrix Unit (Fin n) O) := by
  ext k i
  rw [Matrix.sum_apply, Finset.sum_eq_single i]
  · simp [coordinate_row, weighted_atlas_transform.binary_monomial_row]
  · intro b _ hb
    simp [coordinate_row, Ne.symm hb]
  · simp

theorem weighted_coordinate_image_le {a : O} (ha : a ≠ 0) {n : ℕ} {U : ℕ → M.Sub Unit} {N : B.T.Sub Unit}
    (hN : ∀ i : ℕ, B.T.exists_uniform_valuation_bound_of_is_algebraic ((i * B.val a : ℕ) : ℝ) (B.disjoint_average_norm_dist_bounds (U i)) ≤ N) {Y : B.T.Sub (Fin n)}
    (hY : ∀ j : Fin n, B.frobenius_descent_of_stable (coordinate_row j) Y ≤ B.disjoint_average_norm_dist_bounds (U j)) : B.frobenius_descent_of_stable (weighted_atlas_transform.binary_monomial_row (a, 1) n) Y ≤ N := by
  classical
  rw [initial_term_expansion]
  refine Finset.sum_induction _ (fun t => B.frobenius_descent_of_stable t Y ≤ N) ?_ ?_ ?_
  · intro t t' h h'
    exact (B.frobenius_descent_le_sup t t' Y).trans (sup_le h h')
  · rw [frobenius_descent_zero_matrix]
    exact bot_le
  · intro j _
    have hmul : B.frobenius_descent_of_stable (a ^ (j : ℕ) • (coordinate_row j : Matrix Unit (Fin n) O)) Y =
        B.frobenius_descent_of_stable (a ^ (j : ℕ) • (1 : Matrix Unit Unit O)) (B.frobenius_descent_of_stable (coordinate_row j) Y) := by
      rw [B.op_left_inverse, Matrix.smul_mul, Matrix.one_mul]
    rw [hmul]
    calc _ ≤ B.frobenius_descent_of_stable (a ^ (j : ℕ) • (1 : Matrix Unit Unit O)) (B.disjoint_average_norm_dist_bounds (U j)) :=
          (B.matrix_descent_galois_connection _).monotone_l (hY j)
      _ = B.T.exists_uniform_valuation_bound_of_is_algebraic (B.val (a ^ (j : ℕ)) : ℝ) (B.disjoint_average_norm_dist_bounds (U j)) :=
          B.scalar _ (pow_ne_zero _ ha) _ (B.prime_congruence_1 _).1.1
      _ ≤ N := by
          rw [B.valuation_pow_1 ha]
          exact hN j

omit [IsDomain O] in
theorem pow_dvd_monomial_row_shift (a : O) (n : ℕ) (k : Unit) (i : Fin n) :
    a ^ n ∣ (weighted_atlas_transform.binary_monomial_row (a, 1) n * (a • (1 : Matrix (Fin n) (Fin n) O) - weighted_atlas_transform.rectangular_polynomial_matrix (X : O[X]) n n)) k i -
      (0 : Matrix Unit (Fin n) O) k i := by
  have hs : (weighted_atlas_transform.binary_monomial_row (a, 1) n * weighted_atlas_transform.rectangular_polynomial_matrix (X : O[X]) n n) k i =
      ∑ r : Fin n, if (r : ℕ) = i + 1 then a ^ (r : ℕ) else 0 := by
    simp only [Matrix.mul_apply, weighted_atlas_transform.binary_monomial_row, weighted_atlas_transform.rectangular_polynomial_matrix, ← pow_succ', Polynomial.coeff_X_pow]
    refine Finset.sum_congr rfl fun r _ => ?_
    split_ifs <;> simp
  rw [Matrix.mul_sub, Matrix.sub_apply, hs, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_apply]
  simp only [weighted_atlas_transform.binary_monomial_row, one_pow, mul_one, smul_eq_mul, Matrix.zero_apply, sub_zero]
  by_cases h : (i : ℕ) + 1 < n
  · rw [Finset.sum_eq_single (⟨(i : ℕ) + 1, h⟩ : Fin n)
      (fun b _ hb => by
        split_ifs with h'
        · exact absurd (Fin.ext h') hb
        · rfl) (fun h' => absurd (Finset.mem_univ _) h')]
    simp only [ite_true, pow_succ]
    rw [mul_comm, sub_self]
    exact dvd_zero _
  · rw [Finset.sum_eq_zero fun r _ => by
      split_ifs with h'
      · omega
      · rfl]
    have hn : a ^ n = a * a ^ (i : ℕ) := (congrArg (fun m => a ^ m) (by omega : n = (i : ℕ) + 1)).trans (pow_succ' a _)
    rw [sub_zero, hn]

theorem weighted_shift_image_le {a : O} (ha : a ≠ 0) {n : ℕ} {U : ℕ → M.Sub Unit} (top : U n = ⊤)
    {N : B.T.Sub Unit} (hN : ∀ i : ℕ, B.T.exists_uniform_valuation_bound_of_is_algebraic ((i * B.val a : ℕ) : ℝ) (B.disjoint_average_norm_dist_bounds (U i)) ≤ N)
    {H : M.Sub (Fin n)} (h_loc_20222 : H.map (weighted_atlas_transform.rectangular_polynomial_matrix (X : 𝔽[X]) n n) ≤ H) (i : ℕ) :
    B.T.exists_uniform_valuation_bound_of_is_algebraic (B.val a : ℝ) (B.disjoint_average_norm_dist_bounds (H ⊓ weighted_atlas_transform.deriv_eq_sum_of_weighted_sum fun j : Fin n => U (j + (i + 1)))) ≤
      B.disjoint_average_norm_dist_bounds (H ⊓ weighted_atlas_transform.deriv_eq_sum_of_weighted_sum fun j : Fin n => U (j + i)) ⊔ B.eventually_distance_bound_of_rationality (weighted_atlas_transform.binary_monomial_row (a, 1) n) N := by
  classical
  have hS := (B.prime_congruence_1 (H ⊓ weighted_atlas_transform.deriv_eq_sum_of_weighted_sum fun j : Fin n => U (j + (i + 1)))).1
  have aev_102 : B.frobenius_descent_of_stable (a • (1 : Matrix (Fin n) (Fin n) O)) (B.disjoint_average_norm_dist_bounds (H ⊓ weighted_atlas_transform.deriv_eq_sum_of_weighted_sum fun j : Fin n => U (j + (i + 1))))
      = B.T.exists_uniform_valuation_bound_of_is_algebraic (B.val a : ℝ) (B.disjoint_average_norm_dist_bounds (H ⊓ weighted_atlas_transform.deriv_eq_sum_of_weighted_sum fun j : Fin n => U (j + (i + 1)))) := B.scalar a ha _ hS.1
  rw [← aev_102]
  have hsplit : a • (1 : Matrix (Fin n) (Fin n) O) = weighted_atlas_transform.rectangular_polynomial_matrix (X : O[X]) n n +
      (a • (1 : Matrix (Fin n) (Fin n) O) - weighted_atlas_transform.rectangular_polynomial_matrix (X : O[X]) n n) := by abel
  rw [hsplit]
  refine (B.frobenius_descent_le_sup _ _ _).trans (sup_le_sup ?_ ?_)
  · refine le_trans (B.local_subspace_map _ _) (B.disjoint_average_norm_dist_bounds.monotone ?_)
    rw [to_field_identity]
    refine le_inf ((int_102.Sub.map_monomial_1 _ inf_le_left).trans h_loc_20222) ?_
    exact (int_102.Sub.map_monomial_1 _ inf_le_right).trans (PolynomialMatrixMethods.coefficient_matrix_le_shifted_sum U n i)
  · refine (B.matrix_descent_galois_connection (weighted_atlas_transform.binary_monomial_row (a, 1) n)).le_u ?_
    rw [B.op_left_inverse]
    refine (B.frobenius_descent_sup_bound (pow_ne_zero n ha) (pow_dvd_monomial_row_shift a n) hS.1 hS.2.1).trans ?_
    rw [frobenius_descent_zero_matrix, bot_sup_eq, B.valuation_pow_1 ha, ← B.image_top_eq_power, ← top]
    exact hN n

theorem monotone_submodule_family_bound {a : O} (ha : a ≠ 0) {n : ℕ} {U : ℕ → M.Sub Unit} (mono : Monotone U) (top : U n = ⊤)
    {N : B.T.Sub Unit} (hN : ∀ i : ℕ, B.T.exists_uniform_valuation_bound_of_is_algebraic ((i * B.val a : ℕ) : ℝ) (B.disjoint_average_norm_dist_bounds (U i)) ≤ N)
    {H : M.Sub (Fin n)} (h_loc_20222 : H.map (weighted_atlas_transform.rectangular_polynomial_matrix (X : 𝔽[X]) n n) ≤ H) :
    B.T.rel (B.frobenius_descent_of_stable (weighted_atlas_transform.binary_monomial_row (a, 1) n) (B.disjoint_average_norm_dist_bounds H)) N +
      ENNReal.ofReal (B.val a * Fin_101.eta_100 (H ⊓ weighted_atlas_transform.deriv_eq_sum_of_weighted_sum fun j : Fin n => U j)) ≤
      ENNReal.ofReal (B.val a * Fin_101.eta_100 H) := by
  classical
  obtain ⟨F, hF⟩ : ∃ F : ℕ → M.Sub (Fin n), ∀ i, F i = H ⊓ weighted_atlas_transform.deriv_eq_sum_of_weighted_sum fun j : Fin n => U (j + i) :=
    ⟨_, fun _ => rfl⟩
  have pure : ∀ i, B.T.PrincipalPartBasis (B.disjoint_average_norm_dist_bounds (F i)) := fun i => (B.prime_congruence_1 _).1
  have mono' : ∀ i, B.disjoint_average_norm_dist_bounds (F i) ≤ B.disjoint_average_norm_dist_bounds (F (i + 1)) := fun i => by
    rw [hF, hF]
    exact B.disjoint_average_norm_dist_bounds.monotone (inf_le_inf_left _ (weighted_atlas_transform.submodule_family_sum_mono fun j => mono (by omega)))
  have h₀ : B.disjoint_average_norm_dist_bounds (F 0) ≤ B.eventually_distance_bound_of_rationality (weighted_atlas_transform.binary_monomial_row (a, 1) n) N := by
    refine (B.matrix_descent_galois_connection _).le_u (B.weighted_coordinate_image_le ha hN fun j => (B.matrix_descent_galois_connection _).l_le ?_)
    have hle : F 0 ≤ ⊤ ⊓ (U j).exi_108 (toF (coordinate_row (R := O) j)) := by
      rw [to_field_basis_entry, top_inf_eq, hF]
      refine inf_le_right.trans ?_
      simp only [weighted_atlas_transform.deriv_eq_sum_of_weighted_sum, add_zero]
      exact iInf_le (fun j' : Fin n => (U j').exi_108 (coordinate_row (R := 𝔽) j')) j
    exact (B.disjoint_average_norm_dist_bounds.monotone hle).trans ((B.local_lattice_map_eq_inf _ _ _).le.trans inf_le_right)
  have step : ∀ i, B.T.exists_uniform_valuation_bound_of_is_algebraic (B.val a : ℝ) (B.disjoint_average_norm_dist_bounds (F (i + 1))) ≤ B.disjoint_average_norm_dist_bounds (F i) ⊔ B.eventually_distance_bound_of_rationality (weighted_atlas_transform.binary_monomial_row (a, 1) n) N :=
    fun i => by
      rw [hF, hF]
      exact B.weighted_shift_image_le ha top hN h_loc_20222 i
  have hc := PolynomialMatrixMethods.relative_measure_chain_bound pure mono' h₀ (Nat.cast_nonneg _) step n
  have hFn : F n = H := by
    rw [hF]
    have hU : (fun j : Fin n => U (j + n)) = fun _ => ⊤ :=
      funext fun j => top_le_iff.mp (by rw [← top]; exact mono (by omega))
    rw [hU, weighted_atlas_transform.product_top_eq_top, inf_top_eq]
  have hF0 : F 0 = H ⊓ weighted_atlas_transform.deriv_eq_sum_of_weighted_sum fun j : Fin n => U j := by simp [hF]
  rw [hFn, hF0, (B.prime_congruence_1 _).2, (B.prime_congruence_1 _).2] at hc
  have e : B.T.rel (B.frobenius_descent_of_stable (weighted_atlas_transform.binary_monomial_row (a, 1) n) (B.disjoint_average_norm_dist_bounds H)) N =
      B.T.rel (B.disjoint_average_norm_dist_bounds H) (B.eventually_distance_bound_of_rationality (weighted_atlas_transform.binary_monomial_row (a, 1) n) N) := by
    rw [← B.relative_join_transport]
    exact (RelativeSubmoduleMeasure.rel_sup_right_1 _ _ _).symm
  rw [e]
  exact hc

end com_125.Field.PrimeIdealModel
