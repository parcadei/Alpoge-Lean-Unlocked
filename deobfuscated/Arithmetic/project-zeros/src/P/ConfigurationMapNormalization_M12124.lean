module
public import P.PolynomialTransformDegreeBound_M51897
public import P.ExistsFiniteFiberOffExceptionalSet_M96835

@[expose] public section

open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.ring_lift_compatible.PolynomialIndexBounds
open Ari_102 Ari_102.weighted_atlas_transform Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.ring_lift_compatible

section Poly
variable {K : Type} [Field K]

private def shifted_power_coeff_matrix (w : K[X]) (e R N : ℕ) : Matrix (Fin N) (Fin (2 * R) × Fin e) K :=
  fun k p => (X ^ (p.2 : ℕ) * w ^ (p.1 : ℕ)).coeff k

private theorem witt_pow_coeff_zero_of_lt {w : K[X]} {e : ℕ} (hw : X ^ e ∣ w) (r j k : ℕ) (hk : k < e * j + r) :
    (X ^ r * w ^ j).coeff k = 0 := by
  have h : X ^ (e * j + r) ∣ X ^ r * w ^ j := by
    rw [pow_add, pow_mul, mul_comm]
    exact mul_dvd_mul_left _ (pow_dvd_pow_of_dvd hw j)
  exact (Polynomial.X_pow_dvd_iff.mp h) k hk

private theorem coeff_shifted_power (w₀ : K[X]) (e r j : ℕ) :
    (X ^ r * (X ^ e * w₀) ^ j).coeff (e * j + r) = w₀.coeff 0 ^ j := by
  have : X ^ r * (X ^ e * w₀) ^ j = w₀ ^ j * X ^ (e * j + r) := by ring
  have h := Polynomial.coeff_mul_X_pow (w₀ ^ j) (e * j + r) 0
  rw [zero_add] at h
  rw [this, h, Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_pow]

private theorem sum_coeff_mul_eq_coeff_mul (u p : K[X]) {d : ℕ} (hp : p.natDegree < d) (l : ℕ) :
    ∑ m : Fin d, (u * X ^ (m : ℕ)).coeff l * p.coeff m = (u * p).coeff l := by
  conv_rhs => rw [p.as_sum_range' d hp, Finset.mul_sum, Polynomial.finsetSum_coeff]
  rw [Finset.sum_range]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← Polynomial.C_mul_X_pow_eq_monomial, mul_left_comm, Polynomial.coeff_C_mul, mul_comm]

private theorem x_pow_dvd_sub_products {F G h_arg_706 : K[X]} {N : ℕ} (hinv : X ^ N ∣ h_arg_706 * F - 1) (r n i : ℕ) (hi : i < n) :
    X ^ N ∣ X ^ r * h_arg_706 ^ (n - 1) * (G ^ i * F ^ (n - 1 - i)) - X ^ r * (G * h_arg_706) ^ i := by
  obtain ⟨m, hm, hn⟩ : ∃ m, n - 1 - i = m ∧ n - 1 = i + m := ⟨n - 1 - i, rfl, by omega⟩
  have : X ^ r * h_arg_706 ^ (n - 1) * (G ^ i * F ^ (n - 1 - i)) - X ^ r * (G * h_arg_706) ^ i =
      X ^ r * G ^ i * h_arg_706 ^ i * ((h_arg_706 * F) ^ m - 1 ^ m) := by
    rw [hm, hn]; ring
  rw [this]
  exact Dvd.dvd.mul_left (hinv.trans (sub_dvd_pow_sub_pow _ _ _)) _

end Poly

section Inv
variable {K : Type} [Field K]

private def double_block_equiv_2 (e R : ℕ) : Fin (2 * R) × Fin e ≃ Fin (2 * (e * R)) :=
  finProdFinEquiv.trans (finCongr (by ring))

private theorem flatten_index_val (e R : ℕ) (p : Fin (2 * R) × Fin e) :
    ((double_block_equiv_2 e R p : Fin (2 * (e * R))) : ℕ) = e * p.1 + p.2 := by
  simp [double_block_equiv_2, finProdFinEquiv]
  ring

private theorem lie_realization_matrix (w₀ : K[X]) (hw₀ : w₀.coeff 0 ≠ 0) (e R : ℕ) :
    ∃ Ψ : Matrix (Fin (2 * R) × Fin e) (Fin (2 * (e * R))) K,
      Ψ * shifted_power_coeff_matrix (X ^ e * w₀) e R (2 * (e * R)) = 1 := by
  classical
  set σ := double_block_equiv_2 e R
  set Φ' : Matrix (Fin (2 * (e * R))) (Fin (2 * (e * R))) K :=
    (shifted_power_coeff_matrix (X ^ e * w₀) e R (2 * (e * R))).submatrix id σ.symm with h_analytic_55
  have h_loc_16003 : Φ'.IsLowerTriangular := by
    intro i k hik
    have hik' : (i : ℕ) < e * (σ.symm k).1 + (σ.symm k).2 := by
      have := flatten_index_val e R (σ.symm k)
      rw [Equiv.apply_symm_apply] at this
      rw [← this]; exact hik
    exact witt_pow_coeff_zero_of_lt (dvd_mul_right _ _) _ _ _ hik'
  have dif_105 : IsUnit Φ'.det := by
    rw [Matrix.det_of_isLowerTriangular _ h_loc_16003, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
    intro i _
    have hi := flatten_index_val e R (σ.symm i)
    rw [Equiv.apply_symm_apply] at hi
    show (X ^ ((σ.symm i).2 : ℕ) * (X ^ e * w₀) ^ ((σ.symm i).1 : ℕ)).coeff i ≠ 0
    rw [hi, coeff_shifted_power]
    exact pow_ne_zero _ hw₀
  refine ⟨Φ'⁻¹.submatrix σ (Equiv.refl _), ?_⟩
  have hΦ : shifted_power_coeff_matrix (X ^ e * w₀) e R (2 * (e * R)) = Φ'.submatrix (Equiv.refl _) σ := by
    ext k p; simp [h_analytic_55]
  rw [hΦ, Matrix.submatrix_mul_equiv, Matrix.nonsing_inv_mul _ dif_105, Matrix.submatrix_one_equiv]

end Inv

section Lattice
variable {K : Type} [Field K] {M : Fin_101.{0} K}

private theorem le_coordinate_product_iff {J : Type} [Fintype J] (A : J → M.Sub Unit) (B : M.Sub J) :
    B ≤ deriv_eq_sum_of_weighted_sum A ↔ ∀ j, ∀ y ∈ B.1, (fun _ : Unit => y j) ∈ (A j).1 := by
  unfold deriv_eq_sum_of_weighted_sum
  rw [le_iInf_iff]
  refine forall_congr' fun j => ?_
  constructor
  · intro h y hy
    have := int_102.Sub.mem_matrix_preimage_iff.mp (int_102.Sub.le_iff_pointwise.mp h hy)
    convert this using 1
    funext u
    erw [binary_map_apply_eq_sum]
    simp only [ite_smul, one_smul, zero_smul]
    rw [Fintype.sum_eq_single j (fun x hx => by simp [hx])]
    simp
  · intro h
    refine int_102.Sub.le_iff_pointwise.mpr fun y hy => int_102.Sub.mem_matrix_preimage_iff.mpr ?_
    convert h y hy using 1
    funext u
    erw [binary_map_apply_eq_sum]
    simp only [ite_smul, one_smul, zero_smul]
    rw [Fintype.sum_eq_single j (fun x hx => by simp [hx])]
    simp

private theorem step_le_of_index_bounds {w : K[X]} {e R : ℕ} (hw : X ^ e ∣ w) (v : Fin e → M.F) (u : M.F)
    (hvu : ∀ j : ℕ, j < 2 * R → ∀ r : Fin e, ∀ k : ℕ, k < 2 * (e * R) → e * j + (r : ℕ) ≤ k →
      (v r).step ((R : ℝ) - (j : ℝ)) ≤ u.step (((e * R : ℕ) : ℝ) - (k : ℝ)))
    (A : Fin e → M.Sub (Fin (2 * R))) (hA : ∀ r, A r ≤ exists_common_integral_basis (v r) R) :
    (int_102.Sub.wei_100 A).map (shifted_power_coeff_matrix w e R (2 * (e * R))) ≤ exists_common_integral_basis u (e * R) := by
  unfold exists_common_integral_basis
  rw [le_coordinate_product_iff]
  intro k y hy
  obtain ⟨x, hx, rfl⟩ := int_102.Sub.variable_pow_eq_sum_iff_map.mp hy
  have hxs : ∀ p : Fin (2 * R) × Fin e, (fun _ : Unit => x p) ∈ ((v p.2).step ((R : ℝ) - ((p.1 : ℕ) : ℝ))).1 := by
    intro p
    have h1 := int_102.Sub.mem_weighted_product_iff.mp hx p.2
    have h2 := (le_coordinate_product_iff _ _).mp (hA p.2) p.1 _ h1
    simpa using h2
  have : (fun _ : Unit => arithmeticAction_1 M.W (shifted_power_coeff_matrix w e R (2 * (e * R))) x k) =
      ∑ p, shifted_power_coeff_matrix w e R (2 * (e * R)) k p • (fun _ : Unit => x p) := by
    funext t
    rw [binary_map_apply_eq_sum, Finset.sum_apply]
    rfl
  rw [this]
  refine Submodule.sum_mem _ fun p _ => ?_
  by_cases hp : (k : ℕ) < e * p.1 + p.2
  · have : shifted_power_coeff_matrix w e R (2 * (e * R)) k p = 0 := witt_pow_coeff_zero_of_lt hw _ _ _ hp
    rw [this, zero_smul]
    exact Submodule.zero_mem _
  · refine Submodule.smul_mem _ _ ?_
    exact int_102.Sub.le_iff_pointwise.mp (hvu p.1 p.1.2 p.2 k k.2 (not_lt.mp hp)) (hxs p)

end Lattice

section NormalizedMomentBounds
variable {K : Type} [Field K] {M : Fin_101.{0} K}

private theorem projective_point_matrix_zero : projective_point_matrix ((0 : K) : OnePoint K) = 1 := by
  simp [projective_point_matrix, Matrix.one_fin_two]

private theorem symmetric_power_matrix_one (n : ℕ) : symmetric_power_matrix (1 : Matrix (Fin 2) (Fin 2) K) n = 1 := by
  ext i j
  simp [symmetric_power_matrix, matrix_row_polynomial, Matrix.one_apply, Polynomial.coeff_X_pow, Fin.val_inj]

private theorem coefficient_matrix_one_diag (n : ℕ) : rectangular_polynomial_matrix (1 : K[X]) n n = 1 := by
  ext i j
  simp [rectangular_polynomial_matrix, Matrix.one_apply, Polynomial.coeff_X_pow, Fin.val_inj]

private theorem le_transform_siegel_family (a : Inv_100 M) (n : ℕ) : a n ≤ a.transform_siegel_family n := by
  unfold Inv_100.transform_siegel_family
  refine le_trans ?_ (le_iSup_of_le 0 (le_iSup_of_le (fun i => i.elim0) (le_iSup_of_le (fun i => i.elim0) le_rfl)))
  simp [coefficient_matrix_one_diag]

private def polynomial_shift_matrix (w : K[X]) (e R : ℕ) (r : Fin e) : Matrix (Fin (2 * (e * R))) (Fin (2 * R)) K :=
  fun k j => (X ^ (r : ℕ) * w ^ (j : ℕ)).coeff k

private theorem mul_trunc_apply_eq_coeff (w : K[X]) {e R : ℕ} (hw : X ^ e ∣ w) (r : Fin e) (n : ℕ)
    (k : Fin (2 * (e * R))) (i : Fin n) :
    (polynomial_shift_matrix w e R r * trunc K (2 * R) n) k i =
      (X ^ (r : ℕ) * w ^ (i : ℕ)).coeff k := by
  rw [Matrix.mul_apply]
  by_cases hi : (i : ℕ) < 2 * R
  · rw [Fintype.sum_eq_single ⟨i, hi⟩ (fun j hj => by
      have : (j : ℕ) ≠ i := fun h => hj (Fin.ext h)
      simp [trunc, this])]
    simp [trunc, polynomial_shift_matrix]
  · rw [Fintype.sum_eq_zero _ (fun j => by
      have : (j : ℕ) ≠ i := by omega
      simp [trunc, this])]
    refine (witt_pow_coeff_zero_of_lt hw _ _ _ ?_).symm
    have := k.2
    nlinarith

end NormalizedMomentBounds

section h_arg_12932
variable {K : Type} [Field K] {M : Fin_101.{0} K}

private theorem coefficient_matrix_product {F G h_arg_706 : K[X]} {N : ℕ} (hinv : X ^ N ∣ h_arg_706 * F - 1) (r n : ℕ)
    (k : Fin N) (i : Fin n) :
    (trunc K N ((X ^ r * h_arg_706 ^ (n - 1)).natDegree + (polynomial_pair_index F G * (n - 1) + 1)) *
      (rectangular_polynomial_matrix (X ^ r * h_arg_706 ^ (n - 1)) (polynomial_pair_index F G * (n - 1) + 1)
        ((X ^ r * h_arg_706 ^ (n - 1)).natDegree + (polynomial_pair_index F G * (n - 1) + 1)) * polynomial_pair_matrix_1 F G (polynomial_pair_index F G) n)) k i =
      (X ^ r * (G * h_arg_706) ^ (i : ℕ)).coeff k := by
  set u := X ^ r * h_arg_706 ^ (n - 1) with hu
  set d := polynomial_pair_index F G * (n - 1) + 1 with hd
  set p := G ^ (i : ℕ) * F ^ (n - 1 - (i : ℕ)) with hp
  have hpd : p.natDegree < d := by
    have hG : G.natDegree ≤ polynomial_pair_index F G := le_max_right _ _
    have hF : F.natDegree ≤ polynomial_pair_index F G := le_max_left _ _
    have hi : (i : ℕ) + (n - 1 - i) = n - 1 := by omega
    calc p.natDegree ≤ (i : ℕ) * G.natDegree + (n - 1 - i) * F.natDegree :=
          Polynomial.natDegree_mul_le.trans (add_le_add Polynomial.natDegree_pow_le Polynomial.natDegree_pow_le)
      _ ≤ (i : ℕ) * polynomial_pair_index F G + (n - 1 - i) * polynomial_pair_index F G :=
          add_le_add (Nat.mul_le_mul_left _ hG) (Nat.mul_le_mul_left _ hF)
      _ = polynomial_pair_index F G * (n - 1) := by rw [← add_mul, hi, mul_comm]
      _ < d := Nat.lt_succ_self _
  have hcong : (u * p).coeff k = (X ^ r * (G * h_arg_706) ^ (i : ℕ)).coeff k := by
    have h := Polynomial.X_pow_dvd_iff.mp (x_pow_dvd_sub_products (G := G) hinv r n i i.2) k k.2
    rw [Polynomial.coeff_sub, sub_eq_zero] at h
    exact h
  rw [← hcong, Matrix.mul_apply]
  by_cases hk : (k : ℕ) < u.natDegree + d
  · rw [Fintype.sum_eq_single ⟨k, hk⟩ (fun l hl => by
      have : (k : ℕ) ≠ l := fun h => hl (Fin.ext h.symm)
      simp [trunc, this])]
    simp only [trunc, ite_true, one_mul, Matrix.mul_apply]
    rw [← sum_coeff_mul_eq_coeff_mul u p hpd]
    rfl
  · rw [Fintype.sum_eq_zero _ (fun l => by
      have : (k : ℕ) ≠ l := by omega
      simp [trunc, this])]
    refine (Polynomial.coeff_eq_zero_of_natDegree_lt ?_).symm
    calc (u * p).natDegree ≤ u.natDegree + p.natDegree := Polynomial.natDegree_mul_le
      _ < u.natDegree + d := by omega
      _ ≤ k := not_lt.mp hk

end h_arg_12932

section h_arg_9766
variable {K : Type} [Field K] {M : Fin_101.{0} K}

private theorem residue_image_at_zero (𝔟 : SaturatedSiegelFamilyData M) {F G h_arg_706 : K[X]} {e R : ℕ} (hw : X ^ e ∣ G * h_arg_706)
    (hinv : X ^ (2 * (e * R)) ∣ h_arg_706 * F - 1) (r : Fin e) :
    (𝔟.exists_glued_residue_data (projective_point_matrix ((0 : K) : OnePoint K)) (2 * R)).map (polynomial_shift_matrix (G * h_arg_706) e R r) ≤
      (transform_model_data F G (polynomial_pair_index F G) 𝔟).exists_glued_residue_data (projective_point_matrix ((0 : K) : OnePoint K)) (2 * (e * R)) := by
  simp only [SaturatedSiegelFamilyData.exists_glued_residue_data, projective_point_matrix_zero, symmetric_power_matrix_one, int_102.Sub.comap_valuation_eq_one_iff_3]
  rw [Fin_101.map_isup]
  refine iSup_le fun n => ?_
  rw [int_102.Sub.ring_map_comp_compatible]
  set u := X ^ (r : ℕ) * h_arg_706 ^ (n - 1) with hu
  set d := polynomial_pair_index F G * (n - 1) + 1 with hd
  refine le_trans ?_ (le_iSup _ (u.natDegree + d))
  have h1 : ((𝔟.b n).map (polynomial_pair_matrix_1 F G (polynomial_pair_index F G) n)).map (rectangular_polynomial_matrix u d (u.natDegree + d)) ≤
      (transform_model_data F G (polynomial_pair_index F G) 𝔟).b (u.natDegree + d) := by
    refine le_trans ?_ (le_transform_siegel_family (transform_siegel_family_1 F G (polynomial_pair_index F G) 𝔟.b) _)
    unfold transform_siegel_family_1
    exact le_iSup_of_le n (le_iSup_of_le u (le_iSup_of_le le_rfl le_rfl))
  refine le_trans ?_ (int_102.Sub.map_monomial_1 _ h1)
  rw [int_102.Sub.ring_map_comp_compatible, int_102.Sub.ring_map_comp_compatible]
  rw [Matrix.mul_assoc]
  refine le_of_eq (congrArg (fun t => int_102.Sub.map t (𝔟.b n)) ?_)
  ext k i
  rw [mul_trunc_apply_eq_coeff _ hw]
  exact (coefficient_matrix_product (G := G) hinv (r : ℕ) n k i).symm

end h_arg_9766

section Main
variable {K : Type} [Field K] {M : Fin_101.{0} K}

private theorem block_map_le_sup (w : K[X]) {e R : ℕ} (A : Fin e → M.Sub (Fin (2 * R))) :
    (int_102.Sub.wei_100 A).map (shifted_power_coeff_matrix w e R (2 * (e * R))) ≤
      Finset.univ.sup fun r => (A r).map (polynomial_shift_matrix w e R r) := by
  refine int_102.Sub.le_iff_pointwise.mpr fun y hy => ?_
  obtain ⟨x, hx, rfl⟩ := int_102.Sub.variable_pow_eq_sum_iff_map.mp hy
  have hsum : arithmeticAction_1 M.W (shifted_power_coeff_matrix w e R (2 * (e * R))) x =
      ∑ r, arithmeticAction_1 M.W (polynomial_shift_matrix w e R r) (fun j => x (j, r)) := by
    funext k
    rw [binary_map_apply_eq_sum, Finset.sum_apply]
    simp only [binary_map_apply_eq_sum]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    rfl
  rw [hsum]
  refine Submodule.sum_mem _ fun r _ => ?_
  have hle : (A r).map (polynomial_shift_matrix w e R r) ≤ Finset.univ.sup fun r => (A r).map (polynomial_shift_matrix w e R r) :=
    Finset.le_sup (f := fun r => (A r).map (polynomial_shift_matrix w e R r)) (Finset.mem_univ r)
  exact int_102.Sub.le_iff_pointwise.mp hle (int_102.Sub.variable_pow_eq_sum_iff_map.mpr ⟨_, int_102.Sub.mem_weighted_product_iff.mp hx r, rfl⟩)

private theorem configuration_map_normalization {F G : K[X]} {e : ℕ}
    (hψ : rational_map_apply F G ((0 : K) : OnePoint K) = ((0 : K) : OnePoint K))
    (he : finite_place_order ((0 : K) : OnePoint K) (polynomial_pair_index F G) (projective_polynomial_combination (rational_map_apply F G ((0 : K) : OnePoint K)) F G) = e)
    (he0 : e ≠ 0) :
    F.coeff 0 ≠ 0 ∧ ∃ G' : K[X], G = X ^ e * G' ∧ G'.coeff 0 ≠ 0 := by
  have hF : F.eval 0 ≠ 0 := by
    intro h
    simp [rational_map_apply, tangent_minor_cross_identity, h] at hψ
  rw [hψ] at he
  simp [finite_place_order, projective_polynomial_combination] at he
  refine ⟨by rwa [Polynomial.coeff_zero_eq_eval_zero], ?_⟩
  have hG : G ≠ 0 := by
    rintro rfl
    simp at he
    exact he0 he.symm
  obtain ⟨q, hq, hnd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd G hG 0
  simp only [map_zero, sub_zero, he] at hq hnd
  exact ⟨q, hq, fun h => hnd (Polynomial.X_dvd_iff.mpr h)⟩

private theorem exists_integral_left_inverse {F : K[X]} (hF : F.coeff 0 ≠ 0) (N : ℕ) : ∃ h_arg_706 : K[X], X ^ N ∣ h_arg_706 * F - 1 := by
  have h : IsCoprime (X : K[X]) F :=
    (Polynomial.irreducible_X).coprime_iff_not_dvd.mpr fun h => hF (Polynomial.X_dvd_iff.mp h)
  obtain ⟨a, b, hab⟩ := h.pow_left (m := N)
  exact ⟨b, -a, by linear_combination hab⟩

end Main

variable {K : Type} [Field K] [Infinite K] {M : Fin_101.{0} K} {F G : K[X]} {𝔟 : SaturatedSiegelFamilyData M}

theorem projective_combination_at_zero_1 (hFG : IsCoprime F G) (hδ : 1 ≤ polynomial_pair_index F G) (hψ : rational_map_apply F G ((0 : K) : OnePoint K) = ((0 : K) : OnePoint K))
    {e : ℕ} (he : finite_place_order ((0 : K) : OnePoint K) (polynomial_pair_index F G) (projective_polynomial_combination (rational_map_apply F G ((0 : K) : OnePoint K)) F G) = e) (R : ℕ) (v : Fin e → M.F) (u : M.F)
    (hvu : ∀ j : ℕ, j < 2 * R → ∀ r : Fin e, ∀ k : ℕ, k < 2 * (e * R) → e * j + (r : ℕ) ≤ k →
      (v r).step ((R : ℝ) - (j : ℝ)) ≤ u.step (((e * R : ℕ) : ℝ) - (k : ℝ))) :
    ∑ r : Fin e, Fin_101.eta_100 (M := M) (𝔟.exists_glued_residue_data (projective_point_matrix ((0 : K) : OnePoint K)) (2 * R) ⊓ exists_common_integral_basis (v r) R) ≤
      Fin_101.eta_100 (M := M) ((transform_model_data F G (polynomial_pair_index F G) 𝔟).exists_glued_residue_data (projective_point_matrix ((0 : K) : OnePoint K)) (2 * (e * R)) ⊓ exists_common_integral_basis u (e * R)) := by
  rcases Nat.eq_zero_or_pos e with rfl | he0
  · simp only [Finset.univ_eq_empty, Finset.sum_empty]
    exact ENNReal.toReal_nonneg
  obtain ⟨hF, G', hG', h_ne_zero_454⟩ := configuration_map_normalization hψ he he0.ne'
  obtain ⟨h_arg_706, hinv⟩ := exists_integral_left_inverse hF (2 * (e * R) + 1)
  have hinv' : X ^ (2 * (e * R)) ∣ h_arg_706 * F - 1 := (pow_dvd_pow X (Nat.le_succ _)).trans hinv
  have h_ne_zero_537 : h_arg_706.coeff 0 ≠ 0 := by
    have h := Polynomial.X_pow_dvd_iff.mp hinv 0 (Nat.succ_pos _)
    rw [Polynomial.coeff_sub, Polynomial.mul_coeff_zero, Polynomial.coeff_one_zero, sub_eq_zero] at h
    exact left_ne_zero_of_mul_eq_one h
  set w₀ := G' * h_arg_706 with h_arg_10341
  have hw : G * h_arg_706 = X ^ e * w₀ := by rw [hG', h_arg_10341]; ring
  have hw₀ : w₀.coeff 0 ≠ 0 := by
    rw [h_arg_10341, Polynomial.mul_coeff_zero]
    exact mul_ne_zero h_ne_zero_454 h_ne_zero_537
  obtain ⟨Ψ, hΨ⟩ := lie_realization_matrix w₀ hw₀ e R
  set A : Fin e → M.Sub (Fin (2 * R)) := fun r => 𝔟.exists_glued_residue_data (projective_point_matrix ((0 : K) : OnePoint K)) (2 * R) ⊓ exists_common_integral_basis (v r) R
    with hA
  set Φ := shifted_power_coeff_matrix (X ^ e * w₀) e R (2 * (e * R)) with hΦ
  have h_loc_3002 : (int_102.Sub.wei_100 A).map Φ ≤ exists_common_integral_basis u (e * R) :=
    step_le_of_index_bounds (dvd_mul_right _ _) v u hvu A fun r => inf_le_right
  have h_loc_14253 : (int_102.Sub.wei_100 A).map Φ ≤
      (transform_model_data F G (polynomial_pair_index F G) 𝔟).exists_glued_residue_data (projective_point_matrix ((0 : K) : OnePoint K)) (2 * (e * R)) := by
    refine (block_map_le_sup _ A).trans (Finset.sup_le fun r _ => ?_)
    refine (int_102.Sub.map_monomial_1 _ inf_le_left).trans ?_
    have := residue_image_at_zero 𝔟 (h_arg_706 := h_arg_706) (by rw [hw]; exact dvd_mul_right _ _) hinv' r
    rwa [hw] at this
  calc ∑ r, Fin_101.eta_100 (M := M) (A r) = Fin_101.eta_100 (int_102.Sub.wei_100 A : M.Sub (Fin (2 * R) × Fin e)) := (Fin_101.product_dimension_eq_sum A).symm
    _ = Fin_101.eta_100 (M := M) (((int_102.Sub.wei_100 A).map Φ).map Ψ) := by rw [int_102.Sub.ring_map_comp_compatible, hΨ, int_102.Sub.map_one_1]
    _ ≤ Fin_101.eta_100 (M := M) ((int_102.Sub.wei_100 A).map Φ) := Fin_101.map_size_le _ _
    _ ≤ _ := Fin_101.subspace_measure_strict_mono.monotone (le_inf h_loc_14253 h_loc_3002)

end ExtendedRiemannHypothesis_1.ring_lift_compatible.PolynomialIndexBounds
