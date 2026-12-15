module
public import P.ValuationPowDegreeLeOfTotalDegreeLe_M48227

@[expose] public section

noncomputable section
namespace com_125.Field
open Ari_102 MetricCone weighted_atlas_transform

theorem trunc_mul_trunc_1 {K : Type} [Field K] {q n e : ℕ} (h : q ≤ n ∨ e ≤ n) :
    trunc K q n * trunc K n e = trunc K q e := by
  ext i j
  simp only [Matrix.mul_apply, trunc]
  by_cases hij : (i : ℕ) = j
  · have hn : (i : ℕ) < n := by omega
    rw [Finset.sum_eq_single ⟨i, hn⟩]
    · simp [hij]
    · intro k _ hk
      have : (i : ℕ) ≠ k := fun h' => hk (Fin.ext h'.symm)
      simp [this]
    · simp
  · simp only [hij, ↓reduceIte]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : (i : ℕ) = k
    · have : (k : ℕ) ≠ j := fun h' => hij (hk.trans h')
      simp [this]
    · simp [hk]

theorem sum_ite_fin_mul {K : Type} [Field K] (e i : ℕ) (b : K) (f : ℕ → K) :
    ∑ k : Fin e, (if i = (k : ℕ) then b else 0) * f k = if i < e then b * f i else 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun k => (if i = k then b else 0) * f k) e]
  simp only [ite_mul, zero_mul]
  rw [Finset.sum_ite_eq]
  simp [Finset.mem_range]

theorem symmetric_power_mul_projection {K : Type} [Field K] (g : Matrix (Fin 2) (Fin 2) K) (e : ℕ) :
    symmetric_power_matrix g (e + 1) * trunc K (e + 1) e = linear_form_mul_matrix (g 1 0) (g 1 1) e * symmetric_power_matrix g e := by
  ext i j
  have hj : (j : ℕ) < e := j.2
  set p : Polynomial K := matrix_row_polynomial g 0 ^ (j : ℕ) * matrix_row_polynomial g 1 ^ (e - 1 - j) with hp
  have hL : (symmetric_power_matrix g (e + 1) * trunc K (e + 1) e) i j = (matrix_row_polynomial g 1 * p).coeff i := by
    simp only [Matrix.mul_apply, trunc]
    rw [Finset.sum_eq_single (Fin.castSucc j)]
    · have he : e + 1 - 1 - (j : ℕ) = e - 1 - j + 1 := by omega
      simp only [symmetric_power_matrix, Fin.val_castSucc, ite_true, mul_one, he, pow_succ, hp]
      ring_nf
    · intro k _ hk
      have : (k : ℕ) ≠ j := fun h' => hk (Fin.ext h')
      simp [this]
    · simp
  have exists_weighted_homogeneous_monic_relation : p.natDegree ≤ e - 1 := by
    have h0 : (matrix_row_polynomial g 0).natDegree ≤ 1 := by
      unfold matrix_row_polynomial; compute_degree
    have h1 : (matrix_row_polynomial g 1).natDegree ≤ 1 := by
      unfold matrix_row_polynomial; compute_degree
    calc p.natDegree ≤ (matrix_row_polynomial g 0 ^ (j : ℕ)).natDegree + (matrix_row_polynomial g 1 ^ (e - 1 - j)).natDegree :=
          Polynomial.natDegree_mul_le
      _ ≤ (j : ℕ) * 1 + (e - 1 - j) * 1 :=
          add_le_add (Polynomial.natDegree_pow_le_of_le _ h0) (Polynomial.natDegree_pow_le_of_le _ h1)
      _ = e - 1 := by omega
  have hR : (linear_form_mul_matrix (g 1 0) (g 1 1) e * symmetric_power_matrix g e) i j =
      (∑ k : Fin e, (if (i : ℕ) = (k : ℕ) + 1 then g 1 0 else 0) * p.coeff k) +
        ∑ k : Fin e, (if (i : ℕ) = (k : ℕ) then g 1 1 else 0) * p.coeff k := by
    simp only [Matrix.mul_apply, linear_form_mul_matrix, symmetric_power_matrix, add_mul, Finset.sum_add_distrib, hp]
  rw [hL, hR, sum_ite_fin_mul e i (g 1 1) (fun k => p.coeff k)]
  have coefficient_linear_map_3 : matrix_row_polynomial g 1 = Polynomial.C (g 1 0) * Polynomial.X + Polynomial.C (g 1 1) := rfl
  rw [coefficient_linear_map_3, add_mul, Polynomial.coeff_add, mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul]
  have h_loc_13279 : (if (i : ℕ) < e then g 1 1 * p.coeff i else 0) = g 1 1 * p.coeff i := by
    split_ifs with hi
    · rfl
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
  rw [h_loc_13279]
  congr 1
  rcases Nat.eq_zero_or_pos (i : ℕ) with mul_vec_mem_kernel | h_loc_14757
  · rw [mul_vec_mem_kernel, Polynomial.coeff_X_mul_zero, mul_zero]
    exact (Finset.sum_eq_zero fun k _ => by simp).symm
  · obtain ⟨n, hn⟩ : ∃ n, (i : ℕ) = n + 1 := ⟨(i : ℕ) - 1, by omega⟩
    rw [hn, Polynomial.coeff_X_mul]
    have eva_108 : n < e := by have := i.2; omega
    rw [Finset.sum_eq_single ⟨n, eva_108⟩]
    · simp
    · intro k _ hk
      have : n ≠ (k : ℕ) := fun h' => hk (Fin.ext h'.symm)
      simp [this]
    · simp

theorem trunc_mul_linear_form {K : Type} [Field K] {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (q e : ℕ) :
    induced_rectangular_matrix g q (e + 1) * linear_form_mul_matrix (g 1 0) (g 1 1) e = induced_rectangular_matrix g q e := by
  have h1 : IsUnit (symmetric_power_matrix g (e + 1)).det := isUnit_iff_ne_zero.2 (det_symmetric_power_ne_zero hg (e + 1))
  have h0 : IsUnit (symmetric_power_matrix g e).det := isUnit_iff_ne_zero.2 (det_symmetric_power_ne_zero hg e)
  have key : (symmetric_power_matrix g (e + 1))⁻¹ * linear_form_mul_matrix (g 1 0) (g 1 1) e = trunc K (e + 1) e * (symmetric_power_matrix g e)⁻¹ := by
    calc (symmetric_power_matrix g (e + 1))⁻¹ * linear_form_mul_matrix (g 1 0) (g 1 1) e
        = (symmetric_power_matrix g (e + 1))⁻¹ * linear_form_mul_matrix (g 1 0) (g 1 1) e * (symmetric_power_matrix g e * (symmetric_power_matrix g e)⁻¹) := by
          rw [Matrix.mul_nonsing_inv _ h0, Matrix.mul_one]
      _ = (symmetric_power_matrix g (e + 1))⁻¹ * (linear_form_mul_matrix (g 1 0) (g 1 1) e * symmetric_power_matrix g e) * (symmetric_power_matrix g e)⁻¹ := by
          simp only [Matrix.mul_assoc]
      _ = (symmetric_power_matrix g (e + 1))⁻¹ * (symmetric_power_matrix g (e + 1) * trunc K (e + 1) e) * (symmetric_power_matrix g e)⁻¹ := by
          rw [symmetric_power_mul_projection]
      _ = trunc K (e + 1) e * (symmetric_power_matrix g e)⁻¹ := by
          rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ h1, Matrix.one_mul]
  unfold induced_rectangular_matrix
  rw [Matrix.mul_assoc, key, ← Matrix.mul_assoc, trunc_mul_trunc_1 (Or.inr (Nat.le_succ e))]

theorem symmetric_power_truncation {K : Type} [Field K] {M : Fin_101.{0} K} (s : OnePoint K) (q e : ℕ) (S : M.Sub (Fin e)) :
    S.map (induced_rectangular_matrix (projective_point_matrix s) q e) = (S.exi_108 (symmetric_power_matrix (projective_point_matrix s) e)).map (trunc K q e) := by
  have hu : IsUnit (symmetric_power_matrix (projective_point_matrix s) e).det :=
    isUnit_iff_ne_zero.2 (det_symmetric_power_ne_zero (by rw [det_projective_point_matrix]; exact one_ne_zero) e)
  unfold induced_rectangular_matrix
  rw [← int_102.Sub.ring_map_comp_compatible, int_102.Sub.map_eq_comap_of_inverse_2 (Matrix.nonsing_inv_mul _ hu) (Matrix.mul_nonsing_inv _ hu)]

namespace GradedCoefficientSystem
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : Fin_101.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : PrimeIdealModel 𝔽 O M P 𝔓} {ι : O →+* prime_field_alg_closure P} {R : Fin_101.{0} (prime_field_alg_closure P)}
  (Z : GradedCoefficientSystem B ι R)

theorem induced_projective_matrix_identity (𝔟 : SaturatedSiegelFamilyData M) (x : OnePoint (prime_field_alg_closure P)) (q : ℕ) :
    Monotone fun e => (Z.restrict_siegel_family 𝔟 e).map (induced_rectangular_matrix (projective_point_matrix x) q e) := by
  have hg : (projective_point_matrix x).det ≠ 0 := by rw [det_projective_point_matrix]; exact one_ne_zero
  refine monotone_nat_of_le_succ fun e => ?_
  have hmul := Z.restricted_family_degree_bound 𝔟 ((projective_point_matrix x) 1 0) ((projective_point_matrix x) 1 1) e
  calc (Z.restrict_siegel_family 𝔟 e).map (induced_rectangular_matrix (projective_point_matrix x) q e)
      = ((Z.restrict_siegel_family 𝔟 e).map (linear_form_mul_matrix ((projective_point_matrix x) 1 0) ((projective_point_matrix x) 1 1) e)).map
          (induced_rectangular_matrix (projective_point_matrix x) q (e + 1)) := by
        rw [int_102.Sub.ring_map_comp_compatible, trunc_mul_linear_form hg]
    _ ≤ (Z.restrict_siegel_family 𝔟 (e + 1)).map (induced_rectangular_matrix (projective_point_matrix x) q (e + 1)) := int_102.Sub.map_monomial_1 _ hmul

theorem model_fiber_le_restricted_space {𝔟 : SaturatedSiegelFamilyData M} (h : 𝔟.polynomial_measure_principle) (x : OnePoint (prime_field_alg_closure P)) (q : ℕ) :
    Z.model_fiber_subspace 𝔟 x q ≤ (Z.restrict_model 𝔟).exists_glued_residue_data (projective_point_matrix x) q := by
  refine iSup_le fun e => ?_
  rw [symmetric_power_truncation]
  unfold SaturatedSiegelFamilyData.exists_glued_residue_data
  exact le_iSup_of_le e (int_102.Sub.map_monomial_1 _ (int_102.Sub.monotone_setoid_comap _ ((Z.model_transform_bounds h).2.2.2 e)))

theorem tendsto_finite_rank_measure_2 (𝔟 : SaturatedSiegelFamilyData M) (x : OnePoint (prime_field_alg_closure P)) (q : ℕ) :
    Filter.Tendsto (fun e => Fin_101.eta_100 (M := R) ((Z.restrict_siegel_family 𝔟 e).map (induced_rectangular_matrix (projective_point_matrix x) q e)))
      Filter.atTop (nhds (Fin_101.eta_100 (Z.model_fiber_subspace 𝔟 x q))) := by
  have hmono := Z.induced_projective_matrix_identity 𝔟 x q
  have hle : ∀ e, (Z.restrict_siegel_family 𝔟 e).map (induced_rectangular_matrix (projective_point_matrix x) q e) ≤ Z.model_fiber_subspace 𝔟 x q :=
    fun e => le_iSup (fun e => (Z.restrict_siegel_family 𝔟 e).map (induced_rectangular_matrix (projective_point_matrix x) q e)) e
  obtain ⟨b, hb, ht⟩ := Fin_101.tendsto_ratio_multiplier_1 _ hmono ⟨Fin_101.eta_100 (Z.model_fiber_subspace 𝔟 x q), by
    rintro _ ⟨e, rfl⟩; exact Fin_101.subspace_measure_strict_mono.monotone (hle e)⟩
  have h1 : Fin_101.eta_100 (Z.model_fiber_subspace 𝔟 x q) ≤ Fin_101.eta_100 b := Fin_101.subspace_measure_strict_mono.monotone (iSup_le hb)
  have h2 : Fin_101.eta_100 b ≤ Fin_101.eta_100 (Z.model_fiber_subspace 𝔟 x q) :=
    le_of_tendsto' ht fun e => Fin_101.subspace_measure_strict_mono.monotone (hle e)
  rwa [le_antisymm h2 h1] at ht

end GradedCoefficientSystem

end com_125.Field
