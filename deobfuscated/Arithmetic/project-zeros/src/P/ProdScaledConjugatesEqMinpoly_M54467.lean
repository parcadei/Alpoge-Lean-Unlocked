module
public import P.CastTranslationMatrix_M36539
public import P.PadicValIntProd_M40393
public import P.NatDegreeAddLt_M58547
public import P.OnePointFactorNeZero_M86677
public import P.RankGluedEqMul_M16932
public import P.PolynomialExpressionBoundMapOfMonomial_M22454
public import P.ResidueCongrMul_M85138

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.AdicLiftingConditions.PolynomialPrimeFactors

open Ari_102 Ari_102.DenseRationalPlaceSystem Ari_102.weighted_atlas_transform Matrix Polynomial

namespace PolynomialCoefficients_6

theorem sum_coeff_mul_eq_coeff_mul {K : Type} [CommRing K] (Q G : K[X]) {n r : ℕ} (hr : r < n) :
    ∑ j : Fin n, (Q * Polynomial.X ^ (j : ℕ)).coeff r * G.coeff j = (Q * G).coeff r := by
  rw [mul_comm Q G, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a c => G.coeff a * Q.coeff c)]
  simp only [Fin.sum_univ_eq_sum_range (fun j => (Q * Polynomial.X ^ j).coeff r * G.coeff j) n]
  simp_rw [coeff_mul_X_pow', ite_mul, zero_mul]
  rw [← Finset.sum_filter]
  have hs : (Finset.range n).filter (fun j => j ≤ r) = Finset.range (r + 1) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [hs]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem coeff_matrix_mul_coeff_matrix {K : Type} [CommRing K] (Q R : K[X]) (n : ℕ) :
    rectangular_polynomial_matrix Q n n * rectangular_polynomial_matrix R n n = rectangular_polynomial_matrix (Q * R) n n := by
  ext r i
  simp only [Matrix.mul_apply, rectangular_polynomial_matrix]
  rw [sum_coeff_mul_eq_coeff_mul Q (R * Polynomial.X ^ (i : ℕ)) r.2, mul_assoc]

theorem map_coefficient_matrix_rat (q : ℤ[X]) (e e' : ℕ) :
    cast_int_matrix ℚ (rectangular_polynomial_matrix q e e') = rectangular_polynomial_matrix (q.map (Int.castRingHom ℚ)) e e' := by
  rw [← weighted_atlas_transform.map_polynomial_coefficient_matrix]
  rfl

theorem transpose_le_weighted_product {R : Type} [CommRing R] {N : int_102 R} {ι J : Type} [Fintype ι] [Fintype J]
    [DecidableEq ι] [DecidableEq J] (v : J) (T : J → N.Sub ι) :
    (T v).map (complexity_select_option R (fun i : ι => (i, v)))ᵀ ≤ int_102.Sub.wei_100 T := by
  rw [int_102.Sub.le_iff_pointwise]
  intro y hy
  obtain ⟨x, hx, rfl⟩ := int_102.Sub.variable_pow_eq_sum_iff_map.1 hy
  refine int_102.Sub.mem_weighted_product_iff.2 fun j => ?_
  by_cases hj : j = v
  · subst hj
    convert hx using 1
    funext i
    rw [binary_map_apply_eq_sum, Finset.sum_eq_single i]
    · simp [complexity_select_option, Matrix.transpose_apply]
    · intro c _ hc
      simp [complexity_select_option, Matrix.transpose_apply, Ne.symm hc]
    · simp
  · have h0 : (fun i => arithmeticAction_1 N.W (complexity_select_option R (fun i : ι => (i, v)))ᵀ x (i, j)) = 0 := by
      funext i
      rw [binary_map_apply_eq_sum]
      refine Finset.sum_eq_zero fun c _ => ?_
      simp [complexity_select_option, Matrix.transpose_apply, hj]
    rw [h0]
    exact (T j).1.zero_mem

theorem diagonal_selection_product {b k : ℕ} (m : Fin k) :
    block_projection_matrix (Fin b) m * (complexity_select_option ℤ (fun i : Fin b => (i, m)))ᵀ = 1 := by
  ext i i'
  rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single (i, m)]
  · by_cases h : i = i' <;> simp [block_projection_matrix, complexity_select_option, Matrix.transpose_apply, h]
  · intro c _ hc
    simp [block_projection_matrix, complexity_select_option, Matrix.transpose_apply, hc]
  · simp

theorem off_diagonal_selection_product {b k : ℕ} (m : Fin k) :
    low (Fin b) m * (complexity_select_option ℤ (fun i : Fin b => (i, m)))ᵀ = 0 := by
  ext p i
  rw [low, Matrix.diagonal_mul]
  by_cases h : p = (i, m)
  · subst h
    simp
  · simp [complexity_select_option, Matrix.transpose_apply, h]

theorem node_matrix_identity {A : DenseRationalPlaceSystem} {k : ℕ} (F : IntegralNodeData A k) (b e : ℕ) (v : Fin k) :
    complexity_select_option ℤ (fun i : Fin b => (i, v)) * F.block_integer_matrix b e = integer_coefficient_matrix_1 (F.node v) b e := by
  ext j n
  rw [Matrix.mul_apply, Finset.sum_eq_single (j, v)]
  · simp [complexity_select_option, IntegralNodeData.block_integer_matrix, integer_coefficient_matrix_1]
  · intro c _ hc
    simp [complexity_select_option, hc]
  · simp

end PolynomialCoefficients_6

variable {A : DenseRationalPlaceSystem} {k : ℕ} (F : IntegralNodeData A k)

namespace PolynomialCoefficients_6

theorem prod_scaled_conjugates_eq_minpoly (m : Fin k) : F.E.g m = !![1, -(F.node m : ℚ); 0, 1] := by
  rw [F.E.cast m, F.node_value_eq m]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ExtendedRiemannHypothesis_1.AdicLiftingConditions.gal_200, cast_int_matrix]

theorem glued_residue_matrix_bound (𝔟 : SaturatedSiegelFamilyData A.M) (b e : ℕ) (m : Fin k) :
    (𝔟.b e).map (cast_int_matrix ℚ (integer_coefficient_matrix_1 (F.node m) b e)) ≤ 𝔟.exists_glued_residue_data (F.E.g m) b := by
  rw [cast_translation_matrix, ← prod_scaled_conjugates_eq_minpoly F m, induced_rectangular_matrix, ← int_102.Sub.ring_map_comp_compatible]
  have hu : IsUnit (symmetric_power_matrix (F.E.g m) e).det :=
    isUnit_iff_ne_zero.mpr (weighted_atlas_transform.PolynomialMatrices_1.det_symmetric_power_ne_zero (F.E.det m) e)
  rw [int_102.Sub.map_eq_comap_of_inverse_2 (Matrix.nonsing_inv_mul _ hu) (Matrix.mul_nonsing_inv _ hu)]
  unfold SaturatedSiegelFamilyData.exists_glued_residue_data
  exact le_iSup (fun e => ((𝔟.b e).exi_108 (symmetric_power_matrix (F.E.g m) e)).map (trunc ℚ b e)) e

end PolynomialCoefficients_6

open PolynomialCoefficients_6 in
theorem image_le_local_polynomial_subspace (ℓ : Nat.Primes) (𝔟 : SaturatedSiegelFamilyData A.M) (b e : ℕ) (m : Fin k) :
    local_model_submodule_1 F ℓ 𝔟 b e m ≤ local_polynomial_subspace F ℓ 𝔟 b m :=
  (A.local_subspace_map ℓ _ _).trans ((A.disjoint_average_norm_dist_bounds ℓ).monotone (glued_residue_matrix_bound F 𝔟 b e m))

open PolynomialCoefficients_6 in
theorem prime_piece_le_polynomial_space (ℓ : Nat.Primes) (𝔟 : SaturatedSiegelFamilyData A.M) (b e : ℕ) :
    local_model_submodule F ℓ 𝔟 b e ≤ int_102.Sub.wei_100 (local_polynomial_subspace F ℓ 𝔟 b) := by
  rw [int_102.Sub.coordinate_product_eq_inf]
  refine Finset.le_inf fun v _ => ?_
  rw [← int_102.Sub.map_le_iff_le_comap_2]
  unfold local_model_submodule
  rw [int_102.Sub.ring_map_comp_compatible, node_matrix_identity]
  exact image_le_local_polynomial_subspace F ℓ 𝔟 b e v

open PolynomialCoefficients_6 in
theorem local_model_le_polynomial_space (ℓ : Nat.Primes) (𝔟 : SaturatedSiegelFamilyData A.M) (b i : ℕ) :
    local_model_submodule_2 F ℓ 𝔟 b i ≤ int_102.Sub.wei_100 (local_polynomial_subspace F ℓ 𝔟 b) := by
  unfold local_model_submodule_2
  refine int_102.Sub.weighted_product_mono fun v => ?_
  unfold local_polynomial_subspace
  refine (A.local_subspace_map ℓ _ _).trans ((A.disjoint_average_norm_dist_bounds ℓ).monotone ?_)
  rw [map_coefficient_matrix_rat]
  exact 𝔟.analytic_expansion_mul (F.E.det v) _ b

open PolynomialCoefficients_6 MatrixPolynomial_2 in
theorem local_coefficient_matrix_bound (ℓ : Nat.Primes) (𝔟 : SaturatedSiegelFamilyData A.M) {b i : ℕ} (pri_105 : b ≤ i) {e' e : ℕ}
    (he : e' + k * b ≤ e) (m : Fin k) :
    (local_model_submodule_1 F ℓ 𝔟 b e' m ⊔ (local_polynomial_subspace F ℓ 𝔟 b m).map (rectangular_polynomial_matrix (local_integer_polynomial F b i m) b b)).map
        (rectangular_polynomial_matrix (indexed_integer_polynomial F b m) b b) ≤
      ((local_model_submodule F ℓ 𝔟 b e ⊔ local_model_submodule_2 F ℓ 𝔟 b i) ⊓ int_102.Sub.exi_108 (low (Fin b) m) ⊥).map
        (block_projection_matrix (Fin b) m) := by
  have hB : (A.disjoint_average_norm_dist_bounds ℓ (𝔟.b e')).map (rectangular_polynomial_matrix (matrix_entry_polynomial_2 F b m) e' e) ≤ A.disjoint_average_norm_dist_bounds ℓ (𝔟.b e) := by
    refine (A.local_subspace_map ℓ _ _).trans ((A.disjoint_average_norm_dist_bounds ℓ).monotone ?_)
    rw [map_coefficient_matrix_rat]
    refine weighted_atlas_transform.PolynomialMatrixAction.map_polynomial_le_of_map_variable_le 𝔟.sat.mul fun j hj => ?_
    exact lt_of_le_of_lt (by simpa using Polynomial.natDegree_map_le)
      (nat_degree_add_lt F b he m j hj)
  rw [int_102.Sub.subspace_correspondence_map_sup]
  refine sup_le ?_ ?_
  · have h1 : (A.disjoint_average_norm_dist_bounds ℓ (𝔟.b e')).map (F.block_integer_matrix b e * rectangular_polynomial_matrix (matrix_entry_polynomial_2 F b m) e' e) ≤ local_model_submodule F ℓ 𝔟 b e := by
      unfold local_model_submodule
      rw [← int_102.Sub.ring_map_comp_compatible]
      exact int_102.Sub.map_monomial_1 _ hB
    have h2 : (A.disjoint_average_norm_dist_bounds ℓ (𝔟.b e')).map (F.block_integer_matrix b e * rectangular_polynomial_matrix (matrix_entry_polynomial_2 F b m) e' e) ≤
        int_102.Sub.exi_108 (low (Fin b) m) ⊥ := by
      rw [← int_102.Sub.map_le_iff_le_comap_2, int_102.Sub.ring_map_comp_compatible, ← Matrix.mul_assoc,
        coefficient_matrix_entry_zero F b he m, int_102.Sub.map_zero_matrix]
    calc (local_model_submodule_1 F ℓ 𝔟 b e' m).map (rectangular_polynomial_matrix (indexed_integer_polynomial F b m) b b) =
          ((A.disjoint_average_norm_dist_bounds ℓ (𝔟.b e')).map (F.block_integer_matrix b e * rectangular_polynomial_matrix (matrix_entry_polynomial_2 F b m) e' e)).map (block_projection_matrix (Fin b) m) := by
          unfold local_model_submodule_1
          rw [int_102.Sub.ring_map_comp_compatible, int_102.Sub.ring_map_comp_compatible, ← Matrix.mul_assoc, node_coefficient_product F b he m]
      _ ≤ _ := int_102.Sub.map_monomial_1 _ (le_inf (h1.trans le_sup_left) h2)
  · have h1 : ((local_polynomial_subspace F ℓ 𝔟 b m).map (rectangular_polynomial_matrix (indexed_auxiliary_polynomial_1 F i m) b b)).map (complexity_select_option ℤ (fun j : Fin b => (j, m)))ᵀ ≤
        local_model_submodule_2 F ℓ 𝔟 b i :=
      transpose_le_weighted_product m (fun v => (local_polynomial_subspace F ℓ 𝔟 b v).map (rectangular_polynomial_matrix (indexed_auxiliary_polynomial_1 F i v) b b))
    have h2 : ((local_polynomial_subspace F ℓ 𝔟 b m).map (rectangular_polynomial_matrix (indexed_auxiliary_polynomial_1 F i m) b b)).map (complexity_select_option ℤ (fun j : Fin b => (j, m)))ᵀ ≤
        int_102.Sub.exi_108 (low (Fin b) m) ⊥ := by
      rw [← int_102.Sub.map_le_iff_le_comap_2, int_102.Sub.ring_map_comp_compatible, off_diagonal_selection_product, int_102.Sub.map_zero_matrix]
    calc ((local_polynomial_subspace F ℓ 𝔟 b m).map (rectangular_polynomial_matrix (local_integer_polynomial F b i m) b b)).map (rectangular_polynomial_matrix (indexed_integer_polynomial F b m) b b) =
          (((local_polynomial_subspace F ℓ 𝔟 b m).map (rectangular_polynomial_matrix (indexed_auxiliary_polynomial_1 F i m) b b)).map
            (complexity_select_option ℤ (fun j : Fin b => (j, m)))ᵀ).map (block_projection_matrix (Fin b) m) := by
          have hM : block_projection_matrix (Fin b) m * ((complexity_select_option ℤ (fun j : Fin b => (j, m)))ᵀ * rectangular_polynomial_matrix (indexed_auxiliary_polynomial_1 F i m) b b) =
              rectangular_polynomial_matrix (indexed_integer_polynomial F b m) b b * rectangular_polynomial_matrix (local_integer_polynomial F b i m) b b := by
            rw [← Matrix.mul_assoc, diagonal_selection_product, Matrix.one_mul, coeff_matrix_mul_coeff_matrix, indexed_aux_polynomial_factor F pri_105 m]
          simp only [int_102.Sub.ring_map_comp_compatible]
          rw [hM]
      _ ≤ _ := int_102.Sub.map_monomial_1 _ (le_inf (h1.trans le_sup_right) h2)

end ExtendedRiemannHypothesis_1.AdicLiftingConditions.PolynomialPrimeFactors
