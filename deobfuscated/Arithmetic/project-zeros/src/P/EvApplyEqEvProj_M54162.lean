module
public import P.ImageTopEqPower_M50779
public import P.MapAddLeSup_M69789

@[expose] public section

open scoped ENNReal
open Polynomial
noncomputable section
namespace Ari_102.PolynomialMatrixMethods
open int_102 int_102.Sub Closed_1 weighted_atlas_transform DenseRationalPlaceSystem

abbrev ev (u : ℤ) (e : ℕ) : Matrix Unit (Fin e) ℤ := binary_monomial_row (u, 1) e
abbrev shift (n : ℕ) : Matrix (Fin n) (Fin n) ℤ := rectangular_polynomial_matrix X n n

theorem ev_apply_eq_ev_proj (u : ℤ) {e : ℕ} (k : Unit) (i : Fin e) : ev u e k i = u ^ (i : ℕ) := by
  simp [binary_monomial_row]
theorem polynomial_coefficient_matrix_X {R : Type} [CommRing R] {n : ℕ} (r i : Fin n) :
    rectangular_polynomial_matrix (X : R[X]) n n r i = if (r : ℕ) = i + 1 then 1 else 0 := by
  simp [rectangular_polynomial_matrix, ← pow_succ', coeff_X_pow]
theorem cast_eval_eq_monomial_row (u : ℤ) (e : ℕ) : cast_int_matrix ℚ (ev u e) = binary_monomial_row ((u : ℚ), 1) e := by
  ext k i
  simp [cast_int_matrix, binary_monomial_row]
theorem cast_shift_eq_coefficient_matrix (n : ℕ) : cast_int_matrix ℚ (shift n) = rectangular_polynomial_matrix X n n := by
  ext r i
  simp [cast_int_matrix, polynomial_coefficient_matrix_X, apply_ite]
theorem cast_int_matrix_trunc_1 (n e : ℕ) : cast_int_matrix ℚ (trunc ℤ n e) = trunc ℚ n e := by
  ext r i
  simp [cast_int_matrix, trunc, apply_ite]
private theorem pow_dvd_sub_truncated_sum (u : ℤ) (n m : ℕ) :
    u ^ n ∣ u ^ m - ∑ r : Fin n, if (r : ℕ) = m then u ^ (r : ℕ) else 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun r => if r = m then u ^ r else 0), Finset.sum_ite_eq']
  by_cases h : m < n
  · simp [h]
  · simpa [h] using pow_dvd_pow u (not_lt.1 h)
theorem dvd_eval_sub_eval_zero (u : ℤ) {e : ℕ} (k : Unit) (i : Fin e) : u ∣ ev u e k i - ev 0 e k i := by
  simpa [binary_monomial_row] using sub_dvd_pow_sub_pow u 0 (i : ℕ)
theorem pow_dvd_eval_sub_trunc (u : ℤ) {e : ℕ} (n : ℕ) (k : Unit) (i : Fin e) :
    u ^ n ∣ ev u e k i - (ev u n * trunc ℤ n e) k i := by
  convert pow_dvd_sub_truncated_sum u n i using 2
  · simp [binary_monomial_row]
  · simp [binary_monomial_row, Matrix.mul_apply, trunc]
theorem pow_dvd_eval_shift (u : ℤ) {n : ℕ} (k : Unit) (i : Fin n) :
    u ^ n ∣ (ev u n * (u • (1 : Matrix (Fin n) (Fin n) ℤ) - shift n)) k i -
      (0 : Matrix Unit (Fin n) ℤ) k i := by
  convert pow_dvd_sub_truncated_sum u n (i + 1) using 1
  simp [binary_monomial_row, Matrix.mul_apply, polynomial_coefficient_matrix_X, mul_sub, pow_succ, Matrix.intCast_apply]
theorem inf_map_le_of_scalar_maps {R : Type} [CommRing R] {M : int_102.{0} R} {ι : Type} [Fintype ι]
    (V : ι → M.Sub Unit) (c : Matrix Unit ι R) {Z : M.Sub Unit}
    (h : ∀ j, (V j).map (c () j • (1 : Matrix Unit Unit R)) ≤ Z) :
    (Finset.univ.inf fun j => (V j).exi_108 (reindex_matrix R fun _ : Unit => j)).map c ≤ Z := by
  refine int_102.Sub.le_iff_pointwise.2 fun y hy => ?_
  obtain ⟨x, hx, rfl⟩ := int_102.Sub.variable_pow_eq_sum_iff_map.1 hy
  have hsum : arithmeticAction_1 M.W c x = ∑ j, arithmeticAction_1 M.W (c () j • (1 : Matrix Unit Unit R)) (fun _ => x j) := by
    funext k
    simp [binary_map_apply_eq_sum, Finset.sum_apply]
  exact hsum ▸ Submodule.sum_mem _ fun j _ => int_102.Sub.le_iff_pointwise.1 (h j) (int_102.Sub.variable_pow_eq_sum_iff_map.2
    ⟨_, int_102.Sub.mem_reindex_comap_iff.1 (int_102.Sub.mem_finset_inf_iff.1 hx j (Finset.mem_univ j)), rfl⟩)
theorem coefficient_matrix_le_shifted_sum {K : Type} [Field K] {M : Fin_101.{0} K} (U : ℕ → M.Sub Unit) (n i : ℕ) :
    (deriv_eq_sum_of_weighted_sum fun j : Fin n => U (j + (i + 1))).map (rectangular_polynomial_matrix X n n) ≤
      deriv_eq_sum_of_weighted_sum fun j : Fin n => U (j + i) := by
  rw [int_102.Sub.subobject_le_iff]
  rintro _ ⟨x, hx, rfl⟩
  refine (weighted_atlas_transform.mem_coordinate_product_iff _ _).2 fun j => ?_
  simp only [binary_map_apply_eq_sum, polynomial_coefficient_matrix_X, ite_smul, one_smul, zero_smul]
  rcases j with ⟨_ | r, hr⟩
  · simp
    exact zero_mem _
  · rw [Finset.sum_eq_single ⟨r, by omega⟩ (fun b _ hb => ite_eq_right fun h => hb (Fin.ext (by
      simp at h ⊢; omega))) (by simp)]
    simpa [show r + 1 + i = r + (i + 1) by omega] using (weighted_atlas_transform.mem_coordinate_product_iff _ x).1 hx ⟨r, by omega⟩

variable {A : DenseRationalPlaceSystem} (ℓ : Nat.Primes) {u : ℤ} (hu : u ≠ 0) {e n : ℕ}

theorem padic_val_int_pow_2 (u : ℤ) (i : ℕ) : (padicValInt ℓ (u ^ i) : ℝ) = i * padicValInt ℓ u := by
  simp [padicValInt, Int.natAbs_pow, @padicValNat.pow _ ⟨ℓ.2⟩]

include hu
theorem integral_matrix_average_bound (Γ : A.M.Sub (Fin e))
    (hlg : Fin_101.eta_100 (prime_degree_bounds_map_cast_int_matrix (ev u e) Γ) = Fin_101.eta_100 (prime_degree_bounds_map_cast_int_matrix (ev 0 e) Γ)) (n : ℕ) :
    (A.pl ℓ).T.rel (A.disjoint_average_norm_dist_bounds ℓ (prime_degree_bounds_map_cast_int_matrix (ev u e) Γ)) ((A.disjoint_average_norm_dist_bounds ℓ Γ).map (ev u e) ⊔
      (A.pl ℓ).T.exists_uniform_valuation_bound_of_is_algebraic (n * padicValInt ℓ u) (A.disjoint_average_norm_dist_bounds ℓ (prime_degree_bounds_map_cast_int_matrix (ev u e) Γ))) ≤
      n * A.local_matrix_error ℓ (ev 0 e) Γ := by
  have hΓ := (A.prime_congruence_1 ℓ Γ).1
  have hI := A.prime_congruence_1 ℓ (prime_degree_bounds_map_cast_int_matrix (ev u e) Γ)
  have h0 := A.prime_congruence_1 ℓ (prime_degree_bounds_map_cast_int_matrix (ev 0 e) Γ)
  refine (relative_measure_multiple_le hI.1.1 ((A.pl ℓ).T.matrix_mem_1 _ _ hΓ.1) (Nat.cast_nonneg _) n).trans ?_
  rw [relation_sup_eq hI.1 h0.1 (by rw [hI.2, h0.2, hlg]) (A.local_subspace_map ℓ _ _) (A.local_subspace_map ℓ _ _)
    (Nat.cast_nonneg _) (le_antisymm
      (sup_le (map_le_sup_of_congruence (A.prime_condition_of_integral_family ℓ) hu (dvd_eval_sub_eval_zero u) hΓ.2.1) le_sup_right)
      (sup_le (map_le_sup_of_congruence (A.prime_condition_of_integral_family ℓ) hu (fun k i => dvd_sub_comm.1 (dvd_eval_sub_eval_zero u k i))
        hΓ.2.1) le_sup_right))]
  gcongr
  exact RelativeSubmoduleMeasure.rel_antitone_right_1 _ _ le_sup_left
theorem padic_scaling_bound {Γ : A.M.Sub (Fin e)} {H : A.M.Sub (Fin n)} (blo_104 : prime_degree_bounds_map_cast_int_matrix (trunc ℤ n e) Γ ≤ H) :
    (A.disjoint_average_norm_dist_bounds ℓ Γ).map (ev u e) ≤ (A.disjoint_average_norm_dist_bounds ℓ H).map (ev u n) ⊔
      (A.pl ℓ).T.exists_uniform_valuation_bound_of_is_algebraic (n * padicValInt ℓ u) ((A.pl ℓ).T.o.pow Unit) := by
  have h := map_le_sup_of_congruence (A.prime_condition_of_integral_family ℓ) (pow_ne_zero n hu) (pow_dvd_eval_sub_trunc u n)
    (A.prime_congruence_1 ℓ Γ).1.2.1
  rw [padic_val_int_pow_2, ← int_102.Sub.ring_map_comp_compatible] at h
  exact h.trans (sup_le_sup_right (int_102.Sub.map_monomial_1 _
    ((A.local_subspace_map ℓ _ _).trans ((A.disjoint_average_norm_dist_bounds ℓ).monotone blo_104))) _)

variable {U : ℕ → A.M.Sub Unit} (mono : Monotone U) (top : U n = ⊤) {𝔫 : (A.pl ℓ).T.Sub Unit}
  (h_loc_14661 : ∀ i : ℕ, (A.pl ℓ).T.exists_uniform_valuation_bound_of_is_algebraic (i * padicValInt ℓ u) (A.disjoint_average_norm_dist_bounds ℓ (U i)) ≤ 𝔫)
include mono top h_loc_14661
theorem monotone_submodule_family_bound {H : A.M.Sub (Fin n)} (hN : prime_degree_bounds_map_cast_int_matrix (shift n) H ≤ H) :
    (A.pl ℓ).T.rel ((A.disjoint_average_norm_dist_bounds ℓ H).map (ev u n)) 𝔫 +
      ENNReal.ofReal (padicValInt ℓ u * Fin_101.eta_100 (M := A.M) (H ⊓ deriv_eq_sum_of_weighted_sum fun j : Fin n => U j)) ≤
      ENNReal.ofReal (padicValInt ℓ u * Fin_101.eta_100 H) := by
  let F : ℕ → A.M.Sub (Fin n) := fun i => H ⊓ deriv_eq_sum_of_weighted_sum fun j : Fin n => U (j + i)
  have hFn : F n = H := by
    have (j : Fin n) : U (j + n) = ⊤ := top_unique (top ▸ mono (by omega))
    simp [F, this, weighted_atlas_transform.product_top_eq_top]
  have h₀ : A.disjoint_average_norm_dist_bounds ℓ (F 0) ≤ 𝔫.exi_108 (ev u n) := by
    rw [← int_102.Sub.map_le_iff_le_comap_1]
    refine (int_102.Sub.map_monomial_1 _ ((A.disjoint_average_norm_dist_bounds ℓ).monotone inf_le_right)).trans ?_
    rw [projection_matrix_bound]
    refine inf_map_le_of_scalar_maps _ _ fun j => ?_
    rw [ev_apply_eq_ev_proj, A.exists_monic_annihilator_of_commute ℓ _ (A.prime_congruence_1 ℓ _).1.1 _ (pow_ne_zero _ hu), padic_val_int_pow_2]
    exact h_loc_14661 j
  have exists_square_parameter_configuration (i : ℕ) : (A.pl ℓ).T.exists_uniform_valuation_bound_of_is_algebraic (padicValInt ℓ u) (A.disjoint_average_norm_dist_bounds ℓ (F (i + 1))) ≤
      A.disjoint_average_norm_dist_bounds ℓ (F i) ⊔ 𝔫.exi_108 (ev u n) := by
    rw [← A.exists_monic_annihilator_of_commute ℓ _ (A.prime_congruence_1 ℓ _).1.1 _ hu,
      show u • (1 : Matrix (Fin n) (Fin n) ℤ) = shift n + (u • 1 - shift n) by abel]
    refine (map_add_le_sup _ _ _).trans (sup_le_sup ?_ ?_)
    ·
      refine (A.local_subspace_map ℓ _ _).trans ((A.disjoint_average_norm_dist_bounds ℓ).monotone ?_)
      rw [cast_shift_eq_coefficient_matrix]
      refine (int_102.Sub.map_inf_le_1 _ _ _).trans (inf_le_inf ?_ (coefficient_matrix_le_shifted_sum U n i))
      simpa only [prime_degree_bounds_map_cast_int_matrix, cast_shift_eq_coefficient_matrix] using hN
    ·
      rw [← int_102.Sub.map_le_iff_le_comap_1, int_102.Sub.ring_map_comp_compatible]
      refine (map_le_sup_of_congruence (A.prime_condition_of_integral_family ℓ) (pow_ne_zero n hu) (t' := 0)
        (pow_dvd_eval_shift u) (A.prime_congruence_1 ℓ _).1.2.1).trans ?_
      rw [int_102.Sub.map_zero_matrix, bot_sup_eq, padic_val_int_pow_2]
      simpa only [top, DenseRationalPlaceSystem.image_top_eq_power] using h_loc_14661 n
  have key := relative_measure_chain_bound (H := fun i => A.disjoint_average_norm_dist_bounds ℓ (F i)) (fun i => (A.prime_congruence_1 ℓ _).1)
    (fun i => (A.disjoint_average_norm_dist_bounds ℓ).monotone (inf_le_inf_left H (weighted_atlas_transform.submodule_family_sum_mono fun j => mono (by omega))))
    h₀ (Nat.cast_nonneg _) exists_square_parameter_configuration n
  simp only [hFn, (A.prime_congruence_1 ℓ _).2] at key
  rwa [RelativeSubmoduleMeasure.rel_map_eq_rel_preimage]
theorem truncation_bound_of_evaluation_rank_equality {Γ : A.M.Sub (Fin e)}
    (hlg : Fin_101.eta_100 (prime_degree_bounds_map_cast_int_matrix (ev u e) Γ) = Fin_101.eta_100 (prime_degree_bounds_map_cast_int_matrix (ev 0 e) Γ))
    {H : A.M.Sub (Fin n)} (blo_104 : prime_degree_bounds_map_cast_int_matrix (trunc ℤ n e) Γ ≤ H) (hN : prime_degree_bounds_map_cast_int_matrix (shift n) H ≤ H) :
    (A.pl ℓ).T.rel (A.disjoint_average_norm_dist_bounds ℓ (prime_degree_bounds_map_cast_int_matrix (ev u e) Γ)) 𝔫 +
      ENNReal.ofReal (padicValInt ℓ u * Fin_101.eta_100 (M := A.M) (H ⊓ deriv_eq_sum_of_weighted_sum fun j : Fin n => U j)) ≤
      n * A.local_matrix_error ℓ (ev 0 e) Γ + ENNReal.ofReal (padicValInt ℓ u * Fin_101.eta_100 H) := by
  have hI := A.prime_congruence_1 ℓ (prime_degree_bounds_map_cast_int_matrix (ev u e) Γ)
  have hrel : (A.pl ℓ).T.rel ((A.disjoint_average_norm_dist_bounds ℓ Γ).map (ev u e) ⊔
      (A.pl ℓ).T.exists_uniform_valuation_bound_of_is_algebraic (n * padicValInt ℓ u) (A.disjoint_average_norm_dist_bounds ℓ (prime_degree_bounds_map_cast_int_matrix (ev u e) Γ))) 𝔫 ≤
      (A.pl ℓ).T.rel ((A.disjoint_average_norm_dist_bounds ℓ H).map (ev u n)) 𝔫 := by
    refine (RelativeSubmoduleMeasure.rel_monotone_left _ (sup_le ((padic_scaling_bound ℓ hu blo_104).trans (sup_le_sup_left le_rfl _))
      (le_sup_of_le_right ((Closed_1.transform_le_transform_iff _ hI.1.1 Closed_1.origin_mem_unit_cone_1).2 hI.1.2.1))) _).trans_eq ?_
    rw [sup_comm, RelativeSubmoduleMeasure.rel_sup_left_of_le _ (by simpa only [top, DenseRationalPlaceSystem.image_top_eq_power] using h_loc_14661 n)]
  refine le_trans ?_ (add_le_add (integral_matrix_average_bound ℓ hu Γ hlg n) (monotone_submodule_family_bound ℓ hu mono top h_loc_14661 hN))
  rw [← add_assoc]
  gcongr
  exact (RelativeSubmoduleMeasure.rel_triangle_1 _ _ _ _).trans (add_le_add le_rfl hrel)

end Ari_102.PolynomialMatrixMethods
