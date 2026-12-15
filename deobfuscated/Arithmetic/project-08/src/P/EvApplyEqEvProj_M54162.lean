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

theorem ev_apply_eq_ev_proj (u : ℤ) {e : ℕ} (k : Unit) (i : Fin e) : ev u e k i = u ^ (i : ℕ) := by simp [binary_monomial_row]
theorem polynomial_coefficient_matrix_X {R : Type} [CommRing R] {n : ℕ} (r i : Fin n) :
    rectangular_polynomial_matrix (X : R[X]) n n r i = if (r : ℕ) = i + 1 then 1 else 0 := by
  rw [rectangular_polynomial_matrix, ← pow_succ', coeff_X_pow]
theorem cast_eval_eq_monomial_row (u : ℤ) (e : ℕ) : cast_int_matrix ℚ (ev u e) = binary_monomial_row ((u : ℚ), 1) e := by
  ext k i
  simp [binary_monomial_row]
theorem cast_shift_eq_coefficient_matrix (n : ℕ) : cast_int_matrix ℚ (shift n) = rectangular_polynomial_matrix X n n := by
  ext r i
  simp [polynomial_coefficient_matrix_X]
theorem cast_int_matrix_trunc_1 (n e : ℕ) : cast_int_matrix ℚ (trunc ℤ n e) = trunc ℚ n e := by
  ext r i
  simp [trunc]

theorem dvd_eval_sub_eval_zero (u : ℤ) {e : ℕ} (k : Unit) (i : Fin e) : u ∣ ev u e k i - ev 0 e k i := by
  simpa only [ev_apply_eq_ev_proj, sub_zero] using sub_dvd_pow_sub_pow u 0 i
private theorem interpolation_derivative_identity (u : ℤ) (n m : ℕ) :
    u ^ n ∣ u ^ m - ∑ r : Fin n, u ^ (r : ℕ) * if (r : ℕ) = m then 1 else 0 := by
  rcases lt_or_ge m n with h | h
  · rw [Finset.sum_eq_single ⟨m, h⟩ (fun r _ hr => by rw [ite_eq_right fun e => hr (Fin.ext e), mul_zero]) (by simp)]
    simp
  · rw [Finset.sum_eq_zero fun r _ => by rw [ite_eq_right (r.2.trans_le h).ne, mul_zero], sub_zero]
    exact pow_dvd_pow u h
theorem pow_dvd_eval_sub_trunc (u : ℤ) {e : ℕ} (n : ℕ) (k : Unit) (i : Fin e) :
    u ^ n ∣ ev u e k i - (ev u n * trunc ℤ n e) k i := by
  simpa only [Matrix.mul_apply, ev_apply_eq_ev_proj, trunc] using interpolation_derivative_identity u n i
theorem pow_dvd_eval_shift (u : ℤ) {n : ℕ} (k : Unit) (i : Fin n) :
    u ^ n ∣ (ev u n * (u • (1 : Matrix (Fin n) (Fin n) ℤ) - shift n)) k i - (0 : Matrix Unit (Fin n) ℤ) k i := by
  have := interpolation_derivative_identity u n (i + 1)
  rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one]
  simpa only [Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, ev_apply_eq_ev_proj, polynomial_coefficient_matrix_X, Matrix.zero_apply,
    sub_zero, smul_eq_mul, pow_succ'] using this

theorem inf_map_le_of_scalar_maps {R : Type} [CommRing R] {M : int_102.{0} R} {ι : Type} [Fintype ι] (V : ι → M.Sub Unit)
    (c : Matrix Unit ι R) {Z : M.Sub Unit} (h : ∀ j, (V j).map (c () j • (1 : Matrix Unit Unit R)) ≤ Z) :
    (Finset.univ.inf fun j => (V j).exi_108 (reindex_matrix R fun _ : Unit => j)).map c ≤ Z := by
  rintro _ ⟨x, hx, rfl⟩
  have e : arithmeticAction_1 M.W c x = ∑ j, arithmeticAction_1 M.W (c () j • (1 : Matrix Unit Unit R)) fun _ => x j := by
    funext k
    simp [binary_map_apply_eq_sum]
  rw [e]
  exact Z.1.sum_mem fun j hj => h j ⟨_, mem_reindex_comap_iff.1 (mem_finset_inf_iff.1 hx j hj), rfl⟩

theorem coefficient_matrix_le_shifted_sum {K : Type} [Field K] {M : Fin_101.{0} K} (U : ℕ → M.Sub Unit) (n i : ℕ) :
    (deriv_eq_sum_of_weighted_sum fun j : Fin n => U (j + (i + 1))).map (rectangular_polynomial_matrix X n n) ≤ deriv_eq_sum_of_weighted_sum fun j : Fin n => U (j + i) := by
  rintro _ ⟨x, hx, rfl⟩
  refine (mem_coordinate_product_iff _ _).2 fun r => ?_
  have e : (fun _ : Unit => arithmeticAction_1 M.W (rectangular_polynomial_matrix (X : K[X]) n n) x r) =
      ∑ j, rectangular_polynomial_matrix (X : K[X]) n n r j • fun _ : Unit => x j := by
    funext
    simp [binary_map_apply_eq_sum]
  rw [e]
  refine Submodule.sum_mem _ fun j _ => ?_
  rw [polynomial_coefficient_matrix_X]
  split_ifs with h
  · rw [one_smul, h, add_right_comm]
    exact (mem_coordinate_product_iff _ _).1 hx j
  · rw [zero_smul]
    exact Submodule.zero_mem _

variable {A : DenseRationalPlaceSystem} (ℓ : Nat.Primes) {u : ℤ} (hu : u ≠ 0) {e n : ℕ}

theorem padic_val_int_pow_2 (u : ℤ) (i : ℕ) : (padicValInt ℓ (u ^ i) : ℝ) = i * padicValInt ℓ u := by
  have := Fact.mk ℓ.2
  rw [padicValInt, Int.natAbs_pow, padicValNat.pow, Nat.cast_mul, padicValInt]

include hu

theorem integral_matrix_average_bound (Γ : A.M.Sub (Fin e)) (hlg : Fin_101.eta_100 (prime_degree_bounds_map_cast_int_matrix (ev u e) Γ) = Fin_101.eta_100 (prime_degree_bounds_map_cast_int_matrix (ev 0 e) Γ)) (n : ℕ) :
    (A.pl ℓ).T.rel (A.disjoint_average_norm_dist_bounds ℓ (prime_degree_bounds_map_cast_int_matrix (ev u e) Γ)) ((A.disjoint_average_norm_dist_bounds ℓ Γ).map (ev u e) ⊔
      (A.pl ℓ).T.exists_uniform_valuation_bound_of_is_algebraic (n * padicValInt ℓ u) (A.disjoint_average_norm_dist_bounds ℓ (prime_degree_bounds_map_cast_int_matrix (ev u e) Γ))) ≤ n * A.local_matrix_error ℓ (ev 0 e) Γ := by
  have hΓ := (A.prime_congruence_1 ℓ Γ).1
  refine (relative_measure_multiple_le (A.prime_congruence_1 ℓ _).1.1 ((A.pl ℓ).T.matrix_mem_1 _ _ hΓ.1) (Nat.cast_nonneg _) n).trans
    (mul_le_mul_right ?_ _)
  rw [relation_sup_eq (A.prime_congruence_1 ℓ _).1 (A.prime_congruence_1 ℓ (prime_degree_bounds_map_cast_int_matrix (ev 0 e) Γ)).1
    (by rw [(A.prime_congruence_1 ℓ _).2, (A.prime_congruence_1 ℓ _).2, hlg]) (A.local_subspace_map ℓ _ Γ) (A.local_subspace_map ℓ _ Γ) (Nat.cast_nonneg _)
    (le_antisymm (sup_le (map_le_sup_of_congruence (A.prime_condition_of_integral_family ℓ) hu (dvd_eval_sub_eval_zero u) hΓ.2.1) le_sup_right)
      (sup_le (map_le_sup_of_congruence (A.prime_condition_of_integral_family ℓ) hu (fun k i => dvd_sub_comm.1 (dvd_eval_sub_eval_zero u k i)) hΓ.2.1)
        le_sup_right))]
  exact (A.pl ℓ).T.rel_antitone_right_1 _ le_sup_left

theorem padic_scaling_bound {Γ : A.M.Sub (Fin e)} {H : A.M.Sub (Fin n)} (blo_104 : prime_degree_bounds_map_cast_int_matrix (trunc ℤ n e) Γ ≤ H) :
    (A.disjoint_average_norm_dist_bounds ℓ Γ).map (ev u e) ≤ (A.disjoint_average_norm_dist_bounds ℓ H).map (ev u n) ⊔
      (A.pl ℓ).T.exists_uniform_valuation_bound_of_is_algebraic (n * padicValInt ℓ u) ((A.pl ℓ).T.o.pow Unit) := by
  rw [← padic_val_int_pow_2]
  refine (map_le_sup_of_congruence (A.prime_condition_of_integral_family ℓ) (pow_ne_zero n hu) (pow_dvd_eval_sub_trunc u n) (A.prime_congruence_1 ℓ Γ).1.2.1).trans
    (sup_le_sup_right ?_ _)
  rw [← Sub.ring_map_comp_compatible]
  exact map_monomial_1 _ ((A.local_subspace_map ℓ _ Γ).trans ((A.disjoint_average_norm_dist_bounds ℓ).mono blo_104))

variable {U : ℕ → A.M.Sub Unit} (mono : Monotone U) (top : U n = ⊤) {𝔫 : (A.pl ℓ).T.Sub Unit}
  (h_loc_14661 : ∀ i : ℕ, (A.pl ℓ).T.exists_uniform_valuation_bound_of_is_algebraic (i * padicValInt ℓ u) (A.disjoint_average_norm_dist_bounds ℓ (U i)) ≤ 𝔫)
include mono top h_loc_14661

theorem monotone_submodule_family_bound {H : A.M.Sub (Fin n)} (hN : prime_degree_bounds_map_cast_int_matrix (shift n) H ≤ H) :
    (A.pl ℓ).T.rel ((A.disjoint_average_norm_dist_bounds ℓ H).map (ev u n)) 𝔫 +
      ENNReal.ofReal (padicValInt ℓ u * Fin_101.eta_100 (M := A.M) (H ⊓ deriv_eq_sum_of_weighted_sum fun j : Fin n => U j)) ≤
      ENNReal.ofReal (padicValInt ℓ u * Fin_101.eta_100 H) := by
  set F : ℕ → A.M.Sub (Fin n) := fun i => H ⊓ deriv_eq_sum_of_weighted_sum fun j : Fin n => U (j + i) with hF
  have last : F n = H := by
    have : (fun j : Fin n => U (j + n)) = fun _ => ⊤ := funext fun j => top_unique (top ▸ mono (Nat.le_add_left n j))
    simp only [hF, this, product_top_eq_top, inf_top_eq]
  have low : (A.pl ℓ).T.exists_uniform_valuation_bound_of_is_algebraic (padicValInt ℓ (u ^ n)) ((A.pl ℓ).T.o.pow Unit) ≤ 𝔫 := by
    rw [padic_val_int_pow_2, ← image_top_eq_power, ← top]
    exact h_loc_14661 n
  have h := relative_measure_chain_bound (H := fun i => A.disjoint_average_norm_dist_bounds ℓ (F i)) (Z := 𝔫.exi_108 (ev u n)) (q := padicValInt ℓ u)
    (fun i => (A.prime_congruence_1 ℓ _).1)
    (fun i => (A.disjoint_average_norm_dist_bounds ℓ).mono (inf_le_inf_left H (submodule_family_sum_mono fun j => mono (by omega)))) ?_ (Nat.cast_nonneg _)
    (fun i => ?_) n
  · rwa [(A.prime_congruence_1 ℓ _).2, (A.prime_congruence_1 ℓ _).2, last, ← RelativeSubmoduleMeasure.rel_map_eq_rel_preimage] at h
  ·
    refine ((A.disjoint_average_norm_dist_bounds ℓ).mono inf_le_right).trans (map_le_iff_le_comap_2.1 ?_)
    rw [projection_matrix_bound]
    refine inf_map_le_of_scalar_maps _ _ fun j => ?_
    rw [ev_apply_eq_ev_proj, A.exists_monic_annihilator_of_commute ℓ _ (A.prime_congruence_1 ℓ _).1.1 _ (pow_ne_zero _ hu), padic_val_int_pow_2]
    exact h_loc_14661 j
  ·
    have pure := (A.prime_congruence_1 ℓ (F (i + 1))).1
    rw [← A.exists_monic_annihilator_of_commute ℓ _ pure.1 u hu, ← add_sub_cancel (shift n) (u • 1)]
    refine (map_add_le_sup _ _ _).trans (sup_le_sup ((A.local_subspace_map ℓ _ _).trans ((A.disjoint_average_norm_dist_bounds ℓ).mono ?_)) (map_le_iff_le_comap_2.1 ?_))
    · refine (map_inf_le_1 _ _ _).trans (inf_le_inf hN ?_)
      rw [cast_shift_eq_coefficient_matrix]
      exact coefficient_matrix_le_shifted_sum U n i
    · rw [Sub.ring_map_comp_compatible]
      refine (map_le_sup_of_congruence (A.prime_condition_of_integral_family ℓ) (pow_ne_zero n hu) (pow_dvd_eval_shift u) pure.2.1).trans ?_
      rwa [map_zero_matrix, bot_sup_eq]

theorem truncation_bound_of_evaluation_rank_equality {Γ : A.M.Sub (Fin e)} (hlg : Fin_101.eta_100 (prime_degree_bounds_map_cast_int_matrix (ev u e) Γ) = Fin_101.eta_100 (prime_degree_bounds_map_cast_int_matrix (ev 0 e) Γ))
    {H : A.M.Sub (Fin n)} (blo_104 : prime_degree_bounds_map_cast_int_matrix (trunc ℤ n e) Γ ≤ H) (hN : prime_degree_bounds_map_cast_int_matrix (shift n) H ≤ H) :
    (A.pl ℓ).T.rel (A.disjoint_average_norm_dist_bounds ℓ (prime_degree_bounds_map_cast_int_matrix (ev u e) Γ)) 𝔫 +
      ENNReal.ofReal (padicValInt ℓ u * Fin_101.eta_100 (M := A.M) (H ⊓ deriv_eq_sum_of_weighted_sum fun j : Fin n => U j)) ≤
      n * A.local_matrix_error ℓ (ev 0 e) Γ + ENNReal.ofReal (padicValInt ℓ u * Fin_101.eta_100 H) := by
  have low : (A.pl ℓ).T.exists_uniform_valuation_bound_of_is_algebraic (n * padicValInt ℓ u) ((A.pl ℓ).T.o.pow Unit) ≤ 𝔫 := by
    rw [← image_top_eq_power, ← top]
    exact h_loc_14661 n
  have pure := (A.prime_congruence_1 ℓ (prime_degree_bounds_map_cast_int_matrix (ev u e) Γ)).1
  have mid : (A.disjoint_average_norm_dist_bounds ℓ Γ).map (ev u e) ⊔ (A.pl ℓ).T.exists_uniform_valuation_bound_of_is_algebraic (n * padicValInt ℓ u) (A.disjoint_average_norm_dist_bounds ℓ (prime_degree_bounds_map_cast_int_matrix (ev u e) Γ)) ≤
      (A.pl ℓ).T.exists_uniform_valuation_bound_of_is_algebraic (n * padicValInt ℓ u) ((A.pl ℓ).T.o.pow Unit) ⊔ (A.disjoint_average_norm_dist_bounds ℓ H).map (ev u n) :=
    sup_le ((padic_scaling_bound ℓ hu blo_104).trans_eq (sup_comm _ _))
      (((transform_le_transform_iff _ pure.1 origin_mem_unit_cone_1).2 pure.2.1).trans le_sup_left)
  have h₂ := (A.pl ℓ).T.rel_monotone_left mid 𝔫
  rw [RelativeSubmoduleMeasure.rel_sup_left_of_le _ low] at h₂
  refine (add_le_add (((A.pl ℓ).T.rel_triangle_1 _ _ 𝔫).trans (add_le_add (integral_matrix_average_bound ℓ hu Γ hlg n) h₂)) le_rfl).trans ?_
  rw [add_assoc]
  exact add_le_add le_rfl (monotone_submodule_family_bound ℓ hu mono top h_loc_14661 hN)

end Ari_102.PolynomialMatrixMethods
