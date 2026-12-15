module

public import P.AlgebraicIndependentOfAdjoinEqTop_M78089
import P.MulVecInjectiveOfDetNeZero_M50673
import P.HasSumLogPrimeMulValuation_M39212

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
open MetricCone Had_100
namespace DenseRationalPlaceSystem
variable {A : DenseRationalPlaceSystem} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] (ℓ : Nat.Primes)

open int_102 int_102.Sub

section Cast
variable (R : Type) [CommRing R]
omit [Fintype ι] in
private theorem map_int_cast_one_matrix [DecidableEq ι] : cast_int_matrix R (1 : Matrix ι ι ℤ) = 1 :=
  Matrix.map_one _ Int.cast_zero Int.cast_one
omit [Fintype ι] [Fintype μ] in
private theorem rat_cast_matrix_mul (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) : cast_int_matrix R (s * t) = cast_int_matrix R s * cast_int_matrix R t :=
  Matrix.map_mul (f := Int.castRingHom R)
omit [Fintype ι] [Fintype κ] in
private theorem cast_reindex_matrix (f : κ → ι) : cast_int_matrix R (reindex_matrix ℤ f) = reindex_matrix R f := map_reindex_matrix (Int.castRingHom R) f
omit [Fintype ι] [Fintype κ] in
private theorem cast_reindex_matrix_transpose (f : κ → ι) : cast_int_matrix R (reindex_matrix ℤ f).transpose = (reindex_matrix R f).transpose := by
  rw [← cast_reindex_matrix R]; rfl
omit [Fintype ι] [Fintype κ] in
private theorem reindexing_matrix_eq_symm (e : ι ≃ κ) : reindexing_matrix R e = reindex_matrix R e.symm := by
  ext k i
  by_cases h : e i = k <;> simp [reindexing_matrix, reindex_matrix, h, e.eq_symm_apply]
end Cast
private theorem arithmetic_action_mul_image (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : prime_degree_bounds_map_cast_int_matrix (s * t) S = prime_degree_bounds_map_cast_int_matrix s (prime_degree_bounds_map_cast_int_matrix t S) := by
  rw [prime_degree_bounds_map_cast_int_matrix, rat_cast_matrix_mul, ← Sub.ring_map_comp_compatible]
private theorem weighted_transform_eq_inf {K : Type} [Field K] {M : Fin_101.{0} K} (U : ι → M.Sub Unit) :
    weighted_atlas_transform.deriv_eq_sum_of_weighted_sum U = Finset.univ.inf fun j => (U j).exi_108 (reindex_matrix K fun _ => j) :=
  (Finset.inf_univ_eq_iInf _).symm

private theorem integral_factor_of_commuting_transform (S : A.M.Sub ι) : (A.pl ℓ).T.PrincipalPartBasis (A.disjoint_average_norm_dist_bounds ℓ S) := (A.prime_congruence_1 ℓ S).1
private theorem invariant_family_of_coefficient_bounds (S : A.M.Sub ι) : A.disjoint_average_norm_dist_bounds ℓ S ∈ (A.pl ℓ).T.C ι := (integral_factor_of_commuting_transform ℓ S).1
private theorem eventually_reflects_inclusion_of_fg (S : A.M.Sub ι) : A.disjoint_average_norm_dist_bounds ℓ S ≤ (A.pl ℓ).T.o.pow ι := (integral_factor_of_commuting_transform ℓ S).2.1
theorem image_top_eq_power : A.disjoint_average_norm_dist_bounds ℓ (⊤ : A.M.Sub ι) = (A.pl ℓ).T.o.pow ι := 
  polynomial_matrix_compatibility.principal_basis_unique (integral_factor_of_commuting_transform ℓ ⊤) polynomial_matrix_compatibility.principal_part_basis_pow (eventually_reflects_inclusion_of_fg ℓ ⊤) (by
    rw [(A.prime_congruence_1 ℓ ⊤).2, polynomial_matrix_compatibility.rank_pow_eq_card, Fin_101.rank_top_eq_card, A.mass, mul_one])
theorem local_image_bot : A.disjoint_average_norm_dist_bounds ℓ (⊥ : A.M.Sub ι) = ⊥ := 
  (polynomial_matrix_compatibility.principal_basis_unique polynomial_matrix_compatibility.bot_basis_and_rank (integral_factor_of_commuting_transform ℓ ⊥) bot_le (by rw [(A.prime_congruence_1 ℓ ⊥).2, polynomial_matrix_compatibility.minor_rank_bot, Fin_101.bottom_weight_eq_zero])).symm
theorem prime_map_inf (S S' : A.M.Sub ι) : A.disjoint_average_norm_dist_bounds ℓ (S ⊓ S') = A.disjoint_average_norm_dist_bounds ℓ S ⊓ A.disjoint_average_norm_dist_bounds ℓ S' := by
  classical
  simpa only [map_int_cast_one_matrix, comap_valuation_eq_one_iff_3] using A.local_lattice_map_eq_inf ℓ 1 S S'
theorem map_inf_int_matrix_ker (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : A.disjoint_average_norm_dist_bounds ℓ (local_bound_matrix_image t S) = A.disjoint_average_norm_dist_bounds ℓ S ⊓ int_102.Sub.exi_108 t ⊥ := by
  rw [A.local_lattice_map_eq_inf, local_image_bot]
private theorem power_inf_finite_bounds {J : Type} (s : Finset J) (t : J → Matrix κ ι ℤ) (S : J → A.M.Sub κ) :
    A.disjoint_average_norm_dist_bounds ℓ (s.inf fun j => (S j).exi_108 (cast_int_matrix ℚ (t j))) =
      (A.pl ℓ).T.o.pow ι ⊓ s.inf fun j => (A.disjoint_average_norm_dist_bounds ℓ (S j)).exi_108 (t j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using image_top_eq_power ℓ
  | insert j s _ ih =>
    rw [Finset.inf_insert, Finset.inf_insert, inf_comm, A.local_lattice_map_eq_inf, ih, inf_assoc, inf_comm (s.inf _)]
theorem weighted_product_comparison_1 {J : Type} [Fintype J] (S : J → A.M.Sub ι) :
    A.disjoint_average_norm_dist_bounds ℓ (int_102.Sub.wei_100 S : A.M.Sub (ι × J)) = int_102.Sub.wei_100 fun j => A.disjoint_average_norm_dist_bounds ℓ (S j) := by
  have h := power_inf_finite_bounds ℓ Finset.univ (fun j => reindex_matrix ℤ fun i : ι => (i, j)) S
  simp only [cast_reindex_matrix, ← coordinate_inf_eq] at h
  rw [h, inf_eq_right]
  exact fun x hx => aeval_mem_submodule_pow.2 fun p => aeval_mem_submodule_pow.1 (eventually_reflects_inclusion_of_fg ℓ (S p.2) (mem_weighted_product_iff.1 hx p.2)) p.1
open Classical in
theorem projection_matrix_bound (U : ι → A.M.Sub Unit) : A.disjoint_average_norm_dist_bounds ℓ (weighted_atlas_transform.deriv_eq_sum_of_weighted_sum U) =
    Finset.univ.inf fun j => (A.disjoint_average_norm_dist_bounds ℓ (U j)).exi_108 fun (_ : Unit) i => if i = j then 1 else 0 := by
  have h := power_inf_finite_bounds ℓ Finset.univ (fun j : ι => reindex_matrix ℤ fun _ : Unit => j) U
  simp only [cast_reindex_matrix] at h
  rw [weighted_transform_eq_inf, h]
  refine inf_eq_right.2 fun x hx => aeval_mem_submodule_pow.2 fun j => ?_
  have := eventually_reflects_inclusion_of_fg ℓ (U j) (mem_reindex_comap_iff.1 (mem_finset_inf_iff.1 hx j (Finset.mem_univ j)))
  rwa [pow_unit_1] at this
theorem map_split_matrix_image [DecidableEq ι] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} (h : s * t = 1) (S : A.M.Sub ι) :
    A.disjoint_average_norm_dist_bounds ℓ (prime_degree_bounds_map_cast_int_matrix t S) = (A.disjoint_average_norm_dist_bounds ℓ S).map t := by
  classical
  refine le_antisymm ?_ (A.local_subspace_map ℓ t S)
  have h' : cast_int_matrix ℚ s * cast_int_matrix ℚ t = 1 := by rw [← rat_cast_matrix_mul, h, map_int_cast_one_matrix]
  have e : (1 - cast_int_matrix ℚ t * cast_int_matrix ℚ s) = cast_int_matrix ℚ (1 - t * s) := by
    rw [← rat_cast_matrix_mul, ← map_int_cast_one_matrix ℚ]
    exact (Matrix.map_sub _ Int.cast_sub _ _).symm
  rw [prime_degree_bounds_map_cast_int_matrix, matrix_kernel_intersection_formula h', matrix_kernel_intersection_formula h, A.local_lattice_map_eq_inf, e, ← top_inf_eq (Sub.exi_108 _ ⊥), map_inf_int_matrix_ker]
  exact inf_le_inf_right _ inf_le_right
theorem relative_value_map_bound (t : Matrix κ ι ℤ) (S : A.M.Sub ι) {ϑ : ℝ} (h : 0 ≤ ϑ) :
    (A.pl ℓ).T.rel ((A.disjoint_average_norm_dist_bounds ℓ S).map t) ((A.pl ℓ).T.exists_uniform_valuation_bound_of_is_algebraic ϑ ((A.disjoint_average_norm_dist_bounds ℓ S).map t)) =
      ENNReal.ofReal (ϑ * Fin_101.eta_100 (prime_degree_bounds_map_cast_int_matrix t S)) := by
  have e := polynomial_matrix_compatibility.matrix_kernel_intersection_measure t (integral_factor_of_commuting_transform ℓ S) (map_inf_int_matrix_ker ℓ t S ▸ integral_factor_of_commuting_transform ℓ (local_bound_matrix_image t S)) h
  rw [← map_inf_int_matrix_ker, (A.prime_congruence_1 ℓ S).2, (A.prime_congruence_1 ℓ _).2, Fin_101.weight_eq_map_add_inf_ker (cast_int_matrix ℚ t) S, mul_add,
    ENNReal.ofReal_add (mul_nonneg h (Fin_101.subspace_measure_nonneg_1 _)) (mul_nonneg h (Fin_101.subspace_measure_nonneg_1 _))] at e
  exact (ENNReal.add_left_inj ENNReal.ofReal_ne_top).1 e
theorem local_matrix_error_mul [DecidableEq ι] {p : Matrix ι ι ℤ} (hp : p.det ≠ 0) {t : Matrix ι κ ℤ} {S : A.M.Sub κ}
    (hS : prime_degree_bounds_map_cast_int_matrix t S = ⊤) :
    A.local_matrix_error ℓ (p * t) S = A.local_matrix_error ℓ t S + (padicValInt ℓ p.det : ℕ) := by
  have hq : IsUnit (cast_int_matrix ℚ p).det := by
    rw [cast_int_matrix, ← Int.cast_det]
    exact (Int.cast_ne_zero.2 hp).isUnit
  have hS' : prime_degree_bounds_map_cast_int_matrix (p * t) S = ⊤ := by
    rw [arithmetic_action_mul_image, hS]
    exact Sub.map_top_of_right_inverse (Matrix.mul_nonsing_inv _ hq)
  have hle : (A.disjoint_average_norm_dist_bounds ℓ S).map t ≤ (A.pl ℓ).T.o.pow ι := (A.local_subspace_map ℓ t S).trans (eventually_reflects_inclusion_of_fg ℓ _)
  unfold prime_degree_bounds_map_cast_int_matrix at hS hS'
  rw [local_matrix_error, local_matrix_error, hS, hS', image_top_eq_power, ← Sub.ring_map_comp_compatible,
    polynomial_matrix_compatibility.relation_map_eq A ℓ hp ((A.pl ℓ).T.matrix_mem_1 t _ (invariant_family_of_coefficient_bounds ℓ S)) hle, polynomial_matrix_compatibility.rel_map_eq_padic_val_det A ℓ hp, add_comm]

theorem matrix_defect_eq_zero_of_left_inverse [DecidableEq ι] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} (h : s * t = 1) (S : A.M.Sub ι) :
    A.local_matrix_error ℓ t S = 0 := 
  (A.pl ℓ).T.ree_100 (map_split_matrix_image ℓ h S).le
theorem auxiliary_space_error_bound (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    A.local_matrix_error ℓ (s * t) S + (A.pl ℓ).T.rel (A.disjoint_average_norm_dist_bounds ℓ (local_bound_matrix_image s (prime_degree_bounds_map_cast_int_matrix t S))) ((A.disjoint_average_norm_dist_bounds ℓ (local_bound_matrix_image (s * t) S)).map t) =
      A.local_matrix_error ℓ s (prime_degree_bounds_map_cast_int_matrix t S) + A.local_matrix_error ℓ t S := by
  have hXY : (A.disjoint_average_norm_dist_bounds ℓ S).map t ≤ A.disjoint_average_norm_dist_bounds ℓ (prime_degree_bounds_map_cast_int_matrix t S) := A.local_subspace_map ℓ t S
  have hK : A.disjoint_average_norm_dist_bounds ℓ (prime_degree_bounds_map_cast_int_matrix t S) ⊓ Sub.exi_108 s ⊥ ⊓ (A.disjoint_average_norm_dist_bounds ℓ S).map t = (A.disjoint_average_norm_dist_bounds ℓ S ⊓ Sub.exi_108 (s * t) ⊥).map t := by
    rw [← Sub.matrix_pullback_comp, map_inf_comap, inf_right_comm, inf_eq_right.2 hXY]
  have h₁ : A.local_matrix_error ℓ (s * t) S = A.local_matrix_error ℓ s (prime_degree_bounds_map_cast_int_matrix t S) +
      (A.pl ℓ).T.rel ((A.disjoint_average_norm_dist_bounds ℓ (prime_degree_bounds_map_cast_int_matrix t S)).map s) (((A.disjoint_average_norm_dist_bounds ℓ S).map t).map s) := by
    rw [local_matrix_error, rat_cast_matrix_mul, ← Sub.ring_map_comp_compatible, ← Sub.ring_map_comp_compatible]
    exact (A.pl ℓ).T.rel_add (Sub.map_monomial_1 s hXY) (A.local_subspace_map ℓ s (prime_degree_bounds_map_cast_int_matrix t S))
  have h₂ := (A.pl ℓ).T.rel_eq_map_add_kernel s hXY
  rw [← (A.pl ℓ).T.rel_inf_right (_ ⊓ _), hK] at h₂
  rw [h₁, map_inf_int_matrix_ker, map_inf_int_matrix_ker, add_assoc, ← h₂]
  rfl
theorem local_matrix_error_mul_le (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    A.local_matrix_error ℓ (s * t) S ≤ A.local_matrix_error ℓ s (prime_degree_bounds_map_cast_int_matrix t S) + A.local_matrix_error ℓ t S := 
  le_self_add.trans (auxiliary_space_error_bound ℓ s t S).le
theorem local_matrix_error_smul {q : ℤ} (hq : q ≠ 0) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    A.local_matrix_error ℓ (q • t) S = A.local_matrix_error ℓ t S + ENNReal.ofReal (padicValInt ℓ q * Fin_101.eta_100 (prime_degree_bounds_map_cast_int_matrix t S)) := by
  classical
  have e : cast_int_matrix ℚ (q • t) = (q : ℚ) • cast_int_matrix ℚ t := by ext; simp
  have hC := (A.pl ℓ).T.matrix_mem_1 t _ (invariant_family_of_coefficient_bounds ℓ S)
  have e' : (A.disjoint_average_norm_dist_bounds ℓ S).map (q • t) = (A.pl ℓ).T.exists_uniform_valuation_bound_of_is_algebraic (padicValInt ℓ q) ((A.disjoint_average_norm_dist_bounds ℓ S).map t) := by
    rw [← A.exists_monic_annihilator_of_commute ℓ _ hC q hq, Sub.ring_map_comp_compatible, Matrix.smul_mul, Matrix.one_mul]
  rw [local_matrix_error, e, map_unit_smul (Int.cast_ne_zero.2 hq).isUnit,
    (A.pl ℓ).T.rel_add (map_smul_le q t _) (A.local_subspace_map ℓ t S), e', relative_value_map_bound ℓ t S (Nat.cast_nonneg _), local_matrix_error]
theorem local_matrix_error_block_add {ι' κ' : Type} [Fintype ι'] [Fintype κ'] (t : Matrix κ ι ℤ) (t' : Matrix κ' ι' ℤ)
    (S : A.M.Sub ι) (S' : A.M.Sub ι') :
    A.local_matrix_error ℓ (Matrix.fromBlocks t 0 0 t') (is_big_o_finset_sum S S') = A.local_matrix_error ℓ t S + A.local_matrix_error ℓ t' S' := by
  have e : cast_int_matrix ℚ (Matrix.fromBlocks t 0 0 t') = Matrix.fromBlocks (cast_int_matrix ℚ t) 0 0 (cast_int_matrix ℚ t') := by
    simp [cast_int_matrix, Matrix.fromBlocks_map]
  rw [local_matrix_error, e, map_sum_index_block_diagonal, A.prime_comparison_eq, A.prime_comparison_eq, map_sum_index_block_diagonal, RelativeSubmoduleMeasure.relative_sum_index, local_matrix_error, local_matrix_error]
theorem local_matrix_error_reindex {ι' κ' : Type} [Fintype ι'] [Fintype κ'] (e : ι ≃ ι') (f : κ ≃ κ') (t : Matrix κ ι ℤ)
    (S : A.M.Sub ι) : A.local_matrix_error ℓ (t.submatrix f.symm e.symm) (exists_perm_iff_constant_on_classes e S) = A.local_matrix_error ℓ t S := by
  classical
  have he : reindex_matrix ℤ e * reindex_matrix ℤ e.symm = 1 := by ext; simp [row_selection_mul, reindex_matrix, Matrix.one_apply, eq_comm]
  have hf : reindex_matrix ℤ f * reindex_matrix ℤ f.symm = 1 := by ext; simp [row_selection_mul, reindex_matrix, Matrix.one_apply, eq_comm]
  have hc : t.submatrix f.symm e.symm * reindex_matrix ℤ e.symm = reindex_matrix ℤ f.symm * t := by
    rw [row_selection_mul f.symm]
    ext; simp [reindex_matrix, Matrix.mul_apply, Equiv.eq_symm_apply, @eq_comm _ (e _)]
  have h₁ : prime_degree_bounds_map_cast_int_matrix (t.submatrix f.symm e.symm) (prime_degree_bounds_map_cast_int_matrix (reindex_matrix ℤ e.symm) S) = prime_degree_bounds_map_cast_int_matrix (reindex_matrix ℤ f.symm) (prime_degree_bounds_map_cast_int_matrix t S) := by
    rw [← arithmetic_action_mul_image, hc, arithmetic_action_mul_image]
  have h₂ := map_split_matrix_image ℓ he S
  have h₃ := map_split_matrix_image ℓ hf (prime_degree_bounds_map_cast_int_matrix t S)
  unfold prime_degree_bounds_map_cast_int_matrix at h₁ h₂ h₃
  rw [local_matrix_error, exists_perm_iff_constant_on_classes, reindexing_matrix_eq_symm, ← cast_reindex_matrix, h₁, h₂, h₃, Sub.ring_map_comp_compatible, hc, ← Sub.ring_map_comp_compatible, RelativeSubmoduleMeasure.mapped_relation_eq_base _ hf,
    local_matrix_error]
theorem local_matrix_error_invariant (g : configuration_permutation_subgroup prime_measure_index) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    A.local_matrix_error ℓ t ((A.act.hom g).app ι S) = A.local_matrix_error ℓ t S := by
  rw [local_matrix_error, ← (A.act.hom g).map_polynomial_action, ← A.finite_set_identity_at_prime, ← A.finite_set_identity_at_prime, ← (A.exists_universal_polynomial_system ℓ).map g t _ (invariant_family_of_coefficient_bounds ℓ S),
    (A.exists_universal_polynomial_system ℓ).rel g _ (invariant_family_of_coefficient_bounds ℓ _) _ ((A.pl ℓ).T.matrix_mem_1 t _ (invariant_family_of_coefficient_bounds ℓ S)), local_matrix_error]
theorem discrepancy_eq_block_weight [DecidableEq ι] (S S' : A.M.Sub ι) :
    A.prime_local_discrepancy ℓ S S' = A.prime_subspace_weight ℓ (Matrix.fromCols (1 : Matrix ι ι ℤ) 1) (is_big_o_finset_sum S S') := by
  have e : cast_int_matrix ℚ (Matrix.fromCols (1 : Matrix ι ι ℤ) (1 : Matrix ι ι ℤ)) = Matrix.fromCols 1 1 := by
    rw [cast_int_matrix, Matrix.fromCols_map, ← cast_int_matrix, map_int_cast_one_matrix]
  rw [prime_subspace_weight, e, map_sum_index_from_cols, A.prime_comparison_eq, map_sum_index_from_cols, prime_local_discrepancy]
  simp only [Sub.map_one_1]
theorem matrix_weight_eq_to_real (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : A.prime_subspace_weight ℓ t S = (A.local_matrix_error ℓ t S).toReal := rfl
theorem prime_bound_sum_ne_top {t : Matrix κ ι ℤ} {S : A.M.Sub ι} (h : A.matrix_subspace_measure t S ≠ ∞) : A.local_matrix_error ℓ t S ≠ ∞ := by
  have hℓ : ENNReal.ofReal (Real.log ℓ) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (Real.log_pos (by exact_mod_cast ℓ.2.one_lt))).ne'
  intro htop
  exact ENNReal.ne_top_of_tsum_ne_top h ℓ (by rw [htop, ENNReal.mul_top hℓ])
private theorem to_real_log_mul_local_error (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    (ENNReal.ofReal (Real.log ℓ) * A.local_matrix_error ℓ t S).toReal = Real.log ℓ * A.prime_subspace_weight ℓ t S := by
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.log_natCast_nonneg _), matrix_weight_eq_to_real]
theorem local_component_eq_to_real {t : Matrix κ ι ℤ} {S : A.M.Sub ι} (h : A.matrix_subspace_measure t S ≠ ∞) : A.local_component_lifting t S = (A.matrix_subspace_measure t S).toReal := by
  rw [matrix_subspace_measure, ENNReal.tsum_toReal_eq (ENNReal.ne_top_of_tsum_ne_top h), local_component_lifting]
  simp only [to_real_log_mul_local_error]
theorem summable_log_prime_matrix_measure {t : Matrix κ ι ℤ} {S : A.M.Sub ι} (h : A.matrix_subspace_measure t S ≠ ∞) :
    Summable fun ℓ : Nat.Primes => Real.log ℓ * A.prime_subspace_weight ℓ t S := by
  simpa only [to_real_log_mul_local_error] using ENNReal.summable_toReal h
theorem auxiliary_space_log_estimate {q : ℤ} (hq : q ≠ 0) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    A.matrix_subspace_measure (q • t) S = A.matrix_subspace_measure t S + ENNReal.ofReal (Fin_101.eta_100 (prime_degree_bounds_map_cast_int_matrix t S) * Real.log |(q : ℝ)|) := by
  have hsum := (has_sum_log_prime_mul_valuation q).mul_left (Fin_101.eta_100 (prime_degree_bounds_map_cast_int_matrix t S))
  have hpos : ∀ ℓ : Nat.Primes, 0 ≤ Fin_101.eta_100 (prime_degree_bounds_map_cast_int_matrix t S) * (Real.log ℓ * padicValInt ℓ q) := fun ℓ =>
    mul_nonneg (Fin_101.subspace_measure_nonneg_1 _) (mul_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _))
  rw [← hsum.tsum_eq, ENNReal.ofReal_tsum_of_nonneg hpos hsum.summable, matrix_subspace_measure, matrix_subspace_measure, ← ENNReal.tsum_add]
  refine tsum_congr fun ℓ => ?_
  rw [local_matrix_error_smul ℓ hq, mul_add, ← ENNReal.ofReal_mul (Real.log_natCast_nonneg _)]
  congr 2
  ring

variable (P : Nat.Primes)
theorem red_top : A.red P (⊤ : A.M.Sub ι) = ⊤ := 
  Fin_101.eq_of_le_of_rank_ge le_top (by rw [A.eventually_exists_bounded_ratio_multiplier_1, Fin_101.rank_top_eq_card, Fin_101.rank_top_eq_card, A.mass, (A.res P).mass])
theorem reduction_bot_1 : A.red P (⊥ : A.M.Sub ι) = ⊥ := 
  (Fin_101.eq_of_le_of_rank_ge bot_le (by rw [A.eventually_exists_bounded_ratio_multiplier_1, Fin_101.bottom_weight_eq_zero, Fin_101.bottom_weight_eq_zero])).symm
private theorem map_reduction_le_reduction_map {t : Matrix κ ι ℤ} {S : A.M.Sub ι} {S' : A.M.Sub κ} (h : S.map (cast_int_matrix ℚ t) ≤ S') :
    (A.red P S).map (cast_int_matrix _ t) ≤ A.red P S' := (A.relation_bound_map_int_matrix P t S).1.trans ((A.red P).monotone h)
theorem derivative_sum_reduction (U : ι → A.M.Sub Unit) : A.red P (weighted_atlas_transform.deriv_eq_sum_of_weighted_sum U) = weighted_atlas_transform.deriv_eq_sum_of_weighted_sum fun j => A.red P (U j) := by
  classical
  rw [weighted_transform_eq_inf, weighted_transform_eq_inf]
  refine le_antisymm (Finset.le_inf fun j hj => ?_) (inf_matrix_bounds_le _ _ (sum_transpose_reindex_mul_reindex _ ι) fun j => ?_)
  · rw [← cast_reindex_matrix]
    exact map_le_iff_le_comap_1.1 (map_reduction_le_reduction_map P (map_le_iff_le_comap_1.2 (cast_reindex_matrix ℚ _ ▸ Finset.inf_le hj)))
  · rw [← cast_reindex_matrix_transpose]
    exact map_reduction_le_reduction_map P (cast_reindex_matrix_transpose ℚ _ ▸ matrix_map_inf U j)
theorem reduction_weighted_product {J : Type} [Fintype J] (S : J → A.M.Sub ι) :
    A.red P (int_102.Sub.wei_100 S : A.M.Sub (ι × J)) = int_102.Sub.wei_100 fun j => A.red P (S j) := by
  classical
  rw [coordinate_inf_eq fun j => A.red P (S j)]
  refine le_antisymm (Finset.le_inf fun j hj => ?_) (inf_matrix_bounds_le _ _ (reindex_transpose_mul_self _ ι J) fun j => ?_)
  · rw [← cast_reindex_matrix, coordinate_inf_eq]
    exact map_le_iff_le_comap_1.1 (map_reduction_le_reduction_map P (map_le_iff_le_comap_1.2 (cast_reindex_matrix ℚ _ ▸ Finset.inf_le hj)))
  · rw [← cast_reindex_matrix_transpose]
    exact map_reduction_le_reduction_map P (cast_reindex_matrix_transpose ℚ _ ▸ map_transpose_le_coordinate_product S j)
theorem bound_after_specialization (t : Matrix κ ι ℤ) (S : A.M.Sub ι) (S' : A.M.Sub κ) :
    A.red P (S ⊓ S'.exi_108 (cast_int_matrix ℚ t)) ≤ A.red P S ⊓ (A.red P S').exi_108 (cast_int_matrix _ t) := 
  le_inf ((A.red P).monotone inf_le_left)
    (map_le_iff_le_comap_1.1 (map_reduction_le_reduction_map P (map_le_iff_le_comap_1.2 inf_le_right)))
theorem controlled_product_of_finite_local_error (t : Matrix κ ι ℤ) (S : A.M.Sub ι) (X : (A.res P).M.Sub ι) (h : A.local_matrix_error P t S ≠ ∞) :
    Con_101.is_term_conditional_prod (A.red P (prime_degree_bounds_map_cast_int_matrix t S)) (X.map (cast_int_matrix _ t) : (A.res P).M.Sub κ) +
      Con_101.is_term_conditional_prod (A.red P (local_bound_matrix_image t S)) (X ⊓ int_102.Sub.exi_108 (cast_int_matrix _ t) ⊥) ≤
    Con_101.is_term_conditional_prod (A.red P S) X + 2 * A.prime_subspace_weight P t S := by
  obtain ⟨hle, hrel⟩ := A.relation_bound_map_int_matrix P t S
  have exists_det_difference_representation : A.red P (local_bound_matrix_image t S) ≤ A.red P S ⊓ Sub.exi_108 (cast_int_matrix _ t) ⊥ := reduction_bot_1 (ι := κ) P ▸ bound_after_specialization P t S ⊥
  have h₁ : Con_101.is_term_conditional_prod (A.red P (prime_degree_bounds_map_cast_int_matrix t S)) ((A.red P S).map (cast_int_matrix _ t) : (A.res P).M.Sub κ) ≤ A.prime_subspace_weight P t S := by
    rw [Fin_101.relative_value_eq_sub_of_le hle, ← Fin_101.relative_rank_eq_sub hle]
    exact ENNReal.toReal_mono h hrel
  have h₂ : Con_101.is_term_conditional_prod (A.red P (local_bound_matrix_image t S)) (A.red P S ⊓ Sub.exi_108 (cast_int_matrix _ t) ⊥) =
      Con_101.is_term_conditional_prod (A.red P (prime_degree_bounds_map_cast_int_matrix t S)) ((A.red P S).map (cast_int_matrix _ t) : (A.res P).M.Sub κ) := by
    have e := Fin_101.weight_eq_map_add_inf_ker (cast_int_matrix ℚ t) S
    have e' := Fin_101.weight_eq_map_add_inf_ker (cast_int_matrix _ t) (A.red P S)
    rw [Con_101.controlled_product_with_indicator_comm, Fin_101.relative_value_eq_sub_of_le exists_det_difference_representation, Fin_101.relative_value_eq_sub_of_le hle, A.eventually_exists_bounded_ratio_multiplier_1, A.eventually_exists_bounded_ratio_multiplier_1]
    rw [A.eventually_exists_bounded_ratio_multiplier_1] at e'
    linarith
  have h₃ := Fin_101.matrix_map_controlled_product (cast_int_matrix _ t) (A.red P S) X
  have h₄ := Con_101.symm_rel_triangle (A.red P (prime_degree_bounds_map_cast_int_matrix t S)) ((A.red P S).map (cast_int_matrix _ t) : (A.res P).M.Sub κ)
    (X.map (cast_int_matrix _ t))
  have h₅ := Con_101.symm_rel_triangle (A.red P (local_bound_matrix_image t S)) (A.red P S ⊓ Sub.exi_108 (cast_int_matrix _ t) ⊥)
    (X ⊓ Sub.exi_108 (cast_int_matrix _ t) ⊥)
  linarith

end DenseRationalPlaceSystem
end Ari_102
