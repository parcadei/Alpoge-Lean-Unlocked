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
private theorem rat_cast_matrix_mul (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) :
    cast_int_matrix R (s * t) = cast_int_matrix R s * cast_int_matrix R t :=
  Matrix.map_mul (f := Int.castRingHom R)
omit [Fintype ι] [Fintype κ] [Fintype μ] in
private theorem cast_int_matrix_from_cols_1 (s : Matrix ι κ ℤ) (t : Matrix ι μ ℤ) :
    cast_int_matrix R (Matrix.fromCols s t) = Matrix.fromCols (cast_int_matrix R s) (cast_int_matrix R t) := by
  ext i (j | j) <;> rfl
omit [Fintype ι] [Fintype κ] in
private theorem cast_block_diagonal {ι' κ' : Type} (s : Matrix κ ι ℤ) (t : Matrix κ' ι' ℤ) :
    cast_int_matrix R (Matrix.fromBlocks s 0 0 t) = Matrix.fromBlocks (cast_int_matrix R s) 0 0 (cast_int_matrix R t) := by
  ext (i | i) (j | j) <;> simp [cast_int_matrix]
end Cast

private theorem arithmetic_action_mul_image (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    prime_degree_bounds_map_cast_int_matrix (s * t) S = prime_degree_bounds_map_cast_int_matrix s (prime_degree_bounds_map_cast_int_matrix t S) := by
  simp only [prime_degree_bounds_map_cast_int_matrix, rat_cast_matrix_mul, int_102.Sub.ring_map_comp_compatible]
private theorem weighted_transform_eq_inf {K : Type} [Field K] {M : Fin_101.{0} K} (U : ι → M.Sub Unit) :
    weighted_atlas_transform.deriv_eq_sum_of_weighted_sum U = Finset.univ.inf fun j => (U j).exi_108 (cast_int_matrix K (reindex_matrix ℤ fun _ : Unit => j)) := by
  simp only [cast_int_matrix, ← Int.coe_castRingHom, map_reindex_matrix, Finset.inf_univ_eq_iInf]
  rfl
private theorem coordinate_product_eq_inf {K : Type} [Field K] {M : Fin_101.{0} K} {J : Type} [Fintype J] (X : J → M.Sub ι) :
    int_102.Sub.wei_100 X = Finset.univ.inf fun j => (X j).exi_108 (cast_int_matrix K (reindex_matrix ℤ fun i : ι => (i, j))) := by
  rw [coordinate_inf_eq X]
  simp only [cast_int_matrix, ← Int.coe_castRingHom, map_reindex_matrix]
private theorem coordinate_submodule_preimage {K : Type} [Field K] {M : Fin_101.{0} K} [DecidableEq ι] (U : ι → M.Sub Unit)
    (j : ι) :
    (U j).map (reindex_matrix K fun _ : Unit => j).transpose ≤
      Finset.univ.inf fun k => (U k).exi_108 (reindex_matrix K fun _ : Unit => k) := by
  rintro _ ⟨x, hx, rfl⟩
  refine mem_finset_inf_iff.2 fun k _ => mem_reindex_comap_iff.2 ?_
  by_cases h : k = j
  · subst h
    simpa [binary_map_apply_eq_sum, reindex_matrix] using hx
  · simp only [binary_map_apply_eq_sum, reindex_matrix, Matrix.transpose_apply, h, ite_false, _root_.zero_smul,
      Finset.sum_const_zero]
    exact (U k).1.zero_mem
private theorem power_inf_finite_bounds {J : Type} (s : Finset J) (t : J → Matrix κ ι ℤ) (S : J → A.M.Sub κ) :
    A.disjoint_average_norm_dist_bounds ℓ (s.inf fun j => (S j).exi_108 (cast_int_matrix ℚ (t j))) =
      (A.pl ℓ).T.o.pow ι ⊓ s.inf fun j => (A.disjoint_average_norm_dist_bounds ℓ (S j)).exi_108 (t j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.inf_empty, Finset.inf_empty, inf_top_eq]
    exact (A.prime_measure_data_1 ℓ).image_top_eq_power A.mass
  | insert j s hj ih =>
    rw [Finset.inf_insert, Finset.inf_insert, inf_comm, A.local_lattice_map_eq_inf, ih]
    ac_rfl
theorem image_top_eq_power : A.disjoint_average_norm_dist_bounds ℓ (⊤ : A.M.Sub ι) = (A.pl ℓ).T.o.pow ι :=
  (A.prime_measure_data_1 ℓ).image_top_eq_power A.mass
theorem local_image_bot : A.disjoint_average_norm_dist_bounds ℓ (⊥ : A.M.Sub ι) = ⊥ :=
  (A.prime_measure_data_1 ℓ).local_image_bot
theorem prime_map_inf (S S' : A.M.Sub ι) : A.disjoint_average_norm_dist_bounds ℓ (S ⊓ S') = A.disjoint_average_norm_dist_bounds ℓ S ⊓ A.disjoint_average_norm_dist_bounds ℓ S' :=
  (A.prime_measure_data_1 ℓ).prime_map_inf S S'
theorem map_inf_int_matrix_ker (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : A.disjoint_average_norm_dist_bounds ℓ (local_bound_matrix_image t S) = A.disjoint_average_norm_dist_bounds ℓ S ⊓ int_102.Sub.exi_108 t ⊥ := by
  change A.disjoint_average_norm_dist_bounds ℓ (S ⊓ int_102.Sub.exi_108 (cast_int_matrix ℚ t) ⊥) = _
  rw [A.local_lattice_map_eq_inf, local_image_bot]
theorem weighted_product_comparison_1 {J : Type} [Fintype J] (S : J → A.M.Sub ι) :
    A.disjoint_average_norm_dist_bounds ℓ (int_102.Sub.wei_100 S : A.M.Sub (ι × J)) = int_102.Sub.wei_100 fun j => A.disjoint_average_norm_dist_bounds ℓ (S j) := by
  classical
  rw [coordinate_product_eq_inf, power_inf_finite_bounds, coordinate_inf_eq]
  refine inf_eq_right.2 fun x hx => aeval_mem_submodule_pow.2 fun p => ?_
  have hj := mem_reindex_comap_iff.mp ((mem_finset_inf_iff.mp hx) p.2 (Finset.mem_univ _))
  exact aeval_mem_submodule_pow.1 ((A.prime_congruence_1 ℓ (S p.2)).1.2.1 hj) p.1
open Classical in
theorem projection_matrix_bound (U : ι → A.M.Sub Unit) : A.disjoint_average_norm_dist_bounds ℓ (weighted_atlas_transform.deriv_eq_sum_of_weighted_sum U) =
    Finset.univ.inf fun j => (A.disjoint_average_norm_dist_bounds ℓ (U j)).exi_108 fun (_ : Unit) i => if i = j then 1 else 0 := by
  rw [weighted_transform_eq_inf, power_inf_finite_bounds]
  refine inf_eq_right.2 fun x hx => aeval_mem_submodule_pow.2 fun j => ?_
  have hj := mem_reindex_comap_iff.mp ((mem_finset_inf_iff.mp hx) j (Finset.mem_univ j))
  exact aeval_mem_submodule_pow.1 ((A.prime_congruence_1 ℓ (U j)).1.2.1 hj) ()
theorem map_split_matrix_image [DecidableEq ι] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} (h : s * t = 1) (S : A.M.Sub ι) :
    A.disjoint_average_norm_dist_bounds ℓ (prime_degree_bounds_map_cast_int_matrix t S) = (A.disjoint_average_norm_dist_bounds ℓ S).map t := by
  classical
  refine le_antisymm ?_ (A.local_subspace_map ℓ t S)
  have hq : cast_int_matrix ℚ s * cast_int_matrix ℚ t = 1 := by
    rw [← rat_cast_matrix_mul, h, map_int_cast_one_matrix]
  have hsub : (1 : Matrix κ κ ℚ) - cast_int_matrix ℚ t * cast_int_matrix ℚ s = cast_int_matrix ℚ (1 - t * s) := by
    rw [show cast_int_matrix ℚ (1 - t * s) = cast_int_matrix ℚ 1 - cast_int_matrix ℚ (t * s) from
      Matrix.map_sub _ (fun a b => Int.cast_sub a b) _ _, rat_cast_matrix_mul,
      map_int_cast_one_matrix]
  have e : prime_degree_bounds_map_cast_int_matrix t S = ((⊤ : A.M.Sub κ) ⊓ exi_108 (cast_int_matrix ℚ s) S) ⊓ exi_108 (cast_int_matrix ℚ (1 - t * s)) ⊥ := by
    change map (cast_int_matrix ℚ t) S = _
    rw [matrix_kernel_intersection_formula hq, hsub, top_inf_eq, inf_comm]
  rw [e, A.local_lattice_map_eq_inf, A.local_lattice_map_eq_inf, local_image_bot, matrix_kernel_intersection_formula h]
  exact le_inf inf_le_right (inf_le_left.trans inf_le_right)
theorem relative_value_map_bound (t : Matrix κ ι ℤ) (S : A.M.Sub ι) {ϑ : ℝ} (h : 0 ≤ ϑ) :
    (A.pl ℓ).T.rel ((A.disjoint_average_norm_dist_bounds ℓ S).map t) ((A.pl ℓ).T.exists_uniform_valuation_bound_of_is_algebraic ϑ ((A.disjoint_average_norm_dist_bounds ℓ S).map t)) =
      ENNReal.ofReal (ϑ * Fin_101.eta_100 (prime_degree_bounds_map_cast_int_matrix t S)) := by
  have hX := A.prime_congruence_1 ℓ S
  have hK := A.prime_congruence_1 ℓ (local_bound_matrix_image t S)
  rw [map_inf_int_matrix_ker] at hK
  have e := polynomial_matrix_compatibility.matrix_kernel_intersection_measure t hX.1 hK.1 h
  rw [hK.2, hX.2, Fin_101.weight_eq_map_add_inf_ker (cast_int_matrix ℚ t) S, mul_add,
    ENNReal.ofReal_add (mul_nonneg h (Fin_101.subspace_measure_nonneg_1 _)) (mul_nonneg h (Fin_101.subspace_measure_nonneg_1 _))] at e
  exact (ENNReal.add_left_inj ENNReal.ofReal_ne_top).1 e
theorem local_matrix_error_mul [DecidableEq ι] {p : Matrix ι ι ℤ} (hp : p.det ≠ 0) {t : Matrix ι κ ℤ} {S : A.M.Sub κ}
    (hS : prime_degree_bounds_map_cast_int_matrix t S = ⊤) :
    A.local_matrix_error ℓ (p * t) S = A.local_matrix_error ℓ t S + (padicValInt ℓ p.det : ℕ) := by
  have hY : (A.disjoint_average_norm_dist_bounds ℓ S).map t ∈ (A.pl ℓ).T.C ι := (A.pl ℓ).T.matrix_mem_1 t _ (A.prime_congruence_1 ℓ S).1.1
  have hS' : int_102.Sub.map (cast_int_matrix ℚ t) S = ⊤ := hS
  have hle : (A.disjoint_average_norm_dist_bounds ℓ S).map t ≤ (A.pl ℓ).T.o.pow ι :=
    (A.local_subspace_map ℓ t S).trans (by rw [hS', image_top_eq_power])
  have hu : IsUnit (cast_int_matrix ℚ p).det := by
    rw [show (cast_int_matrix ℚ p).det = ((p.det : ℤ) : ℚ) from (RingHom.map_det (Int.castRingHom ℚ) p).symm]
    exact isUnit_iff_ne_zero.2 (Int.cast_ne_zero.2 hp)
  have exists_ad_nilpotent_eigenvector_of_row_pairings : int_102.Sub.map (cast_int_matrix ℚ (p * t)) S = ⊤ := by
    rw [rat_cast_matrix_mul, ← int_102.Sub.ring_map_comp_compatible, hS']
    exact map_top_of_right_inverse (Matrix.mul_nonsing_inv _ hu)
  unfold local_matrix_error
  rw [exists_ad_nilpotent_eigenvector_of_row_pairings, hS', image_top_eq_power, ← int_102.Sub.ring_map_comp_compatible, polynomial_matrix_compatibility.relation_map_eq A ℓ hp hY hle, polynomial_matrix_compatibility.rel_map_eq_padic_val_det A ℓ hp,
      add_comm]

theorem matrix_defect_eq_zero_of_left_inverse [DecidableEq ι] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} (h : s * t = 1) (S : A.M.Sub ι) :
    A.local_matrix_error ℓ t S = 0 := by
  change (A.pl ℓ).T.rel (A.disjoint_average_norm_dist_bounds ℓ (prime_degree_bounds_map_cast_int_matrix t S)) ((A.disjoint_average_norm_dist_bounds ℓ S).map t) = 0
  rw [map_split_matrix_image ℓ h, RelativeSubmoduleMeasure.rel_self]
theorem auxiliary_space_error_bound (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    A.local_matrix_error ℓ (s * t) S + (A.pl ℓ).T.rel (A.disjoint_average_norm_dist_bounds ℓ (local_bound_matrix_image s (prime_degree_bounds_map_cast_int_matrix t S))) ((A.disjoint_average_norm_dist_bounds ℓ (local_bound_matrix_image (s * t) S)).map t) =
      A.local_matrix_error ℓ s (prime_degree_bounds_map_cast_int_matrix t S) + A.local_matrix_error ℓ t S := by
  have hK : (A.disjoint_average_norm_dist_bounds ℓ (local_bound_matrix_image (s * t) S)).map t = (A.disjoint_average_norm_dist_bounds ℓ S).map t ⊓ int_102.Sub.exi_108 s ⊥ := by
    rw [map_inf_int_matrix_ker, ← int_102.Sub.matrix_pullback_comp, map_inf_comap]
  have htX : (A.disjoint_average_norm_dist_bounds ℓ S).map t ≤ A.disjoint_average_norm_dist_bounds ℓ (prime_degree_bounds_map_cast_int_matrix t S) := A.local_subspace_map ℓ t S
  have hsY : (A.disjoint_average_norm_dist_bounds ℓ (prime_degree_bounds_map_cast_int_matrix t S)).map s ≤ A.disjoint_average_norm_dist_bounds ℓ (prime_degree_bounds_map_cast_int_matrix s (prime_degree_bounds_map_cast_int_matrix t S)) := A.local_subspace_map ℓ s _
  unfold local_matrix_error
  rw [show int_102.Sub.map (cast_int_matrix ℚ (s * t)) S = prime_degree_bounds_map_cast_int_matrix s (prime_degree_bounds_map_cast_int_matrix t S) from arithmetic_action_mul_image s t S, hK, ←
      int_102.Sub.ring_map_comp_compatible, map_inf_int_matrix_ker,
    (A.pl ℓ).T.rel_add (map_monomial_1 s htX) hsY, RelativeSubmoduleMeasure.rel_eq_map_add_kernel _ s htX, add_assoc]
  congr 2
  exact RelativeSubmoduleMeasure.rel_eq_of_inf_eq _ (le_antisymm (le_inf inf_le_left (inf_le_right.trans inf_le_left))
    (le_inf inf_le_left (le_inf inf_le_right (inf_le_left.trans inf_le_right))))
theorem local_matrix_error_mul_le (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    A.local_matrix_error ℓ (s * t) S ≤ A.local_matrix_error ℓ s (prime_degree_bounds_map_cast_int_matrix t S) + A.local_matrix_error ℓ t S :=
  le_self_add.trans_eq (auxiliary_space_error_bound ℓ s t S)
theorem local_matrix_error_smul {q : ℤ} (hq : q ≠ 0) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    A.local_matrix_error ℓ (q • t) S = A.local_matrix_error ℓ t S + ENNReal.ofReal (padicValInt ℓ q * Fin_101.eta_100 (prime_degree_bounds_map_cast_int_matrix t S)) := by
  classical
  have hc : cast_int_matrix ℚ (q • t) = (q : ℚ) • cast_int_matrix ℚ t := by
    ext i j
    simp [cast_int_matrix]
  have hI : int_102.Sub.map (cast_int_matrix ℚ (q • t)) S = int_102.Sub.map (cast_int_matrix ℚ t) S := by
    refine le_antisymm (hc ▸ map_smul_le _ _ _) ?_
    conv_lhs => rw [← inv_smul_smul₀ (Int.cast_ne_zero.2 hq : (q : ℚ) ≠ 0) (cast_int_matrix ℚ t), ← hc]
    exact map_smul_le _ _ _
  have hX : (A.disjoint_average_norm_dist_bounds ℓ S).map t ∈ (A.pl ℓ).T.C κ := (A.pl ℓ).T.matrix_mem_1 t _ (A.prime_congruence_1 ℓ S).1.1
  have hm : (A.disjoint_average_norm_dist_bounds ℓ S).map (q • t) = (A.pl ℓ).T.exists_uniform_valuation_bound_of_is_algebraic (padicValInt ℓ q) ((A.disjoint_average_norm_dist_bounds ℓ S).map t) := by
    rw [← A.exists_monic_annihilator_of_commute ℓ _ hX q hq, int_102.Sub.ring_map_comp_compatible, Matrix.smul_mul, Matrix.one_mul]
  unfold local_matrix_error
  rw [hI, hm, (A.pl ℓ).T.rel_add ((A.pl ℓ).T.ackermann_iterate_bound _ (Nat.cast_nonneg _) _ hX) (A.local_subspace_map ℓ t S),
    relative_value_map_bound ℓ t S (Nat.cast_nonneg _)]
theorem local_matrix_error_block_add {ι' κ' : Type} [Fintype ι'] [Fintype κ'] (t : Matrix κ ι ℤ) (t' : Matrix κ' ι' ℤ)
    (S : A.M.Sub ι) (S' : A.M.Sub ι') :
    A.local_matrix_error ℓ (Matrix.fromBlocks t 0 0 t') (is_big_o_finset_sum S S') = A.local_matrix_error ℓ t S + A.local_matrix_error ℓ t' S' := by
  unfold local_matrix_error
  rw [cast_block_diagonal, map_sum_index_block_diagonal, A.prime_comparison_eq, A.prime_comparison_eq, map_sum_index_block_diagonal, RelativeSubmoduleMeasure.relative_sum_index]
theorem local_matrix_error_reindex {ι' κ' : Type} [Fintype ι'] [Fintype κ'] (e : ι ≃ ι') (f : κ ≃ κ') (t : Matrix κ ι ℤ)
    (S : A.M.Sub ι) : A.local_matrix_error ℓ (t.submatrix f.symm e.symm) (exists_perm_iff_constant_on_classes e S) = A.local_matrix_error ℓ t S := by
  classical
  have hP : ∀ {α β : Type} [Fintype α] [Fintype β] (g : α ≃ β), reindexing_matrix ℤ g.symm * reindexing_matrix ℤ g = 1 := by
    intro α β _ _ g
    ext a b
    simp [reindexing_matrix, Matrix.mul_apply, Matrix.one_apply, eq_comm]
  have hc : ∀ {α β : Type} (g : α ≃ β), cast_int_matrix ℚ (reindexing_matrix ℤ g) = reindexing_matrix ℚ g := by
    intro α β g
    ext a b
    simp [cast_int_matrix, reindexing_matrix, apply_ite]
  have key : t.submatrix f.symm e.symm * reindexing_matrix ℤ e = reindexing_matrix ℤ f * t := by
    ext k i
    simp only [reindexing_matrix, Matrix.mul_apply, Matrix.submatrix_apply, mul_ite, ite_mul, mul_one, one_mul,
      mul_zero, zero_mul]
    simp
    simp [← Equiv.eq_symm_apply]
  have hS : exists_perm_iff_constant_on_classes e S = prime_degree_bounds_map_cast_int_matrix (reindexing_matrix ℤ e) S := by
    change int_102.Sub.map (reindexing_matrix ℚ e) S = int_102.Sub.map (cast_int_matrix ℚ (reindexing_matrix ℤ e)) S
    rw [hc]
  unfold local_matrix_error
  rw [show int_102.Sub.map (cast_int_matrix ℚ (t.submatrix f.symm e.symm)) (exists_perm_iff_constant_on_classes e S) = prime_degree_bounds_map_cast_int_matrix (reindexing_matrix ℤ f) (prime_degree_bounds_map_cast_int_matrix t S)
      by
      rw [hS]
      change prime_degree_bounds_map_cast_int_matrix _ (prime_degree_bounds_map_cast_int_matrix (reindexing_matrix ℤ e) S) = _
      rw [← arithmetic_action_mul_image, ← arithmetic_action_mul_image, key],
    hS, map_split_matrix_image ℓ (hP e) S, map_split_matrix_image ℓ (hP f) (prime_degree_bounds_map_cast_int_matrix t
        S), int_102.Sub.ring_map_comp_compatible, key, ← int_102.Sub.ring_map_comp_compatible,
    RelativeSubmoduleMeasure.mapped_relation_eq_base _ (hP f)]
theorem local_matrix_error_invariant (g : configuration_permutation_subgroup prime_measure_index) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    A.local_matrix_error ℓ t ((A.act.hom g).app ι S) = A.local_matrix_error ℓ t S := by
  unfold local_matrix_error
  have hC : ∀ {α : Type} [Fintype α] (X : A.M.Sub α), A.disjoint_average_norm_dist_bounds ℓ X ∈ (A.pl ℓ).T.C α :=
    fun X => (A.prime_congruence_1 ℓ X).1.1
  rw [← (A.act.hom g).map_polynomial_action, ← A.finite_set_identity_at_prime, ← A.finite_set_identity_at_prime, ← (A.exists_universal_polynomial_system ℓ).map g t _ (hC S),
    (A.exists_universal_polynomial_system ℓ).rel g _ (hC _) _ ((A.pl ℓ).T.matrix_mem_1 t _ (hC S))]
theorem discrepancy_eq_block_weight [DecidableEq ι] (S S' : A.M.Sub ι) :
    A.prime_local_discrepancy ℓ S S' = A.prime_subspace_weight ℓ (Matrix.fromCols (1 : Matrix ι ι ℤ) 1) (is_big_o_finset_sum S S') := by
  simp only [prime_local_discrepancy, prime_subspace_weight, is_big_o_finset_sum, cast_int_matrix_from_cols_1, map_int_cast_one_matrix, map_sum_index_from_cols,
    Sub.map_one_1, A.prime_comparison_eq]
theorem matrix_weight_eq_to_real (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : A.prime_subspace_weight ℓ t S = (A.local_matrix_error ℓ t S).toReal :=
  rfl
theorem prime_bound_sum_ne_top {t : Matrix κ ι ℤ} {S : A.M.Sub ι} (h : A.matrix_subspace_measure t S ≠ ∞) : A.local_matrix_error ℓ t S ≠ ∞ :=
    fun htop => ENNReal.ne_top_of_tsum_ne_top h ℓ <| by
  rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 (Real.log_pos (mod_cast ℓ.2.one_lt))).ne']
theorem local_component_eq_to_real {t : Matrix κ ι ℤ} {S : A.M.Sub ι} (h : A.matrix_subspace_measure t S ≠ ∞) : A.local_component_lifting t S = (A.matrix_subspace_measure t S).toReal := by
  unfold DenseRationalPlaceSystem.local_component_lifting DenseRationalPlaceSystem.matrix_subspace_measure
  rw [ENNReal.tsum_toReal_eq fun ℓ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (prime_bound_sum_ne_top ℓ h)]
  refine tsum_congr fun ℓ => ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.log_natCast_nonneg _), matrix_weight_eq_to_real]
theorem summable_log_prime_matrix_measure {t : Matrix κ ι ℤ} {S : A.M.Sub ι} (h : A.matrix_subspace_measure t S ≠ ∞) :
    Summable fun ℓ : Nat.Primes => Real.log ℓ * A.prime_subspace_weight ℓ t S :=
  (ENNReal.summable_toReal h).congr fun ℓ => by
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.log_natCast_nonneg _), matrix_weight_eq_to_real]
theorem auxiliary_space_log_estimate {q : ℤ} (hq : q ≠ 0) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    A.matrix_subspace_measure (q • t) S = A.matrix_subspace_measure t S + ENNReal.ofReal (Fin_101.eta_100 (prime_degree_bounds_map_cast_int_matrix t S) * Real.log |(q : ℝ)|) := by
  have hs : HasSum (fun ℓ : Nat.Primes => Real.log ℓ * (padicValInt ℓ q * Fin_101.eta_100 (prime_degree_bounds_map_cast_int_matrix t S)))
      (Fin_101.eta_100 (prime_degree_bounds_map_cast_int_matrix t S) * Real.log |(q : ℝ)|) := by
    convert (has_sum_log_prime_mul_valuation q).mul_right (Fin_101.eta_100 (prime_degree_bounds_map_cast_int_matrix t S)) using 1
    · funext ℓ
      ring
    · ring
  have e : ∀ ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * A.local_matrix_error ℓ (q • t) S =
      ENNReal.ofReal (Real.log ℓ) * A.local_matrix_error ℓ t S +
        ENNReal.ofReal (Real.log ℓ * (padicValInt ℓ q * Fin_101.eta_100 (prime_degree_bounds_map_cast_int_matrix t S))) := fun ℓ => by
    rw [local_matrix_error_smul ℓ hq, mul_add, ENNReal.ofReal_mul (Real.log_natCast_nonneg _)]
  unfold DenseRationalPlaceSystem.matrix_subspace_measure
  rw [tsum_congr e, ENNReal.tsum_add, ← ENNReal.ofReal_tsum_of_nonneg (fun ℓ => mul_nonneg
    (Real.log_natCast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (Fin_101.subspace_measure_nonneg_1
        _))) hs.summable, hs.tsum_eq]

variable (P : Nat.Primes)
private theorem map_reduction_le_reduction_map {t : Matrix κ ι ℤ} {S : A.M.Sub ι} {S' : A.M.Sub κ}
    (h : S.map (cast_int_matrix ℚ t) ≤ S') : (A.red P S).map (cast_int_matrix _ t) ≤ A.red P S' :=
  (A.relation_bound_map_int_matrix P t S).1.trans ((A.red P).monotone h)
private theorem map_subspace_le_common_inf {J α : Type} [Fintype J] [Fintype α] [DecidableEq ι] (p : J → Matrix α ι ℤ)
    (i : J → Matrix ι α ℤ) (hs : ∑ j, i j * p j = 1) (U : J → A.M.Sub α)
    (hU : ∀ j, (U j).map (cast_int_matrix ℚ (i j)) ≤ Finset.univ.inf fun k => (U k).exi_108 (cast_int_matrix ℚ (p k))) :
    A.red P (Finset.univ.inf fun j => (U j).exi_108 (cast_int_matrix ℚ (p j))) =
      Finset.univ.inf fun j => (A.red P (U j)).exi_108 (cast_int_matrix _ (p j)) := by
  refine le_antisymm (Finset.le_inf fun j _ => map_le_iff_le_comap_1.1 (map_reduction_le_reduction_map P
      (map_le_iff_le_comap_1.2
    (Finset.inf_le (f := fun k => (U k).exi_108 (cast_int_matrix ℚ (p k))) (Finset.mem_univ j))))) ?_
  refine inf_matrix_bounds_le _ (fun j => cast_int_matrix _ (i j)) ?_ fun j => map_reduction_le_reduction_map P (hU j)
  have e := congrArg (Int.castRingHom (prime_field_alg_closure P)).mapMatrix hs
  simp only [map_sum, _root_.map_one] at e
  rw [← e]
  exact Finset.sum_congr rfl fun j _ => (rat_cast_matrix_mul _ (i j) (p j)).symm
theorem red_top : A.red P (⊤ : A.M.Sub ι) = ⊤ :=
  Fin_101.eq_of_le_of_rank_ge le_top <| by
    rw [A.eventually_exists_bounded_ratio_multiplier_1, Fin_101.rank_top_eq_card, Fin_101.rank_top_eq_card, A.toNormalizedMeasureAction.mass, (A.res P).mass]
theorem reduction_bot_1 : A.red P (⊥ : A.M.Sub ι) = ⊥ :=
  (Fin_101.eq_of_le_of_rank_ge bot_le <| by rw [A.eventually_exists_bounded_ratio_multiplier_1, Fin_101.bottom_weight_eq_zero, Fin_101.bottom_weight_eq_zero]).symm
theorem derivative_sum_reduction (U : ι → A.M.Sub Unit) : A.red P (weighted_atlas_transform.deriv_eq_sum_of_weighted_sum U) = weighted_atlas_transform.deriv_eq_sum_of_weighted_sum fun j => A.red P (U j) := by
  classical
  rw [weighted_transform_eq_inf, weighted_transform_eq_inf,
    map_subspace_le_common_inf P _ (fun j => (reindex_matrix ℤ fun _ : Unit => j).transpose) (sum_transpose_reindex_mul_reindex _ ι)]
  intro j
  simpa only [cast_int_matrix, ← Int.coe_castRingHom, Matrix.transpose_map, map_reindex_matrix] using coordinate_submodule_preimage U j
theorem reduction_weighted_product {J : Type} [Fintype J] (S : J → A.M.Sub ι) :
    A.red P (int_102.Sub.wei_100 S : A.M.Sub (ι × J)) = int_102.Sub.wei_100 fun j => A.red P (S j) := by
  classical
  rw [coordinate_product_eq_inf, coordinate_product_eq_inf,
    map_subspace_le_common_inf P _ (fun j => (reindex_matrix ℤ fun i : ι => (i, j)).transpose) (reindex_transpose_mul_self _ ι J)]
  intro j
  rw [← coordinate_product_eq_inf]
  simpa only [cast_int_matrix, ← Int.coe_castRingHom, Matrix.transpose_map, map_reindex_matrix] using map_transpose_le_coordinate_product S j
theorem bound_after_specialization (t : Matrix κ ι ℤ) (S : A.M.Sub ι) (S' : A.M.Sub κ) :
    A.red P (S ⊓ S'.exi_108 (cast_int_matrix ℚ t)) ≤ A.red P S ⊓ (A.red P S').exi_108 (cast_int_matrix _ t) :=
  le_inf ((A.red P).monotone inf_le_left)
    (map_le_iff_le_comap_1.1 (map_reduction_le_reduction_map P (map_le_iff_le_comap_1.2 inf_le_right)))
theorem controlled_product_of_finite_local_error (t : Matrix κ ι ℤ) (S : A.M.Sub ι) (X : (A.res P).M.Sub ι) (h : A.local_matrix_error P t S ≠ ∞) :
    Con_101.is_term_conditional_prod (A.red P (prime_degree_bounds_map_cast_int_matrix t S)) (X.map (cast_int_matrix _ t) : (A.res P).M.Sub κ) +
      Con_101.is_term_conditional_prod (A.red P (local_bound_matrix_image t S)) (X ⊓ int_102.Sub.exi_108 (cast_int_matrix _ t) ⊥) ≤
    Con_101.is_term_conditional_prod (A.red P S) X + 2 * A.prime_subspace_weight P t S := by
  set c := cast_int_matrix (prime_field_alg_closure P) t
  set T := A.red P S
  obtain ⟨hI, hrel⟩ := A.relation_bound_map_int_matrix P t S
  have h_le_4670 : Con_101.is_term_conditional_prod (A.red P (prime_degree_bounds_map_cast_int_matrix t S)) (T.map c) ≤ A.prime_subspace_weight P t S := by
    rw [Fin_101.relative_value_eq_sub_of_le hI, ← Fin_101.relative_rank_eq_sub hI, matrix_weight_eq_to_real]
    exact ENNReal.toReal_mono h hrel
  have hK : A.red P (local_bound_matrix_image t S) ≤ T ⊓ int_102.Sub.exi_108 c ⊥ := by
    refine le_inf ((A.red P).monotone inf_le_left) (map_le_iff_le_comap_1.1 ?_)
    rw [← reduction_bot_1 (A := A) P]
    exact map_reduction_le_reduction_map P (map_le_iff_le_comap_1.2 inf_le_right)
  have h_le_1590 : Con_101.is_term_conditional_prod (A.red P (local_bound_matrix_image t S)) (T ⊓ int_102.Sub.exi_108 c ⊥) ≤ A.prime_subspace_weight P t S := by
    have := Fin_101.weight_eq_map_add_inf_ker (cast_int_matrix ℚ t) S
    have := Fin_101.weight_eq_map_add_inf_ker c T
    have := A.eventually_exists_bounded_ratio_multiplier_1 P (prime_degree_bounds_map_cast_int_matrix t S)
    have := A.eventually_exists_bounded_ratio_multiplier_1 P (local_bound_matrix_image t S)
    have := A.eventually_exists_bounded_ratio_multiplier_1 P S
    rw [Fin_101.relative_value_eq_sub_of_le hI] at h_le_4670
    rw [Con_101.controlled_product_with_indicator_comm, Fin_101.relative_value_eq_sub_of_le hK]
    simp only [prime_degree_bounds_map_cast_int_matrix, local_bound_matrix_image] at *
    linarith
  linarith [Fin_101.matrix_map_controlled_product c T X,
    Con_101.symm_rel_triangle (A.red P (prime_degree_bounds_map_cast_int_matrix t S)) (T.map c) (X.map c),
    Con_101.symm_rel_triangle (A.red P (local_bound_matrix_image t S)) (T ⊓ int_102.Sub.exi_108 c ⊥) (X ⊓ int_102.Sub.exi_108 c ⊥)]

end DenseRationalPlaceSystem
end Ari_102
