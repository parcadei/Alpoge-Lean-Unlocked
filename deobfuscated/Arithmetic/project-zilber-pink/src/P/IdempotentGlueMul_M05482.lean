module
public import P.TruncApply_M98531

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
open MetricCone Had_100
namespace weighted_atlas_transform
variable {K : Type} [Field K] {M : Fin_101.{0} K}
open int_102 int_102.Sub

section bounded_block_product_decomposition
variable {u : Matrix (Fin 2) (Fin 2) K}

private def idempotent_glue_mul (u : Matrix (Fin 2) (Fin 2) K) (q e : ℕ) : Matrix (Fin q) (Fin q) K := fun i j =>
  (matrix_row_polynomial u 0 ^ (j : ℕ) * matrix_row_polynomial u 1 ^ (e - 1 - j)).coeff i

private theorem row_polynomial_product_coeff (hu : u 0 1 = 0) (i j n : ℕ) : (matrix_row_polynomial u 0 ^ j * matrix_row_polynomial u 1 ^ n).coeff i =
    if j ≤ i then u 0 0 ^ j * (matrix_row_polynomial u 1 ^ n).coeff (i - j) else 0 := by
  rw [show matrix_row_polynomial u 0 ^ j = C (u 0 0 ^ j) * X ^ j by simp [matrix_row_polynomial, hu, mul_pow], mul_assoc, coeff_C_mul, coeff_X_pow_mul']
  split_ifs <;> simp

private theorem matrix_row_power_expansion (hu : u 0 1 = 0) {q e : ℕ} (h : q ≤ e) :
    trunc K q e * symmetric_power_matrix u e = idempotent_glue_mul u q e * trunc K q e := by
  ext i j
  simp only [Matrix.mul_apply, trunc, boole_mul, mul_boole]
  rw [Finset.sum_eq_single ⟨i, i.2.trans_le h⟩ (by grind) (by simp)]
  by_cases hj : (j : ℕ) < q
  · rw [Finset.sum_eq_single ⟨j, hj⟩ (by grind) (by simp)]
    simp [symmetric_power_matrix, idempotent_glue_mul]
  · rw [Finset.sum_eq_zero (by grind)]
    simp only [symmetric_power_matrix, row_polynomial_product_coeff hu, ite_eq_right_iff]
    omega

private theorem induced_det_ne_zero (hu : u 0 1 = 0) (hd : u.det ≠ 0) (q e : ℕ) : (idempotent_glue_mul u q e).det ≠ 0 := by
  obtain ⟨h_loc_19828, h_loc_5274⟩ : u 0 0 ≠ 0 ∧ u 1 1 ≠ 0 := by simpa [Matrix.det_fin_two, hu] using hd
  rw [Matrix.det_of_isLowerTriangular]
  · refine Finset.prod_ne_zero_iff.2 fun i _ => ?_
    simp [idempotent_glue_mul, row_polynomial_product_coeff hu, coeff_zero_eq_eval_zero]
    simp [matrix_row_polynomial, h_loc_19828, h_loc_5274]
  · intro i j hij
    simp only [idempotent_glue_mul, row_polynomial_product_coeff hu, ite_eq_right_iff]
    exact fun h' => absurd h' (not_le.2 hij)

private theorem map_filtration_le (hu : u 0 1 = 0) (q e : ℕ) {X : ℕ → M.Sub Unit} (hX : Monotone X) :
    (deriv_eq_sum_of_weighted_sum fun i : Fin q => X i).map (idempotent_glue_mul u q e) ≤ deriv_eq_sum_of_weighted_sum fun i : Fin q => X i := by
  refine int_102.Sub.le_iff_pointwise.2 fun y hy => ?_
  obtain ⟨x, hx, rfl⟩ := int_102.Sub.variable_pow_eq_sum_iff_map.1 hy
  rw [mem_coordinate_product_iff] at hx ⊢
  intro i
  simp only [binary_map_apply_eq_sum, ← Finset.sum_fn]
  refine Submodule.sum_mem _ fun k _ => ?_
  by_cases hk : (k : ℕ) ≤ i
  · exact Submodule.smul_mem _ _ (hX hk (hx k))
  · simp [idempotent_glue_mul, row_polynomial_product_coeff hu, hk]
    exact Submodule.zero_mem _

private theorem matrix_bound_mul_le (𝔟 : SaturatedSiegelFamilyData M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (hu : u 0 1 = 0)
    (hd : u.det ≠ 0) (q : ℕ) {X : ℕ → M.Sub Unit} (hX : Monotone X) : 𝔟.matrix_sequence_measure (u * g) q X ≤ 𝔟.matrix_sequence_measure g q X := by
  classical
  have h_loc_1141 : (u * g).det ≠ 0 := by simp [hd, hg]
  set D : M.Sub (Fin q) := deriv_eq_sum_of_weighted_sum fun i : Fin q => X i
  set A : ℕ → M.Sub (Fin q) := fun e => ((𝔟.b e).exi_108 (symmetric_power_matrix (u * g) e)).map (trunc K q e)
  have hA : Monotone A := 𝔟.glued_residue_data_eq_mapped_truncation h_loc_1141 q
  set F : ℕ → M.Sub (Fin q) := fun e => D ⊓ A e
  have hF : Monotone F := fun a b h => inf_le_inf_left D (hA h)
  have noe_100 : ∀ e, Fin_101.eta_100 (F e) ≤ 𝔟.matrix_sequence_measure g q X := fun e => by
    refine (Fin_101.subspace_measure_strict_mono.monotone (hF (Nat.le_add_right e q))).trans ?_
    rw [← Fin_101.subspace_bound_of_trivial_kernel (int_102.Sub.map_bot_of_left_inverse (Matrix.nonsing_inv_mul _ (induced_det_ne_zero hu hd q (e + q)).isUnit))]
    refine Fin_101.subspace_measure_strict_mono.monotone ((int_102.Sub.map_inf_le_1 _ _ _).trans ?_)
    refine le_inf (inf_le_right.trans ?_) (inf_le_left.trans (map_filtration_le hu q _ hX))
    simp only [A, int_102.Sub.ring_map_comp_compatible, symmetric_power_matrix_mul, ← int_102.Sub.matrix_pullback_comp]
    rw [← matrix_row_power_expansion hu (Nat.le_add_left q e), ← int_102.Sub.ring_map_comp_compatible]
    exact (int_102.Sub.map_monomial_1 _ (int_102.Sub.map_comap_le_1 _ _)).trans (le_iSup_of_le (e + q) le_rfl)
  obtain ⟨b, hb, hlim⟩ := Fin_101.tendsto_ratio_multiplier_1 F hF ⟨_, Set.forall_mem_range.2 noe_100⟩
  rw [SaturatedSiegelFamilyData.matrix_sequence_measure, inf_comm]
  erw [CompleteValuedLattice.inf_sup_of_directed hA.directed_le D]
  exact (Fin_101.subspace_measure_strict_mono.monotone (iSup_le hb)).trans (le_of_tendsto' hlim noe_100)

private theorem matrix_sequence_measure_le_of_monotone (𝔟 : SaturatedSiegelFamilyData M) {g g' : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (hg' : g'.det ≠ 0)
    {a : K} (h : g' 0 = a • g 0) (q : ℕ) {X : ℕ → M.Sub Unit} (hX : Monotone X) :
    𝔟.matrix_sequence_measure g' q X ≤ 𝔟.matrix_sequence_measure g q X := by
  have hgu : IsUnit g.det := hg.isUnit
  have hu : (g' * g⁻¹) 0 1 = 0 := by
    simp only [Matrix.mul_apply, h, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
    rw [← Matrix.mul_apply, Matrix.mul_nonsing_inv g hgu]; simp
  simpa [Matrix.mul_assoc, Matrix.nonsing_inv_mul g hgu] using matrix_bound_mul_le 𝔟 hg hu (by simp [hg, hg']) q hX

theorem SaturatedSiegelFamilyData.matrix_bound_eq_of_change (𝔟 : SaturatedSiegelFamilyData M) {g g' : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (hg' : g'.det ≠ 0)
    {a : K} (h : g' 0 = a • g 0) (q : ℕ) {X : ℕ → M.Sub Unit} (hX : Monotone X) :
    𝔟.matrix_sequence_measure g' q X = 𝔟.matrix_sequence_measure g q X := by
  have ha : a ≠ 0 := by
    rintro rfl
    simp [Matrix.det_fin_two, congrFun h 0, congrFun h 1] at hg'
  refine le_antisymm (matrix_sequence_measure_le_of_monotone 𝔟 hg hg' h q hX) (matrix_sequence_measure_le_of_monotone 𝔟 hg' hg (a := a⁻¹) ?_ q hX)
  simp [h, smul_smul, ha]
end bounded_block_product_decomposition

theorem map_weighted_derivative_sum {N : Fin_101.{0} K} (φ : M.toint_102.Hom N.toint_102) {J : Type} [Fintype J] (A : J → M.Sub Unit) :
    φ.app J (deriv_eq_sum_of_weighted_sum A) = deriv_eq_sum_of_weighted_sum (M := N) fun j => φ.app Unit (A j) := by
  simp only [deriv_eq_sum_of_weighted_sum, ← Finset.inf_univ_eq_iInf, int_102.Hom.map_finset_inf_2]
  congr 1; funext j; exact φ.matrix_identity_2 _ _

theorem SaturatedSiegelFamilyData.finite_rank_multiplier_bound (𝔟 : SaturatedSiegelFamilyData M) {N : Fin_101.{0} K} (φ : M.toint_102.Hom N.toint_102)
    (hφ : ∀ A : M.Sub Unit, Fin_101.eta_100 (M := N) (φ.app Unit A) = Fin_101.eta_100 A) (g : Matrix (Fin 2) (Fin 2) K) (q : ℕ)
    (X : ℕ → M.Sub Unit) : (𝔟.hom φ).matrix_sequence_measure g q (fun i => φ.app Unit (X i)) = 𝔟.matrix_sequence_measure g q X := by
  simp only [SaturatedSiegelFamilyData.matrix_sequence_measure, SaturatedSiegelFamilyData.glued_residue_data_hom 𝔟 φ hφ, ← map_weighted_derivative_sum φ fun i : Fin q => X i, ← int_102.Hom.app_inf]
  exact exists_bounded_ratio_on_subspace φ hφ _ _

private theorem block_index_lt_top_succ {p m : ℕ} (j : Fin m) (r : Fin p) : p * j + r < p * m := by
  nlinarith [j.2, r.2]

private theorem mem_pull_iff {p m : ℕ} (a : Inv_100 M) (x : Fin (p * m) → M.W) :
    x ∈ (a.pull p (p * m)).1 ↔ ∀ r : Fin p, (fun j : Fin m => x ⟨p * j + r, block_index_lt_top_succ j r⟩) ∈ (a m).1 := by
  simp only [Inv_100.pull, Fin_101.mem_iinf_iff_1, int_102.Sub.mem_matrix_preimage_iff]
  refine forall_congr' fun r => ?_
  have hn : (p * m + p - 1 - r) / p = m := by
    exact Nat.div_eq_of_lt_le (by grind) (by grind)
  have hact : arithmeticAction_1 M.W (exists_independent_subfamily_span_eq K p r (p * m)) x =
      (fun j : Fin m => x ⟨p * j + r, block_index_lt_top_succ j r⟩) ∘ Fin.cast hn := by
    funext j
    rw [binary_map_apply_eq_sum, Finset.sum_eq_single ⟨p * (Fin.cast hn j) + r, block_index_lt_top_succ _ r⟩]
    · simp [exists_independent_subfamily_span_eq]
    · intro i _ hi
      simp only [exists_independent_subfamily_span_eq, ite_smul, one_smul, zero_smul, ite_eq_right_iff]
      grind
    · simp
  rw [hact]
  clear hact
  generalize (p * m + p - 1 - r) / p = n at hn ⊢
  subst hn
  rfl

theorem SaturatedSiegelFamilyData.matrix_bound_eq_residue_sum (𝔟 : SaturatedSiegelFamilyData M) (Λ : ThresholdIndexedPath K) (s : OnePoint K) (m : ℕ) (X : ℕ → M.Sub Unit) :
    (𝔟.pull Λ).matrix_sequence_measure (projective_point_matrix s) (Λ.q * m) X =
      ∑ r : Fin Λ.q, 𝔟.matrix_sequence_measure (projective_point_matrix (Λ.up 1 s)) m fun j => X (Λ.q * j + r) := by
  set q := Λ.q
  set J := 𝔟.exists_glued_residue_data (projective_point_matrix (Λ.up 1 s))
  let e : Fin m × Fin q ≃ Fin (q * m) := finProdFinEquiv.trans (finCongr (Nat.mul_comm m q))
  have he : ∀ y : Fin m × Fin q, ((e y : Fin (q * m)) : ℕ) = q * y.1 + y.2 := fun y => by
    simp [e, finProdFinEquiv_apply_val, add_comm]
  have hS : int_102.Sub.exi_108 (complexity_select_option K e.symm) (Inv_100.pull q J (q * m) ⊓ deriv_eq_sum_of_weighted_sum fun i : Fin (q * m) => X i) =
      int_102.Sub.wei_100 fun r : Fin q => J m ⊓ deriv_eq_sum_of_weighted_sum fun j : Fin m => X (q * j + r) := by
    ext y
    simp only [int_102.Sub.mem_selection_preimage_iff, int_102.Sub.inf_val, Submodule.mem_inf, int_102.Sub.mem_weighted_product_iff, mem_pull_iff, mem_coordinate_product_iff,
      Function.comp_apply]
    have hy : ∀ (j : Fin m) (r : Fin q) (h), y (e.symm ⟨q * j + r, h⟩) = y (j, r) := fun j r h => by
      congr 1; rw [Equiv.symm_apply_eq]; exact Fin.ext (by rw [he])
    simp only [hy]
    rw [forall_and, ← e.forall_congr_right]
    simp [he, forall_comm (α := Fin m)]
  simp only [SaturatedSiegelFamilyData.matrix_sequence_measure, SaturatedSiegelFamilyData.pull_projective_point_eq]
  rw [← Fin_101.subspace_reindex_of_indicator e.symm, hS, Fin_101.product_dimension_eq_sum]

end weighted_atlas_transform
end Ari_102
