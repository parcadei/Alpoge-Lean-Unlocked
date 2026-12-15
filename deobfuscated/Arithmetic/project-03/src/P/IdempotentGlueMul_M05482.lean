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
  rw [matrix_row_polynomial, hu, C_0, add_zero, mul_pow, ← C_pow, mul_assoc, coeff_C_mul, coeff_X_pow_mul', mul_ite, mul_zero]

private theorem matrix_row_power_expansion (hu : u 0 1 = 0) {q e : ℕ} (h : q ≤ e) :
    trunc K q e * symmetric_power_matrix u e = idempotent_glue_mul u q e * trunc K q e := by
  ext i j
  rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_eq_single ⟨i, i.2.trans_le h⟩
    (fun k _ hk => by rw [trunc, ite_eq_right fun e' => hk (Fin.ext e'.symm), zero_mul]) (by simp)]
  by_cases hj : (j : ℕ) < q
  · rw [Finset.sum_eq_single ⟨j, hj⟩
      (fun k _ hk => by rw [trunc, ite_eq_right fun e' => hk (Fin.ext e'), mul_zero]) (by simp)]
    simp [trunc, symmetric_power_matrix, idempotent_glue_mul]
  · rw [Finset.sum_eq_zero fun k _ => by
      rw [trunc, ite_eq_right fun e' : (k : ℕ) = j => hj (e' ▸ k.2), mul_zero]]
    rw [symmetric_power_matrix, row_polynomial_product_coeff hu, ite_eq_right (by have := i.2; simp only; omega), mul_zero]

private theorem induced_det_ne_zero (hu : u 0 1 = 0) (hd : u.det ≠ 0) (q e : ℕ) : (idempotent_glue_mul u q e).det ≠ 0 := by
  rw [Matrix.det_fin_two, hu, zero_mul, sub_zero] at hd
  rw [Matrix.det_of_isLowerTriangular _ fun i j hij => by
    rw [idempotent_glue_mul, row_polynomial_product_coeff hu, ite_eq_right (not_le.2 (show (i : ℕ) < j from hij))]]
  refine Finset.prod_ne_zero_iff.2 fun i _ => ?_
  rw [idempotent_glue_mul, row_polynomial_product_coeff hu, ite_eq_left le_rfl, Nat.sub_self, coeff_zero_eq_eval_zero, eval_pow]
  simpa [matrix_row_polynomial] using ⟨fun h => absurd h (left_ne_zero_of_mul hd), fun h => absurd h (right_ne_zero_of_mul hd)⟩

private theorem map_filtration_le (hu : u 0 1 = 0) (q e : ℕ) {X : ℕ → M.Sub Unit} (hX : Monotone X) :
    (deriv_eq_sum_of_weighted_sum fun i : Fin q => X i).map (idempotent_glue_mul u q e) ≤ deriv_eq_sum_of_weighted_sum fun i : Fin q => X i := by
  rintro _ ⟨x, hx, rfl⟩
  refine (mem_coordinate_product_iff _ _).2 fun i => ?_
  have sum : (fun _ : Unit => arithmeticAction_1 M.W (idempotent_glue_mul u q e) x i) = ∑ j, idempotent_glue_mul u q e i j • fun _ : Unit => x j := by
    funext _
    simp [binary_map_apply_eq_sum]
  rw [sum]
  refine Submodule.sum_mem _ fun j _ => ?_
  by_cases hj : (j : ℕ) ≤ i
  · exact Submodule.smul_mem _ _ (hX hj ((mem_coordinate_product_iff _ _).1 hx j))
  · rw [idempotent_glue_mul, row_polynomial_product_coeff hu, ite_eq_right hj, zero_smul]
    exact Submodule.zero_mem _

private theorem matrix_bound_mul_le (𝔟 : SaturatedSiegelFamilyData M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (hu : u 0 1 = 0)
    (hd : u.det ≠ 0) (q : ℕ) {X : ℕ → M.Sub Unit} (hX : Monotone X) : 𝔟.matrix_sequence_measure (u * g) q X ≤ 𝔟.matrix_sequence_measure g q X := by
  have hg' : (u * g).det ≠ 0 := by rw [Matrix.det_mul]; exact mul_ne_zero hd hg
  have mono := 𝔟.glued_residue_data_eq_mapped_truncation hg' q
  rw [SaturatedSiegelFamilyData.matrix_sequence_measure, inf_comm, SaturatedSiegelFamilyData.exists_glued_residue_data, CompleteValuedLattice.inf_sup_of_directed mono.directed_le]
  refine (CompleteValuedLattice.is_lub_val_directed_range (monotone_const.inf mono).directed_le).2 ?_
  rintro _ ⟨e, rfl⟩
  refine (Con_101.val_mono (inf_le_inf_left _ (mono (le_max_left e q)))).trans ?_
  have ker : int_102.Sub.exi_108 (M := M.toint_102) (idempotent_glue_mul u q (max e q)) ⊥ = ⊥ :=
    map_bot_of_left_inverse (Matrix.nonsing_inv_mul _ (induced_det_ne_zero hu hd q _).isUnit)
  rw [Fin_101.val_eq_ratio_multiplier, ← Fin_101.subspace_bound_of_trivial_kernel ker, SaturatedSiegelFamilyData.matrix_sequence_measure, inf_comm (𝔟.exists_glued_residue_data g q)]
  refine Con_101.val_mono ((map_inf_le_1 _ _ _).trans (inf_le_inf (map_filtration_le hu q _ hX) ?_))
  refine le_iSup_of_le (max e q) ?_
  rw [Sub.ring_map_comp_compatible, ← matrix_row_power_expansion hu (le_max_right e q), ← Sub.ring_map_comp_compatible, symmetric_power_matrix_mul, ← Sub.matrix_pullback_comp]
  exact Sub.map_monomial_1 _ (map_comap_le_1 _ _)

private theorem matrix_sequence_measure_le_of_monotone (𝔟 : SaturatedSiegelFamilyData M) {g g' : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (hg' : g'.det ≠ 0)
    {a : K} (h : g' 0 = a • g 0) (q : ℕ) {X : ℕ → M.Sub Unit} (hX : Monotone X) :
    𝔟.matrix_sequence_measure g' q X ≤ 𝔟.matrix_sequence_measure g q X := by
  have e : g' = g' * g⁻¹ * g := (Matrix.nonsing_inv_mul_cancel_right _ _ hg.isUnit).symm
  have hu : (g' * g⁻¹) 0 1 = 0 := by
    have := congrFun (congrFun (Matrix.mul_nonsing_inv g hg.isUnit) 0) 1
    rw [Matrix.mul_apply] at this ⊢
    simp only [h, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, this]
    simp
  have hd : (g' * g⁻¹).det ≠ 0 := fun h0 => hg' (by rw [e, Matrix.det_mul, h0, zero_mul])
  rw [e]
  exact matrix_bound_mul_le 𝔟 hg hu hd q hX

theorem SaturatedSiegelFamilyData.matrix_bound_eq_of_change (𝔟 : SaturatedSiegelFamilyData M) {g g' : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (hg' : g'.det ≠ 0)
    {a : K} (h : g' 0 = a • g 0) (q : ℕ) {X : ℕ → M.Sub Unit} (hX : Monotone X) :
    𝔟.matrix_sequence_measure g' q X = 𝔟.matrix_sequence_measure g q X := by
  have ha : a ≠ 0 := by
    rintro rfl
    exact hg' (Matrix.det_eq_zero_of_row_eq_zero 0 fun j => by rw [h, zero_smul, Pi.zero_apply])
  exact le_antisymm (matrix_sequence_measure_le_of_monotone 𝔟 hg hg' h q hX)
    (matrix_sequence_measure_le_of_monotone 𝔟 hg' hg (a := a⁻¹) (by rw [h, inv_smul_smul₀ ha]) q hX)
end bounded_block_product_decomposition

theorem map_weighted_derivative_sum {N : Fin_101.{0} K} (φ : M.toint_102.Hom N.toint_102) {J : Type} [Fintype J] (A : J → M.Sub Unit) :
    φ.app J (deriv_eq_sum_of_weighted_sum A) = deriv_eq_sum_of_weighted_sum (M := N) fun j => φ.app Unit (A j) := by
  simp only [deriv_eq_sum_of_weighted_sum, ← Finset.inf_univ_eq_iInf, φ.map_finset_inf_2]
  exact congrArg _ (funext fun j => φ.matrix_identity_2 _ _)

theorem SaturatedSiegelFamilyData.finite_rank_multiplier_bound (𝔟 : SaturatedSiegelFamilyData M) {N : Fin_101.{0} K} (φ : M.toint_102.Hom N.toint_102)
    (hφ : ∀ A : M.Sub Unit, Fin_101.eta_100 (M := N) (φ.app Unit A) = Fin_101.eta_100 A) (g : Matrix (Fin 2) (Fin 2) K) (q : ℕ)
    (X : ℕ → M.Sub Unit) : (𝔟.hom φ).matrix_sequence_measure g q (fun i => φ.app Unit (X i)) = 𝔟.matrix_sequence_measure g q X := by
  rw [SaturatedSiegelFamilyData.matrix_sequence_measure, SaturatedSiegelFamilyData.matrix_sequence_measure, 𝔟.glued_residue_data_hom φ hφ, ← map_weighted_derivative_sum φ fun i : Fin q => X i, ← φ.app_inf, exists_bounded_ratio_on_subspace φ hφ]

private theorem block_index_lt_top_succ {p m : ℕ} (j : Fin m) (r : Fin p) : p * j + r < p * m :=
  (Nat.add_lt_add_left r.2 _).trans_le (Nat.mul_le_mul_left p j.2)

private theorem mem_pull_iff {p m : ℕ} (a : Inv_100 M) (x : Fin (p * m) → M.W) :
    x ∈ (a.pull p (p * m)).1 ↔ ∀ r : Fin p, (fun j : Fin m => x ⟨p * j + r, block_index_lt_top_succ j r⟩) ∈ (a m).1 := by
  rw [Inv_100.pull, Fin_101.mem_iinf_iff_1]
  refine forall_congr' fun r => ?_
  have count : (p * m + p - 1 - r) / p = m := by
    have := r.2
    rw [show p * m + p - 1 - r = p - 1 - r + p * m by omega, Nat.add_mul_div_left _ _ r.pos,
      Nat.div_eq_of_lt (by omega), zero_add]
  have cast : ∀ k (hk : k = m) (t : Matrix (Fin k) (Fin (p * m)) K),
      (∀ j i, t j i = if (i : ℕ) = p * j + r then 1 else 0) →
      (arithmeticAction_1 M.W t x ∈ (a k).1 ↔ (fun j : Fin m => x ⟨p * j + r, block_index_lt_top_succ j r⟩) ∈ (a m).1) := by
    rintro k rfl t ht
    rw [matrix_action_eq_reindex (fun j => ⟨p * j + r, block_index_lt_top_succ j r⟩) t (fun j => by simp [ht])
      fun j i hi => by rw [ht, ite_eq_right fun e => hi (Fin.ext e)]]
  exact cast _ count _ fun _ _ => rfl

theorem SaturatedSiegelFamilyData.matrix_bound_eq_residue_sum (𝔟 : SaturatedSiegelFamilyData M) (Λ : ThresholdIndexedPath K) (s : OnePoint K) (m : ℕ) (X : ℕ → M.Sub Unit) :
    (𝔟.pull Λ).matrix_sequence_measure (projective_point_matrix s) (Λ.q * m) X =
      ∑ r : Fin Λ.q, 𝔟.matrix_sequence_measure (projective_point_matrix (Λ.up 1 s)) m fun j => X (Λ.q * j + r) := by
  let e : Fin m × Fin Λ.q ≃ Fin (Λ.q * m) := finProdFinEquiv.trans (finCongr (mul_comm _ _))
  have he : ∀ j r, e (j, r) = ⟨Λ.q * j + r, block_index_lt_top_succ j r⟩ := fun j r => Fin.ext (by simp [e, add_comm])
  simp only [SaturatedSiegelFamilyData.matrix_sequence_measure]
  rw [← Fin_101.product_dimension_eq_sum, ← Fin_101.subspace_reindex_of_indicator e, 𝔟.pull_projective_point_eq]
  congr 1
  refine ext_apply_of_mem fun x => ?_
  rw [mem_selection_preimage_iff, Sub.mem_weighted_product_iff]
  simp only [Sub.mem_inf_iff_1, mem_pull_iff, mem_coordinate_product_iff, Function.comp_apply, he, forall_and]
  refine and_congr_right fun _ => ⟨fun h r j => h ⟨_, block_index_lt_top_succ j r⟩, fun h i => ?_⟩
  obtain ⟨⟨j, r⟩, rfl⟩ := e.surjective i
  rw [he]
  exact h r j

end weighted_atlas_transform
end Ari_102
