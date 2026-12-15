module
public import P.ReduceProjectiveInteger_M34956
public import P.ObservableRelationTrans_M85458
public import P.SiegelUniformizationRowAdd_M03355
public import P.EventFunctionalMono_M01722

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators


@[expose] public section

noncomputable section
open scoped NNReal
namespace com_125.Field
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone weighted_atlas_transform com_125.Cone

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : Ari_102.Pri_101.DerivationEmbeddingInvariance D)
  {n : ℕ} {T pair_indexed_matrix : ℝ} {I : Type} [Fintype I] [DecidableEq I] (b : I → ℕ → ℝ → ℝ≥0) (N : Finset (OnePoint (ZMod p)))
  {i j : I}

namespace PrimeResidue_3

theorem row_transvection_congr {σ : Type} [DecidableEq σ] {m : ℕ} {X Y : σ → characteristic_locus → ZMod m} {ω ω' : characteristic_locus}
    (h : ∀ α, X α ω = Y α ω') (i j : σ) (c : ZMod m) (α : σ) :
    row_transvection X i j c α ω = row_transvection Y i j c α ω' := by
  by_cases hα : α = i
  · rw [hα]; simp [row_transvection, h]
  · simp [row_transvection, Function.update_of_ne hα, h]

theorem row_transvection_neg_cancel {σ : Type} [DecidableEq σ] {m : ℕ} (X : σ → characteristic_locus → ZMod m) {i j : σ} (hij : i ≠ j)
    (c : ZMod m) (α : σ) (ω : characteristic_locus) : row_transvection (row_transvection X i j c) i j (-c) α ω = X α ω := by
  by_cases hα : α = i
  · rw [hα]; simp [row_transvection, Function.update_of_ne hij.symm]
  · simp [row_transvection, Function.update_of_ne hα]

theorem finite_union_le_sum {ι : Type} (s : Finset ι) (A : ι → characteristic_locus → Prop) :
    thi_100 (fun ω => ∃ k ∈ s, A k ω) ≤ ∑ k ∈ s, thi_100 (A k) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact le_of_eq (FiniteMeasureModels.measure_eq_zero_of_forall_not fun ω ⟨k, hk, _⟩ => by simp at hk)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine (ResidueSums.measure_le_add_of_cover (B := A a) (C := fun ω => ∃ k ∈ s, A k ω) fun ω h1 h2 h3 => ?_).trans
      (add_le_add le_rfl ih)
    obtain ⟨k, hk, hA⟩ := h3
    rcases Finset.mem_insert.1 hk with rfl | hk
    · exact h1 hA
    · exact h2 ⟨k, hk, hA⟩

theorem transvection_selected_coordinate (hij : i ≠ j) (E : I → characteristic_locus → ZMod (p ^ n)) (s : Option ℤ) :
    row_transvection E i j (s.elim 0 fun s => (s : ZMod (p ^ n))) (s.elim j fun _ => i) = combine_residue_coordinates E i j s := by
  rcases s with _ | s
  · funext ω; simp [row_transvection, combine_residue_coordinates, Function.update_of_ne hij.symm]
  · funext ω; simp [row_transvection, combine_residue_coordinates]

theorem selected_indices_mem_pair (s : Option ℤ) :
    ((s.elim j fun _ => i) = i ∨ (s.elim j fun _ => i) = j) ∧
      ((s.elim i fun _ => j) = i ∨ (s.elim i fun _ => j) = j) := by
  rcases s with _ | s <;> simp

theorem selected_indices_ne (hij : i ≠ j) (s : Option ℤ) : (s.elim i fun _ => j) ≠ (s.elim j fun _ => i) := by
  rcases s with _ | s
  · exact hij
  · exact hij.symm

theorem reduced_transvection_formula (hij : i ≠ j) (G : I → characteristic_locus → ZMod (p ^ n)) (s : Option ℤ) :
    projective_direction_relation (row_transvection G i j (-(s.elim 0 fun s => (s : ZMod (p ^ n)))) i)
      (row_transvection G i j (-(s.elim 0 fun s => (s : ZMod (p ^ n)))) j) (reduce_projective_integer p s)
      (G (s.elim j fun _ => i)) (G (s.elim i fun _ => j)) := by
  rcases s with _ | s
  · refine ⟨!![0, 1; 1, 0], by simp [Matrix.det_fin_two], ?_, ?_, 1, fun ω => ?_⟩
    · funext ω; simp [polynomial_expression_bound_map_of_monomials, Fin.sum_univ_two, row_transvection, Function.update_of_ne hij.symm]
    · funext ω; simp [polynomial_expression_bound_map_of_monomials, Fin.sum_univ_two, row_transvection]
    · simp [projective_linear_combination, reduce_projective_integer, row_transvection, Function.update_of_ne hij.symm]
  · refine ⟨!![1, (s : ZMod (p ^ n)); 0, 1], by simp [Matrix.det_fin_two], ?_, ?_, 1, fun ω => ?_⟩
    · funext ω; simp [polynomial_expression_bound_map_of_monomials, Fin.sum_univ_two, row_transvection, Function.update_of_ne hij.symm]
    · funext ω; simp [polynomial_expression_bound_map_of_monomials, Fin.sum_univ_two, row_transvection, Function.update_of_ne hij.symm]
    · rcases n with _ | n'
      · have hs : Subsingleton (ZMod (p ^ 0)) := by rw [pow_zero]; infer_instance
        rw [Units.val_one, one_mul]; exact congrArg (admissible_ray_of_local_bounds p 0) (Subsingleton.elim _ _)
      · rw [admissible_ray_zero_eq_cast, admissible_ray_zero_eq_cast, Units.val_one, one_mul]
        simp [projective_linear_combination, reduce_projective_integer, row_transvection, Function.update_of_ne hij.symm, map_add, map_mul, map_intCast,
          ZMod.natCast_val]

open Classical in
theorem pair_weight_error_bound (hij : i ≠ j) (hT : 1 ≤ T) (hn : n * Real.log p ≤ T) (hcard : (Fintype.card I : ℝ) ≤ T)
    (hb : ∀ α, nonnegative_function_family_bound n (b α)) (weight_le : ∀ α m μ, (b α m μ : ℝ) ≤ pair_indexed_matrix) (h_le_3142 : 0 ≤ pair_indexed_matrix)
    {τ : ℝ} (hτ : 0 ≤ τ) (h_loc_6168 : 8 * Fintype.card I * τ ≤ 1 / 2)
    (E E'' : I → characteristic_locus → ZMod (p ^ n)) (hE : siegel_uniformization_1 fun ω α => E α ω) (h_loc_129 : siegel_uniformization_1 fun ω α => E'' α ω)
    (h_loc_20222 : ∀ (s : ZMod (p ^ n)) α, thi_100 (fun ω => row_transvection E i j s α ω ≠ row_transvection E'' i j s α ω) ≤
      8 * Fintype.card I * τ)
    (N' : Finset (OnePoint (ZMod p))) (w : OnePoint (ZMod p)) (u : W.M.F) (hu : isi_100 u ≤ 2 * pair_indexed_matrix * T) :
    isi_100 (Cone.projective_scalar_extension N' (Function.update (projective_weighted_value (residue_pair_measure_1 S n b E i j)) w u)) ^ 2 ≤
      isi_100 (Cone.projective_scalar_extension N' (Function.update (projective_weighted_value (residue_pair_measure_1 S n b E'' i j)) w u)) ^ 2 +
        16 * N'.card ^ 2 * pair_indexed_matrix ^ 2 * T ^ 2 * exists_uniform_approximation_exponent (8 * Fintype.card I * τ) (3 * T ^ 2) := by
  set ε := 8 * (Fintype.card I : ℝ) * τ with hε
  set φ := exists_uniform_approximation_exponent ε (3 * T ^ 2) with hφ
  have hε0 : 0 ≤ ε := by positivity
  have h_le_170 : 0 ≤ φ := Real.sqrt_nonneg _
  have adj_101 : 0 ≤ T := by linarith
  have h_loc_1054 : ∀ α, ∀ μ ∈ Ari_102.Pri_101.ima_100 p, b α 0 μ ≤ pair_indexed_matrix.toNNReal := fun α μ _ => by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ h_le_3142]; exact weight_le α 0 μ
  have h_loc_11946 : √(Fintype.card I : ℝ) * exists_uniform_approximation_exponent ε (n * Real.log p) ≤ T * φ := by
    have h1 : √(Fintype.card I : ℝ) ≤ T := by
      rw [Real.sqrt_le_left adj_101]; nlinarith
    have h2 : exists_uniform_approximation_exponent ε (n * Real.log p) ≤ φ := by
      simp only [hφ, exists_uniform_approximation_exponent]
      apply Real.sqrt_le_sqrt
      have : (n : ℝ) * Real.log p ≤ 3 * T ^ 2 := by nlinarith
      nlinarith
    exact mul_le_mul h1 h2 (Real.sqrt_nonneg _) adj_101
  have hdist : ∀ s : ℤ, dist (residue_pair_measure_1 S n b E i j s) (residue_pair_measure_1 S n b E'' i j s) ≤ 4 * pair_indexed_matrix * T * φ := by
    intro s
    have := uniform_residue_family_estimate S b hb h_loc_1054 hij hE h_loc_129 hε0 (by linarith) h_loc_20222 s
    rw [Real.coe_toNNReal _ h_le_3142] at this
    calc _ ≤ _ := this
      _ ≤ 4 * pair_indexed_matrix * (T * φ) := by gcongr
      _ = _ := by ring
  have h_loc_6445 : ∀ (E₀ : I → characteristic_locus → ZMod (p ^ n)), (siegel_uniformization_1 fun ω α => E₀ α ω) → ∀ s : ℤ,
      isi_100 (residue_pair_measure_1 S n b E₀ i j s) ≤ pair_indexed_matrix * T := by
    intro E₀ h_loc_16118 s
    have hu := siegel_uniformization_row_add hij h_loc_16118 (s : ZMod (p ^ n))
    have := Cone.uniform_family_integral_bound S hb h_loc_1054 hu
    rw [Real.coe_toNNReal _ h_le_3142] at this
    refine this.trans (mul_le_mul_of_nonneg_left ?_ h_le_3142)
    rw [Real.sqrt_le_left adj_101]
    have : (Fintype.card I : ℝ) * n * Real.log p ≤ T * T := by
      rw [mul_assoc]; exact mul_le_mul hcard hn (by positivity) adj_101
    nlinarith
  set z := Function.update (projective_weighted_value (residue_pair_measure_1 S n b E i j)) w u with hz
  set h_loc_21597 := Function.update (projective_weighted_value (residue_pair_measure_1 S n b E'' i j)) w u with h_loc_12379
  have h_diff_64 : ∀ v, dist (z v) (h_loc_21597 v) ≤ 4 * pair_indexed_matrix * T * φ := by
    intro v
    by_cases wed_100 : v = w
    · rw [wed_100, hz, h_loc_12379, Function.update_self, Function.update_self, dist_self]; positivity
    rw [hz, h_loc_12379, Function.update_of_ne wed_100, Function.update_of_ne wed_100]
    cases v with
    | infty => show dist (0 : W.M.F) 0 ≤ _; rw [dist_self]; positivity
    | coe v0 => exact hdist _
  have hme_111 : ∀ v, isi_100 (z v) + isi_100 (h_loc_21597 v) ≤ 4 * pair_indexed_matrix * T := by
    intro v
    by_cases wed_100 : v = w
    · rw [wed_100, hz, h_loc_12379, Function.update_self, Function.update_self]; linarith
    rw [hz, h_loc_12379, Function.update_of_ne wed_100, Function.update_of_ne wed_100]
    cases v with
    | infty =>
      have h0 : isi_100 (0 : W.M.F) = 0 := dist_self _
      show isi_100 (0 : W.M.F) + isi_100 (0 : W.M.F) ≤ _
      rw [h0]; nlinarith [mul_nonneg h_le_3142 adj_101]
    | coe v0 =>
      change isi_100 (residue_pair_measure_1 S n b E i j (v0.val : ℤ)) + isi_100 (residue_pair_measure_1 S n b E'' i j (v0.val : ℤ)) ≤ _
      have := h_loc_6445 E hE (v0.val : ℤ)
      have := h_loc_6445 E'' h_loc_129 (v0.val : ℤ)
      have : 0 ≤ pair_indexed_matrix * T := mul_nonneg h_le_3142 adj_101
      linarith
  have key := real_place_factor_sq_sub_le N' z h_loc_21597 OnePoint.infty
  rw [ResidueIntegration_4.real_place_factor_size, ResidueIntegration_4.real_place_factor_size] at key
  have hs1 : ∑ v ∈ N', dist (z v) (h_loc_21597 v) ≤ N'.card * (4 * pair_indexed_matrix * T * φ) := by
    simpa using Finset.sum_le_sum fun v (_ : v ∈ N') => h_diff_64 v
  have det_eq_weight_two_minor : ∑ v ∈ N', (isi_100 (z v) + isi_100 (h_loc_21597 v)) ≤ N'.card * (4 * pair_indexed_matrix * T) := by
    simpa using Finset.sum_le_sum fun v (_ : v ∈ N') => hme_111 v
  have h_le_5896 : 0 ≤ ∑ v ∈ N', dist (z v) (h_loc_21597 v) := Finset.sum_nonneg fun _ _ => dist_nonneg
  have height_bound_prod := mul_le_mul hs1 det_eq_weight_two_minor (Finset.sum_nonneg fun v _ => add_nonneg dist_nonneg dist_nonneg)
    (by positivity)
  nlinarith [height_bound_prod, key]

end PrimeResidue_3

end com_125.Field
