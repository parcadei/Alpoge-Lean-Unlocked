module

public import P.CompactChartDensityGluing_M52287

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
open MetricCone Had_100
namespace MatrixMeasures
open DenseRationalPlaceSystem int_102.Sub Matrix
variable {A : DenseRationalPlaceSystem} {σ : DivergentUltrafilterScale} {ρ ρ' κ κ' : Type} [Fintype ρ] [Fintype ρ'] [Fintype κ] [Fintype κ'] {a : ℝ}

section h_arg_2071
variable {X X' : GermExpressionBound A σ} {t : X.upper_half_plane_relation Unit} {t' : X'.upper_half_plane_relation Unit}

def sum_bilinear_columns_mul_transpose (v : ρ → ℤ) (t : X.upper_half_plane_relation Unit) : X.upper_half_plane_relation ρ := fun J => of fun j i => v j * t J () i

omit [Fintype ρ] in
theorem bilinear_columns_eq_mul (v : ρ → ℤ) (t : X.upper_half_plane_relation Unit) : sum_bilinear_columns_mul_transpose v t = fun J => (of fun j (_ : Unit) => (v j : ℚ)) * t J := by
  ext J j i
  simp [sum_bilinear_columns_mul_transpose, Matrix.mul_apply]

omit [Fintype ρ] in
theorem pointed_space_comparison.sum_bilinear_columns_mul_transpose (h : pointed_space_comparison a X' t' X t) (v : ρ → ℤ) : pointed_space_comparison a X' (sum_bilinear_columns_mul_transpose v t') X (sum_bilinear_columns_mul_transpose v t) := by
  simpa only [bilinear_columns_eq_mul] using h.mul fun _ => of fun j (_ : Unit) => (v j : ℚ)

theorem matrix_sequence_bound_1.sum_bilinear_columns_mul_transpose (h : matrix_sequence_bound_1 σ a t) (v : ρ → ℤ) : matrix_sequence_bound_1 σ a (sum_bilinear_columns_mul_transpose v t) := by
  simpa only [bilinear_columns_eq_mul, zero_add] using (matrix_sequence_bound_const (of fun j (_ : Unit) => (v j : ℚ))).mul (scale_bounded_const σ _) h

theorem pointed_comparison_vector (v : ρ → ℤ) (φ : ℝ) :
    pointed_space_comparison 0 (GermExpressionBound.top A σ Unit) (sum_bilinear_columns_mul_transpose (X := GermExpressionBound.top A σ Unit) v (rational_scale_matrix σ Unit φ)) (GermExpressionBound.top A σ ρ) (rational_scale_matrix σ ρ φ) := by
  refine ⟨_, matrix_sequence_bound_const (of fun j (_ : Unit) => (v j : ℚ)), .of_forall fun J x _ => ⟨subfield_condition_top _, ?_⟩⟩
  rw [bilinear_columns_eq_mul, matrix_mul_action_eq_comp_apply, rational_scale_action_eq_smul, rational_scale_action_eq_smul, _root_.map_smul]

theorem pointed_comparison_of_columns [DecidableEq ρ] {φ : ℝ} {s : X.upper_half_plane_relation ρ} (h : ∀ j, pointed_space_comparison a (GermExpressionBound.top A σ Unit)
    (sum_bilinear_columns_mul_transpose (X := GermExpressionBound.top A σ Unit) (fun k => (1 : Matrix ρ ρ ℤ) k j) (rational_scale_matrix σ Unit φ)) X s) :
    pointed_space_comparison a (GermExpressionBound.top A σ ρ) (rational_scale_matrix σ ρ φ) X s := by
  let col (j : ρ) := sum_bilinear_columns_mul_transpose (X := GermExpressionBound.top A σ Unit) (fun k => (1 : Matrix ρ ρ ℤ) k j) (rational_scale_matrix σ Unit φ)
  have one : ∀ j, pointed_space_comparison 0 (GermExpressionBound.top A σ ρ) (fun J => col j J * complexity_select_option ℚ fun _ : Unit => j) (GermExpressionBound.top A σ Unit) (col j) :=
    fun j => .pointed_comparison_of_reindex (fun _ _ => j) fun J x _ => ⟨subfield_condition_top _, by rw [matrix_mul_action_eq_comp_apply, action_select_eq_comp]⟩
  have sum := pointed_space_comparison.pol_100 Finset.univ fun j => (one j).trans' (h j)
  rw [zero_add] at sum
  convert sum using 2 with J
  ext k i
  simp [col, sum_bilinear_columns_mul_transpose, rational_scale_matrix, complexity_select_option, Matrix.sum_apply, Matrix.mul_apply, one_apply, eq_comm]
end h_arg_2071

variable {X : κ → GermExpressionBound A σ} {X' : κ' → GermExpressionBound A σ} {t : ∀ i, (X i).upper_half_plane_relation Unit} {t' : ∀ i, (X' i).upper_half_plane_relation Unit}

def pro_100 (v : Matrix ρ κ ℤ) (t : ∀ i, (X i).upper_half_plane_relation Unit) : (GermExpressionBound.finsum_sigma_of_finite_support X).upper_half_plane_relation ρ := exists_independent_test_columns fun i => sum_bilinear_columns_mul_transpose (v · i) (t i)
abbrev indexed_germ_bound (ρ : Type) [Fintype ρ] (X : κ → GermExpressionBound A σ) : GermExpressionBound A σ := (GermExpressionBound.finsum_sigma_of_finite_support X).plane_curve_parametrization_sum (GermExpressionBound.top A σ ρ)
def exists_group_factorization (φ : ℝ) (v : Matrix ρ κ ℤ) (t : ∀ i, (X i).upper_half_plane_relation Unit) : (indexed_germ_bound ρ X).upper_half_plane_relation ρ :=
  fun J => fromCols (pro_100 v t J) (rational_scale_matrix σ ρ φ J)

theorem mem_indexed_space_iff {J : ℕ} {x} :
    x ∈ ((indexed_germ_bound ρ X).S J).1 ↔ ∀ i, (fun b => x (.inl ⟨i, b⟩)) ∈ ((X i).S J).1 :=
  (and_iff_left (subfield_condition_top _)).trans GermExpressionBound.mem_sigma_space_iff

theorem pointed_comparison_matrix (φ : ℝ) (v : Matrix ρ κ ℤ) : pointed_space_comparison 0 (GermExpressionBound.finsum_sigma_of_finite_support X) (pro_100 v t) (indexed_germ_bound ρ X) (exists_group_factorization φ v t) :=
  .prime_power_window_inl _ (GermExpressionBound.top A σ ρ) _ _
theorem pointed_comparison_factorization (φ : ℝ) (v : Matrix ρ κ ℤ) : pointed_space_comparison 0 (GermExpressionBound.top A σ ρ) (rational_scale_matrix σ ρ φ) (indexed_germ_bound ρ X) (exists_group_factorization φ v t) :=
  .exists_growth_model_of_invariance _ (GermExpressionBound.top A σ ρ) _ _
theorem factorization_transpose_action (φ : ℝ) (v : Matrix ρ κ ℤ) (i : κ) :
    pointed_space_comparison 0 (X i) (sum_bilinear_columns_mul_transpose (v · i) (t i)) (indexed_germ_bound ρ X) (exists_group_factorization φ v t) :=
  (pointed_space_comparison.exists_adjoin_lift X (fun i => sum_bilinear_columns_mul_transpose (v · i) (t i)) i).trans (pointed_comparison_matrix φ v)
theorem full_group_factorization (φ : ℝ) (v : Matrix ρ κ ℤ) : Full_1 (indexed_germ_bound ρ X) (exists_group_factorization φ v t) := (pointed_comparison_factorization φ v).relation_height_data (rational_scale_full φ)

theorem pointed_comparison_of_columns_1 {φ : ℝ} {v : Matrix ρ κ ℤ} {Y : GermExpressionBound A σ} {s : Y.upper_half_plane_relation ρ}
    (h : ∀ i, pointed_space_comparison a (X i) (sum_bilinear_columns_mul_transpose (v · i) (t i)) Y s) (h' : pointed_space_comparison a (GermExpressionBound.top A σ ρ) (rational_scale_matrix σ ρ φ) Y s) :
    pointed_space_comparison a (indexed_germ_bound ρ X) (exists_group_factorization φ v t) Y s :=
  (pointed_space_comparison.finsum_sigma_of_finite_support h).plane_curve_parametrization_sum h'

theorem germ_bound_of_rational_scale {φ c : ℝ} (v : Matrix ρ κ ℤ) (h : ∀ i, matrix_sequence_bound_1 σ c (t i)) (hc : -c ≤ φ) :
    pointed_space_comparison 0 (indexed_germ_bound ρ X) (exists_group_factorization φ v t) (GermExpressionBound.top A σ ρ) (rational_scale_matrix σ ρ (-c)) :=
  pointed_comparison_of_columns_1 (fun i => ((h i).sum_bilinear_columns_mul_transpose _).pointed_space_comparison_of_scale) ((scale_matrix_comparison _ _).mono (by linarith))

theorem germ_bound_mul_matrix {φ φ' : ℝ} (v : Matrix ρ κ ℤ) (q : Matrix κ κ' ℤ)
    (h : ∀ i i', q i i' ≠ 0 → pointed_space_comparison a (X' i') (t' i') (X i) (t i)) (hφ : φ - φ' ≤ a) :
    pointed_space_comparison a (indexed_germ_bound ρ X') (exists_group_factorization φ' (v * q) t') (indexed_germ_bound ρ X) (exists_group_factorization φ v t) := by
  refine pointed_comparison_of_columns_1 (fun i' => ?_) (((scale_matrix_comparison φ φ').mono hφ).trans (pointed_comparison_factorization φ v))
  have term : ∀ i, pointed_space_comparison a (X' i') (fun J => (q i i' : ℚ) • sum_bilinear_columns_mul_transpose (v · i) (t' i') J) (indexed_germ_bound ρ X) (exists_group_factorization φ v t) := by
    intro i
    by_cases hq : q i i' = 0
    · simpa only [hq, Int.cast_zero, zero_smul] using pointed_space_comparison.exists_bounded_local_ideal_expansion
    · have := (pointed_space_comparison.saturated_cancel_polynomial_smul (constant_rational_scale σ (q i i')) fun _ => rfl).trans' ((h i i' hq).sum_bilinear_columns_mul_transpose (v · i))
      rw [zero_add] at this
      exact this.trans (factorization_transpose_action φ v i)
  convert pointed_space_comparison.pol_100 Finset.univ term using 2 with J
  ext j k
  simp [sum_bilinear_columns_mul_transpose, Matrix.sum_apply, Matrix.mul_apply, Finset.sum_mul, mul_left_comm, mul_assoc]

theorem germ_coordinate_comparison [DecidableEq ρ] {X : κ ⊕ ρ → GermExpressionBound A σ} {t : ∀ i, (X i).upper_half_plane_relation Unit} {φ φ' : ℝ} (hφ : φ ≤ φ')
    (v : Matrix ρ κ ℤ) (h : ∀ j, pointed_space_comparison 0 (X (.inr j)) (t (.inr j)) (GermExpressionBound.top A σ Unit) (rational_scale_matrix σ Unit φ))
    (h' : ∀ j, pointed_space_comparison 0 (GermExpressionBound.top A σ Unit) (rational_scale_matrix σ Unit φ) (X (.inr j)) (t (.inr j))) :
    pointed_space_comparison 0 (indexed_germ_bound ρ X) (exists_group_factorization φ' (fromCols v 1) t) (indexed_germ_bound ρ fun i => X (.inl i)) (exists_group_factorization φ v fun i => t (.inl i)) ∧
    pointed_space_comparison 0 (indexed_germ_bound ρ fun i => X (.inl i)) (exists_group_factorization φ v fun i => t (.inl i)) (indexed_germ_bound ρ X) (exists_group_factorization φ' (fromCols v 1) t) := by
  refine ⟨pointed_comparison_of_columns_1 ?_ (((scale_matrix_comparison φ φ').mono (by linarith)).trans (pointed_comparison_factorization φ v)),
    pointed_comparison_of_columns_1 (fun i => factorization_transpose_action φ' (fromCols v 1) (.inl i))
      (pointed_comparison_of_columns fun j => ((h' j).sum_bilinear_columns_mul_transpose _).trans (factorization_transpose_action φ' (fromCols v 1) (.inr j)))⟩
  rintro (i | j)
  · exact factorization_transpose_action (X := fun i => X (.inl i)) (t := fun i => t (.inl i)) φ v i
  · exact (((h j).sum_bilinear_columns_mul_transpose _).trans (pointed_comparison_vector _ φ)).trans (pointed_comparison_factorization φ v)

theorem scale_comparison_reindex (d : SubspaceDegree A) [DecidableEq ρ] (φ : ℝ) {p p' : Matrix ρ ρ ℤ} (hp : p * p' = 1)
    (det : p.det = 1) (v : Matrix ρ κ ℤ) :
    scale_comparison_1 σ (compact_chart_density_gluing d (indexed_germ_bound ρ X) (exists_group_factorization φ (p * v) t)) (compact_chart_density_gluing d (indexed_germ_bound ρ X) (exists_group_factorization φ v t)) := by
  have le : pointed_space_comparison 0 (indexed_germ_bound ρ X) (exists_group_factorization φ (p * v) t) (indexed_germ_bound ρ X) fun J => cast_int_matrix ℚ p * exists_group_factorization φ v t J := by
    refine pointed_comparison_of_columns_1 (fun i => .trans (.ideal_morphism_transport fun J => ?_) ((factorization_transpose_action φ v i).mul fun _ => cast_int_matrix ℚ p))
      (.trans ⟨_, matrix_sequence_bound_const (cast_int_matrix ℚ p'), .of_forall fun J x _ => ⟨subfield_condition_top _, ?_⟩⟩
        ((pointed_comparison_factorization φ v).mul fun _ => cast_int_matrix ℚ p))
    · ext j k
      simp [sum_bilinear_columns_mul_transpose, Matrix.mul_apply, Finset.sum_mul, mul_assoc]
    · have : cast_int_matrix ℚ p * cast_int_matrix ℚ p' = 1 := by
        rw [cast_int_matrix, cast_int_matrix, ← Matrix.map_mul_intCast, hp, Matrix.map_one _ Int.cast_zero Int.cast_one]
      rw [matrix_mul_action_eq_comp_apply, rational_scale_action_eq_smul, rational_scale_action_eq_smul, _root_.map_smul, matrix_action_comp_1, this, one_matrix_action]
  have period_uniformization_change_basis : (cast_int_matrix ℚ p).det = 1 := by rw [← Int.cast_det, det, Int.cast_one]
  refine (le.gluing_comparison d (full_group_factorization φ _)).trans fun ε hε => ?_
  filter_upwards [full_group_factorization (t := t) φ v, eventually_le_scaled_sequence σ 0 hε] with J full blo_104
  rw [compact_chart_density_gluing, d.rational_weight_mul_1 ((indexed_germ_bound ρ X).word J) full (period_uniformization_change_basis ▸ one_ne_zero), period_uniformization_change_basis]
  simpa [compact_chart_density_gluing] using blo_104

theorem germ_bound_from_blocks (d : SubspaceDegree A) {X : κ ⊕ κ' → GermExpressionBound A σ} (t : ∀ i, (X i).upper_half_plane_relation Unit) (φ : ℝ)
    (v : Matrix ρ κ ℤ) (w : Matrix ρ κ' ℤ) (v' : Matrix ρ' κ' ℤ) (J : ℕ) :
    compact_chart_density_gluing d (indexed_germ_bound (ρ ⊕ ρ') X) (exists_group_factorization φ (fromBlocks v w 0 v') t) J =
      compact_chart_density_gluing d ((indexed_germ_bound ρ fun i => X (.inl i)).plane_curve_parametrization_sum (indexed_germ_bound ρ' fun i => X (.inr i))) (fun J =>
        fromBlocks (exists_group_factorization φ v (fun i => t (.inl i)) J) (fromCols (pro_100 w (fun i => t (.inr i)) J) 0) 0
          (exists_group_factorization φ v' (fun i => t (.inr i)) J)) J := by
  classical
  refine rational_matrix_weight_reindex d ((Equiv.sumSumSumComm _ _ _ _).trans
    ((Equiv.sumSigmaDistrib fun i => (X i).ι J).symm.sumCongr (Equiv.refl _))) (GermExpressionBound.word _ J) (fun x => ?_) ?_
  · refine mem_indexed_space_iff.trans (Sum.forall.trans (mem_sum_index_submodule_iff.trans ?_).symm)
    exact and_congr (mem_indexed_space_iff (X := fun i => X (.inl i))) (mem_indexed_space_iff (X := fun i => X (.inr i)))
  · rintro (k | k) ((⟨i, b⟩ | j) | (⟨i, b⟩ | j)) <;>
      simp [exists_group_factorization, pro_100, exists_independent_test_columns, sum_bilinear_columns_mul_transpose, scale_matrix_entry]

end MatrixMeasures
end Ari_102
