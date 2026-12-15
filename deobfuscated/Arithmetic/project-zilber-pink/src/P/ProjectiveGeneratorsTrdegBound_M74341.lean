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
variable {A : DenseRationalPlaceSystem} {σ : DivergentUltrafilterScale} {ρ ρ' κ κ' : Type} [Fintype ρ] [Fintype ρ'] [Fintype κ]
  [Fintype κ'] {a : ℝ}

section h_arg_2071
variable {X X' : GermExpressionBound A σ} {t : X.upper_half_plane_relation Unit} {t' : X'.upper_half_plane_relation Unit}

def sum_bilinear_columns_mul_transpose (v : ρ → ℤ) (t : X.upper_half_plane_relation Unit) : X.upper_half_plane_relation ρ := fun J => of fun j i => v j * t J () i

omit [Fintype ρ] in
theorem bilinear_columns_eq_mul (v : ρ → ℤ) (t : X.upper_half_plane_relation Unit) :
    sum_bilinear_columns_mul_transpose v t = fun J => (of fun j (_ : Unit) => (v j : ℚ)) * t J := by
  funext J; ext j i; simp [sum_bilinear_columns_mul_transpose, Matrix.mul_apply]

omit [Fintype ρ] in
theorem pointed_space_comparison.sum_bilinear_columns_mul_transpose (h : pointed_space_comparison a X' t' X t) (v : ρ → ℤ) : pointed_space_comparison a X' (sum_bilinear_columns_mul_transpose v t') X (sum_bilinear_columns_mul_transpose v t) := by
  rw [bilinear_columns_eq_mul, bilinear_columns_eq_mul]; exact h.mul _

theorem matrix_sequence_bound_1.sum_bilinear_columns_mul_transpose (h : matrix_sequence_bound_1 σ a t) (v : ρ → ℤ) : matrix_sequence_bound_1 σ a (sum_bilinear_columns_mul_transpose v t) := by
  rw [bilinear_columns_eq_mul]; exact (matrix_sequence_bound_1.mul (by simpa using scale_bounded_const σ 1) (matrix_sequence_bound_const _) h).mono (by simp)

theorem pointed_comparison_of_columns [DecidableEq ρ] {φ : ℝ} {s : X.upper_half_plane_relation ρ} (h : ∀ j, pointed_space_comparison a (GermExpressionBound.top A σ Unit)
    (sum_bilinear_columns_mul_transpose (X := GermExpressionBound.top A σ Unit) (fun k => (1 : Matrix ρ ρ ℤ) k j) (rational_scale_matrix σ Unit φ)) X s) :
    pointed_space_comparison a (GermExpressionBound.top A σ ρ) (rational_scale_matrix σ ρ φ) X s := by
  refine zero_add a ▸ (pointed_space_comparison.pointed_comparison_of_reindex (X := GermExpressionBound.finsum_sigma_of_finite_support fun _ : ρ => GermExpressionBound.top A σ Unit) (fun _ => Sigma.fst)
    fun J x _ => ⟨GermExpressionBound.mem_sigma_space_iff.2 fun _ => subfield_condition_top _, ?_⟩).trans' (pointed_space_comparison.finsum_sigma_of_finite_support h)
  funext k
  simp [binary_map_apply_eq_sum, exists_independent_test_columns, sum_bilinear_columns_mul_transpose, scale_matrix_entry, Matrix.one_apply, Fintype.sum_sigma, ite_smul]

end h_arg_2071

theorem pointed_comparison_vector (v : ρ → ℤ) (φ : ℝ) :
    pointed_space_comparison 0 (GermExpressionBound.top A σ Unit) (sum_bilinear_columns_mul_transpose (X := GermExpressionBound.top A σ Unit) v (rational_scale_matrix σ Unit φ)) (GermExpressionBound.top A σ ρ)
      (rational_scale_matrix σ ρ φ) := by
  refine ⟨_, matrix_sequence_bound_const (σ := σ) (of fun j (_ : Unit) => (v j : ℚ)), .of_forall fun J x _ =>
    ⟨subfield_condition_top _, ?_⟩⟩
  rw [rational_scale_action_eq_smul]; funext k; simp [binary_map_apply_eq_sum, sum_bilinear_columns_mul_transpose, scale_matrix_entry, mul_smul, smul_comm _ (rational_approximation _ _)]

variable {X : κ → GermExpressionBound A σ} {X' : κ' → GermExpressionBound A σ} {t : ∀ i, (X i).upper_half_plane_relation Unit} {t' : ∀ i, (X' i).upper_half_plane_relation Unit}

def pro_100 (v : Matrix ρ κ ℤ) (t : ∀ i, (X i).upper_half_plane_relation Unit) : (GermExpressionBound.finsum_sigma_of_finite_support X).upper_half_plane_relation ρ :=
  exists_independent_test_columns fun i => sum_bilinear_columns_mul_transpose (v · i) (t i)
abbrev indexed_germ_bound (ρ : Type) [Fintype ρ] (X : κ → GermExpressionBound A σ) : GermExpressionBound A σ := (GermExpressionBound.finsum_sigma_of_finite_support X).plane_curve_parametrization_sum (GermExpressionBound.top A σ ρ)
def exists_group_factorization (φ : ℝ) (v : Matrix ρ κ ℤ) (t : ∀ i, (X i).upper_half_plane_relation Unit) : (indexed_germ_bound ρ X).upper_half_plane_relation ρ :=
  fun J => fromCols (pro_100 v t J) (rational_scale_matrix σ ρ φ J)

theorem mem_indexed_space_iff {J : ℕ} {x} :
    x ∈ ((indexed_germ_bound ρ X).S J).1 ↔ ∀ i, (fun b => x (.inl ⟨i, b⟩)) ∈ ((X i).S J).1 :=
  mem_sum_index_submodule_iff.trans ((and_iff_left (subfield_condition_top _)).trans GermExpressionBound.mem_sigma_space_iff)

theorem pointed_comparison_matrix (φ : ℝ) (v : Matrix ρ κ ℤ) :
    pointed_space_comparison 0 (GermExpressionBound.finsum_sigma_of_finite_support X) (pro_100 v t) (indexed_germ_bound ρ X) (exists_group_factorization φ v t) := pointed_space_comparison.prime_power_window_inl _ _ _ _

theorem pointed_comparison_factorization (φ : ℝ) (v : Matrix ρ κ ℤ) :
    pointed_space_comparison 0 (GermExpressionBound.top A σ ρ) (rational_scale_matrix σ ρ φ) (indexed_germ_bound ρ X) (exists_group_factorization φ v t) := pointed_space_comparison.exists_growth_model_of_invariance _ _ _ _

theorem factorization_transpose_action (φ : ℝ) (v : Matrix ρ κ ℤ) (i : κ) :
    pointed_space_comparison 0 (X i) (sum_bilinear_columns_mul_transpose (v · i) (t i)) (indexed_germ_bound ρ X) (exists_group_factorization φ v t) :=
  (pointed_space_comparison.exists_adjoin_lift X _ i).trans (pointed_comparison_matrix φ v)

theorem full_group_factorization (φ : ℝ) (v : Matrix ρ κ ℤ) : Full_1 (indexed_germ_bound ρ X) (exists_group_factorization φ v t) :=
  (pointed_comparison_factorization φ v).relation_height_data (rational_scale_full φ)

theorem pointed_comparison_of_columns_1 {φ : ℝ} {v : Matrix ρ κ ℤ} {Y : GermExpressionBound A σ} {s : Y.upper_half_plane_relation ρ}
    (h : ∀ i, pointed_space_comparison a (X i) (sum_bilinear_columns_mul_transpose (v · i) (t i)) Y s) (h' : pointed_space_comparison a (GermExpressionBound.top A σ ρ) (rational_scale_matrix σ ρ φ) Y s) :
    pointed_space_comparison a (indexed_germ_bound ρ X) (exists_group_factorization φ v t) Y s := (pointed_space_comparison.finsum_sigma_of_finite_support h).plane_curve_parametrization_sum h'

theorem germ_bound_of_rational_scale {φ c : ℝ} (v : Matrix ρ κ ℤ) (h : ∀ i, matrix_sequence_bound_1 σ c (t i)) (hc : -c ≤ φ) :
    pointed_space_comparison 0 (indexed_germ_bound ρ X) (exists_group_factorization φ v t) (GermExpressionBound.top A σ ρ) (rational_scale_matrix σ ρ (-c)) :=
  pointed_comparison_of_columns_1 (fun i => ((h i).sum_bilinear_columns_mul_transpose _).pointed_space_comparison_of_scale) ((scale_matrix_comparison (-c) φ).mono (by linarith))

theorem germ_bound_mul_matrix {φ φ' : ℝ} (v : Matrix ρ κ ℤ) (q : Matrix κ κ' ℤ)
    (h : ∀ i i', q i i' ≠ 0 → pointed_space_comparison a (X' i') (t' i') (X i) (t i)) (hφ : φ - φ' ≤ a) :
    pointed_space_comparison a (indexed_germ_bound ρ X') (exists_group_factorization φ' (v * q) t') (indexed_germ_bound ρ X) (exists_group_factorization φ v t) := by
  refine pointed_comparison_of_columns_1 (fun i' => ?_) (((scale_matrix_comparison φ φ').mono hφ).trans (pointed_comparison_factorization φ v))
  rw [show sum_bilinear_columns_mul_transpose ((v * q) · i') (t' i') = fun J => ∑ i, (q i i' : ℚ) • sum_bilinear_columns_mul_transpose (v · i) (t' i') J by
    funext J; ext j b
    simp only [sum_bilinear_columns_mul_transpose, Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, of_apply, smul_eq_mul,
      Int.cast_sum, Int.cast_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring]
  refine pointed_space_comparison.pol_100 _ fun i => ?_
  by_cases hq : q i i' = 0
  · simpa [hq] using pointed_space_comparison.exists_bounded_local_ideal_expansion
  · exact (((pointed_space_comparison.saturated_cancel_polynomial_smul (constant_rational_scale σ _) fun _ => rfl).trans' ((h i i' hq).sum_bilinear_columns_mul_transpose _)).trans
      (factorization_transpose_action φ v i)).mono (by simp)

theorem germ_coordinate_comparison [DecidableEq ρ] {X : κ ⊕ ρ → GermExpressionBound A σ} {t : ∀ i, (X i).upper_half_plane_relation Unit} {φ φ' : ℝ}
    (hφ : φ ≤ φ') (v : Matrix ρ κ ℤ)
    (h : ∀ j, pointed_space_comparison 0 (X (.inr j)) (t (.inr j)) (GermExpressionBound.top A σ Unit) (rational_scale_matrix σ Unit φ))
    (h' : ∀ j, pointed_space_comparison 0 (GermExpressionBound.top A σ Unit) (rational_scale_matrix σ Unit φ) (X (.inr j)) (t (.inr j))) :
    pointed_space_comparison 0 (indexed_germ_bound ρ X) (exists_group_factorization φ' (fromCols v 1) t) (indexed_germ_bound ρ fun i => X (.inl i))
      (exists_group_factorization φ v fun i => t (.inl i)) ∧
    pointed_space_comparison 0 (indexed_germ_bound ρ fun i => X (.inl i)) (exists_group_factorization φ v fun i => t (.inl i)) (indexed_germ_bound ρ X)
      (exists_group_factorization φ' (fromCols v 1) t) :=
  ⟨pointed_comparison_of_columns_1 (Sum.rec (factorization_transpose_action φ v) fun j =>
      (((h j).sum_bilinear_columns_mul_transpose _).trans (pointed_comparison_vector _ φ)).trans (pointed_comparison_factorization φ v))
      (((scale_matrix_comparison φ φ').mono (by linarith)).trans (pointed_comparison_factorization φ v)),
    pointed_comparison_of_columns_1 (fun k => factorization_transpose_action φ' (fromCols v 1) (.inl k))
      (pointed_comparison_of_columns fun j => ((h' j).sum_bilinear_columns_mul_transpose _).trans (factorization_transpose_action φ' (fromCols v 1) (.inr j)))⟩

theorem scale_comparison_reindex (d : SubspaceDegree A) [DecidableEq ρ] (φ : ℝ) {p p' : Matrix ρ ρ ℤ} (hp : p * p' = 1)
    (det : p.det = 1) (v : Matrix ρ κ ℤ) :
    scale_comparison_1 σ (compact_chart_density_gluing d (indexed_germ_bound ρ X) (exists_group_factorization φ (p * v) t)) (compact_chart_density_gluing d (indexed_germ_bound ρ X) (exists_group_factorization φ v t)) := by
  set P := (Int.castRingHom ℚ).mapMatrix p
  have hP : P * (Int.castRingHom ℚ).mapMatrix p' = 1 := by rw [← map_mul, hp, _root_.map_one]
  have hB : pointed_space_comparison 0 (indexed_germ_bound ρ X) (exists_group_factorization φ (p * v) t) (indexed_germ_bound ρ X) fun J => P * exists_group_factorization φ v t J := by
    refine pointed_comparison_of_columns_1 (fun i => ?_) (pointed_space_comparison.trans ⟨_, matrix_sequence_bound_const (σ := σ)
      ((Int.castRingHom ℚ).mapMatrix p'), .of_forall fun J x _ => ⟨subfield_condition_top _, ?_⟩⟩
      ((pointed_comparison_factorization φ v).mul fun _ => P))
    · rw [show sum_bilinear_columns_mul_transpose ((p * v) · i) (t i) = fun J => P * sum_bilinear_columns_mul_transpose (v · i) (t i) J by
        funext J; ext j b; simp [P, sum_bilinear_columns_mul_transpose, Matrix.mul_apply, Finset.sum_mul, mul_assoc]]
      exact (factorization_transpose_action φ v i).mul _
    · rw [matrix_mul_action_eq_comp_apply, rational_scale_action_eq_smul, rational_scale_action_eq_smul, _root_.map_smul, ← matrix_mul_action_eq_comp_apply, hP, one_matrix_action]
  refine (hB.gluing_comparison d (full_group_factorization φ _)).trans fun ε hε => ?_
  filter_upwards [full_group_factorization (t := t) φ v, eventually_scale_bounds σ] with J blo_104 pos
  have hd : P.det = 1 := by rw [← RingHom.map_det, det, _root_.map_one]
  simp only [compact_chart_density_gluing, d.rational_weight_mul_1 ((indexed_germ_bound ρ X).word J) blo_104 (hd ▸ one_ne_zero), hd]
  simp; positivity

theorem germ_bound_from_blocks (d : SubspaceDegree A) {X : κ ⊕ κ' → GermExpressionBound A σ} (t : ∀ i, (X i).upper_half_plane_relation Unit) (φ : ℝ)
    (v : Matrix ρ κ ℤ) (w : Matrix ρ κ' ℤ) (v' : Matrix ρ' κ' ℤ) (J : ℕ) :
    compact_chart_density_gluing d (indexed_germ_bound (ρ ⊕ ρ') X) (exists_group_factorization φ (fromBlocks v w 0 v') t) J =
      compact_chart_density_gluing d ((indexed_germ_bound ρ fun i => X (.inl i)).plane_curve_parametrization_sum (indexed_germ_bound ρ' fun i => X (.inr i))) (fun J =>
        fromBlocks (exists_group_factorization φ v (fun i => t (.inl i)) J) (fromCols (pro_100 w (fun i => t (.inr i)) J) 0) 0
          (exists_group_factorization φ v' (fun i => t (.inr i)) J)) J := by
  let f : ((Σ k, (X (.inl k)).ι J) ⊕ ρ) ⊕ ((Σ k, (X (.inr k)).ι J) ⊕ ρ') →
      (Σ i, (X i).ι J) ⊕ (ρ ⊕ ρ')
    | .inl (.inl ⟨k, b⟩) => .inl ⟨.inl k, b⟩ | .inl (.inr j) => .inr (.inl j)
    | .inr (.inl ⟨k, b⟩) => .inl ⟨.inr k, b⟩ | .inr (.inr j) => .inr (.inr j)
  let g : (Σ i, (X i).ι J) ⊕ (ρ ⊕ ρ') →
      ((Σ k, (X (.inl k)).ι J) ⊕ ρ) ⊕ ((Σ k, (X (.inr k)).ι J) ⊕ ρ')
    | .inl ⟨.inl k, b⟩ => .inl (.inl ⟨k, b⟩) | .inl ⟨.inr k, b⟩ => .inr (.inl ⟨k, b⟩)
    | .inr (.inl j) => .inl (.inr j) | .inr (.inr j) => .inr (.inr j)
  let e : _ ≃ _ := ⟨f, g, by rintro ((⟨_, _⟩ | _) | (⟨_, _⟩ | _)) <;> rfl,
    by rintro (⟨_ | _, _⟩ | _ | _) <;> rfl⟩
  refine rational_matrix_weight_reindex d e (generated_sublattice_combine ((indexed_germ_bound ρ _).word J) ((indexed_germ_bound ρ' _).word J)) (fun x => ?_) ?_
  · rw [mem_indexed_space_iff, mem_sum_index_submodule_iff, mem_indexed_space_iff, mem_indexed_space_iff]
    exact ⟨fun h => ⟨fun k => h (.inl k), fun k => h (.inr k)⟩, fun h => Sum.rec h.1 h.2⟩
  · rintro (k | k) ((⟨c, b⟩ | j) | (⟨c, b⟩ | j)) <;>
      simp [e, f, exists_group_factorization, pro_100, exists_independent_test_columns, sum_bilinear_columns_mul_transpose, scale_matrix_entry] <;> split_ifs <;> simp_all

end MatrixMeasures
end Ari_102
