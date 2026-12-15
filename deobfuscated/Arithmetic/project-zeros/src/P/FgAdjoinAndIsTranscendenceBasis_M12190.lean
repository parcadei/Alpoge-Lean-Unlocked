module

public import P.ExistsBoundedIndexSpanningFamily_M22145
public import P.ExistsUniformWittBound_M47425
public import P.EventuallyScaleBounds_M65319
import P.ProjectiveGeneratorsTrdegBound_M74341

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
open MetricCone Had_100

theorem rational_approximation_pos_1 (u ϑ : ℝ) : 0 < rational_approximation u ϑ :=
  MatrixMeasures.rational_approximation_pos u ϑ
theorem log_rational_approximation_error {u : ℝ} (hu : 0 ≤ u) (ϑ : ℝ) : |Real.log (rational_approximation u ϑ) - ϑ * u| ≤ Real.log 2 :=
  MatrixMeasures.log_rational_approximation_bound hu ϑ
structure SubspaceSequence (A : DenseRationalPlaceSystem) (σ : DivergentUltrafilterScale) where
  m : ℕ → ℕ
  S : ∀ J, A.M.Sub (Fin (m J))
  t : ∀ J, Matrix Unit (Fin (m J)) ℚ
  word : ∀ J, A.GeneratedSublattice (S J)
  rank : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), (m J : ℝ) ^ 3 ≤ c * σ.u J
  norm : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), rational_matrix_height_bound (t J) (Real.exp (c * σ.u J))

namespace SubspaceSequence
open DenseRationalPlaceSystem MatrixMeasures
variable {A : DenseRationalPlaceSystem} {σ : DivergentUltrafilterScale}

def Le (l' l : SubspaceSequence A σ) : Prop := ∃ g : ∀ J, Matrix (Fin (l.m J)) (Fin (l'.m J)) ℚ,
  (∀ ε > 0, ∀ᶠ J in (σ.𝒰 : Filter ℕ), rational_matrix_height_bound (g J) (Real.exp (ε * σ.u J))) ∧
  ∀ᶠ J in (σ.𝒰 : Filter ℕ), ((l'.S J).map (g J) : A.M.Sub _) ≤ l.S J ∧
    l'.S J ≤ int_102.Sub.exi_108 (l'.t J - l.t J * g J) ⊥

private theorem dist_segment_le_max (l : SubspaceSequence A σ) : MatrixMeasures.is_scale_bounded_sequence σ fun J => Fintype.card (Fin (l.m J)) := by
  simpa [MatrixMeasures.is_scale_bounded_sequence] using l.rank
private abbrev map_aeval_eq_zero_of_ker_le (l : SubspaceSequence A σ) : GermExpressionBound A σ := ⟨fun J => Fin (l.m J), l.S, l.word, l.dist_segment_le_max⟩
private theorem le_iff_pointed_space_comparison {l' l : SubspaceSequence A σ} : Le l' l ↔ pointed_space_comparison 0 l'.map_aeval_eq_zero_of_ker_le l'.t l.map_aeval_eq_zero_of_ker_le l.t := by
  refine exists_congr fun g => and_congr (by simp [matrix_sequence_bound_1]) (eventually_congr (.of_forall
      fun J => ?_))
  rw [int_102.Sub.map_le_iff_le_comap_1]
  exact ⟨fun h x hx => ⟨h.1 hx,
    sub_eq_zero.1 (by simpa [int_102.Sub.mem_matrix_preimage_iff, int_102.Sub.mem_bot_of_empty_variables, matrix_action_sub, matrix_mul_action_eq_comp_apply] using h.2 hx)⟩,
    fun h => ⟨fun x hx => (h x hx).1, fun x hx => by
      simp [int_102.Sub.mem_matrix_preimage_iff, int_102.Sub.mem_bot_of_empty_variables, matrix_action_sub, matrix_mul_action_eq_comp_apply, (h x hx).2]⟩⟩
private theorem exists_matrix_sequence_bound (l : SubspaceSequence A σ) : ∃ c, matrix_sequence_bound_1 σ c l.t :=
  let ⟨c, h⟩ := l.norm; ⟨c, matrix_sequence_bound_of_height h⟩
theorem Le.exists_root_reflection_matrix (l : SubspaceSequence A σ) : Le l l :=
  le_iff_pointed_space_comparison.2 (.exists_root_reflection_matrix _ _)
theorem Le.trans {l₁ l₂ l₃ : SubspaceSequence A σ} (h : Le l₁ l₂) (h' : Le l₂ l₃) : Le l₁ l₃ :=
  le_iff_pointed_space_comparison.2 ((le_iff_pointed_space_comparison.1 h).trans (le_iff_pointed_space_comparison.1 h'))
instance : Preorder (SubspaceSequence A σ) where
  le := Le
  le_refl := Le.exists_root_reflection_matrix
  le_trans _ _ _ := Le.trans

theorem eventually_submatrix_height_bounded {ι : ℕ → Type} [∀ J, Fintype (ι J)] {t : ∀ J, Matrix Unit (ι J) ℚ}
    (h : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), rational_matrix_height_bound (t J) (Real.exp (c * σ.u J))) :
    ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ),
      rational_matrix_height_bound ((t J).submatrix id (Fintype.equivFin (ι J)).symm) (Real.exp (c * σ.u J)) :=
  let ⟨c, h⟩ := h; ⟨c, h.mono fun _ blo_104 _ _ => blo_104 _ _⟩
def reindex_bounded_family {ι : ℕ → Type} [∀ J, Fintype (ι J)] (S : ∀ J, A.M.Sub (ι J)) (t : ∀ J, Matrix Unit (ι J) ℚ)
    (word : ∀ J, A.GeneratedSublattice (S J))
    (rank : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), (Fintype.card (ι J) : ℝ) ^ 3 ≤ c * σ.u J)
    (norm : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), rational_matrix_height_bound (t J) (Real.exp (c * σ.u J))) : SubspaceSequence A σ :=
  ⟨fun J => Fintype.card (ι J), fun J => exists_perm_iff_constant_on_classes (Fintype.equivFin (ι J)) (S J),
    fun J => (t J).submatrix id (Fintype.equivFin (ι J)).symm, fun J => generated_sublattice_map_2 _ (word J), rank,
        eventually_submatrix_height_bounded norm⟩

theorem matrix_norm_one_eq_card (σ : DivergentUltrafilterScale) :
    ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), (Fintype.card Unit : ℝ) ^ 3 ≤ c * σ.u J :=
  ⟨1, eventually_le_scaled_sequence σ _ one_pos⟩
theorem eventually_identity_height_bound (σ : DivergentUltrafilterScale) : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ),
    rational_matrix_height_bound (1 : Matrix Unit Unit ℚ) (Real.exp (c * σ.u J)) :=
  ⟨0, .of_forall fun _ ⟨⟩ ⟨⟩ => by simp⟩
def fg_adjoin_and_is_transcendence_basis (S : ℕ → A.M.Sub Unit) (h : ∀ J, A.GeneratedSublattice (S J)) : SubspaceSequence A σ :=
  reindex_bounded_family (ι := fun _ => Unit) S (fun _ => 1) h (matrix_norm_one_eq_card σ) (eventually_identity_height_bound σ)
def o : SubspaceSequence A σ := fg_adjoin_and_is_transcendence_basis (fun _ => ⊤) fun _ => generated_sublattice_top_1

theorem exponential_approximation_bound (ϑ : ℝ) (l : SubspaceSequence A σ) : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ),
    rational_matrix_height_bound (rational_approximation (σ.u J) ϑ • l.t J) (Real.exp (c * σ.u J)) :=
  let ⟨c, h⟩ := l.norm; ⟨ϑ + c + 1, matrix_sequence_bound_1.smul (rational_approximation_estimate σ ϑ) (matrix_sequence_bound_of_height h) 1 one_pos⟩
def valuation_of_directional_difference (ϑ : ℝ) (l : SubspaceSequence A σ) : SubspaceSequence A σ :=
  ⟨l.m, l.S, fun J => rational_approximation (σ.u J) ϑ • l.t J, l.word, l.rank, exponential_approximation_bound ϑ l⟩
def aeval_preserves_congruence (g : ℕ → configuration_permutation_subgroup prime_measure_index) (l : SubspaceSequence A σ) : SubspaceSequence A σ :=
  ⟨l.m, fun J => (A.act.hom (g J)).app _ (l.S J), l.t, fun J => generated_sublattice_act _ (l.word J),
      l.rank, l.norm⟩
def is_admissible_subspace_sequence (l : SubspaceSequence A σ) : Prop := ∃ φ, valuation_of_directional_difference (-φ) o ≤ l

private theorem linearized_chart_neg (φ : ℝ) :
    pointed_space_comparison 0 (valuation_of_directional_difference (-φ) (o : SubspaceSequence A σ)).map_aeval_eq_zero_of_ker_le (valuation_of_directional_difference (-φ) o).t (GermExpressionBound.top A σ Unit) (rational_scale_matrix σ Unit φ) :=
  .pointed_comparison_of_reindex (fun _ => Fintype.equivFin Unit) fun J x _ => ⟨int_102.Sub.subfield_condition_top _, by
    simp only [valuation_of_directional_difference, o, fg_adjoin_and_is_transcendence_basis, reindex_bounded_family]; erw [matrix_action_smul, arithmetic_action_submatrix, one_matrix_action, rational_scale_action_eq_smul]; rfl⟩
private theorem negative_direction_chart (φ : ℝ) :
    pointed_space_comparison 0 (GermExpressionBound.top A σ Unit) (rational_scale_matrix σ Unit φ) (valuation_of_directional_difference (-φ) (o : SubspaceSequence A σ)).map_aeval_eq_zero_of_ker_le (valuation_of_directional_difference (-φ) o).t :=
  .pointed_comparison_of_reindex (fun _ => (Fintype.equivFin Unit).symm) fun J x _ =>
    ⟨⟨x, int_102.Sub.subfield_condition_top _, matrix_action_eq_reindex _ (reindexing_matrix ℚ (Fintype.equivFin Unit)) (fun _ => if_pos
        (Equiv.apply_symm_apply _ _))
      (fun _ _ h => if_neg fun h' => h ((Equiv.eq_symm_apply _).2 h')) x⟩, by
      simp only [valuation_of_directional_difference, o, fg_adjoin_and_is_transcendence_basis, reindex_bounded_family]; erw [rational_scale_action_eq_smul, matrix_action_smul, arithmetic_action_submatrix, one_matrix_action]; simp
          [Function.comp_def]⟩
section Family
variable {ρ κ : Type} [Fintype ρ] [Fintype κ]
open Classical in
def augmented_sequence_subspace (ρ : Type) [Fintype ρ] (l : κ → SubspaceSequence A σ) (J : ℕ) : A.M.Sub ((Σ i, Fin ((l i).m
    J)) ⊕ ρ) :=
  is_big_o_finset_sum (⨅ i, ((l i).S J).exi_108 fun (a : Fin ((l i).m J)) (p : Σ i, Fin ((l i).m J)) =>
    if p = ⟨i, a⟩ then (1 : ℚ) else 0) ⊤
open Classical in
def weighted_subspace_matrix (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → SubspaceSequence A σ) (J : ℕ) :
    Matrix ρ ((Σ i, Fin ((l i).m J)) ⊕ ρ) ℚ :=
  Matrix.fromCols (fun j p => v j p.1 * (l p.1).t J () p.2) (rational_approximation (σ.u J) (-φ) • 1)
variable (d : SubspaceDegree A)
def r (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → SubspaceSequence A σ) : ℝ :=
  Fintype.card ρ * φ + exists_pointwise_ultrafilter_limit σ.𝒰 fun J => d.rational_matrix_weight_1 (augmented_sequence_subspace ρ l J) (weighted_subspace_matrix φ v l J) / σ.u J
theorem generated_augmented_sequence_subspace (l : κ → SubspaceSequence A σ) (J : ℕ) : A.GeneratedSublattice (augmented_sequence_subspace ρ l J) :=
  generated_sublattice_combine (generated_sublattice_finset_inf fun i => generated_sublattice_comap _ ((l i).word J)) generated_sublattice_top_1
private abbrev subspace_weight_sequence (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → SubspaceSequence A σ) : ℕ → ℝ :=
  compact_chart_density_gluing d (indexed_germ_bound ρ fun i => (l i).map_aeval_eq_zero_of_ker_le) (exists_group_factorization φ v fun i => (l i).t)
private theorem augmented_sequence_matrix_eq (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → SubspaceSequence A σ) (J : ℕ) :
    d.rational_matrix_weight_1 (augmented_sequence_subspace ρ l J) (weighted_subspace_matrix φ v l J) = subspace_weight_sequence d φ v l J := by
  unfold subspace_weight_sequence compact_chart_density_gluing augmented_sequence_subspace weighted_subspace_matrix exists_group_factorization pro_100 exists_independent_test_columns sum_bilinear_columns_mul_transpose
  congr!
  congr 1; ext a p; simp [complexity_select_option]
private theorem tendsto_normalized_matrix_measure (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → SubspaceSequence A σ) :
    Tendsto (fun J => subspace_weight_sequence d φ v l J / σ.u J) σ.𝒰 (𝓝 (r d φ v l - Fintype.card ρ * φ)) := by
  obtain ⟨C, hC⟩ := Finite.exists_le fun i => (exists_matrix_sequence_bound (l i)).choose
  unfold r; rw [add_sub_cancel_left]; simp only [augmented_sequence_matrix_eq]
  exact tendsto_normalized_chart_density d (pointed_comparison_factorization φ v) (germ_bound_of_rational_scale v (fun i => (exists_matrix_sequence_bound (l i)).choose_spec.mono
    ((hC i).trans (le_max_left _ (-φ)))) (neg_le.2 (le_max_right _ _)))
private theorem compare_matrix_subspace_sequences {κ' : Type} [Fintype κ'] {a φ φ' : ℝ} {v : Matrix ρ κ ℤ} {l : κ → SubspaceSequence A σ}
    {v' : Matrix ρ κ' ℤ} {l' : κ' → SubspaceSequence A σ} (h : pointed_space_comparison a (indexed_germ_bound ρ fun i => (l' i).map_aeval_eq_zero_of_ker_le) (exists_group_factorization φ' v' fun
        i => (l' i).t)
      (indexed_germ_bound ρ fun i => (l i).map_aeval_eq_zero_of_ker_le) (exists_group_factorization φ v fun i => (l i).t)) :
    r d φ' v' l' ≤ r d φ v l + Fintype.card ρ * (φ' - φ + a) := by
  have := h.limit_le_add_card_mul d (full_group_factorization φ' v') (tendsto_normalized_matrix_measure d φ' v' l') (tendsto_normalized_matrix_measure d φ v l)
  linarith
theorem tendsto_augmented_matrix_weight (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → SubspaceSequence A σ) :
    Tendsto (fun J => d.rational_matrix_weight_1 (augmented_sequence_subspace ρ l J) (weighted_subspace_matrix φ v l J) / σ.u J) σ.𝒰
      (𝓝 (r d φ v l - Fintype.card ρ * φ)) := by
  simpa only [augmented_sequence_matrix_eq] using tendsto_normalized_matrix_measure d φ v l
theorem rank_invariant_under_action (g : ℕ → configuration_permutation_subgroup prime_measure_index) (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → SubspaceSequence A σ) :
    r d φ v (fun i => aeval_preserves_congruence g (l i)) = r d φ v l := by
  unfold r; congr 2; funext J; congr 1
  rw [← d.matrix_weight_action (g J) (generated_augmented_sequence_subspace l J)]
  congr 1
  simp only [augmented_sequence_subspace, aeval_preserves_congruence, is_big_o_finset_sum, int_102.Hom.map_sum_index_submodule, int_102.Hom.app_top]
  rw [← Finset.inf_univ_eq_iInf, int_102.Hom.map_finset_inf_2]
  simp only [Function.comp_def, Finset.inf_univ_eq_iInf]
  exact congrArg (int_102.Sub.sum_index_submodule · ⊤) (iInf_congr fun i => ((A.act.hom (g J)).matrix_identity_2 _ _).symm)
end Family

theorem tendsto_scaled_reciprocal_bound_zero {m : ℕ → ℕ} (h : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), (m J : ℝ) ^ 3 ≤ c * σ.u J) :
    Tendsto (fun J => m J * scaled_observable_preserves_invariant_tensors (m J) / σ.u J) σ.𝒰 (𝓝 0) :=
  tendsto_div_of_comparison (f := fun _ => 0) (fun ε hε => (eventually_scale_bounds σ).mono fun J blo_104 =>
    add_nonneg (mul_nonneg (Nat.cast_nonneg _) (reciprocal_integral_bound_nonneg _)) (mul_pos hε blo_104).le) (is_scale_bounded_sequence.scale_comparison_mul_reciprocal
        h) (by simp)
private theorem directional_chart_comparison (ϑ : ℝ) (l : SubspaceSequence A σ) : pointed_space_comparison ϑ (valuation_of_directional_difference ϑ l).map_aeval_eq_zero_of_ker_le (valuation_of_directional_difference ϑ l).t l.map_aeval_eq_zero_of_ker_le l.t :=
  .saturated_cancel_polynomial_smul (rational_approximation_estimate σ ϑ) fun _ => rfl
private theorem directional_chart_self (ϑ : ℝ) (l : SubspaceSequence A σ) : pointed_space_comparison (-ϑ) l.map_aeval_eq_zero_of_ker_le l.t (valuation_of_directional_difference ϑ l).map_aeval_eq_zero_of_ker_le (valuation_of_directional_difference ϑ l).t :=
  .saturated_cancel_polynomial_smul (inverse_approximation_neg σ ϑ) fun _ => (inv_smul_smul₀ (rational_approximation_pos _ _).ne' _).symm
variable (d : SubspaceDegree A)
theorem directional_difference_le_succ (ϑ : ℝ) : Monotone (valuation_of_directional_difference ϑ : SubspaceSequence A σ → SubspaceSequence A σ) :=
  fun _ _ h => le_iff_pointed_space_comparison.2 ((le_iff_pointed_space_comparison.1 h).smul fun J => rational_approximation (σ.u J) ϑ)
theorem homogeneous_circuit_transfer (ϑ h_loc_19482 : ℝ) (l : SubspaceSequence A σ) : valuation_of_directional_difference h_loc_19482 (valuation_of_directional_difference ϑ l) ≤ valuation_of_directional_difference (ϑ + h_loc_19482) l ∧ valuation_of_directional_difference (ϑ + h_loc_19482) l ≤ valuation_of_directional_difference h_loc_19482
    (valuation_of_directional_difference ϑ l) :=
  ⟨le_iff_pointed_space_comparison.2 ((((directional_chart_comparison h_loc_19482 _).trans' (directional_chart_comparison ϑ l)).trans' (directional_chart_self _ l)).mono (by linarith)),
    le_iff_pointed_space_comparison.2 ((((directional_chart_comparison _ l).trans' (directional_chart_self ϑ l)).trans' (directional_chart_self h_loc_19482 _)).mono (by linarith))⟩
theorem eq_zero_of_disjoint_supports (l : SubspaceSequence A σ) : valuation_of_directional_difference 0 l ≤ l :=
  le_iff_pointed_space_comparison.2 (directional_chart_comparison 0 l)
theorem le_directional_difference (ϑ : ℝ) (h : 0 ≤ ϑ) (l : SubspaceSequence A σ) : l ≤ valuation_of_directional_difference ϑ l :=
  le_iff_pointed_space_comparison.2 ((directional_chart_self ϑ l).mono (by linarith))
private theorem rank_eq_zero_of_matrix_sequence_bound {φ : ℝ} {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) {l : κ
    → SubspaceSequence A σ}
    (h : ∀ i, matrix_sequence_bound_1 σ (-φ) (l i).t) : r d φ v l = 0 := by
  have h1 := (pointed_comparison_factorization φ v).limit_le_add_card_mul d (rational_scale_full φ) (tendsto_rational_scale_matrix d φ)
      (tendsto_normalized_matrix_measure d φ v l)
  have h2 := (germ_bound_of_rational_scale v h (neg_neg φ).le).limit_le_add_card_mul d (full_group_factorization φ v) (tendsto_normalized_matrix_measure d φ v l)
    (tendsto_rational_scale_matrix d _)
  linarith
theorem rank_eq_zero_of_is_empty (φ : ℝ) {ρ κ : Type} [Fintype ρ] [Fintype κ] [IsEmpty κ] (v : Matrix ρ κ ℤ) (l : κ →
    SubspaceSequence A σ) :
    r d φ v l = 0 :=
  rank_eq_zero_of_matrix_sequence_bound d v isEmptyElim
theorem rank_from_cols_identity (φ φ' : ℝ) (h : φ ≤ φ') {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v :
    Matrix ρ κ ℤ)
    (l : κ → SubspaceSequence A σ) : r d φ' (Matrix.fromCols v (1 : Matrix ρ ρ ℤ)) (Sum.elim l fun _ =>
        valuation_of_directional_difference (-φ) o) =
      r d φ v l + Fintype.card ρ * (φ' - φ) := by
  obtain ⟨h1, h2⟩ := germ_coordinate_comparison (X := fun i => (Sum.elim l (fun _ => valuation_of_directional_difference (-φ) o) i).map_aeval_eq_zero_of_ker_le)
    (t := fun i => (Sum.elim l (fun _ => valuation_of_directional_difference (-φ) o) i).t) h v (fun _ => linearized_chart_neg φ) fun _ =>
        negative_direction_chart φ
  linarith [compare_matrix_subspace_sequences d (l := l) h1, compare_matrix_subspace_sequences d (l' := l) h2]
theorem rank_shift_eq (φ ϑ : ℝ) {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (l : κ →
    SubspaceSequence A σ) :
    r d (φ - ϑ) v (fun i => valuation_of_directional_difference ϑ (l i)) = r d φ v l := by
  linarith [compare_matrix_subspace_sequences d (l := l)
    (pointed_comparison_of_columns_1 (fun i => ((directional_chart_comparison ϑ (l i)).sum_bilinear_columns_mul_transpose (v · i)).trans
      (factorization_transpose_action (X := fun i => (l i).map_aeval_eq_zero_of_ker_le) (t := fun i => (l i).t) φ v i))
      (((scale_matrix_comparison φ (φ - ϑ)).mono (by linarith)).trans (pointed_comparison_factorization φ v))),
    compare_matrix_subspace_sequences d (l' := l)
    (pointed_comparison_of_columns_1 (fun i => ((directional_chart_self ϑ (l i)).sum_bilinear_columns_mul_transpose (v · i)).trans
      (factorization_transpose_action (X := fun i => (valuation_of_directional_difference ϑ (l i)).map_aeval_eq_zero_of_ker_le) (t := fun i => (valuation_of_directional_difference ϑ (l i)).t) (φ - ϑ) v i))
      (((scale_matrix_comparison (φ - ϑ) φ).mono (by linarith)).trans (pointed_comparison_factorization (φ - ϑ) v)))]
theorem rank_block_diagonal_1 (φ : ℝ) {ρ κ ρ' κ' : Type} [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ'] (v
    : Matrix ρ κ ℤ)
    (l : κ → SubspaceSequence A σ) (v' : Matrix ρ' κ' ℤ) (l' : κ' → SubspaceSequence A σ) :
    r d φ (Matrix.fromBlocks v 0 0 v') (Sum.elim l l') = r d φ v l + r d φ v' l' := by
  have z : ∀ (Y : κ' → GermExpressionBound A σ) s J, Matrix.fromCols (pro_100 (X := Y) (0 : Matrix ρ κ' ℤ) s J) (0 :
      Matrix ρ ρ' ℚ) = 0 := fun _ _ _ => by
    ext _ (_ | _) <;> simp [pro_100, exists_independent_test_columns, sum_bilinear_columns_mul_transpose]
  have e : ∀ J, subspace_weight_sequence d φ (Matrix.fromBlocks v 0 0 v') (Sum.elim l l') J =
      subspace_weight_sequence d φ v l J + subspace_weight_sequence d φ v' l' J := fun J => by
    unfold subspace_weight_sequence; rw [germ_bound_from_blocks]; simp only [z]
    exact d.matrix_weight_block_diagonal_1 (GermExpressionBound.word _ J) (GermExpressionBound.word _ J) _ _
  have := tendsto_nhds_unique (tendsto_normalized_matrix_measure d φ (Matrix.fromBlocks v 0 0 v') (Sum.elim l l'))
    (((tendsto_normalized_matrix_measure d φ v l).add (tendsto_normalized_matrix_measure d φ v' l')).congr fun J => by rw [e, add_div])
  simp only [Fintype.card_sum, Nat.cast_add] at this; linarith
theorem rank_mul_le_of_support (φ : ℝ) {ρ κ κ' : Type} [Fintype ρ] [Fintype κ] [Fintype κ'] (v : Matrix ρ κ ℤ)
    (l : κ → SubspaceSequence A σ)
    (q : Matrix κ κ' ℤ) (l' : κ' → SubspaceSequence A σ) (h : ∀ i i', q i i' ≠ 0 → l' i' ≤ l i) :
    r d φ (v * q) l' ≤ r d φ v l := by
  simpa using compare_matrix_subspace_sequences d (germ_bound_mul_matrix v q (fun i i' hq => le_iff_pointed_space_comparison.1 (h i i' hq)) (sub_self φ).le)
theorem add_rank_le_block_triangular (φ : ℝ) {ρ κ ρ' κ' : Type} [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ'] (v
    : Matrix ρ κ ℤ)
    (l : κ → SubspaceSequence A σ) (w : Matrix ρ κ' ℤ) (v' : Matrix ρ' κ' ℤ) (l' : κ' → SubspaceSequence A σ) :
    r d φ v l + r d φ v' l' ≤ r d φ (Matrix.fromBlocks v w 0 v') (Sum.elim l l') := by
  have := (scale_comparison_add d (X := indexed_germ_bound ρ fun i => (l i).map_aeval_eq_zero_of_ker_le) (X' := indexed_germ_bound ρ' fun i => (l' i).map_aeval_eq_zero_of_ker_le)
    (fun J => Matrix.fromCols (pro_100 w (fun i => (l' i).t) J) 0) (full_group_factorization φ v) (full_group_factorization φ
        v')).limit_le_add_card_mul
    (((tendsto_normalized_matrix_measure d φ v l).add (tendsto_normalized_matrix_measure d φ v' l')).congr fun J => by rw [add_div])
    ((tendsto_normalized_matrix_measure d φ (Matrix.fromBlocks v w 0 v') (Sum.elim l l')).congr fun J => by
      unfold subspace_weight_sequence; rw [germ_bound_from_blocks]; rfl)
  simp only [Fintype.card_sum, Nat.cast_add] at this; linarith
private theorem rank_mul_le_2 {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] {p p' : Matrix ρ ρ ℤ}
    (hp : p * p' = 1) (det : p.det = 1) (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → SubspaceSequence A σ) :
    r d φ (p * v) l ≤ r d φ v l := by
  have := (scale_comparison_reindex d φ hp det v).limit_le_add_card_mul (tendsto_normalized_matrix_measure d φ (p * v) l)
      (tendsto_normalized_matrix_measure d φ v l)
  linarith
theorem rank_mul_le_1 (φ : ℝ) {ρ ρ' κ : Type} [Fintype ρ] [Fintype ρ'] [Fintype κ] (p : Matrix ρ' ρ ℤ)
    (v : Matrix ρ κ ℤ)
    (l : κ → SubspaceSequence A σ) : r d φ (p * v) l ≤ r d φ v l := by
  classical
  have t := add_rank_le_block_triangular d φ (0 : Matrix ρ Empty ℤ) Empty.elim v (p * v) l
  have m := rank_mul_le_of_support d φ (Matrix.fromBlocks v 0 (p * v) (0 : Matrix ρ' Empty ℤ)) (Sum.elim l
      Empty.elim)
    (Matrix.fromBlocks 0 1 0 0) (Sum.elim Empty.elim l) (by rintro (a | a) (b | b) h <;> simp_all
        [Matrix.one_apply])
  have e := rank_mul_le_2 d (p := Matrix.fromBlocks 1 0 p 1) (p' := Matrix.fromBlocks 1 0 (-p) 1)
    (by simp [Matrix.fromBlocks_multiply]) (by simp [Matrix.det_fromBlocks_zero₁₂]) φ
    (Matrix.fromBlocks v 0 0 (0 : Matrix ρ' Empty ℤ)) (Sum.elim l Empty.elim)
  simp [Matrix.fromBlocks_multiply, rank_block_diagonal_1, rank_eq_zero_of_is_empty] at t m e
  linarith
theorem weighted_witness_tendsto_zero (l : SubspaceSequence A σ) :
    Tendsto (fun φ => r d φ (fun _ _ : Unit => (1 : ℤ)) fun _ => l) atBot (𝓝 0) :=
  let ⟨c, hc⟩ := exists_matrix_sequence_bound l
  tendsto_const_nhds.congr' ((eventually_le_atBot (-c)).mono fun φ h =>
    (rank_eq_zero_of_matrix_sequence_bound d _ fun _ => hc.mono (by linarith)).symm)
def exists_bounded_rational_witness (σ : DivergentUltrafilterScale) : OrderedShiftAction (SubspaceSequence A σ) where
  o := o
  sh := valuation_of_directional_difference
  directional_difference_le_succ := directional_difference_le_succ
  homogeneous_circuit_transfer := homogeneous_circuit_transfer
  eq_zero_of_disjoint_supports := eq_zero_of_disjoint_supports
  le_directional_difference := le_directional_difference
  r φ := fun v l => r d φ v l
  rank_eq_zero_of_is_empty := rank_eq_zero_of_is_empty d
  rank_from_cols_identity := rank_from_cols_identity d
  rank_shift_eq := rank_shift_eq d
  rank_block_diagonal_1 := rank_block_diagonal_1 d
  rank_mul_le_of_support := rank_mul_le_of_support d
  rank_mul_le_1 := rank_mul_le_1 d
  add_rank_le_block_triangular := add_rank_le_block_triangular d
  weighted_witness_tendsto_zero := weighted_witness_tendsto_zero d

variable {d} (R : (exists_bounded_rational_witness d σ).Real)
theorem base_preserving_action_on_lattice : ∃ a : R.C.AdmissibleSubobjectAction (ℕ → configuration_permutation_subgroup prime_measure_index), ∀ g l, a.app g (R.U l) = R.U (aeval_preserves_congruence g l) := by
  exact R.base_preserving_action_on_lattice aeval_preserves_congruence (fun l => .of_eq (by cases l; simp [aeval_preserves_congruence, A.act.one]))
    (fun g h l => .of_eq (by cases l; simp [aeval_preserves_congruence, A.act.mul] <;> rfl)) (fun g => .of_eq (by
      simp only [aeval_preserves_congruence, o, fg_adjoin_and_is_transcendence_basis, reindex_bounded_family]; congr 1; funext J
      exact ((A.act.hom (g J)).map_polynomial_action _ _).trans (congrArg _ (A.act.hom (g J)).app_top)))
    (fun _ _ _ => .rfl) fun g φ _ _ _ _ => rank_invariant_under_action d g φ
private theorem is_admissible_subspace_sequence.linearized_chart_scale_bound {l : SubspaceSequence A σ} (h : l.is_admissible_subspace_sequence) :
    ∃ φ, valuation_of_directional_difference (-φ) o ≤ l ∧ pointed_space_comparison 0 (GermExpressionBound.top A σ Unit) (rational_scale_matrix σ Unit φ) l.map_aeval_eq_zero_of_ker_le l.t :=
  let ⟨φ, hφ⟩ := h; ⟨φ, hφ, (negative_direction_chart φ).trans (le_iff_pointed_space_comparison.1 hφ)⟩
theorem is_admissible_subspace_sequence.eventually_map_eq_top {l : SubspaceSequence A σ} (h : l.is_admissible_subspace_sequence) :
    ∀ᶠ J in (σ.𝒰 : Filter ℕ), ((l.S J).map (l.t J) : A.M.Sub Unit) = ⊤ :=
  let ⟨_, _, h⟩ := h.linearized_chart_scale_bound; h.relation_height_data (rational_scale_full _)
theorem is_admissible_subspace_sequence.U {l : SubspaceSequence A σ} (h : l.is_admissible_subspace_sequence) : R.U l ∈ R.C.L Unit ∧
    (∃ φ, R.C.exists_uniform_valuation_bound_of_is_algebraic φ R.C.o ≤ R.U l ∧ R.U l ≤ R.C.exists_uniform_valuation_bound_of_is_algebraic (-φ) R.C.o) ∧
    Tendsto (fun J => d.rational_matrix_weight_1 (l.S J) (l.t J) / σ.u J) σ.𝒰 (𝓝 (R.C.toCommensurableSublatticeFamily.compact_chart_density_gluing (R.U l))) := by
  obtain ⟨φ, hφ, hb⟩ := h.linearized_chart_scale_bound
  obtain ⟨c, hc⟩ := exists_matrix_sequence_bound l
  have h_loc_12973 : ∀ ϑ l, R.U (valuation_of_directional_difference ϑ l) = R.C.exists_uniform_valuation_bound_of_is_algebraic (-ϑ) (R.U l) := R.map_shift
  have uo : R.U o = R.C.o := R.shift_origin
  have om : R.C.o ∈ R.C.L Unit := int_102.Sub.pow_unit_1 R.C.o ▸ R.C.mem_valuation_subring_of_is_integral_2 Unit
  have lo : R.C.exists_uniform_valuation_bound_of_is_algebraic φ R.C.o ≤ R.U l := by simpa [h_loc_12973, uo] using R.mono hφ
  have hi : R.U l ≤ R.C.exists_uniform_valuation_bound_of_is_algebraic (-c) R.C.o := by
    simpa [h_loc_12973, uo] using R.mono (le_iff_pointed_space_comparison.2 ((matrix_sequence_bound_1.pointed_space_comparison_of_scale (X := l.map_aeval_eq_zero_of_ker_le) hc).trans
        (negative_direction_chart (-c))))
  have sp : int_102.Sub.is_unit_of_specialized_block_matrix (fun _ _ : Unit => (1 : ℤ)) (fun _ => R.U l) = R.U l := by
    simp [int_102.Sub.is_unit_of_specialized_block_matrix, int_102.Sub.homogeneous_gradient_estimate]
    convert int_102.Sub.map_one_1 (R.U l); ext ⟨⟩ ⟨⟩; simp
  have com_102 : _ = r d φ _ (fun _ => l) - _ := R.value φ (fun _ _ : Unit => (1 : ℤ)) _
  simp only [sp] at com_102
  rw [show R.C.exists_group_factorization φ (R.U l) = R.U l from sup_eq_left.2 (by rwa [int_102.Sub.pow_unit_1])] at com_102
  refine ⟨(Closed_1.mem_iff_relative_measure_ne_top (R.mem l)).2 (ne_top_of_le_ne_top
    (R.C.fin _ (Closed_1.transform_mem_of_mem φ om)).2 (R.C.toRelativeSubmoduleMeasure.rel_antitone_right_1 _ lo)),
    ⟨max φ c, (Closed_1.span_power_bound_antitone_1 (le_max_left _ _) (R.C.matrix_card_le _ om)).trans lo,
    hi.trans (Closed_1.span_power_bound_antitone_1 (neg_le_neg (le_max_right _ _)) (R.C.matrix_card_le _ om))⟩, ?_⟩
  rw [com_102]
  exact tendsto_div_of_comparison ((pointed_comparison_of_columns_1 (fun _ => pointed_space_comparison.ideal_morphism_transport fun J => by ext ⟨⟩; simp [sum_bilinear_columns_mul_transpose])
      hb).gluing_comparison d
    (full_group_factorization φ (fun _ _ : Unit => (1 : ℤ)))) (((pointed_space_comparison.ideal_morphism_transport fun J => by ext ⟨⟩; simp [sum_bilinear_columns_mul_transpose]).trans
      (factorization_transpose_action (X := fun _ : Unit => l.map_aeval_eq_zero_of_ker_le) (t := fun _ => l.t) φ (fun _ _ => 1) ())).gluing_comparison d
        (hb.relation_height_data (rational_scale_full φ))) (tendsto_normalized_matrix_measure d φ _ fun _ => l)
end SubspaceSequence
end Ari_102
