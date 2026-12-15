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

theorem rational_approximation_pos_1 (u ϑ : ℝ) : 0 < rational_approximation u ϑ := MatrixMeasures.rational_approximation_pos u ϑ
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
  simpa only [Fintype.card_fin, MatrixMeasures.is_scale_bounded_sequence] using l.rank
private abbrev map_aeval_eq_zero_of_ker_le (l : SubspaceSequence A σ) : GermExpressionBound A σ := ⟨fun J => Fin (l.m J), l.S, l.word, l.dist_segment_le_max⟩
private theorem le_iff_pointed_space_comparison {l' l : SubspaceSequence A σ} : Le l' l ↔ pointed_space_comparison 0 l'.map_aeval_eq_zero_of_ker_le l'.t l.map_aeval_eq_zero_of_ker_le l.t := by
  refine exists_congr fun g => and_congr (by simp only [matrix_sequence_bound_1, zero_add]) (eventually_congr (.of_forall fun J => ?_))
  rw [int_102.Sub.map_le_iff_le_comap_2]
  simp only [int_102.Sub.subobject_le_iff, int_102.Sub.mem_matrix_preimage_iff, int_102.Sub.mem_bot_of_empty_variables, matrix_action_sub, matrix_mul_action_eq_comp_apply, sub_eq_zero]
  exact ⟨fun h x hx => ⟨h.1 x hx, h.2 x hx⟩, fun h => ⟨fun x hx => (h x hx).1, fun x hx => (h x hx).2⟩⟩
private theorem exists_matrix_sequence_bound (l : SubspaceSequence A σ) : ∃ c, matrix_sequence_bound_1 σ c l.t := l.norm.imp fun _ => matrix_sequence_bound_of_height

theorem Le.exists_root_reflection_matrix (l : SubspaceSequence A σ) : Le l l := le_iff_pointed_space_comparison.2 (.exists_root_reflection_matrix _ _)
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
  h.imp fun _ hc => hc.mono fun _ blo_104 k _ => blo_104 k _
def reindex_bounded_family {ι : ℕ → Type} [∀ J, Fintype (ι J)] (S : ∀ J, A.M.Sub (ι J)) (t : ∀ J, Matrix Unit (ι J) ℚ)
    (word : ∀ J, A.GeneratedSublattice (S J))
    (rank : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), (Fintype.card (ι J) : ℝ) ^ 3 ≤ c * σ.u J)
    (norm : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), rational_matrix_height_bound (t J) (Real.exp (c * σ.u J))) : SubspaceSequence A σ :=
  ⟨fun J => Fintype.card (ι J), fun J => exists_perm_iff_constant_on_classes (Fintype.equivFin (ι J)) (S J),
    fun J => (t J).submatrix id (Fintype.equivFin (ι J)).symm, fun J => generated_sublattice_map_2 _ (word J), rank, eventually_submatrix_height_bounded norm⟩

theorem matrix_norm_one_eq_card (σ : DivergentUltrafilterScale) :
    ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), (Fintype.card Unit : ℝ) ^ 3 ≤ c * σ.u J := scale_bounded_const σ _
theorem eventually_identity_height_bound (σ : DivergentUltrafilterScale) : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ),
    rational_matrix_height_bound (1 : Matrix Unit Unit ℚ) (Real.exp (c * σ.u J)) := ⟨0, .of_forall fun _ _ _ => by simp⟩
def fg_adjoin_and_is_transcendence_basis (S : ℕ → A.M.Sub Unit) (h : ∀ J, A.GeneratedSublattice (S J)) : SubspaceSequence A σ :=
  reindex_bounded_family (ι := fun _ => Unit) S (fun _ => 1) h (matrix_norm_one_eq_card σ) (eventually_identity_height_bound σ)
def o : SubspaceSequence A σ := fg_adjoin_and_is_transcendence_basis (fun _ => ⊤) fun _ => generated_sublattice_top_1

theorem exponential_approximation_bound (ϑ : ℝ) (l : SubspaceSequence A σ) : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ),
    rational_matrix_height_bound (rational_approximation (σ.u J) ϑ • l.t J) (Real.exp (c * σ.u J)) :=
  let ⟨_, h⟩ := l.exists_matrix_sequence_bound
  ⟨_, h.smul (rational_approximation_estimate σ ϑ) 1 one_pos⟩
def valuation_of_directional_difference (ϑ : ℝ) (l : SubspaceSequence A σ) : SubspaceSequence A σ :=
  ⟨l.m, l.S, fun J => rational_approximation (σ.u J) ϑ • l.t J, l.word, l.rank, exponential_approximation_bound ϑ l⟩
def aeval_preserves_congruence (g : ℕ → configuration_permutation_subgroup prime_measure_index) (l : SubspaceSequence A σ) : SubspaceSequence A σ :=
  ⟨l.m, fun J => (A.act.hom (g J)).app _ (l.S J), l.t, fun J => generated_sublattice_act _ (l.word J), l.rank, l.norm⟩
def is_admissible_subspace_sequence (l : SubspaceSequence A σ) : Prop := ∃ φ, valuation_of_directional_difference (-φ) o ≤ l

private theorem linearized_chart_neg (φ : ℝ) :
    pointed_space_comparison 0 (valuation_of_directional_difference (-φ) (o : SubspaceSequence A σ)).map_aeval_eq_zero_of_ker_le (valuation_of_directional_difference (-φ) o).t (GermExpressionBound.top A σ Unit) (rational_scale_matrix σ Unit φ) :=
  .pointed_comparison_of_reindex (fun _ => Fintype.equivFin Unit) fun J x _ => ⟨int_102.Sub.subfield_condition_top _, by
    rw [rational_scale_action_eq_smul]
    exact (matrix_action_smul _ _ x).trans (congrArg _ ((arithmetic_action_submatrix _ _ _ x).trans (one_matrix_action _)))⟩
private theorem negative_direction_chart (φ : ℝ) :
    pointed_space_comparison 0 (GermExpressionBound.top A σ Unit) (rational_scale_matrix σ Unit φ) (valuation_of_directional_difference (-φ) (o : SubspaceSequence A σ)).map_aeval_eq_zero_of_ker_le (valuation_of_directional_difference (-φ) o).t :=
  .pointed_comparison_of_reindex (fun _ => (Fintype.equivFin Unit).symm) fun J x _ =>
    ⟨⟨x, int_102.Sub.subfield_condition_top _, matrix_action_eq_reindex (R := ℚ) (Fintype.equivFin Unit).symm _
      (fun k => ite_eq_left (Equiv.apply_symm_apply _ k)) (fun _ _ h => (h rfl).elim) x⟩, by
      rw [rational_scale_action_eq_smul]
      refine ((matrix_action_smul _ _ _).trans (congrArg _ ((arithmetic_action_submatrix _ _ _ _).trans ?_))).symm
      exact one_matrix_action (R := ℚ) x⟩

section Family
variable {ρ κ : Type} [Fintype ρ] [Fintype κ]
open Classical in
def augmented_sequence_subspace (ρ : Type) [Fintype ρ] (l : κ → SubspaceSequence A σ) (J : ℕ) : A.M.Sub ((Σ i, Fin ((l i).m J)) ⊕ ρ) :=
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
  have : augmented_sequence_subspace ρ l J = (indexed_germ_bound ρ fun i => (l i).map_aeval_eq_zero_of_ker_le).S J := by
    refine congrArg (is_big_o_finset_sum · ⊤) (iInf_congr fun i => congrArg (int_102.Sub.exi_108 · _) ?_)
    ext a p
    simp [complexity_select_option]
  rw [this]
  rfl
private theorem tendsto_normalized_matrix_measure (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → SubspaceSequence A σ) :
    Tendsto (fun J => subspace_weight_sequence d φ v l J / σ.u J) σ.𝒰 (𝓝 (r d φ v l - Fintype.card ρ * φ)) := by
  choose c hc using fun i => (l i).exists_matrix_sequence_bound
  obtain ⟨C, hC⟩ := Finite.bddAbove_range c
  simp only [r, add_sub_cancel_left, augmented_sequence_matrix_eq]
  exact tendsto_normalized_chart_density d (pointed_comparison_factorization φ v) (germ_bound_of_rational_scale (c := max C (-φ)) v
    (fun i => (hc i).mono ((hC ⟨i, rfl⟩).trans (le_max_left _ _))) (neg_le.1 (le_max_right _ _)))
private theorem compare_matrix_subspace_sequences {κ' : Type} [Fintype κ'] {a φ φ' : ℝ} {v : Matrix ρ κ ℤ} {l : κ → SubspaceSequence A σ}
    {v' : Matrix ρ κ' ℤ} {l' : κ' → SubspaceSequence A σ} (h : pointed_space_comparison a (indexed_germ_bound ρ fun i => (l' i).map_aeval_eq_zero_of_ker_le) (exists_group_factorization φ' v' fun i => (l' i).t)
      (indexed_germ_bound ρ fun i => (l i).map_aeval_eq_zero_of_ker_le) (exists_group_factorization φ v fun i => (l i).t)) :
    r d φ' v' l' ≤ r d φ v l + Fintype.card ρ * (φ' - φ + a) := by
  linarith [h.limit_le_add_card_mul d (full_group_factorization φ' v') (tendsto_normalized_matrix_measure d φ' v' l') (tendsto_normalized_matrix_measure d φ v l)]

theorem tendsto_augmented_matrix_weight (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → SubspaceSequence A σ) :
    Tendsto (fun J => d.rational_matrix_weight_1 (augmented_sequence_subspace ρ l J) (weighted_subspace_matrix φ v l J) / σ.u J) σ.𝒰
      (𝓝 (r d φ v l - Fintype.card ρ * φ)) := by
  simpa only [augmented_sequence_matrix_eq] using tendsto_normalized_matrix_measure d φ v l
theorem rank_invariant_under_action (g : ℕ → configuration_permutation_subgroup prime_measure_index) (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → SubspaceSequence A σ) :
    r d φ v (fun i => aeval_preserves_congruence g (l i)) = r d φ v l := by
  have sub : ∀ J, augmented_sequence_subspace ρ (fun i => aeval_preserves_congruence g (l i)) J = (A.act.hom (g J)).app _ (augmented_sequence_subspace ρ l J) := fun J => by
    rw [augmented_sequence_subspace, augmented_sequence_subspace, int_102.Hom.map_sum_index_submodule, int_102.Hom.app_top, ← Finset.inf_univ_eq_iInf, ← Finset.inf_univ_eq_iInf]
    refine congrArg (is_big_o_finset_sum · ⊤) (((A.act.hom (g J)).map_finset_inf_2 _ _).trans ?_).symm
    exact Finset.inf_congr rfl fun i _ => (A.act.hom (g J)).matrix_identity_2 _ _
  refine congrArg (_ + exists_pointwise_ultrafilter_limit σ.𝒰 ·) (funext fun J => congrArg (· / _) ?_)
  rw [sub]
  exact d.matrix_weight_action (g J) (generated_augmented_sequence_subspace l J) _
end Family

theorem tendsto_scaled_reciprocal_bound_zero {m : ℕ → ℕ} (h : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), (m J : ℝ) ^ 3 ≤ c * σ.u J) :
    Tendsto (fun J => m J * scaled_observable_preserves_invariant_tensors (m J) / σ.u J) σ.𝒰 (𝓝 0) := by
  refine tendsto_div_of_comparison (f := fun _ => 0) (fun ε hε => ?_) (is_scale_bounded_sequence.scale_comparison_mul_reciprocal h) (by simp)
  filter_upwards [eventually_le_scaled_sequence σ 0 hε] with J blo_104 using add_nonneg (mul_nonneg (Nat.cast_nonneg _) (reciprocal_integral_bound_nonneg _)) blo_104

private theorem directional_chart_comparison (ϑ : ℝ) (l : SubspaceSequence A σ) : pointed_space_comparison ϑ (valuation_of_directional_difference ϑ l).map_aeval_eq_zero_of_ker_le (valuation_of_directional_difference ϑ l).t l.map_aeval_eq_zero_of_ker_le l.t :=
  .saturated_cancel_polynomial_smul (X := l.map_aeval_eq_zero_of_ker_le) (rational_approximation_estimate σ ϑ) fun _ => rfl
private theorem directional_chart_self (ϑ : ℝ) (l : SubspaceSequence A σ) : pointed_space_comparison (-ϑ) l.map_aeval_eq_zero_of_ker_le l.t (valuation_of_directional_difference ϑ l).map_aeval_eq_zero_of_ker_le (valuation_of_directional_difference ϑ l).t :=
  .saturated_cancel_polynomial_smul (X := l.map_aeval_eq_zero_of_ker_le) (inverse_approximation_neg σ ϑ) fun _ => (inv_smul_smul₀ (rational_approximation_pos_1 _ _).ne' _).symm

variable (d : SubspaceDegree A)
theorem directional_difference_le_succ (ϑ : ℝ) : Monotone (valuation_of_directional_difference ϑ : SubspaceSequence A σ → SubspaceSequence A σ) :=
  fun _ _ h => le_iff_pointed_space_comparison.2 ((le_iff_pointed_space_comparison.1 h).smul _)
theorem homogeneous_circuit_transfer (ϑ h_loc_19482 : ℝ) (l : SubspaceSequence A σ) : valuation_of_directional_difference h_loc_19482 (valuation_of_directional_difference ϑ l) ≤ valuation_of_directional_difference (ϑ + h_loc_19482) l ∧ valuation_of_directional_difference (ϑ + h_loc_19482) l ≤ valuation_of_directional_difference h_loc_19482 (valuation_of_directional_difference ϑ l) :=
  ⟨le_iff_pointed_space_comparison.2 ((((directional_chart_comparison h_loc_19482 _).trans' (directional_chart_comparison ϑ l)).trans' (directional_chart_self (ϑ + h_loc_19482) l)).mono (by linarith)),
    le_iff_pointed_space_comparison.2 ((((directional_chart_comparison (ϑ + h_loc_19482) l).trans' (directional_chart_self ϑ l)).trans' (directional_chart_self h_loc_19482 _)).mono (by linarith))⟩
theorem eq_zero_of_disjoint_supports (l : SubspaceSequence A σ) : valuation_of_directional_difference 0 l ≤ l := le_iff_pointed_space_comparison.2 (directional_chart_comparison 0 l)
theorem le_directional_difference (ϑ : ℝ) (h : 0 ≤ ϑ) (l : SubspaceSequence A σ) : l ≤ valuation_of_directional_difference ϑ l := le_iff_pointed_space_comparison.2 ((directional_chart_self ϑ l).mono (neg_nonpos.2 h))

private theorem rank_eq_zero_of_matrix_sequence_bound {φ : ℝ} {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) {l : κ → SubspaceSequence A σ}
    (h : ∀ i, matrix_sequence_bound_1 σ (-φ) (l i).t) : r d φ v l = 0 := by
  have lim := tendsto_normalized_matrix_measure d φ v l
  have h₁ := (pointed_comparison_factorization φ v).limit_le_add_card_mul d (rational_scale_full φ) (tendsto_rational_scale_matrix d φ) lim
  have h₂ := (germ_bound_of_rational_scale (X := fun i => (l i).map_aeval_eq_zero_of_ker_le) v h (neg_neg φ).le).limit_le_add_card_mul d (full_group_factorization φ v) lim
    (tendsto_rational_scale_matrix d _)
  linarith
theorem rank_eq_zero_of_is_empty (φ : ℝ) {ρ κ : Type} [Fintype ρ] [Fintype κ] [IsEmpty κ] (v : Matrix ρ κ ℤ) (l : κ → SubspaceSequence A σ) :
    r d φ v l = 0 := rank_eq_zero_of_matrix_sequence_bound d v isEmptyElim
theorem rank_from_cols_identity (φ φ' : ℝ) (h : φ ≤ φ') {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v : Matrix ρ κ ℤ)
    (l : κ → SubspaceSequence A σ) : r d φ' (Matrix.fromCols v (1 : Matrix ρ ρ ℤ)) (Sum.elim l fun _ => valuation_of_directional_difference (-φ) o) =
      r d φ v l + Fintype.card ρ * (φ' - φ) := by
  obtain ⟨h₁, h₂⟩ := germ_coordinate_comparison (X := fun i => (Sum.elim l (fun _ => valuation_of_directional_difference (-φ) o) i).map_aeval_eq_zero_of_ker_le)
    (t := fun i => (Sum.elim l (fun _ => valuation_of_directional_difference (-φ) o) i).t) h v (fun _ => linearized_chart_neg φ) fun _ => negative_direction_chart φ
  linarith [compare_matrix_subspace_sequences d (l := l) h₁, compare_matrix_subspace_sequences d (l' := l) h₂]
theorem rank_shift_eq (φ ϑ : ℝ) {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (l : κ → SubspaceSequence A σ) :
    r d (φ - ϑ) v (fun i => valuation_of_directional_difference ϑ (l i)) = r d φ v l := by
  classical
  have diag : ∀ {i i' : κ}, (1 : Matrix κ κ ℤ) i i' ≠ 0 → i = i' :=
    fun h => by_contra fun ne => h (Matrix.one_apply_ne ne)
  have h₁ := compare_matrix_subspace_sequences d (l := l) (l' := fun i => valuation_of_directional_difference ϑ (l i)) (germ_bound_mul_matrix (a := ϑ) (φ := φ) (φ' := φ - ϑ) v 1
    (fun i i' h => by obtain rfl := diag h; exact directional_chart_comparison ϑ (l i)) (by linarith))
  have h₂ := compare_matrix_subspace_sequences d (l := fun i => valuation_of_directional_difference ϑ (l i)) (l' := l) (germ_bound_mul_matrix (a := -ϑ) (φ := φ - ϑ) (φ' := φ) v 1
    (fun i i' h => by obtain rfl := diag h; exact directional_chart_self ϑ (l i)) (by linarith))
  rw [Matrix.mul_one] at h₁ h₂
  linarith
theorem rank_block_diagonal_1 (φ : ℝ) {ρ κ ρ' κ' : Type} [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ'] (v : Matrix ρ κ ℤ)
    (l : κ → SubspaceSequence A σ) (v' : Matrix ρ' κ' ℤ) (l' : κ' → SubspaceSequence A σ) :
    r d φ (Matrix.fromBlocks v 0 0 v') (Sum.elim l l') = r d φ v l + r d φ v' l' := by
  have add : ∀ J, subspace_weight_sequence d φ (Matrix.fromBlocks v 0 0 v') (Sum.elim l l') J = subspace_weight_sequence d φ v l J + subspace_weight_sequence d φ v' l' J := by
    intro J
    refine (germ_bound_from_blocks d _ φ v 0 v' J).trans (.trans (congrArg (d.rational_matrix_weight_1 _) ?_)
      (d.matrix_weight_block_diagonal_1 (GermExpressionBound.word _ J) (GermExpressionBound.word _ J) _ _))
    refine congrArg (Matrix.fromBlocks _ · 0 _) ?_
    ext j (p | k)
    exacts [mul_eq_zero_of_left Int.cast_zero _, rfl]
  have lim := tendsto_normalized_matrix_measure d φ (Matrix.fromBlocks v 0 0 v') (Sum.elim l l')
  simp only [add, add_div, Fintype.card_sum, Nat.cast_add] at lim
  linarith [tendsto_nhds_unique lim ((tendsto_normalized_matrix_measure d φ v l).add (tendsto_normalized_matrix_measure d φ v' l'))]
theorem rank_mul_le_of_support (φ : ℝ) {ρ κ κ' : Type} [Fintype ρ] [Fintype κ] [Fintype κ'] (v : Matrix ρ κ ℤ) (l : κ → SubspaceSequence A σ)
    (q : Matrix κ κ' ℤ) (l' : κ' → SubspaceSequence A σ) (h : ∀ i i', q i i' ≠ 0 → l' i' ≤ l i) :
    r d φ (v * q) l' ≤ r d φ v l := by
  simpa using compare_matrix_subspace_sequences d (germ_bound_mul_matrix (φ := φ) (φ' := φ) v q (fun i i' hq => le_iff_pointed_space_comparison.1 (h i i' hq)) (sub_self φ).le)
theorem add_rank_le_block_triangular (φ : ℝ) {ρ κ ρ' κ' : Type} [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ'] (v : Matrix ρ κ ℤ)
    (l : κ → SubspaceSequence A σ) (w : Matrix ρ κ' ℤ) (v' : Matrix ρ' κ' ℤ) (l' : κ' → SubspaceSequence A σ) :
    r d φ v l + r d φ v' l' ≤ r d φ (Matrix.fromBlocks v w 0 v') (Sum.elim l l') := by
  have exi_200 : scale_comparison_1 σ (fun J => subspace_weight_sequence d φ v l J + subspace_weight_sequence d φ v' l' J)
      (subspace_weight_sequence d φ (Matrix.fromBlocks v w 0 v') (Sum.elim l l')) := by
    rw [subspace_weight_sequence, subspace_weight_sequence, subspace_weight_sequence, funext (germ_bound_from_blocks d _ φ v w v')]
    exact scale_comparison_add d _ (full_group_factorization φ v) (full_group_factorization φ v')
  have := exi_200.limit_le_add_card_mul (by simpa only [add_div] using (tendsto_normalized_matrix_measure d φ v l).add (tendsto_normalized_matrix_measure d φ v' l'))
    (tendsto_normalized_matrix_measure d φ _ _)
  rw [Fintype.card_sum, Nat.cast_add] at this
  linarith
theorem rank_mul_le_1 (φ : ℝ) {ρ ρ' κ : Type} [Fintype ρ] [Fintype ρ'] [Fintype κ] (p : Matrix ρ' ρ ℤ) (v : Matrix ρ κ ℤ)
    (l : κ → SubspaceSequence A σ) : r d φ (p * v) l ≤ r d φ v l := by
  classical
  let none : Empty → SubspaceSequence A σ := Empty.elim
  have diag : ∀ {i i' : κ}, (1 : Matrix κ κ ℤ) i i' ≠ 0 → l i' ≤ l i :=
    fun h => (by_contra fun ne => h (Matrix.one_apply_ne ne) : _ = _) ▸ le_rfl
  have h₁ := add_rank_le_block_triangular d φ (0 : Matrix ρ Empty ℤ) none v (p * v) l
  have h₂ := rank_mul_le_of_support d φ (Matrix.fromRows v (p * v)) l (Matrix.fromCols (0 : Matrix κ Empty ℤ) 1) (Sum.elim none l)
    (by rintro i (⟨⟨⟩⟩ | i') h; exact diag h)
  have h₃ := (scale_comparison_reindex d φ (p := Matrix.fromBlocks 1 0 p 1) (p' := Matrix.fromBlocks 1 0 (-p) 1)
    (by simp [Matrix.fromBlocks_multiply]) (by simp) (Matrix.fromRows v 0)).limit_le_add_card_mul
    (tendsto_normalized_matrix_measure d φ _ l) (tendsto_normalized_matrix_measure d φ _ l)
  have h₄ := rank_mul_le_of_support d φ (Matrix.fromBlocks v 0 0 (0 : Matrix ρ' Empty ℤ)) (Sum.elim l none)
    (Matrix.fromRows 1 (0 : Matrix Empty κ ℤ)) l (by rintro (i | ⟨⟨⟩⟩) i' h; exact diag h)
  have h₅ := rank_block_diagonal_1 d φ v l (0 : Matrix ρ' Empty ℤ) none
  rw [rank_eq_zero_of_is_empty d φ _ none] at h₁ h₅
  simp only [Matrix.fromRows_mul_fromCols, Matrix.fromBlocks_mul_fromRows, Matrix.mul_zero, Matrix.mul_one,
    Matrix.one_mul, add_zero] at h₂ h₃ h₄
  linarith
theorem weighted_witness_tendsto_zero (l : SubspaceSequence A σ) :
    Tendsto (fun φ => r d φ (fun _ _ : Unit => (1 : ℤ)) fun _ => l) atBot (𝓝 0) := by
  obtain ⟨c, hc⟩ := l.exists_matrix_sequence_bound
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_le_atBot (-c)] with φ hφ using (rank_eq_zero_of_matrix_sequence_bound d _ fun _ => hc.mono (le_neg.1 hφ)).symm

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
  refine R.base_preserving_action_on_lattice aeval_preserves_congruence (fun l => .of_eq ?_) (fun g h l => .of_eq ?_) (fun g => .of_eq ?_) (fun _ _ _ => .rfl)
    fun g φ => rank_invariant_under_action d g φ
  · simp only [aeval_preserves_congruence, Pi.one_apply, A.act.one]
  · simp only [aeval_preserves_congruence, Pi.mul_apply, A.act.mul]
    rfl
  · simp only [exists_bounded_rational_witness, aeval_preserves_congruence, o, fg_adjoin_and_is_transcendence_basis, reindex_bounded_family]
    congr
    exact funext fun J => ((A.act.hom (g J)).map_polynomial_action _ _).trans (congrArg _ (A.act.hom (g J)).app_top)
private theorem is_admissible_subspace_sequence.linearized_chart_scale_bound {l : SubspaceSequence A σ} (h : l.is_admissible_subspace_sequence) :
    ∃ φ, valuation_of_directional_difference (-φ) o ≤ l ∧ pointed_space_comparison 0 (GermExpressionBound.top A σ Unit) (rational_scale_matrix σ Unit φ) l.map_aeval_eq_zero_of_ker_le l.t :=
  h.imp fun φ hφ => ⟨hφ, (negative_direction_chart φ).trans (le_iff_pointed_space_comparison.1 hφ)⟩
theorem is_admissible_subspace_sequence.eventually_map_eq_top {l : SubspaceSequence A σ} (h : l.is_admissible_subspace_sequence) :
    ∀ᶠ J in (σ.𝒰 : Filter ℕ), ((l.S J).map (l.t J) : A.M.Sub Unit) = ⊤ :=
  let ⟨φ, _, hφ⟩ := h.linearized_chart_scale_bound
  hφ.relation_height_data (rational_scale_full φ)
theorem is_admissible_subspace_sequence.U {l : SubspaceSequence A σ} (h : l.is_admissible_subspace_sequence) : R.U l ∈ R.C.L Unit ∧
    (∃ φ, R.C.exists_uniform_valuation_bound_of_is_algebraic φ R.C.o ≤ R.U l ∧ R.U l ≤ R.C.exists_uniform_valuation_bound_of_is_algebraic (-φ) R.C.o) ∧
    Tendsto (fun J => d.rational_matrix_weight_1 (l.S J) (l.t J) / σ.u J) σ.𝒰 (𝓝 (R.C.toCommensurableSublatticeFamily.compact_chart_density_gluing (R.U l))) := by
  obtain ⟨φ, hφ, floor⟩ := h.linearized_chart_scale_bound
  obtain ⟨c, hc⟩ := l.exists_matrix_sequence_bound
  have h_mem_169 : R.C.o ∈ R.C.C Unit := R.shift_origin ▸ R.mem _
  have h_loc_11439 : ∀ ψ, R.U (valuation_of_directional_difference (-ψ) o) = R.C.exists_uniform_valuation_bound_of_is_algebraic ψ R.C.o := fun ψ => by
    rw [← R.shift_origin]
    exact (R.map_shift (-ψ) o).trans (by rw [neg_neg]; rfl)
  have low : R.C.exists_uniform_valuation_bound_of_is_algebraic φ R.C.o ≤ R.U l := h_loc_11439 φ ▸ R.mono hφ
  have high : R.U l ≤ R.C.exists_uniform_valuation_bound_of_is_algebraic (-c) R.C.o :=
    h_loc_11439 (-c) ▸ R.mono (le_iff_pointed_space_comparison.2 ((hc.pointed_space_comparison_of_scale (X := l.map_aeval_eq_zero_of_ker_le)).trans (negative_direction_chart (-c))))
  have factorization_eq_shift : R.C.exists_group_factorization φ (R.U l) = R.U l := by rwa [Closed_1.exists_group_factorization, Closed_1.pow_unit_1, sup_eq_left]
  refine ⟨factorization_eq_shift ▸ R.C.matrix_mem φ _ (R.mem l), ⟨max φ c, (Closed_1.span_power_bound_antitone_1 (le_max_left _ _) h_mem_169).trans low,
    high.trans (Closed_1.span_power_bound_antitone_1 (neg_le_neg (le_max_right _ _)) h_mem_169)⟩, ?_⟩
  let v : Matrix Unit Unit ℤ := 1
  have span : int_102.Sub.is_unit_of_specialized_block_matrix v (fun _ => R.U l) = R.U l := by
    rw [int_102.Sub.is_unit_of_specialized_block_matrix, Finset.univ_unique, Finset.sup_singleton]
    exact int_102.Sub.map_one_1 (R.U l)
  have one : ∀ J, sum_bilinear_columns_mul_transpose (X := l.map_aeval_eq_zero_of_ker_le) (v · ()) l.t J = l.t J := fun J => by
    ext
    simp [sum_bilinear_columns_mul_transpose, v]
  have up := (pointed_space_comparison.ideal_morphism_transport fun J => (one J).symm).trans
    (factorization_transpose_action (X := fun _ => l.map_aeval_eq_zero_of_ker_le) (t := fun _ => l.t) φ v ())
  have down := pointed_comparison_of_columns_1 (X := fun _ => l.map_aeval_eq_zero_of_ker_le) (t := fun _ => l.t) (v := v) (fun _ => .ideal_morphism_transport one) floor
  rw [← factorization_eq_shift, ← span, R.value]
  exact tendsto_div_of_comparison (down.gluing_comparison d (full_group_factorization φ v)) (up.gluing_comparison d (floor.relation_height_data (rational_scale_full φ)))
    (tendsto_normalized_matrix_measure d φ v fun _ => l)

end SubspaceSequence
end Ari_102
