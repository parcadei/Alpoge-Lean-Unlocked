module

public import P.FgAdjoinAndIsTranscendenceBasis_M12190
public import P.Core_M38654

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
open MetricCone Had_100
namespace SubspaceSequence
open DenseRationalPlaceSystem
variable {A : DenseRationalPlaceSystem} {σ : DivergentUltrafilterScale}

section Perm
variable {ι ι' κ κ' : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']

theorem mem_reindex_iff {e : ι ≃ κ} {S : A.M.Sub ι} {x : κ → A.M.W} : x ∈ (exists_perm_iff_constant_on_classes e S).1 ↔ x ∘ e ∈ S.1 := by
  have key : ∀ z : ι → A.M.W, Ari_102.arithmeticAction_1 A.M.W (reindexing_matrix ℚ e) z = fun k => z (e.symm k) :=
    matrix_action_eq_reindex e.symm _ (fun k => by simp [reindexing_matrix]) fun k i h => by
      simp [reindexing_matrix, ← Equiv.eq_symm_apply, h]
  refine int_102.Sub.variable_pow_eq_sum_iff_map.trans ⟨?_, fun h => ⟨_, h, ?_⟩⟩
  · rintro ⟨z, hz, rfl⟩
    simpa [key, Function.comp_def] using hz
  · simp [key, Function.comp_def]
theorem rational_matrix_weight_reindex (d : SubspaceDegree A) (e : ι ≃ ι') {S : A.M.Sub ι} {S' : A.M.Sub ι'} (hS : A.GeneratedSublattice S)
    {t : Matrix κ ι ℚ} {t' : Matrix κ ι' ℚ} (hm : ∀ x, x ∈ S'.1 ↔ x ∘ e ∈ S.1)
    (ht : ∀ k i, t' k (e i) = t k i) :
    d.rational_matrix_weight_1 S' t' = d.rational_matrix_weight_1 S t := by
  have h₁ : S' = exists_perm_iff_constant_on_classes e S := int_102.Sub.ext_apply_of_mem fun x => (hm x).trans mem_reindex_iff.symm
  have h₂ : t' = t.submatrix (Equiv.refl κ).symm e.symm := by
    ext k i
    simp [← ht]
  rw [h₁, h₂, d.matrix_weight_reindex e (Equiv.refl κ) hS]
def PrescribedLocalFactors (g : Matrix ι ι' ℚ) (S' : A.M.Sub ι') (t' : Matrix Unit ι' ℚ) (S : A.M.Sub ι)
    (t : Matrix Unit ι ℚ) : Prop :=
  ∀ x ∈ S'.1, Ari_102.arithmeticAction_1 A.M.W g x ∈ S.1 ∧ Ari_102.arithmeticAction_1 A.M.W t' x = Ari_102.arithmeticAction_1 A.M.W t (Ari_102.arithmeticAction_1 A.M.W g x)

variable {S' : A.M.Sub ι'} {t' : Matrix Unit ι' ℚ} {S : A.M.Sub ι} {t : Matrix Unit ι ℚ}

theorem galois_period_equivariance {g : Matrix ι ι' ℚ} : PrescribedLocalFactors g S' t' S t ↔
    (S'.map g : A.M.Sub ι) ≤ S ∧ S' ≤ int_102.Sub.exi_108 (t' - t * g) ⊥ := by
  rw [int_102.Sub.map_le_iff_le_comap_2]
  simp only [PrescribedLocalFactors, int_102.Sub.subobject_le_iff, int_102.Sub.mem_matrix_preimage_iff, int_102.Sub.mem_bot_of_empty_variables, matrix_action_sub, matrix_mul_action_eq_comp_apply,
    sub_eq_zero]
  exact ⟨fun h => ⟨fun x hx => (h x hx).1, fun x hx => (h x hx).2⟩,
    fun h x hx => ⟨h.1 x hx, h.2 x hx⟩⟩
theorem prescribed_local_factors_reindex_columns (e : ι' ≃ κ') {g : Matrix ι κ' ℚ} :
    PrescribedLocalFactors g (exists_perm_iff_constant_on_classes e S') (t'.submatrix id e.symm) S t ↔ PrescribedLocalFactors (g.submatrix id e) S' t' S t := by
  unfold PrescribedLocalFactors
  refine ⟨fun h x hx => ?_, fun h y hy => ?_⟩
  · simpa [arithmetic_action_submatrix, Function.comp_def] using
      h (x ∘ e.symm) (mem_reindex_iff.2 (by simpa [Function.comp_def] using hx))
  · simpa [arithmetic_action_submatrix, Function.comp_def] using h (y ∘ e) (mem_reindex_iff.1 hy)
theorem prescribed_local_factors_reindex_rows (e : ι ≃ κ) {g : Matrix κ ι' ℚ} :
    PrescribedLocalFactors g S' t' (exists_perm_iff_constant_on_classes e S) (t.submatrix id e.symm) ↔ PrescribedLocalFactors (g.submatrix e id) S' t' S t := by
  unfold PrescribedLocalFactors
  have hg : ∀ x, Ari_102.arithmeticAction_1 A.M.W (g.submatrix e id) x = Ari_102.arithmeticAction_1 A.M.W g x ∘ e :=
    fun x => funext fun k => rfl
  refine forall₂_congr fun x _ => ?_
  rw [hg, mem_reindex_iff, arithmetic_action_submatrix, Equiv.symm_symm, Function.comp_id]
end Perm

section rooted_direction_relation
variable {ι ι' κ κ' : ℕ → Type}

def projective_point_field_condition (σ : DivergentUltrafilterScale) (g : ∀ J, Matrix (ι J) (ι' J) ℚ) : Prop :=
  ∀ ε > 0, ∀ᶠ J in (σ.𝒰 : Filter ℕ), rational_matrix_height_bound (g J) (Real.exp (ε * σ.u J))

private theorem projective_condition_iff_matrix_bound {g : ∀ J, Matrix (ι J) (ι' J) ℚ} :
    projective_point_field_condition σ g ↔ MatrixMeasures.matrix_sequence_bound_1 σ 0 g := by
  simp only [projective_point_field_condition, MatrixMeasures.matrix_sequence_bound_1, zero_add]
theorem _root_.Ari_102.DivergentUltrafilterScale.eventually_scale_pos (σ : DivergentUltrafilterScale) : ∀ᶠ J in (σ.𝒰 : Filter ℕ), 0 < σ.u J := by
  exact MatrixMeasures.eventually_scale_bounds σ
theorem projective_condition_of_entry_bound {g : ∀ J, Matrix (ι J) (ι' J) ℚ} (h : ∀ J k i, |g J k i| ≤ 1) :
    projective_point_field_condition σ g := by
  exact projective_condition_iff_matrix_bound.2 (MatrixMeasures.matrix_bound_of_uniform_bound (C := 1) fun J k i => by exact_mod_cast h J k i)
theorem projective_condition_select_option (f : ∀ J, ι J → ι' J) : projective_point_field_condition σ fun J => complexity_select_option ℚ (f J) := by
  exact projective_condition_iff_matrix_bound.2 (MatrixMeasures.matrix_sequence_bound_select f)
theorem projective_condition_zero : projective_point_field_condition σ fun J => (0 : Matrix (ι J) (ι' J) ℚ) := by
  exact projective_condition_iff_matrix_bound.2 MatrixMeasures.matrix_sequence_bound_zero
theorem projective_point_field_condition.exi_106 {g : ∀ J, Matrix (ι J) (ι' J) ℚ} (h : projective_point_field_condition σ g) : projective_point_field_condition σ fun J => -g J := by
  exact fun ε hε => (h ε hε).mono fun J blo_104 k i => by simpa using blo_104 k i
theorem projective_point_field_condition.field_condition_from_rows {g : ∀ J, Matrix (ι J) (ι' J) ℚ} {g' : ∀ J, Matrix (κ J) (ι' J) ℚ}
    (h : projective_point_field_condition σ g)
    (h' : projective_point_field_condition σ g') : projective_point_field_condition σ fun J => Matrix.fromRows (g J) (g' J) := by
  intro ε hε
  filter_upwards [h ε hε, h' ε hε] with J h h' k i
  cases k
  exacts [h _ _, h' _ _]
theorem projective_point_field_condition.projective_condition_submatrix {g : ∀ J, Matrix (ι J) (ι' J) ℚ} (h : projective_point_field_condition σ g) (f : ∀ J, κ J → ι J)
    (f' : ∀ J, κ' J → ι' J) : projective_point_field_condition σ fun J => (g J).submatrix (f J) (f' J) := by
  exact fun ε hε => (h ε hε).mono fun J blo_104 k i => blo_104 _ _
variable [∀ J, Fintype (ι J)] [∀ J, Fintype (ι' J)] [∀ J, Fintype (κ J)] [∀ J, Fintype (κ' J)]

def rooted_direction_relation (σ : DivergentUltrafilterScale) (S' : ∀ J, A.M.Sub (ι' J)) (t' : ∀ J, Matrix Unit (ι' J) ℚ)
    (S : ∀ J, A.M.Sub (ι J))
    (t : ∀ J, Matrix Unit (ι J) ℚ) : Prop :=
  ∃ g : ∀ J, Matrix (ι J) (ι' J) ℚ, projective_point_field_condition σ g ∧
    ∀ᶠ J in (σ.𝒰 : Filter ℕ), PrescribedLocalFactors (g J) (S' J) (t' J) (S J) (t J)

theorem le_iff_filtered_model_lift {l' l : SubspaceSequence A σ} : l' ≤ l ↔ rooted_direction_relation σ l'.S l'.t l.S l.t := by
  exact exists_congr fun g =>
    and_congr Iff.rfl (eventually_congr (.of_forall fun J => galois_period_equivariance.symm))
variable {S' : ∀ J, A.M.Sub (ι' J)} {t' : ∀ J, Matrix Unit (ι' J) ℚ} {S : ∀ J, A.M.Sub (ι J)}
  {t : ∀ J, Matrix Unit (ι J) ℚ}

theorem filtered_model_lift_reindex_iff (e : ∀ J, ι' J ≃ κ' J) :
    rooted_direction_relation σ (fun J => exists_perm_iff_constant_on_classes (e J) (S' J)) (fun J => (t' J).submatrix id (e J).symm) S t ↔
      rooted_direction_relation σ S' t' S t := by
  exact ⟨fun ⟨g, hg, hc⟩ => ⟨_, hg.projective_condition_submatrix (fun _ => id) fun J => e J,
    hc.mono fun J h => (prescribed_local_factors_reindex_columns (e J)).1 h⟩, fun ⟨g, hg, hc⟩ => ⟨_,
    hg.projective_condition_submatrix (fun _ => id) fun J => (e J).symm,
    hc.mono fun J h => (prescribed_local_factors_reindex_columns (e J)).2 (by simpa using h)⟩⟩
theorem filtered_lift_reindex_iff (e : ∀ J, ι J ≃ κ J) :
    rooted_direction_relation σ S' t' (fun J => exists_perm_iff_constant_on_classes (e J) (S J)) (fun J => (t J).submatrix id (e J).symm) ↔
      rooted_direction_relation σ S' t' S t := by
  exact ⟨fun ⟨g, hg, hc⟩ => ⟨_, hg.projective_condition_submatrix (fun J => e J) fun _ => id,
    hc.mono fun J h => (prescribed_local_factors_reindex_rows (e J)).1 h⟩, fun ⟨g, hg, hc⟩ => ⟨_,
    hg.projective_condition_submatrix (fun J => (e J).symm) fun _ => id,
    hc.mono fun J h => (prescribed_local_factors_reindex_rows (e J)).2 (by simpa using h)⟩⟩
theorem reindex_le_iff_model_lift {w r n} {l : SubspaceSequence A σ} : reindex_bounded_family S t w r n ≤ l ↔ rooted_direction_relation σ S t l.S l.t := by
  exact le_iff_filtered_model_lift.trans (filtered_model_lift_reindex_iff fun J => Fintype.equivFin (ι J))
theorem le_reindex_iff_filtered_model_lift {w r n} {l : SubspaceSequence A σ} : l ≤ reindex_bounded_family S t w r n ↔ rooted_direction_relation σ l.S l.t S t := by
  exact le_iff_filtered_model_lift.trans (filtered_lift_reindex_iff fun J => Fintype.equivFin (ι J))
theorem reindex_le_iff_filtered_lift {w r n w' r' n'} :
    (reindex_bounded_family S' t' w' r' n' : SubspaceSequence A σ) ≤ reindex_bounded_family S t w r n ↔ rooted_direction_relation σ S' t' S t := by
  exact le_iff_filtered_model_lift.trans ((filtered_model_lift_reindex_iff fun J => Fintype.equivFin (ι' J)).trans
    (filtered_lift_reindex_iff fun J => Fintype.equivFin (ι J)))
theorem filtered_lift_scalar {φ : ℝ} {l : SubspaceSequence A σ} : valuation_of_directional_difference (-φ) o ≤ l ↔
    rooted_direction_relation σ (fun _ => (⊤ : A.M.Sub Unit)) (fun J => rational_approximation (σ.u J) (-φ) • 1) l.S l.t := by
  refine le_iff_filtered_model_lift.trans (Iff.trans ?_ (filtered_model_lift_reindex_iff fun _ => Fintype.equivFin Unit))
  simp only [valuation_of_directional_difference, o, fg_adjoin_and_is_transcendence_basis, reindex_bounded_family, Matrix.submatrix_smul, Pi.smul_apply]
  exact Iff.rfl
theorem rational_approximation_lift {φ : ℝ} {w r n} : valuation_of_directional_difference (-φ) o ≤ (reindex_bounded_family S t w r n : SubspaceSequence A σ) ↔
    rooted_direction_relation σ (fun _ => (⊤ : A.M.Sub Unit)) (fun J => rational_approximation (σ.u J) (-φ) • 1) S t := by
  exact filtered_lift_scalar.trans (filtered_lift_reindex_iff fun J => Fintype.equivFin (ι J))
theorem rational_weight_of_sequence (d : SubspaceDegree A) {w r n} (J : ℕ) :
    d.rational_matrix_weight_1 ((reindex_bounded_family S t w r n : SubspaceSequence A σ).S J) ((reindex_bounded_family S t w r n : SubspaceSequence A σ).t J) =
      d.rational_matrix_weight_1 (S J) (t J) := by
  exact rational_matrix_weight_reindex d (Fintype.equivFin (ι J)) (w J)
    (fun _ => mem_reindex_iff) fun _ i => congrArg (t J _) (Equiv.symm_apply_apply _ i)
end rooted_direction_relation

section Window
variable {κ : Type} [Fintype κ]

theorem mem_augmented_sequence_subspace (l : κ → SubspaceSequence A σ) (J : ℕ) (x) :
    x ∈ (augmented_sequence_subspace Unit l J).1 ↔ ∀ i, (fun a => x (.inl ⟨i, a⟩)) ∈ ((l i).S J).1 := by
  refine int_102.Sub.mem_sum_index_submodule_iff.trans ((and_iff_left (int_102.Sub.subfield_condition_top _)).trans ?_)
  rw [← Finset.inf_univ_eq_iInf]
  refine (int_102.Sub.mem_finset_inf_iff (M := A.M.toint_102)).trans (forall_congr' fun i => ?_)
  rw [imp_iff_right (Finset.mem_univ i)]
  refine int_102.Sub.mem_matrix_preimage_iff.trans (Iff.of_eq (congrArg (· ∈ ((l i).S J).1) ?_))
  refine matrix_action_eq_reindex (R := ℚ) (W := A.M.W) (fun a => (⟨i, a⟩ : Σ i, Fin ((l i).m J))) _
    (fun a => ?_) (fun a p h => ?_) _
  exacts [if_pos rfl, if_neg h]
variable {d : SubspaceDegree A} (R : (exists_bounded_rational_witness d σ).Real)

theorem subspace_sequence_block_comparison (φ : ℝ) (l : κ → SubspaceSequence A σ) {ι : ℕ → Type} [∀ J, Fintype (ι J)]
    (e : ∀ J, (Σ i, Fin ((l i).m J)) ≃ ι J) (S : ∀ J, A.M.Sub (ι J)) (t : ∀ J, Matrix Unit (ι J) ℚ)
    (hS : ∀ J x, x ∈ (S J).1 ↔ ∀ i, (fun a => x (e J ⟨i, a⟩)) ∈ ((l i).S J).1)
    (ht : ∀ J i a, t J () (e J ⟨i, a⟩) = (l i).t J () a) :
    Tendsto (fun J => d.rational_matrix_weight_1 (is_big_o_finset_sum (S J) ⊤)
      (Matrix.fromCols (t J) (rational_approximation (σ.u J) (-φ) • (1 : Matrix Unit Unit ℚ))) /
      σ.u J) σ.𝒰 (𝓝 (R.C.toCommensurableSublatticeFamily.compact_chart_density_gluing (R.C.exists_group_factorization φ (Finset.univ.sup fun i => R.U (l i))))) := by
  have span : int_102.Sub.is_unit_of_specialized_block_matrix (fun _ _ => (1 : ℤ) : Matrix Unit κ ℤ) (fun i => R.U (l i)) =
      Finset.univ.sup fun i => R.U (l i) := Finset.sup_congr rfl fun i _ => int_102.Sub.map_one_1 _
  rw [← span, R.value φ (fun _ _ => (1 : ℤ) : Matrix Unit κ ℤ) l]
  refine (tendsto_augmented_matrix_weight d φ _ l).congr fun J => congrArg (· / σ.u J) (rational_matrix_weight_reindex d
    (Equiv.sumCongr (e J) (Equiv.refl Unit)) (generated_augmented_sequence_subspace l J) (fun x => int_102.Sub.mem_sum_index_submodule_iff.trans
      ((and_iff_left (int_102.Sub.subfield_condition_top _)).trans ((hS J _).trans
        (mem_augmented_sequence_subspace l J (x ∘ Equiv.sumCongr (e J) (Equiv.refl Unit))).symm))) ?_).symm
  rintro ⟨⟩ (⟨i, a⟩ | ⟨⟩) <;> simp [weighted_subspace_matrix, Matrix.fromCols, ht]
theorem from_cols_rational_approximation_bound (φ : ℝ) {ι : ℕ → Type} [∀ J, Fintype (ι J)] {S : ∀ J, A.M.Sub (ι J)}
    {t : ∀ J, Matrix Unit (ι J) ℚ} {w r n} :
    Tendsto (fun J => d.rational_matrix_weight_1 (is_big_o_finset_sum (S J) ⊤)
      (Matrix.fromCols (t J) (rational_approximation (σ.u J) (-φ) • (1 : Matrix Unit Unit ℚ))) /
      σ.u J) σ.𝒰 (𝓝 (R.C.toCommensurableSublatticeFamily.compact_chart_density_gluing (R.C.exists_group_factorization φ (R.U (reindex_bounded_family S t w r n))))) := by
  have := subspace_sequence_block_comparison R φ (fun _ : Unit => (reindex_bounded_family S t w r n : SubspaceSequence A σ))
    (fun J => Equiv.trans ⟨Sigma.snd, fun x => ⟨(), x⟩, fun _ => rfl, fun _ => rfl⟩
      (Fintype.equivFin (ι J)).symm) S t (fun J x => by
      have e : x ∘ ((Fintype.equivFin (ι J)).symm ∘ Fintype.equivFin (ι J)) = x := by simp
      exact ⟨fun h _ => mem_reindex_iff.2 (e.symm ▸ h), fun h => e ▸ mem_reindex_iff.1 (h ())⟩)
    fun J i a => rfl
  simpa only [Finset.univ_unique, Finset.sup_singleton] using this
theorem rational_approximation_tendsto (φ : ℝ) (l l' : SubspaceSequence A σ) :
    Tendsto (fun J => d.rational_matrix_weight_1 (is_big_o_finset_sum (is_big_o_finset_sum (l.S J) (l'.S J)) ⊤)
      (Matrix.fromCols (Matrix.fromCols (l.t J) (l'.t J))
      (rational_approximation (σ.u J) (-φ) • (1 : Matrix Unit Unit ℚ))) / σ.u J) σ.𝒰
      (𝓝 (R.C.toCommensurableSublatticeFamily.compact_chart_density_gluing (R.C.exists_group_factorization φ (R.U l ⊔ R.U l')))) := by
  have := subspace_sequence_block_comparison R φ (fun b : Bool => bif b then l else l')
    (ι := fun J => Fin (l.m J) ⊕ Fin (l'.m J))
    (fun J => ⟨fun | ⟨true, a⟩ => .inl a | ⟨false, a⟩ => .inr a,
      Sum.elim (fun a => ⟨true, a⟩) fun a => ⟨false, a⟩,
      by rintro ⟨_ | _, a⟩ <;> rfl, by rintro (a | a) <;> rfl⟩)
    (fun J => is_big_o_finset_sum (l.S J) (l'.S J)) (fun J => Matrix.fromCols (l.t J) (l'.t J))
    (fun J x => by rw [Bool.forall_bool]; exact int_102.Sub.mem_sum_index_submodule_iff.trans and_comm)
    fun J b a => by cases b <;> rfl
  simpa only [Fintype.univ_bool, Finset.sup_insert, Finset.sup_singleton, cond_true,
    cond_false] using this
end Window

end SubspaceSequence
end Ari_102
