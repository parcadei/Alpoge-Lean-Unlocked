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
  have key : ∀ z : ι → A.M.W, Ari_102.arithmeticAction_1 A.M.W (reindexing_matrix ℚ e) z = z ∘ e.symm := fun z => by
    funext k
    classical
    simp [binary_map_apply_eq_sum, reindexing_matrix, ← Equiv.eq_symm_apply]
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [key]
    simpa [Function.comp_def] using hz
  · intro h
    exact ⟨x ∘ e, h, by rw [key]; funext k; simp⟩

theorem rational_matrix_weight_reindex (d : SubspaceDegree A) (e : ι ≃ ι') {S : A.M.Sub ι} {S' : A.M.Sub ι'} (hS : A.GeneratedSublattice S)
    {t : Matrix κ ι ℚ} {t' : Matrix κ ι' ℚ} (hm : ∀ x, x ∈ S'.1 ↔ x ∘ e ∈ S.1) (ht : ∀ k i, t' k (e i) = t k i) :
    d.rational_matrix_weight_1 S' t' = d.rational_matrix_weight_1 S t := by
  have h₁ : S' = exists_perm_iff_constant_on_classes e S := int_102.Sub.ext fun x => (hm x).trans mem_reindex_iff.symm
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
  simp only [PrescribedLocalFactors, int_102.Sub.subobject_le_iff, int_102.Sub.mem_matrix_preimage_iff, int_102.Sub.mem_bot_of_empty_variables, matrix_action_sub, matrix_mul_action_eq_comp_apply, sub_eq_zero]
  exact ⟨fun h => ⟨fun x hx => (h x hx).1, fun x hx => (h x hx).2⟩, fun h x hx => ⟨h.1 x hx, h.2 x hx⟩⟩

theorem prescribed_local_factors_reindex_columns (e : ι' ≃ κ') {g : Matrix ι κ' ℚ} :
    PrescribedLocalFactors g (exists_perm_iff_constant_on_classes e S') (t'.submatrix id e.symm) S t ↔ PrescribedLocalFactors (g.submatrix id e) S' t' S t := by
  simp only [PrescribedLocalFactors, mem_reindex_iff, arithmetic_action_submatrix, Function.comp_id, Equiv.symm_symm]
  refine ⟨fun h x hx => ?_, fun h x hx => ?_⟩
  · have e' : (x ∘ e.symm) ∘ e = x := by funext i; simp
    simpa only [e'] using h (x ∘ e.symm) (by rwa [e'])
  · have e' : (x ∘ e) ∘ e.symm = x := by funext i; simp
    simpa only [e'] using h (x ∘ e) hx

theorem prescribed_local_factors_reindex_rows (e : ι ≃ κ) {g : Matrix κ ι' ℚ} :
    PrescribedLocalFactors g S' t' (exists_perm_iff_constant_on_classes e S) (t.submatrix id e.symm) ↔ PrescribedLocalFactors (g.submatrix e id) S' t' S t := by
  simp only [PrescribedLocalFactors, mem_reindex_iff, arithmetic_action_submatrix, Function.comp_id, Equiv.symm_symm]
  rfl
end Perm

section rooted_direction_relation
variable {ι ι' κ κ' : ℕ → Type}

def projective_point_field_condition (σ : DivergentUltrafilterScale) (g : ∀ J, Matrix (ι J) (ι' J) ℚ) : Prop :=
  ∀ ε > 0, ∀ᶠ J in (σ.𝒰 : Filter ℕ), rational_matrix_height_bound (g J) (Real.exp (ε * σ.u J))

theorem _root_.Ari_102.DivergentUltrafilterScale.eventually_scale_pos (σ : DivergentUltrafilterScale) : ∀ᶠ J in (σ.𝒰 : Filter ℕ), 0 < σ.u J :=
  σ.tendsto_div_zero_of_mul_lt_denominator.eventually_gt_atTop 0

theorem projective_condition_of_entry_bound {g : ∀ J, Matrix (ι J) (ι' J) ℚ} (h : ∀ J k i, |g J k i| ≤ 1) : projective_point_field_condition σ g := by
  intro ε hε
  filter_upwards [σ.eventually_scale_pos] with J blo_104 k i
  exact le_trans (by exact_mod_cast h J k i) (Real.one_le_exp (by positivity))

theorem projective_condition_select_option (f : ∀ J, ι J → ι' J) : projective_point_field_condition σ fun J => complexity_select_option ℚ (f J) :=
  projective_condition_of_entry_bound fun J k i => by unfold complexity_select_option; split_ifs <;> simp

theorem projective_condition_zero : projective_point_field_condition σ fun J => (0 : Matrix (ι J) (ι' J) ℚ) := projective_condition_of_entry_bound fun J k i => by simp

theorem projective_point_field_condition.exi_106 {g : ∀ J, Matrix (ι J) (ι' J) ℚ} (h : projective_point_field_condition σ g) : projective_point_field_condition σ fun J => -g J :=
  fun ε hε => (h ε hε).mono fun J blo_104 k i => by simpa using blo_104 k i

theorem projective_point_field_condition.field_condition_from_rows {g : ∀ J, Matrix (ι J) (ι' J) ℚ} {g' : ∀ J, Matrix (κ J) (ι' J) ℚ} (h : projective_point_field_condition σ g)
    (h' : projective_point_field_condition σ g') : projective_point_field_condition σ fun J => Matrix.fromRows (g J) (g' J) := by
  intro ε hε
  filter_upwards [h ε hε, h' ε hε] with J blo_104 hJ' k i
  cases k with
  | inl k => exact blo_104 k i
  | inr k => exact hJ' k i

theorem projective_point_field_condition.projective_condition_submatrix {g : ∀ J, Matrix (ι J) (ι' J) ℚ} (h : projective_point_field_condition σ g) (f : ∀ J, κ J → ι J)
    (f' : ∀ J, κ' J → ι' J) : projective_point_field_condition σ fun J => (g J).submatrix (f J) (f' J) :=
  fun ε hε => (h ε hε).mono fun _ blo_104 _ _ => blo_104 _ _

variable [∀ J, Fintype (ι J)] [∀ J, Fintype (ι' J)] [∀ J, Fintype (κ J)] [∀ J, Fintype (κ' J)]

def rooted_direction_relation (σ : DivergentUltrafilterScale) (S' : ∀ J, A.M.Sub (ι' J)) (t' : ∀ J, Matrix Unit (ι' J) ℚ) (S : ∀ J, A.M.Sub (ι J))
    (t : ∀ J, Matrix Unit (ι J) ℚ) : Prop :=
  ∃ g : ∀ J, Matrix (ι J) (ι' J) ℚ, projective_point_field_condition σ g ∧ ∀ᶠ J in (σ.𝒰 : Filter ℕ), PrescribedLocalFactors (g J) (S' J) (t' J) (S J) (t J)

theorem le_iff_filtered_model_lift {l' l : SubspaceSequence A σ} : l' ≤ l ↔ rooted_direction_relation σ l'.S l'.t l.S l.t := by
  simp only [rooted_direction_relation, galois_period_equivariance]
  rfl

variable {S' : ∀ J, A.M.Sub (ι' J)} {t' : ∀ J, Matrix Unit (ι' J) ℚ} {S : ∀ J, A.M.Sub (ι J)}
  {t : ∀ J, Matrix Unit (ι J) ℚ}

theorem filtered_model_lift_reindex_iff (e : ∀ J, ι' J ≃ κ' J) :
    rooted_direction_relation σ (fun J => exists_perm_iff_constant_on_classes (e J) (S' J)) (fun J => (t' J).submatrix id (e J).symm) S t ↔ rooted_direction_relation σ S' t' S t := by
  constructor
  · rintro ⟨g, hg, h⟩
    exact ⟨_, hg.projective_condition_submatrix (fun _ => id) fun J => e J, h.mono fun J => (prescribed_local_factors_reindex_columns (e J)).1⟩
  · rintro ⟨g, hg, h⟩
    refine ⟨_, hg.projective_condition_submatrix (fun _ => id) fun J => (e J).symm, h.mono fun J blo_104 => (prescribed_local_factors_reindex_columns (e J)).2 ?_⟩
    simpa using blo_104

theorem filtered_lift_reindex_iff (e : ∀ J, ι J ≃ κ J) :
    rooted_direction_relation σ S' t' (fun J => exists_perm_iff_constant_on_classes (e J) (S J)) (fun J => (t J).submatrix id (e J).symm) ↔ rooted_direction_relation σ S' t' S t := by
  constructor
  · rintro ⟨g, hg, h⟩
    exact ⟨_, hg.projective_condition_submatrix (fun J => e J) fun _ => id, h.mono fun J => (prescribed_local_factors_reindex_rows (e J)).1⟩
  · rintro ⟨g, hg, h⟩
    refine ⟨_, hg.projective_condition_submatrix (fun J => (e J).symm) fun _ => id, h.mono fun J blo_104 => (prescribed_local_factors_reindex_rows (e J)).2 ?_⟩
    simpa using blo_104

theorem reindex_le_iff_model_lift {w r n} {l : SubspaceSequence A σ} : reindex_bounded_family S t w r n ≤ l ↔ rooted_direction_relation σ S t l.S l.t :=
  le_iff_filtered_model_lift.trans (filtered_model_lift_reindex_iff _)

theorem le_reindex_iff_filtered_model_lift {w r n} {l : SubspaceSequence A σ} : l ≤ reindex_bounded_family S t w r n ↔ rooted_direction_relation σ l.S l.t S t :=
  le_iff_filtered_model_lift.trans (filtered_lift_reindex_iff _)

theorem reindex_le_iff_filtered_lift {w r n w' r' n'} : (reindex_bounded_family S' t' w' r' n' : SubspaceSequence A σ) ≤ reindex_bounded_family S t w r n ↔ rooted_direction_relation σ S' t' S t :=
  reindex_le_iff_model_lift.trans (filtered_lift_reindex_iff _)

theorem filtered_lift_scalar {φ : ℝ} {l : SubspaceSequence A σ} : valuation_of_directional_difference (-φ) o ≤ l ↔
    rooted_direction_relation σ (fun _ => (⊤ : A.M.Sub Unit)) (fun J => rational_approximation (σ.u J) (-φ) • 1) l.S l.t :=
  le_iff_filtered_model_lift.trans (filtered_model_lift_reindex_iff (S' := fun _ => (⊤ : A.M.Sub Unit))
    (t' := fun J => rational_approximation (σ.u J) (-φ) • 1) fun _ => Fintype.equivFin Unit)

theorem rational_approximation_lift {φ : ℝ} {w r n} : valuation_of_directional_difference (-φ) o ≤ (reindex_bounded_family S t w r n : SubspaceSequence A σ) ↔
    rooted_direction_relation σ (fun _ => (⊤ : A.M.Sub Unit)) (fun J => rational_approximation (σ.u J) (-φ) • 1) S t :=
  filtered_lift_scalar.trans (filtered_lift_reindex_iff _)

theorem rational_weight_of_sequence (d : SubspaceDegree A) {w r n} (J : ℕ) :
    d.rational_matrix_weight_1 ((reindex_bounded_family S t w r n : SubspaceSequence A σ).S J) ((reindex_bounded_family S t w r n : SubspaceSequence A σ).t J) = d.rational_matrix_weight_1 (S J) (t J) :=
  d.matrix_weight_reindex (Fintype.equivFin (ι J)) (Equiv.refl Unit) (w J) (t J)
end rooted_direction_relation

section Window
variable {κ : Type} [Fintype κ]

theorem mem_augmented_sequence_subspace (l : κ → SubspaceSequence A σ) (J : ℕ) (x) :
    x ∈ (augmented_sequence_subspace Unit l J).1 ↔ ∀ i, (fun a => x (.inl ⟨i, a⟩)) ∈ ((l i).S J).1 := by
  classical
  rw [augmented_sequence_subspace, int_102.Sub.mem_sum_index_submodule_iff, ← Finset.inf_univ_eq_iInf, and_iff_left (int_102.Sub.subfield_condition_top _)]
  refine (int_102.Sub.mem_finset_inf_iff (M := A.M.toint_102)).trans ?_
  refine forall_congr' fun i => ?_
  rw [imp_iff_right (Finset.mem_univ i)]
  refine int_102.Sub.mem_matrix_preimage_iff.trans ?_
  congr! 1
  funext a
  simp [Ari_102.arithmeticAction_1]

variable {d : SubspaceDegree A} (R : (exists_bounded_rational_witness d σ).Real)

theorem subspace_sequence_block_comparison (φ : ℝ) (l : κ → SubspaceSequence A σ) {ι : ℕ → Type} [∀ J, Fintype (ι J)]
    (e : ∀ J, (Σ i, Fin ((l i).m J)) ≃ ι J) (S : ∀ J, A.M.Sub (ι J)) (t : ∀ J, Matrix Unit (ι J) ℚ)
    (hS : ∀ J x, x ∈ (S J).1 ↔ ∀ i, (fun a => x (e J ⟨i, a⟩)) ∈ ((l i).S J).1)
    (ht : ∀ J i a, t J () (e J ⟨i, a⟩) = (l i).t J () a) :
    Tendsto (fun J => d.rational_matrix_weight_1 (is_big_o_finset_sum (S J) ⊤) (Matrix.fromCols (t J) (rational_approximation (σ.u J) (-φ) • (1 : Matrix Unit Unit ℚ))) /
      σ.u J) σ.𝒰 (𝓝 (R.C.toCommensurableSublatticeFamily.compact_chart_density_gluing (R.C.exists_group_factorization φ (Finset.univ.sup fun i => R.U (l i))))) := by
  have span : int_102.Sub.is_unit_of_specialized_block_matrix (Matrix.of fun (_ : Unit) (_ : κ) => (1 : ℤ)) (fun i => R.U (l i)) =
      Finset.univ.sup fun i => R.U (l i) :=
    Finset.sup_congr rfl fun i _ => int_102.Sub.map_one_1 (R.U (l i)) ▸ congrArg (int_102.Sub.map · _) (by ext; simp)
  rw [← span, R.value]
  refine (tendsto_augmented_matrix_weight d φ _ l).congr fun J => ?_
  congr 1
  refine (rational_matrix_weight_reindex d ((e J).sumCongr (Equiv.refl Unit)) (generated_augmented_sequence_subspace l J) (fun x => ?_) ?_).symm
  · rw [mem_augmented_sequence_subspace, int_102.Sub.mem_sum_index_submodule_iff, and_iff_left (int_102.Sub.subfield_condition_top _), hS]
    rfl
  · rintro ⟨⟩ (⟨i, a⟩ | ⟨⟩) <;> simp [weighted_subspace_matrix, ht, Matrix.fromCols]

theorem from_cols_rational_approximation_bound (φ : ℝ) {ι : ℕ → Type} [∀ J, Fintype (ι J)] {S : ∀ J, A.M.Sub (ι J)}
    {t : ∀ J, Matrix Unit (ι J) ℚ} {w r n} :
    Tendsto (fun J => d.rational_matrix_weight_1 (is_big_o_finset_sum (S J) ⊤) (Matrix.fromCols (t J) (rational_approximation (σ.u J) (-φ) • (1 : Matrix Unit Unit ℚ))) /
      σ.u J) σ.𝒰 (𝓝 (R.C.toCommensurableSublatticeFamily.compact_chart_density_gluing (R.C.exists_group_factorization φ (R.U (reindex_bounded_family S t w r n))))) := by
  have h := subspace_sequence_block_comparison R φ (fun _ : Unit => reindex_bounded_family S t w r n)
    (fun J => (Equiv.uniqueSigma _).trans (Fintype.equivFin (ι J)).symm) S t (fun J x => ?_) fun J i a => rfl
  · simpa using h
  · refine Iff.trans ?_ Unique.forall_iff.symm
    refine Iff.trans ?_ mem_reindex_iff.symm
    congr! 1
    funext i
    exact congrArg x ((Fintype.equivFin (ι J)).symm_apply_apply i).symm

theorem rational_approximation_tendsto (φ : ℝ) (l l' : SubspaceSequence A σ) :
    Tendsto (fun J => d.rational_matrix_weight_1 (is_big_o_finset_sum (is_big_o_finset_sum (l.S J) (l'.S J)) ⊤) (Matrix.fromCols (Matrix.fromCols (l.t J) (l'.t J))
      (rational_approximation (σ.u J) (-φ) • (1 : Matrix Unit Unit ℚ))) / σ.u J) σ.𝒰
      (𝓝 (R.C.toCommensurableSublatticeFamily.compact_chart_density_gluing (R.C.exists_group_factorization φ (R.U l ⊔ R.U l')))) := by
  let e : ∀ J, (Σ b : Bool, Fin ((cond b l l').m J)) ≃ Fin (l.m J) ⊕ Fin (l'.m J) := fun J =>
    { toFun := fun p => match p with
        | ⟨true, a⟩ => .inl a
        | ⟨false, a⟩ => .inr a
      invFun := Sum.elim (fun a => ⟨true, a⟩) fun a => ⟨false, a⟩
      left_inv := by rintro ⟨_ | _, a⟩ <;> rfl
      right_inv := by rintro (a | a) <;> rfl }
  have h := subspace_sequence_block_comparison R φ (fun b => cond b l l') e (fun J => is_big_o_finset_sum (l.S J) (l'.S J))
    (fun J => Matrix.fromCols (l.t J) (l'.t J)) (fun J x => ?_) (by rintro J (_ | _) a <;> rfl)
  · simpa using h
  · rw [Bool.forall_bool, and_comm]
    rfl
end Window

end SubspaceSequence
end Ari_102
