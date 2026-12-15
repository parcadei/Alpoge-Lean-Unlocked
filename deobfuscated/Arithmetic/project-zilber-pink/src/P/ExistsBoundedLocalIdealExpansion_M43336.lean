module

public import P.EventuallyScaleBounds_M65319
public import P.Core_M38654

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
open MetricCone Had_100
namespace MatrixMeasures
open DenseRationalPlaceSystem int_102.Sub Matrix

structure GermExpressionBound (A : DenseRationalPlaceSystem) (σ : DivergentUltrafilterScale) where
  ι : ℕ → Type
  [fin : ∀ J, Fintype (ι J)]
  S : ∀ J, A.M.Sub (ι J)
  word : ∀ J, A.GeneratedSublattice (S J)
  dist_segment_le_max : is_scale_bounded_sequence σ fun J => Fintype.card (ι J)
attribute [instance] GermExpressionBound.fin

variable {A : DenseRationalPlaceSystem} {σ : DivergentUltrafilterScale} {ρ ρ' κ : Type} [Fintype ρ] [Fintype ρ'] [Fintype κ]

namespace GermExpressionBound
abbrev upper_half_plane_relation (X : GermExpressionBound A σ) (ρ : Type) : Type := ∀ J, Matrix ρ (X.ι J) ℚ

theorem scale_bounded_sum_card (X Y : GermExpressionBound A σ) : is_scale_bounded_sequence σ fun J => Fintype.card (X.ι J ⊕ Y.ι J) := by
  simpa only [Fintype.card_sum] using X.dist_segment_le_max.add Y.dist_segment_le_max
theorem scale_bounded_sigma_card (X : κ → GermExpressionBound A σ) : is_scale_bounded_sequence σ fun J => Fintype.card (Σ i, (X i).ι J) := by
  simpa only [Fintype.card_sigma] using is_scale_bounded_sequence.pol_100 Finset.univ fun i => (X i).dist_segment_le_max
@[reducible] def top (A : DenseRationalPlaceSystem) (σ : DivergentUltrafilterScale) (ρ : Type) [Fintype ρ] : GermExpressionBound A σ :=
  ⟨fun _ => ρ, fun _ => ⊤, fun _ => generated_sublattice_top_1, scale_bounded_const σ _⟩
@[reducible] def plane_curve_parametrization_sum (X Y : GermExpressionBound A σ) : GermExpressionBound A σ :=
  ⟨fun J => X.ι J ⊕ Y.ι J, fun J => is_big_o_finset_sum (X.S J) (Y.S J),
    fun J => generated_sublattice_combine (X.word J) (Y.word J), scale_bounded_sum_card X Y⟩
@[reducible] def finsum_sigma_of_finite_support (X : κ → GermExpressionBound A σ) : GermExpressionBound A σ :=
  ⟨fun J => Σ i, (X i).ι J, fun J => ⨅ i, ((X i).S J).exi_108 (complexity_select_option ℚ (Sigma.mk i)),
    fun J => generated_sublattice_finset_inf fun i => generated_sublattice_comap _ ((X i).word J), scale_bounded_sigma_card X⟩

theorem mem_sigma_space_iff {X : κ → GermExpressionBound A σ} {J : ℕ} {x} :
    x ∈ ((finsum_sigma_of_finite_support X).S J).1 ↔ ∀ i, (fun a => x ⟨i, a⟩) ∈ ((X i).S J).1 := by
  let S i : A.M.Sub (Σ i, (X i).ι J) := ((X i).S J).exi_108 (complexity_select_option ℚ (Sigma.mk i))
  suffices x ∈ (⨅ i, S i).1 ↔ ∀ i, x ∈ (S i).1 by simpa [S, int_102.Sub.mem_matrix_preimage_iff, action_select_eq_comp]
  exact ⟨fun h i => int_102.Sub.le_iff_pointwise.1 (iInf_le S i) h, fun h => int_102.Sub.le_iff_pointwise.1
    (le_iInf fun i => iInf_le (fun i => (S i).1) i :
      (show A.M.Sub _ from ⟨_, A.M.toint_102.finite_iinf_mem fun i => (S i).2⟩) ≤ _)
      ((Submodule.mem_iInf _).2 h)⟩
end GermExpressionBound

def exists_independent_test_columns {X : κ → GermExpressionBound A σ} (t : ∀ i, (X i).upper_half_plane_relation ρ) : (GermExpressionBound.finsum_sigma_of_finite_support X).upper_half_plane_relation ρ :=
  fun J => of fun j p => t p.1 J j p.2

omit [Fintype ρ] in
theorem arithmetic_action_sigma {ι : κ → Type} [∀ i, Fintype (ι i)] (t : ∀ i, Matrix ρ (ι i) ℚ)
    (x : (Σ i, ι i) → A.M.W) :
    arithmeticAction_1 A.M.W (of fun j (p : Σ i, ι i) => t p.1 j p.2) x =
      ∑ i, arithmeticAction_1 A.M.W (t i) fun a => x ⟨i, a⟩ := by
  funext k; simp [binary_map_apply_eq_sum, Fintype.sum_sigma]
omit [Fintype ρ] in
theorem arithmetic_action_dependent_columns {X : κ → GermExpressionBound A σ} (t : ∀ i, (X i).upper_half_plane_relation ρ) (J : ℕ) (x : (Σ i, (X i).ι J) → A.M.W) :
    arithmeticAction_1 A.M.W (exists_independent_test_columns t J) x = ∑ i, arithmeticAction_1 A.M.W (t i J) fun a => x ⟨i, a⟩ :=
  arithmetic_action_sigma (fun i => t i J) x
open Classical in
def rational_scale_matrix (σ : DivergentUltrafilterScale) (ρ : Type) (φ : ℝ) (J : ℕ) : Matrix ρ ρ ℚ := rational_approximation (σ.u J) (-φ) • 1

open Classical in
omit [Fintype ρ] in
theorem scale_matrix_entry (φ : ℝ) (J : ℕ) (k j : ρ) :
    rational_scale_matrix σ ρ φ J k j = if k = j then rational_approximation (σ.u J) (-φ) else 0 := by
  simp [rational_scale_matrix, one_apply]
theorem rational_scale_action_eq_smul (φ : ℝ) (J : ℕ) (x : ρ → A.M.W) :
    arithmeticAction_1 A.M.W (rational_scale_matrix σ ρ φ J) x = rational_approximation (σ.u J) (-φ) • x := by
  classical
  rw [rational_scale_matrix, matrix_action_smul, one_matrix_action]
def pointed_space_comparison (a : ℝ) (X' : GermExpressionBound A σ) (t' : X'.upper_half_plane_relation ρ) (X : GermExpressionBound A σ) (t : X.upper_half_plane_relation ρ) : Prop :=
  ∃ g : ∀ J, Matrix (X.ι J) (X'.ι J) ℚ, matrix_sequence_bound_1 σ a g ∧ ∀ᶠ J in (σ.𝒰 : Filter ℕ), ∀ x ∈ (X'.S J).1,
    arithmeticAction_1 A.M.W (g J) x ∈ (X.S J).1 ∧ arithmeticAction_1 A.M.W (t' J) x = arithmeticAction_1 A.M.W (t J) (arithmeticAction_1 A.M.W (g J) x)

section Calculus
omit [Fintype ρ] [Fintype ρ']
variable {a b : ℝ} {X X' X'' Y : GermExpressionBound A σ} {t : X.upper_half_plane_relation ρ} {t' : X'.upper_half_plane_relation ρ} {t'' : X''.upper_half_plane_relation ρ}
  {s : Y.upper_half_plane_relation ρ}

theorem pointed_space_comparison.pointed_comparison_of_reindex (f : ∀ J, X.ι J → X'.ι J) (h : ∀ J, ∀ x ∈ (X'.S J).1,
    x ∘ f J ∈ (X.S J).1 ∧ arithmeticAction_1 A.M.W (t' J) x = arithmeticAction_1 A.M.W (t J) (x ∘ f J)) :
    pointed_space_comparison 0 X' t' X t :=
  ⟨fun J => complexity_select_option ℚ (f J), matrix_sequence_bound_select f, .of_forall fun J x hx => by
    simpa only [action_select_eq_comp] using h J x hx⟩
theorem pointed_space_comparison.ideal_morphism_transport {t t' : X.upper_half_plane_relation ρ} (h : ∀ J, t' J = t J) : pointed_space_comparison 0 X t' X t :=
  pointed_space_comparison.pointed_comparison_of_reindex (fun _ => id) fun J x hx => ⟨hx, by rw [h]; rfl⟩
theorem pointed_space_comparison.exists_root_reflection_matrix (X : GermExpressionBound A σ) (t : X.upper_half_plane_relation ρ) : pointed_space_comparison 0 X t X t := pointed_space_comparison.ideal_morphism_transport fun _ => rfl
theorem pointed_space_comparison.mono (h : pointed_space_comparison a X' t' X t) (le : a ≤ b) : pointed_space_comparison b X' t' X t :=
  h.imp fun _ ⟨hg, e⟩ => ⟨hg.mono le, e⟩
theorem pointed_space_comparison.trans' (h' : pointed_space_comparison a X'' t'' X' t') (h : pointed_space_comparison b X' t' X t) : pointed_space_comparison (a + b) X'' t'' X t := by
  obtain ⟨g', hg', e'⟩ := h'
  obtain ⟨g, hg, e⟩ := h
  refine ⟨_, (matrix_sequence_bound_1.mul X'.dist_segment_le_max hg hg').mono (add_comm b a).le, ?_⟩
  filter_upwards [e', e] with J h₁ h₂ x hx
  simp only [matrix_mul_action_eq_comp_apply]
  exact ⟨(h₂ _ (h₁ x hx).1).1, (h₁ x hx).2.trans (h₂ _ (h₁ x hx).1).2⟩
theorem pointed_space_comparison.trans (h' : pointed_space_comparison a X'' t'' X' t') (h : pointed_space_comparison 0 X' t' X t) : pointed_space_comparison a X'' t'' X t := by
  simpa using h'.trans' h
theorem pointed_space_comparison.exists_bounded_local_ideal_expansion : pointed_space_comparison a X' (fun _ => 0) X t :=
  ⟨fun _ => 0, matrix_sequence_bound_zero, .of_forall fun J x _ => by
    simp only [zero_matrix_action, map_zero, and_true]; exact zero_mem _⟩
theorem pointed_space_comparison.add {t₁ t₂ : X'.upper_half_plane_relation ρ} (h₁ : pointed_space_comparison a X' t₁ X t) (h₂ : pointed_space_comparison a X' t₂ X t) :
    pointed_space_comparison a X' (fun J => t₁ J + t₂ J) X t := by
  obtain ⟨g₁, hg₁, e₁⟩ := h₁
  obtain ⟨g₂, hg₂, e₂⟩ := h₂
  refine ⟨_, hg₁.add hg₂, ?_⟩
  filter_upwards [e₁, e₂] with J h₁ h₂ x hx
  simp only [witt_action_add, map_add, (h₁ x hx).2, (h₂ x hx).2, and_true]
  exact add_mem (h₁ x hx).1 (h₂ x hx).1
theorem pointed_space_comparison.pol_100 {I : Type} (s : Finset I) {t' : I → X'.upper_half_plane_relation ρ} (h : ∀ i, pointed_space_comparison a X' (t' i) X t) :
    pointed_space_comparison a X' (fun J => ∑ i ∈ s, t' i J) X t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact pointed_space_comparison.exists_bounded_local_ideal_expansion
  | insert i s hi ih => simpa only [Finset.sum_insert hi] using (h i).add ih
theorem pointed_space_comparison.saturated_cancel_polynomial_smul {t t' : X.upper_half_plane_relation ρ} {c : ℕ → ℚ} (hc : ultrafilter_scale_approximation σ a c) (h : ∀ J, t' J = c J • t J) :
    pointed_space_comparison a X t' X t := by
  refine ⟨_, (matrix_sequence_bound_1.smul hc (matrix_sequence_bound_select fun J => @id (X.ι J))).mono (add_zero a).le,
    .of_forall fun J x hx => ?_⟩
  simp only [matrix_action_smul, action_select_eq_comp, h J, map_smul, Function.comp_id, and_true]
  exact Submodule.smul_mem _ _ hx
theorem pointed_space_comparison.mul [Fintype ρ] (h : pointed_space_comparison a X' t' X t) (p : ℕ → Matrix ρ' ρ ℚ) :
    pointed_space_comparison a X' (fun J => p J * t' J) X fun J => p J * t J :=
  h.imp fun _ ⟨hg, e⟩ => ⟨hg, e.mono fun J h x hx =>
    ⟨(h x hx).1, by simp only [matrix_mul_action_eq_comp_apply, (h x hx).2]⟩⟩
theorem pointed_space_comparison.smul (h : pointed_space_comparison a X' t' X t) (c : ℕ → ℚ) :
    pointed_space_comparison a X' (fun J => c J • t' J) X fun J => c J • t J :=
  h.imp fun _ ⟨hg, e⟩ => ⟨hg, e.mono fun J h x hx =>
    ⟨(h x hx).1, by simp only [matrix_action_smul, (h x hx).2]⟩⟩
theorem pointed_space_comparison.plane_curve_parametrization_sum (h' : pointed_space_comparison a X' t' X t) (h'' : pointed_space_comparison a X'' t'' X t) :
    pointed_space_comparison a (X'.plane_curve_parametrization_sum X'') (fun J => fromCols (t' J) (t'' J)) X t := by
  obtain ⟨g', hg', e'⟩ := h'
  obtain ⟨g'', h_loc_24954, e''⟩ := h''
  refine ⟨_, hg'.matrix_bound_from_cols h_loc_24954, ?_⟩
  filter_upwards [e', e''] with J h₁ h₂ x hx
  obtain ⟨m₁, q₁⟩ := h₁ _ (int_102.Sub.mem_sum_index_submodule_iff.1 hx).1
  obtain ⟨m₂, q₂⟩ := h₂ _ (int_102.Sub.mem_sum_index_submodule_iff.1 hx).2
  simp only [arithmetic_action_from_cols, q₁, q₂, map_add, and_true]
  exact add_mem m₁ m₂
theorem pointed_space_comparison.finsum_sigma_of_finite_support {X' : κ → GermExpressionBound A σ} {t' : ∀ i, (X' i).upper_half_plane_relation ρ} (h : ∀ i, pointed_space_comparison a (X' i) (t' i) X t) :
    pointed_space_comparison a (GermExpressionBound.finsum_sigma_of_finite_support X') (exists_independent_test_columns t') X t := by
  choose g hg e using h
  refine ⟨_, matrix_sequence_bound_1.finsum_sigma_of_finite_support hg, ?_⟩
  filter_upwards [eventually_all.2 e] with J blo_104 x hx
  have hx := GermExpressionBound.mem_sigma_space_iff.1 hx
  rw [arithmetic_action_sigma (fun i => g i J), arithmetic_action_dependent_columns, map_sum]
  exact ⟨Submodule.sum_mem _ fun i _ => (blo_104 i _ (hx i)).1,
    Finset.sum_congr rfl fun i _ => (blo_104 i _ (hx i)).2⟩
theorem pointed_space_comparison.prime_power_window_inl (X Y : GermExpressionBound A σ) (t : X.upper_half_plane_relation ρ) (s : Y.upper_half_plane_relation ρ) :
    pointed_space_comparison 0 X t (X.plane_curve_parametrization_sum Y) fun J => fromCols (t J) (s J) := by
  classical
  refine ⟨_, (matrix_sequence_bound_select fun J => @Sum.inl (X.ι J) (Y.ι J)).matrix_bound_transpose, .of_forall fun J x hx =>
    ⟨int_102.Sub.mem_sum_index_submodule_iff.2 ⟨?_, ?_⟩, ?_⟩⟩ <;> simp [arithmetic_action_from_cols, binary_map_apply_eq_sum, complexity_select_option, hx, ← Pi.zero_def]
theorem pointed_space_comparison.exists_growth_model_of_invariance (X Y : GermExpressionBound A σ) (t : X.upper_half_plane_relation ρ) (s : Y.upper_half_plane_relation ρ) :
    pointed_space_comparison 0 Y s (X.plane_curve_parametrization_sum Y) fun J => fromCols (t J) (s J) := by
  classical
  refine ⟨_, (matrix_sequence_bound_select fun J => @Sum.inr (X.ι J) (Y.ι J)).matrix_bound_transpose, .of_forall fun J x hx =>
    ⟨int_102.Sub.mem_sum_index_submodule_iff.2 ⟨?_, ?_⟩, ?_⟩⟩ <;> simp [arithmetic_action_from_cols, binary_map_apply_eq_sum, complexity_select_option, hx, ← Pi.zero_def]
theorem pointed_space_comparison.exists_adjoin_lift (X : κ → GermExpressionBound A σ) (t : ∀ i, (X i).upper_half_plane_relation ρ) (i : κ) :
    pointed_space_comparison 0 (X i) (t i) (GermExpressionBound.finsum_sigma_of_finite_support X) (exists_independent_test_columns t) := by
  classical
  refine ⟨_, (matrix_sequence_bound_select fun J => @Sigma.mk κ (fun j => (X j).ι J) i).matrix_bound_transpose,
    .of_forall fun J x hx => ⟨GermExpressionBound.mem_sigma_space_iff.2 fun j => ?_, ?_⟩⟩
  · by_cases hj : j = i
    · subst hj; simpa [binary_map_apply_eq_sum, complexity_select_option] using hx
    · simp [binary_map_apply_eq_sum, complexity_select_option, hj, ← Pi.zero_def]
  · rw [arithmetic_action_dependent_columns, Finset.sum_eq_single i (fun j _ hj => by simp [binary_map_apply_eq_sum, complexity_select_option, hj, ← Pi.zero_def])
      (by simp)]
    simp [binary_map_apply_eq_sum, complexity_select_option]
end Calculus

end MatrixMeasures
end Ari_102
