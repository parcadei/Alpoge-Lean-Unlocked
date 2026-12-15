module

public import P.ExistsBoundedLocalIdealExpansion_M43336
public import P.ExistsBoundedIndexSpanningFamily_M22145

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
open MetricCone Had_100
namespace MatrixMeasures
open DenseRationalPlaceSystem int_102.Sub Matrix
variable {A : DenseRationalPlaceSystem} {σ : DivergentUltrafilterScale} {ρ ρ' : Type} [Fintype ρ] [Fintype ρ'] (d : SubspaceDegree A)
  {a : ℝ} {X X' : GermExpressionBound A σ} {t : X.upper_half_plane_relation ρ} {t' : X'.upper_half_plane_relation ρ}

def compact_chart_density_gluing (X : GermExpressionBound A σ) (t : X.upper_half_plane_relation ρ) (J : ℕ) : ℝ := d.rational_matrix_weight_1 (X.S J) (t J)

def Full_1 (X : GermExpressionBound A σ) (t : X.upper_half_plane_relation ρ) : Prop :=
  ∀ᶠ J in (σ.𝒰 : Filter ℕ), ((X.S J).map (t J) : A.M.Sub ρ) = ⊤

theorem pointed_space_comparison.relation_height_data (h : pointed_space_comparison a X' t' X t) (full : Full_1 X' t') : Full_1 X t := by
  obtain ⟨g, -, h⟩ := h
  filter_upwards [h, full] with J h full
  refine top_le_iff.1 (full ▸ ?_)
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨_, (h x hx).1, (h x hx).2.symm⟩

theorem rank_top_eq_card (A : DenseRationalPlaceSystem) (ρ : Type) [Fintype ρ] : Fin_101.eta_100 (⊤ : A.M.Sub ρ) = Fintype.card ρ := by
  rw [Fin_101.rank_top_eq_card, A.mass, mul_one]

theorem pointed_space_comparison.chart_density_gluing_bound (h : pointed_space_comparison a X' t' X t) (full : Full_1 X' t') :
    scale_comparison_1 σ (compact_chart_density_gluing d X' t') fun J => compact_chart_density_gluing d X t J + Fintype.card ρ * a * σ.u J := by
  have full_of_reciprocal_scaling := h.relation_height_data full
  obtain ⟨g, n, h⟩ := h
  refine .cancel_nonzero_differentiable_factor (K := Fintype.card ρ + 3) (by positivity) fun ε hε => ?_
  filter_upwards [h, full, full_of_reciprocal_scaling, n ε hε, (X.dist_segment_le_max.add X'.dist_segment_le_max).log_bound_of_le_sq hε] with J h full full_of_reciprocal_scaling n scaled_observable_preserves_invariant_tensors
  have := d.compare_compatible_matrix_images (X.word J) (X'.word J) (Real.exp_pos _) n (t := t J) (t' := t' J)
    (map_le_iff_le_comap_1.2 fun x hx => (h x hx).1)
    (fun x hx => by rw [int_102.Sub.mem_matrix_preimage_iff, int_102.Sub.mem_bot_of_empty_variables, matrix_action_sub, matrix_mul_action_eq_comp_apply, (h x hx).2, sub_self])
    (full.trans full_of_reciprocal_scaling.symm)
  rw [full_of_reciprocal_scaling, rank_top_eq_card, Real.log_exp] at this
  unfold compact_chart_density_gluing
  linarith

theorem pointed_space_comparison.limit_le_add_card_mul (h : pointed_space_comparison a X' t' X t) (full : Full_1 X' t') {x' x : ℝ}
    (h' : Tendsto (fun J => compact_chart_density_gluing d X' t' J / σ.u J) σ.𝒰 (𝓝 x'))
    (h'' : Tendsto (fun J => compact_chart_density_gluing d X t J / σ.u J) σ.𝒰 (𝓝 x)) : x' ≤ x + Fintype.card ρ * a :=
  (h.chart_density_gluing_bound d full).limit_le_add_card_mul h' (by simpa only [add_div] using h''.add (tendsto_mul_scale_div_scale σ _))

theorem pointed_space_comparison.gluing_comparison (h : pointed_space_comparison 0 X' t' X t) (full : Full_1 X' t') : scale_comparison_1 σ (compact_chart_density_gluing d X' t') (compact_chart_density_gluing d X t) := by
  simpa only [mul_zero, zero_mul, add_zero] using h.chart_density_gluing_bound d full

theorem scale_comparison_add {s : X'.upper_half_plane_relation ρ'} (w : X'.upper_half_plane_relation ρ) (full : Full_1 X t) (full_of_reciprocal_scaling : Full_1 X' s) :
    scale_comparison_1 σ (fun J => compact_chart_density_gluing d X t J + compact_chart_density_gluing d X' s J) (compact_chart_density_gluing d (X.plane_curve_parametrization_sum X') fun J => fromBlocks (t J) (w J) 0 (s J)) := by
  intro ε hε
  filter_upwards [full, full_of_reciprocal_scaling, (X.dist_segment_le_max.add X'.dist_segment_le_max).log_bound_of_le_sq hε] with J full full_of_reciprocal_scaling scaled_observable_preserves_invariant_tensors
  have := d.exi_200 (X.word J) (X'.word J) (w J) full full_of_reciprocal_scaling
  unfold compact_chart_density_gluing
  linarith

theorem rational_matrix_weight_reindex {ι ι' : Type} [Fintype ι] [Fintype ι'] (e : ι ≃ ι') {S : A.M.Sub ι} {S' : A.M.Sub ι'}
    (hS : A.GeneratedSublattice S) {t : Matrix ρ ι ℚ} {t' : Matrix ρ ι' ℚ} (hm : ∀ x, x ∈ S'.1 ↔ x ∘ e ∈ S.1)
    (ht : ∀ k i, t' k (e i) = t k i) : d.rational_matrix_weight_1 S' t' = d.rational_matrix_weight_1 S t := by
  have key : ∀ z : ι → A.M.W, arithmeticAction_1 A.M.W (reindexing_matrix ℚ e) z = fun k => z (e.symm k) :=
    matrix_action_eq_reindex e.symm _ (fun k => by simp [reindexing_matrix]) fun k i h => by simp [reindexing_matrix, ← Equiv.eq_symm_apply, h]
  have h₁ : S' = exists_perm_iff_constant_on_classes e S := ext_apply_of_mem fun x => (hm x).trans
    ⟨fun h => ⟨_, h, by simp [key]⟩, by rintro ⟨z, hz, rfl⟩; simpa [key, Function.comp_def] using hz⟩
  have h₂ : t' = t.submatrix (Equiv.refl ρ).symm e.symm := by
    ext k i
    simp [← ht]
  rw [h₁, h₂, d.matrix_weight_reindex e (Equiv.refl ρ) hS]

theorem rational_scale_full (φ : ℝ) : Full_1 (GermExpressionBound.top A σ ρ) (rational_scale_matrix σ ρ φ) := .of_forall fun J => by
  classical
  rw [rational_scale_matrix, map_unit_smul (rational_approximation_pos _ _).ne'.isUnit, int_102.Sub.map_one_1]

theorem tendsto_rational_scale_matrix (φ : ℝ) :
    Tendsto (fun J => compact_chart_density_gluing d (GermExpressionBound.top A σ ρ) (rational_scale_matrix σ ρ φ) J / σ.u J) σ.𝒰 (𝓝 (Fintype.card ρ * -φ)) := by
  classical
  refine ((tendsto_log_approximation_ratio σ (-φ)).const_mul _).congr fun J => ?_
  have pos := rational_approximation_pos (σ.u J) (-φ)
  rw [compact_chart_density_gluing, rational_scale_matrix, d.rational_weight_bound generated_sublattice_top_1 _ pos.ne', d.matrix_log_one generated_sublattice_top_1, int_102.Sub.map_one_1, rank_top_eq_card, zero_add,
    ← Rat.cast_abs, abs_of_pos pos, mul_div_assoc]

omit [Fintype ρ] in
theorem pointed_space_comparison.compare_scaled_points (t : X.upper_half_plane_relation ρ) (ϑ h_loc_19482 : ℝ) :
    pointed_space_comparison (h_loc_19482 - ϑ) X (fun J => rational_approximation (σ.u J) h_loc_19482 • t J) X fun J => rational_approximation (σ.u J) ϑ • t J :=
  .saturated_cancel_polynomial_smul ((rational_approximation_estimate σ h_loc_19482).mul (inverse_approximation_neg σ ϑ)) fun J => by
    rw [smul_smul, inv_mul_cancel_right₀ (rational_approximation_pos _ _).ne']

theorem scale_matrix_comparison (φ φ' : ℝ) : pointed_space_comparison (φ - φ') (GermExpressionBound.top A σ ρ) (rational_scale_matrix σ ρ φ') (GermExpressionBound.top A σ ρ) (rational_scale_matrix σ ρ φ) := by
  classical
  exact (pointed_space_comparison.compare_scaled_points (X := GermExpressionBound.top A σ ρ) (fun _ => 1) (-φ) (-φ')).mono (by linarith)

theorem matrix_sequence_bound_1.pointed_space_comparison_of_scale {c : ℝ} (h : matrix_sequence_bound_1 σ c t) : pointed_space_comparison 0 X t (GermExpressionBound.top A σ ρ) (rational_scale_matrix σ ρ (-c)) := by
  refine ⟨_, (h.smul (inverse_approximation_neg σ (- -c))).mono (by linarith), .of_forall fun J x _ => ⟨subfield_condition_top _, ?_⟩⟩
  rw [rational_scale_action_eq_smul, matrix_action_smul, smul_smul, mul_inv_cancel₀ (rational_approximation_pos _ _).ne', one_smul]

theorem tendsto_normalized_chart_density {φ φ' : ℝ} (h : pointed_space_comparison 0 (GermExpressionBound.top A σ ρ) (rational_scale_matrix σ ρ φ) X t)
    (h' : pointed_space_comparison 0 X t (GermExpressionBound.top A σ ρ) (rational_scale_matrix σ ρ φ')) :
    Tendsto (fun J => compact_chart_density_gluing d X t J / σ.u J) σ.𝒰 (𝓝 (exists_pointwise_ultrafilter_limit σ.𝒰 fun J => compact_chart_density_gluing d X t J / σ.u J)) :=
  tendsto_normalized_ultralimit_1 (h.gluing_comparison d (rational_scale_full φ)) (h'.gluing_comparison d (h.relation_height_data (rational_scale_full φ)))
    (tendsto_rational_scale_matrix d φ) (tendsto_rational_scale_matrix d φ')

end MatrixMeasures
end Ari_102
