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
  obtain ⟨g, -, hg⟩ := h
  filter_upwards [hg, full] with J hg blo_104
  rw [eq_top_iff, ← blo_104]
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨_, (hg x hx).1, (hg x hx).2.symm⟩
theorem rank_top_eq_card (A : DenseRationalPlaceSystem) (ρ : Type) [Fintype ρ] : Fin_101.eta_100 (⊤ : A.M.Sub ρ) = Fintype.card ρ := by
  rw [Fin_101.rank_top_eq_card, A.mass, mul_one]
theorem pointed_space_comparison.chart_density_gluing_bound (h : pointed_space_comparison a X' t' X t) (full : Full_1 X' t') :
    scale_comparison_1 σ (compact_chart_density_gluing d X' t') fun J => compact_chart_density_gluing d X t J + Fintype.card ρ * a * σ.u J := by
  obtain ⟨g, hg, hS⟩ := id h
  refine scale_comparison_1.cancel_nonzero_differentiable_factor (K := Fintype.card ρ + 1) (by positivity) fun ε hε => ?_
  filter_upwards [hS, full, h.relation_height_data full, hg ε hε, (GermExpressionBound.scale_bounded_sum_card X X').log_bound_of_le_sq (div_pos hε three_pos)]
    with J hS hJ' blo_104 h_loc_14347 exists_homogeneous_specialization
  have := d.compare_compatible_matrix_images (X.word J) (X'.word J) (Real.exp_pos _) h_loc_14347
    (map_le_iff_le_comap_1.2 fun x hx => (hS x hx).1)
    (fun x hx => by simp [matrix_action_sub, matrix_mul_action_eq_comp_apply, (hS x hx).2]) (hJ'.trans blo_104.symm)
  rw [blo_104, rank_top_eq_card, Real.log_exp] at this
  simp only [compact_chart_density_gluing, Fintype.card_sum] at *
  nlinarith
theorem pointed_space_comparison.limit_le_add_card_mul (h : pointed_space_comparison a X' t' X t) (full : Full_1 X' t') {x' x : ℝ}
    (h' : Tendsto (fun J => compact_chart_density_gluing d X' t' J / σ.u J) σ.𝒰 (𝓝 x'))
    (h'' : Tendsto (fun J => compact_chart_density_gluing d X t J / σ.u J) σ.𝒰 (𝓝 x)) : x' ≤ x + Fintype.card ρ * a :=
  (h.chart_density_gluing_bound d full).limit_le_add_card_mul h' <|
    (h''.add (tendsto_mul_scale_div_scale σ _)).congr fun _ => (add_div _ _ _).symm
theorem pointed_space_comparison.gluing_comparison (h : pointed_space_comparison 0 X' t' X t) (full : Full_1 X' t') :
    scale_comparison_1 σ (compact_chart_density_gluing d X' t') (compact_chart_density_gluing d X t) := by
  simpa using h.chart_density_gluing_bound d full
theorem scale_comparison_add {s : X'.upper_half_plane_relation ρ'} (w : X'.upper_half_plane_relation ρ) (full : Full_1 X t) (full_of_reciprocal_scaling : Full_1 X' s) :
    scale_comparison_1 σ (fun J => compact_chart_density_gluing d X t J + compact_chart_density_gluing d X' s J)
      (compact_chart_density_gluing d (X.plane_curve_parametrization_sum X') fun J => fromBlocks (t J) (w J) 0 (s J)) := by
  intro ε hε
  filter_upwards [full, full_of_reciprocal_scaling, (GermExpressionBound.scale_bounded_sum_card X X').log_bound_of_le_sq hε] with J blo_104 hJ' exists_homogeneous_specialization
  have := d.exi_200 (X.word J) (X'.word J) (w J) blo_104 hJ'
  simp only [compact_chart_density_gluing, Fintype.card_sum] at *
  linarith
theorem rational_matrix_weight_reindex {ι ι' : Type} [Fintype ι] [Fintype ι'] (e : ι ≃ ι') {S : A.M.Sub ι}
    {S' : A.M.Sub ι'}
    (hS : A.GeneratedSublattice S) {t : Matrix ρ ι ℚ} {t' : Matrix ρ ι' ℚ} (hm : ∀ x, x ∈ S'.1 ↔ x ∘ e ∈ S.1)
    (ht : ∀ k i, t' k (e i) = t k i) : d.rational_matrix_weight_1 S' t' = d.rational_matrix_weight_1 S t := by
  classical
  have ha : reindexing_matrix ℚ e = complexity_select_option ℚ e.symm := by ext; simp [reindexing_matrix, complexity_select_option, Equiv.eq_symm_apply]
  obtain rfl : t' = t.submatrix id e.symm := by ext k i; simpa using ht k (e.symm i)
  rw [show S' = exists_perm_iff_constant_on_classes e S from int_102.Sub.ext fun x => by
    simp [hm, ha, -selection_action_eq_precomposition, action_select_eq_comp, Equiv.comp_symm_eq]]
  exact d.matrix_weight_reindex e (.refl ρ) hS t

theorem rational_scale_full (φ : ℝ) : Full_1 (GermExpressionBound.top A σ ρ) (rational_scale_matrix σ ρ φ) := by
  classical
  exact .of_forall fun J => int_102.Sub.map_top_of_right_inverse (s := (rational_approximation (σ.u J) (-φ))⁻¹ • 1)
    (by simp [rational_scale_matrix, (rational_approximation_pos _ _).ne'])
theorem tendsto_rational_scale_matrix (φ : ℝ) :
    Tendsto (fun J => compact_chart_density_gluing d (GermExpressionBound.top A σ ρ) (rational_scale_matrix σ ρ φ) J / σ.u J) σ.𝒰
      (𝓝 (Fintype.card ρ * -φ)) := by
  classical
  refine ((tendsto_log_approximation_ratio σ (-φ)).const_mul (Fintype.card ρ : ℝ)).congr fun J => ?_
  rw [compact_chart_density_gluing, rational_scale_matrix, d.rational_weight_bound generated_sublattice_top_1 _ (rational_approximation_pos _ _).ne', d.matrix_log_one generated_sublattice_top_1, int_102.Sub.map_one_1,
    rank_top_eq_card, abs_of_pos (by exact_mod_cast rational_approximation_pos _ _), zero_add, mul_div_assoc]
omit [Fintype ρ] in
theorem pointed_space_comparison.compare_scaled_points (t : X.upper_half_plane_relation ρ) (ϑ h_loc_19482 : ℝ) :
    pointed_space_comparison (h_loc_19482 - ϑ) X (fun J => rational_approximation (σ.u J) h_loc_19482 • t J) X fun J => rational_approximation (σ.u J) ϑ • t J := by
  refine .saturated_cancel_polynomial_smul (c := fun J => rational_approximation (σ.u J) h_loc_19482 * (rational_approximation (σ.u J) ϑ)⁻¹)
    (sub_eq_add_neg h_loc_19482 ϑ ▸ (rational_approximation_estimate σ h_loc_19482).mul (inverse_approximation_neg σ ϑ)) fun J => ?_
  rw [smul_smul, mul_assoc, inv_mul_cancel₀ (rational_approximation_pos _ _).ne', mul_one]
theorem scale_matrix_comparison (φ φ' : ℝ) :
    pointed_space_comparison (φ - φ') (GermExpressionBound.top A σ ρ) (rational_scale_matrix σ ρ φ') (GermExpressionBound.top A σ ρ) (rational_scale_matrix σ ρ φ) := by
  classical
  exact (pointed_space_comparison.compare_scaled_points (X := GermExpressionBound.top A σ ρ) (fun _ => 1) (-φ) (-φ')).mono (by linarith)
theorem matrix_sequence_bound_1.pointed_space_comparison_of_scale {c : ℝ} (h : matrix_sequence_bound_1 σ c t) : pointed_space_comparison 0 X t (GermExpressionBound.top A σ ρ) (rational_scale_matrix σ ρ (-c)) := by
  classical
  refine ⟨fun J => (rational_approximation (σ.u J) c)⁻¹ • t J, by simpa using matrix_sequence_bound_1.smul (inverse_approximation_neg σ c) h, ?_⟩
  exact .of_forall fun J x _ => ⟨subfield_condition_top _, by
    rw [rational_scale_action_eq_smul, neg_neg, matrix_action_smul, smul_smul, mul_inv_cancel₀ (rational_approximation_pos _ _).ne', one_smul]⟩
theorem tendsto_normalized_chart_density {φ φ' : ℝ} (h : pointed_space_comparison 0 (GermExpressionBound.top A σ ρ) (rational_scale_matrix σ ρ φ) X t)
    (h' : pointed_space_comparison 0 X t (GermExpressionBound.top A σ ρ) (rational_scale_matrix σ ρ φ')) :
    Tendsto (fun J => compact_chart_density_gluing d X t J / σ.u J) σ.𝒰 (𝓝 (exists_pointwise_ultrafilter_limit σ.𝒰 fun J => compact_chart_density_gluing d X t J / σ.u J)) :=
  tendsto_normalized_ultralimit_1 (h.gluing_comparison d (rational_scale_full φ)) (h'.gluing_comparison d (h.relation_height_data (rational_scale_full φ)))
    (tendsto_rational_scale_matrix d φ) (tendsto_rational_scale_matrix d φ')
end MatrixMeasures
end Ari_102
