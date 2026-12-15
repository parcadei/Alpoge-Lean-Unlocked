module

public import P.ExistsAlgClosedValuationExtension_M38286
public import P.ExistsUniformValuationBoundOfIsAlgebra_M38995
public import P.MeasureMatrixConvergence_M06998
public import P.BoundedMultiplierOfCellBounds_M37816

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
open MetricCone Had_100

namespace DivergentUltrafilterScale
variable {σ : DivergentUltrafilterScale} {m m' : ℕ → ℕ}
def is_admissible_scale_sequence (σ : DivergentUltrafilterScale) (m : ℕ → ℕ) : Prop :=
  ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), (m J : ℝ) ^ 3 ≤ c * σ.u J

theorem eventually_one_le_scale_2 (σ : DivergentUltrafilterScale) : ∀ᶠ J in (σ.𝒰 : Filter ℕ), 1 ≤ σ.u J := by
  exact σ.tendsto_div_zero_of_mul_lt_denominator.eventually_ge_atTop 1
theorem is_admissible_scale_sequence.mono (h : σ.is_admissible_scale_sequence m) (le : ∀ J, m' J ≤ m J) : σ.is_admissible_scale_sequence m' := by
  obtain ⟨c, hc⟩ := h
  exact ⟨c, hc.mono fun J blo_104 => le_trans (by gcongr; exact le J) blo_104⟩
theorem is_admissible_scale_sequence.add (h : σ.is_admissible_scale_sequence m) (h' : σ.is_admissible_scale_sequence m') : σ.is_admissible_scale_sequence fun J => m J + m' J := by
  exact MatrixMeasures.is_scale_bounded_sequence.add h h'
theorem is_admissible_scale_sequence.expansion_const_mul (h : σ.is_admissible_scale_sequence m) (k : ℕ) : σ.is_admissible_scale_sequence fun J => k * m J := by
  obtain ⟨c, hc⟩ := h
  refine ⟨k ^ 3 * c, hc.mono fun J blo_104 => ?_⟩
  push_cast
  rw [mul_pow, mul_assoc]
  exact mul_le_mul_of_nonneg_left blo_104 (by positivity)
theorem admissible_scale_one (σ : DivergentUltrafilterScale) : σ.is_admissible_scale_sequence fun _ => 1 := by
  exact MatrixMeasures.scale_bounded_const σ 1
theorem is_admissible_scale_sequence.tendsto_div_scale_zero (h : σ.is_admissible_scale_sequence m) {f : ℕ → ℝ} {C : ℝ}
    (hf : ∀ᶠ J in (σ.𝒰 : Filter ℕ), |f J| ≤ C * (m J * scaled_observable_preserves_invariant_tensors (m J))) :
    Tendsto (fun J => f J / σ.u J) σ.𝒰 (𝓝 0) := by
  have hC := (SubspaceSequence.tendsto_scaled_reciprocal_bound_zero h).const_mul |C|
  rw [mul_zero] at hC
  refine squeeze_zero_norm' ?_ hC
  filter_upwards [hf, MatrixMeasures.eventually_scale_bounds σ] with J blo_104 pos
  rw [Real.norm_eq_abs, abs_div, abs_of_pos pos, mul_div_assoc']
  gcongr
  exact blo_104.trans (mul_le_mul_of_nonneg_right (le_abs_self C)
    (mul_nonneg (Nat.cast_nonneg _) (reciprocal_integral_bound_nonneg _)))
theorem is_admissible_scale_sequence.tendsto_scaled_reciprocal_bound_zero (h : σ.is_admissible_scale_sequence m) : Tendsto (fun J => scaled_observable_preserves_invariant_tensors (m J) / σ.u J) σ.𝒰 (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  filter_upwards [MatrixMeasures.is_scale_bounded_sequence.log_bound_of_le_sq h (half_pos hε), MatrixMeasures.eventually_scale_bounds σ] with J blo_104 pos
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (reciprocal_integral_bound_nonneg _) pos.le), div_lt_iff₀ pos]
  linarith [mul_pos hε pos]
end DivergentUltrafilterScale

namespace SubspaceSequence
open DenseRationalPlaceSystem
variable {A : DenseRationalPlaceSystem} {σ : DivergentUltrafilterScale} {l : SubspaceSequence A σ} {S : ℕ → A.M.Sub Unit}

theorem rational_approximation_le_iff_filtered_lift {hS : ∀ J, A.GeneratedSublattice (S J)} {ϑ : ℝ} :
    valuation_of_directional_difference ϑ (fg_adjoin_and_is_transcendence_basis S hS) ≤ l ↔ rooted_direction_relation σ S (fun J => rational_approximation (σ.u J) ϑ • 1) l.S l.t := by
  exact le_iff_filtered_model_lift.trans (filtered_model_lift_reindex_iff (S' := S) (t' := fun J => rational_approximation (σ.u J) ϑ • 1)
    fun _ => Fintype.equivFin Unit)
variable {d : SubspaceDegree A} (R : (exists_bounded_rational_witness d σ).Real)
theorem joined_weight_bound (h : l.is_admissible_subspace_sequence) (hS : ∀ J, A.GeneratedSublattice (S J)) (φ : ℝ) :
    Tendsto (fun J => d.rational_matrix_weight_1 (is_big_o_finset_sum (l.S J) (S J))
      (Matrix.fromCols (l.t J) (rational_approximation (σ.u J) φ • 1)) / σ.u J) σ.𝒰
      (𝓝 (R.C.toCommensurableSublatticeFamily.compact_chart_density_gluing (R.U l ⊔ R.C.exists_uniform_valuation_bound_of_is_algebraic (-φ) (R.U (fg_adjoin_and_is_transcendence_basis S hS))))) := by
  have lim := ((h.mono (le_sequence_sum_left l (valuation_of_directional_difference φ (fg_adjoin_and_is_transcendence_basis S hS)))).U R).2.2
  have e : R.U (valuation_of_directional_difference φ (fg_adjoin_and_is_transcendence_basis S hS)) = R.C.exists_uniform_valuation_bound_of_is_algebraic (-φ) (R.U (fg_adjoin_and_is_transcendence_basis S hS)) := R.map_shift φ _
  rw [subspace_of_sum_eq_sup R, e] at lim
  refine lim.congr fun J => congrArg (· / σ.u J) ((rational_weight_of_sequence d J).trans ?_)
  refine rational_matrix_weight_reindex d ((Equiv.refl _).sumCongr (Fintype.equivFin Unit))
    (generated_sublattice_combine (l.word J) (hS J)) (fun x => ?_) ?_
  · change _ ∧ _ ↔ _ ∧ _
    exact and_congr Iff.rfl mem_reindex_iff
  · rintro k (a | u) <;> rfl
end SubspaceSequence
end Ari_102
