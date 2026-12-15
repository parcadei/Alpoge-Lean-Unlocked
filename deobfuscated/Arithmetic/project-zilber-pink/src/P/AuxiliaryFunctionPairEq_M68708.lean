module

public import P.WeightedSumOnCountFibre_M34156
public import P.ExistsUniformTraceBound_M64137
import P.NonemptyMonotoneSubspacePair_M65924
import P.ScaledFiltrationStep_M71230

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Ari_102.FiniteConfigurations
open ProbabilityTheory MeasureTheory
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def complex_auxiliary_function_2 (σ β β' : ℝ) : ℝ := ∫ z, Real.exp (max (σ * z + β) β') ∂gaussianReal 0 1

def norm_scale (σ b : ℝ) : ℝ := (gaussianReal 0 1).real {z | b ≤ σ * z}

namespace MatrixNormConvexity
variable {r : FinitelyGeneratedRelAlgClosedBase E E} (h : MatrixNormConvexity r) (ρ : MonotoneSubspacePair r)
include h

theorem count_fiber_eq_norm_scale (e : E) (b : ℝ) :
    ρ.M.rel (ρ.weighted_sum_on_count_fibre e b ⟨0, 0⟩) (ρ.K ⟨0, 0⟩) = ENNReal.ofReal (norm_scale ‖e‖ b) := by
  obtain ⟨W⟩ := IntegrableFunctions_3.number_field_approximation_data_nonempty h ρ
  rw [← IntegrableFunctions_3.chart_comparison_relation_eq_fibre_relation h ρ, ← IntegrableFunctions_3.tail_measure_eq_chart_comparison h W,
    IntegrableFunctions_3.measure_eq_scaled_gaussian h W, norm_scale, measureReal_def, measureReal_def,
    Measure.map_apply (by fun_prop) measurableSet_Ici]
  rfl

theorem count_fiber_eq_local_factor (ξ η : E) {p q s : ℝ} (hp : p ^ 2 = ‖ξ‖ ^ 2) (hq : p * q = inner ℝ ξ η)
    (hs : q ^ 2 + s ^ 2 = ‖η‖ ^ 2) (a b : ℝ) :
    ρ.M.rel (ρ.weighted_sum_on_count_fibre ξ a ⟨0, 0⟩ ⊓ ρ.weighted_sum_on_count_fibre η b ⟨0, 0⟩) (ρ.K ⟨0, 0⟩) =
      ENNReal.ofReal (local_factor p q s a b) := by
  obtain ⟨W⟩ := IntegrableFunctions_3.number_field_approximation_data_nonempty h ρ
  have hξ := IntegrableFunctions_3.kernel_le_weighted_sum ρ ξ a ⟨0, 0⟩
  have hη := IntegrableFunctions_3.kernel_le_weighted_sum ρ η b ⟨0, 0⟩
  have hfin := ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨IntegrableFunctions_3.weighted_fibre_distance_ne_top h ρ ξ a 0,
    IntegrableFunctions_3.weighted_fibre_distance_ne_top h ρ η b 0⟩) (IntegrableFunctions_3.rel_sup_add_rel_inf hξ hη ▸ le_add_self)
  rw [← ENNReal.ofReal_toReal hfin, ← IntegrableFunctions_3.relative_read_value W (le_inf hξ hη)
    (inf_le_left.trans (IntegrableFunctions_3.weighted_sum_zero_le_sup ρ ξ a 0)),
    ← IntegrableFunctions_3.pairing_eq_read_inf h W, ← Mri_100.measure_upper_rectangle_eq_inf,
    IntegrableFunctions_3.joint_measure_eq_plane_measure h W ξ η hp hq hs,
    plane_measure, local_factor, measureReal_def, measureReal_def,
    Measure.map_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici)]
  rfl

theorem auxiliary_function_pair_eq (ξ : E) (β β' : ℝ) :
    r.filtered_matrix_bound (fun _ : Unit => ⟨0, 0⟩) (fun o : Bool => if o then ⟨ξ, β⟩ else ⟨0, β'⟩) =
      complex_auxiliary_function_2 ‖ξ‖ β β' := by
  obtain ⟨ρ'⟩ := FilteredMatrixGauge.nonempty_monotone_subspace_pair r
  obtain ⟨W⟩ := IntegrableFunctions_3.number_field_approximation_data_nonempty h ρ'
  have key := ρ'.high_low_pairing (fun o : Bool => if o then (⟨ξ, β⟩ : Tag E) else ⟨0, β'⟩)
    (fun _ : Unit => (⟨0, 0⟩ : Tag E))
  simp only [MonotoneSubspacePair.high, MonotoneSubspacePair.low, Fintype.univ_bool, univ_unique, sup_insert, sup_singleton,
    inf_singleton, Function.comp_apply, ite_true, Bool.false_eq_true, ite_false,
    IntegrableFunctions_3.exponential_max_integral h W, IntegrableFunctions_3.measure_eq_scaled_gaussian h W] at key
  rw [lintegral_map (by fun_prop) (by fun_prop)] at key
  rw [complex_auxiliary_function_2, integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ => (Real.exp_pos _).le)
    (by fun_prop), key, ENNReal.toReal_ofReal (by unfold FilteredMatrixGauge.filtered_matrix_bound; positivity)]

theorem auxiliary_function_diagonal (ζ : E) (β β' : ℝ) :
    r.filtered_matrix_bound (fun o : Bool => if o then ⟨ζ, -β⟩ else ⟨0, -β'⟩) (fun _ : Unit => ⟨0, 0⟩) =
      complex_auxiliary_function_2 ‖ζ‖ β β' := by
  rw [← h.flat_condition_transpose.auxiliary_function_pair_eq ζ β β', FilteredMatrixGauge.filtered_matrix_bound, FilteredMatrixGauge.filtered_matrix_bound]
  erw [FilteredMatrixGauge.dual_norm_eq_transpose]
  congr 2 <;> funext o <;> first | rfl | (cases o <;> simp [Tag.exi_106])

end MatrixNormConvexity
end Ari_102.FiniteConfigurations
