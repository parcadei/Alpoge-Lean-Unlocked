import P.FiniteScaleParameters_M19417
import P.EvalAppendRenameRight_M50171
import P.FiniteScaleParameters_M88361
import P.HomogeneousSpanBoundOfNullstellensatz_M74619

section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.ModularMeasure_3
variable [w_arith.Pri_100.Ari_100]
open MetricCone
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : prime_measure_space_2 p} [W.IsDense] {s : Sc} {n C₀ : ℕ}
  (h : w_arith.Pri_100.FiniteScaleParameters s n C₀ p)
include h
theorem _root_.w_arith.Pri_100.siegel_frame_comparison {x x' : (characteristic_locus → ZMod (p ^ n)) → W.M.F} {X Y : characteristic_locus → ℤ} {Q : ℤ}
    {E' L₀ : characteristic_locus → ZMod (p ^ n)} (hx : EquivariantFiltrationAssignment x)
    (hx' : EquivariantFiltrationAssignment x') (le : Le x (witt_lift_matrix_condition W)) (h_arg_13921 : siegel_uniformization_1 L₀)
    (h_arg_1167 : thi_100 (fun ω => L₀ ω ≠ derivation_residue_set _ (fun ω => X ω + Q * Y ω) ω) ≤ 2 * s.J⁻¹ ^ 5) (h_loc_3626 : siegel_uniformization_1 E')
    (hi : Indep E' fun ω => X ω + Q * Y ω) (h_loc_16975 : thi_100 (fun ω => E' ω ≠ derivation_residue_set _ Y ω) ≤ s.J⁻¹ ^ 5) :
    ∃ E₁ E₂, siegel_uniformization_1 (exi_114 E₁ E₂) ∧ thi_100 (fun ω => E₁ ω ≠ derivation_residue_set _ X ω ∨ E₂ ω ≠ derivation_residue_set _ Y ω) ≤ 3 * s.J⁻¹ ^ 5 ∧
      ∀ E, prime_power_residue_family_condition s E (fun ω => X ω + Q * Y ω) →
        dist (filtration_level_condition_bounded_filtration_map (fun ω => X ω + Q * Y ω) (x (homogeneous_gluing_base_change E₁ E₂ Q) ⊞₂ x' E₂)) (x E) ≤ 8 * exists_integral_lift_of_integer s := by
  obtain ⟨det_102, determinant_product_equations_of_pos⟩ := h.equivariant_prime_family_bound 4
  obtain ⟨h_arg_1923, mul_vec_eq_zero_of_det_ne_zero⟩ := h.equivariant_prime_family_bound 3
  set V := fun ω => X ω + Q * Y ω with hV
  have definable_iterate_growth_bounds : observable_relation (derivation_residue_set (p ^ n) V) V := fun ω ω' e => congrArg Int.cast e
  obtain ⟨L, h_loc_24651, iL, padic_prime_ideal⟩ := exists_independent_uniform_coupling hi.symm definable_iterate_growth_bounds h_arg_13921
  replace padic_prime_ideal := padic_prime_ideal.trans h_arg_1167
  obtain ⟨u₁, i₁⟩ := uniform_independent_sub_observable (f := fun ω => (Q : ZMod (p ^ n)) * E' ω) h_loc_24651
      (indep_of_observable_left iL (observable_relation_prime_power_zero_one _ _))
    (by analytic_polynomial_condition_holds_2)
  refine ⟨_, E', uniformization_of_pair_transform u₁ h_loc_3626 i₁, ?_, fun E hE => ?_⟩
  · refine (measure_le_add_of_cover padic_prime_ideal h_loc_16975 fun ω h₁ h₂ => ?_).trans (by linarith)
    simp only [not_or, not_not, derivation_residue_set, hV] at h₁ h₂ ⊢
    simp [h₁, h₂]
  rw [show homogeneous_gluing_base_change (fun ω => L ω - (Q : ZMod (p ^ n)) * E' ω) E' Q =
      L from funext fun ω => by simp [homogeneous_gluing_base_change], binary_sum_comm,
    filtration_add_independent iL.symm (coordinate_pair_relation _ _) (hx'.preserved_under_nonneg_shift _ h_loc_3626) (hx'.eqv.exists_base_coordinates_of_galois_stable_line h_loc_3626)
        ((hx.eqv.exists_base_coordinates_of_galois_stable_line h_loc_24651).mono (observable_relation_prime_power_zero_one _ _))]
  have d₁ := filtration_distance_bound h.two_le_index h.log_card_prime_power_le hx.eqv (residue_bound_of_divisibility le) h_loc_24651 hi.2.1 definable_iterate_growth_bounds padic_prime_ideal (by linarith)
  have d₂ := mab_100 h.two_le_index h.log_card_prime_power_le hx.eqv (residue_bound_of_divisibility le) h_loc_24651 hE.1
    ((measure_le_add_of_cover padic_prime_ideal hE.2 fun ω h₁ h₂ => not_not.2 ((not_not.1 h₁).trans (not_not.1 h₂).symm)).trans
        (by linarith))
  simp only [NNReal.coe_one] at d₁ d₂
  linarith [dist_triangle_left (filtration_level_condition_bounded_filtration_map V (x L)) (x E) (x L)]
end Ari_102.PrimeLocalAnalysis.ModularMeasure_3
