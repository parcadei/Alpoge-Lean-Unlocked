module
public import P.StableUnderFiberExtension_M54745

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace Ari_102.number_field_zeta_condition
open MetricCone

variable {A : DenseRationalPlaceSystem}
abbrev bounded_correspondence_of_pairing (A : DenseRationalPlaceSystem) (y : Fin 3 → A.M.F) : A.M.F := affine_pair_value A.mass (integral_block_form ℚ) y (0, 1)
abbrev residue_triple_value_1 (A : DenseRationalPlaceSystem) (P : Nat.Primes) (w : Fin 3 → (A.res P).M.F) : (A.res P).M.F :=
  perfect_field_interpolant (K := AlgebraicClosure (ZMod P)) P (integral_block_form _) w (0 : AlgebraicClosure (ZMod P))
def triple_degree_estimate (d : SubspaceDegree A) (C : ℝ) (y : Fin 3 → A.M.F) (ρ : ℕ) : ℝ :=
  C * (3 * ρ + 1) ^ 2 * (∑ v, d.D (y v) + (3 * ρ + 1) ^ 2 * Real.log (2 * (3 * ρ + 1)))

private theorem correspondence_eq_unit_fiber {y : Fin 3 → A.M.F} {ρ : ℕ} (hρ : ∀ v, weighted_atlas_transform.is_bounded_integral_filtration (y v) ρ) :
    ∃ D : weighted_atlas_transform.Data_1 A.M 3, (∀ v, D.g v = weighted_atlas_transform.projective_point_matrix (integral_block_form ℚ v)) ∧ D.z = y ∧ D.R = (fun _ => ρ) ∧
      bounded_correspondence_of_pairing A y = (D.h A.mass).exi_113 (0, 1) := by
  obtain ⟨D, hg, hz, hR⟩ := exists_projective_data (M := A.M) (integral_block_form_injective (K := ℚ)) (ρ := fun _ => ρ) hρ
  exact ⟨D, hg, hz, hR, hz ▸ affine_pair_value_of_ne_zero A.mass D hg (zero_one_ne_zero ℚ)⟩

theorem pairing_correspondence_bound {d : SubspaceDegree A} {C : ℝ} (hA : d.UniformBoxBounds C) {y : Fin 3 → A.M.F} {ρ : ℕ} (hf : ∀ v, A.type_a_weight_parity_condition (y v))
    (hρ : ∀ v, weighted_atlas_transform.is_bounded_integral_filtration (y v) ρ) :
    A.type_a_weight_parity_condition (bounded_correspondence_of_pairing A y) ∧ weighted_atlas_transform.is_bounded_integral_filtration (bounded_correspondence_of_pairing A y) (3 * ρ) ∧ d.D (bounded_correspondence_of_pairing A y) ≤ triple_degree_estimate d C y ρ ∧
    ∃ err : Nat.Primes → ℝ, (∀ P, 0 ≤ err P) ∧
      (∀ s : Finset Nat.Primes, ∑ P ∈ s, err P * Real.log P ≤ triple_degree_estimate d C y ρ) ∧
      ∀ P, dist (A.map_105 P (bounded_correspondence_of_pairing A y)) (residue_triple_value_1 A P fun v => A.map_105 P (y v)) ^ 2 ≤ 12 * ρ * err P := by
  obtain ⟨D, hg, hz, hR, fib⟩ := correspondence_eq_unit_fiber hρ
  obtain ⟨E, rfl, h_ne_zero_105, hH⟩ : ∃ E : DenseRationalPlaceSystem.IntegralUnimodularTuple A 3, E.toData_1 = D ∧ E.exists_factorial_unit_threshold_of_std = vertex_matrix ∧ E.H = 1 :=
    ⟨⟨D, vertex_matrix, fun v => (hg v).trans (integral_block_eq_cast_vertex ℚ v), det_vertex_matrix, hz ▸ hf, 1,
      fun v => by simpa using vertex_size_le_one v⟩, rfl, rfl, rfl⟩
  have arithmetic_compatibility_of_three_comparisons : E.arithmetic_compatibility_of_three_comparisons = 3 * ρ := by simp [weighted_atlas_transform.Data_1.arithmetic_compatibility_of_three_comparisons, hR]
  have bound : d.unimodular_tuple_pair_height_weight C E (0, 1) = triple_degree_estimate d C y ρ := by
    simp only [SubspaceDegree.unimodular_tuple_pair_height_weight, triple_degree_estimate, ht, arithmetic_compatibility_of_three_comparisons, hH, hz]
    norm_num
  obtain ⟨fin, hD, err, h_arg_12249, errs, red⟩ := hA.node E (0, 1) isCoprime_one_right
  refine ⟨fib ▸ fin, ?_, fib ▸ bound ▸ hD, err, h_arg_12249, fun s => bound ▸ errs s, fun P => ?_⟩
  · rw [fib, ← arithmetic_compatibility_of_three_comparisons]
    exact E.integral_filtration_at_infty (by simp)
  obtain ⟨E', hg', hz', hR'⟩ := exists_projective_data (K := AlgebraicClosure (ZMod P)) (M := (A.res P).M)
    (integral_block_form_injective) (ρ := fun _ => ρ) fun v => DenseRationalPlaceSystem.bounded_filtration_map_residue P (hρ v)
  have isRed : E.IsValuationRingSpecialization P E' :=
    ⟨fun v => by rw [hg', h_ne_zero_105, integral_block_eq_cast_vertex], fun v => by rw [hz', hz], hR'.trans hR.symm⟩
  have growth_sub_sq_le_sub_dist_sq : residue_triple_value_1 A P (fun v => A.map_105 P (y v)) = (E'.h (A.res P).mass).exi_113 (0, 1) := by
    rw [residue_triple_value_1, affine_pair_value_eq_1 (A.res P).mass P integral_block_form_injective (fun v => ⟨ρ, DenseRationalPlaceSystem.bounded_filtration_map_residue P (hρ v)⟩),
      ← hz']
    exact affine_pair_value_of_ne_zero (A.res P).mass E' hg' (weighted_atlas_transform.one_point_factor_ne_zero _) |>.trans (by simp [weighted_atlas_transform.field_range_le_of_ratios_generate])
  have := red P E' isRed
  simp only [arithmetic_compatibility_of_three_comparisons, eventually_bounded_family_relation_of_mem_adjoin, Int.cast_zero, Int.cast_one] at this
  rw [fib, growth_sub_sq_le_sub_dist_sq]
  exact this.trans_eq (by push_cast; ring)

theorem configuration_generated_sublattice_mem {y f : Fin 3 → A.M.F} {ρ : ℕ} (hy : ∀ v, weighted_atlas_transform.is_bounded_integral_filtration (y v) ρ) (hf : ∀ v, weighted_atlas_transform.is_bounded_integral_filtration (f v) ρ)
    {I I' : Finset prime_measure_index} (hI' : Disjoint I I')
    (coordinate_exponent_2 : ∀ v a, int_102.GeneratedSublattice (configuration_subspaces configuration_space.EventualResidueModel A.F I) Unit ((y v).step a))
    (wf : ∀ v a, int_102.GeneratedSublattice (configuration_subspaces configuration_space.EventualResidueModel A.F I') Unit ((f v).step a)) :
    bounded_correspondence_of_pairing A (fun v => y v ⊞₂ f v) = bounded_correspondence_of_pairing A y ⊞₂ bounded_correspondence_of_pairing A f := by
  obtain ⟨E, hg, hz, -, e⟩ := correspondence_eq_unit_fiber hy
  obtain ⟨E', hg', hz', -, e'⟩ := correspondence_eq_unit_fiber hf
  obtain ⟨E'', h_loc_24954, h_loc_12379, -, e''⟩ := correspondence_eq_unit_fiber fun v => (hy v).box (hf v)
  rw [e, e', e'']
  exact A.generated_sublattice_comparison_1 E E' E'' I I' hI' (hz ▸ coordinate_exponent_2) (hz' ▸ wf)
    ⟨funext fun v => (hg' v).trans (hg v).symm, funext fun v => (h_loc_24954 v).trans (hg v).symm⟩
    (fun v => by rw [hz, hz', h_loc_12379]) _ (zero_one_ne_zero ℚ)

theorem pairing_le_correspondence_pairing {f : Fin 3 → A.M.F} {ρ : ℕ} (hf : ∀ v, weighted_atlas_transform.is_bounded_integral_filtration (f v) ρ) (u : A.M.F) :
    ∑ v, MetricCone.matrix_family_bilinear_form (f v) u ≤ MetricCone.matrix_family_bilinear_form (bounded_correspondence_of_pairing A f) u := by
  obtain ⟨D, -, hz, -, e⟩ := correspondence_eq_unit_fiber hf
  rw [e, ← hz]
  exact weighted_atlas_transform.localized_indicator_weight_sub_eq D _ (zero_one_ne_zero ℚ) u

end Ari_102.number_field_zeta_condition
