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

theorem pairing_correspondence_bound {d : SubspaceDegree A} {C : ℝ} (hA : d.UniformBoxBounds C) {y : Fin 3 → A.M.F} {ρ : ℕ} (hf : ∀ v, A.type_a_weight_parity_condition (y v))
    (hρ : ∀ v, weighted_atlas_transform.is_bounded_integral_filtration (y v) ρ) :
    A.type_a_weight_parity_condition (bounded_correspondence_of_pairing A y) ∧ weighted_atlas_transform.is_bounded_integral_filtration (bounded_correspondence_of_pairing A y) (3 * ρ) ∧ d.D (bounded_correspondence_of_pairing A y) ≤ triple_degree_estimate d C y ρ ∧
    ∃ err : Nat.Primes → ℝ, (∀ P, 0 ≤ err P) ∧
      (∀ s : Finset Nat.Primes, ∑ P ∈ s, err P * Real.log P ≤ triple_degree_estimate d C y ρ) ∧
      ∀ P, dist (A.map_105 P (bounded_correspondence_of_pairing A y)) (residue_triple_value_1 A P fun v => A.map_105 P (y v)) ^ 2 ≤ 12 * ρ * err P := by
  obtain ⟨D, hg, rfl, hR⟩ := exists_projective_data (M := A.M) integral_block_form_injective (ρ := fun _ => ρ) hρ
  let E : DenseRationalPlaceSystem.IntegralUnimodularTuple A 3 := ⟨D, vertex_matrix, fun v => (hg v).trans (integral_block_eq_cast_vertex ℚ v), det_vertex_matrix, hf, 1, vertex_size_le_one⟩
  have arithmetic_compatibility_of_three_comparisons : D.arithmetic_compatibility_of_three_comparisons = 3 * ρ := by simp [weighted_atlas_transform.Data_1.arithmetic_compatibility_of_three_comparisons, hR]
  have e : bounded_correspondence_of_pairing A D.z = (D.h A.mass).exi_113 (eventually_bounded_family_relation_of_mem_adjoin (0, 1)) := by
    rw [show eventually_bounded_family_relation_of_mem_adjoin (0, 1) = (0, 1) by simp [eventually_bounded_family_relation_of_mem_adjoin]]
    exact affine_pair_value_of_ne_zero _ D hg (zero_one_ne_zero ℚ)
  have eβ : d.unimodular_tuple_pair_height_weight C E (0, 1) = triple_degree_estimate d C D.z ρ := by
    simp [SubspaceDegree.unimodular_tuple_pair_height_weight, triple_degree_estimate, E, arithmetic_compatibility_of_three_comparisons, ht]
  obtain ⟨fin, hD, err, h0, hs, hd⟩ := hA.node E (0, 1) isCoprime_one_right
  rw [eβ] at hD hs
  refine ⟨e ▸ fin, ?_, e ▸ hD, err, h0, hs, fun P => ?_⟩
  · rw [bounded_correspondence_of_pairing, affine_pair_value_of_ne_zero _ D hg (zero_one_ne_zero ℚ), ← arithmetic_compatibility_of_three_comparisons]
    exact D.integral_filtration_at_infty (zero_one_ne_zero ℚ)
  · obtain ⟨D', hg', hz', hR'⟩ := exists_projective_data (M := (A.res P).M) integral_block_form_injective (ρ := fun _ => ρ)
      fun v => DenseRationalPlaceSystem.bounded_filtration_map_residue P (hρ v)
    have h := hd P D' ⟨fun v => (hg' v).trans (integral_block_eq_cast_vertex _ v), fun v => congrFun hz' v, hR'.trans hR.symm⟩
    have e' : (residue_triple_value_1 A P fun v => A.map_105 P (D.z v)) =
        (D'.h (A.res P).mass).exi_113 (((0 : ℤ) : prime_field_alg_closure P), ((1 : ℤ) : prime_field_alg_closure P)) := by
      rw [Int.cast_zero, Int.cast_one, ← affine_pair_value_of_ne_zero _ D' hg' (zero_one_ne_zero _), hz']
      exact affine_pair_value_eq_1 (A.res P).mass P integral_block_form_injective (fun v => ⟨ρ, DenseRationalPlaceSystem.bounded_filtration_map_residue P (hρ v)⟩) _
    rw [e, e']
    refine h.trans_eq ?_
    change 4 * (D.arithmetic_compatibility_of_three_comparisons : ℝ) * _ = _
    rw [arithmetic_compatibility_of_three_comparisons]
    push_cast
    ring

theorem configuration_generated_sublattice_mem {y f : Fin 3 → A.M.F} {ρ : ℕ} (hy : ∀ v, weighted_atlas_transform.is_bounded_integral_filtration (y v) ρ) (hf : ∀ v, weighted_atlas_transform.is_bounded_integral_filtration (f v) ρ)
    {I I' : Finset prime_measure_index} (hI' : Disjoint I I')
    (coordinate_exponent_2 : ∀ v a, int_102.GeneratedSublattice (configuration_subspaces configuration_space.EventualResidueModel A.F I) Unit ((y v).step a))
    (wf : ∀ v a, int_102.GeneratedSublattice (configuration_subspaces configuration_space.EventualResidueModel A.F I') Unit ((f v).step a)) :
    bounded_correspondence_of_pairing A (fun v => y v ⊞₂ f v) = bounded_correspondence_of_pairing A y ⊞₂ bounded_correspondence_of_pairing A f := by
  obtain ⟨D'', h_loc_24954, h_loc_12379, -⟩ := exists_projective_data (M := A.M) integral_block_form_injective fun v => (hy v).box (hf v)
  obtain ⟨D, hg, rfl, -⟩ := exists_projective_data (M := A.M) integral_block_form_injective (ρ := fun _ => ρ) hy
  obtain ⟨D', hg', rfl, -⟩ := exists_projective_data (M := A.M) integral_block_form_injective (ρ := fun _ => ρ) hf
  rw [← h_loc_12379, bounded_correspondence_of_pairing, bounded_correspondence_of_pairing, bounded_correspondence_of_pairing, affine_pair_value_of_ne_zero _ D hg (zero_one_ne_zero ℚ), affine_pair_value_of_ne_zero _ D' hg' (zero_one_ne_zero ℚ),
    affine_pair_value_of_ne_zero _ D'' h_loc_24954 (zero_one_ne_zero ℚ)]
  exact A.generated_sublattice_comparison_1 D D' D'' I I' hI' coordinate_exponent_2 wf ⟨funext fun v => (hg' v).trans (hg v).symm,
    funext fun v => (h_loc_24954 v).trans (hg v).symm⟩ (congrFun h_loc_12379) _ (zero_one_ne_zero ℚ)

theorem pairing_le_correspondence_pairing {f : Fin 3 → A.M.F} {ρ : ℕ} (hf : ∀ v, weighted_atlas_transform.is_bounded_integral_filtration (f v) ρ) (u : A.M.F) :
    ∑ v, MetricCone.matrix_family_bilinear_form (f v) u ≤ MetricCone.matrix_family_bilinear_form (bounded_correspondence_of_pairing A f) u := by
  obtain ⟨D, hg, rfl, -⟩ := exists_projective_data (M := A.M) integral_block_form_injective (ρ := fun _ => ρ) hf
  rw [bounded_correspondence_of_pairing, affine_pair_value_of_ne_zero _ D hg (zero_one_ne_zero ℚ)]
  exact weighted_atlas_transform.localized_indicator_weight_sub_eq D _ (zero_one_ne_zero ℚ) u

end Ari_102.number_field_zeta_condition
