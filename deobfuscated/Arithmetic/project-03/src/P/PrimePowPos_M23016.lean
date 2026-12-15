module

public import P.FinitePointModificationCongr_M12300
public import P.Measure_Poly_M35400
import P.TendstoConeAdd_M16614

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
open MetricCone Had_100 weighted_atlas_transform PrimeWeights_4
variable {K : Type} [Field K] [Infinite K] {M : Fin_101.{0} K}
variable (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
variable (N : Finset (OnePoint K)) (z z' : OnePoint K → BoundedLieFiltration M) (s : OnePoint K)
theorem finite_modification_integrality {M' : Fin_101.{0} K} (d : Fin_101.MeasurePreservingSubmoduleMap M M') (s') :
    isi_100 (finite_point_modification p N z s) ≤ isi_100 (finite_point_modification p N (fun v => d.adjoint_sub_eq_smul_imaginary_unit (z v)) s') := by
  have smul : ∀ (c : ℝ≥0) x, d.adjoint_sub_eq_smul_imaginary_unit (c • x) = c • d.adjoint_sub_eq_smul_imaginary_unit x := Mri_100.filtration_map_smul_1 _ _ _
  have cont : Continuous d.adjoint_sub_eq_smul_imaginary_unit := (Mri_100.lipschitz_with_one_pullback _ (d.rank_transport_eq Unit) (d.top_valuation_decomposition Unit)).continuous
  have lim := tendsto_finite_point_modification p N (fun v _ => (cont.tendsto _).comp (scaled_pair_sum_tendsto p (z v))) s'
  refine le_of_tendsto_of_tendsto' ((scaled_pair_sum_converges p N z s).dist tendsto_const_nhds)
    (lim.dist tendsto_const_nhds) fun f => ?_
  obtain ⟨D, hD⟩ := exists_prime_power_fiber_scaling p N f z
  obtain ⟨D', hD'⟩ := exists_prime_power_fiber_scaling_1 p N f (y := fun v => d.adjoint_sub_eq_smul_imaginary_unit (scaled_pair_sum p f (z v))) fun v _ =>
    ⟨_, smul _ _ ▸ adjoint_preserves_filtration d (scaled_pair_sum_filtration_bound p f (z v))⟩
  have level := integral_weight_le d D D' (hD'.g.trans hD.g.symm) (fun v => by rw [hD'.z, hD.z, smul]) _ _
    (one_point_factor_ne_zero (coordinate_derivative_of_simple_root p f s)) (one_point_factor_ne_zero (coordinate_derivative_of_simple_root p f s'))
  rw [hD.fib, hD'.fib, gauss_valuation_smul, gauss_valuation_smul] at level
  exact le_of_mul_le_mul_left level (NNReal.coe_pos.2 (irreducible_map_pow_ne_zero p f).bot_lt)
theorem weighted_condition_finite_modification {n n' : BoundedLieFiltration M} (hn : Mri_100.compatible_ring_filtrations n n') (hk : ∀ v ∈ N, Mri_100.weighted_witt_matrix_condition n n' (z v)) :
    Mri_100.weighted_witt_matrix_condition n n' (finite_point_modification p N z s) :=
  have local_derivation_defect_le := hn.compatible_pair_lattice_closure
  filtration_steps_closed p N (𝒟 := {S | Mri_100.filtration_pair_compatible_1 n n' S}) local_derivation_defect_le.2.1 local_derivation_defect_le.1 local_derivation_defect_le.2.2.2.2 (weighted_pair_property n n' hn) hk s
private theorem finite_sum_scaled_translation {n n' : BoundedLieFiltration M} (hn : Mri_100.compatible_ring_filtrations n n') (hk : ∀ v ∈ N, Mri_100.weighted_witt_matrix_condition n n' (z v)) (f : ℕ)
    (m : OnePoint K → ℕ) :
    finite_point_modification p N (fun v => scaled_pair_sum p f (z v) ⊞₂ (m v / p ^ f : ℝ≥0) • scaled_pair_sum p f n) s =
      finite_point_modification p N (fun v => scaled_pair_sum p f (z v)) s ⊞₂ (∑ v ∈ N, m v / p ^ f : ℝ≥0) • scaled_pair_sum p f n := by
  obtain ⟨c, -, hc, the_104⟩ := exists_cell_measure_of_steps hn (inv_ne_zero (irreducible_map_pow_ne_zero p f)) 0 (p ^ f * f)
  rw [inv_inv, Mri_100.scalar_action_zero, ← scaled_pair_sum_reindex_1] at hc
  have local_derivation_defect_le := hn.compatible_pair_lattice_closure
  have mult : ∀ t : ℝ≥0, (p : ℝ≥0) ^ (f + f) • (t / p ^ f) • scaled_pair_sum p f n = t • c.z := fun t => by
    rw [hc, smul_smul, smul_smul, pow_add, mul_assoc, mul_div_cancel₀ _ (irreducible_map_pow_ne_zero p f), mul_comm]
  have int : ∀ v, is_bounded_integral_filtration ((p : ℝ≥0) ^ (f + f) • scaled_pair_sum p f (z v)) (p ^ f * (p ^ f * f)) := fun v => by
    simpa only [pow_add, mul_smul, Nat.cast_pow] using (scaled_pair_sum_filtration_bound p f (z v)).smul (p ^ f)
  obtain ⟨D, hD⟩ := exists_prime_power_fiber_scaling_1 p N (f + f) (y := fun v => scaled_pair_sum p f (z v)) fun v _ => ⟨_, int v⟩
  obtain ⟨D', hD'⟩ := exists_prime_power_fiber_scaling_1 p N (f + f)
    (y := fun v => scaled_pair_sum p f (z v) ⊞₂ (m v / p ^ f : ℝ≥0) • scaled_pair_sum p f n) fun v _ =>
      ⟨_, by rw [smul_metric_cone_box, mult]; exact (int v).box (c.int.smul _)⟩
  have filtration_pair_component : ∀ v, Mri_100.weighted_witt_matrix_condition c.z c.z' (D.z v) := fun v a => by
    rw [hD.z, Mri_100.smul_step_bounds (irreducible_map_pow_ne_zero p _)]
    exact the_104 _ (scaled_pair_sum_step_mem p (𝒟 := {S | Mri_100.filtration_pair_compatible_1 n n' S}) local_derivation_defect_le.2.1 local_derivation_defect_le.1 (hk _ (derivation_mem_of_generators N v)) f _)
  have level := finite_fiber_data_eq c D D' (hD'.g.trans hD.g.symm) filtration_pair_component (fun v => m (prime_ideal_extension_step N v))
    (fun v => by rw [hD'.z, hD.z, smul_metric_cone_box, mult]) _ (one_point_factor_ne_zero (coordinate_derivative_of_simple_root p (f + f) s))
  rw [hD.fib, hD'.fib, sum_prime_index N m, ← mult, ← smul_metric_cone_box, Nat.cast_sum, Finset.sum_div] at level
  exact int_smul_matrix_cancel (irreducible_map_pow_ne_zero p _) level
theorem finite_modification_add_smul {n n' : BoundedLieFiltration M} (hn : Mri_100.compatible_ring_filtrations n n') (hk : ∀ v ∈ N, Mri_100.weighted_witt_matrix_condition n n' (z v)) (a : OnePoint K → ℝ≥0) :
    finite_point_modification p N (fun v => z v ⊞₂ a v • n) s = finite_point_modification p N z s ⊞₂ (∑ v ∈ N, a v) • n := by
  have left := tendsto_finite_point_modification p N
    (fun v _ => tendsto_cone_add (scaled_pair_sum_tendsto p (z v)) (tendsto_smul (tendsto_floor_div_prime_pow p (a v)) (scaled_pair_sum_tendsto p n))) s
  have right := tendsto_cone_add (scaled_pair_sum_converges p N z s)
    (tendsto_smul (tendsto_finsetSum N fun v _ => tendsto_floor_div_prime_pow p (a v)) (scaled_pair_sum_tendsto p n))
  exact tendsto_nhds_unique left (right.congr fun f => (finite_sum_scaled_translation p N z s hn hk f _).symm)
theorem finite_sum_add_of_compatible {𝒰 𝒰' : Set (PeriodPairCorrespondence M)} (h : Indep 𝒰 𝒰') (hz : ∀ v ∈ N, ∀ a, int_102.GeneratedSublattice 𝒰 Unit ((z v).step a))
    (hz' : ∀ v ∈ N, ∀ a, int_102.GeneratedSublattice 𝒰' Unit ((z' v).step a)) :
    finite_point_modification p N (fun v => z v ⊞₂ z' v) s = finite_point_modification p N z s ⊞₂ finite_point_modification p N z' s := by
  refine tendsto_nhds_unique
    (tendsto_finite_point_modification p N (fun v _ => tendsto_cone_add (scaled_pair_sum_tendsto p (z v)) (scaled_pair_sum_tendsto p (z' v))) s)
    ((tendsto_cone_add (scaled_pair_sum_converges p N z s) (scaled_pair_sum_converges p N z' s)).congr fun f => ?_)
  obtain ⟨E, hE⟩ := exists_prime_power_fiber_scaling p N f z
  obtain ⟨E', hle_121⟩ := exists_prime_power_fiber_scaling p N f z'
  obtain ⟨E'', h_loc_129⟩ := exists_prime_power_fiber_scaling_1 p N f (y := fun v => scaled_pair_sum p f (z v) ⊞₂ scaled_pair_sum p f (z' v)) fun v _ =>
    ⟨_, by rw [smul_metric_cone_box]; exact (scaled_pair_sum_filtration_bound p f _).box (scaled_pair_sum_filtration_bound p f _)⟩
  have differential_membership_iff : ∀ {𝒱 : Set (PeriodPairCorrespondence M)} {y : BoundedLieFiltration M}, (∀ a, int_102.GeneratedSublattice 𝒱 Unit (y.step a)) →
      ∀ a, int_102.GeneratedSublattice 𝒱 Unit (((p : ℝ≥0) ^ f • scaled_pair_sum p f y).step a) := fun hy a => by
    rw [Mri_100.smul_step_bounds (irreducible_map_pow_ne_zero p _)]
    exact scaled_pair_sum_step_mem p (𝒟 := {A | int_102.GeneratedSublattice _ Unit A}) (int_102.GeneratedSublattice.top _) (.bot _) hy f _
  have level := weighted_atlas_transform.add h E E' E'' (fun v => hE.z v ▸ differential_membership_iff (hz _ (derivation_mem_of_generators N v)))
    (fun v => hle_121.z v ▸ differential_membership_iff (hz' _ (derivation_mem_of_generators N v))) ⟨hle_121.g.trans hE.g.symm, h_loc_129.g.trans hE.g.symm⟩
    (fun v => by rw [h_loc_129.z, hE.z, hle_121.z, smul_metric_cone_box]) _ (one_point_factor_ne_zero (coordinate_derivative_of_simple_root p f s))
  rw [hE.fib, hle_121.fib, h_loc_129.fib, ← smul_metric_cone_box] at level
  exact (int_smul_matrix_cancel (irreducible_map_pow_ne_zero p _) level).symm
end Ari_102.PrimeLocalAnalysis
