module

public import P.ExistsRelationWithNonzeroConstant_M12603
import P.PrimePowPos_M23016

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
open MetricCone

section smooth_action_condition_1
variable {K : Type} [Field K] [Infinite K] {M : Fin_101.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
  {k : ℕ} {c : Fin k → ℤ}

open Classical in
private def filtration_data_of_injective_cast (K : Type) [Field K] (c : Fin k → ℤ) : Finset (OnePoint K) :=
  Finset.univ.image fun i => ((c i : K) : OnePoint K)
open Classical in
private def filtration_pair_component (c : Fin k → ℤ) (z : Fin k → M.F) (v : OnePoint K) : M.F :=
  if h : ∃ i, ((c i : K) : OnePoint K) = v then z h.choose else 0
private theorem projective_modification_apply (z : Fin k → M.F) (s : ℤ) :
    int_109 p c z s = finite_point_modification p (filtration_data_of_injective_cast K c) (filtration_pair_component c z) ((s : K) : OnePoint K) := rfl
omit [Infinite K] in
private theorem mem_moved_set_iff_1 {v : OnePoint K} : v ∈ filtration_data_of_injective_cast K c ↔ ∃ i, ((c i : K) : OnePoint K) = v := by simp [filtration_data_of_injective_cast]

variable (hc : Function.Injective fun i => (c i : K))
include hc
omit [Infinite K] in
private theorem filtration_component_at_node (z : Fin k → M.F) (i : Fin k) : filtration_pair_component c z ((c i : K) : OnePoint K) = z i := by
  have h : ∃ i', ((c i' : K) : OnePoint K) = ((c i : K) : OnePoint K) := ⟨i, rfl⟩
  rw [filtration_pair_component, dite_eq_left h, hc (OnePoint.coe_injective h.choose_spec)]
omit [Infinite K] in
private theorem interpolation_sum_eq_coeff {A : Type} [AddCommMonoid A] (f : OnePoint K → A) :
    ∑ v ∈ filtration_data_of_injective_cast K c, f v = ∑ i, f ((c i : K) : OnePoint K) := by
  classical
  exact Finset.sum_image fun _ _ _ _ e => hc (OnePoint.coe_injective e)
private theorem finite_modification_apply {z : Fin k → M.F} {w : OnePoint K → M.F} (h : ∀ i, w ((c i : K) : OnePoint K) = z i)
    (s : ℤ) : int_109 p c z s = finite_point_modification p (filtration_data_of_injective_cast K c) w ((s : K) : OnePoint K) := by
  refine finite_point_modification_congr p _ _ _ _ fun v wed_100 => ?_
  obtain ⟨i, rfl⟩ := mem_moved_set_iff_1.1 wed_100
  exact (filtration_component_at_node hc z i).trans (h i).symm

theorem dist_interpolate_int_le_sum (z z' : Fin k → M.F) (s : ℤ) : dist (int_109 p c z s) (int_109 p c z' s) ≤ ∑ v, dist (z v) (z' v) := by
  refine (dist_finite_modification_le p (filtration_data_of_injective_cast K c) (filtration_pair_component c z) (filtration_pair_component c z') _).trans_eq ?_
  simp only [interpolation_sum_eq_coeff hc, filtration_component_at_node hc]
theorem filtration_bound_le_sum (z : Fin k → M.F) (s : ℤ) : isi_100 (int_109 p c z s) ≤ ∑ v, isi_100 (z v) := by
  refine (finite_modification_le_sum p (filtration_data_of_injective_cast K c) (filtration_pair_component c z) _).trans_eq ?_
  simp only [interpolation_sum_eq_coeff hc, filtration_component_at_node hc]
theorem hom_of_submodule_bounds {N : Fin_101.{0} K} (φ : M.toint_102.Hom N.toint_102)
    (hφ : ∀ S : M.Sub Unit, Fin_101.eta_100 (M := N) (φ.app Unit S) = Fin_101.eta_100 S) (z : Fin k → M.F) (s : ℤ) :
    int_109 p c (fun v => Fin_101.map_mem_cone_of_maps_generators φ hφ (z v)) s = Fin_101.map_mem_cone_of_maps_generators φ hφ (int_109 p c z s) := by
  rw [finite_modification_apply p hc (w := fun v => Fin_101.map_mem_cone_of_maps_generators φ hφ (filtration_pair_component c z v)) fun i => by rw [filtration_component_at_node hc]]
  exact measure_hom_of_singleton_bounds p _ _ _ φ hφ
theorem diagonal_fiber_identity (hM : M.paired_integrals_eq_diagonal = 1) (D : weighted_atlas_transform.Data_1 M k) (hg : ∀ v, D.g v = weighted_atlas_transform.projective_point_matrix ((c v : K) : OnePoint K)) (s : ℤ) :
    int_109 p c D.z s = (D.h hM).exi_113 ((s : K), 1) :=
  finite_point_modification_eq_data p (filtration_data_of_injective_cast K c) (filtration_pair_component c D.z) _ D (fun i => ((c i : K) : OnePoint K)) (fun _ => mem_moved_set_iff_1)
    (fun v => by simp [weighted_atlas_transform.Data_1.polynomial_expression_bound_map_of_monomials, hg, weighted_atlas_transform.projective_point_matrix, weighted_atlas_transform.field_range_le_of_ratios_generate]) fun v => (filtration_component_at_node hc _ v).symm
theorem interpolate_filtration_add_smul {a a' : M.F} (h : Mri_100.compatible_ring_filtrations a a') {y : Fin k → M.F} (hy : ∀ v, Mri_100.weighted_witt_matrix_condition a a' (y v)) (α : ℝ≥0)
    (s : ℤ) : int_109 p c (fun v => y v ⊞₂ α • a) s = int_109 p c y s ⊞₂ ((k : ℝ≥0) * α) • a := by
  rw [finite_modification_apply p hc (w := fun v => filtration_pair_component c y v ⊞₂ α • a) fun i => by rw [filtration_component_at_node hc],
    finite_modification_add_smul p _ _ _ h (fun v wed_100 => ?_) fun _ => α, interpolation_sum_eq_coeff hc, projective_modification_apply]
  · simp
  · obtain ⟨i, rfl⟩ := mem_moved_set_iff_1.1 wed_100
    rw [filtration_component_at_node hc]
    exact hy i
end smooth_action_condition_1

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} {Γ Δ : Type}
theorem interpolation_action_invariant {k : ℕ} {c : Fin k → ℤ} (hc : Function.Injective fun i => (c i : AlgebraicClosure (ZMod p)))
    (g : residue_coordinate_space) (z : Fin k → W.M.F) (s : ℤ) : g • int_109 p c z s = int_109 p c (fun v => g • z v) s :=
  (hom_of_submodule_bounds p hc (W.act.hom g) (W.ratio_multiplier_eq g Unit) z s).symm
theorem bounded_interpolate_at_int {k : ℕ} {c : Fin k → ℤ} (hc : Function.Injective fun i => (c i : AlgebraicClosure (ZMod p)))
    {Z : characteristic_locus → Γ} {z : Fin k → W.M.F} (hz : ∀ v, bou_100 Z (z v)) (s : ℤ) : bou_100 Z (int_109 p c z s) := fun g hg => by
  rw [interpolation_action_invariant hc]
  exact congrArg (int_109 p c · s) (funext fun v => hz v g hg)
theorem int_cast_injective_of_seven_le (hp : 7 ≤ p) : Function.Injective fun i => ((polynomial_bound_by_sixth_power i : ℤ) : AlgebraicClosure (ZMod p)) := by
  intro i i' h
  have lt : ∀ i, polynomial_bound_by_sixth_power i ∈ Set.Iio p := fun i => by
    have : polynomial_bound_by_sixth_power i ≤ 3 := by revert i; decide
    exact Set.mem_Iio.2 (by omega)
  have inj : Function.Injective polynomial_bound_by_sixth_power := by decide
  simp only [Int.cast_natCast] at h
  exact inj (CharP.natCast_injOn_Iio (AlgebraicClosure (ZMod p)) p (lt i) (lt i') h)
variable [W.IsDense]
theorem independent_parameter_bound_1 [Fintype Γ] {k : ℕ} {c : Fin k → ℤ}
    (hc : Function.Injective fun i => (c i : AlgebraicClosure (ZMod p))) {E : characteristic_locus → Γ} {Z : characteristic_locus → Δ} (hE : siegel_uniformization_1 E)
    (hi : Indep E Z) {y : Fin k → W.M.F} (hy : ∀ v, bou_100 Z (y v)) (α : ℝ≥0) (s : ℤ) :
    int_109 p c (fun v => α • witt_lift_matrix_condition W E ⊞₂ y v) s = ((k : ℝ≥0) * α) • witt_lift_matrix_condition W E ⊞₂ int_109 p c y s := by
  obtain ⟨B, hB, hZ'⟩ := hE.periodic_relation_of_coefficients hi
  simp only [← hB.top, binary_sum_comm (_ • B.top W)]
  exact interpolate_filtration_add_smul p hc B.adj_100 (fun v => FilteredNilpotentGenerators.local_affine_relation ((hy v).exists_common_exceptional_integer hZ')) α s

end Ari_102.PrimeLocalAnalysis
