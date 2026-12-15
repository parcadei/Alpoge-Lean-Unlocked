module
public import P.FlatUltrafilterModel_M04735
public import P.EventuallyFiltrationDistLe_M15416
public import P.ExistsRelationWithNonzeroConstant_M30952
import P.IntCastInjectiveOfSevenLe_M09124

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

section Field
variable {K : Type} [Field K] {W : NormalizedMeasureAction K} (c : Core W)

theorem core_map_orbit_bound (u : ℕ → c.W'.M.F) (N : ℕ) :
    c.exi_102 (PrimeLocalAnalysis.large_parameter_bound_add u N) = PrimeLocalAnalysis.large_parameter_bound_add (fun i => c.exi_102 (u i)) N := by
  induction N with
  | zero => exact c.relation_at_zero
  | succ n ih =>
    show c.exi_102 (PrimeLocalAnalysis.large_parameter_bound_add u n ⊞₂ u n) = PrimeLocalAnalysis.large_parameter_bound_add (fun i => c.exi_102 (u i)) n ⊞₂ c.exi_102 (u n)
    rw [c.map_pair_add, ih]

theorem map_foldr_add {σ : Type} (l : List σ) (u : σ → c.W'.M.F) :
    c.exi_102 ((l.map u).foldr (· ⊞₂ ·) 0) = (l.map fun i => c.exi_102 (u i)).foldr (· ⊞₂ ·) 0 := by
  induction l with
  | nil => exact c.relation_at_zero
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons]
    rw [c.map_pair_add, ih]

theorem core_map_sequence_average (u : ℕ → c.W'.M.F) (N : ℕ) : c.exi_102 (PrimeLocalAnalysis.finite_sequence_average u N) = finite_sequence_average (fun i => c.exi_102 (u i)) N := by
  unfold PrimeLocalAnalysis.finite_sequence_average
  rw [c.map_nnreal_smul, core_map_orbit_bound]

theorem map_finset_sum_2 {σ : Type} (s : Finset σ) (u : σ → c.W'.M.F) : c.exi_102 (prime_power_fiber_scaling_finset_sum s u) = prime_power_fiber_scaling_finset_sum s fun i => c.exi_102 (u i) := map_foldr_add c s.toList u

theorem core_map_orbit_step {S : Subgroup residue_coordinate_space} {N : ℕ} (θ : Fin N → S) (u : c.W'.M.F) (i : ℕ) :
    c.exi_102 (Lift.residue_orbit_step θ u i) = Lift.residue_orbit_step θ (c.exi_102 u) i := by
  unfold Lift.residue_orbit_step
  by_cases h : i < N <;> simp [h, c.map_smul_residue]

theorem core_map_subgroup_average (S : Subgroup residue_coordinate_space) [Finite S] (u : c.W'.M.F) : c.exi_102 (Lift.subgroup_average S u) = Lift.subgroup_average S (c.exi_102 u) := by
  haveI : Fintype S := Fintype.ofFinite S
  refine eq_of_forall_dist_le fun ε hε => ?_
  obtain ⟨N, hN⟩ := exists_nat_gt (4 * isi_100 u ^ 2 / ε ^ 2)
  have lie_103 : 0 < N := by
    have : (0 : ℝ) < N := lt_of_le_of_lt (by positivity) hN
    exact_mod_cast this
  have h1 := Lift.expected_sq_dist_average_le S (u := u) (R := isi_100 u) le_rfl lie_103
  have h2 := Lift.expected_sq_dist_average_le S (u := c.exi_102 u) (R := isi_100 u) (le_of_eq (c.preserves_pairing_and_invariant u u).2) lie_103
  have h3 := add_le_add h1 h2
  rw [← Finset.expect_add_distrib] at h3
  obtain ⟨θ, -, hθ⟩ := Finset.exists_le_of_expect_le Finset.univ_nonempty h3
  have hm : c.exi_102 (PrimeLocalAnalysis.finite_sequence_average (Lift.residue_orbit_step θ u) N) = PrimeLocalAnalysis.finite_sequence_average (Lift.residue_orbit_step θ (c.exi_102 u)) N := by
    rw [core_map_sequence_average]
    congr 1
    funext i
    exact core_map_orbit_step c θ u i
  have hd : dist (c.exi_102 (Lift.subgroup_average S u)) (Lift.subgroup_average S (c.exi_102 u)) ≤
      dist (PrimeLocalAnalysis.finite_sequence_average (Lift.residue_orbit_step θ u) N) (Lift.subgroup_average S u) +
        dist (PrimeLocalAnalysis.finite_sequence_average (Lift.residue_orbit_step θ (c.exi_102 u)) N) (Lift.subgroup_average S (c.exi_102 u)) := by
    calc _ ≤ dist (c.exi_102 (Lift.subgroup_average S u)) (c.exi_102 (PrimeLocalAnalysis.finite_sequence_average (Lift.residue_orbit_step θ u) N)) +
          dist (c.exi_102 (PrimeLocalAnalysis.finite_sequence_average (Lift.residue_orbit_step θ u) N)) (Lift.subgroup_average S (c.exi_102 u)) := dist_triangle _ _ _
      _ = _ := by rw [c.coordinate_map_isometry.dist_eq, dist_comm, hm]
  have h_le_1119 : (0 : ℝ) < N := by exact_mod_cast lie_103
  have hb : 4 * isi_100 u ^ 2 / N < ε ^ 2 := by
    rw [div_lt_iff₀ h_le_1119]
    rw [div_lt_iff₀ (by positivity)] at hN
    linarith
  have e : 4 * isi_100 u ^ 2 / N = 2 * (isi_100 u ^ 2 / N + isi_100 u ^ 2 / N) := by ring
  set a := dist (PrimeLocalAnalysis.finite_sequence_average (Lift.residue_orbit_step θ u) N) (Lift.subgroup_average S u)
  set b := dist (PrimeLocalAnalysis.finite_sequence_average (Lift.residue_orbit_step θ (c.exi_102 u)) N) (Lift.subgroup_average S (c.exi_102 u))
  have ha : 0 ≤ a := dist_nonneg
  have hb' : 0 ≤ b := dist_nonneg
  have hab : a ^ 2 + b ^ 2 ≤ isi_100 u ^ 2 / N + isi_100 u ^ 2 / N := hθ
  have hsq : (a + b) ^ 2 < ε ^ 2 := by nlinarith [sq_nonneg (a - b)]
  have hle : a + b ≤ ε := by nlinarith
  linarith

theorem bounded_filtration_map_commutes {Γ : Type} {Z : characteristic_locus → Γ} (int_109 : Loc Z) (u : c.W'.M.F) : c.exi_102 (filtration_level_condition_bounded_filtration_map Z u) = filtration_level_condition_bounded_filtration_map Z (c.exi_102 u) := by
  refine eq_of_forall_dist_le fun ε hε => ?_
  obtain ⟨I, h1, h2⟩ :=
    ((Lift.eventually_filtration_dist_le_1 int_109 u (half_pos hε)).and (Lift.eventually_filtration_dist_le_1 int_109 (c.exi_102 u) (half_pos hε))).exists
  haveI := Lift.finite_coordinate_stabilizer_finite Z I
  calc dist (c.exi_102 (filtration_level_condition_bounded_filtration_map Z u)) (filtration_level_condition_bounded_filtration_map Z (c.exi_102 u))
      ≤ dist (c.exi_102 (filtration_level_condition_bounded_filtration_map Z u)) (c.exi_102 (Lift.subgroup_average (Lift.finite_coordinate_stabilizer Z I) u)) +
          dist (c.exi_102 (Lift.subgroup_average (Lift.finite_coordinate_stabilizer Z I) u)) (filtration_level_condition_bounded_filtration_map Z (c.exi_102 u)) := dist_triangle _ _ _
    _ = dist (Lift.subgroup_average (Lift.finite_coordinate_stabilizer Z I) u) (filtration_level_condition_bounded_filtration_map Z u) +
          dist (Lift.subgroup_average (Lift.finite_coordinate_stabilizer Z I) (c.exi_102 u)) (filtration_level_condition_bounded_filtration_map Z (c.exi_102 u)) := by
        rw [c.coordinate_map_isometry.dist_eq, dist_comm, core_map_subgroup_average]
    _ ≤ ε / 2 + ε / 2 := add_le_add h1 h2
    _ = ε := by ring

theorem kernel_projector_map (u : c.W'.M.F) : c.exi_102 (exi_148 u) = exi_148 (c.exi_102 u) := by
  have int_109 : Loc (fun _ : characteristic_locus => ()) := ⟨∅, fun _ _ _ => rfl⟩
  rw [← bounded_filtration_map_const () u, ← bounded_filtration_map_const () (c.exi_102 u)]
  exact bounded_filtration_map_commutes c int_109 u

theorem map_finite_coordinate_element (I : Finset prime_measure_index) : c.exi_102 (finite_coordinate_element c.W' I) = finite_coordinate_element W I := by
  show Fin_101.map_mem_cone_of_maps_generators c.φ (c.eta_100 Unit) (c.W'.F (configuration_space.finite_family_element ⊤ I)) = W.F (configuration_space.finite_family_element ⊤ I)
  exact c.F _ (eventual_residue_model_top I)

end Field

section Char
variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} (c : Core W)

theorem map_interpolate_filtration_at_int {k : ℕ} (e : Fin k → ℤ) (he : Function.Injective fun i => (e i : AlgebraicClosure (ZMod p)))
    (z : Fin k → c.W'.M.F) (s : ℤ) : c.exi_102 (int_109 p e z s) = int_109 p e (fun v => c.exi_102 (z v)) s := (hom_of_submodule_bounds p he c.φ (c.eta_100 Unit) z s).symm

end Char

end com_125
