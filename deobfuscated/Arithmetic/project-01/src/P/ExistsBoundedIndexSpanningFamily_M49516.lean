module
public import P.HomogeneousMonomialCircuit_M94873
public import P.EventuallyNormSubFderivLeSecondVariabl_M36795

@[expose] public section
noncomputable section
namespace Ari_102.Pri_101.PrimeResidues
open MetricCone PrimeLocalAnalysis
variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {n : ℕ} {x y z : ReductionCompatible W n}

private def exi_200 (x y z : ReductionCompatible W n) (A D Z : characteristic_locus → ZMod (p ^ n)) : W.M.F := x A ⊞₂ (y D ⊞₂ z Z)

section Triple
variable (hx : EquivariantFiltrationAssignment x) (hy : EquivariantFiltrationAssignment y) (hz : Eqv z) {A D Z : characteristic_locus → ZMod (p ^ n)} (h : FiniteWeights_9.IndependentTriple A D Z) (int_109 : siegel_uniformization_1 Z)
include hx hy hz h int_109

private theorem triple_family_eq_add : exi_200 x y z A D Z = (x A ⊞₂ y D) ⊞₂ z Z :=
  (indep_dist_and_assoc h.indA (hx.preserved_under_nonneg_shift A h.siegel_uniformization) (hx.eqv.exists_base_coordinates_of_galois_stable_line h.siegel_uniformization) ((hy.eqv.exists_base_coordinates_of_galois_stable_line h.siegel_uniformization_data).mono (FiniteWeights_9.observable_relation_prime_power_zero_one D Z))
    ((hz.exists_base_coordinates_of_galois_stable_line int_109).mono (FiniteWeights_9.coordinate_pair_relation D Z))).2

private theorem spanning_family_decomposition : exi_200 x y z A D Z = y D ⊞₂ (x A ⊞₂ z Z) := by
  rw [triple_family_eq_add hx hy hz h int_109, binary_sum_comm (x A)]
  exact (indep_dist_and_assoc h.indep_pair (hy.preserved_under_nonneg_shift D h.siegel_uniformization_data) (hy.eqv.exists_base_coordinates_of_galois_stable_line h.siegel_uniformization_data)
    ((hx.eqv.exists_base_coordinates_of_galois_stable_line h.siegel_uniformization).mono (FiniteWeights_9.observable_relation_prime_power_zero_one A Z)) ((hz.exists_base_coordinates_of_galois_stable_line int_109).mono (FiniteWeights_9.coordinate_pair_relation A Z))).2.symm

private theorem spanning_family_first_shear {κ : ZMod (p ^ n)} (s : PrimeResidueMeasures.HomogeneousMonomialCircuit κ x y) :
    exi_200 x y z (fun ω => A ω + κ * D ω) D Z = exi_200 x y z A D Z := by
  rw [triple_family_eq_add hx hy hz h int_109, triple_family_eq_add hx hy hz (h.left fun c => κ * c.1) int_109, s A D h.eventually_norm_sub_fderiv_le_second_variable]

omit [W.IsDense] hx hy hz in
private theorem spanning_family_second_shear {κ : ZMod (p ^ n)} (s : PrimeResidueMeasures.HomogeneousMonomialCircuit κ y z) (A' : characteristic_locus → ZMod (p ^ n)) :
    exi_200 x y z A' (fun ω => D ω + κ * Z ω) Z = exi_200 x y z A' D Z := by
  rw [exi_200, exi_200, s D Z (uniform_pair_iff.2 ⟨h.siegel_uniformization_data, int_109, h.coordinate_derivation_criterion⟩)]

private theorem spanning_family_add_mul_invariant {κ κ' : ZMod (p ^ n)} (s : PrimeResidueMeasures.HomogeneousMonomialCircuit κ x y) (s' : PrimeResidueMeasures.HomogeneousMonomialCircuit κ' y z) :
    exi_200 x y z (fun ω => A ω + κ * κ' * Z ω) D Z = exi_200 x y z A D Z := by
  have back := h.left fun c => κ * -1 * c.1
  have e : (fun ω => A ω + κ * κ' * Z ω) = fun ω => (A ω + κ * -1 * D ω) + κ * (D ω + κ' * Z ω) :=
    funext fun ω => by ring
  have free : FiniteWeights_9.IndependentTriple (fun ω => A ω + κ * -1 * D ω) (fun ω => D ω + κ' * Z ω) Z := back.right fun c => κ' * c
  rw [← spanning_family_second_shear h int_109 s', e, spanning_family_first_shear hx hy hz free int_109 s, spanning_family_second_shear h int_109 s',
    spanning_family_first_shear hx hy hz h int_109 (s.mul (-1))]
end Triple

theorem homogeneous_monomial_circuit_trans (hx : EquivariantFiltrationAssignment x) (hy : EquivariantFiltrationAssignment y) (hz : Eqv z) {κ κ' : ZMod (p ^ n)} (s : PrimeResidueMeasures.HomogeneousMonomialCircuit κ x y)
    (s' : PrimeResidueMeasures.HomogeneousMonomialCircuit κ' y z) : PrimeResidueMeasures.HomogeneousMonomialCircuit (κ * κ') x z := fun A Z h_le_1240 => by
  obtain ⟨hA, int_109, ind⟩ := uniform_pair_iff.1 h_le_1240
  obtain ⟨D, h⟩ := FiniteWeights_9.homogeneous_tangent_relation hA ind
  have h' := h.left fun c => κ * κ' * c.2
  have comm := spanning_family_add_mul_invariant hx hy hz h int_109 s s'
  rw [spanning_family_decomposition hx hy hz h int_109, spanning_family_decomposition hx hy hz h' int_109] at comm
  have cone := (box_cone_and_is_closed_of_bounded_parameters (X := W.M.F) (exi_114 A Z)).1
  have h_loc_23122 := (hz.exists_base_coordinates_of_galois_stable_line int_109).mono (FiniteWeights_9.coordinate_pair_relation A Z)
  have cancel := (indep_dist_and_assoc h.indep_pair (hy.preserved_under_nonneg_shift D h.siegel_uniformization_data) (hy.eqv.exists_base_coordinates_of_galois_stable_line h.siegel_uniformization_data)
    (cone.box _ ((hx.eqv.exists_base_coordinates_of_galois_stable_line h'.siegel_uniformization).mono (FiniteWeights_9.observable_relation_comp_1 (fun c => c.1 + κ * κ' * c.2) (exi_114 A Z))) _ h_loc_23122)
    (cone.box _ ((hx.eqv.exists_base_coordinates_of_galois_stable_line hA).mono (FiniteWeights_9.observable_relation_prime_power_zero_one A Z)) _ h_loc_23122)).1
  rw [comm, dist_self] at cancel
  exact dist_eq_zero.1 cancel.symm

end Ari_102.Pri_101.PrimeResidues
