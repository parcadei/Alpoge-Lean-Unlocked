module
public import P.HomogeneousMonomialCircuit_M18918
public import P.EventuallyNormSubFderivLeSecondVariabl_M36795

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section
noncomputable section
namespace Ari_102.CompatibleLevelOperators.Ari_102.Pri_101.PrimeResidues
open _root_.Ari_102
open MetricCone PrimeLocalAnalysis
variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {n : ℕ} {x y z : ReductionCompatible W n}

private def exi_200 (x y z : ReductionCompatible W n) (A D Z : characteristic_locus → ZMod (p ^ n)) : W.M.F := x A ⊞₂ (y D ⊞₂ z Z)

section Triple
variable (hx : EquivariantFiltrationAssignment x) (hy : EquivariantFiltrationAssignment y) (hz : Eqv z) {A D Z : characteristic_locus → ZMod (p ^ n)}
  (h : FiniteWeights_9.IndependentTriple A D Z) (int_109 : siegel_uniformization_1 Z)
include hx hy hz h int_109

private theorem triple_family_eq_add : exi_200 x y z A D Z = (x A ⊞₂ y D) ⊞₂ z Z :=
  (indep_dist_and_assoc h.indA (hx.preserved_under_nonneg_shift A h.siegel_uniformization) (hx.eqv.exists_base_coordinates_of_galois_stable_line h.siegel_uniformization)
    ((hy.eqv.exists_base_coordinates_of_galois_stable_line h.siegel_uniformization_data).mono (FiniteWeights_9.observable_relation_prime_power_zero_one D Z))
    ((hz.exists_base_coordinates_of_galois_stable_line int_109).mono (FiniteWeights_9.coordinate_pair_relation D Z))).2

private theorem spanning_family_decomposition : exi_200 x y z A D Z = y D ⊞₂ (x A ⊞₂ z Z) := by
  rw [triple_family_eq_add hx hy hz h int_109, binary_sum_comm (x A)]
  exact (indep_dist_and_assoc h.indep_pair (hy.preserved_under_nonneg_shift D h.siegel_uniformization_data) (hy.eqv.exists_base_coordinates_of_galois_stable_line h.siegel_uniformization_data)
    ((hx.eqv.exists_base_coordinates_of_galois_stable_line h.siegel_uniformization).mono (FiniteWeights_9.observable_relation_prime_power_zero_one A Z))
    ((hz.exists_base_coordinates_of_galois_stable_line int_109).mono (FiniteWeights_9.coordinate_pair_relation A Z))).2.symm

private theorem spanning_family_first_shear {κ : ZMod (p ^ n)} (s : PrimeResidueMeasures.HomogeneousMonomialCircuit κ x y) :
    exi_200 x y z (fun ω => A ω + κ * D ω) D Z = exi_200 x y z A D Z := by
  rw [triple_family_eq_add hx hy hz (h.left fun q => κ * q.1) int_109, triple_family_eq_add hx hy hz h int_109, s A D h.eventually_norm_sub_fderiv_le_second_variable]

omit [W.IsDense] hx hy hz in
private theorem spanning_family_second_shear {κ : ZMod (p ^ n)} (s : PrimeResidueMeasures.HomogeneousMonomialCircuit κ y z)
    (A' : characteristic_locus → ZMod (p ^ n)) :
    exi_200 x y z A' (fun ω => D ω + κ * Z ω) Z = exi_200 x y z A' D Z := by
  rw [exi_200, exi_200, s D Z (uniform_pair_iff.2 ⟨h.siegel_uniformization_data, int_109, h.coordinate_derivation_criterion⟩)]

private theorem spanning_family_add_mul_invariant {κ κ' : ZMod (p ^ n)} (s : PrimeResidueMeasures.HomogeneousMonomialCircuit κ x y)
    (s' : PrimeResidueMeasures.HomogeneousMonomialCircuit κ' y z) :
    exi_200 x y z (fun ω => A ω + κ * κ' * Z ω) D Z = exi_200 x y z A D Z := by
  have h₁ : FiniteWeights_9.IndependentTriple (fun ω => A ω + -κ * D ω) D Z := h.left fun q => -κ * q.1
  rw [show (fun ω => A ω + κ * κ' * Z ω) = fun ω => A ω + -κ * D ω + κ * (D ω + κ' * Z ω) from
    funext fun ω => by ring, ← spanning_family_second_shear h int_109 s',
    spanning_family_first_shear hx hy hz (h₁.right (κ' * ·)) int_109 s, spanning_family_second_shear h int_109 s',
    ← spanning_family_first_shear hx hy hz h₁ int_109 s]
  congr 1; funext ω; ring

end Triple

theorem homogeneous_monomial_circuit_trans (hx : EquivariantFiltrationAssignment x) (hy : EquivariantFiltrationAssignment y) (hz : Eqv z) {κ κ' : ZMod (p ^ n)}
    (s : PrimeResidueMeasures.HomogeneousMonomialCircuit κ x y) (s' : PrimeResidueMeasures.HomogeneousMonomialCircuit κ' y z) : PrimeResidueMeasures.HomogeneousMonomialCircuit (κ * κ') x z :=
  fun E E' hE => by
  obtain ⟨u, u', ind⟩ := uniform_pair_iff.1 hE
  obtain ⟨D, hD⟩ := FiniteWeights_9.homogeneous_tangent_relation u ind
  have key := spanning_family_add_mul_invariant hx hy hz hD u' s s'
  rw [spanning_family_decomposition hx hy hz (hD.left fun q => κ * κ' * q.2) u', spanning_family_decomposition hx hy hz hD u'] at key
  have fix : ∀ F, siegel_uniformization_1 F → observable_relation F (exi_114 E E') → bou_100 (exi_114 E E') (x F ⊞₂ z E') := fun F hF hFE =>
    (box_cone_and_is_closed_of_bounded_parameters _).1.box _ ((hx.eqv.exists_base_coordinates_of_galois_stable_line hF).mono hFE) _ ((hz.exists_base_coordinates_of_galois_stable_line u').mono (FiniteWeights_9.coordinate_pair_relation E E'))
  have c := (indep_dist_and_assoc hD.indep_pair (hy.preserved_under_nonneg_shift D hD.siegel_uniformization_data) (hy.eqv.exists_base_coordinates_of_galois_stable_line hD.siegel_uniformization_data)
    (fix _ (uniform_pair_iff.1 (PrimeResidueMeasures.uniformization_shear_1 hE (κ * κ'))).1
      fun ω ω' e => by simp_all [Prod.ext_iff]) (fix E u (FiniteWeights_9.observable_relation_prime_power_zero_one E E'))).1
  simpa [key] using c

end Ari_102.CompatibleLevelOperators.Ari_102.Pri_101.PrimeResidues
