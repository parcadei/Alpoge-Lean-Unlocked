module
public import P.ExistsBaseCoordinatesOfGaloisStableLin_M82133
import P.ExistsBoundedIndexSpanningFamily_M49516
import P.ExistsComplementOfEquivariant_M43905
import P.SiegelUniformizationCompEquiv_M13429

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.Pri_101
open MetricCone PrimeLocalAnalysis
variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} {D : CommonMeasureFamily W} [W.IsDense] (S : DerivationEmbeddingInvariance D) {γ : ℝ → ℝ≥0}
  {n i j j' : ℕ}
namespace DerivationEmbeddingInvariance

private theorem homogeneous_monomial_circuit_prime_power (hγ : InseparableResidueComparison p γ) (hj : j ≤ n) (hj' : j' ≤ n) (h : j ≤ j' + i) :
    PrimeResidueMeasures.HomogeneousMonomialCircuit ((p : ZMod (p ^ n)) ^ i) (S.G γ n j) (S.G γ n j') := by
  induction i generalizing j' with
  | zero => exact S.sh γ n j j' 0 hγ hj hj' h
  | succ i ih =>
    rw [pow_succ]
    rcases le_or_gt j (j' + i) with le | lt
    · exact (ih hj' le).mul p
    · have mid : j' + 1 ≤ n := by omega
      have step : PrimeResidueMeasures.HomogeneousMonomialCircuit ((p : ZMod (p ^ n)) ^ 1) (S.G γ n (j' + 1)) (S.G γ n j') :=
        S.sh γ n (j' + 1) j' 1 hγ mid hj' le_rfl
      rw [pow_one] at step
      exact PrimeResidues.homogeneous_monomial_circuit_trans (S.equivariant_filtration_of_le hγ hj) (S.equivariant_filtration_of_le hγ mid) (S.equivariant_filtration_of_le hγ hj').eqv (ih mid (by omega)) step

theorem prime_power_mul_circuit (hγ : InseparableResidueComparison p γ) (hj : j ≤ n) (hj' : j' ≤ n) (h : j ≤ j' + i) (χ : ZMod (p ^ n)) :
    PrimeResidueMeasures.HomogeneousMonomialCircuit ((p : ZMod (p ^ n)) ^ i * χ) (S.G γ n j) (S.G γ n j') := (S.homogeneous_monomial_circuit_prime_power hγ hj hj' h).mul χ

theorem filtration_map_succ_eq (hγ : InseparableResidueComparison p γ) (hj : j + 1 ≤ n) {E : characteristic_locus → ZMod (p ^ n)} (hE : siegel_uniformization_1 E) :
    filtration_level_condition_bounded_filtration_map (dist_le_of_rare_residue_error p j ∘ E) (S.G γ n (j + 1) E) = S.G γ n j E := by
  have degree_budget : j ≤ n := j.le_succ.trans hj
  have hL : siegel_uniformization_1 (dist_le_of_rare_residue_error p (j + 1) ∘ E) := hE.comp (residue_map_of_le hj)
  have low : dist_le_of_rare_residue_error p j ∘ dist_le_of_rare_residue_error p (j + 1) ∘ E = dist_le_of_rare_residue_error p j ∘ E := funext fun ω => residue_residue j.le_succ hj _
  have upper := PrimeResidues.filtered_weight_le_residue_profile_weight (D := D) (fun _ => hγ.1) hL ((S.equivariant_filtration_assignment_of_approx γ (j + 1) hγ).eqv.exists_base_coordinates_of_galois_stable_line hL) (S.mab_100 γ _ _ hγ hL)
  rw [low, ← (S.mab_100 γ j _ hγ (hE.comp (residue_map_of_le degree_budget))).exists_computable_theta_level.2.1] at upper
  have lower := (closed_cone_projection_spec (box_cone_and_is_closed_of_bounded_parameters _).1 (box_cone_and_is_closed_of_bounded_parameters _).2 (S.G γ n (j + 1) E)).2.2.1 _ (S.residue_error_compatibility hγ degree_budget hE)
  have sq := S.gram γ γ n _ _ E hγ hγ degree_budget degree_budget hE
  rw [min_self, pairing_self_eq_norm_sq] at sq
  rw [S.gram γ γ n _ _ E hγ hγ hj degree_budget hE, min_eq_right j.le_succ, ← sq] at lower
  exact FiniteAverages.eq_of_sq_le_of_pairing_le upper lower

end DerivationEmbeddingInvariance
end Ari_102.Pri_101
