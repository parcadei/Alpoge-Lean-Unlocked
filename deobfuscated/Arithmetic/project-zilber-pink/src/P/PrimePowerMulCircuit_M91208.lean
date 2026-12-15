module
public import P.ExistsBaseCoordinatesOfGaloisStableLin_M57676
import P.ExistsBoundedIndexSpanningFamily_M51863
import P.ExistsComplementOfEquivariant_M80480
import P.SiegelUniformizationCompEquiv_M60858

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.CompatibleLevelOperators.Ari_102.Pri_101
open _root_.Ari_102
open MetricCone PrimeLocalAnalysis
variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} {D : CommonMeasureFamily W} [W.IsDense] (S : DerivationEmbeddingInvariance D) {γ : ℝ → ℝ≥0}
  {n i j j' : ℕ}
namespace DerivationEmbeddingInvariance

private theorem homogeneous_monomial_circuit_prime_power (hγ : InseparableResidueComparison p γ) (hj : j ≤ n) (hj' : j' ≤ n) (h : j ≤ j' + i) :
    PrimeResidueMeasures.HomogeneousMonomialCircuit ((p : ZMod (p ^ n)) ^ i) (S.G γ n j) (S.G γ n j') := by
  induction i generalizing j' with
  | zero => simpa using S.sh γ n j j' 0 hγ hj hj' (by simpa using h)
  | succ i ih =>
    have hk : min (j' + 1) n ≤ n := min_le_right _ _
    have low := ih hk (by omega)
    rw [pow_succ]
    exact PrimeResidues.homogeneous_monomial_circuit_trans (S.equivariant_filtration_of_le hγ hj) (S.equivariant_filtration_of_le hγ hk) (S.equivariant_filtration_of_le hγ hj').eqv low
      (by simpa using S.sh γ n _ j' 1 hγ hk hj' (by simp))

theorem prime_power_mul_circuit (hγ : InseparableResidueComparison p γ) (hj : j ≤ n) (hj' : j' ≤ n) (h : j ≤ j' + i) (χ : ZMod (p ^ n)) :
    PrimeResidueMeasures.HomogeneousMonomialCircuit ((p : ZMod (p ^ n)) ^ i * χ) (S.G γ n j) (S.G γ n j') :=
  (S.homogeneous_monomial_circuit_prime_power hγ hj hj' h).mul χ

theorem filtration_map_succ_eq (hγ : InseparableResidueComparison p γ) (hj : j + 1 ≤ n) {E : characteristic_locus → ZMod (p ^ n)} (hE : siegel_uniformization_1 E) :
    filtration_level_condition_bounded_filtration_map (dist_le_of_rare_residue_error p j ∘ E) (S.G γ n (j + 1) E) = S.G γ n j E := by
  have hL : siegel_uniformization_1 (dist_le_of_rare_residue_error p (j + 1) ∘ E) := hE.comp (residue_map_of_le hj)
  have hei_109 : dist_le_of_rare_residue_error p j ∘ (dist_le_of_rare_residue_error p (j + 1) ∘ E) = dist_le_of_rare_residue_error p j ∘ E :=
    funext fun ω => residue_residue j.le_succ hj (E ω)
  have le := PrimeResidues.filtered_weight_le_residue_profile_weight (D := D) (γ := fun _ => γ) (fun _ => hγ.1) hL
    ((S.equivariant_filtration_assignment_of_approx γ (j + 1) hγ).eqv.exists_base_coordinates_of_galois_stable_line hL) (S.mab_100 γ (j + 1) _ hγ hL)
  rw [hei_109, ← (S.mab_100 γ j _ hγ (hE.comp (residue_map_of_le (by omega)))).exists_computable_theta_level.2.1] at le
  have ge := (closed_cone_projection_spec (box_cone_and_is_closed_of_bounded_parameters (X := W.M.F) (dist_le_of_rare_residue_error p j ∘ E)).1 (box_cone_and_is_closed_of_bounded_parameters _).2
    (S.G γ n (j + 1) E)).2.2.1 _ (S.residue_error_compatibility hγ (by omega) hE)
  have gram := S.gram γ γ n (j + 1) j E hγ hγ hj (by omega) hE
  have sq := S.gram γ γ n j j E hγ hγ (by omega) (by omega) hE
  rw [min_eq_right j.le_succ] at gram
  exact FiniteAverages.eq_of_sq_le_of_pairing_le le (by rw [← pairing_self_eq_norm_sq, sq, min_self, ← gram]; exact ge)

end DerivationEmbeddingInvariance
end Ari_102.CompatibleLevelOperators.Ari_102.Pri_101
