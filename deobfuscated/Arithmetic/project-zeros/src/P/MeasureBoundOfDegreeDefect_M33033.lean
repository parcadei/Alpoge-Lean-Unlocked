module

public import P.ExistsThresholdForLogBound_M45441
public import P.ExistsComputableGrowthExponent_M88990
public import P.DegreeBoundOfCoordinatesMem_M44989
public import P.TruncatedStepApply_M93616

@[expose] public section

noncomputable section
namespace com_125.EquivariantRadialContraction
open Ari_102 Ari_102.DenseRationalPlaceSystem

variable {A : DenseRationalPlaceSystem} (d : SubspaceDegree A)

theorem measure_bound_of_degree_defect {C : ℝ} (hC : 96 ≤ C) : d.measure_bound_condition C := by
  intro y z δ R hδ hR exists_map_of_commuting_action finite_of_separating_valuations hy hz
  have hw : ∀ ℓ : Nat.Primes, |Real.log ℓ| ≤ 1 * Real.log ℓ := fun ℓ => by
    rw [one_mul, abs_of_nonneg (Real.log_natCast_nonneg _)]
  have hχ : ∀ S S' : A.M.Sub Unit, A.GeneratedSublattice S → A.GeneratedSublattice S' →
      d.deg S + d.deg S' + ∑' ℓ : Nat.Primes, Real.log ℓ * A.prime_local_discrepancy ℓ S S' - 4 ≤
        d.deg (S ⊔ S') + d.deg (S ⊓ S') := by
    intro S S' hS hS'
    have := d.generated_sup_and_bound hS hS'
    simpa using this
  have hm := d.weighted_prime_sum_estimate hδ hR exists_map_of_commuting_action finite_of_separating_valuations hy hz (fun S => d.deg S) (degree_bot d) (degree_top d)
    (fun ℓ => Real.log ℓ) 1 hw 4 (by norm_num) hχ
  have hl : 0 ≤ R * Real.log (2 * R / δ) :=
    mul_nonneg (by linarith) (Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith))
  have key : 96 * (R * Real.log (2 * R / δ)) ≤ C * (R * Real.log (2 * R / δ)) :=
    mul_le_mul_of_nonneg_right hC hl
  unfold SubspaceDegree.profile_distance SubspaceDegree.D
  nlinarith

end com_125.EquivariantRadialContraction
