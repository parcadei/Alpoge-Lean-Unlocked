module
public import P.UniformizationRowSum_M01645
public import P.ModularEstimateOfDomination_M58996

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace com_125.Field
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D) {n : ℕ}

theorem shifted_residue_coordinate_estimate {σ : Type} [Fintype σ] [DecidableEq σ] {a : σ → ℕ → ℝ → ℝ≥0}
    (ha : ∀ α, nonnegative_function_family_bound n (a α)) (h1 : ∀ α, ∀ μ ∈ ima_100 p, a α 0 μ ≤ 1) (u : σ → (ZMod (p ^ n))ˣ)
    {Δ : Type} {Z : characteristic_locus → Δ} (κ : σ → Δ → ZMod (p ^ n)) {E : characteristic_locus → σ → ZMod (p ^ n)} (hE : siegel_uniformization_1 E)
    (hi : Indep E Z) :
    Cone.homogeneous_mem_span_of_degree_gt S n a (fun ω α => (u α : ZMod (p ^ n)) * E ω α + κ α (Z ω)) ⊞₂ witt_lift_matrix_condition W Z =
      Cone.homogeneous_mem_span_of_degree_gt S n a E ⊞₂ witt_lift_matrix_condition W Z := by
  classical
  obtain ⟨hle_121, hi'⟩ := hi.finite_polynomial_system_estimate hE fun _ => Equiv.piCongrRight fun α => Units.mulLeft (u α)
  have key := independent_shift_identity (Cone.equivariant_of_nonnegative_bounds S ha).eqv (Cone.family_le_scaled_matrix S ha h1) hle_121 hi' fun d α => κ α d
  have h_loc_18213 : ∀ α, siegel_uniformization_1 fun ω => E ω α := fun α =>
    hE.comp (prime_condition_of_surjective (Pi.evalAddMonoidHom (fun _ : σ => ZMod (p ^ n)) α) fun y => ⟨fun _ => y, rfl⟩)
  have h_loc_6740 : Cone.homogeneous_mem_span_of_degree_gt S n a (fun ω => (Equiv.piCongrRight fun α => Units.mulLeft (u α)) (E ω)) =
      Cone.homogeneous_mem_span_of_degree_gt S n a E :=
    finset_sum_character_congr_1 fun α _ => Cone.filtration_increments_scale_invariant S (ha α) (u α) (h_loc_18213 α)
  rw [h_loc_6740, one_smul] at key
  exact key

end com_125.Field
