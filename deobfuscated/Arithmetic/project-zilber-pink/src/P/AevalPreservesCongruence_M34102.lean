module

public import P.ExistsThresholdForLogBound_M45441
public import P.ExistsUniformWeightPowerBound_M00188

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
open MetricCone Had_100

namespace weighted_atlas_transform.is_bounded_integral_filtration
variable {K : Type} [Field K] {M : Fin_101.{0} K} {z : M.F} {r r' : ℕ}

theorem exists_computable_growth_exponent (h : is_bounded_integral_filtration z r) : z.BoundedFiltration r where
  low a ha := top_unique (h.2.1.ge.trans (z.anti ha))
  high a ha := by
    have : (r : ℤ) + 1 ≤ ⌈a⌉ := Int.lt_ceil.2 (by exact_mod_cast ha)
    rw [h.1 a]
    exact bot_unique ((z.anti (by exact_mod_cast this)).trans h.2.2.le)
theorem scale_radius_of_rounded_steps (h : ∀ a, z.step a = z.step (⌈a⌉ : ℤ)) (hW : z.BoundedFiltration r) : is_bounded_integral_filtration z r :=
  ⟨h, hW.low _ le_rfl, hW.high _ (by linarith)⟩
theorem hei_100 (h : is_bounded_integral_filtration z r) (le : r ≤ r') : is_bounded_integral_filtration z r' :=
  h.mono le
theorem integral_step_eq_sum_1 (h : is_bounded_integral_filtration z r) (χ : M.Sub Unit → ℝ) (h₀ : χ ⊥ = 0) (h₁ : χ ⊤ = 0) :
    ∫ a, χ (z.step a) = ∑ i ∈ Finset.Ioc (-(r : ℤ)) r, χ (z.step i) := by
  have hW := h.exists_computable_growth_exponent
  simpa using integral_step_eq_sum (f := fun a => χ (z.step a)) one_pos (r := r)
    (fun a => by simp [← h.1 a]) (fun a ha => by simp [hW.low a (by simpa using ha), h₁])
    fun a ha => by simp [hW.high a (by simpa using ha), h₀]
theorem bounded_integral_filtration_add_1 {y : M.F} (hy : is_bounded_integral_filtration y r) (hz : is_bounded_integral_filtration z r') : is_bounded_integral_filtration (y ⊞₂ z) (r + r') :=
  hy.box hz
end weighted_atlas_transform.is_bounded_integral_filtration

namespace DenseRationalPlaceSystem.is_scale_bounded_sequence
variable {A : DenseRationalPlaceSystem} {lam : ℕ → ℕ} {c c' : ℕ} {y z : ℕ → A.M.F}

theorem hei_100 (h : A.is_scale_bounded_sequence lam c y) (le : c ≤ c') : A.is_scale_bounded_sequence lam c' y :=
  fun J => ⟨(h J).1, (h J).2.hei_100 (by gcongr)⟩
theorem box (hy : A.is_scale_bounded_sequence lam c y) (hz : A.is_scale_bounded_sequence lam c' z) :
    A.is_scale_bounded_sequence lam (c + c') fun J => y J ⊞₂ z J :=
  fun J => ⟨(hy J).1.box (hz J).1, by rw [add_mul]; exact (hy J).2.bounded_integral_filtration_add_1 (hz J).2⟩
private theorem bounded_filtration_permute {w : A.M.F} {r : ℕ} (h : weighted_atlas_transform.is_bounded_integral_filtration w r) (g : configuration_permutation_subgroup prime_measure_index) :
    weighted_atlas_transform.is_bounded_integral_filtration (A.toNormalizedMeasureAction.aeval_preserves_congruence g w) r := by
  have e b := congrArg (Mri_100.step · b) (A.toNormalizedMeasureAction.eventually_bounded_scaled_displacement g)
  refine ⟨fun a => by simp only [NormalizedMeasureAction.action_step, ← h.1 a], ?_, ?_⟩
  · simpa [NormalizedMeasureAction.action_step, Mri_100.zero_step, h.2.1] using e 0
  · simpa [NormalizedMeasureAction.action_step, Mri_100.zero_step, h.2.2] using e 1
theorem aeval_preserves_congruence (hy : A.is_scale_bounded_sequence lam c y) (g : ℕ → configuration_permutation_subgroup prime_measure_index) :
    A.is_scale_bounded_sequence lam c fun J => A.toNormalizedMeasureAction.aeval_preserves_congruence (g J) (y J) :=
  fun J => ⟨(hy J).1.aeval_preserves_congruence _, bounded_filtration_permute (hy J).2 _⟩
theorem const (A : DenseRationalPlaceSystem) (lam : ℕ → ℕ) : A.is_scale_bounded_sequence lam 1 fun J => Mri_100.const (lam J) := fun J =>
  ⟨by simpa [Mri_100.scalar_action_preserves_constants] using type_a_weight_parity_condition.exists_bounded_local_ideal_expansion.represents_ultralimit_scalar_action (A := A) (lam J : ℝ),
    by simpa [Mri_100.scalar_action_preserves_constants] using weighted_atlas_transform.is_bounded_integral_filtration.exists_bounded_local_ideal_expansion.represents_ultralimit_scalar_action (lam J : ℤ)⟩
theorem exists_computable_growth_exponent (h : A.is_scale_bounded_sequence lam c y) (J : ℕ) : ((lam J : ℝ≥0)⁻¹ • y J).BoundedFiltration c := by
  refine ((h J).2.exists_computable_growth_exponent.smul _).mono ?_
  rcases eq_or_ne (lam J : ℝ) 0 with h0 | h0 <;> simp [h0, mul_comm (c : ℝ)]
end DenseRationalPlaceSystem.is_scale_bounded_sequence

theorem Mri_100.inv_nat_smul_step {L : Type*} [CompleteValuedLattice L] {n : ℕ} (hn : n ≠ 0) (y : Mri_100 L) (b : ℝ) :
    ((n : ℝ≥0)⁻¹ • y).step b = y.step (b * n) := by
  simp [Mri_100.smul_step_bounds, hn]
end Ari_102
