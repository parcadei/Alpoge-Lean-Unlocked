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
  low a ha := top_le_iff.1 (h.2.1.ge.trans (z.anti ha))
  high a ha := by
    refine le_bot_iff.1 ((h.1 a).le.trans ((z.anti ?_).trans h.2.2.le))
    exact_mod_cast Int.lt_ceil.2 (show ((r : ℤ) : ℝ) < a by exact_mod_cast ha)

theorem scale_radius_of_rounded_steps (h : ∀ a, z.step a = z.step (⌈a⌉ : ℤ)) (hW : z.BoundedFiltration r) : is_bounded_integral_filtration z r :=
  ⟨h, hW.low _ le_rfl, hW.high _ (lt_add_one _)⟩

theorem hei_100 (h : is_bounded_integral_filtration z r) (le : r ≤ r') : is_bounded_integral_filtration z r' := scale_radius_of_rounded_steps h.1 (h.exists_computable_growth_exponent.mono (Nat.cast_le.2 le))

theorem integral_step_eq_sum_1 (h : is_bounded_integral_filtration z r) (χ : M.Sub Unit → ℝ) (h₀ : χ ⊥ = 0) (h₁ : χ ⊤ = 0) :
    ∫ a, χ (z.step a) = ∑ i ∈ Finset.Ioc (-(r : ℤ)) r, χ (z.step i) := by
  simpa using (scale_radius_one_iff.2 h).integral_step_eq_sum_1 one_pos χ h₀ h₁ (r := r) (by simp)

theorem bounded_integral_filtration_add_1 {y : M.F} (hy : is_bounded_integral_filtration y r) (hz : is_bounded_integral_filtration z r') : is_bounded_integral_filtration (y ⊞₂ z) (r + r') :=
  scale_radius_one_iff.1 (Nat.cast_add (R := ℝ) r r' ▸ (scale_radius_one_iff.2 hy).box one_pos (scale_radius_one_iff.2 hz))
end weighted_atlas_transform.is_bounded_integral_filtration

namespace DenseRationalPlaceSystem.is_scale_bounded_sequence
variable {A : DenseRationalPlaceSystem} {lam : ℕ → ℕ} {c c' : ℕ} {y z : ℕ → A.M.F}

theorem hei_100 (h : A.is_scale_bounded_sequence lam c y) (le : c ≤ c') : A.is_scale_bounded_sequence lam c' y :=
  fun J => ⟨(h J).1, (h J).2.hei_100 (Nat.mul_le_mul_right _ le)⟩

theorem box (hy : A.is_scale_bounded_sequence lam c y) (hz : A.is_scale_bounded_sequence lam c' z) : A.is_scale_bounded_sequence lam (c + c') fun J => y J ⊞₂ z J :=
  fun J => ⟨(hy J).1.box (hz J).1, add_mul c c' (lam J) ▸ (hy J).2.bounded_integral_filtration_add_1 (hz J).2⟩

theorem aeval_preserves_congruence (hy : A.is_scale_bounded_sequence lam c y) (g : ℕ → configuration_permutation_subgroup prime_measure_index) : A.is_scale_bounded_sequence lam c fun J => A.toNormalizedMeasureAction.aeval_preserves_congruence (g J) (y J) :=
  fun J => ⟨(hy J).1.aeval_preserves_congruence _, fun a => congrArg ((A.act.hom (g J)).app Unit) ((hy J).2.1 a),
    (congrArg _ (hy J).2.2.1).trans (int_102.Hom.app_top _), (congrArg _ (hy J).2.2.2).trans (int_102.Hom.app_bot _)⟩

theorem const (A : DenseRationalPlaceSystem) (lam : ℕ → ℕ) : A.is_scale_bounded_sequence lam 1 fun J => Mri_100.const (lam J) := fun J => by
  refine ⟨by simpa only [Mri_100.scalar_action_preserves_constants] using type_a_weight_parity_condition.exists_bounded_local_ideal_expansion.represents_ultralimit_scalar_action (lam J), .scale_radius_of_rounded_steps (fun a => ?_) ⟨?_, ?_⟩⟩
  · have : a ≤ lam J ↔ ((⌈a⌉ : ℤ) : ℝ) ≤ lam J := by
      rw [← Int.cast_natCast, Int.cast_le, Int.ceil_le]
    simp only [Mri_100.const_step, this]
  · exact fun a ha => Mri_100.const_step_eq_top (ha.trans ((neg_nonpos.2 (by positivity)).trans (by positivity)))
  · exact fun a ha => Mri_100.const_step_eq_bot_of_lt (by simpa using ha)

theorem exists_computable_growth_exponent (h : A.is_scale_bounded_sequence lam c y) (J : ℕ) : ((lam J : ℝ≥0)⁻¹ • y J).BoundedFiltration c := by
  refine ((h J).2.exists_computable_growth_exponent.smul _).mono ?_
  push_cast
  rw [mul_comm, mul_assoc]
  exact mul_le_of_le_one_right c.cast_nonneg mul_inv_le_one
end DenseRationalPlaceSystem.is_scale_bounded_sequence

theorem Mri_100.inv_nat_smul_step {L : Type*} [CompleteValuedLattice L] {n : ℕ} (hn : n ≠ 0) (y : Mri_100 L) (b : ℝ) :
    ((n : ℝ≥0)⁻¹ • y).step b = y.step (b * n) := by
  rw [Mri_100.smul_step_bounds (by simpa using hn)]
  simp

end Ari_102
