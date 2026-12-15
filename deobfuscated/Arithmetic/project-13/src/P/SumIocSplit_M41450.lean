import P.NumberFieldMeasureHypothesis_M21912

section

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.EquivariantRadialContraction.ArithmeticPrimeBounds
open Ari_102 MetricCone w_arith.AllDegreesForm_1.NumberFieldPrimeSets

private theorem sum_ioc_split (f : ℤ → ℝ) {m n k : ℤ} (hmn : m ≤ n) (hnk : n ≤ k) :
    ∑ i ∈ Finset.Ioc m k, f i = ∑ i ∈ Finset.Ioc m n, f i + ∑ i ∈ Finset.Ioc n k, f i := by
  rw [← Finset.sum_union (Finset.Ioc_disjoint_Ioc_of_le le_rfl),
      Finset.Ioc_union_Ioc_eq_Ioc hmn hnk]

private theorem sum_ioc_add_right (f : ℤ → ℝ) (m n c : ℤ) :
    ∑ i ∈ Finset.Ioc m n, f (i + c) = ∑ j ∈ Finset.Ioc (m + c) (n + c), f j := by
  rw [← Finset.map_add_right_Ioc, Finset.sum_map]
  rfl

private theorem shifted_step_apply_1 {A : MaskedCoefficientBounds} (y : A.M.F) (a i : ℤ) (L : ℕ) :
    (number_field_zeta_condition.NumberFieldApproximationData.com_108 (a : ℝ) (L : ℝ≥0) y).step (i : ℝ) =
      if i ≤ a then y.step (i : ℝ) else y.step ((i + L : ℤ) : ℝ) := by
  rw [number_field_zeta_condition.NumberFieldApproximationData.shift_filtration_step]
  simp only [Int.cast_le, NNReal.coe_natCast, Int.cast_add, Int.cast_natCast]

theorem finite_prime_splitting_estimate : number_field_measure_condition_15 := by
  intro A y R hy a L χ h₀ h₁
  have h_mem_436 : weighted_atlas_transform.is_bounded_integral_filtration y (R + L + a.natAbs) := hy.hei_100 (by omega)
  have hrM : weighted_atlas_transform.is_bounded_integral_filtration (number_field_zeta_condition.NumberFieldApproximationData.com_108 (a : ℝ) (L : ℝ≥0) y) (R + L + a.natAbs) :=
    (number_field_zeta_condition.NumberFieldApproximationData.shift_filtration_bound a L hy).hei_100 (by omega)
  have hyI := h_mem_436.integral_step_eq_sum_1 χ h₀ h₁
  have h_loc_1499 : ∫ c, χ ((number_field_zeta_condition.NumberFieldApproximationData.com_108 (a : ℝ) (L : ℝ≥0) y).step c) =
      ∑ i ∈ Finset.Ioc (-((R + L + a.natAbs : ℕ) : ℤ)) ((R + L + a.natAbs : ℕ) : ℤ),
        χ ((number_field_zeta_condition.NumberFieldApproximationData.com_108 (a : ℝ) (L : ℝ≥0) y).step (i : ℝ)) := hrM.integral_step_eq_sum_1 χ h₀ h₁
  have hM : ((R + L + a.natAbs : ℕ) : ℤ) = R + L + |a| := by
    simp only [Nat.cast_add, Int.natCast_natAbs]
  rw [hM] at hyI h_loc_1499
  have key : ∀ M : ℤ, -M ≤ a → a + L ≤ M → (R : ℤ) ≤ M →
      ∑ i ∈ Finset.Ioc (-M) M, χ (y.step (i : ℝ)) =
        ∑ i ∈ Finset.Ioc (-M) M, χ ((number_field_zeta_condition.NumberFieldApproximationData.com_108 (a : ℝ) (L : ℝ≥0) y).step (i : ℝ)) +
          ∑ i ∈ Finset.Ioc a (a + L), χ (y.step (i : ℝ)) := by
    intro M low high h_loc_6413
    have zero : ∑ j ∈ Finset.Ioc M (M + L), χ (y.step (j : ℝ)) = 0 :=
        Finset.sum_eq_zero fun j hj => by
      have hj : (R : ℤ) < j := by have := (Finset.mem_Ioc.1 hj).1; omega
      have hj' : (R : ℝ) < (j : ℝ) := by exact_mod_cast hj
      rw [hy.exists_computable_growth_exponent.high _ hj', h₀]
    have hyS := sum_ioc_split (fun i => χ (y.step (i : ℝ))) low (show a ≤ M by omega)
    have h_loc_17256 := sum_ioc_split (fun i => χ (y.step (i : ℝ))) (show a ≤ a + L by omega) high
    have h_loc_3034 := sum_ioc_split (fun j => χ (y.step (j : ℝ))) high (show M ≤ M + L by omega)
    have hrS := sum_ioc_split (fun i =>
        χ ((number_field_zeta_condition.NumberFieldApproximationData.com_108 (a : ℝ) (L : ℝ≥0) y).step (i : ℝ))) low
      (show a ≤ M by omega)
    have h_loc_20222 := sum_ioc_add_right (fun j => χ (y.step (j : ℝ))) a M L
    have below : ∑ i ∈ Finset.Ioc (-M) a, χ ((number_field_zeta_condition.NumberFieldApproximationData.com_108 (a : ℝ) (L : ℝ≥0) y).step (i : ℝ)) =
        ∑ i ∈ Finset.Ioc (-M) a, χ (y.step (i : ℝ)) :=
      Finset.sum_congr rfl fun i hi => by rw [shifted_step_apply_1, if_pos (Finset.mem_Ioc.1 hi).2]
    have above : ∑ i ∈ Finset.Ioc a M, χ ((number_field_zeta_condition.NumberFieldApproximationData.com_108 (a : ℝ) (L : ℝ≥0) y).step (i : ℝ)) =
        ∑ i ∈ Finset.Ioc a M, χ (y.step ((i + (L : ℤ) : ℤ) : ℝ)) :=
      Finset.sum_congr rfl fun i hi => by
        rw [shifted_step_apply_1, if_neg (not_le.2 (Finset.mem_Ioc.1 hi).1)]
    linarith
  calc ∫ c, χ (y.step c) = ∑ i ∈ Finset.Ioc (-((R : ℤ) + L + |a|)) ((R : ℤ) + L + |a|),
        χ (y.step (i : ℝ)) := hyI
    _ = ∑ i ∈ Finset.Ioc (-((R : ℤ) + L + |a|)) ((R : ℤ) + L + |a|),
          χ ((number_field_zeta_condition.NumberFieldApproximationData.com_108 (a : ℝ) (L : ℝ≥0) y).step (i : ℝ)) +
          ∑ i ∈ Finset.Ioc a (a + L), χ (y.step (i : ℝ)) :=
        key _ (by linarith [neg_abs_le a]) (by linarith [le_abs_self a])
            (by linarith [abs_nonneg a])
    _ = (∫ c, χ ((number_field_zeta_condition.NumberFieldApproximationData.com_108 (a : ℝ) (L : ℝ≥0) y).step c)) + ∑ i ∈ Finset.Ioc a (a + L),
        χ (y.step (i : ℝ)) :=
        (congrArg (fun t => t + ∑ i ∈ Finset.Ioc a (a + L), χ (y.step (i : ℝ))) h_loc_1499).symm

end w_arith.AllDegreesForm_1.EquivariantRadialContraction.ArithmeticPrimeBounds

end

end

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.EquivariantRadialContraction
open Ari_102 Ari_102.number_field_zeta_condition MetricCone NumberField translated_modular_norm w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.NumberFieldPrimeSets

namespace PrimesAbove

theorem prime_local_pairing_nonneg (A : MaskedCoefficientBounds) (q : Nat.Primes) {S T : A.M.Sub Unit}
    (h : Summable fun ℓ : Nat.Primes => Real.log ℓ * A.B.prime_local_discrepancy ℓ S T) : 0 ≤ A.B.prime_local_pairing q S T := by
  have h' : Real.log q * A.B.prime_local_discrepancy q S T ≤ ∑' ℓ : Nat.Primes, Real.log ℓ * A.B.prime_local_discrepancy ℓ S T := by
    have h'' := h.sum_le_tsum {q} fun ℓ _ =>
      mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
    rwa [Finset.sum_singleton] at h''
  unfold PrimeLocalModels.prime_local_pairing PrimeLocalModels.exists_padic_embedding
  linarith

end PrimesAbove

theorem number_field_prime_condition_of_measure (deg : ArithmeticPrimeBounds.number_field_measure_degree_condition) (summable : ArithmeticPrimeBounds.number_field_measure_hypothesis)
    (h_arg_12879 : ArithmeticPrimeBounds.local_mass_supermodular_up_to_discrepancy) : residue_value_join_meet_inequality := by
  intro A q n S T hS hT
  refine ⟨PrimesAbove.prime_local_pairing_nonneg A q (summable A S T hS hT), ?_⟩
  have exists_weighted_homogeneous_monic_relation := deg A S T hS hT
  have hb := mul_le_mul_of_nonneg_left (h_arg_12879 A q S T n hS hT) (Real.log_natCast_nonneg (q : ℕ))
  unfold MaskedCoefficientBounds.projective_residue_value PrimeLocalModels.prime_local_pairing
  linarith [hb, exists_weighted_homogeneous_monic_relation]

end w_arith.AllDegreesForm_1.EquivariantRadialContraction

end

end
