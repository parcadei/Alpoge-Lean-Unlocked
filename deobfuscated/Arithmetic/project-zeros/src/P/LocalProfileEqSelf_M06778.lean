module
public import P.ExistsMultipleOfEigenvalueMem_M18644

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.PrimeMeasureTheory.PrimeDistribution_11
open Ari_102 Ari_102.Pri_101 ExtendedRiemannHypothesis_1.PrimeMeasureTheory

variable {p : ℕ} [Fact p.Prime] {U : Set ℝ} {n r : ℕ} {c : Fin (r + 1) → ℕ → ℝ≥0}

omit [Fact p.Prime] in
private lemma local_profile_eq_self (hUI : U ⊆ ima_100 p) {f : ℝ → ℝ≥0} (hf : ∀ μ ∉ U, f μ = 0) :
    com_125.mat_100 p f = f := by
  funext μ
  unfold com_125.mat_100
  by_cases h : μ ∈ ima_100 p
  · exact Set.indicator_of_mem h f
  · rw [Set.indicator_of_notMem h, hf μ fun hu => h (hUI hu)]

omit [Fact p.Prime] in
private lemma smul_indicator_eq_zero (x : ℝ≥0) : ∀ μ ∉ U, (x • recursive_weight_bound U) μ = 0 := by
  intro μ hμ
  simp [recursive_weight_bound, Set.indicator_of_notMem hμ]

private lemma pairing_smul_indicators (hUI : U ⊆ ima_100 p) (a b : ℝ≥0) :
    pri_101 p (com_125.mat_100 p (a • recursive_weight_bound U)) (com_125.mat_100 p (b • recursive_weight_bound U)) =
      (a : ℝ) * b * pri_101 p (recursive_weight_bound U) (recursive_weight_bound U) := by
  rw [local_profile_eq_self hUI (smul_indicator_eq_zero a), local_profile_eq_self hUI (smul_indicator_eq_zero b), pri_101, pri_101,
    ← integral_const_mul]
  congr 1
  funext μ
  simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
  ring

private lemma prime_profile_pairing_scale (hUI : U ⊆ ima_100 p) (b : ℝ≥0) :
    pri_101 p (com_125.mat_100 p (b • recursive_weight_bound U)) (com_125.mat_100 p fun μ => μ.toNNReal) =
      (b : ℝ) * pri_101 p (recursive_weight_bound U) (recursive_weight_bound U) := by
  rw [local_profile_eq_self hUI (smul_indicator_eq_zero b), pri_101, pri_101, ← integral_const_mul]
  congr 1
  funext μ
  by_cases hμ : μ ∈ U
  · have hI : μ ∈ ima_100 p := hUI hμ
    simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul, com_125.mat_100, Set.indicator_of_mem hI, recursive_weight_bound,
      Set.indicator_of_mem hμ]
    ring
  · simp [recursive_weight_bound, Set.indicator_of_notMem hμ]

theorem projected_recursive_weight_pairing (hU : MeasurableSet U) (hUI : U ⊆ ima_100 p) (hc : coefficient_level_condition n c) :
    sign_order_distance p n (sign_order_data r n (recursive_weight_bound U)) (eq_zero_of_forall_lie_eq_zero c U) -
        sign_order_distance p n (fun i : Fin (r + 1) => (i : ℕ) • com_125.Cone.pri_103 n (recursive_weight_bound U)) (eq_zero_of_forall_lie_eq_zero c U) =
      sign_order_measure p n (eq_zero_of_forall_lie_eq_zero c U) := by
  set I : ℝ := pri_101 p (recursive_weight_bound U) (recursive_weight_bound U) with hI
  unfold sign_order_distance com_125.Cone.sum_100 sign_order_data eq_zero_of_forall_lie_eq_zero sign_order_measure
  have h1 : ∀ (k : ℕ) (i : Fin (r + 1)), ∑ j ∈ Finset.range n,
      pri_101 p (com_125.mat_100 p ((k • com_125.Cone.pri_103 n (recursive_weight_bound U)) j)) (com_125.mat_100 p (c i j • recursive_weight_bound U)) =
        (k : ℝ) * ∑ j ∈ Finset.range n, ((c i j : ℝ) * I) := by
    intro k i
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjn : j < n := Finset.mem_range.mp hj
    have hk : (k • com_125.Cone.pri_103 n (recursive_weight_bound U)) j = (k : ℝ≥0) • recursive_weight_bound U := by
      simp [com_125.Cone.pri_103, hjn, Nat.cast_smul_eq_nsmul]
    rw [hk, pairing_smul_indicators hUI]
    push_cast
    ring
  have h2 : ∀ i : Fin (r + 1), ∑ j ∈ Finset.range n,
      pri_101 p (com_125.mat_100 p (c i j • recursive_weight_bound U)) (com_125.mat_100 p fun μ => μ.toNNReal) =
        ∑ j ∈ Finset.range n, ((c i j : ℝ) * I) := by
    intro i
    exact Finset.sum_congr rfl fun j _ => prime_profile_pairing_scale hUI (c i j)
  simp only [h1, h2]
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hir : (i : ℕ) ≤ r := Nat.lt_succ_iff.mp i.is_lt
  rw [Nat.cast_sub hir, lie_representation_of_adjoint_generation]
  ring

end ExtendedRiemannHypothesis_1.PrimeMeasureTheory.PrimeDistribution_11
