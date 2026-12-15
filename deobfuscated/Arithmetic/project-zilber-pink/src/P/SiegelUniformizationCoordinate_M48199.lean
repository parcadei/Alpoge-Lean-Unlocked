module
public import P.UniformizationOfEncodingBounds_M64431
public import P.RationalUltrascale_M24752
public import P.UniformizationRowSum_M01645
public import P.MeasureComplFundamentalInterval_M70446
public import P.MulEqMapInvOfInvEq_M53678

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone

theorem indexed_polynomial_family_parameter_condition.weighted_exception_bound (ω : indexed_polynomial_family_parameter_condition) {f : Nat.Primes → ℝ} (hf : ∀ P, 0 ≤ f P) {B K : ℝ}
    (hK : 0 < K) (hB : ∑ P ∈ ω.S, ω.w P * f P ≤ B) : ω.hol_101 (B / K) fun P => f P ≤ K := by
  unfold indexed_polynomial_family_parameter_condition.hol_101
  rw [Finset.sum_filter]
  refine (Finset.sum_le_sum (g := fun P => ω.w P * f P / K) fun P _ => ?_).trans ?_
  · by_cases h : f P ≤ K
    · simp only [h, not_true_eq_false, if_false]
      exact div_nonneg (mul_nonneg (ω.nonneg P) (hf P)) hK.le
    · simp only [h, not_false_eq_true, if_true]
      rw [le_div_iff₀ hK]
      exact mul_le_mul_of_nonneg_left (not_le.mp h).le (ω.nonneg P)
  · rw [← Finset.sum_div]
    exact div_le_div_of_nonneg_right hB hK.le

variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem siegel_uniformization_coordinate_3 {q : σ → ℕ} [∀ α, NeZero (q α)] {X : (α : σ) → characteristic_locus → ZMod (q α)}
    (hX : siegel_uniformization_1 fun o α => X α o) (α : σ) : siegel_uniformization_1 (X α) := by
  exact (joint_iff_marginals_and_independence.mp hX).1 α

theorem uniform_coordinates_at_good_prime {q : σ → ℕ} [∀ α, NeZero (q α)] {X : (α : σ) → characteristic_locus → ZMod (q α)}
    (hX : siegel_uniformization_1 fun o α => X α o) {m : ℕ} [NeZero m] (hm : ∀ α, m ≤ q α) :
    ∃ E : σ → characteristic_locus → ZMod m, siegel_uniformization_1 (fun o α => E α o) ∧
      ∀ α, thi_100 (fun o => E α o ≠ derivation_residue_set m (exists_uniform_adjoint_residual_bound (X α)) o) ≤ (m : ℝ) / q α := by
  have int_109 : Loc (fun _ : characteristic_locus => ()) := ⟨∅, fun _ _ _ => rfl⟩
  have hind : Indep (fun o α => X α o) (fun _ : characteristic_locus => ()) := by
    refine ⟨hX.1, int_109, fun c z => ?_⟩
    cases z
    simp [thi_100]
  obtain ⟨E, Q, h_le_784, -, hpr⟩ := uniformization_of_indep_local hX int_109 hind hm
  refine ⟨E, ?_, fun α => ?_⟩
  · have h_loc_19390 : padic_coefficient_condition (fun (x : (α : σ) → ZMod m × Fin (q α / m)) (α : σ) => (x α).1) := by
      intro c
      have e : {x : (α : σ) → ZMod m × Fin (q α / m) // (fun α => (x α).1) = c} ≃
          ((α : σ) → Fin (q α / m)) :=
        { toFun := fun x α => (x.1 α).2
          invFun := fun b => ⟨fun α => (c α, b α), rfl⟩
          left_inv := fun x => by
            obtain ⟨x, hx⟩ := x
            subst hx
            rfl
          right_inv := fun b => rfl }
      rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_pi, Fintype.card_pi, Fintype.card_pi,
        ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun α _ => ?_
      rw [Fintype.card_prod, mul_comm]
    exact h_le_784.comp h_loc_19390
  · refine le_trans ?_ (hpr α)
    unfold thi_100
    refine measureReal_mono ?_ (measure_ne_top _ _)
    intro o ho
    simp only [Set.mem_setOf_eq] at ho ⊢
    intro heq
    apply ho
    simp only [derivation_residue_set, exists_uniform_adjoint_residual_bound] at heq ⊢
    rw [heq]
    push_cast
    simp

theorem Cone.subspace_comparison_le_mul_log (p n : ℕ) [Fact p.Prime] {A B : ℕ → ℝ → ℝ≥0} (hA : ∀ m μ, A m μ ≤ 1)
    (hB : ∀ m μ, B m μ ≤ 1) : Cone.subspace_comparison p n A B ≤ n * Real.log p := by
  unfold Cone.subspace_comparison
  have exh_100 : (rea_101 p).real Set.univ = Real.log p := by
    have h := Ari_102.PrimeLocalAnalysis.PrimeMeasureBounds_6.map_log_real_line_measure (p := p)
    have h1 : (rea_101 p) Set.univ = ((rea_101 p).map Real.log) Set.univ := by
      rw [Measure.map_apply Real.measurable_log MeasurableSet.univ, Set.preimage_univ]
    have mul_map_div_of_fixed : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
    rw [Measure.real, h1, h, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Ico]
    simp [mul_map_div_of_fixed]
  have hfin : IsFiniteMeasure (rea_101 p) := by
    constructor
    have h := Ari_102.PrimeLocalAnalysis.PrimeMeasureBounds_6.map_log_real_line_measure (p := p)
    have h1 : (rea_101 p) Set.univ = ((rea_101 p).map Real.log) Set.univ := by
      rw [Measure.map_apply Real.measurable_log MeasurableSet.univ, Set.preimage_univ]
    rw [h1, h, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Ico]
    exact ENNReal.ofReal_lt_top
  have h_loc_5629 : ∀ i, summable_on_cone_of_polynomial_bound p (com_125.mat_100 p (A i)) (com_125.mat_100 p (B i)) ≤ Real.log p := fun i => by
    unfold summable_on_cone_of_polynomial_bound
    have hle : ∀ μ, ((com_125.mat_100 p (A i) μ : ℝ) - com_125.mat_100 p (B i) μ) ^ 2 ≤ 1 := fun μ => by
      have ha : (com_125.mat_100 p (A i) μ : ℝ) ≤ 1 := by
        unfold com_125.mat_100; by_cases hm : μ ∈ Ari_102.Pri_101.ima_100 p
        · rw [Set.indicator_of_mem hm]; exact_mod_cast hA i μ
        · rw [Set.indicator_of_notMem hm]; simp
      have hb : (com_125.mat_100 p (B i) μ : ℝ) ≤ 1 := by
        unfold com_125.mat_100; by_cases hm : μ ∈ Ari_102.Pri_101.ima_100 p
        · rw [Set.indicator_of_mem hm]; exact_mod_cast hB i μ
        · rw [Set.indicator_of_notMem hm]; simp
      have ha0 : (0 : ℝ) ≤ com_125.mat_100 p (A i) μ := NNReal.coe_nonneg _
      have analytic_polynomial_condition_of_special_linear : (0 : ℝ) ≤ com_125.mat_100 p (B i) μ := NNReal.coe_nonneg _
      nlinarith
    by_cases hint : Integrable (fun μ => ((com_125.mat_100 p (A i) μ : ℝ) - com_125.mat_100 p (B i) μ) ^ 2) (rea_101 p)
    · calc ∫ μ, ((com_125.mat_100 p (A i) μ : ℝ) - com_125.mat_100 p (B i) μ) ^ 2 ∂rea_101 p ≤ ∫ _μ, (1 : ℝ) ∂rea_101 p :=
            integral_mono hint (integrable_const 1) hle
        _ = Real.log p := by rw [integral_const, smul_eq_mul, mul_one, exh_100]
    · rw [integral_undef hint]
      exact Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  calc ∑ i ∈ Finset.range n, summable_on_cone_of_polynomial_bound p (com_125.mat_100 p (A i)) (com_125.mat_100 p (B i)) ≤ ∑ _i ∈ Finset.range n, Real.log p :=
        Finset.sum_le_sum fun i _ => h_loc_5629 i
    _ = n * Real.log p := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

theorem FlatUltrafilterModel.uniform_residue_distance_bound (w : FlatUltrafilterModel) {P : Nat.Primes} (hP : 7 ≤ (P : ℕ)) {n : ℕ}
    {A B : σ → ℕ → ℝ → ℝ≥0} (hA : ∀ α, nonnegative_function_family_bound n (A α)) (hB : ∀ α, nonnegative_function_family_bound n (B α))
    {E : σ → characteristic_locus → ZMod ((P : ℕ) ^ n)} (hE : siegel_uniformization_1 fun o α => E α o) :
    dist (w.homogeneous_mem_span_of_degree_gt P n A E) (w.homogeneous_mem_span_of_degree_gt P n B E) ^ 2 = ∑ α, Cone.subspace_comparison (P : ℕ) n (A α) (B α) := by
  have h_loc_6740 : ∀ C : σ → ℕ → ℝ → ℝ≥0, w.homogeneous_mem_span_of_degree_gt P n C E =
      (w.core P).exi_102 (Cone.homogeneous_mem_span_of_degree_gt (w.sys P hP) n C fun o α => E α o) := fun C => by
    unfold FlatUltrafilterModel.homogeneous_mem_span_of_degree_gt Cone.homogeneous_mem_span_of_degree_gt
    simp only [FlatUltrafilterModel.con_100, dif_pos hP]
    exact (Ari_102.PrimeLocalAnalysis.PrimeMeasureBounds_6.map_finset_sum_character_1 _ _ _ _).symm
  rw [h_loc_6740 A, h_loc_6740 B, (w.core P).coordinate_map_isometry.dist_eq]
  exact Cone.squared_distance_eq_sum (w.sys P hP) hA hB hE

end com_125
