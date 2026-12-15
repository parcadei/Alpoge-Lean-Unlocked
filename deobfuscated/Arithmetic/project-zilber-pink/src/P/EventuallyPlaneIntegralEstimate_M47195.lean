module
public import P.HomogeneousSpanEqCoreRelation_M00286
public import P.UniformFamilyIntegralBound_M08896
public import P.PrimeFamilyEstimate_M49943
public import P.DistLeOfRareResidueError_M93241

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem FlatUltrafilterModel.prime_weight_estimate_1.transfer_prime_estimate {w : FlatUltrafilterModel} {ω : indexed_polynomial_family_parameter_condition} {S : ℝ} {n : ℕ} {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    (hst : prime_family_estimate ω S n a) {V : σ → characteristic_locus → ℤ} {B e : ℝ} (h : w.prime_weight_estimate_1 ω S n a V B e) {σ' : Type} [Fintype σ']
    [DecidableEq σ'] (V' : σ' → characteristic_locus → ℤ) :
    w.prime_weight_estimate_1 ω S n (fun P => Sum.elim (a P) 0) (Sum.elim V V') B e := by
  unfold FlatUltrafilterModel.prime_weight_estimate_1 FlatUltrafilterModel.prime_weight_estimate at h ⊢
  obtain ⟨y, f, hy, eq_zero_of_rat_mul_integral, pairing_sub_left, hf⟩ := h
  refine ⟨y, f, hy, eq_zero_of_rat_mul_integral, pairing_sub_left, fun P hP E hE => ?_⟩
  have h7 : 7 ≤ (P : ℕ) := ω.seven_le_mem P hP
  have hsa : ∀ x, nonnegative_function_family_bound n (Sum.elim (a P) (0 : σ' → ℕ → ℝ → ℝ≥0) x) := by
    rintro (α | β)
    · exact (hst.1 P hP).1 α
    · exact nonnegative_family_bound_zero_1 n
  have h0 : w.homogeneous_mem_span_of_degree_gt P n (fun β => Sum.elim (a P) (0 : σ' → ℕ → ℝ → ℝ≥0) (Sum.inr β)) (fun β => E (Sum.inr β)) = 0 :=
    FlatUltrafilterModel.cone_bound_zero w P h7 (uniform_comp_injective Sum.inr_injective hE.1)
  rw [FlatUltrafilterModel.sum_type_family_decomposition w P h7 hsa hE.1, h0, box_zero_eq_top]
  exact hf P hP (fun α => E (Sum.inl α)) ⟨uniform_comp_injective Sum.inl_injective hE.1, fun α => hE.2 (Sum.inl α)⟩

theorem FlatUltrafilterModel.prime_weight_estimate_1.subspace_comparison_sum_bound {w : FlatUltrafilterModel} {ω : indexed_polynomial_family_parameter_condition} {S : ℝ} {n : ℕ} {a b : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    (ha : prime_family_estimate ω S n a) (hb : prime_family_estimate ω S n b) {r : ℝ} (hr : 0 ≤ r)
    (hab : ∀ P ∈ ω.S, ∑ α, Cone.subspace_comparison (P : ℕ) n (a P α) (b P α) ≤ r ^ 2) {V : σ → characteristic_locus → ℤ} {B e : ℝ}
    (h : w.prime_weight_estimate_1 ω S n a V B e) : w.prime_weight_estimate_1 ω S n b V B (e + r) := by
  unfold FlatUltrafilterModel.prime_weight_estimate_1 FlatUltrafilterModel.prime_weight_estimate at h ⊢
  obtain ⟨y, f, hy, eq_zero_of_rat_mul_integral, pairing_sub_left, hf⟩ := h
  refine ⟨y, fun P => f P + r, hy, fun P => add_nonneg (eq_zero_of_rat_mul_integral P) hr, ?_, fun P hP E hE => ?_⟩
  · simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, ω.sum_fiber_eq_sum_sigma, one_mul]
    linarith
  · have h7 : 7 ≤ (P : ℕ) := ω.seven_le_mem P hP
    have hd := FlatUltrafilterModel.squared_distance_eq_sum w P h7 (ha.1 P hP).1 (hb.1 P hP).1 hE.1
    have hdr : dist (w.homogeneous_mem_span_of_degree_gt P n (a P) E) (w.homogeneous_mem_span_of_degree_gt P n (b P) E) ≤ r := by
      have h2 := hab P hP
      rw [← hd] at h2
      nlinarith [dist_nonneg (x := w.homogeneous_mem_span_of_degree_gt P n (a P) E) (y := w.homogeneous_mem_span_of_degree_gt P n (b P) E)]
    calc dist (w.A.map_105 P y) (w.homogeneous_mem_span_of_degree_gt P n (b P) E)
        ≤ dist (w.A.map_105 P y) (w.homogeneous_mem_span_of_degree_gt P n (a P) E) + dist (w.homogeneous_mem_span_of_degree_gt P n (a P) E) (w.homogeneous_mem_span_of_degree_gt P n (b P) E) :=
          dist_triangle _ _ _
      _ ≤ f P + r := add_le_add (hf P hP E hE) hdr

theorem FlatUltrafilterModel.prime_weight_estimate_1.scale_data_of_finite_set {w : FlatUltrafilterModel} {ω : indexed_polynomial_family_parameter_condition} {S : ℝ} {j n : ℕ} (hjn : j ≤ n)
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} (hst : prime_family_estimate ω S j a) {V : σ → characteristic_locus → ℤ} {B e : ℝ}
    (h : w.prime_weight_estimate_1 ω S j a V B e) : w.prime_weight_estimate_1 ω S n a V B e := by
  unfold FlatUltrafilterModel.prime_weight_estimate_1 FlatUltrafilterModel.prime_weight_estimate at h ⊢
  obtain ⟨y, f, hy, eq_zero_of_rat_mul_integral, pairing_sub_left, hf⟩ := h
  refine ⟨y, f, hy, eq_zero_of_rat_mul_integral, pairing_sub_left, fun P hP E hE => ?_⟩
  rw [FlatUltrafilterModel.homogeneous_span_truncate w P hjn (hst.1 P hP).1 hE.1]
  exact hf P hP _ (hE.dist_le_of_rare_residue_error hjn)

theorem FlatUltrafilterModel.prime_weight_estimate_1.eventually_plane_integral_estimate {w : FlatUltrafilterModel} {ω : indexed_polynomial_family_parameter_condition} {S G : ℝ} (hreg : UltrafilterScale ω S G) {j n : ℕ} (hjn : j ≤ n)
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {V : σ → characteristic_locus → ℤ} (ht : SublatticeShiftAndTailConditions ω S n a V) (hst : prime_family_estimate ω S j a) {B e : ℝ}
    (h : w.prime_weight_estimate_1 ω S n a V B e) : w.prime_weight_estimate_1 ω S j a V B (e + 1 / S) := by
  unfold FlatUltrafilterModel.prime_weight_estimate_1 FlatUltrafilterModel.prime_weight_estimate at h ⊢
  obtain ⟨y, f, hy, eq_zero_of_rat_mul_integral, pairing_sub_left, hf⟩ := h
  have hS : (100 : ℝ) ≤ S := hreg.1
  have hS0 : 0 < S := by linarith
  have h_le_6181 : S⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have h_loc_23816 : 0 ≤ S⁻¹ := inv_nonneg.mpr hS0.le
  have h_loc_24376 : S⁻¹ ≤ 100⁻¹ := inv_anti₀ (by norm_num) hS
  refine ⟨y, fun P => f P + 1 / S, hy, fun P => add_nonneg (eq_zero_of_rat_mul_integral P) (by positivity), ?_, fun P hP E hE => ?_⟩
  · simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, ω.sum_fiber_eq_sum_sigma, one_mul]
    linarith
  · obtain ⟨-, hcard, htP⟩ := ht
    obtain ⟨-, -, h_le_6114, H, hH⟩ := htP P hP
    have h_le_7456 := hH.dist_le_of_rare_residue_error (j := j) hjn
    have h_loc_21082 := hst.1 P hP
    have h1 : dist (w.A.map_105 P y) (w.homogeneous_mem_span_of_degree_gt P j (a P) (fun α o => dist_le_of_rare_residue_error (P : ℕ) j (H α o))) ≤ f P := by
      rw [← FlatUltrafilterModel.homogeneous_span_truncate w P hjn h_loc_21082.1 hH.1]
      exact hf P hP H hH
    have h_le_4907 : 0 ≤ local_component_lifting S := by unfold local_component_lifting; positivity
    have hτ1 : local_component_lifting S ≤ S⁻¹ := by unfold local_component_lifting; exact pow_le_of_le_one h_loc_23816 h_le_6181 (by norm_num)
    have h_le_110 : 0 ≤ Real.log P := Real.log_nonneg (by exact_mod_cast P.2.one_lt.le)
    have h_loc_1105 : (j : ℝ) * Real.log P ≤ S :=
      le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hjn) h_le_110) h_le_6114
    have eva_108 : ∀ α, thi_100 (fun o => dist_le_of_rare_residue_error (P : ℕ) j (H α o) ≠ E α o) ≤ local_component_lifting S + local_component_lifting S := fun α =>
      modular_event_bound.approximation_disagreement_bound ⟨uniformization_family h_le_7456.1 α, h_le_7456.2 α⟩ ⟨uniformization_family hE.1 α, hE.2 α⟩
    have h2 := FlatUltrafilterModel.weighted_residue_comparison w P h_loc_21082.1 h_loc_21082.2 h_le_7456.1 hE.1 (by linarith) (by linarith) eva_108
    have h_loc_8506 : 0 ≤ int_to_lex_product (local_component_lifting S + local_component_lifting S) (j * Real.log P) := Real.sqrt_nonneg _
    have h3 := scaled_entropy_error_le_inv_pow hS (by linarith) (by linarith : local_component_lifting S + local_component_lifting S ≤ 5 * local_component_lifting S)
      (mul_nonneg (Nat.cast_nonneg _) h_le_110) h_loc_1105
    have h4 : 4 * S * (Fintype.card σ : ℝ) * int_to_lex_product (local_component_lifting S + local_component_lifting S) (j * Real.log P) ≤
        4 * S * S * int_to_lex_product (local_component_lifting S + local_component_lifting S) (j * Real.log P) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcard (by positivity)) h_loc_8506
    have h5 : S⁻¹ ^ 4 ≤ 1 / S := by
      rw [one_div]; exact pow_le_of_le_one h_loc_23816 h_le_6181 (by norm_num)
    calc dist (w.A.map_105 P y) (w.homogeneous_mem_span_of_degree_gt P j (a P) E)
        ≤ dist (w.A.map_105 P y) (w.homogeneous_mem_span_of_degree_gt P j (a P) (fun α o => dist_le_of_rare_residue_error (P : ℕ) j (H α o))) +
          dist (w.homogeneous_mem_span_of_degree_gt P j (a P) (fun α o => dist_le_of_rare_residue_error (P : ℕ) j (H α o))) (w.homogeneous_mem_span_of_degree_gt P j (a P) E) :=
          dist_triangle _ _ _
      _ ≤ f P + 1 / S := by linarith

end com_125
