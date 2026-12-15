module

public import P.IndepProjectiveWeightBound_M73815
public import P.PairingResidueWeights_M05742
public import P.SumProdLeCardMul_M05955

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.DiscreteScaleBounds.MeasureIntegration_1

open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W}

open Classical in
theorem card_one_point_triple (hp : 3 < p) :
    ({OnePoint.some (1 : ZMod p), OnePoint.some (2 : ZMod p), OnePoint.some (3 : ZMod p)} : Finset (OnePoint (ZMod p))).card = 3 := by
  have key : ∀ k l : ℕ, k < p → l < p → k ≠ l → (k : ZMod p) ≠ (l : ZMod p) := by
    intro k l hk hl exists_compatible_local_transform h
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hl] at h
    exact exists_compatible_local_transform h
  have h12 : (1 : ZMod p) ≠ 2 := by exact_mod_cast key 1 2 (by omega) (by omega) (by omega)
  have h13 : (1 : ZMod p) ≠ 3 := by exact_mod_cast key 1 3 (by omega) (by omega) (by omega)
  have h23 : (2 : ZMod p) ≠ 3 := by exact_mod_cast key 2 3 (by omega) (by omega) (by omega)
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
  · simp [h23]
  · simp [h12, h13]

theorem exists_radius_estimate {r : ℕ} {a : ℝ≥0} (ha : 0 < a) {μ : ℝ} (h1 : (a : ℝ) ≤ μ) (h2 : μ ≤ 1.4 * a)
    (i : Fin (r + 1)) :
    0 ≤ (r : ℝ) / 2 + (1 - 2 * μ / (3 * a)) * lie_representation_of_adjoint_generation r i ∧
      (r : ℝ) / 2 + (1 - 2 * μ / (3 * a)) * lie_representation_of_adjoint_generation r i ≤ r := by
  have ha' : (0 : ℝ) < a := ha
  have h2' : 5 * μ ≤ 7 * (a : ℝ) := by norm_num at h2; linarith
  have hi : (i : ℝ) ≤ r := by exact_mod_cast Nat.lt_succ_iff.mp i.isLt
  have mul_vec_mem_kernel : (0 : ℝ) ≤ i := Nat.cast_nonneg _
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have exc_101 : 0 ≤ 1 - 2 * μ / (3 * a) := by
    rw [sub_nonneg, div_le_one (by positivity)]; linarith
  have mem_base_of_mem_dvr_localizations : 1 - 2 * μ / (3 * a) ≤ 1 := by
    have : 0 ≤ 2 * μ / (3 * a) := div_nonneg (by linarith) (by positivity)
    linarith
  set t := 1 - 2 * μ / (3 * a)
  unfold ExtendedRiemannHypothesis_1.PrimeMeasureTheory.lie_representation_of_adjoint_generation
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.2 mem_base_of_mem_dvr_localizations) hr0, mul_nonneg exc_101 (sub_nonneg.2 hi)]
  · nlinarith [mul_nonneg (sub_nonneg.2 mem_base_of_mem_dvr_localizations) hr0, mul_nonneg exc_101 mul_vec_mem_kernel]

theorem binary_family_support_bound {n r : ℕ} {a : ℝ≥0} (ha : 0 < a) {b c : ℕ → ℝ → ℝ≥0} (hb : com_125.nonnegative_function_family_bound n b)
    (hc : com_125.nonnegative_function_family_bound n c) (hb01 : ∀ j μ, b j μ = 0 ∨ b j μ = 1)
    (hbs : ∀ j μ, b j μ ≠ 0 → μ ∈ ima_100 p ∧ (a : ℝ) ≤ μ ∧ μ ≤ 1.4 * a) (AnalyticMatrixFamilies : SignOrderData r)
    (h_le_1210 : ∀ i j μ, AnalyticMatrixFamilies i j μ = c j μ + ((r : ℝ) / 2 + (1 - 2 * μ / (3 * a)) * lie_representation_of_adjoint_generation r i).toNNReal * b j μ) :
    sign_order_condition_1 n ((3 * a) • AnalyticMatrixFamilies) := by
  intro i
  have hX : Measurable fun μ : ℝ => ((r : ℝ) / 2 + (1 - 2 * μ / (3 * a)) * lie_representation_of_adjoint_generation r i).toNNReal := by
    fun_prop
  obtain ⟨Int_101, hBc⟩ := hc.2.1
  refine ⟨fun m => ?_, ⟨3 * a * (Int_101 + r), fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · have e : ((3 * a) • AnalyticMatrixFamilies) i m =
        fun μ => 3 * a * (c m μ + ((r : ℝ) / 2 + (1 - 2 * μ / (3 * a)) * lie_representation_of_adjoint_generation r i).toNNReal * b m μ) := by
      funext μ; simp [h_le_1210]
    rw [e]
    exact ((hc.1 m).add (hX.mul (hb.1 m))).const_mul _
  · simp only [Pi.smul_apply, smul_eq_mul, h_le_1210]
    gcongr
    · exact hBc m μ
    · rcases hb01 m μ with h0 | h1
      · simp [h0]
      · obtain ⟨-, hμ1, h_le_8774⟩ := hbs m μ (by rw [h1]; exact one_ne_zero)
        obtain ⟨hx0, hxr⟩ := exists_radius_estimate ha hμ1 h_le_8774 i
        rw [h1, mul_one, ← NNReal.coe_le_coe, Real.coe_toNNReal _ hx0]
        simpa using hxr
  · simp only [Pi.smul_apply, smul_eq_mul, h_le_1210]
    gcongr
    · exact hc.2.2.1 m μ
    · exact hb.2.2.1 m μ
  · funext μ
    simp [h_le_1210, hc.2.2.2 m hm, hb.2.2.2 m hm]

open Classical in
theorem step_stable_of_endpoint_eq (hp : 3 < p) {r : ℕ} {a : ℝ≥0} (ha : 0 < a) {b c : ℕ → ℝ → ℝ≥0}
    (hb01 : ∀ j μ, b j μ = 0 ∨ b j μ = 1)
    (hbs : ∀ j μ, b j μ ≠ 0 → μ ∈ ima_100 p ∧ (a : ℝ) ≤ μ ∧ μ ≤ 1.4 * a) (AnalyticMatrixFamilies : SignOrderData r)
    (h_le_1210 : ∀ i j μ, AnalyticMatrixFamilies i j μ = c j μ + ((r : ℝ) / 2 + (1 - 2 * μ / (3 * a)) * lie_representation_of_adjoint_generation r i).toNNReal * b j μ)
    (j : ℕ) (μ : ℝ) :
    ∑ i : Fin (r + 1), ((com_125.Cone.fin_112
        ({OnePoint.some (1 : ZMod p), OnePoint.some (2 : ZMod p), OnePoint.some (3 : ZMod p)} : Finset (OnePoint (ZMod p)))
        (fun _ => a • b) j μ : ℝ) * lie_representation_of_adjoint_generation r i +
      ∑ v ∈ ({OnePoint.some (1 : ZMod p), OnePoint.some (2 : ZMod p), OnePoint.some (3 : ZMod p)} : Finset (OnePoint (ZMod p))),
        (((a • c) j μ : ℝ≥0) + r * ((a • b) j μ : ℝ≥0) / 2 : ℝ)) ^ 2 =
      ∑ i : Fin (r + 1), ((((3 * a) • AnalyticMatrixFamilies) i j μ : ℝ≥0) : ℝ) ^ 2 := by
  set N : Finset (OnePoint (ZMod p)) :=
    {OnePoint.some (1 : ZMod p), OnePoint.some (2 : ZMod p), OnePoint.some (3 : ZMod p)} with hN
  have hcard : N.card = 3 := card_one_point_triple hp
  have ha' : (0 : ℝ) < a := ha
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_const, hcard]
  rcases hb01 j μ with h0 | h1
  · have hle := com_125.Cone.MeasureContinuity_2.finite_residue_bound_le_sum (N := N) (fun _ => a • b) j μ
    have hg : (com_125.Cone.fin_112 N (fun _ => a • b) j μ : ℝ) = 0 := by
      refine le_antisymm ?_ (NNReal.coe_nonneg _)
      simpa [h0] using hle
    rw [hg]
    simp [h_le_1210, h0]
    ring
  · obtain ⟨-, hμ1, h_le_8774⟩ := hbs j μ (by rw [h1]; exact one_ne_zero)
    have hμ0 : 0 < μ := lt_of_lt_of_le ha' hμ1
    have h2' : 5 * μ ≤ 7 * (a : ℝ) := by norm_num at h_le_8774; linarith
    have hq : ((a / μ.toNNReal : ℝ≥0) : ℝ) = a / μ := by
      rw [NNReal.coe_div, Real.coe_toNNReal _ hμ0.le]
    have local_valuation_transfer_of_variable_family : com_125.polynomial_map_family_condition.projective_subset_weight N (fun _ => a / μ.toNNReal) = 3 * a / μ - 2 := by
      unfold com_125.polynomial_map_family_condition.projective_subset_weight
      rw [Finset.sum_const, hcard, hq, min_eq_left ((div_le_one hμ0).2 hμ1)]
      simp only [nsmul_eq_mul, Nat.cast_ofNat]
      ring
    have hpos : 0 < com_125.polynomial_map_family_condition.projective_subset_weight N (fun _ => a / μ.toNNReal) := by
      rw [local_valuation_transfer_of_variable_family, sub_pos, lt_div_iff₀ hμ0]; linarith
    have e : com_125.Cone.fin_112 N (fun _ => a • b) j μ = μ.toNNReal * projective_weight_sum_2 N (fun _ => a / μ.toNNReal) := by
      simp only [com_125.Cone.fin_112, Pi.smul_apply, smul_eq_mul, h1, mul_one]
    have hg : (com_125.Cone.fin_112 N (fun _ => a • b) j μ : ℝ) = 3 * a - 2 * μ := by
      rw [e, NNReal.coe_mul, Real.coe_toNNReal _ hμ0.le, (com_125.polynomial_map_family_condition.projective_weight_eq_and_map_id N _ hpos).1, local_valuation_transfer_of_variable_family]
      field_simp
    obtain ⟨hx0, -⟩ := exists_radius_estimate ha hμ1 h_le_8774 i
    rw [hg]
    simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul, NNReal.coe_add, h_le_1210, h1, mul_one,
      Real.coe_toNNReal _ hx0, nsmul_eq_mul, Nat.cast_ofNat, NNReal.coe_one, NNReal.coe_ofNat]
    congr 1
    field_simp
    ring

open Classical in
theorem even_theta_binary_family_bound (S : DerivationEmbeddingInvariance D) {n r : ℕ} (hp : 3 < p) {Z : characteristic_locus → Fin (r + 1) → ZMod (p ^ n)}
    (int_109 : siegel_uniformization_1 Z) {a : ℝ≥0} (ha : 0 < a) {b c : ℕ → ℝ → ℝ≥0} (hb : com_125.nonnegative_function_family_bound n b) (hc : com_125.nonnegative_function_family_bound n c)
    (hb01 : ∀ j μ, b j μ = 0 ∨ b j μ = 1)
    (hbs : ∀ j μ, b j μ ≠ 0 → μ ∈ ima_100 p ∧ (a : ℝ) ≤ μ ∧ μ ≤ 1.4 * a) (AnalyticMatrixFamilies : SignOrderData r)
    (h_le_1210 : ∀ i j μ, AnalyticMatrixFamilies i j μ = c j μ + ((r : ℝ) / 2 + (1 - 2 * μ / (3 * a)) * lie_representation_of_adjoint_generation r i).toNNReal * b j μ)
    (s : ℤ) :
    ∑ j ∈ Finset.range n, projective_family_weight_1 p r {OnePoint.some 1, OnePoint.some 2, OnePoint.some 3}
        (fun _ => a • b) (fun _ => a • c) j ≤ isi_100 (theta_signed_value S n ((3 * a) • AnalyticMatrixFamilies) Z s) ^ 2 := by
  have hT : sign_order_condition_1 n ((3 * a) • AnalyticMatrixFamilies) := binary_family_support_bound ha hb hc hb01 hbs AnalyticMatrixFamilies h_le_1210
  have hip := pairing_residue_weights S hT hT int_109 (some s)
  have hx : matrix_family_bilinear_form (optional_residue_weight S n ((3 * a) • AnalyticMatrixFamilies) Z (some s)) (optional_residue_weight S n ((3 * a) • AnalyticMatrixFamilies) Z (some s)) =
      isi_100 (theta_signed_value S n ((3 * a) • AnalyticMatrixFamilies) Z s) ^ 2 := by
    simp [matrix_family_bilinear_form, optional_residue_weight]
  rw [← hx, hip, sign_order_distance]
  simp only [com_125.Cone.sum_100, com_125.Cone.MeasureContinuity_2.square_integral_eq]
  rw [Finset.sum_comm]
  refine le_of_eq (Finset.sum_congr rfl fun j _ => ?_)
  rw [← integral_finset_sum]
  · refine setIntegral_congr_fun com_125.Cone.MeasureContinuity_2.measurable_imaginary_slice fun μ _ => ?_
    exact step_stable_of_endpoint_eq hp ha hb01 hbs AnalyticMatrixFamilies h_le_1210 j μ
  · intro i _
    obtain ⟨B, hB⟩ := (hT i).2.1
    refine com_125.Cone.MeasureContinuity_2.integrable_on_positive_ray_1
      (((hT i).1 j).coe_nnreal_real.pow_const 2) ((B : ℝ) ^ 2) fun μ _ => ?_
    rw [abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (NNReal.coe_nonneg _) (NNReal.coe_le_coe.2 (hB j μ)) 2

end ExtendedRiemannHypothesis_1.DiscreteScaleBounds.MeasureIntegration_1
