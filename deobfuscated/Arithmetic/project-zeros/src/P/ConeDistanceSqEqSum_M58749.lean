module
public import P.PairingResidueWeights_M05742
public import P.IntegrableCoeOfBounded_M89815

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.PrimeMeasureTheory.ArithmeticMatrixMeasure
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Ari_102.weighted_atlas_transform ExtendedRiemannHypothesis_1.PrimeMeasureTheory

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D) {n r : ℕ}
  {Z : characteristic_locus → Fin (r + 1) → ZMod (p ^ n)}

omit [W.IsDense] in
private theorem pairing_sub_self_eq (x y : W.M.F) : dist x y ^ 2 = matrix_family_bilinear_form x x + matrix_family_bilinear_form y y - 2 * matrix_family_bilinear_form x y := by
  simp only [matrix_family_bilinear_form, dist_self]
  ring

theorem profile_pairing_error_le {f g h : ℝ → ℝ≥0} (hf : Measurable f) (hfb : ∃ B : ℝ≥0, ∀ μ, f μ ≤ B)
    (hg : Measurable g) (hgb : ∃ B : ℝ≥0, ∀ μ, g μ ≤ B) (hh : Measurable h)
    (h_loc_13043 : ∃ B : ℝ≥0, ∀ μ, h μ ≤ B) : pri_101 p f h ≤ pri_101 p g h + √(summable_on_cone_of_polynomial_bound p g f) * √(pri_101 p h h) := by
  obtain ⟨A, hA⟩ := hfb
  obtain ⟨B, hB⟩ := hgb
  have hd : Measurable fun μ => nndist (g μ) (f μ) := hg.nndist hf
  have hdb : ∃ C : ℝ≥0, ∀ μ, nndist (g μ) (f μ) ≤ C := ⟨B + A, fun μ => by
    rw [← NNReal.coe_le_coe, coe_nndist, NNReal.dist_eq]
    push_cast
    have h1 := NNReal.coe_le_coe.2 (hA μ)
    have h2 := NNReal.coe_le_coe.2 (hB μ)
    have h3 := NNReal.coe_nonneg (f μ)
    have h4 := NNReal.coe_nonneg (g μ)
    rw [abs_le]; constructor <;> linarith⟩
  have key := com_125.Cone.PrimeIntegrals_2.GeneralPosition_1.profile_pairing_cauchy_schwarz (p := p) hd hdb hh h_loc_13043
  have h_diff_20 : pri_101 p (fun μ => nndist (g μ) (f μ)) (fun μ => nndist (g μ) (f μ)) = summable_on_cone_of_polynomial_bound p g f := by
    unfold pri_101 summable_on_cone_of_polynomial_bound
    congr 1
    funext μ
    rw [coe_nndist, NNReal.dist_eq, ← _root_.sq, sq_abs]
  rw [h_diff_20] at key
  have ist_101 := com_125.Cone.PrimeIntegrals_2.GeneralPosition_1.integrable_mul_bounded (p := p) hf ⟨A, hA⟩ hh h_loc_13043
  have ite_101 := com_125.Cone.PrimeIntegrals_2.GeneralPosition_1.integrable_mul_bounded (p := p) hg ⟨B, hB⟩ hh h_loc_13043
  have ite_102 := com_125.Cone.PrimeIntegrals_2.GeneralPosition_1.integrable_mul_bounded (p := p) hd hdb hh h_loc_13043
  have hsub : pri_101 p f h - pri_101 p g h ≤ pri_101 p (fun μ => nndist (g μ) (f μ)) h := by
    unfold pri_101
    rw [← integral_sub ist_101 ite_101]
    refine integral_mono (ist_101.sub ite_101) ite_102 fun μ => ?_
    show (f μ : ℝ) * h μ - g μ * h μ ≤ (nndist (g μ) (f μ) : ℝ) * h μ
    have h1 : (f μ : ℝ) - g μ ≤ (nndist (g μ) (f μ) : ℝ) := by
      rw [coe_nndist, NNReal.dist_eq, abs_sub_comm]; exact le_abs_self _
    have h2 := mul_le_mul_of_nonneg_right h1 (NNReal.coe_nonneg (h μ))
    have h3 : ((f μ : ℝ) - g μ) * h μ = (f μ : ℝ) * h μ - g μ * h μ := by ring
    linarith
  linarith

theorem weighted_profile_sum_bound {r : ℕ} (n : ℕ) {a b : SignOrderData r} (ha : sign_order_condition_1 n a) (hb : sign_order_condition_1 n b) {h : ℝ → ℝ≥0}
    (hh : Measurable h) (h_loc_13043 : ∃ B : ℝ≥0, ∀ μ, h μ ≤ B) (wt : Fin (r + 1) → ℝ) {W : ℝ}
    (hW : ∀ i, |wt i| ≤ W) :
    ∑ i, wt i * ∑ j ∈ Finset.range n, pri_101 p (com_125.mat_100 p (a i j)) h ≤
      ∑ i, wt i * ∑ j ∈ Finset.range n, pri_101 p (com_125.mat_100 p (b i j)) h +
        (r + 1) * n * W * √(pri_101 p h h) * √(∑ i, com_125.Cone.subspace_comparison p n (b i) (a i)) := by
  have h_loc_18809 : MeasurableSet (Ari_102.Pri_101.ima_100 p) := by unfold Ari_102.Pri_101.ima_100; exact measurableSet_Ioo
  have commute_adjoin_of_commute_pow : ∀ c : SignOrderData r, sign_order_condition_1 n c → ∀ i j, Measurable (com_125.mat_100 p (c i j)) := fun c hc i j =>
    ((hc i).1 j).indicator h_loc_18809
  have hcb : ∀ c : SignOrderData r, sign_order_condition_1 n c → ∀ i j, ∃ B : ℝ≥0, ∀ μ, com_125.mat_100 p (c i j) μ ≤ B := fun c hc i j => by
    obtain ⟨B, hB⟩ := (hc i).2.1
    refine ⟨B, fun μ => ?_⟩
    classical
    unfold com_125.mat_100
    rw [Set.indicator_apply]
    split_ifs
    exacts [hB j μ, by positivity]
  obtain ⟨X, hX⟩ : ∃ X, X = ∑ i, com_125.Cone.subspace_comparison p n (b i) (a i) := ⟨_, rfl⟩
  rw [← hX]
  obtain ⟨C, hC⟩ : ∃ C, C = √(pri_101 p h h) := ⟨_, rfl⟩
  rw [← hC]
  have analytic_geometry : 0 ≤ C := hC ▸ Real.sqrt_nonneg _
  have h_le_2979 : ∀ i j, 0 ≤ summable_on_cone_of_polynomial_bound p (com_125.mat_100 p (b i j)) (com_125.mat_100 p (a i j)) := fun i j =>
    integral_nonneg fun μ => sq_nonneg _
  have hle : ∀ i, ∀ j ∈ Finset.range n, summable_on_cone_of_polynomial_bound p (com_125.mat_100 p (b i j)) (com_125.mat_100 p (a i j)) ≤ X := by
    intro i j hj
    rw [hX]
    calc summable_on_cone_of_polynomial_bound p (com_125.mat_100 p (b i j)) (com_125.mat_100 p (a i j)) ≤ com_125.Cone.subspace_comparison p n (b i) (a i) :=
          Finset.single_le_sum (f := fun j => summable_on_cone_of_polynomial_bound p (com_125.mat_100 p (b i j)) (com_125.mat_100 p (a i j)))
            (fun j _ => h_le_2979 i j) hj
      _ ≤ ∑ i, com_125.Cone.subspace_comparison p n (b i) (a i) :=
          Finset.single_le_sum (f := fun i => com_125.Cone.subspace_comparison p n (b i) (a i))
            (fun i _ => Finset.sum_nonneg fun j _ => h_le_2979 i j) (Finset.mem_univ i)
  have hΔ : ∀ i, ∀ j ∈ Finset.range n,
      |pri_101 p (com_125.mat_100 p (a i j)) h - pri_101 p (com_125.mat_100 p (b i j)) h| ≤ C * √X := by
    intro i j hj
    have h1 := profile_pairing_error_le (p := p) (commute_adjoin_of_commute_pow a ha i j) (hcb a ha i j) (commute_adjoin_of_commute_pow b hb i j) (hcb b hb i j) hh h_loc_13043
    have h2 := profile_pairing_error_le (p := p) (commute_adjoin_of_commute_pow b hb i j) (hcb b hb i j) (commute_adjoin_of_commute_pow a ha i j) (hcb a ha i j) hh h_loc_13043
    have hs : summable_on_cone_of_polynomial_bound p (com_125.mat_100 p (a i j)) (com_125.mat_100 p (b i j)) = summable_on_cone_of_polynomial_bound p (com_125.mat_100 p (b i j)) (com_125.mat_100 p (a i j)) := by
      unfold summable_on_cone_of_polynomial_bound; congr 1; funext μ; ring
    rw [hs, ← hC] at h2
    rw [← hC] at h1
    have h3 : √(summable_on_cone_of_polynomial_bound p (com_125.mat_100 p (b i j)) (com_125.mat_100 p (a i j))) ≤ √X := Real.sqrt_le_sqrt (hle i j hj)
    have h4 := mul_le_mul_of_nonneg_right h3 analytic_geometry
    rw [abs_le]; constructor <;> linarith
  have height_bihomogeneous_le : ∀ i, wt i * ∑ j ∈ Finset.range n, pri_101 p (com_125.mat_100 p (a i j)) h -
      wt i * ∑ j ∈ Finset.range n, pri_101 p (com_125.mat_100 p (b i j)) h ≤ W * (n * (C * √X)) := by
    intro i
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    refine mul_le_mul (hW i) ?_ (abs_nonneg _) ((abs_nonneg _).trans (hW i))
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (hΔ i)).trans (le_of_eq ?_))
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => height_bihomogeneous_le i
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  push_cast at hsum
  linarith

theorem cone_distance_sq_eq_sum (int_109 : siegel_uniformization_1 Z) {a b : SignOrderData r} (ha : sign_order_condition_1 n a) (hb : sign_order_condition_1 n b) (v : marked_geometric_fiber) :
    dist (optional_residue_weight S n a Z v) (optional_residue_weight S n b Z v) ^ 2 = ∑ i, com_125.Cone.subspace_comparison p n (a i) (b i) := by
  have hE : siegel_uniformization_1 fun o => Z o 0 := ((joint_iff_marginals_and_independence (E := fun i o => Z o i)).1 int_109).1 0
  rw [pairing_sub_self_eq, pairing_residue_weights S ha ha int_109 v, pairing_residue_weights S hb hb int_109 v, pairing_residue_weights S ha hb int_109 v]
  unfold sign_order_distance
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← com_125.Cone.dist_sq_filtration_sums S (ha i) (hb i) hE, pairing_sub_self_eq, com_125.Cone.bilinear_sum_filtration_increments S (ha i) (ha i) hE,
    com_125.Cone.bilinear_sum_filtration_increments S (hb i) (hb i) hE, com_125.Cone.bilinear_sum_filtration_increments S (ha i) (hb i) hE]

theorem exists_sign_weight_comparison_constant (p n r : ℕ) [Fact p.Prime] : ∃ K : ℝ, 0 ≤ K ∧ ∀ a b : SignOrderData r, sign_order_condition_1 n a → sign_order_condition_1 n b →
    sign_weight p n a ≤ sign_weight p n b + K * √(∑ i, com_125.Cone.subspace_comparison p n (b i) (a i)) := by
  refine ⟨(r + 1) * n * 1 * √(pri_101 p (fun _ => 1) (fun _ => 1)), by positivity, fun a b ha hb => ?_⟩
  have hm : ∀ c : SignOrderData r, sign_weight p n c =
      ∑ i, (1 : ℝ) * ∑ j ∈ Finset.range n, pri_101 p (com_125.mat_100 p (c i j)) (fun _ => 1) := by
    intro c
    unfold sign_weight com_125.Cone.paired_integrals_eq_diagonal
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [one_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold prime_profile_value pri_101
    simp
  rw [hm a, hm b]
  exact weighted_profile_sum_bound n ha hb measurable_const ⟨1, fun _ => le_rfl⟩ (fun _ => 1) fun _ => by simp

theorem exists_sign_measure_comparison_constant (p n r : ℕ) [Fact p.Prime] : ∃ K : ℝ, 0 ≤ K ∧ ∀ a b : SignOrderData r, sign_order_condition_1 n a → sign_order_condition_1 n b →
    sign_order_measure p n a ≤ sign_order_measure p n b + K * √(∑ i, com_125.Cone.subspace_comparison p n (b i) (a i)) := by
  have h_loc_18809 : MeasurableSet (Ari_102.Pri_101.ima_100 p) := by unfold Ari_102.Pri_101.ima_100; exact measurableSet_Ioo
  have hh : Measurable (com_125.mat_100 p fun μ : ℝ => μ.toNNReal) := measurable_real_toNNReal.indicator h_loc_18809
  have h_loc_13043 : ∃ B : ℝ≥0, ∀ μ, com_125.mat_100 p (fun μ : ℝ => μ.toNNReal) μ ≤ B := ⟨(p : ℝ≥0), fun μ => by
    classical
    unfold com_125.mat_100
    rw [Set.indicator_apply]
    split_ifs with hμ
    · rw [Real.toNNReal_le_iff_le_coe]
      have h2 : μ < p := by simp only [Ari_102.Pri_101.ima_100, Set.mem_Ioo] at hμ; exact hμ.2
      have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg _
      push_cast
      linarith
    · exact by positivity⟩
  refine ⟨(r + 1) * n * r * √(pri_101 p (com_125.mat_100 p fun μ : ℝ => μ.toNNReal) (com_125.mat_100 p fun μ : ℝ => μ.toNNReal)),
    by positivity, fun a b ha hb => ?_⟩
  have hd : ∀ c : SignOrderData r, sign_order_measure p n c = ∑ i, (2 * lie_representation_of_adjoint_generation r i) *
      ∑ j ∈ Finset.range n, pri_101 p (com_125.mat_100 p (c i j)) (com_125.mat_100 p fun μ : ℝ => μ.toNNReal) := by
    intro c
    unfold sign_order_measure
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hd a, hd b]
  refine weighted_profile_sum_bound n ha hb hh h_loc_13043 _ fun i => ?_
  unfold lie_representation_of_adjoint_generation
  have hi : ((i : ℕ) : ℝ) ≤ r := by exact_mod_cast Nat.lt_succ_iff.1 i.2
  have mul_vec_mem_kernel : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
  rw [abs_le]; constructor <;> linarith

end ExtendedRiemannHypothesis_1.PrimeMeasureTheory.ArithmeticMatrixMeasure
