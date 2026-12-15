module
public import P.MeasurableSetBoundedAdjointIndices_M85189
public import P.BoundedThetaMeasureWitness_M80052
public import P.PairingResidueWeights_M05742
public import P.SignOrderSmulOfBounds_M65160
public import P.InnerProductBoundAdd_M21425
public import P.ProjectiveLineMapCondition_M33943
import P.InterpolantZero_M44058
import P.FinitePointModificationCongr_M12300

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.PrimePolynomialMeasure.ContinuousIntegrals_1

open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Had_100 weighted_atlas_transform ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.DiscreteScaleBounds ExtendedRiemannHypothesis_1.PrimePolynomialMeasure

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D) {r n : ℕ}
  {Z : characteristic_locus → Fin (r + 1) → ZMod (p ^ n)}

private theorem sum_pairing_le_place_pairing (N : Finset (OnePoint (ZMod p))) (z : OnePoint (ZMod p) → W.M.F)
    (s : OnePoint (ZMod p)) (u : W.M.F) : ∑ v ∈ N, matrix_family_bilinear_form (z v) u ≤ matrix_family_bilinear_form (real_place_factor p N z s) u := by
  have h := sum_pairing_le_modified_pairing p (N.map (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p)) (fun v => z (Function.invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) v))
    (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p s) u
  rw [Finset.sum_map] at h
  simpa only [ContinuousMeasureTheory_1.inv_fun_apply_projective_lift, real_place_factor] using h

private theorem nonnegative_family_of_degree_le {Gen_100 : ℕ} {b : ℕ → ℝ → ℝ≥0} (hb : com_125.nonnegative_function_family_bound Gen_100 b) (h_loc_6066 : Gen_100 ≤ n) :
    com_125.nonnegative_function_family_bound n b :=
  ⟨hb.1, hb.2.1, hb.2.2.1, fun m hm => hb.2.2.2 m (h_loc_6066.trans hm)⟩

private theorem reversed_sign_weight_product (a : ℝ≥0) (lo : ℝ) (b c : ℕ → ℝ → ℝ≥0) (B : Set ℝ)
    (i : Fin (r + 1)) (j : ℕ) (μ : ℝ) :
    (((a • sign_order_of_bounds r b c) i j μ + (a • sign_order_of_bounds r b c) (Fin.rev i) j μ : ℝ≥0) : ℝ) *
        (sign_order_data_of_bound_families r (a : ℝ) lo b c B i j μ : ℝ) =
      2 / 3 * ((sign_order_data_of_bound_families r (a : ℝ) lo b c B i j μ : ℝ) * (sign_order_data_of_bound_families r (a : ℝ) lo b c B i j μ : ℝ)) := by
  have hi : (i : ℕ) ≤ r := Nat.lt_succ_iff.mp i.isLt
  have wed_100 : r - ((Fin.rev i : Fin (r + 1)) : ℕ) = i := by rw [Fin.val_rev]; omega
  simp only [sign_order_data_of_bound_families, sign_order_of_bounds, Pi.smul_apply, smul_eq_mul, wed_100]
  by_cases h : μ ∈ scale_set_transform (a : ℝ) lo B
  · rw [Set.indicator_of_mem h, Real.coe_toNNReal _ (by positivity)]
    simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_natCast, Nat.cast_sub hi]
    ring
  · simp [Set.indicator_of_notMem h]

private theorem sign_order_inner_product_bound {a : ℝ≥0} {lo : ℝ} {b c : ℕ → ℝ → ℝ≥0} {B : Set ℝ}
    (hA : sign_order_condition_1 n (a • sign_order_of_bounds r b c)) (hK : sign_order_condition_1 n (sign_order_data_of_bound_families r (a : ℝ) lo b c B)) (i : Fin (r + 1)) :
    com_125.Cone.sum_100 p n ((a • sign_order_of_bounds r b c) i) (sign_order_data_of_bound_families r (a : ℝ) lo b c B i) +
        com_125.Cone.sum_100 p n ((a • sign_order_of_bounds r b c) (Fin.rev i)) (sign_order_data_of_bound_families r (a : ℝ) lo b c B i) =
      2 / 3 * com_125.Cone.sum_100 p n (sign_order_data_of_bound_families r (a : ℝ) lo b c B i) (sign_order_data_of_bound_families r (a : ℝ) lo b c B i) := by
  rw [← com_125.inner_product_bound_add (hA i) (hA (Fin.rev i)) (hK i)]
  unfold com_125.Cone.sum_100
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold pri_101
  rw [← integral_const_mul]
  congr 1
  funext μ
  unfold com_125.mat_100
  by_cases hμ : μ ∈ ima_100 p
  · simp only [Set.indicator_of_mem hμ]
    exact reversed_sign_weight_product a lo b c B i j μ
  · simp [Set.indicator_of_notMem hμ]

private theorem sign_order_distance_eq {a : ℝ≥0} {lo : ℝ} {b c : ℕ → ℝ → ℝ≥0} {B : Set ℝ}
    (hA : sign_order_condition_1 n (a • sign_order_of_bounds r b c)) (hK : sign_order_condition_1 n (sign_order_data_of_bound_families r (a : ℝ) lo b c B)) :
    3 * sign_order_distance p n (a • sign_order_of_bounds r b c) (sign_order_data_of_bound_families r (a : ℝ) lo b c B) =
      sign_order_distance p n (sign_order_data_of_bound_families r (a : ℝ) lo b c B) (sign_order_data_of_bound_families r (a : ℝ) lo b c B) := by
  unfold sign_order_distance
  have h_loc_12697 : ∑ i, com_125.Cone.sum_100 p n ((a • sign_order_of_bounds r b c) (Fin.rev i)) (sign_order_data_of_bound_families r (a : ℝ) lo b c B i) =
      ∑ i, com_125.Cone.sum_100 p n ((a • sign_order_of_bounds r b c) i) (sign_order_data_of_bound_families r (a : ℝ) lo b c B i) :=
    Equiv.sum_comp Fin.revPerm fun i => com_125.Cone.sum_100 p n ((a • sign_order_of_bounds r b c) i) (sign_order_data_of_bound_families r (a : ℝ) lo b c B i)
  have hsum := Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) => sign_order_inner_product_bound (p := p) hA hK i
  rw [Finset.sum_add_distrib, h_loc_12697, ← Finset.mul_sum] at hsum
  linarith

theorem marked_fiber_section_comparison (hW : com_125.pri_102) (hn : 1 ≤ n) (hp : 7 ≤ p) (hrp : r < p) (L : Non_100 p n)
    {N : Finset (OnePoint (ZMod p))} (hN : N.card = 3) (ℓ : OnePoint (ZMod p) → marked_geometric_fiber)
    (hℓ : ∀ v, (ℓ v).exists_multiple_of_eigenvalue_mem p = v) {Δ : Type} {Z' : characteristic_locus → Δ} {y : OnePoint (ZMod p) → W.M.F}
    (hy : ∀ v ∈ N, bou_100 Z' (y v)) (int_109 : siegel_uniformization_1 Z) (h_loc_13163 : Indep Z Z') {B : Set ℝ} (hB : profile_set_condition L B) (s : marked_geometric_fiber) :
    isi_100 (optional_residue_weight S n (sign_order_data_of_bound_families r L.a L.lo L.b L.c B) Z s) ^ 2 ≤
      matrix_family_bilinear_form (marked_projective_value S L r N ℓ y Z s) (optional_residue_weight S n (sign_order_data_of_bound_families r L.a L.lo L.b L.c B) Z s) := by
  have hK : sign_order_condition_1 n (sign_order_data_of_bound_families r L.a L.lo L.b L.c B) := sign_order_of_measurable L hB.1
  have hA : sign_order_condition_1 n (L.a • sign_order_of_bounds r L.b L.c) :=
    PrimeModulus_1.sign_order_smul_of_bounds L.a (nonnegative_family_of_degree_le L.nonnegative_family_bound_at_b L.generation_degree_le) (nonnegative_family_of_degree_le L.nonnegative_family_bound_at_c L.generation_degree_le)
  have hu : ∀ v, optional_residue_weight S n (sign_order_data_of_bound_families r L.a L.lo L.b L.c B) Z s = optional_residue_weight S n (sign_order_data_of_bound_families r L.a L.lo L.b L.c B) Z (ℓ v) :=
    fun v => (residue_weight_eq_of_constant_order S hK (fun _ => rfl) int_109 s).trans (residue_weight_eq_of_constant_order S hK (fun _ => rfl) int_109 (ℓ v)).symm
  have h_loc_5629 : ∀ v ∈ N, sign_order_distance p n (L.a • sign_order_of_bounds r L.b L.c) (sign_order_data_of_bound_families r L.a L.lo L.b L.c B) ≤
      matrix_family_bilinear_form (optional_residue_weight S n (L.a • sign_order_of_bounds r L.b L.c) Z (ℓ v) ⊞₂ y v) (optional_residue_weight S n (sign_order_data_of_bound_families r L.a L.lo L.b L.c B) Z s) := by
    intro v wed_100
    have h0 : matrix_family_bilinear_form (optional_residue_weight S n (sign_order_data_of_bound_families r L.a L.lo L.b L.c B) Z s) (y v) = 0 :=
      bilinear_form_eq_zero_of_indep h_loc_13163 (residue_weight_mem_polar_cone S hK int_109 s) (bounded_optional_residue_weight S hK int_109 s) (hy v wed_100)
    have hg : matrix_family_bilinear_form (optional_residue_weight S n (sign_order_data_of_bound_families r L.a L.lo L.b L.c B) Z s) (optional_residue_weight S n (L.a • sign_order_of_bounds r L.b L.c) Z (ℓ v)) =
        sign_order_distance p n (L.a • sign_order_of_bounds r L.b L.c) (sign_order_data_of_bound_families r L.a L.lo L.b L.c B) := by
      rw [matrix_family_pairing_comm, hu v]
      exact pairing_residue_weights S hA hK int_109 (ℓ v)
    have hb := pairing_box_add_of_opposite (optional_residue_weight S n (sign_order_data_of_bound_families r L.a L.lo L.b L.c B) Z s) (optional_residue_weight S n (L.a • sign_order_of_bounds r L.b L.c) Z (ℓ v)) (y v)
    rw [matrix_family_pairing_comm]
    linarith
  have hsum := sum_pairing_le_place_pairing N (fun v => optional_residue_weight S n (L.a • sign_order_of_bounds r L.b L.c) Z (ℓ v) ⊞₂ y v) (s.exists_multiple_of_eigenvalue_mem p)
    (optional_residue_weight S n (sign_order_data_of_bound_families r L.a L.lo L.b L.c B) Z s)
  have hle := Finset.sum_le_sum h_loc_5629
  rw [Finset.sum_const, hN, nsmul_eq_mul] at hle
  have h_loc_6445 : isi_100 (optional_residue_weight S n (sign_order_data_of_bound_families r L.a L.lo L.b L.c B) Z s) ^ 2 =
      sign_order_distance p n (sign_order_data_of_bound_families r L.a L.lo L.b L.c B) (sign_order_data_of_bound_families r L.a L.lo L.b L.c B) := by
    rw [← pairing_self_eq_norm_sq]
    exact pairing_residue_weights S hK hK int_109 s
  have h3 := sign_order_distance_eq (p := p) hA hK
  have hL : marked_projective_value S L r N ℓ y Z s =
      real_place_factor p N (fun v => optional_residue_weight S n (L.a • sign_order_of_bounds r L.b L.c) Z (ℓ v) ⊞₂ y v) (s.exists_multiple_of_eigenvalue_mem p) := rfl
  rw [hL, h_loc_6445]
  push_cast at hle
  linarith

end ExtendedRiemannHypothesis_1.PrimePolynomialMeasure.ContinuousIntegrals_1
