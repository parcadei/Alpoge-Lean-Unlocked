module
public import P.ExistsMultipleOfEigenvalueMem_M18644
public import P.AffineRelationSystem_M23717
public import P.SignOrderOfOpen_M39789
public import P.PairingResidueWeights_M05742
public import P.FamilyBoundNsmul_M34526

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.PrimeMeasureTheory
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Had_100 weighted_atlas_transform

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D) {r n : ℕ}
  {Z : characteristic_locus → Fin (r + 1) → ZMod (p ^ n)}

open Classical in
def signed_marked_fiber_field (U : Set ℝ) (a : SignOrderData r) (Z : characteristic_locus → Fin (r + 1) → ZMod (p ^ n)) (v₁ v₂ : OnePoint (ZMod p))
    (ℓ : OnePoint (ZMod p) → marked_geometric_fiber) (v : OnePoint (ZMod p)) : W.M.F :=
  if v = v₁ ∨ v = v₂ then optional_residue_weight S n (sign_order_data r n (recursive_weight_bound U)) Z (ℓ v) else optional_residue_weight S n a Z (ℓ v)

open Classical in
theorem prime_sign_relation_bound (hW : com_125.pri_102) (hn : 1 ≤ n) (int_109 : siegel_uniformization_1 Z) {U : Set ℝ} (hUo : IsOpen U)
    (hUI : U ⊆ ima_100 p) {lam : ℝ≥0} (h_arg_3063 : AffineRelationSystem p (recursive_weight_bound U) lam) {a : SignOrderData r} (ha : sign_order_condition_1 n a)
    (haI : prime_sign_condition p a) (h_le_4758 : sign_order_weight_condition p (fun μ => μ.toNNReal) a) (haU : ∀ i j, ∀ μ ∉ U, a i j μ = 0)
    {v₁ v₂ : OnePoint (ZMod p)} (h₁₂ : v₁ ≠ v₂) {K : Finset (OnePoint (ZMod p))} (h₁ : v₁ ∉ K)
    (h₂ : v₂ ∉ K) (ℓ : OnePoint (ZMod p) → marked_geometric_fiber) (hℓ : ∀ v, (ℓ v).exists_multiple_of_eigenvalue_mem p = v) (s : OnePoint (ZMod p)) :
    real_place_factor p (insert v₁ (insert v₂ K)) (signed_marked_fiber_field S U a Z v₁ v₂ ℓ) s =
      (K.card : ℝ≥0) • optional_residue_weight S n a Z (ℓ s) ⊞₂ theta_signed_value S n (bounded_evaluation_span r n (recursive_weight_bound U)) Z 0 := by
  set A := optional_residue_weight S n a Z (ℓ s) with hA
  set V := theta_signed_value S n (bounded_evaluation_span r n (recursive_weight_bound U)) Z 0 with hV
  set κ : ℝ≥0 := (K.card : ℝ≥0) with hκ
  have h_loc_12557 : (κ : ℝ) = K.card := by simp [hκ]
  have h_loc_6445 : ∀ u : marked_geometric_fiber, isi_100 (optional_residue_weight S n a Z u) = isi_100 A := by
    intro u
    have h1 := pairing_residue_weights S ha ha int_109 u
    have h2 := pairing_residue_weights S ha ha int_109 (ℓ s)
    rw [pairing_self_eq_norm_sq] at h1 h2
    exact (pow_left_inj₀ (matrix_norm_nonneg _) (matrix_norm_nonneg _) two_ne_zero).mp (h1.trans h2.symm)
  have hm₁ : v₁ ∉ insert v₂ K := by simp [h₁₂, h₁]
  have hd : dist (real_place_factor p (insert v₁ (insert v₂ K)) (signed_marked_fiber_field S U a Z v₁ v₂ ℓ) s) V ≤ (κ : ℝ) * isi_100 A := by
    have hP := PrimeMeasure.affine_relation_two_points S hW hn int_109 hUo hUI h_arg_3063 h₁₂ h₁ h₂ ℓ hℓ s
    rw [← hV] at hP
    rw [← hP]
    refine (Ari_102.PrimeLocalAnalysis.ContinuousMeasureTheory_1.dist_place_factor_le_sum _ _).trans ?_
    rw [Finset.sum_insert hm₁, Finset.sum_insert h₂]
    have e1 : dist (signed_marked_fiber_field S U a Z v₁ v₂ ℓ v₁) (PrimeMeasure.interval_field_element S U Z v₁ v₂ ℓ v₁) = 0 := by
      simp [signed_marked_fiber_field, PrimeMeasure.interval_field_element]
    have e2 : dist (signed_marked_fiber_field S U a Z v₁ v₂ ℓ v₂) (PrimeMeasure.interval_field_element S U Z v₁ v₂ ℓ v₂) = 0 := by
      simp [signed_marked_fiber_field, PrimeMeasure.interval_field_element]
    have spe_100 : ∑ v ∈ K, dist (signed_marked_fiber_field S U a Z v₁ v₂ ℓ v) (PrimeMeasure.interval_field_element S U Z v₁ v₂ ℓ v) =
        ∑ _v ∈ K, isi_100 A := by
      refine Finset.sum_congr rfl fun v wed_100 => ?_
      have hv1 : v ≠ v₁ := fun e => h₁ (e ▸ wed_100)
      have polynomial_span_condition_holds : v ≠ v₂ := fun e => h₂ (e ▸ wed_100)
      simp only [signed_marked_fiber_field, PrimeMeasure.interval_field_element, hv1, polynomial_span_condition_holds, or_self, if_false]
      exact h_loc_6445 (ℓ v)
    rw [e1, e2, spe_100, Finset.sum_const, nsmul_eq_mul, h_loc_12557]
    simp
  have hei_109 : (K.card : ℝ) * isi_100 A ^ 2 + matrix_family_bilinear_form V A ≤
      matrix_family_bilinear_form (real_place_factor p (insert v₁ (insert v₂ K)) (signed_marked_fiber_field S U a Z v₁ v₂ ℓ) s) A :=
    PrimeMeasure.prime_sign_residue_weight_bound S hW hn int_109 hUo hUI h_arg_3063 ha haI h_le_4758 haU h₁₂ h₁ h₂ ℓ hℓ s
  set h := real_place_factor p (insert v₁ (insert v₂ K)) (signed_marked_fiber_field S U a Z v₁ v₂ ℓ) s with hh
  have h_loc_20135 : (κ : ℝ) * matrix_family_bilinear_form h A + matrix_family_bilinear_form h V ≤ matrix_family_bilinear_form h (κ • A ⊞₂ V) := by
    have h1 := MetricCone.pairing_box_add_of_opposite h (κ • A) V
    have e : matrix_family_bilinear_form h (κ • A) = κ * matrix_family_bilinear_form h A := by
      have h2 := MetricCone.bilinear_form_smul_invariant 1 κ h A
      rwa [one_smul, NNReal.coe_one, one_mul] at h2
    linarith
  have h_loc_752 : matrix_family_bilinear_form (κ • A) V = κ * matrix_family_bilinear_form A V := by
    have h2 := MetricCone.bilinear_form_smul_invariant κ 1 A V
    rwa [one_smul, NNReal.coe_one, mul_one] at h2
  have h_le_7552 : dist h V ^ 2 ≤ ((κ : ℝ) * isi_100 A) ^ 2 := pow_le_pow_left₀ dist_nonneg hd 2
  rw [MetricCone.dist_sq_eq_symm_integral] at h_le_7552
  have hc := MetricCone.matrix_family_pairing_comm V A
  have h_loc_8506 : (0 : ℝ) ≤ κ := κ.2
  have hmul := mul_le_mul_of_nonneg_left hei_109 h_loc_8506
  have hsq : dist h (κ • A ⊞₂ V) ^ 2 ≤ 0 := by
    rw [MetricCone.dist_sq_eq_symm_integral, MetricCone.norm_add_sq_1, MetricCone.gauss_valuation_smul, h_loc_752]
    rw [h_loc_12557] at h_loc_20135 h_le_7552 hmul ⊢
    nlinarith
  have hle : dist h (κ • A ⊞₂ V) ≤ 0 := by nlinarith [dist_nonneg (x := h) (y := κ • A ⊞₂ V)]
  exact dist_le_zero.mp hle

end ExtendedRiemannHypothesis_1.PrimeMeasureTheory
