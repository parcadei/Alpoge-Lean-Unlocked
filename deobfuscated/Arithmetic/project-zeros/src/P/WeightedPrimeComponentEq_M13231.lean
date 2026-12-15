module
public import P.SumLocalContributionsEq_M24424
public import P.PairingResidueWeights_M05742
public import P.UniformizationRowSum_M01645
public import P.RealPlaceFactorCongr_M90316
public import P.MatrixFamilyPairingComm_M10674
public import P.PolynomialExpressionBoundMapOfMonomial_M47207

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.PrimeIntegrals_3

open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.Filter

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D) {r n : ℕ}


theorem prime_projection_at_zero (t : ℝ≥0) (γ : ℝ → ℝ≥0) :
    t • sign_order_data r n γ = sign_order_of_weights_1 r (t • com_125.Cone.pri_103 n γ) 0 := by
  funext i j μ
  simp only [sign_order_data, sign_order_of_weights_1, Pi.smul_apply, Pi.zero_apply, add_zero, smul_eq_mul, nsmul_eq_mul, Pi.mul_apply,
    Pi.natCast_apply]
  ring

theorem weighted_prime_component_eq (t : ℝ≥0) (γ : ℝ → ℝ≥0) (i : Fin (r + 1)) :
    (t • sign_order_data r n γ) i = (t * ((r - (i : ℕ) : ℕ) : ℝ≥0)) • com_125.Cone.pri_103 n γ := by
  show t • ((r - (i : ℕ)) • com_125.Cone.pri_103 n γ) = _
  rw [← Nat.cast_smul_eq_nsmul ℝ≥0, smul_smul]

theorem sign_order_smul_indicator {J : Set ℝ} (blo_104 : MeasurableSet J) (t : ℝ≥0) :
    sign_order_condition_1 n (t • sign_order_data r n (J.indicator fun _ => (1 : ℝ≥0))) := fun i => by
  rw [weighted_prime_component_eq]; exact scaled_component_bound blo_104 _

theorem residue_weight_indicator_norm_bound {J : Set ℝ} (blo_104 : MeasurableSet J) {Z : characteristic_locus → Fin (r + 1) → ZMod (p ^ n)}
    (int_109 : siegel_uniformization_1 Z) (t norm_kronecker_eq_mul : ℝ≥0) (w : marked_geometric_fiber) :
    matrix_family_bilinear_form (optional_residue_weight S n (t • sign_order_data r n (J.indicator fun _ => (1 : ℝ≥0))) Z w)
      (com_125.Cone.homogeneous_mem_span_of_degree_gt S n (fun _ : Fin (r + 1) =>
        (norm_kronecker_eq_mul * r) • com_125.Cone.pri_103 n (J.indicator fun _ => (1 : ℝ≥0))) Z) =
      n * t * norm_kronecker_eq_mul * r * pri_101 p (com_125.mat_100 p (J.indicator fun _ => (1 : ℝ≥0)))
        (com_125.mat_100 p (J.indicator fun _ => (1 : ℝ≥0))) * (r * (r + 1) / 2) := by
  have h_loc_6340 : sign_order_condition_1 n (fun _ : Fin (r + 1) =>
      (norm_kronecker_eq_mul * r) • com_125.Cone.pri_103 n (J.indicator fun _ => (1 : ℝ≥0))) := fun _ => scaled_component_bound blo_104 _
  rw [← residue_weight_eq_of_constant_order S h_loc_6340 (fun _ => rfl) int_109 w, pairing_residue_weights S (sign_order_smul_indicator blo_104 t) h_loc_6340 int_109]
  unfold sign_order_distance
  simp only [weighted_prime_component_eq, sum_prime_profile_pairing_bound, NNReal.coe_mul, NNReal.coe_natCast]
  rw [← sum_reverse_fin_eq_triangular r, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem prime_component_projection_sum {J : Set ℝ} (blo_104 : MeasurableSet J) {Z : characteristic_locus → Fin (r + 1) → ZMod (p ^ n)}
    (int_109 : siegel_uniformization_1 Z) (norm_kronecker_eq_mul : ℝ≥0) :
    matrix_family_bilinear_form (com_125.Cone.homogeneous_mem_span_of_degree_gt S n (fun _ : Fin (r + 1) =>
             (norm_kronecker_eq_mul * r) • com_125.Cone.pri_103 n (J.indicator fun _ => (1 : ℝ≥0))) Z)
      (com_125.Cone.homogeneous_mem_span_of_degree_gt S n (fun _ : Fin (r + 1) =>
        (norm_kronecker_eq_mul * r) • com_125.Cone.pri_103 n (J.indicator fun _ => (1 : ℝ≥0))) Z) =
      (r + 1) * (n * (((r : ℝ) * norm_kronecker_eq_mul) ^ 2 * pri_101 p (com_125.mat_100 p (J.indicator fun _ => (1 : ℝ≥0)))
        (com_125.mat_100 p (J.indicator fun _ => (1 : ℝ≥0))))) := by
  rw [com_125.Cone.bilinear_form_eq_sum S (fun _ => scaled_component_bound blo_104 _) (fun _ => scaled_component_bound blo_104 _) int_109]
  simp only [sum_prime_profile_pairing_bound, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

theorem measurable_interval_prime_weight_bound (hW : com_125.pri_102) (hn : 1 ≤ n) (hp : 7 ≤ p)
    {Z : characteristic_locus → Fin (r + 1) → ZMod (p ^ n)} (int_109 : siegel_uniformization_1 Z) {norm_kronecker_eq_mul : ℝ≥0} {J : Set ℝ}
    (blo_104 : MeasurableSet J) (h_loc_8545 : J ⊆ Set.Ici (2 * (norm_kronecker_eq_mul : ℝ)) ∩ ima_100 p) {Δ : Type} {Z' : characteristic_locus → Δ}
    (h_loc_13163 : Indep Z Z') {y : OnePoint (ZMod p) → W.M.F} (hy : ∀ v ∈ projective_residues_1 p, bou_100 Z' (y v))
    (s : OnePoint (ZMod p)) :
    isi_100 (real_place_factor p (projective_residues_1 p) (fun x => optional_residue_weight S n ((norm_kronecker_eq_mul * (exists_bounded_projective_scaling (projective_residue_class p x)).toNNReal) •
            sign_order_data r n (J.indicator fun _ => (1 : ℝ≥0))) Z (faithful_killing_representation (projective_residue_class p x)) ⊞₂ y x) s) ^ 2 ≤
      n * ((r + 1) * r ^ 2 * Real.log p + (r + 1) * ((r : ℝ) * norm_kronecker_eq_mul) ^ 2 *
        pri_101 p (com_125.mat_100 p (J.indicator fun _ => (1 : ℝ≥0))) (com_125.mat_100 p (J.indicator fun _ => (1 : ℝ≥0)))) +
      isi_100 (real_place_factor p (projective_residues_1 p) y s) ^ 2 := by
  classical
  have h := prime_measure_family_estimate S hW hn int_109 h_loc_13163 (projective_residues_1 p)
    (fun x => (norm_kronecker_eq_mul * (exists_bounded_projective_scaling (projective_residue_class p x)).toNNReal) • com_125.Cone.pri_103 n (J.indicator fun _ => (1 : ℝ≥0)))
    (fun _ => 0) (fun _ => scaled_component_bound blo_104 _) (fun _ => zero_family_bound) (projective_matrix_point p) projective_matrix_point_left_inverse hy s
  have h_loc_5482 : real_place_factor p (projective_residues_1 p) (fun x => optional_residue_weight S n ((norm_kronecker_eq_mul * (exists_bounded_projective_scaling (projective_residue_class p x)).toNNReal) •
        sign_order_data r n (J.indicator fun _ => (1 : ℝ≥0))) Z (faithful_killing_representation (projective_residue_class p x)) ⊞₂ y x) s =
      real_place_factor p (projective_residues_1 p) (fun v => optional_residue_weight S n (sign_order_of_weights_1 r ((norm_kronecker_eq_mul * (exists_bounded_projective_scaling (projective_residue_class p v)).toNNReal) •
        com_125.Cone.pri_103 n (J.indicator fun _ => (1 : ℝ≥0))) 0) Z (projective_matrix_point p v) ⊞₂ y v) s := by
    refine real_place_factor_congr_1 (fun x hx => ?_) _
    rw [projective_matrix_point, if_pos hx, ← prime_projection_at_zero]
  rw [h_loc_5482]
  refine le_trans h (add_le_add_left ?_ _)
  refine le_trans (Finset.sum_le_sum fun j hj =>
    projective_residue_estimate_of_prime_measure (r := r) (n := n) hW hp blo_104 h_loc_8545 (Finset.mem_range.1 hj)) ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

theorem exists_pairing_cone_for_samples {κ : ℕ} {Z : characteristic_locus → Fin κ → Fin (r + 1) → ZMod (p ^ n)} (int_109 : siegel_uniformization_1 Z)
    (e : (Fin (r + 1) → ZMod (p ^ n)) ≃ (Fin (r + 1) → ZMod (p ^ n))) :
    ∃ ℒ : Set W.M.F, AdditivePairingCone ℒ ∧
      (∀ a : SignOrderData r, sign_order_condition_1 n a → ∀ k, com_125.Cone.homogeneous_mem_span_of_degree_gt S n a (fun ω => e (Z ω k)) ∈ ℒ) ∧
      (∀ a b : SignOrderData r, sign_order_condition_1 n a → sign_order_condition_1 n b → ∀ k l, k ≠ l →
        matrix_family_bilinear_form (com_125.Cone.homogeneous_mem_span_of_degree_gt S n a (fun ω => e (Z ω k))) (com_125.Cone.homogeneous_mem_span_of_degree_gt S n b (fun ω => e (Z ω l))) = 0) := by
  classical
  let Φ : (Fin κ → Fin (r + 1) → ZMod (p ^ n)) ≃ (Fin κ × Fin (r + 1) → ZMod (p ^ n)) :=
    (Equiv.piCongrRight fun _ => e).trans (Equiv.curry (Fin κ) (Fin (r + 1)) (ZMod (p ^ n))).symm
  have hΦ : siegel_uniformization_1 (Φ ∘ Z) := int_109.comp (uniform_fibers_of_equiv Φ)
  obtain ⟨ℒ, h_arg_13434, hmem, -, h_loc_2977⟩ := S.exists_additive_pairing_cone_2 (E := fun α ω => Φ (Z ω) α) hΦ
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ (a : SignOrderData r) (k : Fin κ), com_125.Cone.homogeneous_mem_span_of_degree_gt S n a (fun ω => e (Z ω k)) =
      prime_power_fiber_scaling_finset_sum Finset.univ fun i => com_125.sum_filtration_increments S n (a i) (fun ω => Φ (Z ω) (k, i)) := fun a k => rfl
  refine ⟨ℒ, h_arg_13434, fun a ha k => ?_, fun a b ha hb k l exists_compatible_local_transform => ?_⟩
  · rw [exists_ad_nilpotent_eigenvector_of_row_pairings a k]
    exact h_arg_13434.finset_sum_mem_cone fun i _ => hmem (k, i) _ (com_125.Cone.cone_of_nonnegative_family S (ha i))
  · rw [exists_ad_nilpotent_eigenvector_of_row_pairings a k, exists_ad_nilpotent_eigenvector_of_row_pairings b l, h_arg_13434.exists_compatible_parameter_fibers (fun i _ => hmem (k, i) _ (com_125.Cone.cone_of_nonnegative_family S (ha i)))
      (fun i _ => hmem (l, i) _ (com_125.Cone.cone_of_nonnegative_family S (hb i)))]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    exact h_loc_2977 (k, i) (l, j) _ _ (fun h => exists_compatible_local_transform (congrArg Prod.fst h)) (com_125.Cone.cone_of_nonnegative_family S (ha i))
      (com_125.Cone.cone_of_nonnegative_family S (hb j))

theorem exists_residue_weight_cone {κ : ℕ} {Z : characteristic_locus → Fin κ → Fin (r + 1) → ZMod (p ^ n)} (int_109 : siegel_uniformization_1 Z)
    (w : marked_geometric_fiber) :
    ∃ ℒ : Set W.M.F, AdditivePairingCone ℒ ∧
      (∀ a : SignOrderData r, sign_order_condition_1 n a → ∀ k, optional_residue_weight S n a (fun ω => Z ω k) w ∈ ℒ) ∧
      (∀ a b : SignOrderData r, sign_order_condition_1 n a → sign_order_condition_1 n b → ∀ k l, k ≠ l →
        matrix_family_bilinear_form (optional_residue_weight S n a (fun ω => Z ω k) w) (optional_residue_weight S n b (fun ω => Z ω l) w) = 0) := by
  classical
  cases w with
  | none =>
    obtain ⟨ℒ, h_arg_13434, hmem, h_loc_2977⟩ := exists_pairing_cone_for_samples S int_109 (Equiv.refl _)
    exact ⟨ℒ, h_arg_13434, fun a ha k => hmem (a ∘ Fin.rev) (fun i => ha _) k,
      fun a b ha hb k l exists_compatible_local_transform => h_loc_2977 _ _ (fun i => ha _) (fun i => hb _) k l exists_compatible_local_transform⟩
  | some v =>
    let C := scalar_step_matrix r ((v : ℤ) : ZMod (p ^ n))
    have hC : IsUnit C.det := by rw [det_elementary_matrix_1]; exact isUnit_one
    let e : (Fin (r + 1) → ZMod (p ^ n)) ≃ (Fin (r + 1) → ZMod (p ^ n)) :=
      { toFun := fun x => Matrix.mulVec C x
        invFun := fun x => Matrix.mulVec C⁻¹ x
        left_inv := fun x => by simp [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hC]
        right_inv := fun x => by simp [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hC] }
    obtain ⟨ℒ, h_arg_13434, hmem, h_loc_2977⟩ := exists_pairing_cone_for_samples S int_109 e
    exact ⟨ℒ, h_arg_13434, fun a ha k => hmem a ha k, fun a b ha hb k l exists_compatible_local_transform => h_loc_2977 a b ha hb k l exists_compatible_local_transform⟩

end ExtendedRiemannHypothesis_1.PrimeIntegrals_3
