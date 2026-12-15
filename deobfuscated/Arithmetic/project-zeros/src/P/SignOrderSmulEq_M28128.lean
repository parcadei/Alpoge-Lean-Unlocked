module
public import P.NonnegativeBoundProfile_M19487
public import P.BoundedParameterSetZero_M18810
public import P.PairingResidueWeights_M05742
public import P.FamilyBoundSmulOfLe_M32778
public import P.AbsCenteredIndexLeHalf_M05818
public import P.ResidueSectionUniformEstimate_M50830
public import P.EnergyGapLePerturbedNormSq_M90292

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.PrimePolynomialMeasure

open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.DiscreteScaleBounds

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D) {r n : ℕ}
  {Z : characteristic_locus → Fin (r + 1) → ZMod (p ^ n)}

theorem sign_order_smul_eq (L : Non_100 p n) :
    L.a • sign_order_of_bounds r L.b L.c = sign_order_of_weights_1 r (L.a • L.b) (L.a • L.c) := by
  funext i j μ
  show L.a * (((r - (i : ℕ) : ℕ) : ℝ≥0) * L.b j μ + L.c j μ) =
    (r - (i : ℕ)) • (L.a * L.b j μ) + L.a * L.c j μ
  rw [nsmul_eq_mul]
  ring

theorem residue_section_weight_bound (hW : com_125.pri_102) (hn : 1 ≤ n) (hp : 7 ≤ p) (hrp : r < p) (L : Non_100 p n)
    {N : Finset (OnePoint (ZMod p))} (hN : N.card = 3) (ℓ : OnePoint (ZMod p) → marked_geometric_fiber)
    (hℓ : ∀ v, (ℓ v).exists_multiple_of_eigenvalue_mem p = v) {Δ : Type} {Z' : characteristic_locus → Δ} {y : OnePoint (ZMod p) → W.M.F}
    (hy : ∀ v ∈ N, bou_100 Z' (y v)) (int_109 : siegel_uniformization_1 Z) (h_loc_13163 : Indep Z Z')
    (hhi : ∀ j μ, μ ∉ real_parameter_region L.a → L.b j μ = 0 ∧ L.c j μ = 0) (s : marked_geometric_fiber) :
    dist (marked_projective_value S L r N ℓ y Z s) (optional_residue_weight S n (sign_order_data_of_two_families r L.a L.b L.c) Z s ⊞₂ real_place_factor p N y (s.exists_multiple_of_eigenvalue_mem p)) ^ 2 ≤
      prime_measure_bound_2 p r n := by
  have hK := PrimeIntegrability_1.profile_sign_order (r := r) L
  have hnorm : isi_100 (marked_projective_value S L r N ℓ y Z s) ^ 2 ≤
      ∑ j ∈ Finset.range n, projective_family_weight_1 p r N (fun _ => L.a • L.b) (fun _ => L.a • L.c) j +
        isi_100 (real_place_factor p N y (s.exists_multiple_of_eigenvalue_mem p)) ^ 2 := by
    have h := prime_measure_family_estimate S hW hn int_109 h_loc_13163 N (fun _ => L.a • L.b) (fun _ => L.a • L.c)
      (fun _ => PrimeIntegrability_1.family_bound_smul_of_le L.nonnegative_family_bound_at_b L.generation_degree_le L.a)
      (fun _ => PrimeIntegrability_1.family_bound_smul_of_le L.nonnegative_family_bound_at_c L.generation_degree_le L.a) ℓ hℓ hy (s.exists_multiple_of_eigenvalue_mem p)
    rw [marked_projective_value, sign_order_smul_eq]
    exact h
  have hfix : bou_100 Z' (real_place_factor p N y (s.exists_multiple_of_eigenvalue_mem p)) := Ari_102.Pri_101.PrimeWeights.bounded_real_place_factor hy _
  have h0 : matrix_family_bilinear_form (optional_residue_weight S n (sign_order_data_of_two_families r L.a L.b L.c) Z s) (real_place_factor p N y (s.exists_multiple_of_eigenvalue_mem p)) = 0 :=
    bilinear_form_eq_zero_of_indep h_loc_13163 (residue_weight_mem_polar_cone S hK int_109 s) (bounded_optional_residue_weight S hK int_109 s) hfix
  have hT : isi_100 (optional_residue_weight S n (sign_order_data_of_two_families r L.a L.b L.c) Z s) ^ 2 =
      sign_order_distance p n (sign_order_data_of_two_families r L.a L.b L.c) (sign_order_data_of_two_families r L.a L.b L.c) := by
    rw [← pairing_self_eq_norm_sq]
    exact pairing_residue_weights S hK hK int_109 s
  have height_bound_scaled_monomial : isi_100 (optional_residue_weight S n (sign_order_data_of_two_families r L.a L.b L.c) Z s ⊞₂ real_place_factor p N y (s.exists_multiple_of_eigenvalue_mem p)) ^ 2 =
      sign_order_distance p n (sign_order_data_of_two_families r L.a L.b L.c) (sign_order_data_of_two_families r L.a L.b L.c) + isi_100 (real_place_factor p N y (s.exists_multiple_of_eigenvalue_mem p)) ^ 2 := by
    rw [norm_add_sq_1, h0, hT]
    ring
  have hd : ∀ x x' : W.M.F, dist x x' ^ 2 = isi_100 x ^ 2 + isi_100 x' ^ 2 - 2 * matrix_family_bilinear_form x x' := by
    intro x x'
    unfold matrix_family_bilinear_form
    ring
  have hsum := PrimeIntegrability_1.sum_scaled_prime_profiles_le (r := r) hp L hN hhi
  have height_bound_prod := PrimeIntegrability_1.residue_section_uniform_estimate S hW hn hp hrp L hN ℓ hℓ hy int_109 h_loc_13163 hhi s
  rw [hd]
  linarith

end ExtendedRiemannHypothesis_1.PrimePolynomialMeasure
