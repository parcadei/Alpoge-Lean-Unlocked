module
public import P.NonnegativeBoundProfile_M19487
public import P.FamilyBoundSmulOfLe_M32778
public import P.IntegrableLocalMeanMul_M52063
public import P.PairingResidueWeights_M05742
public import P.SignOrderSmulOfBounds_M65160
public import P.ProjectiveLineMapCondition_M33943

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.PrimePolynomialMeasure.PrimeIntegrability_1

open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.DiscreteScaleBounds ExtendedRiemannHypothesis_1.PrimePolynomialMeasure

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D) {r n : ℕ}
  {Z : characteristic_locus → Fin (r + 1) → ZMod (p ^ n)}

theorem residue_section_uniform_estimate (hW : com_125.pri_102) (hn : 1 ≤ n) (hp : 7 ≤ p) (hrp : r < p) (L : Non_100 p n)
    {N : Finset (OnePoint (ZMod p))} (hN : N.card = 3) (ℓ : OnePoint (ZMod p) → marked_geometric_fiber)
    (hℓ : ∀ v, (ℓ v).exists_multiple_of_eigenvalue_mem p = v) {Δ : Type} {Z' : characteristic_locus → Δ} {y : OnePoint (ZMod p) → W.M.F}
    (hy : ∀ v ∈ N, bou_100 Z' (y v)) (int_109 : siegel_uniformization_1 Z) (h_loc_13163 : Indep Z Z')
    (hhi : ∀ j μ, μ ∉ real_parameter_region L.a → L.b j μ = 0 ∧ L.c j μ = 0) (s : marked_geometric_fiber) :
    sign_order_distance p n (sign_order_data_of_two_families r L.a L.b L.c) (sign_order_data_of_two_families r L.a L.b L.c) + isi_100 (real_place_factor p N y (s.exists_multiple_of_eigenvalue_mem p)) ^ 2 ≤
      matrix_family_bilinear_form (marked_projective_value S L r N ℓ y Z s) (optional_residue_weight S n (sign_order_data_of_two_families r L.a L.b L.c) Z s ⊞₂ real_place_factor p N y (s.exists_multiple_of_eigenvalue_mem p)) := by
  have hK : sign_order_condition_1 n (sign_order_data_of_two_families r L.a L.b L.c) := profile_sign_order L
  have hb : com_125.nonnegative_function_family_bound n L.b := by
    obtain ⟨hm, hB, ha, hz⟩ := L.nonnegative_family_bound_at_b
    exact ⟨hm, hB, ha, fun m hm' => hz m (L.generation_degree_le.trans hm')⟩
  have hc : com_125.nonnegative_function_family_bound n L.c := by
    obtain ⟨hm, hB, ha, hz⟩ := L.nonnegative_family_bound_at_c
    exact ⟨hm, hB, ha, fun m hm' => hz m (L.generation_degree_le.trans hm')⟩
  have hX : sign_order_condition_1 n (L.a • sign_order_of_bounds r L.b L.c) := ExtendedRiemannHypothesis_1.DiscreteScaleBounds.PrimeModulus_1.sign_order_smul_of_bounds L.a hb hc
  have h1 := ContinuousIntegrals_1.marked_fiber_section_bound S hW hn hp hrp L hN ℓ hℓ hy int_109 h_loc_13163 s
  have hT : isi_100 (optional_residue_weight S n (sign_order_data_of_two_families r L.a L.b L.c) Z s) ^ 2 =
      sign_order_distance p n (sign_order_data_of_two_families r L.a L.b L.c) (sign_order_data_of_two_families r L.a L.b L.c) := by
    rw [← pairing_self_eq_norm_sq]
    exact pairing_residue_weights S hK hK int_109 s
  have h2 := com_125.Cone.real_place_factor_pairing N y (fun v => optional_residue_weight S n (L.a • sign_order_of_bounds r L.b L.c) Z (ℓ v)) (s.exists_multiple_of_eigenvalue_mem p)
  have h0 : ∑ v ∈ N, ∑ w ∈ N, matrix_family_bilinear_form (y w) (optional_residue_weight S n (L.a • sign_order_of_bounds r L.b L.c) Z (ℓ v)) = 0 :=
    Finset.sum_eq_zero fun v _ => Finset.sum_eq_zero fun w hw => by
      rw [matrix_family_pairing_comm]
      exact bilinear_form_eq_zero_of_indep h_loc_13163 (residue_weight_mem_polar_cone S hX int_109 (ℓ v)) (bounded_optional_residue_weight S hX int_109 (ℓ v)) (hy w hw)
  have outside_exceptional_primes : (fun v => y v ⊞₂ optional_residue_weight S n (L.a • sign_order_of_bounds r L.b L.c) Z (ℓ v)) =
      fun v => optional_residue_weight S n (L.a • sign_order_of_bounds r L.b L.c) Z (ℓ v) ⊞₂ y v := funext fun v => binary_sum_comm _ _
  rw [h0, add_zero, outside_exceptional_primes] at h2
  have h3 : matrix_family_bilinear_form (marked_projective_value S L r N ℓ y Z s) (real_place_factor p N y (s.exists_multiple_of_eigenvalue_mem p)) = matrix_family_bilinear_form (real_place_factor p N y (s.exists_multiple_of_eigenvalue_mem p)) (marked_projective_value S L r N ℓ y Z s) :=
    matrix_family_pairing_comm _ _
  have h4 := pairing_box_add_of_opposite (marked_projective_value S L r N ℓ y Z s) (optional_residue_weight S n (sign_order_data_of_two_families r L.a L.b L.c) Z s) (real_place_factor p N y (s.exists_multiple_of_eigenvalue_mem p))
  unfold marked_projective_value at h1 h3 h4 ⊢
  linarith

end ExtendedRiemannHypothesis_1.PrimePolynomialMeasure.PrimeIntegrability_1
