module
public import P.NonnegativeBoundProfile_M19487
public import P.MeasurableSetBoundedAdjointIndices_M85189
public import P.ResidueCoordinatesRepresentative_M54706
public import P.MemExpansionSetIff_M91939
public import P.OddSignProfileEstimate_M02431
public import P.ProjectivePolynomialPairEstimate_M05399
public import P.PairingResidueWeights_M05742
public import P.LieRepresentationOfAdjointGeneration_M73837
public import P.RealPlaceFactorCongr_M90316

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.PrimePolynomialMeasure

open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.DiscreteScaleBounds

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D) {r n : ℕ}
  {Z : characteristic_locus → Fin (r + 1) → ZMod (p ^ n)}

theorem marked_fiber_section_estimate (hW : com_125.pri_102) (hn : 1 ≤ n) (hp : 7 ≤ p) (hrp : r < p) (L : Non_100 p n)
    {N : Finset (OnePoint (ZMod p))} (hN : N.card = 3) (ℓ : OnePoint (ZMod p) → marked_geometric_fiber)
    (hℓ : ∀ v, (ℓ v).exists_multiple_of_eigenvalue_mem p = v) {B : Set ℝ} (hB : profile_set_condition L B)
    {e : ℕ} (he : Odd e) (s : marked_geometric_fiber) :
    ∃ u : marked_geometric_fiber, ∀ (Z : characteristic_locus → Fin (r + 1) → ZMod (p ^ n)) {Δ : Type} {Z' : characteristic_locus → Δ}
      {y : OnePoint (ZMod p) → W.M.F}, (∀ v ∈ N, bou_100 Z' (y v)) → siegel_uniformization_1 Z → Indep Z Z' →
      isi_100 (optional_residue_weight S n (sign_order_data_of_real_set r L.a L.c L.Gen_100 B e) Z u) ^ 2 ≤
        matrix_family_bilinear_form (marked_projective_value S L r N ℓ y Z s) (optional_residue_weight S n (sign_order_data_of_real_set r L.a L.c L.Gen_100 B e) Z u) := by
  classical
  obtain ⟨f, g, hfg, hδ, c, hcd, hfix, ind_103⟩ := polynomial_pair_index_bound N hN he
  obtain ⟨t, ht⟩ := ind_103 s
  refine ⟨t, fun Z Δ Z' y hy int_109 h_loc_13163 => ?_⟩
  have hK : sign_order_condition_1 n (sign_order_data_of_real_set r L.a L.c L.Gen_100 B e) := ContinuousIntegrals_1.sign_order_of_measurable_set L hB.1 e
  have hKI : prime_sign_condition p (sign_order_data_of_real_set r L.a L.c L.Gen_100 B e) := (adjoint_denominator_bounds L hB hrp he 0).2.2.2.2.2.2.2
  have hP := fun v : OnePoint (ZMod p) => adjoint_denominator_bounds L hB hrp he (e - c v)
  set u : OnePoint (ZMod p) → W.M.F := fun v => if v ∈ N then y v else 0 with hu
  have h_mem_1873 : ∀ v, admissible_parameter (u v) := by
    intro v
    by_cases wed_100 : v ∈ N
    · simp only [hu, if_pos wed_100]
      exact (hy v wed_100).parameter_condition_of_local h_loc_13163.2.1
    · simp only [hu, if_neg wed_100]
      exact (Ari_102.PrimeLocalAnalysis.ProjectiveKobayashiChain.bounded_parameter_set_at_zero (X := W.M.F) Z').parameter_condition_of_local h_loc_13163.2.1
  have key := ring_lift_compatible.projective_polynomial_pair_estimate S hW hn int_109 hK hKI f g hfg hδ N (fun v => e - c v) hfix
    (fun v => sign_order_of_weights_3 r L.a (bou_104 L.a B e) (e - c v) L.b) (fun v => sign_order_of_bounds_1 r L.a (bou_104 L.a B e) (e - c v) L.b L.c)
    (fun v => (hP v).1) (fun v h0 => (hP v).2.2.2.2.2.1 h0) (fun v => (hP v).2.1) (fun v => (hP v).2.2.2.1)
    (fun v i l μ hμ _ => (hP v).2.2.2.2.2.2.1 i l μ hμ) ℓ ℓ hℓ hℓ (fun v _ => (hP v).2.2.1) u h_mem_1873 s t ht
  have hsum := odd_sign_profile_estimate L hB hrp he N hN c (polynomial_pair_index f g) hcd
  have hT : isi_100 (optional_residue_weight S n (sign_order_data_of_real_set r L.a L.c L.Gen_100 B e) Z t) ^ 2 =
      sign_order_distance p n (sign_order_data_of_real_set r L.a L.c L.Gen_100 B e) (sign_order_data_of_real_set r L.a L.c L.Gen_100 B e) := by
    rw [← pairing_self_eq_norm_sq]
    exact pairing_residue_weights S hK hK int_109 t
  have outside_exceptional_primes : marked_projective_value S L r N ℓ y Z s = real_place_factor p N (fun v =>
      optional_residue_weight S n (sign_order_of_weights_3 r L.a (bou_104 L.a B e) (e - c v) L.b) Z (ℓ v) ⊞₂
        optional_residue_weight S n (sign_order_of_bounds_1 r L.a (bou_104 L.a B e) (e - c v) L.b L.c) Z (ℓ v) ⊞₂ u v) (s.exists_multiple_of_eigenvalue_mem p) := by
    unfold marked_projective_value
    refine real_place_factor_congr_1 (fun v wed_100 => ?_) _
    rw [← optional_residue_weight_add_1 S (hP v).1 (hP v).2.1 int_109, (hP v).2.2.2.2.1]
    simp only [hu, if_pos wed_100]
  rw [hT, outside_exceptional_primes]
  exact le_trans hsum key

end ExtendedRiemannHypothesis_1.PrimePolynomialMeasure
