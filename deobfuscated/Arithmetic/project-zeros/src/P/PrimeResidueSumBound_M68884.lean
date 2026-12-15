module
public import P.SignCoordinateSqIntegrable_M75179

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.PrimePolynomialMeasure.IntegrableFunction_1

open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.DiscreteScaleBounds ExtendedRiemannHypothesis_1.PrimePolynomialMeasure

variable {p : ℕ} [Fact p.Prime] {r n : ℕ}

theorem prime_residue_sum_bound (hW : com_125.pri_102) (hp : 7 ≤ p) (L : Non_100 p n) {N : Finset (OnePoint (ZMod p))}
    (hN : N.card = 3) {B : Set ℝ} (hB : profile_set_condition L B) :
    ∑ j ∈ Finset.range n, projective_family_weight_1 p r N (fun _ => L.a • L.b) (fun _ => L.a • L.c) j ≤
      sign_order_distance p n (sign_order_data_of_two_families r L.a L.b L.c) (sign_order_data_of_two_families r L.a L.b L.c) +
        ∑ e ∈ sca_112 L.a L.lo, sign_order_distance p n (sign_order_data_of_real_set r L.a L.c L.Gen_100 B e) (sign_order_data_of_real_set r L.a L.c L.Gen_100 B e) +
          sign_order_distance p n (sign_order_data_of_bound_families r L.a L.lo L.b L.c B) (sign_order_data_of_bound_families r L.a L.lo L.b L.c B) + prime_measure_bound_2 p r n := by
  haveI : IsFiniteMeasure (rea_101 p) := com_125.polynomial_map_family_condition.real_line_measure_finite
  have h_loc_2794 := ContinuousIntegrals_1.sign_order_of_nonnegative_profile (r := r) L
  have h_iff_20 := fun e => ContinuousIntegrals_1.sign_order_of_measurable_set (r := r) L hB.1 e
  have hme_102 := ContinuousIntegrals_1.sign_order_of_measurable (r := r) L hB.1
  have h_loc_3952 : ∀ t : SignOrderData r, sign_order_distance p n t t =
      ∑ j ∈ Finset.range n, ∑ i : Fin (r + 1), ∫ μ in ima_100 p, (t i j μ : ℝ) ^ 2 ∂rea_101 p := by
    intro t
    simp only [sign_order_distance, com_125.Cone.sum_100, com_125.Cone.MeasureContinuity_2.square_integral_eq]
    exact Finset.sum_comm
  have h_loc_18809 : (rea_101 p).real (ima_100 p) ≤ Real.log p :=
    (measureReal_mono (Set.subset_univ _)).trans_eq com_125.polynomial_map_family_condition.real_line_measure_univ_1
  have hc0 : (0 : ℝ) ≤ (r + 1) * (r : ℝ) ^ 2 := by positivity
  have h_loc_10909 : ∀ j, projective_family_weight_1 p r N (fun _ => L.a • L.b) (fun _ => L.a • L.c) j ≤
      ∑ i : Fin (r + 1), ∫ μ in ima_100 p, (sign_order_data_of_two_families r L.a L.b L.c i j μ : ℝ) ^ 2 ∂rea_101 p +
        ∑ e ∈ sca_112 (L.a : ℝ) L.lo, ∑ i : Fin (r + 1), ∫ μ in ima_100 p, (sign_order_data_of_real_set r L.a L.c L.Gen_100 B e i j μ : ℝ) ^ 2 ∂rea_101 p +
          ∑ i : Fin (r + 1), ∫ μ in ima_100 p, (sign_order_data_of_bound_families r L.a L.lo L.b L.c B i j μ : ℝ) ^ 2 ∂rea_101 p +
            (r + 1) * (r : ℝ) ^ 2 * Real.log p := by
    intro j
    have h_loc_12339 : Integrable (fun μ => ∑ i : Fin (r + 1), (sign_order_data_of_two_families r L.a L.b L.c i j μ : ℝ) ^ 2)
        ((rea_101 p).restrict (ima_100 p)) :=
      integrable_finset_sum _ fun i _ => sig_100 h_loc_2794 i j
    have iL : Integrable (fun μ => ∑ e ∈ sca_112 (L.a : ℝ) L.lo, ∑ i : Fin (r + 1),
        (sign_order_data_of_real_set r L.a L.c L.Gen_100 B e i j μ : ℝ) ^ 2) ((rea_101 p).restrict (ima_100 p)) :=
      integrable_finset_sum _ fun e _ => integrable_finset_sum _ fun i _ => sig_100 (h_iff_20 e) i j
    have iC : Integrable (fun μ => ∑ i : Fin (r + 1), (sign_order_data_of_bound_families r L.a L.lo L.b L.c B i j μ : ℝ) ^ 2)
        ((rea_101 p).restrict (ima_100 p)) :=
      integrable_finset_sum _ fun i _ => sig_100 hme_102 i j
    have h_integrable_33 : Integrable (fun μ => ∑ i : Fin (r + 1), (sign_order_data_of_two_families r L.a L.b L.c i j μ : ℝ) ^ 2 +
        ∑ e ∈ sca_112 (L.a : ℝ) L.lo, ∑ i : Fin (r + 1), (sign_order_data_of_real_set r L.a L.c L.Gen_100 B e i j μ : ℝ) ^ 2)
        ((rea_101 p).restrict (ima_100 p)) := h_loc_12339.add iL
    have h_integrable_50 : Integrable (fun μ => ∑ i : Fin (r + 1), (sign_order_data_of_two_families r L.a L.b L.c i j μ : ℝ) ^ 2 +
        ∑ e ∈ sca_112 (L.a : ℝ) L.lo, ∑ i : Fin (r + 1), (sign_order_data_of_real_set r L.a L.c L.Gen_100 B e i j μ : ℝ) ^ 2 +
          ∑ i : Fin (r + 1), (sign_order_data_of_bound_families r L.a L.lo L.b L.c B i j μ : ℝ) ^ 2) ((rea_101 p).restrict (ima_100 p)) :=
      h_integrable_33.add iC
    have hmono : projective_family_weight_1 p r N (fun _ => L.a • L.b) (fun _ => L.a • L.c) j ≤
        ∫ μ in ima_100 p, (∑ i : Fin (r + 1), (sign_order_data_of_two_families r L.a L.b L.c i j μ : ℝ) ^ 2 +
          ∑ e ∈ sca_112 (L.a : ℝ) L.lo, ∑ i : Fin (r + 1), (sign_order_data_of_real_set r L.a L.c L.Gen_100 B e i j μ : ℝ) ^ 2 +
            ∑ i : Fin (r + 1), (sign_order_data_of_bound_families r L.a L.lo L.b L.c B i j μ : ℝ) ^ 2 + (r + 1) * (r : ℝ) ^ 2) ∂rea_101 p := by
      unfold projective_family_weight_1
      refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun μ => Finset.sum_nonneg fun i _ => sq_nonneg _)
        (h_integrable_50.add (integrable_const _)) ?_
      filter_upwards [ae_restrict_mem com_125.Cone.mea_101] with μ hμ
      exact wei_110 hW hp L hN hB j hμ
    have add_mem_1 : ∫ μ in ima_100 p, (∑ i : Fin (r + 1), (sign_order_data_of_two_families r L.a L.b L.c i j μ : ℝ) ^ 2 +
          ∑ e ∈ sca_112 (L.a : ℝ) L.lo, ∑ i : Fin (r + 1), (sign_order_data_of_real_set r L.a L.c L.Gen_100 B e i j μ : ℝ) ^ 2 +
            ∑ i : Fin (r + 1), (sign_order_data_of_bound_families r L.a L.lo L.b L.c B i j μ : ℝ) ^ 2 + (r + 1) * (r : ℝ) ^ 2) ∂rea_101 p =
        ∫ μ in ima_100 p, ∑ i : Fin (r + 1), (sign_order_data_of_two_families r L.a L.b L.c i j μ : ℝ) ^ 2 ∂rea_101 p +
          ∫ μ in ima_100 p, ∑ e ∈ sca_112 (L.a : ℝ) L.lo, ∑ i : Fin (r + 1), (sign_order_data_of_real_set r L.a L.c L.Gen_100 B e i j μ : ℝ) ^ 2 ∂rea_101 p +
            ∫ μ in ima_100 p, ∑ i : Fin (r + 1), (sign_order_data_of_bound_families r L.a L.lo L.b L.c B i j μ : ℝ) ^ 2 ∂rea_101 p +
              (rea_101 p).real (ima_100 p) * ((r + 1) * (r : ℝ) ^ 2) := by
      rw [integral_add h_integrable_50 (integrable_const _), integral_add h_integrable_33 iC, integral_add h_loc_12339 iL, setIntegral_const,
        smul_eq_mul]
    have scaled_pairing_coeff_square_bound : ∫ μ in ima_100 p, ∑ i : Fin (r + 1), (sign_order_data_of_two_families r L.a L.b L.c i j μ : ℝ) ^ 2 ∂rea_101 p =
        ∑ i : Fin (r + 1), ∫ μ in ima_100 p, (sign_order_data_of_two_families r L.a L.b L.c i j μ : ℝ) ^ 2 ∂rea_101 p :=
      integral_finset_sum _ fun i _ => sig_100 h_loc_2794 i j
    have eL : ∫ μ in ima_100 p, ∑ e ∈ sca_112 (L.a : ℝ) L.lo, ∑ i : Fin (r + 1),
          (sign_order_data_of_real_set r L.a L.c L.Gen_100 B e i j μ : ℝ) ^ 2 ∂rea_101 p =
        ∑ e ∈ sca_112 (L.a : ℝ) L.lo, ∑ i : Fin (r + 1), ∫ μ in ima_100 p, (sign_order_data_of_real_set r L.a L.c L.Gen_100 B e i j μ : ℝ) ^ 2 ∂rea_101 p :=
      (integral_finset_sum _ fun e _ => integrable_finset_sum _ fun i _ => sig_100 (h_iff_20 e) i j).trans
        (Finset.sum_congr rfl fun e _ => integral_finset_sum _ fun i _ => sig_100 (h_iff_20 e) i j)
    have assemble_modular_levels : ∫ μ in ima_100 p, ∑ i : Fin (r + 1), (sign_order_data_of_bound_families r L.a L.lo L.b L.c B i j μ : ℝ) ^ 2 ∂rea_101 p =
        ∑ i : Fin (r + 1), ∫ μ in ima_100 p, (sign_order_data_of_bound_families r L.a L.lo L.b L.c B i j μ : ℝ) ^ 2 ∂rea_101 p :=
      integral_finset_sum _ fun i _ => sig_100 hme_102 i j
    linarith [mul_le_mul_of_nonneg_right h_loc_18809 hc0]
  have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.range n) => h_loc_10909 j
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  have hswap : ∑ j ∈ Finset.range n, ∑ e ∈ sca_112 (L.a : ℝ) L.lo, ∑ i : Fin (r + 1),
        ∫ μ in ima_100 p, (sign_order_data_of_real_set r L.a L.c L.Gen_100 B e i j μ : ℝ) ^ 2 ∂rea_101 p =
      ∑ e ∈ sca_112 (L.a : ℝ) L.lo, ∑ j ∈ Finset.range n, ∑ i : Fin (r + 1),
        ∫ μ in ima_100 p, (sign_order_data_of_real_set r L.a L.c L.Gen_100 B e i j μ : ℝ) ^ 2 ∂rea_101 p :=
    Finset.sum_comm
  have hL : ∑ e ∈ sca_112 (L.a : ℝ) L.lo, sign_order_distance p n (sign_order_data_of_real_set r L.a L.c L.Gen_100 B e) (sign_order_data_of_real_set r L.a L.c L.Gen_100 B e) =
      ∑ e ∈ sca_112 (L.a : ℝ) L.lo, ∑ j ∈ Finset.range n, ∑ i : Fin (r + 1),
        ∫ μ in ima_100 p, (sign_order_data_of_real_set r L.a L.c L.Gen_100 B e i j μ : ℝ) ^ 2 ∂rea_101 p :=
    Finset.sum_congr rfl fun e _ => h_loc_3952 _
  have hH := h_loc_3952 (sign_order_data_of_two_families r L.a L.b L.c)
  have hC := h_loc_3952 (sign_order_data_of_bound_families r L.a L.lo L.b L.c B)
  unfold prime_measure_bound_2
  linarith

end ExtendedRiemannHypothesis_1.PrimePolynomialMeasure.IntegrableFunction_1

namespace ExtendedRiemannHypothesis_1.PrimePolynomialMeasure.ContinuousIntegrals_1

open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.DiscreteScaleBounds ExtendedRiemannHypothesis_1.PrimePolynomialMeasure

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D) {r n : ℕ}
  {Z : characteristic_locus → Fin (r + 1) → ZMod (p ^ n)}

theorem marked_fiber_section_observable (hW : com_125.pri_102) (hn : 1 ≤ n) (hp : 7 ≤ p) (hrp : r < p) (L : Non_100 p n)
    {N : Finset (OnePoint (ZMod p))} (hN : N.card = 3) (ℓ : OnePoint (ZMod p) → marked_geometric_fiber)
    (hℓ : ∀ v, (ℓ v).exists_multiple_of_eigenvalue_mem p = v) {Δ : Type} {Z' : characteristic_locus → Δ} {y : OnePoint (ZMod p) → W.M.F}
    (hy : ∀ v ∈ N, bou_100 Z' (y v)) (int_109 : siegel_uniformization_1 Z) (h_loc_13163 : Indep Z Z') {B : Set ℝ} (hB : profile_set_condition L B) (s : marked_geometric_fiber) :
    isi_100 (marked_projective_value S L r N ℓ y Z s) ^ 2 ≤
      sign_order_distance p n (sign_order_data_of_two_families r L.a L.b L.c) (sign_order_data_of_two_families r L.a L.b L.c) +
        ∑ e ∈ sca_112 L.a L.lo, sign_order_distance p n (sign_order_data_of_real_set r L.a L.c L.Gen_100 B e) (sign_order_data_of_real_set r L.a L.c L.Gen_100 B e) +
          sign_order_distance p n (sign_order_data_of_bound_families r L.a L.lo L.b L.c B) (sign_order_data_of_bound_families r L.a L.lo L.b L.c B) +
            isi_100 (real_place_factor p N y (s.exists_multiple_of_eigenvalue_mem p)) ^ 2 + prime_measure_bound_2 p r n := by
  have hnorm : isi_100 (marked_projective_value S L r N ℓ y Z s) ^ 2 ≤
      ∑ j ∈ Finset.range n, projective_family_weight_1 p r N (fun _ => L.a • L.b) (fun _ => L.a • L.c) j +
        isi_100 (real_place_factor p N y (s.exists_multiple_of_eigenvalue_mem p)) ^ 2 := by
    have h := prime_measure_family_estimate S hW hn int_109 h_loc_13163 N (fun _ => L.a • L.b) (fun _ => L.a • L.c)
      (fun _ => PrimeIntegrability_1.family_bound_smul_of_le L.nonnegative_family_bound_at_b L.generation_degree_le L.a)
      (fun _ => PrimeIntegrability_1.family_bound_smul_of_le L.nonnegative_family_bound_at_c L.generation_degree_le L.a) ℓ hℓ hy (s.exists_multiple_of_eigenvalue_mem p)
    rw [marked_projective_value, IntegrableFunction_1.sign_order_smul_eq]
    exact h
  have hsum := IntegrableFunction_1.prime_residue_sum_bound (r := r) hW hp L hN hB
  linarith

end ExtendedRiemannHypothesis_1.PrimePolynomialMeasure.ContinuousIntegrals_1
