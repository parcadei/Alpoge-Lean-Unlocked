module
public import P.NonnegativeBoundProfile_M19487
public import P.LeSumAbsSubMultiples_M51218
public import P.FamilyBoundSmulOfLe_M32778
public import P.SumProdLeCardMul_M05955
public import P.RealLineMeasureFinite_M84783

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.PrimePolynomialMeasure.PrimeIntegrability_1

open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.DiscreteScaleBounds ExtendedRiemannHypothesis_1.PrimePolynomialMeasure

variable {p : ℕ} [Fact p.Prime] {r n : ℕ}

theorem sum_representation_weights_eq_zero (r : ℕ) : ∑ i : Fin (r + 1), PrimeMeasureTheory.lie_representation_of_adjoint_generation r i = 0 := by
  have key : ∀ m : ℕ, (∑ i ∈ Finset.range m, (i : ℝ)) * 2 = m * (m - 1) := by
    intro m
    induction m with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, add_mul, ih]; push_cast; ring
  have h2 : ∑ i : Fin (r + 1), ((i : ℕ) : ℝ) = ∑ i ∈ Finset.range (r + 1), (i : ℝ) :=
    Fin.sum_univ_eq_sum_range (fun i : ℕ => (i : ℝ)) (r + 1)
  unfold PrimeMeasureTheory.lie_representation_of_adjoint_generation
  rw [Finset.sum_sub_distrib, h2]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h3 := key (r + 1)
  push_cast at h3 ⊢
  linear_combination (-1 / 2 : ℝ) * h3

theorem abs_centered_index_le_half (i : Fin (r + 1)) : |PrimeMeasureTheory.lie_representation_of_adjoint_generation r i| ≤ r / 2 := by
  unfold PrimeMeasureTheory.lie_representation_of_adjoint_generation
  have h0 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
  have h1 : ((i : ℕ) : ℝ) ≤ r := by exact_mod_cast Nat.lt_succ_iff.mp i.2
  rw [abs_le]
  constructor <;> linarith

theorem sum_sq_representation_weights_le (r : ℕ) : ∑ i : Fin (r + 1), PrimeMeasureTheory.lie_representation_of_adjoint_generation r i ^ 2 ≤ (r + 1) * r ^ 2 := by
  have h : ∀ i : Fin (r + 1), PrimeMeasureTheory.lie_representation_of_adjoint_generation r i ^ 2 ≤ (r : ℝ) ^ 2 := by
    intro i
    have hi := abs_centered_index_le_half i
    have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    rw [abs_le] at hi
    nlinarith [mul_nonneg (sub_nonneg.2 hi.2) (by linarith [hi.1] : (0 : ℝ) ≤ r / 2 + PrimeMeasureTheory.lie_representation_of_adjoint_generation r i)]
  calc ∑ i : Fin (r + 1), PrimeMeasureTheory.lie_representation_of_adjoint_generation r i ^ 2 ≤ ∑ _i : Fin (r + 1), (r : ℝ) ^ 2 :=
        Finset.sum_le_sum fun i _ => h i
    _ = (r + 1) * r ^ 2 := by simp

theorem centered_index_square_sum_bound (x A : ℝ) :
    ∑ i : Fin (r + 1), (x * PrimeMeasureTheory.lie_representation_of_adjoint_generation r i + A) ^ 2 =
      (r + 1) * A ^ 2 + x ^ 2 * ∑ i : Fin (r + 1), PrimeMeasureTheory.lie_representation_of_adjoint_generation r i ^ 2 := by
  have e : ∀ i : Fin (r + 1), (x * PrimeMeasureTheory.lie_representation_of_adjoint_generation r i + A) ^ 2 =
      x ^ 2 * PrimeMeasureTheory.lie_representation_of_adjoint_generation r i ^ 2 + 2 * x * A * PrimeMeasureTheory.lie_representation_of_adjoint_generation r i + A ^ 2 := fun i => by ring
  simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, sum_representation_weights_eq_zero, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

theorem prime_weight_term_nonneg_1 (a : ℝ) (b : ℕ → ℝ → ℝ≥0) (j : ℕ) (μ : ℝ) : 0 ≤ prime_weight_term a b j μ := le_max_left _ _

theorem prime_weight_term_le_1 {a : ℝ} (ha : 0 ≤ a) (b : ℕ → ℝ → ℝ≥0) (j : ℕ) (μ : ℝ) : prime_weight_term a b j μ ≤ 3 * a * b j μ := by
  unfold prime_weight_term
  have hb : (0 : ℝ) ≤ b j μ := NNReal.coe_nonneg _
  have h1 := min_le_left (a * b j μ) μ
  have h2 := min_le_right (a * b j μ) μ
  have h3 : 0 ≤ a * b j μ := mul_nonneg ha hb
  refine max_le (by positivity) ?_
  nlinarith

theorem constant_smul_residue_bound (hp : 7 ≤ p) {N : Finset (OnePoint (ZMod p))} (hN : N.card = 3) (a : ℝ≥0)
    (b : ℕ → ℝ → ℝ≥0) (j : ℕ) {μ : ℝ} (hμ : μ ∈ ima_100 p) (hab : 0.76 * ((a : ℝ) * b j μ) ≤ μ) :
    (com_125.Cone.fin_112 N (fun _ => a • b) j μ : ℝ) ≤ max 1 (prime_weight_term a b j μ) := by
  have hμ' : 1 < μ ∧ μ < (p : ℝ) := by simpa [ima_100, Set.mem_Ioo] using hμ
  have hμ0 : 0 < μ := by linarith [hμ'.1]
  have hp' : (7 : ℝ) ≤ p := by exact_mod_cast hp
  have exc_101 : 0 ≤ (a : ℝ) * b j μ := mul_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)
  have ht : (a : ℝ) * b j μ ≤ 2 * μ := by norm_num at hab; linarith
  have hx : (((a • b) j μ / μ.toNNReal : ℝ≥0) : ℝ) = (a : ℝ) * b j μ / μ := by
    rw [NNReal.coe_div, Real.coe_toNNReal _ hμ0.le]
    simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
  have h3 : 3 * ((((a • b) j μ / μ.toNNReal : ℝ≥0)) : ℝ) ≤ 2 * p := by
    rw [hx]
    have : (a : ℝ) * b j μ / μ ≤ 2 := by rw [div_le_iff₀ hμ0]; linarith
    linarith
  obtain ⟨e, he, hd⟩ := exists_odd_projective_weight_bound hp hN h3
  have hg : (com_125.Cone.fin_112 N (fun _ => a • b) j μ : ℝ) =
      μ * (projective_set_weight N ((a • b) j μ / μ.toNNReal) : ℝ) := by
    show ((μ.toNNReal * projective_set_weight N ((a • b) j μ / μ.toNNReal) : ℝ≥0) : ℝ) = _
    rw [NNReal.coe_mul, Real.coe_toNNReal _ hμ0.le]
  rw [hg]
  rw [hx] at hd
  have hmul : μ * |(a : ℝ) * b j μ / μ - e| = |(a : ℝ) * b j μ - e * μ| := by
    have h := abs_mul μ ((a : ℝ) * b j μ / μ - e)
    rw [abs_of_pos hμ0] at h
    rw [← h]
    congr 1
    field_simp
  have hle := mul_le_mul_of_nonneg_left hd hμ0.le
  rw [mul_max_of_nonneg _ _ hμ0.le] at hle
  refine hle.trans (max_le ?_ ?_)
  · refine le_max_of_le_left ?_
    rw [mul_one_div, div_le_iff₀ (by linarith)]
    linarith [hμ'.2]
  · have parabolic_lie_automorphism_exp_of_nilpotent_ad : μ * (1 - 3 * |(a : ℝ) * b j μ / μ - e|) = μ - 3 * |(a : ℝ) * b j μ - e * μ| := by
      rw [← hmul]; ring
    rw [parabolic_lie_automorphism_exp_of_nilpotent_ad]
    obtain ⟨k, rfl⟩ := he
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk
      refine le_max_of_le_right ?_
      unfold prime_weight_term
      refine le_max_of_le_right ?_
      push_cast
      rcases le_total ((a : ℝ) * b j μ) μ with h | h
      · rw [min_eq_left h, abs_of_nonpos (by linarith)]
        linarith
      · rw [min_eq_right h, abs_of_nonneg (by linarith)]
        linarith
    · refine le_max_of_le_left ?_
      have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
      have habs : ((2 * k + 1 : ℕ) : ℝ) * μ - (a : ℝ) * b j μ ≤ |(a : ℝ) * b j μ - ((2 * k + 1 : ℕ) : ℝ) * μ| := by
        rw [abs_sub_comm]; exact le_abs_self _
      push_cast at habs ⊢
      nlinarith [mul_le_mul_of_nonneg_right hk' hμ0.le]

theorem sum_profile_components_le (hp : 7 ≤ p) (L : Non_100 p n) {N : Finset (OnePoint (ZMod p))} (hN : N.card = 3)
    (hhi : ∀ j μ, μ ∉ real_parameter_region L.a → L.b j μ = 0 ∧ L.c j μ = 0) (j : ℕ) {μ : ℝ} (hμ : μ ∈ ima_100 p) :
    ∑ i : Fin (r + 1), ((com_125.Cone.fin_112 N (fun _ => L.a • L.b) j μ : ℝ) * PrimeMeasureTheory.lie_representation_of_adjoint_generation r i +
        ∑ v ∈ N, (((L.a • L.c) j μ : ℝ) + r * ((L.a • L.b) j μ : ℝ) / 2)) ^ 2 ≤
      ∑ i : Fin (r + 1), (sign_order_data_of_two_families r L.a L.b L.c i j μ : ℝ) ^ 2 + ∑ i : Fin (r + 1), PrimeMeasureTheory.lie_representation_of_adjoint_generation r i ^ 2 := by
  have hμ' : 1 < μ ∧ μ < (p : ℝ) := by simpa [ima_100, Set.mem_Ioo] using hμ
  have hμ0 : 0 < μ := by linarith [hμ'.1]
  have ha : (0 : ℝ) ≤ L.a := NNReal.coe_nonneg _
  have hc0 : (0 : ℝ) ≤ L.c j μ := NNReal.coe_nonneg _
  have h_loc_513 : (0 : ℝ) ≤ L.b j μ := NNReal.coe_nonneg _
  have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hS0 : 0 ≤ ∑ i : Fin (r + 1), PrimeMeasureTheory.lie_representation_of_adjoint_generation r i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hA : ∑ v ∈ N, (((L.a • L.c) j μ : ℝ) + r * ((L.a • L.b) j μ : ℝ) / 2) =
      3 * L.a * ((L.c j μ : ℝ) + r * (L.b j μ : ℝ) / 2) := by
    rw [Finset.sum_const, hN, nsmul_eq_mul]
    simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
    push_cast
    ring
  rw [hA, centered_index_square_sum_bound]
  have hg0 : (0 : ℝ) ≤ com_125.Cone.fin_112 N (fun _ => L.a • L.b) j μ := NNReal.coe_nonneg _
  have log_height_linear_family := prime_weight_term_nonneg_1 (L.a : ℝ) L.b j μ
  have h_loc_89 := prime_weight_term_le_1 ha L.b j μ
  by_cases hh : μ ∈ real_parameter_region (L.a : ℝ)
  · have h_loc_3445 : 0.76 * (L.a : ℝ) ≤ μ := hh
    have hb1 : (L.b j μ : ℝ) ≤ 1 := by exact_mod_cast L.weight_le_one j μ
    have weight_difference_bound := constant_smul_residue_bound hp hN L.a L.b j hμ (by nlinarith [mul_le_mul_of_nonneg_left hb1 ha])
    have hk : ∀ i : Fin (r + 1), (sign_order_data_of_two_families r L.a L.b L.c i j μ : ℝ) =
        prime_weight_term L.a L.b j μ * PrimeMeasureTheory.lie_representation_of_adjoint_generation r i + 3 * L.a * ((L.c j μ : ℝ) + r * (L.b j μ : ℝ) / 2) := by
      intro i
      simp only [sign_order_data_of_two_families, Set.indicator_of_mem hh]
      have hi := abs_centered_index_le_half (r := r) i
      rw [abs_le] at hi
      rw [Real.coe_toNNReal]
      · ring
      · nlinarith [mul_nonneg log_height_linear_family (by linarith [hi.1] : (0 : ℝ) ≤ PrimeMeasureTheory.lie_representation_of_adjoint_generation r i + r / 2),
          mul_nonneg (sub_nonneg.2 h_loc_89) (by linarith : (0 : ℝ) ≤ r / 2), mul_nonneg ha hc0]
    simp only [hk]
    rw [centered_index_square_sum_bound]
    have hg2 : (com_125.Cone.fin_112 N (fun _ => L.a • L.b) j μ : ℝ) ^ 2 ≤ prime_weight_term L.a L.b j μ ^ 2 + 1 := by
      rcases le_max_iff.1 weight_difference_bound with h1 | h1
      · nlinarith
      · nlinarith [mul_le_mul h1 h1 hg0 (hg0.trans h1)]
    nlinarith [mul_le_mul_of_nonneg_right hg2 hS0]
  · obtain ⟨hb, hc⟩ := hhi j μ hh
    have weight_difference_bound := constant_smul_residue_bound hp hN L.a L.b j hμ (by rw [hb]; simp; linarith)
    have h_loc_10879 : prime_weight_term L.a L.b j μ = 0 := le_antisymm (by rw [hb] at h_loc_89; simpa using h_loc_89) log_height_linear_family
    rw [h_loc_10879] at weight_difference_bound
    have hg1 : (com_125.Cone.fin_112 N (fun _ => L.a • L.b) j μ : ℝ) ≤ 1 := by
      simpa using weight_difference_bound
    have hG : 0 ≤ ∑ i : Fin (r + 1), (sign_order_data_of_two_families r L.a L.b L.c i j μ : ℝ) ^ 2 :=
      Finset.sum_nonneg fun i _ => sq_nonneg _
    rw [hb, hc]
    simp only [NNReal.coe_zero, mul_zero, zero_div, add_zero, ne_eq]
    nlinarith [mul_le_mul_of_nonneg_right (show (com_125.Cone.fin_112 N (fun _ => L.a • L.b) j μ : ℝ) ^ 2 ≤ 1 by nlinarith) hS0]

theorem sum_scaled_prime_profiles_le (hp : 7 ≤ p) (L : Non_100 p n) {N : Finset (OnePoint (ZMod p))} (hN : N.card = 3)
    (hhi : ∀ j μ, μ ∉ real_parameter_region L.a → L.b j μ = 0 ∧ L.c j μ = 0) :
    ∑ j ∈ Finset.range n, projective_family_weight_1 p r N (fun _ => L.a • L.b) (fun _ => L.a • L.c) j ≤
      sign_order_distance p n (sign_order_data_of_two_families r L.a L.b L.c) (sign_order_data_of_two_families r L.a L.b L.c) + prime_measure_bound_2 p r n := by
  haveI : IsFiniteMeasure (rea_101 p) := com_125.polynomial_map_family_condition.real_line_measure_finite
  have h_loc_18809 : MeasurableSet (ima_100 p) := by unfold ima_100; exact measurableSet_Ioo
  have hS0 : 0 ≤ ∑ i : Fin (r + 1), PrimeMeasureTheory.lie_representation_of_adjoint_generation r i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have h_le_7875 := sum_sq_representation_weights_le r
  have exh_100 : (rea_101 p).real (ima_100 p) ≤ Real.log p := by
    rw [← com_125.polynomial_map_family_condition.real_line_measure_univ_1]
    exact measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)
  have hle_124 : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  have h_loc_15037 := profile_sign_order (r := r) L
  have hint : ∀ (i : Fin (r + 1)) (j : ℕ),
      Integrable (fun μ => (sign_order_data_of_two_families r L.a L.b L.c i j μ : ℝ) ^ 2) ((rea_101 p).restrict (ima_100 p)) := by
    intro i j
    obtain ⟨hm, ⟨B, hB⟩, -, -⟩ := h_loc_15037 i
    refine Integrable.mono' (integrable_const ((B : ℝ) ^ 2))
      (((hm j).coe_nnreal_real.pow_const 2).aestronglyMeasurable) (Filter.Eventually.of_forall fun μ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (NNReal.coe_nonneg _) (NNReal.coe_le_coe.2 (hB j μ)) 2
  have h_le_7727 : ∀ j : ℕ, Integrable (fun μ => ∑ i : Fin (r + 1), (sign_order_data_of_two_families r L.a L.b L.c i j μ : ℝ) ^ 2)
      ((rea_101 p).restrict (ima_100 p)) := fun j => integrable_finset_sum _ fun i _ => hint i j
  have h_loc_3952 : sign_order_distance p n (sign_order_data_of_two_families r L.a L.b L.c) (sign_order_data_of_two_families r L.a L.b L.c) = ∑ j ∈ Finset.range n,
      ∫ μ in ima_100 p, ∑ i : Fin (r + 1), (sign_order_data_of_two_families r L.a L.b L.c i j μ : ℝ) ^ 2 ∂rea_101 p := by
    unfold sign_order_distance com_125.Cone.sum_100
    simp only [com_125.Cone.MeasureContinuity_2.square_integral_eq]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_finset_sum _ fun i _ => hint i j]
  have hlo_101 : prime_measure_bound_2 p r n = ∑ j ∈ Finset.range n, ((r : ℝ) + 1) * r ^ 2 * Real.log p := by
    simp only [prime_measure_bound_2, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  rw [h_loc_3952, hlo_101, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  unfold projective_family_weight_1
  have h_loc_18941 : (rea_101 p).real (ima_100 p) * ∑ i : Fin (r + 1), PrimeMeasureTheory.lie_representation_of_adjoint_generation r i ^ 2 ≤
      ((r : ℝ) + 1) * r ^ 2 * Real.log p := by
    have := mul_le_mul exh_100 h_le_7875 hS0 hle_124
    linarith
  calc _ ≤ ∫ μ in ima_100 p, (∑ i : Fin (r + 1), (sign_order_data_of_two_families r L.a L.b L.c i j μ : ℝ) ^ 2 +
          ∑ i : Fin (r + 1), PrimeMeasureTheory.lie_representation_of_adjoint_generation r i ^ 2) ∂rea_101 p := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun μ => ?_)
          ((h_le_7727 j).add (integrable_const _)) ?_
        · exact Finset.sum_nonneg fun i _ => sq_nonneg _
        · exact ae_restrict_of_forall_mem h_loc_18809 fun μ hμ => sum_profile_components_le hp L hN hhi j hμ
    _ = ∫ μ in ima_100 p, ∑ i : Fin (r + 1), (sign_order_data_of_two_families r L.a L.b L.c i j μ : ℝ) ^ 2 ∂rea_101 p +
          (rea_101 p).real (ima_100 p) * ∑ i : Fin (r + 1), PrimeMeasureTheory.lie_representation_of_adjoint_generation r i ^ 2 := by
        rw [integral_add (h_le_7727 j) (integrable_const _), setIntegral_const, smul_eq_mul]
    _ ≤ _ := by linarith

end ExtendedRiemannHypothesis_1.PrimePolynomialMeasure.PrimeIntegrability_1
