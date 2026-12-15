module
public import P.MeasurableSetBoundedAdjointIndices_M85189
public import P.LeSumAbsSubMultiples_M51218
public import P.BoundedParameterSetZero_M18810
public import P.FamilyBoundSmulOfLe_M32778
public import P.RealLineMeasureFinite_M84783
public import P.SumProdLeCardMul_M05955
public import P.OneLtAndLtPrimeOfMem_M51629
public import P.DenMulMatrixEqOne_M29024

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.PrimePolynomialMeasure.IntegrableFunction_1

open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.DiscreteScaleBounds ExtendedRiemannHypothesis_1.PrimePolynomialMeasure

variable {p : ℕ} [Fact p.Prime] {r n : ℕ}

theorem sum_centered_weights (r : ℕ) : ∑ i : Fin (r + 1), lie_representation_of_adjoint_generation r i = 0 := by
  have h1 : ∑ i : Fin (r + 1), ((i : ℕ) : ℝ) = ∑ i ∈ Finset.range (r + 1), (i : ℝ) :=
    Fin.sum_univ_eq_sum_range (fun i => (i : ℝ)) (r + 1)
  have h2 : (∑ i ∈ Finset.range (r + 1), (i : ℝ)) * 2 = ((r : ℝ) + 1) * r := by
    have h := Finset.sum_range_id_mul_two (r + 1)
    rw [Nat.add_sub_cancel] at h
    have h' : ((∑ i ∈ Finset.range (r + 1), i : ℕ) : ℝ) * 2 = (((r + 1) * r : ℕ) : ℝ) := by
      exact_mod_cast h
    push_cast at h'
    exact h'
  simp only [PrimeMeasureTheory.lie_representation_of_adjoint_generation, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [h1]
  push_cast
  linarith

theorem sum_sq_centered_weights_le (r : ℕ) : ∑ i : Fin (r + 1), lie_representation_of_adjoint_generation r i ^ 2 ≤ (r + 1) * (r : ℝ) ^ 2 := by
  have h : ∀ i : Fin (r + 1), lie_representation_of_adjoint_generation r i ^ 2 ≤ (r : ℝ) ^ 2 := by
    intro i
    have hi : ((i : ℕ) : ℝ) ≤ r := by exact_mod_cast Nat.lt_succ_iff.1 i.2
    have mul_vec_mem_kernel : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
    have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
    unfold PrimeMeasureTheory.lie_representation_of_adjoint_generation
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ (r : ℝ) / 2 + (i : ℕ))
      (by linarith : (0 : ℝ) ≤ 3 * (r : ℝ) / 2 - (i : ℕ))]
  calc ∑ i : Fin (r + 1), lie_representation_of_adjoint_generation r i ^ 2 ≤ ∑ _i : Fin (r + 1), (r : ℝ) ^ 2 :=
        Finset.sum_le_sum fun i _ => h i
    _ = (r + 1) * (r : ℝ) ^ 2 := by simp

theorem sum_sq_shift_upper_bound (r : ℕ) (x A : ℝ) :
    ∑ i : Fin (r + 1), (x * lie_representation_of_adjoint_generation r i + A) ^ 2 =
      x ^ 2 * ∑ i : Fin (r + 1), lie_representation_of_adjoint_generation r i ^ 2 + (r + 1) * A ^ 2 := by
  have h : ∀ i : Fin (r + 1), (x * lie_representation_of_adjoint_generation r i + A) ^ 2 = x ^ 2 * lie_representation_of_adjoint_generation r i ^ 2 + 2 * x * A * lie_representation_of_adjoint_generation r i + A ^ 2 :=
    fun i => by ring
  simp only [h, Finset.sum_add_distrib, ← Finset.mul_sum, sum_centered_weights, mul_zero, add_zero,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]

theorem sum_103 (r : ℕ) {A G : ℝ} (hG : 0 ≤ G) (h_mem_251 : G * r ≤ 2 * A) :
    ∑ i : Fin (r + 1), (((A + G * lie_representation_of_adjoint_generation r i).toNNReal : ℝ≥0) : ℝ) ^ 2 =
      G ^ 2 * ∑ i : Fin (r + 1), lie_representation_of_adjoint_generation r i ^ 2 + (r + 1) * A ^ 2 := by
  have h : ∀ i : Fin (r + 1), (((A + G * lie_representation_of_adjoint_generation r i).toNNReal : ℝ≥0) : ℝ) = G * lie_representation_of_adjoint_generation r i + A := by
    intro i
    have hi : ((i : ℕ) : ℝ) ≤ r := by exact_mod_cast Nat.lt_succ_iff.1 i.2
    have h0 : 0 ≤ A + G * lie_representation_of_adjoint_generation r i := by
      unfold PrimeMeasureTheory.lie_representation_of_adjoint_generation
      nlinarith [mul_nonneg hG (sub_nonneg.2 hi)]
    rw [Real.coe_toNNReal _ h0]
    ring
  simp only [h]
  exact sum_sq_shift_upper_bound r G A

theorem sqm_100 {g G R A T E : ℝ} (hg0 : 0 ≤ g) (hG : 0 ≤ G) (h_le_7478 : g ≤ max 1 G) (hR : 0 ≤ R)
    (hRE : R ≤ E) (hT : G ^ 2 * R + A ≤ T) : g ^ 2 * R + A ≤ T + E := by
  have hm : g ^ 2 ≤ 1 + G ^ 2 := by
    rcases le_total 1 G with h | h
    · rw [max_eq_right h] at h_le_7478
      nlinarith
    · rw [max_eq_left h] at h_le_7478
      nlinarith
  nlinarith [mul_le_mul_of_nonneg_right hm hR]

omit [Fact p.Prime] in
theorem sign_order_smul_eq (L : Non_100 p n) :
    L.a • sign_order_of_bounds r L.b L.c = sign_order_of_weights_1 r (L.a • L.b) (L.a • L.c) := by
  funext i j μ
  show L.a * (((r - (i : ℕ) : ℕ) : ℝ≥0) * L.b j μ + L.c j μ) =
    (r - (i : ℕ)) • (L.a * L.b j μ) + L.a * L.c j μ
  rw [nsmul_eq_mul]
  ring

theorem exi_126 (hW : com_125.pri_102) (hp : 7 ≤ p) (L : Non_100 p n) {N : Finset (OnePoint (ZMod p))}
    (hN : N.card = 3) (j : ℕ) {μ : ℝ} (hμ : μ ∈ ima_100 p) :
    ∃ e : ℕ, Odd e ∧ (com_125.Cone.fin_112 N (fun _ => L.a • L.b) j μ : ℝ) ≤
      max 1 (μ - 3 * |(L.a : ℝ) * L.b j μ - e * μ|) := by
  obtain ⟨h1, h2⟩ := com_125.Cone.one_lt_and_lt_prime_of_mem hW hμ
  have hμ0 : 0 < μ := by linarith
  have h_ne_zero_465 : μ ≠ 0 := hμ0.ne'
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have ha0 : (0 : ℝ) ≤ L.a := L.a.2
  have hb1 : (L.b j μ : ℝ) ≤ 1 := by exact_mod_cast L.weight_le_one j μ
  set ω : ℝ≥0 := L.a * L.b j μ / μ.toNNReal with hω
  have h_loc_13889 : (ω : ℝ) = L.a * L.b j μ / μ := by
    rw [hω, NNReal.coe_div, NNReal.coe_mul, Real.coe_toNNReal _ hμ0.le]
  have h3 : 3 * (ω : ℝ) ≤ 2 * p := by
    rw [h_loc_13889, ← mul_div_assoc, div_le_iff₀ hμ0]
    by_cases hb : L.b j μ = 0
    · rw [hb, NNReal.coe_zero]
      nlinarith [mul_pos hp0 hμ0]
    · have hlo := (L.coeff_support j μ hb).1
      have h3a := L.three_mul_le_prime_mul_lo
      nlinarith [mul_le_mul_of_nonneg_left hb1 ha0, mul_le_mul_of_nonneg_left hlo.le hp0.le, mul_pos hp0 hμ0]
  obtain ⟨e, he, hd⟩ := ExtendedRiemannHypothesis_1.PrimePolynomialMeasure.exists_odd_projective_weight_bound hp hN h3
  refine ⟨e, he, ?_⟩
  have hg : (com_125.Cone.fin_112 N (fun _ => L.a • L.b) j μ : ℝ) = μ * (projective_set_weight N ω : ℝ) := by
    show ((μ.toNNReal * projective_set_weight N ω : ℝ≥0) : ℝ) = _
    rw [NNReal.coe_mul, Real.coe_toNNReal _ hμ0.le]
  rw [hg]
  refine (mul_le_mul_of_nonneg_left hd hμ0.le).trans ?_
  rw [mul_max_of_nonneg _ _ hμ0.le]
  refine max_le_max ?_ (le_of_eq ?_)
  · rw [mul_one_div, div_le_one hp0]
    exact h2.le
  · rw [h_loc_13889]
    have hq : (L.a : ℝ) * L.b j μ / μ - e = ((L.a : ℝ) * L.b j μ - e * μ) / μ := by
      field_simp
    rw [hq, abs_div, abs_of_pos hμ0]
    field_simp
    try ring

theorem wei_110 (hW : com_125.pri_102) (hp : 7 ≤ p) (L : Non_100 p n) {N : Finset (OnePoint (ZMod p))}
    (hN : N.card = 3) {B : Set ℝ} (hB : profile_set_condition L B) (j : ℕ) {μ : ℝ} (hμ : μ ∈ ima_100 p) :
    ∑ i : Fin (r + 1), ((com_125.Cone.fin_112 N (fun _ => L.a • L.b) j μ : ℝ) * lie_representation_of_adjoint_generation r i +
        ∑ _v ∈ N, ((((L.a • L.c) j μ : ℝ≥0) : ℝ) + (r : ℝ) * (((L.a • L.b) j μ : ℝ≥0) : ℝ) / 2)) ^ 2 ≤
      ∑ i : Fin (r + 1), (sign_order_data_of_two_families r L.a L.b L.c i j μ : ℝ) ^ 2 +
        ∑ e ∈ sca_112 L.a L.lo, ∑ i : Fin (r + 1), (sign_order_data_of_real_set r L.a L.c L.Gen_100 B e i j μ : ℝ) ^ 2 +
          ∑ i : Fin (r + 1), (sign_order_data_of_bound_families r L.a L.lo L.b L.c B i j μ : ℝ) ^ 2 + (r + 1) * (r : ℝ) ^ 2 := by
  classical
  obtain ⟨h1, h2⟩ := com_125.Cone.one_lt_and_lt_prime_of_mem hW hμ
  have hμ0 : 0 < μ := by linarith
  have ha0 : (0 : ℝ) < L.a := L.a_pos
  have analytic_polynomial_condition_of_special_linear : (0 : ℝ) ≤ L.b j μ := (L.b j μ).2
  have hc0 : (0 : ℝ) ≤ L.c j μ := (L.c j μ).2
  have hb1 : (L.b j μ : ℝ) ≤ 1 := by exact_mod_cast L.weight_le_one j μ
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have h_loc_14419 : (0.76 : ℝ) = 19 / 25 := by norm_num
  have h_loc_10212 : ∑ _v ∈ N, ((((L.a • L.c) j μ : ℝ≥0) : ℝ) + (r : ℝ) * (((L.a • L.b) j μ : ℝ≥0) : ℝ) / 2) =
      3 * (L.a : ℝ) * ((L.c j μ : ℝ) + r * (L.b j μ : ℝ) / 2) := by
    rw [Finset.sum_const, hN, nsmul_eq_mul]
    simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
    push_cast
    ring
  rw [h_loc_10212, sum_sq_shift_upper_bound]
  have hg0 : (0 : ℝ) ≤ com_125.Cone.fin_112 N (fun _ => L.a • L.b) j μ := NNReal.coe_nonneg _
  have hlo_118 : 0 ≤ ∑ i : Fin (r + 1), lie_representation_of_adjoint_generation r i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hRE := sum_sq_centered_weights_le r
  have h_loc_2794 : 0 ≤ ∑ i : Fin (r + 1), (sign_order_data_of_two_families r L.a L.b L.c i j μ : ℝ) ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  have h_iff_20 : 0 ≤ ∑ e ∈ sca_112 (L.a : ℝ) L.lo, ∑ i : Fin (r + 1), (sign_order_data_of_real_set r L.a L.c L.Gen_100 B e i j μ : ℝ) ^ 2 :=
    Finset.sum_nonneg fun e _ => Finset.sum_nonneg fun i _ => sq_nonneg _
  have hme_102 : 0 ≤ ∑ i : Fin (r + 1), (sign_order_data_of_bound_families r L.a L.lo L.b L.c B i j μ : ℝ) ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  obtain ⟨e', lie_bracket_eq_zero_of_ne, has_independent_restrictions⟩ := exi_126 hW hp L hN j hμ
  by_cases hhi : μ ∈ real_parameter_region (L.a : ℝ)
  ·
    have h_loc_4268 : 19 / 25 * (L.a : ℝ) ≤ μ := by
      have h := (show 0.76 * (L.a : ℝ) ≤ μ from hhi)
      rwa [h_loc_14419] at h
    have hne_106 : 0 ≤ prime_weight_term L.a L.b j μ := by
      unfold prime_weight_term
      exact le_max_left _ _
    have hlo_167 : prime_weight_term L.a L.b j μ ≤ 3 * L.a * L.b j μ := by
      unfold prime_weight_term
      refine max_le (by positivity) ?_
      have := min_le_left ((L.a : ℝ) * L.b j μ) μ
      nlinarith
    have h_loc_10353 : ∑ i : Fin (r + 1), (sign_order_data_of_two_families r L.a L.b L.c i j μ : ℝ) ^ 2 =
        prime_weight_term L.a L.b j μ ^ 2 * ∑ i : Fin (r + 1), lie_representation_of_adjoint_generation r i ^ 2 +
          (r + 1) * (3 * (L.a : ℝ) * ((L.c j μ : ℝ) + r * (L.b j μ : ℝ) / 2)) ^ 2 := by
      simp only [sign_order_data_of_two_families, Set.indicator_of_mem hhi]
      exact sum_103 r hne_106 (by nlinarith [mul_le_mul_of_nonneg_right hlo_167 hr0, mul_nonneg ha0.le hc0])
    refine sqm_100 hg0 hne_106 (has_independent_restrictions.trans (max_le_max le_rfl ?_)) hlo_118 hRE (by linarith)
    unfold prime_weight_term
    rcases lie_bracket_eq_zero_of_ne with ⟨k, rfl⟩
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk
      refine le_max_of_le_right ?_
      have h_loc_21736 : (((2 * 0 + 1 : ℕ) : ℝ)) = 1 := by norm_num
      rw [h_loc_21736, one_mul]
      rcases le_total ((L.a : ℝ) * L.b j μ) μ with h | h
      · rw [min_eq_left h, abs_of_nonpos (by linarith)]
        linarith
      · rw [min_eq_right h, abs_of_nonneg (by linarith)]
        linarith
    · refine le_trans ?_ (le_max_left _ _)
      have val_151 : (3 : ℝ) ≤ ((2 * k + 1 : ℕ) : ℝ) := by
        have : (1 : ℝ) ≤ k := by exact_mod_cast hk
        push_cast
        linarith
      have hab : (L.a : ℝ) * L.b j μ ≤ L.a := by nlinarith
      nlinarith [neg_le_abs ((L.a : ℝ) * L.b j μ - ((2 * k + 1 : ℕ) : ℝ) * μ),
        mul_le_mul_of_nonneg_right val_151 hμ0.le]
  · have hlt : μ < 19 / 25 * (L.a : ℝ) := by
      have h := not_le.1 (show ¬ (0.76 * (L.a : ℝ) ≤ μ) from hhi)
      rwa [h_loc_14419] at h
    have hlo_108 := hB.2 j μ hhi
    have house_zero_2 : (L.b j μ : ℝ) = 0 → ∀ e : ℕ, Odd e → μ - 3 * |(L.a : ℝ) * L.b j μ - e * μ| ≤ 0 := by
      intro hb e he
      rw [hb, mul_zero, zero_sub, abs_neg, abs_of_nonneg (by positivity)]
      have : (1 : ℝ) ≤ e := Nat.one_le_cast.2 he.pos
      nlinarith [mul_le_mul_of_nonneg_right this hμ0.le]
    by_cases hei_109 : ∃ e ∈ sca_112 (L.a : ℝ) L.lo, μ ∈ bou_104 (L.a : ℝ) B e
    · obtain ⟨e, bra_100, hme_113⟩ := hei_109
      have hle_127 : μ ∈ B := hme_113.1.1
      have h_loc_8553 : |(L.a : ℝ) - e * μ| < μ / 3 := hme_113.2
      have h_loc_6107 : ∑ i : Fin (r + 1), (sign_order_data_of_real_set r L.a L.c L.Gen_100 B e i j μ : ℝ) ^ 2 ≤
          ∑ e ∈ sca_112 (L.a : ℝ) L.lo, ∑ i : Fin (r + 1), (sign_order_data_of_real_set r L.a L.c L.Gen_100 B e i j μ : ℝ) ^ 2 :=
        Finset.single_le_sum (f := fun e => ∑ i : Fin (r + 1), (sign_order_data_of_real_set r L.a L.c L.Gen_100 B e i j μ : ℝ) ^ 2)
          (fun e _ => Finset.sum_nonneg fun i _ => sq_nonneg _) bra_100
      by_cases hj : j < L.Gen_100
      · have hb : L.b j μ = 1 := by rw [hlo_108]; exact if_pos ⟨hj, hle_127⟩
        have h_loc_19016 : (L.b j μ : ℝ) = 1 := by rw [hb, NNReal.coe_one]
        have hne_106 : 0 ≤ growth_coordinate_locus L.a e μ := by
          unfold growth_coordinate_locus
          exact le_max_left _ _
        have hlo_167 : growth_coordinate_locus L.a e μ ≤ μ := by
          unfold growth_coordinate_locus
          exact max_le hμ0.le (by linarith [abs_nonneg ((L.a : ℝ) - e * μ)])
        have exists_compatible_local_transform : ∑ i : Fin (r + 1), (sign_order_data_of_real_set r L.a L.c L.Gen_100 B e i j μ : ℝ) ^ 2 =
            growth_coordinate_locus L.a e μ ^ 2 * ∑ i : Fin (r + 1), lie_representation_of_adjoint_generation r i ^ 2 +
              (r + 1) * (3 * (L.a : ℝ) * ((L.c j μ : ℝ) + r / 2)) ^ 2 := by
          simp only [sign_order_data_of_real_set, Set.indicator_of_mem hme_113, if_pos hj]
          exact sum_103 r hne_106 (by nlinarith [mul_le_mul_of_nonneg_right hlo_167 hr0,
            mul_le_mul_of_nonneg_right (by linarith : μ ≤ 3 * (L.a : ℝ)) hr0, mul_nonneg ha0.le hc0])
        have hA : 3 * (L.a : ℝ) * ((L.c j μ : ℝ) + r * (L.b j μ : ℝ) / 2) =
            3 * (L.a : ℝ) * ((L.c j μ : ℝ) + r / 2) := by
          rw [h_loc_19016, mul_one]
        rw [hA]
        refine sqm_100 hg0 hne_106 (has_independent_restrictions.trans (max_le_max le_rfl ?_)) hlo_118 hRE (by linarith)
        rw [h_loc_19016, mul_one]
        by_cases hee : e' = e
        · subst hee
          unfold growth_coordinate_locus
          exact le_max_right _ _
        · refine le_trans ?_ hne_106
          rcases abs_lt.1 h_loc_8553 with ⟨hc1, nor_101⟩
          rcases Nat.lt_or_gt_of_ne hee with h | h
          · have hc : (e' : ℝ) + 1 ≤ e := by exact_mod_cast h
            have := mul_le_mul_of_nonneg_right hc hμ0.le
            linarith [le_abs_self ((L.a : ℝ) - e' * μ)]
          · have hc : (e : ℝ) + 1 ≤ e' := by exact_mod_cast h
            have := mul_le_mul_of_nonneg_right hc hμ0.le
            linarith [neg_le_abs ((L.a : ℝ) - e' * μ)]
      · have hbz : (L.b j μ : ℝ) = 0 := by
          rw [congrFun (L.nonnegative_family_bound_at_b.2.2.2 j (not_lt.1 hj)) μ, Pi.zero_apply, NNReal.coe_zero]
        have hcz : (L.c j μ : ℝ) = 0 := by
          rw [congrFun (L.nonnegative_family_bound_at_c.2.2.2 j (not_lt.1 hj)) μ, Pi.zero_apply, NNReal.coe_zero]
        have h_ne_zero_861 : 3 * (L.a : ℝ) * ((L.c j μ : ℝ) + r * (L.b j μ : ℝ) / 2) = 0 := by
          rw [hbz, hcz]
          ring
        refine sqm_100 hg0 le_rfl (has_independent_restrictions.trans (max_le_max le_rfl (house_zero_2 hbz e' lie_bracket_eq_zero_of_ne))) hlo_118 hRE ?_
        rw [h_ne_zero_861]
        linarith
    ·
      have h_mem_588 : μ ∈ scale_set_transform (L.a : ℝ) L.lo B := by
        intro hmem
        rcases hmem with h | h
        · exact hhi h
        · obtain ⟨e, he, hm⟩ := Set.mem_iUnion₂.1 h
          exact hei_109 ⟨e, he, hm⟩
      have h_ne_zero_861 : 0 ≤ 3 * (L.a : ℝ) * ((L.c j μ : ℝ) + r * (L.b j μ : ℝ) / 2) := by positivity
      have h_cont_126 : ∑ i : Fin (r + 1), (sign_order_data_of_bound_families r L.a L.lo L.b L.c B i j μ : ℝ) ^ 2 =
          (r + 1) * (3 * (L.a : ℝ) * ((L.c j μ : ℝ) + r * (L.b j μ : ℝ) / 2)) ^ 2 := by
        simp only [sign_order_data_of_bound_families, Set.indicator_of_mem h_mem_588, Real.coe_toNNReal _ h_ne_zero_861, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring
      have weight_difference_bound : μ - 3 * |(L.a : ℝ) * L.b j μ - e' * μ| ≤ 0 := by
        by_contra hpos
        push_neg at hpos
        by_cases hbz : (L.b j μ : ℝ) = 0
        · exact absurd (house_zero_2 hbz e' lie_bracket_eq_zero_of_ne) (not_le.2 hpos)
        · have hne_101 : L.b j μ ≠ 0 := fun h => hbz (by rw [h, NNReal.coe_zero])
          have h_exists_120 : j < L.Gen_100 ∧ μ ∈ B := by
            by_contra hc
            rw [if_neg hc] at hlo_108
            exact hne_101 hlo_108
          have h_loc_12395 : (L.b j μ : ℝ) = 1 := by rw [hlo_108, if_pos h_exists_120, NNReal.coe_one]
          have hlo := (L.coeff_support j μ hne_101).1
          rw [h_loc_12395, mul_one] at hpos
          have nonvanishing_on_closed_ball_of_frequently : |(L.a : ℝ) - e' * μ| < μ / 3 := by linarith
          have hmem : μ ∈ bou_104 (L.a : ℝ) B e' := ⟨⟨h_exists_120.2, hhi⟩, nonvanishing_on_closed_ball_of_frequently⟩
          have h_le_3135 : e' ∈ sca_112 (L.a : ℝ) L.lo := by
            refine Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.le_floor ?_)), lie_bracket_eq_zero_of_ne⟩
            have h_le_3419 : (2 : ℝ) ≤ L.lo := L.two_le_lower_cutoff
            have he1 : (1 : ℝ) ≤ e' := Nat.one_le_cast.2 lie_bracket_eq_zero_of_ne.pos
            rcases abs_lt.1 nonvanishing_on_closed_ball_of_frequently with ⟨hc1, nor_101⟩
            rw [le_div_iff₀ (by linarith)]
            linarith [mul_le_mul_of_nonneg_left hlo.le (by linarith : (0 : ℝ) ≤ e'),
              mul_le_mul_of_nonneg_right he1 hμ0.le]
          exact hei_109 ⟨e', h_le_3135, hmem⟩
      exact sqm_100 hg0 le_rfl (has_independent_restrictions.trans (max_le_max le_rfl weight_difference_bound)) hlo_118 hRE (by linarith)

theorem sig_100 {t : SignOrderData r} (ht : sign_order_condition_1 n t) (i : Fin (r + 1)) (j : ℕ) :
    Integrable (fun μ => (t i j μ : ℝ) ^ 2) ((rea_101 p).restrict (ima_100 p)) := by
  haveI : IsFiniteMeasure (rea_101 p) := com_125.polynomial_map_family_condition.real_line_measure_finite
  obtain ⟨hm, ⟨C, hC⟩, -, -⟩ := ht i
  refine Integrable.of_bound (((hm j).coe_nnreal_real.pow_const 2).aestronglyMeasurable) ((C : ℝ) ^ 2)
    (Filter.Eventually.of_forall fun μ => ?_)
  have h0 : (0 : ℝ) ≤ t i j μ := NNReal.coe_nonneg _
  have h1 : (t i j μ : ℝ) ≤ C := by exact_mod_cast hC j μ
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  nlinarith

end ExtendedRiemannHypothesis_1.PrimePolynomialMeasure.IntegrableFunction_1
