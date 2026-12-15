module

public import P.MemExpansionSetIff_M91939
public import P.SumProdLeCardMul_M05955
public import P.RealLineMeasureFinite_M84783

@[expose] public section

open MeasureTheory Polynomial
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.PrimePolynomialMeasure

open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.DiscreteScaleBounds

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

namespace CenteredWeights

theorem sum_lie_weights_eq_zero (r : ℕ) : ∑ i : Fin (r + 1), PrimeMeasureTheory.lie_representation_of_adjoint_generation r i = 0 := by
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

theorem abs_representation_le_half {r : ℕ} (i : Fin (r + 1)) : |PrimeMeasureTheory.lie_representation_of_adjoint_generation r i| ≤ r / 2 := by
  unfold PrimeMeasureTheory.lie_representation_of_adjoint_generation
  have h0 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
  have h1 : ((i : ℕ) : ℝ) ≤ r := by exact_mod_cast Nat.lt_succ_iff.mp i.2
  rw [abs_le]
  constructor <;> linarith


theorem weighted_integral_restrict_eq (f g : ℝ → ℝ≥0) :
    pri_101 p (com_125.mat_100 p f) (com_125.mat_100 p g) = ∫ μ in ima_100 p, (f μ : ℝ) * g μ ∂rea_101 p := by
  unfold pri_101 com_125.mat_100
  rw [← integral_indicator com_125.Cone.MeasureContinuity_2.measurable_imaginary_slice]
  congr 1
  funext μ
  by_cases h : μ ∈ ima_100 p
  · simp [Set.indicator_of_mem h]
  · simp [Set.indicator_of_notMem h]

theorem wei_110 {ι : Type} (s : Finset ι) (ρ : ι → ℝ) (hρ : ∑ i ∈ s, ρ i = 0) {A a g M D : ℝ} (hg : 0 ≤ g)
    (h_le_8841 : g = 0 ∨ g ≤ 2 * M - 3 * a - D) :
    ∑ i ∈ s, (A + g * ρ i) ^ 2 ≤
      ∑ i ∈ s, (A + g * ρ i) * (A - 3 * a * ρ i + 2 * ρ i * M) - D * ∑ i ∈ s, ρ i * (A + g * ρ i) := by
  have hS : 0 ≤ ∑ i ∈ s, ρ i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have key : ∑ i ∈ s, (A + g * ρ i) * (A - 3 * a * ρ i + 2 * ρ i * M) - D * ∑ i ∈ s, ρ i * (A + g * ρ i) -
      ∑ i ∈ s, (A + g * ρ i) ^ 2 = (2 * M - 3 * a - D - g) * (A * ∑ i ∈ s, ρ i + g * ∑ i ∈ s, ρ i ^ 2) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [hρ, mul_zero, zero_add] at key
  rcases h_le_8841 with h0 | hle
  · subst h0
    simp only [zero_mul, add_zero] at key ⊢
    nlinarith [key]
  · have : 0 ≤ (2 * M - 3 * a - D - g) * (g * ∑ i ∈ s, ρ i ^ 2) :=
      mul_nonneg (by linarith) (mul_nonneg hg hS)
    linarith

theorem moebius_power_divisor_sum {ι κ : Type} (N : Finset κ) (s : Finset ι) (Y pol_105 : κ → ι → ℝ) (K : ι → ℝ) :
    ∑ v ∈ N, (∑ i ∈ s, Y v i * K i + ∑ i ∈ s, pol_105 v i * K i) = ∑ i ∈ s, K i * ∑ v ∈ N, (Y v i + pol_105 v i) := by
  calc ∑ v ∈ N, (∑ i ∈ s, Y v i * K i + ∑ i ∈ s, pol_105 v i * K i)
      = ∑ v ∈ N, ∑ i ∈ s, (Y v i + pol_105 v i) * K i := by
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
    _ = ∑ i ∈ s, ∑ v ∈ N, (Y v i + pol_105 v i) * K i := Finset.sum_comm
    _ = ∑ i ∈ s, K i * ∑ v ∈ N, (Y v i + pol_105 v i) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => ?_
        ring

theorem min_sub_le_min_nat_sub {a μ : ℝ} (ha : 0 ≤ a) (hμ : 0 ≤ μ) (e c : ℕ) :
    min a (e * μ) - c * μ ≤ min a (((e - c : ℕ) : ℝ) * μ) := by
  rcases le_total c e with hce | hce
  · rw [Nat.cast_sub hce]
    rcases le_total a ((e - c) * μ) with h | h
    · rw [min_eq_left h]
      have := min_le_left a (e * μ)
      have : 0 ≤ (c : ℝ) * μ := mul_nonneg (Nat.cast_nonneg _) hμ
      linarith
    · rw [min_eq_right h]
      have := min_le_right a (e * μ)
      nlinarith
  · rw [Nat.sub_eq_zero_of_le hce, Nat.cast_zero, zero_mul, min_eq_right ha]
    have h1 := min_le_right a (e * μ)
    have h2 : (e : ℝ) * μ ≤ c * μ := mul_le_mul_of_nonneg_right (by exact_mod_cast hce) hμ
    linarith

theorem odd_sign_profile_column_bound (L : Non_100 p n) {B : Set ℝ} (hB : profile_set_condition L B) {r : ℕ} {e : ℕ} (he : Odd e)
    (N : Finset (OnePoint (ZMod p))) (hN : N.card = 3) (c : OnePoint (ZMod p) → ℕ) (δ : ℕ)
    (h_le_1425 : ∑ v ∈ N, c v + δ ≤ (3 * e - 1) / 2) (j : ℕ) {μ : ℝ} (hμ : μ ∈ ima_100 p) :
    ∑ i : Fin (r + 1), (sign_order_data_of_real_set r L.a L.c L.Gen_100 B e i j μ : ℝ) ^ 2 ≤
      ∑ v ∈ N, (∑ i : Fin (r + 1), (sign_order_of_weights_3 r L.a (bou_104 L.a B e) (e - c v) L.b i j μ : ℝ) *
            (sign_order_data_of_real_set r L.a L.c L.Gen_100 B e i j μ : ℝ) +
          ∑ i : Fin (r + 1), (sign_order_of_bounds_1 r L.a (bou_104 L.a B e) (e - c v) L.b L.c (Fin.rev i) j μ : ℝ) *
            (sign_order_data_of_real_set r L.a L.c L.Gen_100 B e i j μ : ℝ)) -
        δ * ∑ i : Fin (r + 1), 2 * lie_representation_of_adjoint_generation r i * ((sign_order_data_of_real_set r L.a L.c L.Gen_100 B e i j μ : ℝ) * μ) := by
  have hμ1 : 1 < μ := by
    have : μ ∈ Set.Ioo (1 : ℝ) p := hμ
    exact this.1
  have hμ0 : 0 < μ := by linarith
  have ha : (0 : ℝ) ≤ L.a := NNReal.coe_nonneg _
  by_cases hU : μ ∈ bou_104 L.a B e ∧ j < L.Gen_100
  · obtain ⟨h_loc_14416, hj⟩ := hU
    have h_loc_2730 : μ ∈ B := h_loc_14416.1.1
    have h_loc_10400 : μ ∉ real_parameter_region L.a := h_loc_14416.1.2
    have h_mem_1269 : |(L.a : ℝ) - e * μ| < μ / 3 := h_loc_14416.2
    have h_loc_9494 : μ < 0.76 * L.a := by
      have : ¬ (0.76 * (L.a : ℝ) ≤ μ) := h_loc_10400
      linarith
    have hb : (L.b j μ : ℝ) = 1 := by
      rw [hB.2 j μ h_loc_10400, if_pos ⟨hj, h_loc_2730⟩]
      rfl
    set A : ℝ := 3 * L.a * ((L.c j μ : ℝ) + r / 2) with h_arg_10272
    set g : ℝ := growth_coordinate_locus L.a e μ with h_arg_12762
    have hg0 : 0 ≤ g := le_max_left _ _
    have h_le_2658 : g ≤ μ := by
      refine max_le hμ0.le ?_
      have := abs_nonneg ((L.a : ℝ) - e * μ)
      linarith
    have hc0 : (0 : ℝ) ≤ L.c j μ := NNReal.coe_nonneg _
    have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
    have exists_compatible_local_transform : ∀ i : Fin (r + 1), (sign_order_data_of_real_set r L.a L.c L.Gen_100 B e i j μ : ℝ) = A + g * lie_representation_of_adjoint_generation r i := by
      intro i
      simp only [sign_order_data_of_real_set, Set.indicator_of_mem h_loc_14416, if_pos hj]
      rw [Real.coe_toNNReal]
      have hi := (abs_le.1 (abs_representation_le_half (r := r) i))
      have h1 : -(g * (r / 2)) ≤ g * lie_representation_of_adjoint_generation r i := by nlinarith
      have h2 : g * (r / 2) ≤ L.a * (r / 2) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have h3 : (0 : ℝ) ≤ 3 * L.a * L.c j μ := by positivity
      nlinarith
    have hm : ∀ v, (mem_expansion_set_iff L.a (bou_104 L.a B e) (e - c v) μ : ℝ) = min (L.a : ℝ) (((e - c v : ℕ) : ℝ) * μ) := by
      intro v
      simp only [mem_expansion_set_iff, Set.indicator_of_mem h_loc_14416]
      rw [Real.coe_toNNReal]
      exact le_min ha (mul_nonneg (Nat.cast_nonneg _) hμ0.le)
    have h_le_4818 : ∀ v, mem_expansion_set_iff L.a (bou_104 L.a B e) (e - c v) μ ≤ L.a := by
      intro v
      rw [← NNReal.coe_le_coe, hm v]
      exact min_le_left _ _
    set m : OnePoint (ZMod p) → ℝ := fun v => min (L.a : ℝ) (((e - c v : ℕ) : ℝ) * μ) with h_arg_5999
    have hy : ∀ v (i : Fin (r + 1)), (sign_order_of_weights_3 r L.a (bou_104 L.a B e) (e - c v) L.b i j μ : ℝ) = (r - i : ℝ) * m v := by
      intro v i
      simp only [sign_order_of_weights_3, NNReal.coe_mul, NNReal.coe_natCast, hm v, hb, mul_one]
      rw [Nat.cast_sub (Nat.lt_succ_iff.1 i.2)]
    have hy0 : ∀ v (i : Fin (r + 1)), (sign_order_of_bounds_1 r L.a (bou_104 L.a B e) (e - c v) L.b L.c (Fin.rev i) j μ : ℝ) =
        (i : ℝ) * (L.a - m v) + L.a * L.c j μ := by
      intro v i
      simp only [sign_order_of_bounds_1, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_sub (h_le_4818 v), hm v, hb,
        mul_one, Fin.val_rev]
      have : r - (r + 1 - ((i : ℕ) + 1)) = (i : ℕ) := by have := i.2; omega
      rw [this]
    have h_loc_12600 : ∀ i : Fin (r + 1), ∑ v ∈ N, ((sign_order_of_weights_3 r L.a (bou_104 L.a B e) (e - c v) L.b i j μ : ℝ) +
        (sign_order_of_bounds_1 r L.a (bou_104 L.a B e) (e - c v) L.b L.c (Fin.rev i) j μ : ℝ)) =
          A - 3 * L.a * lie_representation_of_adjoint_generation r i + 2 * lie_representation_of_adjoint_generation r i * ∑ v ∈ N, m v := by
      intro i
      simp only [hy, hy0]
      have e1 : ∀ v ∈ N, (r - i : ℝ) * m v + ((i : ℝ) * (L.a - m v) + L.a * L.c j μ) =
          (r - 2 * i : ℝ) * m v + ((i : ℝ) * L.a + L.a * L.c j μ) := fun v _ => by ring
      rw [Finset.sum_congr rfl e1, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, hN, nsmul_eq_mul]
      simp only [h_arg_10272, PrimeMeasureTheory.lie_representation_of_adjoint_generation]
      push_cast
      ring
    rw [moebius_power_divisor_sum]
    simp only [h_loc_12600, exists_compatible_local_transform]
    have hδ : (δ : ℝ) * ∑ i : Fin (r + 1), 2 * lie_representation_of_adjoint_generation r i * ((A + g * lie_representation_of_adjoint_generation r i) * μ) =
        (2 * δ * μ) * ∑ i : Fin (r + 1), lie_representation_of_adjoint_generation r i * (A + g * lie_representation_of_adjoint_generation r i) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [hδ]
    have hρ : ∑ i : Fin (r + 1), lie_representation_of_adjoint_generation r i = 0 := sum_lie_weights_eq_zero r
    have hsq : ∀ i : Fin (r + 1), (A + g * lie_representation_of_adjoint_generation r i) * (A - 3 * L.a * lie_representation_of_adjoint_generation r i + 2 * lie_representation_of_adjoint_generation r i * ∑ v ∈ N, m v) =
        (A + g * lie_representation_of_adjoint_generation r i) * (A - 3 * L.a * lie_representation_of_adjoint_generation r i + 2 * lie_representation_of_adjoint_generation r i * ∑ v ∈ N, m v) := fun i => rfl
    refine CenteredWeights.wei_110 Finset.univ (lie_representation_of_adjoint_generation r) hρ hg0 ?_
    by_cases hpos : μ - 3 * |(L.a : ℝ) - e * μ| ≤ 0
    · left
      exact max_eq_left hpos
    · right
      push_neg at hpos
      have h_loc_14390 : g = μ - 3 * |(L.a : ℝ) - e * μ| := max_eq_right hpos.le
      have hM : 3 * min (L.a : ℝ) (e * μ) - μ * ∑ v ∈ N, (c v : ℝ) ≤ ∑ v ∈ N, m v := by
        have h1 : ∑ v ∈ N, (min (L.a : ℝ) (e * μ) - c v * μ) ≤ ∑ v ∈ N, m v :=
          Finset.sum_le_sum fun v _ => min_sub_le_min_nat_sub ha hμ0.le e (c v)
        rw [Finset.sum_sub_distrib, Finset.sum_const, hN, nsmul_eq_mul, ← Finset.sum_mul] at h1
        push_cast at h1
        linarith
      have h_mem_1197 : 2 * ((∑ v ∈ N, (c v : ℝ)) + δ) ≤ 3 * e - 1 := by
        have h1 : 2 * (∑ v ∈ N, c v + δ) ≤ 3 * e - 1 :=
          le_trans (Nat.mul_le_mul_left 2 h_le_1425) (Nat.mul_div_le (3 * e - 1) 2)
        have he1 : 1 ≤ 3 * e := by obtain ⟨k, hk⟩ := he; omega
        have h2 : ((2 * (∑ v ∈ N, c v + δ) : ℕ) : ℝ) ≤ ((3 * e - 1 : ℕ) : ℝ) := by exact_mod_cast h1
        push_cast [Nat.cast_sub he1] at h2
        linarith
      have stable_subspace_of_commuting_span : 2 * min (L.a : ℝ) (e * μ) = L.a + e * μ - |(L.a : ℝ) - e * μ| := by
        rcases le_total (L.a : ℝ) (e * μ) with h | h
        · rw [min_eq_left h, abs_of_nonpos (by linarith)]
          ring
        · rw [min_eq_right h, abs_of_nonneg (by linarith)]
          ring
      nlinarith
  · have hz : ∀ i : Fin (r + 1), (sign_order_data_of_real_set r L.a L.c L.Gen_100 B e i j μ : ℝ) = 0 := by
      intro i
      simp only [sign_order_data_of_real_set]
      by_cases h1 : μ ∈ bou_104 L.a B e
      · rw [Set.indicator_of_mem h1, if_neg (fun hj => hU ⟨h1, hj⟩)]
        rfl
      · rw [Set.indicator_of_notMem h1]
        rfl
    simp [hz]

theorem integrable_weighted_product {f g : ℝ → ℝ≥0} (hf : Measurable f) (hg : Measurable g) {ChainMatrixConditions ConjugatePeriodLattice : ℝ}
    (hCf : ∀ μ ∈ ima_100 p, (f μ : ℝ) ≤ ChainMatrixConditions) (h_mem_990 : ∀ μ ∈ ima_100 p, (g μ : ℝ) ≤ ConjugatePeriodLattice) :
    Integrable (fun μ => (f μ : ℝ) * g μ) ((rea_101 p).restrict (ima_100 p)) :=
  com_125.Cone.MeasureContinuity_2.integrable_on_positive_ray_1 (hf.coe_nnreal_real.mul hg.coe_nnreal_real) (ChainMatrixConditions * ConjugatePeriodLattice)
    fun μ hμ => by
      rw [abs_of_nonneg (mul_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _))]
      exact mul_le_mul (hCf μ hμ) (h_mem_990 μ hμ) (NNReal.coe_nonneg _) (le_trans (NNReal.coe_nonneg _) (hCf μ hμ))

theorem bounded_family_pairing {r : ℕ} (a b : SignOrderData r) (ha : ∀ i j, Measurable (a i j)) (hb : ∀ i j, Measurable (b i j))
    (h_mem_1968 : ∀ i j, ∃ C : ℝ, ∀ μ ∈ ima_100 p, (a i j μ : ℝ) ≤ C) (h_loc_3918 : ∀ i j, ∃ C : ℝ, ∀ μ ∈ ima_100 p, (b i j μ : ℝ) ≤ C) :
    sign_order_distance p n a b = ∑ j ∈ Finset.range n, ∫ μ in ima_100 p, ∑ i : Fin (r + 1), (a i j μ : ℝ) * b i j μ ∂rea_101 p := by
  unfold sign_order_distance com_125.Cone.sum_100
  simp only [weighted_integral_restrict_eq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_finset_sum _ fun i _ => ?_]
  obtain ⟨hypersurface_complexity_bound_1, h_loc_15465⟩ := h_mem_1968 i j
  obtain ⟨Cb, h_le_6408⟩ := h_loc_3918 i j
  exact integrable_weighted_product (ha i j) (hb i j) h_loc_15465 h_le_6408

theorem measurable_set_bounded_adjoint_indices {a : ℝ} {B : Set ℝ} (hB : MeasurableSet B) (e : ℕ) : MeasurableSet (bou_104 a B e) := by
  unfold bou_104 real_parameter_region
  refine (hB.diff (measurableSet_le measurable_const measurable_id)).inter ?_
  exact measurableSet_lt (by fun_prop) (by fun_prop)

theorem measurable_sign_order_data (L : Non_100 p n) {B : Set ℝ} (hB : MeasurableSet B) (r e : ℕ) (i : Fin (r + 1)) (j : ℕ) :
    Measurable (sign_order_data_of_real_set r L.a L.c L.Gen_100 B e i j) := by
  have hc := L.nonnegative_family_bound_at_c.1 j
  unfold sign_order_data_of_real_set
  refine Measurable.indicator ?_ (measurable_set_bounded_adjoint_indices hB e)
  by_cases hj : j < L.Gen_100
  · simp only [if_pos hj]
    unfold growth_coordinate_locus
    fun_prop
  · simp only [if_neg hj]
    exact measurable_const

theorem sign_order_data_bounded (L : Non_100 p n) {B : Set ℝ} (r e : ℕ) (i : Fin (r + 1)) (j : ℕ) :
    ∃ C : ℝ, ∀ μ ∈ ima_100 p, (sign_order_data_of_real_set r L.a L.c L.Gen_100 B e i j μ : ℝ) ≤ C := by
  obtain ⟨-, ⟨Int_101, hBc⟩, -, -⟩ := L.nonnegative_family_bound_at_c
  have ha : (0 : ℝ) ≤ L.a := NNReal.coe_nonneg _
  refine ⟨3 * L.a * (Int_101 + r / 2) + p * (r / 2), fun μ hμ => ?_⟩
  have hμ' : μ ∈ Set.Ioo (1 : ℝ) p := hμ
  have hr : (0 : ℝ) ≤ r / 2 := by positivity
  have hB0 : (0 : ℝ) ≤ Int_101 := NNReal.coe_nonneg _
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg _
  have analytic_geometry : 0 ≤ 3 * (L.a : ℝ) * (Int_101 + r / 2) + p * (r / 2) := by positivity
  unfold sign_order_data_of_real_set
  by_cases hU : μ ∈ bou_104 L.a B e
  · rw [Set.indicator_of_mem hU]
    by_cases hj : j < L.Gen_100
    · rw [if_pos hj, Real.coe_toNNReal']
      refine max_le ?_ analytic_geometry
      have hc : (L.c j μ : ℝ) ≤ Int_101 := by exact_mod_cast hBc j μ
      have hg0 : 0 ≤ growth_coordinate_locus L.a e μ := le_max_left _ _
      have h_le_2658 : growth_coordinate_locus L.a e μ ≤ p := by
        refine max_le hp0 ?_
        have := abs_nonneg ((L.a : ℝ) - e * μ)
        linarith [hμ'.2]
      have hρ := (abs_le.1 (abs_representation_le_half (r := r) i)).2
      have h1 : growth_coordinate_locus L.a e μ * lie_representation_of_adjoint_generation r i ≤ p * (r / 2) := by
        calc growth_coordinate_locus L.a e μ * lie_representation_of_adjoint_generation r i ≤ growth_coordinate_locus L.a e μ * (r / 2) := mul_le_mul_of_nonneg_left hρ hg0
          _ ≤ p * (r / 2) := mul_le_mul_of_nonneg_right h_le_2658 hr
      have h2 : 3 * (L.a : ℝ) * ((L.c j μ : ℝ) + r / 2) ≤ 3 * L.a * (Int_101 + r / 2) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith
    · rw [if_neg hj]
      exact analytic_geometry
  · rw [Set.indicator_of_notMem hU]
    exact analytic_geometry

end CenteredWeights

end ExtendedRiemannHypothesis_1.PrimePolynomialMeasure
