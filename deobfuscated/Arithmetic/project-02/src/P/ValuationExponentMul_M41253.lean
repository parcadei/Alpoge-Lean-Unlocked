import P.WeightedNormMulLe_M21367
import P.InfinitePlaceApplyLeHouse_M29761
import P.IdealNormConditionHolds_M91635

open scoped BigOperators
noncomputable section
namespace w_arith.Flat.One
open NumberField translated_modular_norm w_arith.AllDegreesForm_1 Module IsDedekindDomain
open w_arith.Flat.LieFactorIsomorphism.dedekind_field_bound (paired_integrals_nonneg min_order_le_order_add_2 valuation_neg sum_multiplicity_eq_log_abs_norm weighted_log_sum_eq_log_abs_norm log_abs_norm_eq_sum_infinite_places
  infinite_place_apply_le_house_1 finite_place_add_le finite_place_sub_le_max_2)

namespace dedekind_field_bound
variable {F : Type} [Field F] [NumberField F]

def select_triple_index (o : Fin 3 → ℕ) : Fin 3 :=
  if o 1 ≤ o 0 then (if o 2 ≤ o 0 then 0 else 2) else (if o 2 ≤ o 1 then 1 else 2)

def selected_coordinate_2 (V : Fin 3 → ℝ) : Fin 3 :=
  if V 0 ≤ V 1 then (if V 0 ≤ V 2 then 0 else 2) else (if V 1 ≤ V 2 then 1 else 2)

theorem argmax_fin_three_spec (o : Fin 3 → ℕ) : o (select_triple_index o) = max (o 0) (max (o 1) (o 2)) := by
  unfold select_triple_index
  split_ifs <;> omega

theorem eq_zero_of_vanishes_on_real {R : Type} [CommRing R] (a b : R) : exists_branched_fibers_and_pullback 0 a b = b := by simp [exists_branched_fibers_and_pullback, coordinate_derivative_of_simple_root]

theorem first_difference {R : Type} [CommRing R] (a b : R) : exists_branched_fibers_and_pullback 1 a b = b - a := by simp [exists_branched_fibers_and_pullback, coordinate_derivative_of_simple_root]

theorem reduce_mod_prime_eq_single {R : Type} [CommRing R] (a b : R) : exists_branched_fibers_and_pullback 2 a b = b + a := by simp [exists_branched_fibers_and_pullback, coordinate_derivative_of_simple_root]

theorem valuation_exponent_mul (v : HeightOneSpectrum (𝓞 F)) {x y : 𝓞 F} (hx : x ≠ 0) (hy : y ≠ 0) :
    valuation_pow_degree_le_of_total_degree_le v (x * y) = valuation_pow_degree_le_of_total_degree_le v x + valuation_pow_degree_le_of_total_degree_le v y := by
  unfold valuation_pow_degree_le_of_total_degree_le
  rw [← Ideal.span_singleton_mul_span_singleton]
  refine multiplicity_mul (Ideal.prime_of_isPrime v.ne_bot v.isPrime) ?_
  rw [Ideal.span_singleton_mul_span_singleton]
  exact FiniteMultiplicity.of_not_isUnit (by rw [Ideal.isUnit_iff]; exact v.isPrime.ne_top)
    (by rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]; exact mul_ne_zero hx hy)

theorem coe_integer_two : ((2 : 𝓞 F) : F) = 2 := by
  rw [RingOfIntegers.coe_eq_algebraMap, map_ofNat]

theorem infinite_place_two (w : InfinitePlace F) : w (2 : F) = 2 := by
  rw [← InfinitePlace.norm_embedding_eq, map_ofNat]
  norm_num

theorem three_mul_log_le {P A B θ : ℝ} (hP : 0 < P) (hA : 0 < A) (hB : 0 < B) (h1 : P ≤ 2 * Real.exp θ)
    (h2 : P * P ≤ 8 * (A * B)) : 3 * Real.log P ≤ Real.log A + Real.log B + θ + 4 := by
  have e1 : Real.log (2 * Real.exp θ) = Real.log 2 + θ := by
    rw [Real.log_mul two_ne_zero (Real.exp_pos θ).ne', Real.log_exp]
  have e2 : Real.log (8 * (A * B)) = 3 * Real.log 2 + (Real.log A + Real.log B) := by
    rw [Real.log_mul (by norm_num) (mul_pos hA hB).ne', Real.log_mul hA.ne' hB.ne',
      show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
    push_cast
    ring
  have spe_100 : Real.log (P * P) = 2 * Real.log P := by rw [Real.log_mul hP.ne' hP.ne']; ring
  have l1 := Real.log_le_log hP h1
  have exists_square_decomposition_of_quartic := Real.log_le_log (mul_pos hP hP) h2
  have h := Real.log_two_lt_d9
  rw [e1] at l1
  rw [e2, spe_100] at exists_square_decomposition_of_quartic
  linarith

theorem reduced_gram_coordinate_bound {P A B : ℝ} (hP : 0 ≤ P) (hA : P ≤ 3 * A) (hB : P ≤ 2 * B) : P * P ≤ 8 * (A * B) := by
  have h_ne_zero_861 : 0 ≤ A := by linarith
  have hB0 : 0 ≤ B := by linarith
  have h := mul_le_mul hA hB hP (by linarith)
  have e : 3 * A * (2 * B) = 6 * (A * B) := by ring
  nlinarith [mul_nonneg h_ne_zero_861 hB0]

theorem prime_matrix_derivation_condition (V : Fin 3 → ℝ) (θ : ℝ) (hV : ∀ i, 0 < V i) (h0 : 2 * V 0 ≤ V 1 + V 2)
    (h1 : V 1 ≤ 2 * V 0 + V 2) (h2 : V 2 ≤ 2 * V 0 + V 1) (hθ : ∀ i, V i ≤ Real.exp θ) :
    3 * Real.log (max (V 1) (2 * V 0)) ≤
      Real.log (V 0) + Real.log (V 1) + Real.log (V 2) + (θ - Real.log (V (selected_coordinate_2 V))) + 4 ∧
    Real.log (V 0) + Real.log (V 1) + Real.log (V 2) + (θ - Real.log (V (selected_coordinate_2 V))) ≤ 3 * θ := by
  have hl : ∀ i, Real.log (V i) ≤ θ := fun i => (Real.log_le_iff_le_exp (hV i)).2 (hθ i)
  have hP : 0 < max (V 1) (2 * V 0) := lt_max_of_lt_left (hV 1)
  have e0 := hθ 0
  have e1 := hθ 1
  have hE := Real.exp_pos θ
  have hPe : max (V 1) (2 * V 0) ≤ 2 * Real.exp θ := max_le (by linarith) (by linarith)
  have analytic_at_of_local_condition := hl 0
  have l1 := hl 1
  have exists_square_decomposition_of_quartic := hl 2
  have p0 := hV 0
  have p1 := hV 1
  have p2 := hV 2
  unfold selected_coordinate_2
  split_ifs with c1 c2 curve_point_vanishing_of_fiber_hypotheses <;> (try push_neg at *) <;>
    first
    | (have k := three_mul_log_le hP p2 p1 hPe (reduced_gram_coordinate_bound hP.le (max_le (by linarith) (by linarith))
          (max_le (by linarith) (by linarith)))
       constructor <;> linarith)
    | (have k := three_mul_log_le hP p0 p1 hPe (reduced_gram_coordinate_bound hP.le (max_le (by linarith) (by linarith))
          (max_le (by linarith) (by linarith)))
       constructor <;> linarith)
    | (have k := three_mul_log_le hP p2 p0 hPe (reduced_gram_coordinate_bound hP.le (max_le (by linarith) (by linarith))
          (max_le (by linarith) (by linarith)))
       constructor <;> linarith)

end dedekind_field_bound

open dedekind_field_bound in
theorem dedekind_field_bound_holds_1 : dedekind_field_bound := by
  classical
  intro F _ _ x Δ θ a b hB
  obtain ⟨hx2, hl⟩ := hB.eq
  have hb : b ≠ 0 := by simpa [eq_zero_of_vanishes_on_real] using hl 0
  have hp : b - a ≠ 0 := by simpa [first_difference] using hl 1
  have hc : b + a ≠ 0 := by simpa [reduce_mod_prime_eq_single] using hl 2
  have h2 : (2 : 𝓞 F) ≠ 0 := two_ne_zero
  have hq : (2 * b : 𝓞 F) ≠ 0 := mul_ne_zero h2 hb
  have h_loc_17049 : ((2 * b : 𝓞 F) : F) ≠ 0 := by exact_mod_cast hq
  have hx : x = ((b - a : 𝓞 F) : F) / ((2 * b : 𝓞 F) : F) := by
    rw [eq_div_iff h_loc_17049, ← hx2]
    push_cast [coe_integer_two]
    ring
  subst hx
  set d : ℝ := (finrank ℚ F : ℝ) with hd
  have hsum : ∑ w : InfinitePlace F, (w.mult : ℝ) = d := by
    rw [hd, ← InfinitePlace.sum_mult_eq, Nat.cast_sum]
  have hmn : ∀ w : InfinitePlace F, (0 : ℝ) ≤ w.mult := fun w => Nat.cast_nonneg _
  have hz : 2 * b * (b - a) * (b + a) ≠ 0 := mul_ne_zero (mul_ne_zero hq hp) hc
  have hI : Ideal.span {2 * b * (b - a) * (b + a)} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  obtain ⟨T, mem_of_commutator_vanishes⟩ : ∃ T : Finset (HeightOneSpectrum (𝓞 F)),
      ∀ v, v ∈ T ↔ 2 * b * (b - a) * (b + a) ∈ v.asIdeal :=
    ⟨(Ideal.finite_factors hI).toFinset, fun v => by
      rw [Set.Finite.mem_toFinset]; exact Ideal.dvd_span_singleton⟩
  have h_loc_14376 : ∀ v : HeightOneSpectrum (𝓞 F), (2 : 𝓞 F) ∈ v.asIdeal → v ∈ T := fun v h =>
    (mem_of_commutator_vanishes v).2 (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ h)))
  have h_loc_7256 : ∀ v : HeightOneSpectrum (𝓞 F), 2 * b ∈ v.asIdeal → v ∈ T := fun v h =>
    (mem_of_commutator_vanishes v).2 (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ h))
  have h_loc_14273 : ∀ v : HeightOneSpectrum (𝓞 F), b ∈ v.asIdeal → v ∈ T := fun v h =>
    h_loc_7256 v (Ideal.mul_mem_left _ _ h)
  have h_loc_13791 : ∀ v : HeightOneSpectrum (𝓞 F), b - a ∈ v.asIdeal → v ∈ T := fun v h =>
    (mem_of_commutator_vanishes v).2 (Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ h))
  have h_loc_8898 : ∀ v : HeightOneSpectrum (𝓞 F), b + a ∈ v.asIdeal → v ∈ T := fun v h =>
    (mem_of_commutator_vanishes v).2 (Ideal.mul_mem_left _ _ h)
  have indexed_substitution_condition : ∀ z : 𝓞 F, z ≠ 0 → (∀ v : HeightOneSpectrum (𝓞 F), z ∈ v.asIdeal → v ∈ T) →
      ∑ v ∈ T, (valuation_pow_degree_le_of_total_degree_le v z : ℝ) * paired_integrals_eq_diagonal v = ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (z : F)) :=
    fun z hz h_loc_16434 => (weighted_log_sum_eq_log_abs_norm hz T h_loc_16434).trans (log_abs_norm_eq_sum_infinite_places hz)
  have h_loc_25065 := indexed_substitution_condition b hb h_loc_14273
  have h_loc_9243 := indexed_substitution_condition (b - a) hp h_loc_13791
  have h_loc_4068 := indexed_substitution_condition (b + a) hc h_loc_8898
  have h_mem_2205 : ∑ v ∈ T, (valuation_pow_degree_le_of_total_degree_le v (2 : 𝓞 F) : ℝ) * paired_integrals_eq_diagonal v = d * Real.log 2 := by
    rw [indexed_substitution_condition 2 h2 h_loc_14376, ← hsum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [coe_integer_two, infinite_place_two]
  have hwq : ∀ w : InfinitePlace F, w ((2 * b : 𝓞 F) : F) = 2 * w ((b : 𝓞 F) : F) := fun w => by
    rw [show ((2 * b : 𝓞 F) : F) = 2 * ((b : 𝓞 F) : F) by push_cast [coe_integer_two]; ring, map_mul, infinite_place_two]
  have hpos : ∀ (w : InfinitePlace F) (z : 𝓞 F), z ≠ 0 → 0 < w (z : F) := fun w z hz =>
    w.pos_iff.mpr (by exact_mod_cast hz)
  have HH : d * AbcStatement_1.ht (((b - a : 𝓞 F) : F) / ((2 * b : 𝓞 F) : F)) +
      Real.log (Ideal.absNorm (Ideal.span {b - a, 2 * b})) =
      ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max (w ((b - a : 𝓞 F) : F)) (2 * w ((b : 𝓞 F) : F))) := by
    have h_loc_9366 := w_arith.F.ideal_norm_condition_holds_1 F (b - a) (2 * b) hq
    unfold w_arith.F.log_residue_norm at h_loc_9366
    rw [log_abs_norm_eq_sum_infinite_places hq] at h_loc_9366
    rw [h_loc_9366, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    have e : max 1 (w (((b - a : 𝓞 F) : F) / ((2 * b : 𝓞 F) : F))) =
        max (w ((b - a : 𝓞 F) : F)) (w ((2 * b : 𝓞 F) : F)) / w ((2 * b : 𝓞 F) : F) := by
      rw [map_div₀, ← max_div_div_right (hpos w _ hq).le, div_self (hpos w _ hq).ne', max_comm]
    rw [← mul_add, e, Real.log_div (lt_max_of_lt_right (hpos w _ hq)).ne' (hpos w _ hq).ne', hwq]
    ring
  have hlo_136 : Ideal.span {b - a, 2 * b} ≠ ⊥ := by
    intro h
    have hm : 2 * b ∈ Ideal.span {b - a, 2 * b} := Ideal.subset_span (by simp)
    rw [h, Ideal.mem_bot] at hm
    exact hq hm
  have weighted_atlas_transform := sum_multiplicity_eq_log_abs_norm hlo_136 T
    (fun v wed_100 => h_loc_7256 v ((Ideal.dvd_iff_le.mp wed_100) (Ideal.subset_span (by simp))))
  have h_loc_2456 : ∀ v : HeightOneSpectrum (𝓞 F),
      multiplicity v.asIdeal (Ideal.span {b - a, 2 * b}) = min (valuation_pow_degree_le_of_total_degree_le v (b - a)) (valuation_pow_degree_le_of_total_degree_le v (2 * b)) := by
    intro v
    have h1 : Ideal.span {b - a} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
    have h3 : Ideal.span {2 * b} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
    rw [Ideal.span_insert, HeightOneSpectrum.multiplicity_sup v h1 h3]
    rfl
  simp only [h_loc_2456] at weighted_atlas_transform
  have hvx : ∀ v : HeightOneSpectrum (𝓞 F),
      v.valuation F (((b - a : 𝓞 F) : F) / ((2 * b : 𝓞 F) : F)) = v.intValuation (b - a) / v.intValuation (2 * b) ∧
      v.valuation F (((b - a : 𝓞 F) : F) / ((2 * b : 𝓞 F) : F) - 1) =
        v.intValuation (b + a) / v.intValuation (2 * b) := by
    intro v
    have e : ((b - a : 𝓞 F) : F) / ((2 * b : 𝓞 F) : F) - 1 = ((-(b + a) : 𝓞 F) : F) / ((2 * b : 𝓞 F) : F) := by
      rw [div_sub_one h_loc_17049]
      congr 1
      push_cast [coe_integer_two]
      ring
    rw [e, map_div₀, map_div₀]
    refine ⟨?_, ?_⟩ <;>
      simp only [RingOfIntegers.coe_eq_algebraMap, HeightOneSpectrum.valuation_of_algebraMap, Valuation.map_neg]
  have h_loc_17465 : ∀ v : HeightOneSpectrum (𝓞 F),
      (v.valuation F (((b - a : 𝓞 F) : F) / ((2 * b : 𝓞 F) : F)) ≠ 1 ∨
        v.valuation F (((b - a : 𝓞 F) : F) / ((2 * b : 𝓞 F) : F) - 1) ≠ 1) → v ∈ T := by
    intro v wed_100
    by_contra h_loc_17048
    have h := mt (mem_of_commutator_vanishes v).2 h_loc_17048
    have h3 : b + a ∉ v.asIdeal := fun h' => h (Ideal.mul_mem_left _ _ h')
    have h1 : b - a ∉ v.asIdeal := fun h' => h (Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ h'))
    have h0 : 2 * b ∉ v.asIdeal := fun h' => h (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ h'))
    rw [← HeightOneSpectrum.intValuation_eq_one_iff] at h0 h1 h3
    obtain ⟨e1, e2⟩ := hvx v
    rw [e1, e2, h0, h1, h3, div_one] at wed_100
    simp at wed_100
  have hunit : ∀ v : HeightOneSpectrum (𝓞 F),
      v.valuation F (((b - a : 𝓞 F) : F) / ((2 * b : 𝓞 F) : F)) = 1 →
      v.valuation F (((b - a : 𝓞 F) : F) / ((2 * b : 𝓞 F) : F) - 1) = 1 →
      valuation_pow_degree_le_of_total_degree_le v (b - a) = valuation_pow_degree_le_of_total_degree_le v (2 * b) ∧ valuation_pow_degree_le_of_total_degree_le v (b + a) = valuation_pow_degree_le_of_total_degree_le v (2 * b) := by
    intro v h1 h3
    obtain ⟨e1, e2⟩ := hvx v
    have hqv : v.intValuation (2 * b) ≠ 0 := v.intValuation_ne_zero _ hq
    rw [e1, div_eq_one_iff_eq hqv, v.intValuation_eq_exp_neg_multiplicity hp,
      v.intValuation_eq_exp_neg_multiplicity hq, WithZero.exp_inj] at h1
    rw [e2, div_eq_one_iff_eq hqv, v.intValuation_eq_exp_neg_multiplicity hc,
      v.intValuation_eq_exp_neg_multiplicity hq, WithZero.exp_inj] at h3
    unfold valuation_pow_degree_le_of_total_degree_le
    omega
  have h_loc_11950 : ∀ v : HeightOneSpectrum (𝓞 F),
      valuation_pow_degree_le_of_total_degree_le v (exists_branched_fibers_and_pullback (select_triple_index fun i => valuation_pow_degree_le_of_total_degree_le v (exists_branched_fibers_and_pullback i a b)) a b) = max (valuation_pow_degree_le_of_total_degree_le v b) (max (valuation_pow_degree_le_of_total_degree_le v (b - a)) (valuation_pow_degree_le_of_total_degree_le v (b + a))) ∧
      valuation_pow_degree_le_of_total_degree_le v (2 * b) = valuation_pow_degree_le_of_total_degree_le v 2 + valuation_pow_degree_le_of_total_degree_le v b ∧
      min (valuation_pow_degree_le_of_total_degree_le v (b - a)) (valuation_pow_degree_le_of_total_degree_le v (b + a)) ≤ valuation_pow_degree_le_of_total_degree_le v (2 * b) ∧
      min (valuation_pow_degree_le_of_total_degree_le v (2 * b)) (valuation_pow_degree_le_of_total_degree_le v (b - a)) ≤ valuation_pow_degree_le_of_total_degree_le v (b + a) ∧
      min (valuation_pow_degree_le_of_total_degree_le v (2 * b)) (valuation_pow_degree_le_of_total_degree_le v (b + a)) ≤ valuation_pow_degree_le_of_total_degree_le v (b - a) := by
    intro v
    refine ⟨?_, valuation_exponent_mul v h2 hb, ?_, ?_, ?_⟩
    · have h := argmax_fin_three_spec (fun i => valuation_pow_degree_le_of_total_degree_le v (exists_branched_fibers_and_pullback i a b))
      simp only [eq_zero_of_vanishes_on_real, first_difference, reduce_mod_prime_eq_single] at h
      exact h
    · have h := min_order_le_order_add_2 v hp hc (by rw [show b - a + (b + a) = 2 * b by ring]; exact hq)
      rwa [show b - a + (b + a) = 2 * b by ring] at h
    · have h := min_order_le_order_add_2 v hq (neg_ne_zero.mpr hp) (by rw [show 2 * b + -(b - a) = b + a by ring]; exact hc)
      rwa [valuation_neg, show 2 * b + -(b - a) = b + a by ring] at h
    · have h := min_order_le_order_add_2 v hq (neg_ne_zero.mpr hc) (by rw [show 2 * b + -(b + a) = b - a by ring]; exact hp)
      rwa [valuation_neg, show 2 * b + -(b + a) = b - a by ring] at h
  set S := T.filter (fun v => v.valuation F (((b - a : 𝓞 F) : F) / ((2 * b : 𝓞 F) : F)) ≠ 1 ∨
    v.valuation F (((b - a : 𝓞 F) : F) / ((2 * b : 𝓞 F) : F) - 1) ≠ 1) with h_loc_17124
  refine ⟨S, fun v => select_triple_index fun i => valuation_pow_degree_le_of_total_degree_le v (exists_branched_fibers_and_pullback i a b),
    fun w => selected_coordinate_2 fun i => w ((exists_branched_fibers_and_pullback i a b : 𝓞 F) : F), ?_⟩
  dsimp only
  have hprime : ∀ v ∈ T,
      (valuation_pow_degree_le_of_total_degree_le v b : ℝ) * paired_integrals_eq_diagonal v + (valuation_pow_degree_le_of_total_degree_le v (b - a) : ℝ) * paired_integrals_eq_diagonal v + (valuation_pow_degree_le_of_total_degree_le v (b + a) : ℝ) * paired_integrals_eq_diagonal v ≤
        (if v ∈ S then (valuation_pow_degree_le_of_total_degree_le v (exists_branched_fibers_and_pullback (select_triple_index fun i => valuation_pow_degree_le_of_total_degree_le v (exists_branched_fibers_and_pullback i a b)) a b) : ℝ) * paired_integrals_eq_diagonal v else 0) +
        3 * (((min (valuation_pow_degree_le_of_total_degree_le v (b - a)) (valuation_pow_degree_le_of_total_degree_le v (2 * b)) : ℕ) : ℝ) * paired_integrals_eq_diagonal v) + (valuation_pow_degree_le_of_total_degree_le v (2 : 𝓞 F) : ℝ) * paired_integrals_eq_diagonal v ∧
      (if v ∈ S then (valuation_pow_degree_le_of_total_degree_le v (exists_branched_fibers_and_pullback (select_triple_index fun i => valuation_pow_degree_le_of_total_degree_le v (exists_branched_fibers_and_pullback i a b)) a b) : ℝ) * paired_integrals_eq_diagonal v else 0) ≤
        (valuation_pow_degree_le_of_total_degree_le v b : ℝ) * paired_integrals_eq_diagonal v + (valuation_pow_degree_le_of_total_degree_le v (b - a) : ℝ) * paired_integrals_eq_diagonal v + (valuation_pow_degree_le_of_total_degree_le v (b + a) : ℝ) * paired_integrals_eq_diagonal v := by
    intro v wed_100
    obtain ⟨hM, hu, u1, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero⟩ := h_loc_11950 v
    have hm := paired_integrals_nonneg v
    by_cases h_mem_1658 : v ∈ S
    · rw [if_pos h_mem_1658]
      have n1 : valuation_pow_degree_le_of_total_degree_le v b + valuation_pow_degree_le_of_total_degree_le v (b - a) + valuation_pow_degree_le_of_total_degree_le v (b + a) ≤
          valuation_pow_degree_le_of_total_degree_le v (exists_branched_fibers_and_pullback (select_triple_index fun i => valuation_pow_degree_le_of_total_degree_le v (exists_branched_fibers_and_pullback i a b)) a b) +
            3 * min (valuation_pow_degree_le_of_total_degree_le v (b - a)) (valuation_pow_degree_le_of_total_degree_le v (2 * b)) + valuation_pow_degree_le_of_total_degree_le v (2 : 𝓞 F) := by
        rw [hM]; omega
      have power_growth_estimate_of_le_pow : valuation_pow_degree_le_of_total_degree_le v (exists_branched_fibers_and_pullback (select_triple_index fun i => valuation_pow_degree_le_of_total_degree_le v (exists_branched_fibers_and_pullback i a b)) a b) ≤
          valuation_pow_degree_le_of_total_degree_le v b + valuation_pow_degree_le_of_total_degree_le v (b - a) + valuation_pow_degree_le_of_total_degree_le v (b + a) := by
        rw [hM]; omega
      have r1 := mul_le_mul_of_nonneg_right ((Nat.cast_le (α := ℝ)).2 n1) hm
      have r2 := mul_le_mul_of_nonneg_right ((Nat.cast_le (α := ℝ)).2 power_growth_estimate_of_le_pow) hm
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at r1 r2
      constructor <;> linarith
    · rw [if_neg h_mem_1658]
      rw [h_loc_17124, Finset.mem_filter, not_and, not_or, not_not, not_not] at h_mem_1658
      obtain ⟨e1, e2⟩ := h_mem_1658 wed_100
      obtain ⟨f1, f2⟩ := hunit v e1 e2
      have n1 : valuation_pow_degree_le_of_total_degree_le v b + valuation_pow_degree_le_of_total_degree_le v (b - a) + valuation_pow_degree_le_of_total_degree_le v (b + a) ≤
          3 * min (valuation_pow_degree_le_of_total_degree_le v (b - a)) (valuation_pow_degree_le_of_total_degree_le v (2 * b)) + valuation_pow_degree_le_of_total_degree_le v (2 : 𝓞 F) := by
        omega
      have r1 := mul_le_mul_of_nonneg_right ((Nat.cast_le (α := ℝ)).2 n1) hm
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at r1
      have bracket_quadratic_form_le : (0 : ℝ) ≤ (valuation_pow_degree_le_of_total_degree_le v b : ℝ) * paired_integrals_eq_diagonal v := mul_nonneg (Nat.cast_nonneg _) hm
      have definable_formula_exists_arrays : (0 : ℝ) ≤ (valuation_pow_degree_le_of_total_degree_le v (b - a) : ℝ) * paired_integrals_eq_diagonal v := mul_nonneg (Nat.cast_nonneg _) hm
      have eva_104 : (0 : ℝ) ≤ (valuation_pow_degree_le_of_total_degree_le v (b + a) : ℝ) * paired_integrals_eq_diagonal v := mul_nonneg (Nat.cast_nonneg _) hm
      constructor <;> linarith
  have h_mem_2436 : ∑ v ∈ T, (if v ∈ S then (valuation_pow_degree_le_of_total_degree_le v (exists_branched_fibers_and_pullback (select_triple_index fun i => valuation_pow_degree_le_of_total_degree_le v (exists_branched_fibers_and_pullback i a b)) a b) : ℝ) * paired_integrals_eq_diagonal v
      else 0) = ∑ v ∈ S, (valuation_pow_degree_le_of_total_degree_le v (exists_branched_fibers_and_pullback (select_triple_index fun i => valuation_pow_degree_le_of_total_degree_le v (exists_branched_fibers_and_pullback i a b)) a b) : ℝ) * paired_integrals_eq_diagonal v := by
    rw [← Finset.sum_filter]
    congr 1
    ext v
    rw [Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨(Finset.mem_filter.mp (h_loc_17124 ▸ h)).1, h⟩⟩
  have K1 := Finset.sum_le_sum fun v wed_100 => (hprime v wed_100).1
  have K2 := Finset.sum_le_sum fun v wed_100 => (hprime v wed_100).2
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at K1 K2
  rw [h_mem_2436] at K1 K2
  have h_loc_5752 : ∀ w : InfinitePlace F,
      3 * ((w.mult : ℝ) * Real.log (max (w ((b - a : 𝓞 F) : F)) (2 * w ((b : 𝓞 F) : F)))) ≤
        (w.mult : ℝ) * Real.log (w ((b : 𝓞 F) : F)) + (w.mult : ℝ) * Real.log (w ((b - a : 𝓞 F) : F)) +
        (w.mult : ℝ) * Real.log (w ((b + a : 𝓞 F) : F)) +
        (w.mult : ℝ) * (θ - Real.log (w ((exists_branched_fibers_and_pullback (selected_coordinate_2 fun i => w ((exists_branched_fibers_and_pullback i a b : 𝓞 F) : F)) a b : 𝓞 F) : F))) +
        4 * (w.mult : ℝ) ∧
      (w.mult : ℝ) * Real.log (w ((b : 𝓞 F) : F)) + (w.mult : ℝ) * Real.log (w ((b - a : 𝓞 F) : F)) +
        (w.mult : ℝ) * Real.log (w ((b + a : 𝓞 F) : F)) +
        (w.mult : ℝ) * (θ - Real.log (w ((exists_branched_fibers_and_pullback (selected_coordinate_2 fun i => w ((exists_branched_fibers_and_pullback i a b : 𝓞 F) : F)) a b : 𝓞 F) : F))) ≤
        3 * θ * (w.mult : ℝ) := by
    intro w
    have t0 : w ((2 * b : 𝓞 F) : F) ≤ w ((b - a : 𝓞 F) : F) + w ((b + a : 𝓞 F) : F) := by
      rw [show ((2 * b : 𝓞 F) : F) = ((b - a : 𝓞 F) : F) + ((b + a : 𝓞 F) : F) by push_cast [coe_integer_two]; ring]
      exact finite_place_add_le w _ _
    have t1 : w ((b - a : 𝓞 F) : F) ≤ w ((2 * b : 𝓞 F) : F) + w ((b + a : 𝓞 F) : F) := by
      rw [show ((b - a : 𝓞 F) : F) = ((2 * b : 𝓞 F) : F) - ((b + a : 𝓞 F) : F) by push_cast [coe_integer_two]; ring]
      exact finite_place_sub_le_max_2 w _ _
    have t2 : w ((b + a : 𝓞 F) : F) ≤ w ((2 * b : 𝓞 F) : F) + w ((b - a : 𝓞 F) : F) := by
      rw [show ((b + a : 𝓞 F) : F) = ((2 * b : 𝓞 F) : F) - ((b - a : 𝓞 F) : F) by push_cast [coe_integer_two]; ring]
      exact finite_place_sub_le_max_2 w _ _
    rw [hwq] at t0 t1 t2
    have hV : ∀ i, 0 < (fun i => w ((exists_branched_fibers_and_pullback i a b : 𝓞 F) : F)) i := fun i => hpos w _ (hl i)
    have hθ : ∀ i, (fun i => w ((exists_branched_fibers_and_pullback i a b : 𝓞 F) : F)) i ≤ Real.exp θ := fun i =>
      ((infinite_place_apply_le_house_1 w _).trans (le_max_right 1 _)).trans
        ((Real.log_le_iff_le_exp (lt_of_lt_of_le one_pos (le_max_left _ _))).1 (hB.le.2 i))
    have s0 : 2 * (fun i => w ((exists_branched_fibers_and_pullback i a b : 𝓞 F) : F)) 0 ≤
        (fun i => w ((exists_branched_fibers_and_pullback i a b : 𝓞 F) : F)) 1 + (fun i => w ((exists_branched_fibers_and_pullback i a b : 𝓞 F) : F)) 2 := by
      simp only [eq_zero_of_vanishes_on_real, first_difference, reduce_mod_prime_eq_single]; exact t0
    have s1 : (fun i => w ((exists_branched_fibers_and_pullback i a b : 𝓞 F) : F)) 1 ≤
        2 * (fun i => w ((exists_branched_fibers_and_pullback i a b : 𝓞 F) : F)) 0 + (fun i => w ((exists_branched_fibers_and_pullback i a b : 𝓞 F) : F)) 2 := by
      simp only [eq_zero_of_vanishes_on_real, first_difference, reduce_mod_prime_eq_single]; exact t1
    have s2 : (fun i => w ((exists_branched_fibers_and_pullback i a b : 𝓞 F) : F)) 2 ≤
        2 * (fun i => w ((exists_branched_fibers_and_pullback i a b : 𝓞 F) : F)) 0 + (fun i => w ((exists_branched_fibers_and_pullback i a b : 𝓞 F) : F)) 1 := by
      simp only [eq_zero_of_vanishes_on_real, first_difference, reduce_mod_prime_eq_single]; exact t2
    obtain ⟨shifted_commutator_sandwich_eq_zero, mul_106⟩ := prime_matrix_derivation_condition (fun i => w ((exists_branched_fibers_and_pullback i a b : 𝓞 F) : F)) θ hV s0 s1 s2 hθ
    simp only [eq_zero_of_vanishes_on_real, first_difference, reduce_mod_prime_eq_single] at shifted_commutator_sandwich_eq_zero mul_106
    have m1 := mul_le_mul_of_nonneg_left shifted_commutator_sandwich_eq_zero (hmn w)
    have dot_product_singleton_words := mul_le_mul_of_nonneg_left mul_106 (hmn w)
    constructor <;> linarith
  have L1 := Finset.sum_le_sum fun w (_ : w ∈ Finset.univ) => (h_loc_5752 w).1
  have L2 := Finset.sum_le_sum fun w (_ : w ∈ Finset.univ) => (h_loc_5752 w).2
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at L1 L2
  rw [hsum] at L1 L2
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := Real.log_two_lt_d9
    have h_loc_9470 : 0 < d := Nat.cast_pos.mpr Module.finrank_pos
    have h' : d * Real.log 2 ≤ d * 1 := mul_le_mul_of_nonneg_left (by linarith) h_loc_9470.le
    linarith
  · linarith
  · have hfin : {v : HeightOneSpectrum (𝓞 F) | v.valuation F (((b - a : 𝓞 F) : F) / ((2 * b : 𝓞 F) : F)) ≠ 1 ∨
        v.valuation F ((((b - a : 𝓞 F) : F) / ((2 * b : 𝓞 F) : F)) - 1) ≠ 1}.Finite :=
      T.finite_toSet.subset fun v wed_100 => h_loc_17465 v wed_100
    have h_loc_6105 : d * AbcStatement_1.logarithmicRadical_1 (((b - a : 𝓞 F) : F) / ((2 * b : 𝓞 F) : F)) =
        ∑ᶠ v ∈ {v : HeightOneSpectrum (𝓞 F) | v.valuation F (((b - a : 𝓞 F) : F) / ((2 * b : 𝓞 F) : F)) ≠ 1 ∨
          v.valuation F ((((b - a : 𝓞 F) : F) / ((2 * b : 𝓞 F) : F)) - 1) ≠ 1}, Real.log (Ideal.absNorm v.asIdeal) := by
      have has_matrix_derivative_at_ratio : d ≠ 0 := (Nat.cast_pos.mpr Module.finrank_pos).ne'
      unfold AbcStatement_1.logarithmicRadical_1
      rw [← hd, mul_comm, div_mul_cancel₀ _ has_matrix_derivative_at_ratio]
      rfl
    rw [h_loc_6105, finsum_mem_eq_finite_toFinset_sum _ hfin]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun v wed_100 => ?_) (fun v _ _ => paired_integrals_nonneg v)
    rw [Set.Finite.mem_toFinset]
    exact (Finset.mem_filter.mp (h_loc_17124 ▸ wed_100)).2
  · have hΔ : Δ ≠ 0 := hB.mem.2.2.1
    have h_ne_27 : Ideal.span {Δ} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
    obtain ⟨U, memU⟩ : ∃ U : Finset (HeightOneSpectrum (𝓞 F)), ∀ v, v ∈ U ↔ Δ ∈ v.asIdeal :=
      ⟨(Ideal.finite_factors h_ne_27).toFinset, fun v => by
        rw [Set.Finite.mem_toFinset]; exact Ideal.dvd_span_singleton⟩
    calc ∑ v ∈ S, (valuation_pow_degree_le_of_total_degree_le v Δ : ℝ) * paired_integrals_eq_diagonal v ≤ ∑ v ∈ S ∪ U, (valuation_pow_degree_le_of_total_degree_le v Δ : ℝ) * paired_integrals_eq_diagonal v :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
            (fun v _ _ => mul_nonneg (Nat.cast_nonneg _) (paired_integrals_nonneg v))
      _ = ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (Δ : F)) :=
          (weighted_log_sum_eq_log_abs_norm hΔ _ (fun v h => Finset.mem_union_right _ ((memU v).2 h))).trans (log_abs_norm_eq_sum_infinite_places hΔ)
      _ ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) * lie_hom_of_commutator Δ :=
          Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left
            (Real.log_le_log (hpos w Δ hΔ) ((infinite_place_apply_le_house_1 w _).trans (le_max_right 1 _))) (hmn w)
      _ = d * lie_hom_of_commutator Δ := by rw [← Finset.sum_mul, hsum]

end w_arith.Flat.One
