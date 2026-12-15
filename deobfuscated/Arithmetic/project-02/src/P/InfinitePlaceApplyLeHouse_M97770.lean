import P.WeightedNormMulLe_M21367
import P.AbsNormSpanPairPos_M44107
import P.NumberFieldDegreeConditionHolds_M52525
import P.NumberFieldPolynomialRelationHolds_M31113
import P.SumLogPlacesEqLogNorm_M12761
import P.IdealNormConditionHolds_M91635

open scoped BigOperators nonZeroDivisors
noncomputable section
namespace w_arith.Flat.One
open NumberField translated_modular_norm w_arith.AllDegreesForm_1 Module IsDedekindDomain

namespace polynomial_identity_condition

variable {F : Type} [Field F] [NumberField F]

private theorem infinite_place_apply_le_house_1 (v : InfinitePlace F) (x : F) : v x ≤ house x := by
  rw [← InfinitePlace.norm_embedding_eq]; exact norm_embedding_le_house x _

private theorem house_le_of_forall_le {x : F} {B : ℝ} (h : ∀ v : InfinitePlace F, v x ≤ B) :
    house x ≤ B := by
  unfold house
  rw [canonicalEmbedding.norm_le_iff]
  intro φ
  rw [← InfinitePlace.apply]
  exact h (InfinitePlace.mk φ)

private theorem log_height_le_log_add_log {x : 𝓞 F} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ v : InfinitePlace F, v (x : F) ≤ Real.exp c) : lie_hom_of_commutator x ≤ c := by
  unfold lie_hom_of_commutator
  rw [Real.log_le_iff_le_exp (lt_max_of_lt_left one_pos)]
  exact max_le (Real.one_le_exp hc) (house_le_of_forall_le h)

omit [NumberField F] in
private theorem infinite_place_pos_of_ne_zero {x : 𝓞 F} (hx : x ≠ 0) (v : InfinitePlace F) : 0 < v (x : F) :=
  InfinitePlace.pos_iff.2 (by exact_mod_cast hx)

omit [NumberField F] in
private theorem infinite_place_nonneg (v : InfinitePlace F) (x : F) : 0 ≤ v x :=
  (norm_nonneg _).trans_eq (InfinitePlace.norm_embedding_eq v x)

omit [NumberField F] in
private theorem finite_place_sub_le_max_2 (v : InfinitePlace F) (x y : F) : v (x - y) ≤ v x + v y := by
  rw [← InfinitePlace.norm_embedding_eq, ← InfinitePlace.norm_embedding_eq, ← InfinitePlace.norm_embedding_eq,
    map_sub]
  exact norm_sub_le _ _

omit [NumberField F] in
private theorem infinite_place_two_mul (v : InfinitePlace F) (x : F) : v (2 * x) = 2 * v x := by
  rw [map_mul]
  congr 1
  rw [← InfinitePlace.norm_embedding_eq, map_ofNat]
  norm_num

private theorem twelve_le_exp_five : (12 : ℝ) ≤ Real.exp 5 := by
  have h := Real.add_one_le_exp (5 / 2 : ℝ)
  have e : Real.exp 5 = Real.exp (5 / 2) * Real.exp (5 / 2) := by rw [← Real.exp_add]; norm_num
  nlinarith

private theorem exists_small_nonzero_multiple (hB : integral_basis_linear_independence_condition) {c : 𝓞 F} (hc : c ≠ 0) (T : InfinitePlace F → ℝ)
    (hT : ∀ v, 0 < T v)
    (hsum : finrank ℚ F * (Real.log (3 * degree_exponential_bound F) + log_residue_norm c) ≤ ∑ v, (v.mult : ℝ) * Real.log (T v)) :
    ∃ u : 𝓞 F, c ∣ u ∧ u ≠ 0 ∧ ∀ v : InfinitePlace F, T v / 3 ≤ v (u : F) ∧ v (u : F) ≤ T v := by
  have hμ : 0 < degree_exponential_bound F := by linarith [(w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart.Data_1.number_field_degree_condition_holds_2 F).2.1]
  have h3μ : (0 : ℝ) < 3 * degree_exponential_bound F := by positivity
  set N : InfinitePlace F → ℝ := fun v => T v / (3 * degree_exponential_bound F) with h_loc_22791
  have hN : ∀ v, 0 < N v := fun v => div_pos (hT v) h3μ
  have h_loc_2456 : (∑ w : InfinitePlace F, (w.mult : ℝ)) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have hI : Ideal.span {c} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  have hnorm : ((Ideal.absNorm (Ideal.span {c}) : ℕ) : ℝ) = Real.exp (finrank ℚ F * log_residue_norm c) := by
    have hpos : (0 : ℝ) < |((Algebra.norm ℤ c : ℤ) : ℝ)| :=
      abs_pos.2 (by exact_mod_cast Algebra.norm_ne_zero_iff.mpr hc)
    rw [Ideal.absNorm_span_singleton, Nat.cast_natAbs, Int.cast_abs,
      ← w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart.Data_1.shifted_number_field_polynomial_relation.log_norm_eq_finrank_mul_log_residue_norm c hc, Real.exp_log hpos]
  have height_bound_prod : ((Ideal.absNorm (Ideal.span {c}) : ℕ) : ℝ) ≤ ∏ w, N w ^ w.mult := by
    have h1 : ∏ w, N w ^ w.mult = Real.exp (∑ w, (w.mult : ℝ) * Real.log (N w)) := by
      rw [Real.exp_sum]; refine Finset.prod_congr rfl fun w _ => ?_
      rw [Real.exp_nat_mul, Real.exp_log (hN w)]
    have h2 : ∑ w, (w.mult : ℝ) * Real.log (N w) =
        ∑ w, (w.mult : ℝ) * Real.log (T w) - finrank ℚ F * Real.log (3 * degree_exponential_bound F) := by
      simp only [h_loc_22791, Real.log_div (hT _).ne' h3μ.ne', mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, h_loc_2456]
    rw [hnorm, h1, h2]
    exact Real.exp_le_exp.2 (by linarith)
  obtain ⟨u, hu, hw⟩ := hB F ((Ideal.span {c} : Ideal (𝓞 F)) : FractionalIdeal (𝓞 F)⁰ F) N
    (FractionalIdeal.coeIdeal_ne_zero.2 hI) hN
    (by rw [FractionalIdeal.coeIdeal_absNorm, Rat.cast_natCast]; exact height_bound_prod)
  obtain ⟨y, hy, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).1 hu
  have hb : ∀ v : InfinitePlace F, T v / 3 ≤ v (y : F) ∧ v (y : F) ≤ T v := by
    intro v
    have wed_100 := hw v
    have e1 : degree_exponential_bound F * N v = T v / 3 := by simp only [h_loc_22791]; field_simp
    have e2 : 3 * degree_exponential_bound F * N v = T v := by simp only [h_loc_22791]; field_simp
    exact ⟨e1 ▸ wed_100.1, e2 ▸ wed_100.2⟩
  refine ⟨y, Ideal.mem_span_singleton.1 hy, ?_, hb⟩
  rintro rfl
  have v0 := (hb (Classical.arbitrary (InfinitePlace F))).1
  simp at v0
  linarith [hT (Classical.arbitrary (InfinitePlace F))]

end polynomial_identity_condition

open polynomial_identity_condition in
theorem polynomial_identity_of_valuation_and_bound : auxiliary_core_condition := by
  intro hB F _ _ x Δ ν hx0 hx1 hΔ hν h_le_2185
  have hP : w_arith.ridout_form_condition.number_field_polynomial_condition_27 := w_arith.ridout_form_condition.reduce_polynomial_estimate w_arith.F.ideal_norm_condition_holds_1
  have hC := w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart.Data_1.number_field_degree_condition_holds_2
  have hμ : 2 ≤ degree_exponential_bound F := (hC F).2.1
  have h3μ : (0 : ℝ) < 3 * degree_exponential_bound F := by linarith
  have h_loc_2456 : (∑ w : InfinitePlace F, (w.mult : ℝ)) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h2 : (2 : 𝓞 F) ≠ 0 := fun h0 => two_ne_zero (α := F) (by exact_mod_cast congrArg (fun z : 𝓞 F => (z : F)) h0)
  have nor_101 : ((2 : 𝓞 F) : F) = 2 := by norm_cast
  obtain ⟨p, q, tan_101, hx⟩ := IsFractionRing.div_surjective (A := 𝓞 F) x
  have hq : q ≠ 0 := nonZeroDivisors.ne_zero tan_101
  have hxe : x = (p : F) / q := hx.symm
  subst hxe
  have hQ : (q : F) ≠ 0 := by exact_mod_cast hq
  have hp : p ≠ 0 := by rintro rfl; apply hx0; simp
  obtain ⟨p₁, q₁, hq₁, hpq, hM, -⟩ := w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart.Data_1.exists_small_integral_coordinates_1 hB hP hC F p q hq
  have h_loc_3069 : (p₁ : F) * q = q₁ * p := by exact_mod_cast hpq
  have hQ₁ : (q₁ : F) ≠ 0 := by exact_mod_cast hq₁
  have hp₁ : p₁ ≠ 0 := by
    rintro rfl
    apply hp
    have : q₁ * p = 0 := by rw [← hpq]; ring
    exact (mul_eq_zero.1 this).resolve_left hq₁
  have hxF : (p : F) / q = (p₁ : F) / q₁ := by
    rw [div_eq_div_iff hQ hQ₁]; linear_combination -h_loc_3069
  have h_ne_zero_648 : q₁ - p₁ ≠ 0 := by
    intro h0
    apply hx1
    have e : (p₁ : F) = q₁ := by rw [sub_eq_zero] at h0; exact_mod_cast h0.symm
    rw [hxF, e, div_self hQ₁]
  set h := AbcStatement_1.ht ((p : F) / q) with hh
  have log_height_linear_family : 0 ≤ h := by rw [hh]; unfold AbcStatement_1.ht; positivity
  have h_le_2417 : 0 ≤ Real.log (3 * degree_exponential_bound F) := Real.log_nonneg (by linarith)
  have h_le_3958 : 0 ≤ lie_hom_of_commutator Δ := Real.log_nonneg (le_max_left _ _)
  have h_loc_5653 : 0 ≤ ν := by linarith
  set θ := h + ν with hθ
  have h_ne_zero_1249 : 0 ≤ θ := by linarith
  obtain ⟨M, h_arg_5284⟩ : ∃ M : InfinitePlace F → ℝ, M = fun w => max (w (p₁ : F)) (w (q₁ : F)) := ⟨_, rfl⟩
  have h_loc_19620 : ∀ w, M w = max (w (p₁ : F)) (w (q₁ : F)) := fun w => by rw [h_arg_5284]
  have first_period_eq : ∀ w, 0 < M w := fun w => by rw [h_loc_19620]; exact lt_max_of_lt_right (infinite_place_pos_of_ne_zero hq₁ w)
  have hP₁ : ∀ w, w (p₁ : F) ≤ M w := fun w => by rw [h_loc_19620]; exact le_max_left _ _
  have h_loc_11722 : ∀ w, w (q₁ : F) ≤ M w := fun w => by rw [h_loc_19620]; exact le_max_right _ _
  have hM3 : ∀ w, M w ≤ 3 * degree_exponential_bound F * Real.exp h := fun w => by rw [h_loc_19620]; exact (hM w).2
  have h_le_3189 : ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (M w) ≤
      finrank ℚ F * (Real.log (3 * degree_exponential_bound F) + h) := by
    rw [← h_loc_2456, Finset.sum_mul]
    refine Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have e : Real.log (3 * degree_exponential_bound F) + h = Real.log (3 * degree_exponential_bound F * Real.exp h) := by
      rw [Real.log_mul h3μ.ne' (Real.exp_pos _).ne', Real.log_exp]
    rw [e]
    exact Real.log_le_log (first_period_eq w) (hM3 w)
  have h_loc_6648 := w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart.Data_1.number_field_polynomial_relation_holds F Δ Δ hΔ hΔ
  have h4 : Real.log 4 ≤ 2 * Real.log (3 * degree_exponential_bound F) := by
    have := Real.log_le_log (by norm_num) (show (4 : ℝ) ≤ (3 * degree_exponential_bound F) ^ 2 by nlinarith)
    rw [Real.log_pow] at this; push_cast at this; linarith
  obtain ⟨u, h_loc_20653, hu0, valuation_polynomial_data⟩ := exists_small_nonzero_multiple hB hΔ (fun w => Real.exp θ / (4 * M w))
      (fun w => div_pos (Real.exp_pos _) (by linarith [first_period_eq w])) (by
    have e : ∀ w : InfinitePlace F, (w.mult : ℝ) * Real.log (Real.exp θ / (4 * M w)) =
        (w.mult : ℝ) * (θ - Real.log 4) - (w.mult : ℝ) * Real.log (M w) := fun w => by
      rw [Real.log_div (Real.exp_pos _).ne' (by linarith [first_period_eq w]), Real.log_exp,
        Real.log_mul (by norm_num) (first_period_eq w).ne']; ring
    rw [Finset.sum_congr rfl fun w _ => e w, Finset.sum_sub_distrib, ← Finset.sum_mul, h_loc_2456]
    have combine_arithmetic_bounds : (Real.log (3 * degree_exponential_bound F) + log_residue_norm Δ) + (Real.log (3 * degree_exponential_bound F) + h) ≤
        θ - Real.log 4 := by linarith [h_loc_6648.2.1]
    nlinarith [mul_le_mul_of_nonneg_left combine_arithmetic_bounds hd.le])
  have h_loc_18716 : ∀ (w : InfinitePlace F) (z : 𝓞 F), w (z : F) ≤ 4 * M w →
      w ((u * z : 𝓞 F) : F) ≤ Real.exp θ := by
    intro w z hz
    have e : ((u * z : 𝓞 F) : F) = (u : F) * z := by norm_cast
    rw [e, map_mul]
    calc w (u : F) * w (z : F) ≤ (Real.exp θ / (4 * M w)) * (4 * M w) :=
          mul_le_mul (valuation_polynomial_data w).2 hz (infinite_place_nonneg w _) (by have := first_period_eq w; positivity)
      _ = Real.exp θ := div_mul_cancel₀ _ (mul_pos four_pos (first_period_eq w)).ne'
  have hbq : ∀ w : InfinitePlace F, w ((q₁ : 𝓞 F) : F) ≤ 4 * M w := fun w => by linarith [h_loc_11722 w, first_period_eq w]
  have h_loc_4372 : ∀ w : InfinitePlace F, w ((2 * p₁ : 𝓞 F) : F) ≤ 4 * M w := fun w => by
    have e : ((2 * p₁ : 𝓞 F) : F) = 2 * (p₁ : F) := by rw [← nor_101]; norm_cast
    rw [e, infinite_place_two_mul]; linarith [hP₁ w, first_period_eq w]
  have h_loc_13907 : ∀ w : InfinitePlace F, w ((2 * q₁ : 𝓞 F) : F) ≤ 4 * M w := fun w => by
    have e : ((2 * q₁ : 𝓞 F) : F) = 2 * (q₁ : F) := by rw [← nor_101]; norm_cast
    rw [e, infinite_place_two_mul]; linarith [h_loc_11722 w, first_period_eq w]
  have h_loc_23646 : ∀ w : InfinitePlace F, w ((2 * (q₁ - p₁) : 𝓞 F) : F) ≤ 4 * M w := fun w => by
    have e : ((2 * (q₁ - p₁) : 𝓞 F) : F) = 2 * ((q₁ : F) - p₁) := by rw [← nor_101]; norm_cast
    rw [e, infinite_place_two_mul]; linarith [h_loc_11722 w, hP₁ w, finite_place_sub_le_max_2 w (q₁ : F) (p₁ : F)]
  have hba : ∀ w : InfinitePlace F, w ((q₁ - 2 * p₁ : 𝓞 F) : F) ≤ 4 * M w := fun w => by
    have e : ((q₁ - 2 * p₁ : 𝓞 F) : F) = (q₁ : F) - 2 * p₁ := by rw [← nor_101]; norm_cast
    rw [e]
    have := finite_place_sub_le_max_2 w (q₁ : F) (2 * p₁)
    rw [infinite_place_two_mul] at this
    linarith [h_loc_11722 w, hP₁ w, first_period_eq w]
  have h_loc_17868 : ∀ j : Fin 3, exists_branched_fibers_and_pullback j (u * (q₁ - 2 * p₁)) (u * q₁) =
      ![u * q₁, u * (2 * p₁), u * (2 * (q₁ - p₁))] j := by
    intro j; fin_cases j <;> simp [exists_branched_fibers_and_pullback, coordinate_derivative_of_simple_root] <;> ring
  refine ⟨u * (q₁ - 2 * p₁), u * q₁, ⟨⟨?_, ?_⟩, ⟨dvd_mul_of_dvd_left h_loc_20653 _, dvd_mul_of_dvd_left h_loc_20653 _, hΔ, ?_⟩,
    ⟨log_height_le_log_add_log h_ne_zero_1249 fun w => h_loc_18716 w _ (hba w), ?_⟩, ?_⟩, ?_⟩
  · have e1 : ((u * q₁ - u * (q₁ - 2 * p₁) : 𝓞 F) : F) = 2 * ((u : F) * p₁) := by rw [← nor_101]; norm_cast; ring
    have e2 : ((u * q₁ : 𝓞 F) : F) = (u : F) * q₁ := by norm_cast
    rw [hxF, e1, e2]; field_simp
  · intro j; rw [h_loc_17868 j]; fin_cases j
    exacts [mul_ne_zero hu0 hq₁, mul_ne_zero hu0 (mul_ne_zero h2 hp₁), mul_ne_zero hu0 (mul_ne_zero h2 h_ne_zero_648)]
  · linarith
  · intro j; rw [h_loc_17868 j]; fin_cases j
    exacts [log_height_le_log_add_log h_ne_zero_1249 fun w => h_loc_18716 w _ (hbq w), log_height_le_log_add_log h_ne_zero_1249 fun w => h_loc_18716 w _ (h_loc_4372 w),
      log_height_le_log_add_log h_ne_zero_1249 fun w => h_loc_18716 w _ (h_loc_23646 w)]
  · intro w
    have complex_linear_part_basis : ((u * (q₁ - 2 * p₁) : 𝓞 F) : F) = (u : F) * ((q₁ : F) - 2 * p₁) := by rw [← nor_101]; norm_cast
    have antilinear_part_eq : ((u * q₁ : 𝓞 F) : F) = (u : F) * q₁ := by norm_cast
    rw [complex_linear_part_basis, antilinear_part_eq, map_mul, map_mul, ← mul_max_of_nonneg _ _ (infinite_place_nonneg w _)]
    have h_le_69 : M w ≤ max (w ((q₁ : F) - 2 * p₁)) (w (q₁ : F)) := by
      rw [h_loc_19620]
      refine max_le ?_ (le_max_right _ _)
      have h1 := finite_place_sub_le_max_2 w (q₁ : F) ((q₁ : F) - 2 * p₁)
      rw [sub_sub_cancel, infinite_place_two_mul] at h1
      linarith [le_max_left (w ((q₁ : F) - 2 * p₁)) (w (q₁ : F)),
        le_max_right (w ((q₁ : F) - 2 * p₁)) (w (q₁ : F))]
    have h_loc_24394 := (first_period_eq w).ne'
    have hei_109 : Real.exp θ / 12 ≤ w (u : F) * M w := by
      calc Real.exp θ / 12 = Real.exp θ / (4 * M w) / 3 * M w := by field_simp; ring
        _ ≤ w (u : F) * M w := mul_le_mul_of_nonneg_right (valuation_polynomial_data w).1 (first_period_eq w).le
    calc Real.exp (θ - 5) = Real.exp θ / Real.exp 5 := Real.exp_sub _ _
      _ ≤ Real.exp θ / 12 := div_le_div_of_nonneg_left (Real.exp_pos _).le (by norm_num) twelve_le_exp_five
      _ ≤ w (u : F) * M w := hei_109
      _ ≤ _ := mul_le_mul_of_nonneg_left h_le_69 (infinite_place_nonneg w _)
  · have h_loc_24386 : u * (2 * q₁) ≠ 0 := mul_ne_zero hu0 (mul_ne_zero h2 hq₁)
    have h_le_7274 : Ideal.span {u * (2 * p₁), u * (2 * q₁)} ≤ Ideal.span {u * (q₁ - 2 * p₁), u * q₁} := by
      rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
      exact ⟨Ideal.mem_span_pair.2 ⟨-1, 1, by ring⟩, Ideal.mem_span_pair.2 ⟨0, 2, by ring⟩⟩
    have h_loc_7132 : 0 < Ideal.absNorm (Ideal.span {u * (2 * p₁), u * (2 * q₁)}) := by
      exact_mod_cast w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart.Data_1.exists_small_integral_coordinates.abs_norm_span_pair_pos h_loc_24386
    have h_le_6503 : (Ideal.absNorm (Ideal.span {u * (q₁ - 2 * p₁), u * q₁}) : ℝ) ≤
        Ideal.absNorm (Ideal.span {u * (2 * p₁), u * (2 * q₁)}) := by
      exact_mod_cast Nat.le_of_dvd h_loc_7132 (Ideal.absNorm_dvd_absNorm_of_le h_le_7274)
    have hpos : (0 : ℝ) < Ideal.absNorm (Ideal.span {u * (q₁ - 2 * p₁), u * q₁}) :=
      w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart.Data_1.exists_small_integral_coordinates.abs_norm_span_pair_pos (mul_ne_zero hu0 hq₁)
    have key := hP F (u * (2 * p₁)) (u * (2 * q₁)) h_loc_24386
    have log_height_rat_cast_le_1 : ((u * (2 * p₁) : 𝓞 F) : F) / ((u * (2 * q₁) : 𝓞 F) : F) = (p : F) / q := by
      have e1 : ((u * (2 * p₁) : 𝓞 F) : F) = (u : F) * (2 * p₁) := by rw [← nor_101]; norm_cast
      have e2 : ((u * (2 * q₁) : 𝓞 F) : F) = (u : F) * (2 * q₁) := by rw [← nor_101]; norm_cast
      rw [div_eq_div_iff (by exact_mod_cast h_loc_24386) hQ, e1, e2]; linear_combination (2 * (u : F)) * h_loc_3069
    rw [log_height_rat_cast_le_1, ← hh] at key
    have hmax : ∀ w : InfinitePlace F,
        Real.log (max (w ((u * (2 * p₁) : 𝓞 F) : F)) (w ((u * (2 * q₁) : 𝓞 F) : F))) ≤ θ := by
      intro w
      rw [Real.log_le_iff_le_exp (lt_max_of_lt_right (infinite_place_pos_of_ne_zero h_loc_24386 w))]
      exact max_le (h_loc_18716 w _ (h_loc_4372 w)) (h_loc_18716 w _ (h_loc_13907 w))
    have hsum : ∑ w : InfinitePlace F, (w.mult : ℝ) *
        Real.log (max (w ((u * (2 * p₁) : 𝓞 F) : F)) (w ((u * (2 * q₁) : 𝓞 F) : F))) ≤ finrank ℚ F * θ := by
      rw [← h_loc_2456, Finset.sum_mul]
      exact Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hmax w) (Nat.cast_nonneg _)
    have h_loc_16294 : finrank ℚ F * θ = finrank ℚ F * h + finrank ℚ F * ν := by rw [hθ]; ring
    calc Real.log (Ideal.absNorm (Ideal.span {u * (q₁ - 2 * p₁), u * q₁}) : ℝ)
        ≤ Real.log (Ideal.absNorm (Ideal.span {u * (2 * p₁), u * (2 * q₁)}) : ℝ) := Real.log_le_log hpos h_le_6503
      _ ≤ finrank ℚ F * (ν + 1) := by nlinarith

end w_arith.Flat.One
