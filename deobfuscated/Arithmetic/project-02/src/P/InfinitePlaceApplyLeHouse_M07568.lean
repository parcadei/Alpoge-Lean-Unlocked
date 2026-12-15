import P.WeightedNormMulLe_M21367
import P.NumberFieldPolynomialRelationHolds_M31113
import P.NumberFieldDegreeConditionHolds_M52525

open scoped BigOperators nonZeroDivisors
noncomputable section
namespace w_arith.Flat.One
open NumberField translated_modular_norm w_arith.AllDegreesForm_1 Module IsDedekindDomain

namespace dedekind_ring_condition_1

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

private theorem place_le_exp_of_log_bound {x : 𝓞 F} {c : ℝ} (h : lie_hom_of_commutator x ≤ c) (v : InfinitePlace F) :
    v (x : F) ≤ Real.exp c := by
  unfold lie_hom_of_commutator at h
  rw [Real.log_le_iff_le_exp (lt_max_of_lt_left one_pos)] at h
  exact (infinite_place_apply_le_house_1 v _).trans ((le_max_right _ _).trans h)

omit [NumberField F] in
private theorem infinite_place_pos_of_ne_zero {x : 𝓞 F} (hx : x ≠ 0) (v : InfinitePlace F) : 0 < v (x : F) :=
  InfinitePlace.pos_iff.2 (by exact_mod_cast hx)

private theorem height_le_of_log_place_le {x : 𝓞 F} (hx : x ≠ 0) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ v : InfinitePlace F, Real.log (v (x : F)) ≤ c) : lie_hom_of_commutator x ≤ c := by
  unfold lie_hom_of_commutator
  rw [Real.log_le_iff_le_exp (lt_max_of_lt_left one_pos)]
  exact max_le (Real.one_le_exp hc)
    (house_le_of_forall_le fun v => (Real.log_le_iff_le_exp (infinite_place_pos_of_ne_zero hx v)).1 (h v))

private theorem log_bounds_of_exp_bounds {z s : ℝ} (hz : 0 < z) (h : Real.exp s / 3 ≤ z ∧ z ≤ Real.exp s) :
    s - Real.log 3 ≤ Real.log z ∧ Real.log z ≤ s := by
  constructor
  · rw [Real.le_log_iff_exp_le hz, Real.exp_sub, Real.exp_log (by norm_num)]; exact h.1
  · rw [Real.log_le_iff_le_exp hz]; exact h.2

omit [NumberField F] in
private theorem log_abs_mul_integers (v : InfinitePlace F) {x y : 𝓞 F} (hx : x ≠ 0) (hy : y ≠ 0) :
    Real.log (v ((x * y : 𝓞 F) : F)) = Real.log (v (x : F)) + Real.log (v (y : F)) := by
  have e : ((x * y : 𝓞 F) : F) = (x : F) * (y : F) := by norm_cast
  rw [e, map_mul, Real.log_mul (infinite_place_pos_of_ne_zero hx v).ne' (infinite_place_pos_of_ne_zero hy v).ne']

omit [NumberField F] in
private theorem log_place_pow (v : InfinitePlace F) (x : 𝓞 F) (n : ℕ) :
    Real.log (v ((x ^ n : 𝓞 F) : F)) = n * Real.log (v (x : F)) := by
  have e : ((x ^ n : 𝓞 F) : F) = (x : F) ^ n := by norm_cast
  rw [e, map_pow, Real.log_pow]

private theorem normalized_log_norm_sum_nonneg {l : 𝓞 F} (hl : l ≠ 0) :
    0 ≤ ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (l : F)) := by
  have e : ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (l : F)) =
      Real.log (∏ v : InfinitePlace F, v (l : F) ^ v.mult) := by
    rw [Real.log_prod (fun v _ => pow_ne_zero _ (infinite_place_pos_of_ne_zero hl v).ne')]
    exact Finset.sum_congr rfl fun v _ => (Real.log_pow _ _).symm
  have hn : (1 : ℤ) ≤ |Algebra.norm ℤ l| := Int.one_le_abs (Algebra.norm_ne_zero_iff.mpr hl)
  have hn' : (1 : ℝ) ≤ |((Algebra.norm ℚ (l : F) : ℚ) : ℝ)| := by
    rw [← Algebra.coe_norm_int]; exact_mod_cast hn
  rw [e, InfinitePlace.prod_eq_abs_norm]
  exact Real.log_nonneg (by push_cast; exact hn')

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

private theorem log_three_le_four_thirds : Real.log 3 ≤ 4 / 3 := by
  have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 / 2 by norm_num)
  have h2 := Real.log_two_lt_d9
  have e : Real.log 3 = Real.log 2 + Real.log (3 / 2) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  linarith

end dedekind_ring_condition_1

open dedekind_ring_condition_1 in
theorem dedekind_ring_of_decomposition_and_independence : dedekind_ring_of_linear_independence := by
  intro hB F _ _ x Δ θ a b r j hr hθ hb
  obtain ⟨⟨-, hlo_200⟩, ⟨-, -, hΔ, h_arg_32⟩, ⟨-, hll⟩, -⟩ := hb
  have hl : exists_branched_fibers_and_pullback j a b ≠ 0 := hlo_200 j
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hμ : 2 ≤ degree_exponential_bound F := (w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart.Data_1.number_field_degree_condition_holds_2 F).2.1
  have h_le_2417 : 0 ≤ Real.log (3 * degree_exponential_bound F) := Real.log_nonneg (by linarith)
  have h_le_3958 : 0 ≤ lie_hom_of_commutator Δ := Real.log_nonneg (le_max_left _ _)
  have h_ne_zero_1249 : 0 ≤ θ := by linarith
  have hL : ∀ v : InfinitePlace F, Real.log (v ((exists_branched_fibers_and_pullback j a b : 𝓞 F) : F)) ≤ θ := fun v =>
    (Real.log_le_iff_le_exp (infinite_place_pos_of_ne_zero hl v)).2 (place_le_exp_of_log_bound (hll j) v)
  have h_loc_4255 := normalized_log_norm_sum_nonneg hl
  have h_loc_2456 : (∑ w : InfinitePlace F, (w.mult : ℝ)) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h_loc_6648 := w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart.Data_1.number_field_polynomial_relation_holds F Δ Δ hΔ hΔ
  have h_loc_12444 : Real.log 3 ≤ 4 / 3 := log_three_le_four_thirds
  have h_le_1906 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  set s : InfinitePlace F → ℝ := fun v => (((r : ℝ) - 1) * θ + Real.log (v ((exists_branched_fibers_and_pullback j a b : 𝓞 F) : F))) / r
    with hs
  have hrs : ∀ v : InfinitePlace F, (r : ℝ) * s v = ((r : ℝ) - 1) * θ + Real.log (v ((exists_branched_fibers_and_pullback j a b : 𝓞 F) : F)) := fun v => by
    simp only [hs]; field_simp
  have h_le_6621 : ∀ v : InfinitePlace F, s v ≤ θ := fun v => by
    have := hrs v; have := hL v; nlinarith
  obtain ⟨Y, h_loc_8705, h_mem_1528, h_le_854⟩ := exists_small_nonzero_multiple hB hΔ (fun v => Real.exp (s v)) (fun v => Real.exp_pos _) (by
    simp only [Real.log_exp]
    have e : ∀ v : InfinitePlace F, (v.mult : ℝ) * s v =
        ((v.mult : ℝ) * (((r : ℝ) - 1) * θ) + (v.mult : ℝ) * Real.log (v ((exists_branched_fibers_and_pullback j a b : 𝓞 F) : F))) / r :=
      fun v => by simp only [hs]; ring
    rw [Finset.sum_congr rfl fun v _ => e v, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.sum_mul, h_loc_2456,
      le_div_iff₀ (by linarith)]
    have hX : Real.log (3 * degree_exponential_bound F) + log_residue_norm Δ ≤ θ / 32 := by linarith [h_loc_6648.2.1]
    have h1 : (Real.log (3 * degree_exponential_bound F) + log_residue_norm Δ) * r ≤ ((r : ℝ) - 1) * θ := by
      nlinarith [mul_nonneg (sub_nonneg.2 hX) (by linarith : (0 : ℝ) ≤ r),
        mul_nonneg h_ne_zero_1249 (by linarith : (0 : ℝ) ≤ 31 * r / 32 - 1)]
    nlinarith [mul_le_mul_of_nonneg_left h1 hd.le])
  have h_loc_20269 : ∀ v : InfinitePlace F, s v - Real.log 3 ≤ Real.log (v (Y : F)) ∧ Real.log (v (Y : F)) ≤ s v :=
    fun v => log_bounds_of_exp_bounds (infinite_place_pos_of_ne_zero h_mem_1528 v) (h_le_854 v)
  have h_le_8203 : lie_hom_of_commutator Y ≤ θ := height_le_of_log_place_le h_mem_1528 h_ne_zero_1249 fun v => (h_loc_20269 v).2.trans (h_le_6621 v)
  have hc0 : Δ * Y ^ r ≠ 0 := mul_ne_zero hΔ (pow_ne_zero _ h_mem_1528)
  have h_loc_9699 := w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart.Data_1.number_field_polynomial_relation_holds F Δ (Y ^ r) hΔ (pow_ne_zero _ h_mem_1528)
  have h_loc_24937 := w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart.Data_1.number_field_polynomial_relation_holds F Y Y h_mem_1528 h_mem_1528
  obtain ⟨n, uniform_point_valuation_bound, form_nonneg_of_mem, hnb⟩ := exists_small_nonzero_multiple hB hc0
    (fun _ => Real.exp (((r : ℝ) + 1) * θ - r * Real.log 3)) (fun _ => Real.exp_pos _) (by
      simp only [Real.log_exp, ← Finset.sum_mul, h_loc_2456]
      rw [h_loc_9699.2.2.1, h_loc_24937.2.2.2.1 r]
      have h2 : (r : ℝ) * Real.log 3 ≤ r * 2 :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      have h3 : (r : ℝ) * log_residue_norm Y ≤ r * θ := mul_le_mul_of_nonneg_left (h_loc_24937.2.1.trans h_le_8203) (by linarith)
      have combine_arithmetic_bounds : Real.log (3 * degree_exponential_bound F) + (log_residue_norm Δ + r * log_residue_norm Y) ≤
          ((r : ℝ) + 1) * θ - r * Real.log 3 := by linarith [h_loc_6648.2.1]
      exact mul_le_mul_of_nonneg_left combine_arithmetic_bounds hd.le)
  have h_loc_25213 : ∀ v : InfinitePlace F, ((r : ℝ) + 1) * θ - r * Real.log 3 - Real.log 3 ≤ Real.log (v (n : F)) ∧
      Real.log (v (n : F)) ≤ ((r : ℝ) + 1) * θ - r * Real.log 3 :=
    fun v => log_bounds_of_exp_bounds (infinite_place_pos_of_ne_zero form_nonneg_of_mem v) (hnb v)
  obtain ⟨ε, rfl⟩ := uniform_point_valuation_bound
  have hε0 : ε ≠ 0 := right_ne_zero_of_mul form_nonneg_of_mem
  set E : 𝓞 F := Δ * ε * exists_branched_fibers_and_pullback j a b with hE
  have h_loc_1940 : E ≠ 0 := mul_ne_zero (mul_ne_zero hΔ hε0) hl
  have hrel : Δ * Y ^ r * ε * exists_branched_fibers_and_pullback j a b = Y ^ r * E := by rw [hE]; ring
  have h_loc_18753 : ∀ v : InfinitePlace F, Real.log (v (E : F)) ≤ 2 * θ := by
    intro v
    have h := congrArg (fun z : 𝓞 F => Real.log (v (z : F))) hrel
    rw [log_abs_mul_integers v form_nonneg_of_mem hl, log_abs_mul_integers v (pow_ne_zero _ h_mem_1528) h_loc_1940, log_place_pow] at h
    have h4 := mul_le_mul_of_nonneg_left (h_loc_20269 v).1 (by linarith : (0 : ℝ) ≤ r)
    have := hrs v
    have := (h_loc_25213 v).2
    linarith
  have hw : AdmissiblePolynomialFamily.weighted_norm_mul_le ((j, none) : AdmissiblePolynomialFamily r) = ![1, 2, r + 1] := rfl
  have he : AdmissiblePolynomialFamily.e ((j, none) : AdmissiblePolynomialFamily r) = r := rfl
  refine ⟨![Y, E, Δ * Y ^ r * ε], ⟨fun i => ?_, ?_⟩, fun v => ⟨?_, ?_⟩⟩
  · rw [hw]
    fin_cases i
    · exact ⟨h_mem_1528, h_loc_8705, by simpa using h_le_8203⟩
    · exact ⟨h_loc_1940, (show Δ ∣ E from ⟨ε * exists_branched_fibers_and_pullback j a b, by rw [hE]; ring⟩), by simpa using height_le_of_log_place_le h_loc_1940 (by linarith) h_loc_18753⟩
    · refine ⟨form_nonneg_of_mem, (show Δ ∣ Δ * Y ^ r * ε from ⟨Y ^ r * ε, by ring⟩), ?_⟩
      have := height_le_of_log_place_le form_nonneg_of_mem (by nlinarith : 0 ≤ ((r : ℝ) + 1) * θ) fun v =>
        (h_loc_25213 v).2.trans (by nlinarith)
      simpa using this
  · show Δ * Y ^ r * ε * exists_branched_fibers_and_pullback j a b = Y ^ (AdmissiblePolynomialFamily.e ((j, none) : AdmissiblePolynomialFamily r)) * E
    rw [he, hrel]
  · show (r : ℝ) * Real.log (v (Y : F)) ≤ _
    have := mul_le_mul_of_nonneg_left (h_loc_20269 v).2 (by linarith : (0 : ℝ) ≤ r)
    linarith [hrs v]
  · show _ ≤ Real.log (v ((Δ * Y ^ r * ε : 𝓞 F) : F))
    have := (h_loc_25213 v).1
    nlinarith [mul_le_mul_of_nonneg_left h_loc_12444 (by linarith : (0 : ℝ) ≤ r + 1)]

end w_arith.Flat.One
