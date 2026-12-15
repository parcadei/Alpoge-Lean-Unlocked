import P.WeightedNormMulLe_M21367
import P.ModularSizeMulLe_M89165
import P.NumberFieldPolynomialRelationHolds_M31113
import P.VojtaConjectureHolds_M69347

open scoped BigOperators
noncomputable section
namespace w_arith.Flat.One
open NumberField translated_modular_norm w_arith.AllDegreesForm_1 Module IsDedekindDomain

namespace admissible_family_bound

variable {F : Type} [Field F] [NumberField F]

theorem mem_ideal_pow_iff_le_valuation (v : HeightOneSpectrum (𝓞 F)) {z : 𝓞 F} (hz : z ≠ 0) (k : ℕ) :
    z ∈ v.asIdeal ^ k ↔ k ≤ valuation_pow_degree_le_of_total_degree_le v z := by
  have hs : Ideal.span {z} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  rw [← Ideal.dvd_span_singleton, valuation_pow_degree_le_of_total_degree_le]
  exact (FiniteMultiplicity.of_prime_left (HeightOneSpectrum.prime v) hs).pow_dvd_iff_le_multiplicity

theorem valuation_exponent_mul (v : HeightOneSpectrum (𝓞 F)) {x z : 𝓞 F} (hx : x ≠ 0) (hz : z ≠ 0) :
    valuation_pow_degree_le_of_total_degree_le v (x * z) = valuation_pow_degree_le_of_total_degree_le v x + valuation_pow_degree_le_of_total_degree_le v z := by
  have hxz : x * z ≠ 0 := mul_ne_zero hx hz
  apply le_antisymm
  · by_contra h
    push_neg at h
    have h1 : x * z ∈ v.asIdeal ^ (valuation_pow_degree_le_of_total_degree_le v x + valuation_pow_degree_le_of_total_degree_le v z + 1) := (mem_ideal_pow_iff_le_valuation v hxz _).2 h
    have hx1 : x ∉ v.asIdeal ^ (valuation_pow_degree_le_of_total_degree_le v x + 1) := fun hm => by
      have := (mem_ideal_pow_iff_le_valuation v hx _).1 hm; omega
    have coordinate_height_bound_one : z ∉ v.asIdeal ^ (valuation_pow_degree_le_of_total_degree_le v z + 1) := fun hm => by
      have := (mem_ideal_pow_iff_le_valuation v hz _).1 hm; omega
    have hp := HeightOneSpectrum.prime v
    rw [← Ideal.dvd_span_singleton, ← Ideal.span_singleton_mul_span_singleton] at h1
    have hxs : ¬ v.asIdeal ^ (valuation_pow_degree_le_of_total_degree_le v x + 1) ∣ Ideal.span {x} := fun hd => hx1 (Ideal.dvd_span_singleton.1 hd)
    have hzs : ¬ v.asIdeal ^ (valuation_pow_degree_le_of_total_degree_le v z + 1) ∣ Ideal.span {z} := fun hd => coordinate_height_bound_one (Ideal.dvd_span_singleton.1 hd)
    have hxd : v.asIdeal ^ valuation_pow_degree_le_of_total_degree_le v x ∣ Ideal.span {x} := Ideal.dvd_span_singleton.2 ((mem_ideal_pow_iff_le_valuation v hx _).2 le_rfl)
    have h_diff_64 : v.asIdeal ^ valuation_pow_degree_le_of_total_degree_le v z ∣ Ideal.span {z} := Ideal.dvd_span_singleton.2 ((mem_ideal_pow_iff_le_valuation v hz _).2 le_rfl)
    obtain ⟨A, hA⟩ := hxd
    obtain ⟨B, hB⟩ := h_diff_64
    rw [hA, hB, show valuation_pow_degree_le_of_total_degree_le v x + valuation_pow_degree_le_of_total_degree_le v z + 1 = valuation_pow_degree_le_of_total_degree_le v x + valuation_pow_degree_le_of_total_degree_le v z + 1 from rfl] at h1
    have hA' : ¬ v.asIdeal ∣ A := fun hd => hxs (by rw [hA, pow_succ]; exact mul_dvd_mul_left _ hd)
    have hB' : ¬ v.asIdeal ∣ B := fun hd => hzs (by rw [hB, pow_succ]; exact mul_dvd_mul_left _ hd)
    have h2 : v.asIdeal ^ (valuation_pow_degree_le_of_total_degree_le v x + valuation_pow_degree_le_of_total_degree_le v z) * v.asIdeal ∣ v.asIdeal ^ (valuation_pow_degree_le_of_total_degree_le v x + valuation_pow_degree_le_of_total_degree_le v z) * (A * B) := by
      rw [← pow_succ]; convert h1 using 1; ring
    have eva_108 : v.asIdeal ^ (valuation_pow_degree_le_of_total_degree_le v x + valuation_pow_degree_le_of_total_degree_le v z) ≠ 0 := pow_ne_zero _ (by rw [Ne, Ideal.zero_eq_bot]; exact v.ne_bot)
    have h3 := (mul_dvd_mul_iff_left eva_108).1 h2
    rcases hp.dvd_or_dvd h3 with h4 | h4
    · exact hA' h4
    · exact hB' h4
  · rw [← mem_ideal_pow_iff_le_valuation v hxz, pow_add]
    exact Ideal.mul_mem_mul ((mem_ideal_pow_iff_le_valuation v hx _).2 le_rfl) ((mem_ideal_pow_iff_le_valuation v hz _).2 le_rfl)

theorem valuation_exponent_pow (v : HeightOneSpectrum (𝓞 F)) {x : 𝓞 F} (hx : x ≠ 0) (k : ℕ) : valuation_pow_degree_le_of_total_degree_le v (x ^ k) = k * valuation_pow_degree_le_of_total_degree_le v x := by
  induction k with
  | zero =>
    rw [pow_zero, zero_mul]
    apply Nat.eq_zero_of_le_zero
    by_contra h
    have := (mem_ideal_pow_iff_le_valuation v one_ne_zero 1).2 (by omega)
    rw [pow_one] at this
    exact v.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 this)
  | succ k ih => rw [pow_succ, valuation_exponent_mul v (pow_ne_zero _ hx) hx, ih]; ring

theorem exists_exact_ideal_order (v : HeightOneSpectrum (𝓞 F)) (k : ℕ) :
    ∃ c : 𝓞 F, c ∈ v.asIdeal ^ k ∧ c ∉ v.asIdeal ^ (k + 1) :=
  SetLike.exists_of_lt (Ideal.pow_right_strictAnti v.asIdeal v.ne_bot v.isPrime.ne_top (Nat.lt_succ_self k))

theorem order_eq_of_congr_pow (v : HeightOneSpectrum (𝓞 F)) {z c : 𝓞 F} {k : ℕ} (hz : z ≠ 0) (hc : c ∈ v.asIdeal ^ k)
    (hc' : c ∉ v.asIdeal ^ (k + 1)) (h : z - c ∈ v.asIdeal ^ (k + 1)) : valuation_pow_degree_le_of_total_degree_le v z = k := by
  have hle : v.asIdeal ^ (k + 1) ≤ v.asIdeal ^ k := Ideal.pow_le_pow_right (Nat.le_succ k)
  have h1 : z ∈ v.asIdeal ^ k := by
    have := Ideal.add_mem _ (hle h) hc
    rwa [sub_add_cancel] at this
  have h2 : z ∉ v.asIdeal ^ (k + 1) := fun hm => hc' (by
    have := Ideal.sub_mem _ hm h
    rwa [sub_sub_cancel] at this)
  have a1 := (mem_ideal_pow_iff_le_valuation v hz _).1 h1
  have a2 : ¬ k + 1 ≤ valuation_pow_degree_le_of_total_degree_le v z := fun hh => h2 ((mem_ideal_pow_iff_le_valuation v hz _).2 hh)
  omega

theorem prime_pow_dvd_span_singleton (v : HeightOneSpectrum (𝓞 F)) {z : 𝓞 F} (hz : z ≠ 0) :
    v.asIdeal ^ valuation_pow_degree_le_of_total_degree_le v z ∣ Ideal.span {z} :=
  Ideal.dvd_span_singleton.2 ((mem_ideal_pow_iff_le_valuation v hz _).2 le_rfl)

theorem coprime_distinct_place_ideal_powers {v w : HeightOneSpectrum (𝓞 F)} (h : v ≠ w) (a b : ℕ) :
    IsCoprime (v.asIdeal ^ a) (w.asIdeal ^ b) := by
  apply IsCoprime.pow
  rw [Ideal.isCoprime_iff_sup_eq]
  exact Ideal.IsMaximal.coprime_of_ne v.isMaximal w.isMaximal fun e => h (HeightOneSpectrum.ext e)

theorem prod_prime_pow_dvd (S : Finset (HeightOneSpectrum (𝓞 F))) (k : HeightOneSpectrum (𝓞 F) → ℕ) (J : Ideal (𝓞 F))
    (h : ∀ v ∈ S, v.asIdeal ^ k v ∣ J) : ∏ v ∈ S, v.asIdeal ^ k v ∣ J :=
  Finset.prod_dvd_of_coprime (fun v _ w _ hvw => coprime_distinct_place_ideal_powers hvw _ _) h

theorem dvd_of_valuation_exponents_le {x z : 𝓞 F} (hx : x ≠ 0) (hz : z ≠ 0) (h : ∀ v, valuation_pow_degree_le_of_total_degree_le v x ≤ valuation_pow_degree_le_of_total_degree_le v z) : x ∣ z := by
  rw [← Ideal.span_singleton_dvd_span_singleton_iff_dvd]
  have hs : Ideal.span {x} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  have hfac := Ideal.finprod_heightOneSpectrum_pow_multiplicity hs
  by_cases hfin : (Function.mulSupport fun v : HeightOneSpectrum (𝓞 F) =>
      v.asIdeal ^ multiplicity v.asIdeal (Ideal.span {x})).Finite
  · rw [finprod_eq_prod _ hfin] at hfac
    rw [← hfac]
    exact prod_prime_pow_dvd _ (fun v => valuation_pow_degree_le_of_total_degree_le v x) _ fun v _ => Ideal.dvd_span_singleton.2 ((mem_ideal_pow_iff_le_valuation v hz _).2 (h v))
  · rw [finprod_of_infinite_mulSupport hfin] at hfac
    rw [← hfac]
    exact one_dvd _

theorem infinite_place_nonneg (w : InfinitePlace F) (x : F) : 0 ≤ w x := w.1.nonneg x

theorem weighted_log_le_log_abs_norm (S : Finset (HeightOneSpectrum (𝓞 F))) {z : 𝓞 F} (hz : z ≠ 0) :
    ∑ v ∈ S, (valuation_pow_degree_le_of_total_degree_le v z : ℝ) * paired_integrals_eq_diagonal v ≤ Real.log (Ideal.absNorm (Ideal.span {z})) := by
  have hs : Ideal.span {z} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  have h_loc_17015 := prod_prime_pow_dvd S (fun v => valuation_pow_degree_le_of_total_degree_le v z) _ fun v _ => prime_pow_dvd_span_singleton v hz
  have hpos : 0 < Ideal.absNorm (Ideal.span {z}) := Nat.pos_of_ne_zero (by rwa [Ne, Ideal.absNorm_eq_zero_iff])
  have hN := Nat.le_of_dvd hpos (map_dvd Ideal.absNorm h_loc_17015)
  rw [map_prod] at hN
  simp only [map_pow] at hN
  have wed_100 : ∀ v : HeightOneSpectrum (𝓞 F), (0 : ℝ) < Ideal.absNorm v.asIdeal := fun v => by
    exact_mod_cast Nat.pos_of_ne_zero (by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot)
  calc ∑ v ∈ S, (valuation_pow_degree_le_of_total_degree_le v z : ℝ) * paired_integrals_eq_diagonal v = Real.log (∏ v ∈ S, (Ideal.absNorm v.asIdeal : ℝ) ^ valuation_pow_degree_le_of_total_degree_le v z) := by
        rw [Real.log_prod (fun v _ => (pow_pos (wed_100 v) _).ne')]
        exact Finset.sum_congr rfl fun v _ => by rw [Real.log_pow, paired_integrals_eq_diagonal]
    _ ≤ _ := Real.log_le_log (Finset.prod_pos fun v _ => pow_pos (wed_100 v) _) (by exact_mod_cast hN)

theorem log_norm_le_of_bad_reduction {z : 𝓞 F} (hz : z ≠ 0) :
    Real.log (Ideal.absNorm (Ideal.span {z})) ≤ finrank ℚ F * lie_hom_of_commutator z := by
  obtain ⟨-, h1, -, -, h2⟩ := CommonFormallyEtaleHypersurfaceChart.Data_1.number_field_polynomial_relation_holds F z z hz hz
  rw [Ideal.absNorm_span_singleton, Nat.cast_natAbs, Int.cast_abs, h2]
  exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)

theorem translated_modular_norm_one : lie_hom_of_commutator (1 : 𝓞 F) = 0 := by simp [lie_hom_of_commutator, NumberField.house]

theorem height_pow_le_mul (x : 𝓞 F) (k : ℕ) : lie_hom_of_commutator (x ^ k) ≤ k * lie_hom_of_commutator x := by
  induction k with
  | zero => simp [translated_modular_norm_one]
  | succ k ih =>
    rw [pow_succ]
    have := (w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart.prime_norm_bound_holds_1 F (x ^ k) x).1
    push_cast
    linarith

theorem infinite_place_apply_le_house_1 (w : InfinitePlace F) (x : F) : w x ≤ house x := by
  rw [← InfinitePlace.norm_embedding_eq]
  exact norm_embedding_le_house x w.embedding

theorem house_le_of_forall_norm_le (x : F) (B : ℝ) (hB : 0 ≤ B) (h : ∀ w : InfinitePlace F, w x ≤ B) : house x ≤ B := by
  unfold house
  rw [pi_norm_le_iff_of_nonneg hB]
  intro φ
  rw [NumberField.canonicalEmbedding.apply_at, ← InfinitePlace.apply]
  exact h _

theorem log_height_le_log_add_log {z : 𝓞 F} {B : ℝ} (hB : 1 ≤ B) (h : ∀ w : InfinitePlace F, w (z : F) ≤ B) :
    lie_hom_of_commutator z ≤ Real.log B :=
  Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _))
    (max_le hB (house_le_of_forall_norm_le _ B (by linarith) h))

theorem pos_log_place_le_height (w : InfinitePlace F) (z : 𝓞 F) : Real.posLog (w (z : F)) ≤ lie_hom_of_commutator z := by
  rw [Real.posLog_eq_log_max_one (infinite_place_nonneg w _)]
  exact Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) (max_le_max le_rfl (infinite_place_apply_le_house_1 w _))

theorem pos_log_pow_le (x : ℝ) (k : ℕ) : Real.posLog (x ^ k) ≤ k * Real.posLog x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    have := Real.posLog_mul (x := x ^ k) (y := x)
    push_cast
    linarith

theorem log_abs_norm_eq_sum_infinite_places {z : 𝓞 F} (hz : z ≠ 0) :
    Real.log |((Algebra.norm ℤ z : ℤ) : ℝ)| = ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (z : F)) := by
  have h := InfinitePlace.prod_eq_abs_norm (z : F)
  have hq : ((Algebra.norm ℤ z : ℤ) : ℚ) = Algebra.norm ℚ (z : F) := Algebra.coe_norm_int z
  have hpos : ∀ w : InfinitePlace F, 0 < w (z : F) := fun w => w.pos_iff.mpr (by exact_mod_cast hz)
  have e : |((Algebra.norm ℤ z : ℤ) : ℝ)| = ∏ w : InfinitePlace F, w (z : F) ^ w.mult := by
    rw [h, ← hq]
    push_cast
    rfl
  rw [e, Real.log_prod (fun w _ => (pow_pos (hpos w) _).ne')]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Real.log_pow]

theorem sum_weighted_pos_log_le_degree_mul_height (z : 𝓞 F) :
    ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.posLog (w (z : F)) ≤ finrank ℚ F * lie_hom_of_commutator z := by
  calc _ ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) * lie_hom_of_commutator z :=
        Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (pos_log_place_le_height w z) (Nat.cast_nonneg _)
    _ = _ := by
        rw [← Finset.sum_mul]
        congr 1
        exact_mod_cast InfinitePlace.sum_mult_eq

theorem weighted_inverse_pos_log_sum_le {z : 𝓞 F} (hz : z ≠ 0) :
    ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.posLog (w (z : F))⁻¹ ≤ finrank ℚ F * lie_hom_of_commutator z := by
  have h1 : ∀ w : InfinitePlace F, Real.posLog (w (z : F))⁻¹ = Real.posLog (w (z : F)) - Real.log (w (z : F)) :=
    fun w => by have := Real.posLog_sub_posLog_inv (x := w (z : F)); linarith
  simp only [h1, mul_sub, Finset.sum_sub_distrib]
  have h2 : 0 ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (z : F)) := by
    rw [← log_abs_norm_eq_sum_infinite_places hz]
    obtain ⟨h0, -, -, -, h3⟩ := CommonFormallyEtaleHypersurfaceChart.Data_1.number_field_polynomial_relation_holds F z z hz hz
    rw [h3]
    exact mul_nonneg (Nat.cast_nonneg _) h0
  linarith [sum_weighted_pos_log_le_degree_mul_height z]

end admissible_family_bound

open admissible_family_bound in
theorem admissible_family_estimate : admissible_family_bound := by
  intro hP F _ _ x Δ θ a b r f S y hb hf hS
  have he1 : 1 ≤ f.e := by
    obtain ⟨j, _ | i⟩ := f
    · simp at hf
    · exact Nat.le_add_left 1 _
  have hw : f.weighted_norm_mul_le = ![4, 8 * f.e + 9, 12 * f.e + 8] := by
    obtain ⟨j, _ | i⟩ := f
    · simp at hf
    · rfl
  set l : 𝓞 F := exists_branched_fibers_and_pullback f.1 a b with hl
  have hlo_200 : l ≠ 0 := hb.eq.2 f.1
  obtain ⟨-, -, h_ne_zero_829, hθ⟩ := hb.mem
  have h_le_4103 : lie_hom_of_commutator l ≤ θ := hb.le.2 f.1
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  set L := Real.log (3 * degree_exponential_bound F) with h_loc_21268
  have hμ : 1 ≤ 3 * degree_exponential_bound F := by
    have h1 : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
    have h2 : 1 ≤ Real.exp (log_discriminant F) := Real.one_le_exp (log_discriminant_nonneg_3 F)
    unfold degree_exponential_bound
    nlinarith
  have hL : 0 ≤ L := Real.log_nonneg hμ
  have hP0 : 0 ≤ lie_hom_of_commutator Δ := integer_invariant_nonneg Δ
  have h_ne_zero_1249 : 0 ≤ θ := by linarith
  have h_loc_18941 : ∀ v : HeightOneSpectrum (𝓞 F), 0 ≤ paired_integrals_eq_diagonal v := fun v => Real.log_natCast_nonneg _
  have h_mem_1550 : ∑ v ∈ S, (y v : ℝ) * paired_integrals_eq_diagonal v ≤ finrank ℚ F * θ := by
    calc ∑ v ∈ S, (y v : ℝ) * paired_integrals_eq_diagonal v ≤ ∑ v ∈ S, (valuation_pow_degree_le_of_total_degree_le v l : ℝ) * paired_integrals_eq_diagonal v := by
          refine Finset.sum_le_sum fun v wed_100 => mul_le_mul_of_nonneg_right ?_ (h_loc_18941 v)
          have h1 := (hS v wed_100).2.2
          have h2 : y v ≤ f.e * y v := Nat.le_mul_of_pos_left _ he1
          exact_mod_cast h2.trans h1
      _ ≤ Real.log (Ideal.absNorm (Ideal.span {l})) := weighted_log_le_log_abs_norm S hlo_200
      _ ≤ finrank ℚ F * lie_hom_of_commutator l := log_norm_le_of_bad_reduction hlo_200
      _ ≤ finrank ℚ F * θ := mul_le_mul_of_nonneg_left h_le_4103 hd.le
  choose c hc using fun (v : HeightOneSpectrum (𝓞 F)) (k : ℕ) => exists_exact_ideal_order v k
  have h_ne_108 : Ideal.span {Δ} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  obtain ⟨Y, h_mem_1528, h_mem_152, h_arg_11299, h_loc_2056⟩ := hP F S (fun v => c v (y v)) (fun v => y v + 1) (Ideal.span {Δ}) 0
      (2 * θ + lie_hom_of_commutator Δ) h_ne_108 (by
        have h1 : ∑ v ∈ S, ((y v + 1 : ℕ) : ℝ) * paired_integrals_eq_diagonal v ≤ 2 * ∑ v ∈ S, (y v : ℝ) * paired_integrals_eq_diagonal v := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun v wed_100 => ?_
          have : (1 : ℝ) ≤ y v := by exact_mod_cast (hS v wed_100).1
          push_cast
          nlinarith [h_loc_18941 v]
        have h2 := log_norm_le_of_bad_reduction h_ne_zero_829
        simp only [map_zero, Real.posLog_zero, mul_zero, Finset.sum_const_zero, add_zero]
        nlinarith)
  have h_mem_868 : ∀ v ∈ S, valuation_pow_degree_le_of_total_degree_le v Y = y v := fun v wed_100 =>
    order_eq_of_congr_pow v h_mem_1528 (hc v (y v)).1 (hc v (y v)).2 (h_mem_152 v wed_100)
  have h_loc_16465 : lie_hom_of_commutator Y ≤ L + (2 * θ + lie_hom_of_commutator Δ) := by
    have hB : 1 ≤ 3 * degree_exponential_bound F * Real.exp (2 * θ + lie_hom_of_commutator Δ) := by
      have := Real.one_le_exp (by linarith : (0 : ℝ) ≤ 2 * θ + lie_hom_of_commutator Δ)
      nlinarith
    have := log_height_le_log_add_log hB fun w => by
      have h := h_loc_2056 w
      simp only [map_zero, max_eq_left (zero_le_one' ℝ), mul_one] at h
      exact h
    rwa [Real.log_mul (by linarith) (Real.exp_pos _).ne', Real.log_exp] at this
  have h_loc_8705 : Δ ∣ Y := dvd_of_valuation_exponents_le h_ne_zero_829 h_mem_1528 fun v => by
    by_cases wed_100 : v ∈ S
    · rw [h_mem_868 v wed_100]; exact (hS v wed_100).2.1
    · exact (mem_ideal_pow_iff_le_valuation v h_mem_1528 _).1 (h_arg_11299 v wed_100 _ (prime_pow_dvd_span_singleton v h_ne_zero_829))
  have h_ne_zero_970 : Y ^ f.e ≠ 0 := pow_ne_zero _ h_mem_1528
  have h_ne_zero_1161 : Δ * Y ^ f.e ≠ 0 := mul_ne_zero h_ne_zero_829 h_ne_zero_970
  have h_loc_23447 : (Y : F) ≠ 0 := by exact_mod_cast h_mem_1528
  set η : F := (l : F) / (Y : F) ^ f.e with hη
  set ν : ℝ := 3 * θ + lie_hom_of_commutator Δ + 2 * f.e * lie_hom_of_commutator Y with hν
  have h_loc_2359 : Ideal.span {Δ * Y ^ f.e} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  have h_loc_12296 : ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.posLog (w η) ≤
      finrank ℚ F * lie_hom_of_commutator l + f.e * (finrank ℚ F * lie_hom_of_commutator Y) := by
    have h1 : ∀ w : InfinitePlace F,
        Real.posLog (w η) ≤ Real.posLog (w (l : F)) + f.e * Real.posLog (w (Y : F))⁻¹ := fun w => by
      rw [hη, map_div₀, map_pow, div_eq_mul_inv, ← inv_pow]
      have := pos_log_pow_le (w (Y : F))⁻¹ f.e
      have := Real.posLog_mul (x := w (l : F)) (y := (w (Y : F))⁻¹ ^ f.e)
      linarith
    have hi : (0 : ℝ) ≤ f.e := Nat.cast_nonneg _
    calc _ ≤ ∑ w : InfinitePlace F, ((w.mult : ℝ) * Real.posLog (w (l : F)) +
          f.e * ((w.mult : ℝ) * Real.posLog (w (Y : F))⁻¹)) := Finset.sum_le_sum fun w _ => by
            have := mul_le_mul_of_nonneg_left (h1 w) (Nat.cast_nonneg (α := ℝ) w.mult)
            linarith
      _ = ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.posLog (w (l : F)) +
          f.e * ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.posLog (w (Y : F))⁻¹ := by
            rw [Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ _ := by
            have := sum_weighted_pos_log_le_degree_mul_height l
            have := mul_le_mul_of_nonneg_left (weighted_inverse_pos_log_sum_le h_mem_1528) hi
            linarith
  obtain ⟨n, form_nonneg_of_mem, hnS, h_loc_18913, h_loc_21909⟩ := hP F S (fun v => c v (valuation_pow_degree_le_of_total_degree_le v Δ)) (fun v => valuation_pow_degree_le_of_total_degree_le v Δ + 1)
      (Ideal.span {Δ * Y ^ f.e}) η ν h_loc_2359 (by
        have h1 : ∑ v ∈ S, ((valuation_pow_degree_le_of_total_degree_le v Δ + 1 : ℕ) : ℝ) * paired_integrals_eq_diagonal v ≤ 2 * ∑ v ∈ S, (y v : ℝ) * paired_integrals_eq_diagonal v := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun v wed_100 => ?_
          have h1 : (1 : ℝ) ≤ y v := by exact_mod_cast (hS v wed_100).1
          have h2 : (valuation_pow_degree_le_of_total_degree_le v Δ : ℝ) ≤ y v := by exact_mod_cast (hS v wed_100).2.1
          push_cast
          nlinarith [h_loc_18941 v]
        have h2 := log_norm_le_of_bad_reduction h_ne_zero_1161
        have h3 : lie_hom_of_commutator (Δ * Y ^ f.e) ≤ lie_hom_of_commutator Δ + f.e * lie_hom_of_commutator Y := by
          have := (w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart.prime_norm_bound_holds_1 F Δ (Y ^ f.e)).1
          have := height_pow_le_mul Y f.e
          linarith
        have h4 := mul_le_mul_of_nonneg_left h3 hd.le
        have h5 := mul_le_mul_of_nonneg_left h_le_4103 hd.le
        rw [hν]
        nlinarith)
  have h_mem_2198 : ∀ v ∈ S, valuation_pow_degree_le_of_total_degree_le v n = valuation_pow_degree_le_of_total_degree_le v Δ := fun v wed_100 =>
    order_eq_of_congr_pow v form_nonneg_of_mem (hc v (valuation_pow_degree_le_of_total_degree_le v Δ)).1 (hc v (valuation_pow_degree_le_of_total_degree_le v Δ)).2 (hnS v wed_100)
  have h_le_827 : ∀ v ∉ S, valuation_pow_degree_le_of_total_degree_le v Δ + f.e * valuation_pow_degree_le_of_total_degree_le v Y ≤ valuation_pow_degree_le_of_total_degree_le v n := fun v wed_100 => by
    have := (mem_ideal_pow_iff_le_valuation v form_nonneg_of_mem _).1 (h_loc_18913 v wed_100 _ (prime_pow_dvd_span_singleton v h_ne_zero_1161))
    rwa [valuation_exponent_mul v h_ne_zero_829 h_ne_zero_970, valuation_exponent_pow v h_mem_1528] at this
  have height_ratio_le : Y ^ f.e ∣ n * l := dvd_of_valuation_exponents_le h_ne_zero_970 (mul_ne_zero form_nonneg_of_mem hlo_200) fun v => by
    rw [valuation_exponent_pow v h_mem_1528, valuation_exponent_mul v form_nonneg_of_mem hlo_200]
    by_cases wed_100 : v ∈ S
    · rw [h_mem_868 v wed_100]
      have := (hS v wed_100).2.2
      generalize f.e * y v = P at *
      omega
    · have := h_le_827 v wed_100
      generalize f.e * valuation_pow_degree_le_of_total_degree_le v Y = P at *
      omega
  obtain ⟨E, hE⟩ := height_ratio_le
  have h_loc_1940 : E ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hE
    exact mul_ne_zero form_nonneg_of_mem hlo_200 hE
  have h_loc_17007 : ∀ v, valuation_pow_degree_le_of_total_degree_le v n + valuation_pow_degree_le_of_total_degree_le v l = f.e * valuation_pow_degree_le_of_total_degree_le v Y + valuation_pow_degree_le_of_total_degree_le v E := fun v => by
    have := congrArg (valuation_pow_degree_le_of_total_degree_le v) hE
    rwa [valuation_exponent_mul v form_nonneg_of_mem hlo_200, valuation_exponent_mul v h_ne_zero_970 h_loc_1940, valuation_exponent_pow v h_mem_1528] at this
  have h_ne_zero_1018 : Δ ∣ E := dvd_of_valuation_exponents_le h_ne_zero_829 h_loc_1940 fun v => by
    have h1 := h_loc_17007 v
    by_cases wed_100 : v ∈ S
    · rw [h_mem_2198 v wed_100, h_mem_868 v wed_100] at h1
      have := (hS v wed_100).2.2
      generalize f.e * y v = P at *
      omega
    · have := h_le_827 v wed_100
      generalize f.e * valuation_pow_degree_le_of_total_degree_le v Y = P at *
      omega
  have h_ne_zero_1140 : Δ ∣ n := dvd_of_valuation_exponents_le h_ne_zero_829 form_nonneg_of_mem fun v => by
    by_cases wed_100 : v ∈ S
    · rw [h_mem_2198 v wed_100]
    · have := h_le_827 v wed_100
      omega
  have hB : 1 ≤ 3 * degree_exponential_bound F * Real.exp ν := by
    have : 0 ≤ ν := by
      rw [hν]
      have := integer_invariant_nonneg Y
      positivity
    have := Real.one_le_exp this
    nlinarith
  have h_le_7457 : Real.log (3 * degree_exponential_bound F * Real.exp ν) = L + ν := by
    rw [Real.log_mul (by linarith) (Real.exp_pos _).ne', Real.log_exp]
  have hnle : lie_hom_of_commutator n ≤ L + ν := by
    rw [← h_le_7457]
    exact log_height_le_log_add_log hB fun w =>
      le_trans (le_mul_of_one_le_right (infinite_place_nonneg w _) (le_max_left _ _)) (h_loc_21909 w)
  have hEF : (E : F) = (n : F) * η := by
    have h : ((n * l : 𝓞 F) : F) = ((Y ^ f.e * E : 𝓞 F) : F) := by rw [hE]
    push_cast at h
    rw [hη, mul_div_assoc', eq_div_iff (pow_ne_zero _ h_loc_23447), h]
    ring
  have h_le_4664 : lie_hom_of_commutator E ≤ L + ν := by
    rw [← h_le_7457]
    refine log_height_le_log_add_log hB fun w => le_trans ?_ (h_loc_21909 w)
    rw [hEF, map_mul]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) (infinite_place_nonneg w _)
  have mul_vec_mem_kernel : (0 : ℝ) ≤ f.e := Nat.cast_nonneg _
  have height_bound_prod : (f.e : ℝ) * lie_hom_of_commutator Y ≤ f.e * (L + 2 * θ + lie_hom_of_commutator Δ) := mul_le_mul_of_nonneg_left (by linarith) mul_vec_mem_kernel
  have h_loc_21127 : (f.e : ℝ) * (L + lie_hom_of_commutator Δ) ≤ f.e * (θ / 32) := mul_le_mul_of_nonneg_left (by linarith) mul_vec_mem_kernel
  have h_le_5433 : 0 ≤ (f.e : ℝ) * θ := mul_nonneg mul_vec_mem_kernel h_ne_zero_1249
  have hν' : L + ν ≤ (8 * f.e + 9) * θ := by rw [hν]; nlinarith
  refine ⟨![Y, E, n], ?_, fun v wed_100 => ⟨h_mem_868 v wed_100, h_mem_2198 v wed_100⟩⟩
  unfold AdmissibleIntegralTuple
  refine ⟨fun k => ?_, ?_⟩
  · rw [hw]
    fin_cases k
    · show Y ≠ 0 ∧ Δ ∣ Y ∧ lie_hom_of_commutator Y ≤ ((4 : ℕ) : ℝ) * θ
      refine ⟨h_mem_1528, h_loc_8705, ?_⟩
      push_cast
      linarith
    · show E ≠ 0 ∧ Δ ∣ E ∧ lie_hom_of_commutator E ≤ ((8 * f.e + 9 : ℕ) : ℝ) * θ
      refine ⟨h_loc_1940, h_ne_zero_1018, ?_⟩
      push_cast
      linarith
    · show n ≠ 0 ∧ Δ ∣ n ∧ lie_hom_of_commutator n ≤ ((12 * f.e + 8 : ℕ) : ℝ) * θ
      refine ⟨form_nonneg_of_mem, h_ne_zero_1140, ?_⟩
      push_cast
      nlinarith
  · show n * exists_branched_fibers_and_pullback f.1 a b = Y ^ f.e * E
    exact hE

end w_arith.Flat.One
