module
public import P.PermutedDensityOperator_M02563

@[expose] public section

noncomputable section
namespace w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1
open w_arith.exists_symplectic_action_with_shift.Core NumberField IsDedekindDomain

section Lemmas
variable {F : Type} [Field F] [NumberField F]

theorem valuation_algebra_map_lt_one_iff_1 (P : IntegralFieldRealization F) (r : 𝓞 F) :
    P.valuation F (algebraMap (𝓞 F) F r) < 1 ↔ r ∈ P.asIdeal := by
  rw [HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.intValuation_lt_one_iff_mem]

theorem place_ext_of_valuation_lt_one {P P' : IntegralFieldRealization F}
    (h : ∀ y : F, P.valuation F y < 1 ↔ P'.valuation F y < 1) : P = P' := by
  apply HeightOneSpectrum.ext
  ext r
  rw [← valuation_algebra_map_lt_one_iff_1, ← valuation_algebra_map_lt_one_iff_1, h]

theorem nat_cast_mem_prime_of_valuation_lt_one (P : IntegralFieldRealization F) (q : ℕ) (h : P.valuation F (q : F) < 1) :
    (q : 𝓞 F) ∈ P.asIdeal := by
  rw [← valuation_algebra_map_lt_one_iff_1, map_natCast]
  exact h

theorem valuation_rat_eq_exp (P : IntegralFieldRealization F) (q : ℕ) (hq : q ≠ 0) :
    P.valuation F (q : F) = WithZero.exp (-valuation_pow_degree_le_of_total_degree_le P (q : F)) := by
  unfold valuation_pow_degree_le_of_total_degree_le
  rw [neg_neg, WithZero.exp_log]
  exact (Valuation.ne_zero_iff _).mpr (Nat.cast_ne_zero.mpr hq)

theorem valuation_nat_nonneg (P : IntegralFieldRealization F) (q : ℕ) (hq : q ≠ 0) : 0 ≤ valuation_pow_degree_le_of_total_degree_le P (q : F) := by
  have h1 : P.valuation F (q : F) ≤ 1 := by
    rw [← map_natCast (algebraMap (𝓞 F) F) q, HeightOneSpectrum.valuation_of_algebraMap]
    exact HeightOneSpectrum.intValuation_le_one P _
  rw [valuation_rat_eq_exp P q hq, ← WithZero.exp_zero, WithZero.exp_le_exp] at h1
  omega

theorem valuation_nat_pos_of_mem (P : IntegralFieldRealization F) (q : ℕ) (hq : q ≠ 0) (hmem : (q : 𝓞 F) ∈ P.asIdeal) :
    1 ≤ valuation_pow_degree_le_of_total_degree_le P (q : F) := by
  have h1 : P.valuation F (q : F) < 1 := by
    rw [← map_natCast (algebraMap (𝓞 F) F) q, valuation_algebra_map_lt_one_iff_1]
    exact hmem
  rw [valuation_rat_eq_exp P q hq, ← WithZero.exp_zero] at h1
  have h2 : ¬ (0 : ℤ) ≤ -valuation_pow_degree_le_of_total_degree_le P (q : F) := fun h => (not_le.mpr h1) (WithZero.exp_le_exp.mpr h)
  omega

theorem prime_pow_dvd_span_nat (P : IntegralFieldRealization F) (q : ℕ) (hq : q ≠ 0) :
    P.asIdeal ^ (valuation_pow_degree_le_of_total_degree_le P (q : F)).toNat ∣ Ideal.span {(q : 𝓞 F)} := by
  have wed_100 : P.valuation F (q : F) = P.intValuation (q : 𝓞 F) := by
    rw [← map_natCast (algebraMap (𝓞 F) F) q, HeightOneSpectrum.valuation_of_algebraMap]
  rw [← HeightOneSpectrum.intValuation_le_pow_iff_dvd, ← wed_100, valuation_rat_eq_exp P q hq,
    Int.toNat_of_nonneg (valuation_nat_nonneg P q hq)]

theorem ramification_pow_dvd_different (P : IntegralFieldRealization F) (q : ℕ) (hq : q.Prime) :
    P.asIdeal ^ ((valuation_pow_degree_le_of_total_degree_le P (q : F)).toNat - 1) ∣ differentIdeal ℤ (𝓞 F) := by
  haveI : (Ideal.span {(q : ℤ)}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp hq).irreducible
  refine pow_sub_one_dvd_differentIdeal ℤ (p := Ideal.span {(q : ℤ)}) P.asIdeal _
    (by simpa [Ideal.span_singleton_eq_bot] using hq.ne_zero) ?_
  rw [Ideal.map_span, Set.image_singleton, map_natCast]
  exact prime_pow_dvd_span_nat P q hq.ne_zero

theorem coprime_powers_of_distinct_primes {P P' : IntegralFieldRealization F} (h : P ≠ P') (a b : ℕ) :
    IsCoprime (P.asIdeal ^ a) (P'.asIdeal ^ b) :=
  (Ideal.isCoprime_iff_sup_eq.mpr
    (Ideal.IsMaximal.coprime_of_ne P.isMaximal P'.isMaximal fun h' => h (HeightOneSpectrum.ext h'))).pow

theorem prime_eq_of_mem_same_ideal {P : IntegralFieldRealization F} {q r : ℕ} (hq : q.Prime) (hr : r.Prime)
    (h_loc_17231 : (q : 𝓞 F) ∈ P.asIdeal) (h_loc_13194 : (r : 𝓞 F) ∈ P.asIdeal) : q = r := by
  by_contra eva_108
  obtain ⟨u, v, huv⟩ :=
    (Nat.isCoprime_iff_coprime.mpr ((Nat.coprime_primes hq hr).mpr eva_108)).map (Int.castRingHom (𝓞 F))
  apply P.isPrime.ne_top
  rw [Ideal.eq_top_iff_one, ← huv]
  simp only [eq_intCast, Int.cast_natCast]
  exact P.asIdeal.add_mem (P.asIdeal.mul_mem_left u h_loc_17231) (P.asIdeal.mul_mem_left v h_loc_13194)

theorem finite_valuation_ne_one_3 {y : F} (hy : y ≠ 0) : {v : IntegralFieldRealization F | v.valuation F y ≠ 1}.Finite := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 F) y
  have analytic_polynomial_condition_of_special_linear : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have ha0 : a ≠ 0 := by
    rintro rfl
    simp at hy
  have hunit : ∀ (v : IntegralFieldRealization F) (r : 𝓞 F), r ∉ v.asIdeal → v.valuation F (algebraMap (𝓞 F) F r) = 1 := by
    intro v r hr
    rw [HeightOneSpectrum.valuation_of_algebraMap]
    exact le_antisymm (HeightOneSpectrum.intValuation_le_one v r)
      (not_lt.mp fun h => hr ((HeightOneSpectrum.intValuation_lt_one_iff_mem v r).mp h))
  refine ((Ideal.finite_factors (I := Ideal.span {a}) ?_).union
    (Ideal.finite_factors (I := Ideal.span {b}) ?_)).subset ?_
  · rwa [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
  · rwa [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
  · intro v wed_100
    simp only [Set.mem_setOf_eq, Set.mem_union, Ideal.dvd_span_singleton] at wed_100 ⊢
    by_contra hc
    push_neg at hc
    exact wed_100 (by rw [map_div₀, hunit v a hc.1, hunit v b hc.2, div_one])

theorem log_norm_sum_le_support {x : F} (hx0 : x ≠ 0) (hx1 : x ≠ 1) (U : Finset (IntegralFieldRealization F)) :
    ∑ v ∈ U, (if v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1 then
        Real.log (Ideal.absNorm v.asIdeal) else 0) ≤
      ∑ᶠ (v : IntegralFieldRealization F) (_ : v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1),
        Real.log (Ideal.absNorm v.asIdeal) := by
  classical
  have hfin : {v : IntegralFieldRealization F | v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1}.Finite := by
    rw [Set.setOf_or]
    exact (finite_valuation_ne_one_3 hx0).union (finite_valuation_ne_one_3 (sub_ne_zero.mpr hx1))
  rw [show (∑ᶠ (v : IntegralFieldRealization F) (_ : v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1),
        Real.log (Ideal.absNorm v.asIdeal)) =
      ∑ᶠ v ∈ {v : IntegralFieldRealization F | v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1},
        Real.log (Ideal.absNorm v.asIdeal) from rfl,
    finsum_mem_eq_finite_toFinset_sum _ hfin, ← Finset.sum_filter]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun v _ _ => Real.log_natCast_nonneg _
  intro v wed_100
  rw [Set.Finite.mem_toFinset]
  exact (Finset.mem_filter.mp wed_100).2

theorem weighted_log_norm_le_log_discriminant {ι : Type} (T : Finset ι) (Q : ι → IntegralFieldRealization F) (k : ι → ℕ)
    (hdvd : (∏ a ∈ T, (Q a).asIdeal ^ k a) ∣ differentIdeal ℤ (𝓞 F)) :
    ∑ a ∈ T, (k a : ℝ) * Real.log (Ideal.absNorm (Q a).asIdeal) ≤ Real.log |(discr F : ℝ)| := by
  have hpos : ∀ a, 0 < Ideal.absNorm (Q a).asIdeal := fun a =>
    Nat.pos_of_ne_zero fun h => (Q a).ne_bot (Ideal.absNorm_eq_zero_iff.mp h)
  have hle : ∏ a ∈ T, Ideal.absNorm (Q a).asIdeal ^ k a ≤ (discr F).natAbs := by
    have h := map_dvd Ideal.absNorm hdvd
    rw [NumberField.absNorm_differentIdeal F (𝓞 F), map_prod] at h
    simp only [map_pow] at h
    exact Nat.le_of_dvd (Int.natAbs_pos.mpr (discr_ne_zero F)) h
  have height_bound_prod : (0 : ℝ) < ((∏ a ∈ T, Ideal.absNorm (Q a).asIdeal ^ k a : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Finset.prod_pos fun a _ => pow_pos (hpos a) _)
  calc ∑ a ∈ T, (k a : ℝ) * Real.log (Ideal.absNorm (Q a).asIdeal)
      = Real.log ((∏ a ∈ T, Ideal.absNorm (Q a).asIdeal ^ k a : ℕ) : ℝ) := by
        rw [Nat.cast_prod, Real.log_prod]
        · refine Finset.sum_congr rfl fun a _ => ?_
          rw [Nat.cast_pow, Real.log_pow]
        · intro a _
          exact_mod_cast (pow_pos (hpos a) _).ne'
    _ ≤ Real.log ((discr F).natAbs : ℝ) := Real.log_le_log height_bound_prod (by exact_mod_cast hle)
    _ = Real.log |(discr F : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]

def local_prime_weight (x : F) (q : ℕ) (P : IntegralFieldRealization F) : ℝ :=
  if P.valuation F x = 1 ∧ P.valuation F (x - 1) = 1 then 1 - 1 / (valuation_pow_degree_le_of_total_degree_le P (q : F) : ℝ) else 1

theorem local_order_indicator_bound (x : F) (q : ℕ) (P : IntegralFieldRealization F) (he : 1 ≤ valuation_pow_degree_le_of_total_degree_le P (q : F)) :
    local_prime_weight x q P * (valuation_pow_degree_le_of_total_degree_le P (q : F) : ℝ) =
      (((valuation_pow_degree_le_of_total_degree_le P (q : F)).toNat - 1 : ℕ) : ℝ) +
        if P.valuation F x ≠ 1 ∨ P.valuation F (x - 1) ≠ 1 then 1 else 0 := by
  have log_height_nat_cast_le_finrank_mul := Int.toNat_of_nonneg (show 0 ≤ valuation_pow_degree_le_of_total_degree_le P (q : F) by omega)
  have hcast : (((valuation_pow_degree_le_of_total_degree_le P (q : F)).toNat - 1 : ℕ) : ℝ) = (valuation_pow_degree_le_of_total_degree_le P (q : F) : ℝ) - 1 := by
    have h1 : 1 ≤ (valuation_pow_degree_le_of_total_degree_le P (q : F)).toNat := by omega
    rw [Nat.cast_sub h1, Nat.cast_one]
    congr 1
    exact_mod_cast log_height_nat_cast_le_finrank_mul
  have eva_108 : (valuation_pow_degree_le_of_total_degree_le P (q : F) : ℝ) ≠ 0 := by exact_mod_cast (show valuation_pow_degree_le_of_total_degree_le P (q : F) ≠ 0 by omega)
  rw [hcast, local_prime_weight]
  by_cases h : P.valuation F x = 1 ∧ P.valuation F (x - 1) = 1
  · rw [if_pos h, if_neg (by tauto), sub_mul, one_div, inv_mul_cancel₀ eva_108]
    ring
  · rw [if_neg h, if_pos (by tauto)]
    ring

end Lemmas

theorem ideal_norm_condition_holds_2 : averaged_log_sum_le_radical_add_discr := by
  intro h_loc_13446 L F _ _ _ _ _ σ w x P S hw hx0 hx1 hP
  classical
  have hn : (0 : ℝ) < Module.finrank ℚ F := Nat.cast_pos.mpr Module.finrank_pos
  have hN : (0 : ℝ) < Nat.card (L ≃ₐ[ℚ] L) := Nat.cast_pos.mpr Nat.card_pos
  have h_loc_3566 : ∀ (q : Nat.Primes) (g : L ≃ₐ[ℚ] L), ((q : ℕ) : 𝓞 F) ∈ (P q g).asIdeal := by
    intro q g
    apply nat_cast_mem_prime_of_valuation_lt_one
    rw [hP q g, map_natCast σ, map_natCast g, ← map_natCast (algebraMap (𝓞 L) L),
      valuation_algebra_map_lt_one_iff_1]
    exact (hw q).2
  have step : ∀ q : Nat.Primes,
      (∑ᶠ g : L ≃ₐ[ℚ] L, local_prime_weight x (q : ℕ) (P q g) * Real.log ((q : ℕ) : ℝ)) *
          Module.finrank ℚ F =
        Nat.card (L ≃ₐ[ℚ] L) * ∑ b ∈ Finset.univ.image (P q),
          local_prime_weight x (q : ℕ) b * (valuation_pow_degree_le_of_total_degree_le b ((q : ℕ) : F) : ℝ) * Real.log (Ideal.absNorm b.asIdeal) := by
    intro q
    rw [finsum_eq_sum_of_fintype,
      Finset.sum_comp (fun b => local_prime_weight x (q : ℕ) b * Real.log ((q : ℕ) : ℝ)) (P q),
      Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b hb => ?_
    obtain ⟨g₀, -, rfl⟩ := Finset.mem_image.mp hb
    have hcard : (Nat.card {g : L ≃ₐ[ℚ] L //
        ∀ y : F, (P q g₀).valuation F y < 1 ↔ (w q).valuation L (g (σ y)) < 1} : ℝ) =
        ((Finset.univ.filter fun g => P q g = P q g₀).card : ℝ) := by
      rw [Nat.card_congr (Equiv.subtypeEquivRight (q := fun g => P q g = P q g₀) fun g =>
          ⟨fun h => place_ext_of_valuation_lt_one fun y => (hP q g y).trans (h y).symm,
            fun h => by rw [← h]; exact hP q g⟩),
        Nat.card_eq_fintype_card, Fintype.card_subtype]
    have key := h_loc_13446 L F σ (w q) q (P q g₀) (hw q) (h_loc_3566 q g₀)
    rw [nsmul_eq_mul, ← hcard]
    linear_combination local_prime_weight x (q : ℕ) (P q g₀) * key
  set T := S.sigma fun q => Finset.univ.image (P q) with hT
  have h_mem_2350 : ∀ a ∈ T, ((a.1 : ℕ) : 𝓞 F) ∈ a.2.asIdeal := by
    intro a ha
    obtain ⟨-, hb⟩ := Finset.mem_sigma.mp ha
    obtain ⟨g, -, hg⟩ := Finset.mem_image.mp hb
    rw [← hg]
    exact h_loc_3566 a.1 g
  have hinj : ∀ a ∈ T, ∀ b ∈ T, a.2 = b.2 → a = b := by
    intro a ha b hb h
    have hb' : ((b.1 : ℕ) : 𝓞 F) ∈ a.2.asIdeal := by rw [h]; exact h_mem_2350 b hb
    exact Sigma.ext (Subtype.ext (prime_eq_of_mem_same_ideal a.1.2 b.1.2 (h_mem_2350 a ha) hb')) (heq_of_eq h)
  have hA := weighted_log_norm_le_log_discriminant T (fun a => a.2) (fun a => (valuation_pow_degree_le_of_total_degree_le a.2 ((a.1 : ℕ) : F)).toNat - 1)
    (Finset.prod_dvd_of_coprime
      (fun a ha b hb hab => coprime_powers_of_distinct_primes (fun h => hab (hinj a ha b hb h)) _ _)
      fun a _ => ramification_pow_dvd_different a.2 a.1 a.1.2)
  have hB : ∑ a ∈ T, (if a.2.valuation F x ≠ 1 ∨ a.2.valuation F (x - 1) ≠ 1 then
        Real.log (Ideal.absNorm a.2.asIdeal) else 0) ≤
      ∑ᶠ (v : IntegralFieldRealization F) (_ : v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1),
        Real.log (Ideal.absNorm v.asIdeal) := by
    calc _ = ∑ v ∈ T.image (fun a => a.2), (if v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1 then
            Real.log (Ideal.absNorm v.asIdeal) else 0) :=
          (Finset.sum_image (s := T) (g := fun a => a.2) fun a ha b hb h => hinj a ha b hb h).symm
      _ ≤ _ := log_norm_sum_le_support hx0 hx1 _
  have hsum : ∑ q ∈ S, ∑ b ∈ Finset.univ.image (P q),
      local_prime_weight x (q : ℕ) b * (valuation_pow_degree_le_of_total_degree_le b ((q : ℕ) : F) : ℝ) * Real.log (Ideal.absNorm b.asIdeal) ≤
      Real.log |(discr F : ℝ)| + ∑ᶠ (v : IntegralFieldRealization F) (_ : v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1),
        Real.log (Ideal.absNorm v.asIdeal) := by
    calc _ = ∑ a ∈ T, local_prime_weight x (a.1 : ℕ) a.2 * (valuation_pow_degree_le_of_total_degree_le a.2 ((a.1 : ℕ) : F) : ℝ) *
            Real.log (Ideal.absNorm a.2.asIdeal) :=
          (Finset.sum_sigma S (fun q => Finset.univ.image (P q)) fun a =>
            local_prime_weight x (a.1 : ℕ) a.2 * (valuation_pow_degree_le_of_total_degree_le a.2 ((a.1 : ℕ) : F) : ℝ) *
              Real.log (Ideal.absNorm a.2.asIdeal)).symm
      _ = ∑ a ∈ T, ((((valuation_pow_degree_le_of_total_degree_le a.2 ((a.1 : ℕ) : F)).toNat - 1 : ℕ) : ℝ) * Real.log (Ideal.absNorm a.2.asIdeal) +
            if a.2.valuation F x ≠ 1 ∨ a.2.valuation F (x - 1) ≠ 1 then
              Real.log (Ideal.absNorm a.2.asIdeal) else 0) := by
          refine Finset.sum_congr rfl fun a ha => ?_
          rw [local_order_indicator_bound x _ _ (valuation_nat_pos_of_mem _ _ a.1.2.ne_zero (h_mem_2350 a ha))]
          split_ifs <;> ring
      _ ≤ _ := by
          rw [Finset.sum_add_distrib]
          exact add_le_add hA hB
  have szp_100 : (∑ q ∈ S, ∑ᶠ g : L ≃ₐ[ℚ] L, local_prime_weight x (q : ℕ) (P q g) * Real.log ((q : ℕ) : ℝ)) *
        Module.finrank ℚ F =
      Nat.card (L ≃ₐ[ℚ] L) * ∑ q ∈ S, ∑ b ∈ Finset.univ.image (P q),
        local_prime_weight x (q : ℕ) b * (valuation_pow_degree_le_of_total_degree_le b ((q : ℕ) : F) : ℝ) * Real.log (Ideal.absNorm b.asIdeal) := by
    rw [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ => step q
  show (∑ q ∈ S, ∑ᶠ g : L ≃ₐ[ℚ] L, local_prime_weight x (q : ℕ) (P q g) * Real.log ((q : ℕ) : ℝ)) /
      (Nat.card (L ≃ₐ[ℚ] L) : ℝ) ≤ AbcStatement_1.logarithmicRadical_1 x + Real.log |(discr F : ℝ)| / Module.finrank ℚ F
  rw [AbcStatement_1.logarithmicRadical_1, ← add_div, div_le_div_iff₀ hN hn, szp_100, mul_comm]
  exact mul_le_mul_of_nonneg_right (by linarith) hN.le

end w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1
