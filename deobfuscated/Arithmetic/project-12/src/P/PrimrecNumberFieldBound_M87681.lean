module
public import P.HeightLeOfAevalEqZero_M85497
public import P.FgAdjoinAndIsTranscendenceBasis_M49596
public import P.FiniteValuationLtOne_M38485
public import P.DedekindIntegralityConditionHolds_M77053

@[expose] public section

noncomputable section

namespace Corollaries_1

open NumberField IsDedekindDomain Real Module Polynomial AbcStatement_1

def arithmetic_size_bound_2 (e H : ℕ) : ℕ :=
  e * adic_height_bound e (e * H) + e * adic_height_bound e H +
    (e + 1) * H * ((e + 1) * H + 1) ^ e + 1

theorem dedekind_degree_height_estimate_mono {e e' H H' : ℕ} (he : e ≤ e') (hH : H ≤ H') :
    arithmetic_size_bound_2 e H ≤ arithmetic_size_bound_2 e' H' := by
  unfold arithmetic_size_bound_2
  gcongr
  all_goals first
    | exact adic_height_bound_mono he (Nat.mul_le_mul he hH)
    | exact adic_height_bound_mono he hH
    | omega

theorem primrec_number_field_bound : Primrec₂ arithmetic_size_bound_2 := by
  have ten_101 : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  have hE : Primrec fun q : ℕ × ℕ => q.1 := Primrec.fst
  have hR' : Primrec fun q : ℕ × ℕ => adic_height_bound q.1 (q.1 * q.2) :=
    primrec_adic_height_bound.comp hE (Primrec.nat_mul.comp hE Primrec.snd)
  have hR : Primrec fun q : ℕ × ℕ => adic_height_bound q.1 q.2 :=
    primrec_adic_height_bound.comp hE Primrec.snd
  have hA : Primrec fun q : ℕ × ℕ => (q.1 + 1) * q.2 :=
    Primrec.nat_mul.comp (Primrec.nat_add.comp hE (Primrec.const 1)) Primrec.snd
  have hM : Primrec fun q : ℕ × ℕ => (q.1 + 1) * q.2 * ((q.1 + 1) * q.2 + 1) ^ q.1 :=
    Primrec.nat_mul.comp hA (ten_101.comp (Primrec.nat_add.comp hA (Primrec.const 1)) hE)
  exact Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_add.comp
    (Primrec.nat_mul.comp hE hR') (Primrec.nat_mul.comp hE hR)) hM) (Primrec.const 1)

private lemma ht_nonneg_of_number_field {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private lemma pair_height_nonneg {F : Type} [Field F] [NumberField F] (f : ℚ[X]) (x : F) :
    0 ≤ projective_height_1 f x :=
  div_nonneg (finsum_nonneg fun _ => finsum_nonneg fun _ => log_natCast_nonneg _) (Nat.cast_nonneg _)

private lemma exists_valuation_bound_aeval {p g G Q : ℚ[X]} {N n : ℕ} (hn : n ≠ 0)
    (hQ : G ^ N = g.comp p * Q)
    (hnp : ∀ (F : Type) [Field F] [NumberField F] (x : F) (v : HeightOneSpectrum (𝓞 F)),
      (n : 𝓞 F) ∉ v.asIdeal → v.valuation F x ≤ 1 → v.valuation F (aeval x p) ≤ 1)
    (h_le_2579 : ∀ (F : Type) [Field F] [NumberField F] (x : F) (v : HeightOneSpectrum (𝓞 F)),
      (n : 𝓞 F) ∉ v.asIdeal → v.valuation F x ≤ 1 → v.valuation F (aeval x Q) ≤ 1)
    {F : Type} [Field F] [NumberField F] (x : F) (hG : aeval x G ≠ 0) :
    projective_height_1 g (aeval x p) ≤ projective_height_1 G x + log n := by
  have hQf : {v : HeightOneSpectrum (𝓞 F) |
      1 < v.valuation F x ∨ v.valuation F (aeval x G) < 1}.Finite :=
    ((fin_109 x).union (fin_111 hG)).subset fun _ wed_100 => wed_100
  have key := finsum_log_norm_le
    (P := fun v => 1 < v.valuation F (aeval x p) ∨ v.valuation F (aeval (aeval x p) g) < 1)
    (Q := fun v => 1 < v.valuation F x ∨ v.valuation F (aeval x G) < 1)
    (R := fun v => (n : 𝓞 F) ∈ v.asIdeal) hQf (finite_places_containing_nat hn) (by
      intro v wed_100
      refine (em ((n : 𝓞 F) ∈ v.asIdeal)).elim Or.inr fun hR => Or.inl ?_
      refine (em (1 < v.valuation F x)).elim Or.inl fun hx => Or.inr ?_
      have hx' : v.valuation F x ≤ 1 := not_lt.mp hx
      rcases wed_100 with wed_100 | wed_100
      · exact absurd (hnp F x v hR hx') (not_le.mpr wed_100)
      · have h1 : v.valuation F (aeval x (G ^ N)) < 1 := by
          rw [hQ, map_mul, aeval_comp, map_mul]
          exact mul_lt_one_of_lt_of_le wed_100 (h_le_2579 F x v hR hx')
        rw [map_pow, map_pow] at h1
        by_contra h
        exact absurd h1 (not_lt.mpr (one_le_pow_of_one_le' (not_lt.mp h) N)))
  have hd : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have hc := dedekind_integrality_condition_holds_1 F n hn
  unfold projective_height_1
  refine (div_le_div_of_nonneg_right key hd).trans ?_
  rw [add_div]
  linarith

private lemma exists_bounded_integer_polynomial_lift {P : ℚ[X]} {e H : ℕ} (h : degree_and_integral_coeff_bounds P e H) :
    ∃ P' : ℤ[X], P'.map (Int.castRingHom ℚ) = P ∧ ∀ i, |P'.coeff i| ≤ (H : ℤ) := by
  obtain ⟨P', hP'⟩ := (mem_lifts P).1 ((lifts_iff_coeff_lifts P).2 fun n => by
    obtain ⟨z, -, hz⟩ := h.2 n
    exact ⟨z, by simpa using hz⟩)
  refine ⟨P', hP', fun i => ?_⟩
  obtain ⟨z, h_mem_2001, hz⟩ := h.2 i
  have h1 := congrArg (fun Q => Q.coeff i) hP'
  simp only [coeff_map, eq_intCast] at h1
  rwa [show P'.coeff i = z by exact_mod_cast h1.trans hz.symm]

private lemma valuation_integer_poly_eval_le_one {F : Type} [Field F] [NumberField F] (P : ℤ[X]) {x : F}
    (v : HeightOneSpectrum (𝓞 F)) (hx : v.valuation F x ≤ 1) :
    v.valuation F (aeval x (P.map (Int.castRingHom ℚ))) ≤ 1 := by
  rw [aeval_eq_sum_range]
  refine Valuation.map_sum_le _ fun i _ => ?_
  rw [Algebra.smul_def, map_mul, map_pow, coeff_map]
  refine mul_le_one' ?_ (pow_le_one' hx i)
  have h : algebraMap ℚ F (Int.castRingHom ℚ (P.coeff i)) = algebraMap (𝓞 F) F (P.coeff i : 𝓞 F) := by
    simp
  rw [h]
  exact v.valuation_le_one _

private lemma exists_bounded_power_factorization {P G : ℚ[X]} {e M e' H' N : ℕ} (hP0 : P ≠ 0) (hP : degree_and_integral_coeff_bounds P e M)
    (hG : degree_and_integral_coeff_bounds G e' H') (hPG : P ∣ G ^ N) :
    ∃ (n : ℕ) (Q : ℚ[X]), 0 < n ∧ n ≤ M ∧ G ^ N = P * Q ∧
      ∀ (F : Type) [Field F] [NumberField F] (x : F) (v : HeightOneSpectrum (𝓞 F)),
        (n : 𝓞 F) ∉ v.asIdeal → v.valuation F x ≤ 1 → v.valuation F (aeval x Q) ≤ 1 := by
  obtain ⟨f, hf, hfM⟩ := exists_bounded_integer_polynomial_lift hP
  obtain ⟨g, hg, -⟩ := exists_bounded_integer_polynomial_lift (hG.pow N)
  have eq_zero_of_rat_mul_integral : f ≠ 0 := by rintro rfl; exact hP0 (by rw [← hf, Polynomial.map_zero])
  have uniform_point_valuation_bound : ((f.content.natAbs : ℕ) : ℤ) = f.content :=
    Int.natAbs_of_nonneg (Int.nonneg_of_normalize_eq_self normalize_content)
  have form_nonneg_of_mem : 0 < f.content.natAbs := Int.natAbs_pos.2 (mt content_eq_zero_iff.1 eq_zero_of_rat_mul_integral)
  have pairing_neg_left : P = C ((f.content.natAbs : ℕ) : ℚ) * f.primPart.map (Int.castRingHom ℚ) := by
    rw [← hf]
    conv_lhs => rw [eq_C_content_mul_primPart f]
    rw [Polynomial.map_mul, map_C, ← uniform_point_valuation_bound]
    simp
  have hdvd : f.primPart.map (Int.castRingHom ℚ) ∣ g.map (Int.castRingHom ℚ) := by
    rw [hg]
    exact (Dvd.intro_left _ pairing_neg_left.symm).trans hPG
  obtain ⟨Q₁, hQ₁⟩ := (IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast _ _ f.isPrimitive_primPart).2 hdvd
  refine ⟨f.content.natAbs, C ((f.content.natAbs : ℚ)⁻¹) * Q₁.map (Int.castRingHom ℚ), form_nonneg_of_mem, ?_, ?_, ?_⟩
  · have hlc : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 eq_zero_of_rat_mul_integral
    have h1 : f.content.natAbs ∣ f.leadingCoeff.natAbs := Int.natAbs_dvd_natAbs.2 (content_dvd_coeff _)
    have h2 := Nat.le_of_dvd (Int.natAbs_pos.2 hlc) h1
    have h3 : (f.leadingCoeff.natAbs : ℤ) ≤ M := by
      rw [Int.natCast_natAbs]
      exact hfM f.natDegree
    omega
  · have hc : C ((f.content.natAbs : ℕ) : ℚ) * C ((f.content.natAbs : ℚ)⁻¹) = 1 := by
      rw [← C_mul, mul_inv_cancel₀ (by exact_mod_cast form_nonneg_of_mem.ne'), C_1]
    rw [← hg, hQ₁, Polynomial.map_mul, pairing_neg_left]
    calc _ = C ((f.content.natAbs : ℕ) : ℚ) * C ((f.content.natAbs : ℚ)⁻¹) *
          (f.primPart.map (Int.castRingHom ℚ) * Q₁.map (Int.castRingHom ℚ)) := by rw [hc, one_mul]
      _ = _ := by ring
  · intro F _ _ x v hn hx
    rw [map_mul, aeval_C, map_mul]
    refine mul_le_one' (le_of_eq ?_) (valuation_integer_poly_eval_le_one Q₁ v hx)
    have h1 : v.valuation F (algebraMap (𝓞 F) F (f.content.natAbs : 𝓞 F)) = 1 :=
      v.valuation_eq_one_iff_notMem.2 hn
    simp only [map_natCast] at h1
    simp only [map_inv₀, map_natCast, h1, inv_one]

theorem polynomial_estimate_of_degree_height {p g G : ℚ[X]} {e H : ℕ} (hp1 : 1 ≤ p.natDegree)
    (h_le_7478 : g.comp p = derivative p * G) (hne_106 : G ≠ 0) (hN : ∃ N : ℕ, g.comp p ∣ G ^ N) (hp : degree_and_integral_coeff_bounds p e H)
    (hg : degree_and_integral_coeff_bounds g e H) (h_le_3485 : degree_and_integral_coeff_bounds G e H) {ε ConjugatePeriodLattice : ℝ} (hε0 : 0 < ε) (h_mem_990 : 0 ≤ ConjugatePeriodLattice)
    (F : Type) [Field F] [NumberField F] (B : ℝ) (hB : -log 2 ≤ B)
    (h_loc_17868 : rat_polynomial_number_field_condition F g (ε / p.natDegree) (B + ConjugatePeriodLattice)) : rat_polynomial_number_field_condition F G ε (B + (ConjugatePeriodLattice + arithmetic_size_bound_2 e H)) := by
  have hp0 : p ≠ 0 := fun h => by simp [h] at hp1
  have hp' : derivative p ≠ 0 := fun h => by have := derivative_eq_zero.mp h; omega
  have hle_101 : 1 ≤ H := by
    obtain ⟨z, hz, h_lt_49⟩ := hp.2 p.natDegree
    have h_loc_8439 : z ≠ 0 := by
      rintro rfl
      exact hp0 (leadingCoeff_eq_zero.1 (by rw [leadingCoeff, ← h_lt_49]; simp))
    exact_mod_cast (Int.one_le_abs h_loc_8439).trans hz
  have h_ne_zero_404 : g.comp p ≠ 0 := by rw [h_le_7478]; exact mul_ne_zero hp' hne_106
  obtain ⟨N, hN⟩ := hN
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = (e + 1) * H * ((e + 1) * H + 1) ^ e := ⟨_, rfl⟩
  obtain ⟨n, Q, form_nonneg_of_mem, h_le_6398, hQ, h_le_2579⟩ := exists_bounded_power_factorization h_ne_zero_404 (hg.comp hp) h_le_3485 hN
  rw [← hM] at h_le_6398
  have h_loc_20895 : rational_polynomial_bounds (1 : ℚ[X]) e H := degree_and_integral_coeff_bounds.rational_bounds_of_degree_height ⟨by simp, fun i => ⟨if i = 0 then 1 else 0,
    by split_ifs <;> simp; omega, by simp only [coeff_one]; split_ifs <;> simp_all⟩⟩ hle_101
  have hc := fun x : F => height_rational_map_error_le isCoprime_one_right (hp.rational_bounds_of_degree_height hle_101) h_loc_20895 F x
  have h_loc_24104 := height_le_of_aeval_eq_zero hp'
    (hp.derivative_coeff_bound.rational_bounds_of_degree_height (by simpa using Nat.mul_le_mul (hp1.trans hp.1) hle_101)) F
  have hK : ((arithmetic_size_bound_2 e H : ℕ) : ℝ) =
      e * (adic_height_bound e (e * H) : ℝ) + e * (adic_height_bound e H : ℝ) + M + 1 := by
    rw [hM]; unfold arithmetic_size_bound_2; push_cast; ring
  have h_loc_16196 : (0 : ℝ) ≤ adic_height_bound e H := Nat.cast_nonneg _
  have he0 : (0 : ℝ) ≤ e := Nat.cast_nonneg _
  have hlo_118 : 0 ≤ e * (adic_height_bound e H : ℝ) ∧ 0 ≤ e * (adic_height_bound e (e * H) : ℝ) :=
    ⟨mul_nonneg he0 h_loc_16196, mul_nonneg he0 (Nat.cast_nonneg _)⟩
  have exh_100 : log 2 < 1 ∧ log (n : ℝ) ≤ M := ⟨by linarith [Real.log_two_lt_d9], by
    linarith [Real.log_le_sub_one_of_pos (x := (n : ℝ)) (by exact_mod_cast form_nonneg_of_mem),
      (by exact_mod_cast h_le_6398 : (n : ℝ) ≤ M)]⟩
  have hnp : ∀ (F : Type) [Field F] [NumberField F] (x : F) (v : HeightOneSpectrum (𝓞 F)),
      (n : 𝓞 F) ∉ v.asIdeal → v.valuation F x ≤ 1 → v.valuation F (aeval x p) ≤ 1 := by
    intro F _ _ x v _ hx
    obtain ⟨P, hP, -⟩ := exists_bounded_integer_polynomial_lift hp
    exact hP ▸ valuation_integer_poly_eval_le_one P v hx
  have h_loc_2402 : (G.natDegree : ℝ) ≤ e := by exact_mod_cast h_le_3485.1
  have h_loc_22135 : (g.natDegree : ℝ) ≤ e := by exact_mod_cast hg.1
  have hm0 : (0 : ℝ) < p.natDegree := by exact_mod_cast hp1
  have log_height_nat_cast_le_finrank_mul : g.natDegree * p.natDegree + 1 = p.natDegree + G.natDegree := by
    have h := congrArg natDegree h_le_7478
    rw [natDegree_comp, natDegree_mul hp' hne_106, natDegree_derivative] at h
    omega
  set a : ℝ := (g.natDegree : ℝ) - 1 - ε / p.natDegree with h_arg_1638
  have exists_weighted_homogeneous_monic_relation : (G.natDegree : ℝ) - 1 - ε = p.natDegree * a := by
    have h := congrArg (Nat.cast (R := ℝ)) log_height_nat_cast_le_finrank_mul
    push_cast at h
    rw [h_arg_1638]; field_simp; linarith
  have triple_fst_le_card_mul : a ≤ e := by linarith [div_pos hε0 hm0]
  intro x h_ne_zero_1114
  have htx := ht_nonneg_of_number_field x
  have htc := pair_height_nonneg G x
  rw [hK]
  by_cases hx : aeval x (derivative p) = 0
  · have h2 : ((G.natDegree : ℝ) - 1 - ε) * ht x ≤ e * (adic_height_bound e (e * H) : ℝ) :=
      calc ((G.natDegree : ℝ) - 1 - ε) * ht x ≤ G.natDegree * ht x := by nlinarith
        _ ≤ e * (adic_height_bound e (e * H) : ℝ) := mul_le_mul h_loc_2402 (h_loc_24104    x hx) htx he0
    linarith
  rw [exists_weighted_homogeneous_monic_relation]
  by_cases ha : 0 ≤ a
  · have hgx : aeval (aeval x p) g ≠ 0 := by rw [← aeval_comp, h_le_7478, map_mul]; exact mul_ne_zero hx h_ne_zero_1114
    have h1 : a * ht (aeval x p) ≤ projective_height_1    g (aeval x p) + (B + ConjugatePeriodLattice) := h_loc_17868 (aeval x p) hgx
    have h2 := hc x
    simp only [map_one, div_one, natDegree_one, Nat.max_zero] at h2
    have h3 : (p.natDegree : ℝ) * ht x - adic_height_bound e H ≤ ht (aeval x p) := by
      linarith [(abs_le.mp h2).1]
    have h4 := exists_valuation_bound_aeval form_nonneg_of_mem.ne' hQ hnp     h_le_2579 x h_ne_zero_1114
    have h5 : a * (p.natDegree * ht x - adic_height_bound e H) ≤ a * ht (aeval x p) :=
      mul_le_mul_of_nonneg_left h3 ha
    have abv_100 : a * (adic_height_bound e H : ℝ)      ≤ e * adic_height_bound e H :=
      mul_le_mul_of_nonneg_right triple_fst_le_card_mul h_loc_16196
    nlinarith
  · have h1 : (p.natDegree : ℝ) * a * ht x ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hm0.le (not_le.mp ha).le) htx
    linarith

end Corollaries_1
