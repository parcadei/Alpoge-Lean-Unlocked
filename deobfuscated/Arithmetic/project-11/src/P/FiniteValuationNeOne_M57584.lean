import P.PermutedDensityOperator_M66992

section

noncomputable section
namespace ExplicitBounds_1.IntegralPolynomialModel
open NumberField IsDedekindDomain
section Lemmas
variable {F : Type} [Field F] [NumberField F]

private theorem valuation_algebra_map_lt_one_iff_1 (P : number_field_prime_space F) (r : 𝓞 F) :
    P.valuation F (algebraMap (𝓞 F) F r) < 1 ↔ r ∈ P.asIdeal := by
  rw [HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.intValuation_lt_one_iff_mem]

private theorem place_ext_of_valuation_lt_one {P P' : number_field_prime_space F}
    (h : ∀ y : F, P.valuation F y < 1 ↔ P'.valuation F y < 1) : P = P' := by
  ext r
  rw [← valuation_algebra_map_lt_one_iff_1, ← valuation_algebra_map_lt_one_iff_1, h]

private theorem valuation_rat_eq_exp (P : number_field_prime_space F) {q : ℕ} (hq : q ≠ 0) :
    P.valuation F (q : F) = WithZero.exp (-submodule_exponent P (q : F)) := by
  unfold submodule_exponent
  rw [neg_neg, WithZero.exp_log]
  exact (Valuation.ne_zero_iff _).mpr (Nat.cast_ne_zero.mpr hq)

private theorem valuation_nat_nonneg (P : number_field_prime_space F) {q : ℕ} (hq : q ≠ 0) : 0 ≤ submodule_exponent P (q :
    F) := by
  have h : P.valuation F (q : F) ≤ 1 := by
    rw [← map_natCast (algebraMap (𝓞 F) F) q, HeightOneSpectrum.valuation_of_algebraMap]
    exact HeightOneSpectrum.intValuation_le_one P _
  rw [valuation_rat_eq_exp P hq, ← WithZero.exp_zero, WithZero.exp_le_exp] at h
  omega

private theorem valuation_nat_pos_of_mem (P : number_field_prime_space F) {q : ℕ} (hq : q ≠ 0)
    (hmem : (q : 𝓞 F) ∈ P.asIdeal) : 1 ≤ submodule_exponent P (q : F) := by
  rw [← valuation_algebra_map_lt_one_iff_1, map_natCast, valuation_rat_eq_exp P hq,
    ← WithZero.exp_zero, WithZero.exp_lt_exp] at hmem
  omega

private theorem prime_pow_dvd_span_nat (P : number_field_prime_space F) {q : ℕ} (hq : q ≠ 0) :
    P.asIdeal ^ (submodule_exponent P (q : F)).toNat ∣ Ideal.span {(q : 𝓞 F)} := by
  have wed_100 : P.valuation F (q : F) = P.intValuation (q : 𝓞 F) := by
    rw [← map_natCast (algebraMap (𝓞 F) F) q, HeightOneSpectrum.valuation_of_algebraMap]
  rw [← HeightOneSpectrum.intValuation_le_pow_iff_dvd, ← wed_100, valuation_rat_eq_exp P hq,
    Int.toNat_of_nonneg (valuation_nat_nonneg P hq)]

private theorem ramification_pow_dvd_different (P : number_field_prime_space F) {q : ℕ} (hq : q.Prime) :
    P.asIdeal ^ ((submodule_exponent P (q : F)).toNat - 1) ∣ differentIdeal ℤ (𝓞 F) := by
  have : (Ideal.span {(q : ℤ)}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp hq).irreducible
  refine pow_sub_one_dvd_differentIdeal ℤ (p := Ideal.span {(q : ℤ)}) P.asIdeal _
    (by simpa [Ideal.span_singleton_eq_bot] using hq.ne_zero) ?_
  rw [Ideal.map_span, Set.image_singleton, map_natCast]
  exact prime_pow_dvd_span_nat P hq.ne_zero

private theorem prime_eq_of_mem_same_ideal {P : number_field_prime_space F} {q r : ℕ} (hq : q.Prime) (hr : r.Prime)
    (h_loc_17231 : (q : 𝓞 F) ∈ P.asIdeal) (h_loc_13194 : (r : 𝓞 F) ∈ P.asIdeal) : q = r := by
  by_contra eva_108
  obtain ⟨u, v, huv⟩ := (Nat.isCoprime_iff_coprime.mpr
    ((Nat.coprime_primes hq hr).mpr eva_108)).map (Int.castRingHom (𝓞 F))
  apply P.isPrime.ne_top
  rw [Ideal.eq_top_iff_one, ← huv]
  simp only [eq_intCast, Int.cast_natCast]
  exact P.asIdeal.add_mem (P.asIdeal.mul_mem_left u h_loc_17231) (P.asIdeal.mul_mem_left v h_loc_13194)

private theorem finite_valuation_ne_one_3 {y : F} (hy : y ≠ 0) :
    {v : number_field_prime_space F | v.valuation F y ≠ 1}.Finite := by
  refine ((HeightOneSpectrum.Support.finite (𝓞 F) y).union
    (HeightOneSpectrum.Support.finite (𝓞 F) y⁻¹)).subset fun v wed_100 => ?_
  rcases (Ne.lt_or_gt wed_100) with h | h
  · right
    change 1 < v.valuation F y⁻¹
    rw [map_inv₀]
    exact one_lt_inv_iff₀.mpr ⟨(Valuation.pos_iff _).mpr hy, h⟩
  · exact Or.inl h

private theorem log_norm_sum_le_support {x : F} (hx0 : x ≠ 0) (hx1 : x ≠ 1) (U : Finset (number_field_prime_space F)) :
    ∑ v ∈ U, (if v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1 then
        Real.log (Ideal.absNorm v.asIdeal) else 0) ≤
      ∑ᶠ (v : number_field_prime_space F) (_ : v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1),
        Real.log (Ideal.absNorm v.asIdeal) := by
  classical
  have hfin : {v : number_field_prime_space F | v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1}.Finite :=
    (finite_valuation_ne_one_3 hx0).union (finite_valuation_ne_one_3 (sub_ne_zero.mpr hx1))
  change _ ≤ ∑ᶠ v ∈ {v : number_field_prime_space F | v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1}, _
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin, ← Finset.sum_filter]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun v wed_100 => ?_)
    fun v _ _ => Real.log_natCast_nonneg _
  simpa using (Finset.mem_filter.mp wed_100).2

theorem coprime_powers_of_distinct_primes {P P' : number_field_prime_space F} (h : P ≠ P') (a b : ℕ) :
    IsCoprime (P.asIdeal ^ a) (P'.asIdeal ^ b) :=
  P.isCoprime_pow_of_ne P' h a b

theorem weighted_log_norm_le_log_discriminant {ι : Type} (T : Finset ι) (Q : ι → number_field_prime_space F) (k : ι → ℕ)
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
        rw [Nat.cast_prod, Real.log_prod fun a _ => by exact_mod_cast (pow_pos (hpos a) _).ne']
        simp [Real.log_pow]
    _ ≤ Real.log ((discr F).natAbs : ℝ) := Real.log_le_log height_bound_prod (by exact_mod_cast hle)
    _ = Real.log |(discr F : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]

private def local_prime_weight (x : F) (q : ℕ) (P : number_field_prime_space F) : ℝ :=
  if P.valuation F x = 1 ∧ P.valuation F (x - 1) = 1 then 1 - 1 / (submodule_exponent P (q : F) : ℝ) else 1

private theorem local_order_indicator_bound (x : F) (q : ℕ) (P : number_field_prime_space F) (he : 1 ≤ submodule_exponent
    P (q : F)) :
    local_prime_weight x q P * (submodule_exponent P (q : F) : ℝ) =
      (((submodule_exponent P (q : F)).toNat - 1 : ℕ) : ℝ) +
        if P.valuation F x ≠ 1 ∨ P.valuation F (x - 1) ≠ 1 then 1 else 0 := by
  have hcast : (((submodule_exponent P (q : F)).toNat - 1 : ℕ) : ℝ) = (submodule_exponent P (q : F) : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one, ← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
  have eva_108 : (submodule_exponent P (q : F) : ℝ) ≠ 0 :=
      by exact_mod_cast (show submodule_exponent P (q : F) ≠ 0 by omega)
  rw [hcast, local_prime_weight]
  split_ifs with h₁ h₂ h₂
  · tauto
  · rw [sub_mul, one_div, inv_mul_cancel₀ eva_108]
    ring
  · ring
  · tauto

end Lemmas

theorem ideal_norm_condition_holds_2 : averaged_log_sum_le_radical_add_discr := by
  intro h_loc_13446 L F _ _ _ _ _ σ w x P S hw hx0 hx1 hP
  classical
  have hn : (0 : ℝ) < Module.finrank ℚ F := Nat.cast_pos.mpr Module.finrank_pos
  have hN : (0 : ℝ) < Nat.card (L ≃ₐ[ℚ] L) := Nat.cast_pos.mpr Nat.card_pos
  have h_loc_3566 : ∀ (q : Nat.Primes) (g : L ≃ₐ[ℚ] L), ((q : ℕ) : 𝓞 F) ∈ (P q g).asIdeal := by
    intro q g
    rw [← valuation_algebra_map_lt_one_iff_1, map_natCast, hP q g, map_natCast σ, map_natCast g,
      ← map_natCast (algebraMap (𝓞 L) L), valuation_algebra_map_lt_one_iff_1]
    exact (hw q).2
  set W : Nat.Primes → number_field_prime_space F → ℝ := fun q b =>
    local_prime_weight x (q : ℕ) b * (submodule_exponent b ((q : ℕ) : F) : ℝ) * Real.log (Ideal.absNorm
        b.asIdeal)
  have step : ∀ q : Nat.Primes,
      (∑ᶠ g : L ≃ₐ[ℚ] L, local_prime_weight x (q : ℕ) (P q g) * Real.log ((q : ℕ) : ℝ)) *
          Module.finrank ℚ F =
        Nat.card (L ≃ₐ[ℚ] L) * ∑ b ∈ Finset.univ.image (P q), W q b := by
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
    rw [nsmul_eq_mul, ← hcard]
    linear_combination local_prime_weight x (q : ℕ) (P q g₀) *
      h_loc_13446 L F σ (w q) q (P q g₀) (hw q) (h_loc_3566 q g₀)
  set T := S.sigma fun q => Finset.univ.image (P q)
  have h_mem_2350 : ∀ a ∈ T, ((a.1 : ℕ) : 𝓞 F) ∈ a.2.asIdeal := by
    intro a ha
    obtain ⟨g, -, hg⟩ := Finset.mem_image.mp (Finset.mem_sigma.mp ha).2
    exact hg ▸ h_loc_3566 a.1 g
  have hinj : Set.InjOn (fun a : (_ : Nat.Primes) × number_field_prime_space F => a.2) T := by
    intro a ha b hb (h : a.2 = b.2)
    exact Sigma.ext (Subtype.ext (prime_eq_of_mem_same_ideal a.1.2 b.1.2 (h_mem_2350 a ha)
      (h ▸ h_mem_2350 b hb))) (heq_of_eq h)
  have hA := weighted_log_norm_le_log_discriminant T
      (fun a => a.2) (fun a => (submodule_exponent a.2 ((a.1 : ℕ) : F)).toNat - 1)
    (Finset.prod_dvd_of_coprime
      (fun a ha b hb hab => coprime_powers_of_distinct_primes (fun h => hab (hinj ha hb h)) _ _)
      fun (a : (_ : Nat.Primes) × number_field_prime_space F) _ => ramification_pow_dvd_different a.2 a.1.2)
  have hB := (Finset.sum_image (f := fun v : number_field_prime_space F =>
    if v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1 then Real.log (Ideal.absNorm v.asIdeal)
      else 0) hinj).symm.trans_le (log_norm_sum_le_support hx0 hx1 _)
  have hsum : ∑ q ∈ S, ∑ b ∈ Finset.univ.image (P q), W q b ≤ Real.log |(discr F : ℝ)| +
      ∑ᶠ (v : number_field_prime_space F) (_ : v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1),
        Real.log (Ideal.absNorm v.asIdeal) := by
    refine (Finset.sum_sigma S (fun q => Finset.univ.image (P q))
      fun a => W a.1 a.2).symm.trans_le (le_of_eq_of_le (Finset.sum_congr rfl fun a ha => ?_)
      (Finset.sum_add_distrib.trans_le (add_le_add hA hB)))
    simp only [W]
    rw [local_order_indicator_bound x _ _ (valuation_nat_pos_of_mem _ a.1.2.ne_zero (h_mem_2350 a ha))]
    split_ifs <;> ring
  change (∑ q ∈ S, ∑ᶠ g : L ≃ₐ[ℚ] L,
      local_prime_weight x (q : ℕ) (P q g) * Real.log ((q : ℕ) : ℝ)) / (Nat.card (L ≃ₐ[ℚ] L) : ℝ) ≤
    AbcStatement_1.logarithmicRadical_1 x + Real.log |(discr F : ℝ)| / Module.finrank ℚ F
  rw [AbcStatement_1.logarithmicRadical_1, ← add_div, div_le_div_iff₀ hN hn, Finset.sum_mul,
    Finset.sum_congr rfl fun q _ => step q, ← Finset.mul_sum, mul_comm]
  exact mul_le_mul_of_nonneg_right (by linarith) hN.le

end ExplicitBounds_1.IntegralPolynomialModel
