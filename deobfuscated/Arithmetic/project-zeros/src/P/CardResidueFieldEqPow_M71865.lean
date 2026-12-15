module

public import P.GaloisSeries_M82919
public import P.TwoLeAbsNormMaximalIdeal_M75049
public import P.IdealGaloisPairsFormula_M21485

@[expose] public section

namespace ExtendedRiemannHypothesis_1.ideal_growth_bound.DedekindIdeal_1

open NumberField IsDedekindDomain

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem finite_height_one_quotient (v : HeightOneSpectrum (𝓞 F)) : Finite (𝓞 F ⧸ v.asIdeal) := by
  refine (Ideal.absNorm_ne_zero_iff v.asIdeal).1 ?_
  rw [Ne, Ideal.absNorm_eq_zero_iff]
  exact v.ne_bot

theorem two_le_card_residue_field (v : HeightOneSpectrum (𝓞 F)) : 2 ≤ Nat.card (𝓞 F ⧸ v.asIdeal) := by
  haveI := finite_height_one_quotient v
  haveI : v.asIdeal.IsMaximal := v.isMaximal
  letI := Ideal.Quotient.field v.asIdeal
  exact Finite.one_lt_card

theorem abs_norm_eq_card_quotient (I : Ideal (𝓞 F)) : Ideal.absNorm I = Nat.card (𝓞 F ⧸ I) := by
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]

section Galois

variable [IsGalois F E]

theorem card_residue_field_eq_pow (v : HeightOneSpectrum (𝓞 F)) (Q : Ideal (𝓞 E)) [Q.IsPrime]
    [Q.LiesOver v.asIdeal] :
    Nat.card (𝓞 E ⧸ Q) = Nat.card (𝓞 F ⧸ v.asIdeal) ^ v.asIdeal.inertiaDegIn (𝓞 E) := by
  have hnorm := Ideal.absNorm_pow_inertiaDeg (p := v.asIdeal) (q := Q)
  rw [Ideal.absNorm_apply, Ideal.absNorm_apply, Submodule.cardQuot_apply,
    Submodule.cardQuot_apply] at hnorm
  rw [Ideal.inertiaDegIn_eq_inertiaDeg v.asIdeal Q Gal(E/F), hnorm]

theorem frobenius_fixed_iff_inertia_degree_dvd (v : HeightOneSpectrum (𝓞 F)) (Q : Ideal (𝓞 E)) [Q.IsPrime]
    [hQ : Q.LiesOver v.asIdeal] (j : ℕ) :
    (∀ y : 𝓞 E, y - y ^ (Nat.card (𝓞 F ⧸ v.asIdeal) ^ j) ∈ Q) ↔
      v.asIdeal.inertiaDegIn (𝓞 E) ∣ j := by
  haveI : v.asIdeal.IsMaximal := v.isMaximal
  haveI : Q.IsMaximal :=
    Ideal.isMaximal_of_isIntegral_of_isMaximal_under Q (by rw [← hQ.over]; exact v.isMaximal)
  letI := Ideal.Quotient.field v.asIdeal
  letI := Ideal.Quotient.field Q
  haveI := finite_height_one_quotient v
  have rat_norm_inv_two_le_one := two_le_card_residue_field v
  have hcard := card_residue_field_eq_pow v Q
  haveI : Finite (𝓞 E ⧸ Q) :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; exact pow_ne_zero _ (by omega))
  letI : Fintype (𝓞 F ⧸ v.asIdeal) := Fintype.ofFinite _
  letI : Fintype (𝓞 E ⧸ Q) := Fintype.ofFinite _
  letI : Algebra (𝓞 F ⧸ v.asIdeal) (𝓞 E ⧸ Q) :=
    Ideal.Quotient.algebraQuotientOfLEComap (le_of_eq hQ.over)
  haveI : Module.Finite (𝓞 F ⧸ v.asIdeal) (𝓞 E ⧸ Q) := Module.Finite.of_finite
  haveI : Algebra.IsAlgebraic (𝓞 F ⧸ v.asIdeal) (𝓞 E ⧸ Q) := Algebra.IsAlgebraic.of_finite _ _
  have h_loc_17049 : Fintype.card (𝓞 F ⧸ v.asIdeal) = Nat.card (𝓞 F ⧸ v.asIdeal) :=
    Nat.card_eq_fintype_card.symm
  have hrank : Module.finrank (𝓞 F ⧸ v.asIdeal) (𝓞 E ⧸ Q) = v.asIdeal.inertiaDegIn (𝓞 E) := by
    have h := Module.card_eq_pow_finrank (K := 𝓞 F ⧸ v.asIdeal) (V := 𝓞 E ⧸ Q)
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hcard] at h
    exact (Nat.pow_right_injective rat_norm_inv_two_le_one h).symm
  have hiff : (∀ y : 𝓞 E, y - y ^ (Nat.card (𝓞 F ⧸ v.asIdeal) ^ j) ∈ Q) ↔
      FiniteField.frobeniusAlgEquivOfAlgebraic (𝓞 F ⧸ v.asIdeal) (𝓞 E ⧸ Q) ^ j = 1 := by
    rw [DFunLike.ext_iff]
    simp only [AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate, h_loc_17049,
      AlgEquiv.one_apply]
    constructor
    · intro h z
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
      have hy := h y
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, sub_eq_zero] at hy
      exact hy.symm
    · intro h y
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, sub_eq_zero]
      exact (h _).symm
  rw [hiff, ← orderOf_dvd_iff_pow_eq_one, FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic, hrank]

theorem ideal_galois_pairs_fiber (v : HeightOneSpectrum (𝓞 F)) (j : ℕ) :
    {x ∈ ideal_galois_pairs (L := E) v j | x.2 = 1}.ncard =
      if v.asIdeal.inertiaDegIn (𝓞 E) ∣ j then (v.asIdeal.primesOver (𝓞 E)).ncard else 0 := by
  have h_loc_4613 : {x ∈ ideal_galois_pairs (L := E) v j | x.2 = 1} =
      if v.asIdeal.inertiaDegIn (𝓞 E) ∣ j then
        (fun Q => (Q, (1 : Gal(E/F)))) '' v.asIdeal.primesOver (𝓞 E) else ∅ := by
    ext ⟨Q, x⟩
    split_ifs with hf
    · constructor
      · rintro ⟨⟨hQ, h_loc_18077, -⟩, hx⟩
        exact ⟨Q, ⟨hQ, ⟨h_loc_18077.symm⟩⟩, by rw [show x = 1 from hx]⟩
      · rintro ⟨Q', ⟨hQ', h_arg_4211⟩, he⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
        refine ⟨⟨hQ', h_arg_4211.over.symm, fun y => ?_⟩, rfl⟩
        rw [one_smul]
        exact (frobenius_fixed_iff_inertia_degree_dvd v Q' j).2 hf y
    · refine iff_of_false ?_ (Set.notMem_empty _)
      rintro ⟨⟨hQ, h_loc_18077, h⟩, hx⟩
      haveI := hQ
      haveI : Q.LiesOver v.asIdeal := ⟨h_loc_18077.symm⟩
      refine hf ((frobenius_fixed_iff_inertia_degree_dvd v Q j).1 fun y => ?_)
      have hy := h y
      rwa [show x = 1 from hx, one_smul] at hy
  rw [h_loc_4613]
  split_ifs
  · exact Set.ncard_image_of_injective _ fun a b h => (Prod.mk.inj h).1
  · exact Set.ncard_empty _

theorem ideal_galois_pairs_formula (v : HeightOneSpectrum (𝓞 F)) (j : ℕ) :
    (ideal_galois_pairs (L := E) v j).ncard =
      (v.asIdeal.primesOver (𝓞 E)).ncard * v.asIdeal.ramificationIdxIn (𝓞 E) := by
  haveI : v.asIdeal.IsMaximal := v.isMaximal
  obtain ⟨⟨Q, hQ, h_loc_18077⟩⟩ := (inferInstance : Nonempty (v.asIdeal.primesOver (𝓞 E)))
  haveI := hQ
  haveI := h_loc_18077
  have h1 := ExtendedRiemannHypothesis_1.FiniteModularConfigurations.PrimeIdealExtension.residue_card_pow_finrank v j Q hQ h_loc_18077.over.symm
  have h_loc_19514 :=
    Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn v.asIdeal (𝓞 E) Gal(E/F)
  rw [IsGalois.card_aut_eq_finrank] at h_loc_19514
  rw [card_residue_field_eq_pow v Q, ← pow_mul, ← h_loc_19514] at h1
  have h2 := Nat.pow_right_injective (two_le_card_residue_field v) h1
  have hf : 0 < v.asIdeal.inertiaDegIn (𝓞 E) := by
    refine Nat.pos_of_ne_zero fun h0 => ?_
    have hd : Module.finrank F E ≠ 0 := Module.finrank_pos.ne'
    rw [← h_loc_19514, h0, mul_zero, mul_zero] at hd
    exact hd rfl
  exact Nat.eq_of_mul_eq_mul_left hf (by rw [← h2]; ring)

theorem ncard_comap_fiber_eq_primes_over (v : HeightOneSpectrum (𝓞 F)) :
    {w : HeightOneSpectrum (𝓞 E) | w.asIdeal.comap (algebraMap (𝓞 F) (𝓞 E)) = v.asIdeal}.ncard =
      (v.asIdeal.primesOver (𝓞 E)).ncard := by
  have h_loc_2541 : HeightOneSpectrum.asIdeal ''
      {w : HeightOneSpectrum (𝓞 E) | w.asIdeal.comap (algebraMap (𝓞 F) (𝓞 E)) = v.asIdeal} =
      v.asIdeal.primesOver (𝓞 E) := by
    ext Q
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨w.isPrime, ⟨hw.symm⟩⟩
    · rintro ⟨hQ, h_loc_18077⟩
      have eva_108 : Q ≠ ⊥ := by
        intro h
        have wed_100 := h_loc_18077.over
        rw [h] at wed_100
        exact v.ne_bot (wed_100.trans
          (Ideal.comap_bot_of_injective _ (FaithfulSMul.algebraMap_injective (𝓞 F) (𝓞 E))))
      exact ⟨⟨Q, hQ, eva_108⟩, h_loc_18077.over.symm, rfl⟩
  rw [← h_loc_2541, Set.ncard_image_of_injective _ fun a b h => HeightOneSpectrum.ext h]

theorem exists_prime_norm_power (v : HeightOneSpectrum (𝓞 F)) (j : ℕ) (hj : 1 ≤ j) :
    ∑ᶠ (exists_nonarchimedean_approximation : HeightOneSpectrum (𝓞 E) × ℕ)
        (_ : exists_nonarchimedean_approximation.1.asIdeal.comap (algebraMap (𝓞 F) (𝓞 E)) = v.asIdeal ∧ 1 ≤ exists_nonarchimedean_approximation.2 ∧
          Ideal.absNorm exists_nonarchimedean_approximation.1.asIdeal ^ exists_nonarchimedean_approximation.2 = Ideal.absNorm v.asIdeal ^ j),
        (1 : ℂ) / exists_nonarchimedean_approximation.2 =
      if v.asIdeal.inertiaDegIn (𝓞 E) ∣ j then
        ((v.asIdeal.primesOver (𝓞 E)).ncard : ℂ) / ((j / v.asIdeal.inertiaDegIn (𝓞 E) : ℕ) : ℂ)
      else 0 := by
  haveI : v.asIdeal.IsMaximal := v.isMaximal
  set f := v.asIdeal.inertiaDegIn (𝓞 E) with h_arg_849
  set A := {w : HeightOneSpectrum (𝓞 E) | w.asIdeal.comap (algebraMap (𝓞 F) (𝓞 E)) = v.asIdeal}
    with h_arg_13123
  have hf : 0 < f := by
    obtain ⟨⟨Q, hQ, h_loc_18077⟩⟩ := (inferInstance : Nonempty (v.asIdeal.primesOver (𝓞 E)))
    haveI := hQ
    haveI := h_loc_18077
    refine Nat.pos_of_ne_zero fun h0 => ?_
    have h := card_residue_field_eq_pow v Q
    rw [← h_arg_849, h0, pow_zero] at h
    haveI : Q.IsMaximal :=
      Ideal.isMaximal_of_isIntegral_of_isMaximal_under Q (by rw [← h_loc_18077.over]; exact v.isMaximal)
    letI := Ideal.Quotient.field Q
    haveI : Finite (𝓞 E ⧸ Q) := Nat.finite_of_card_ne_zero (by rw [h]; exact one_ne_zero)
    exact absurd h (Finite.one_lt_card (α := 𝓞 E ⧸ Q)).ne'
  have h2 : 2 ≤ Ideal.absNorm v.asIdeal := by rw [abs_norm_eq_card_quotient]; exact two_le_card_residue_field v
  have h_exists_120 : ∀ w ∈ A, ∀ k : ℕ,
      Ideal.absNorm w.asIdeal ^ k = Ideal.absNorm v.asIdeal ^ j ↔ f * k = j := by
    intro w hw k
    haveI : w.asIdeal.LiesOver v.asIdeal := ⟨hw.symm⟩
    have hw' : Ideal.absNorm w.asIdeal = Ideal.absNorm v.asIdeal ^ f := by
      rw [abs_norm_eq_card_quotient, abs_norm_eq_card_quotient, card_residue_field_eq_pow v w.asIdeal]
    rw [hw', ← pow_mul]
    exact (Nat.pow_right_injective h2).eq_iff
  have h_finite_10 : A.Finite := ExtendedRiemannHypothesis_1.FiniteModularConfigurations.PrimeIdealExtension.finite_primes_above_1 (K := F) E v
  have hS : {exists_nonarchimedean_approximation : HeightOneSpectrum (𝓞 E) × ℕ |
      exists_nonarchimedean_approximation.1.asIdeal.comap (algebraMap (𝓞 F) (𝓞 E)) = v.asIdeal ∧ 1 ≤ exists_nonarchimedean_approximation.2 ∧
        Ideal.absNorm exists_nonarchimedean_approximation.1.asIdeal ^ exists_nonarchimedean_approximation.2 = Ideal.absNorm v.asIdeal ^ j} =
      if f ∣ j then (fun w => (w, j / f)) '' A else ∅ := by
    ext ⟨w, k⟩
    split_ifs with h_loc_7991
    · constructor
      · rintro ⟨hw, -, hN⟩
        have hk := (h_exists_120 w hw k).1 hN
        refine ⟨w, hw, ?_⟩
        rw [← hk, Nat.mul_div_cancel_left k hf]
      · rintro ⟨w', hw', he⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
        exact ⟨hw', Nat.div_pos (Nat.le_of_dvd (by omega) h_loc_7991) hf,
          (h_exists_120 w' hw' _).2 (Nat.mul_div_cancel' h_loc_7991)⟩
    · refine iff_of_false ?_ (Set.notMem_empty _)
      rintro ⟨hw, -, hN⟩
      exact h_loc_7991 ⟨k, ((h_exists_120 w hw k).1 hN).symm⟩
  change ∑ᶠ exists_nonarchimedean_approximation ∈ {exists_nonarchimedean_approximation : HeightOneSpectrum (𝓞 E) × ℕ |
      exists_nonarchimedean_approximation.1.asIdeal.comap (algebraMap (𝓞 F) (𝓞 E)) = v.asIdeal ∧ 1 ≤ exists_nonarchimedean_approximation.2 ∧
        Ideal.absNorm exists_nonarchimedean_approximation.1.asIdeal ^ exists_nonarchimedean_approximation.2 = Ideal.absNorm v.asIdeal ^ j}, (1 : ℂ) / exists_nonarchimedean_approximation.2 = _
  rw [hS]
  split_ifs with h_loc_7991
  · rw [finsum_mem_image fun a _ b _ h => (Prod.mk.inj h).1,
      finsum_mem_eq_finite_toFinset_sum _ h_finite_10]
    dsimp only
    rw [Finset.sum_const, nsmul_eq_mul, ← Set.ncard_eq_toFinset_card A h_finite_10, h_arg_13123, ncard_comap_fiber_eq_primes_over,
      mul_one_div]
  · exact finsum_mem_empty

end Galois

open scoped Classical in
theorem frobenius_power_positive_index [IsGalois F E] (v : HeightOneSpectrum (𝓞 F)) (j : ℕ) (hj : 1 ≤ j) :
    frobenius_power_value (L := E) (fun x : Gal(E/F) => if x = 1 then (Module.finrank F E : ℂ) else 0) v j / j =
      ∑ᶠ (exists_nonarchimedean_approximation : HeightOneSpectrum (𝓞 E) × ℕ)
        (_ : exists_nonarchimedean_approximation.1.asIdeal.comap (algebraMap (𝓞 F) (𝓞 E)) = v.asIdeal ∧ 1 ≤ exists_nonarchimedean_approximation.2 ∧
          Ideal.absNorm exists_nonarchimedean_approximation.1.asIdeal ^ exists_nonarchimedean_approximation.2 = Ideal.absNorm v.asIdeal ^ j),
        (1 : ℂ) / exists_nonarchimedean_approximation.2 := by
  haveI : v.asIdeal.IsMaximal := v.isMaximal
  have h_loc_19514 := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn v.asIdeal (𝓞 E) Gal(E/F)
  rw [IsGalois.card_aut_eq_finrank] at h_loc_19514
  have has_matrix_derivative_at_ratio : Module.finrank F E ≠ 0 := Module.finrank_pos.ne'
  have h_loc_12950 := ExtendedRiemannHypothesis_1.FiniteModularConfigurations.PrimeIdealExtension.ideal_galois_pairs_at_prime (L := E) v j
  have hnum : ∑ᶠ x ∈ ideal_galois_pairs (L := E) v j,
      (if x.2 = 1 then (Module.finrank F E : ℂ) else 0) =
      (({x ∈ ideal_galois_pairs (L := E) v j | x.2 = 1}.ncard : ℕ) : ℂ) * Module.finrank F E := by
    rw [finsum_mem_eq_finite_toFinset_sum _ h_loc_12950, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_const, nsmul_eq_mul]
    congr 2
    rw [← Set.ncard_coe_finset]
    congr 1
    ext x
    simp
  unfold frobenius_power_value
  rw [hnum, ideal_galois_pairs_fiber, ideal_galois_pairs_formula, exists_prime_norm_power v j hj, ← h_loc_19514]
  split_ifs with h_loc_7991
  · obtain ⟨t, rfl⟩ := h_loc_7991
    have hg0 : (v.asIdeal.primesOver (𝓞 E)).ncard ≠ 0 := fun h => has_matrix_derivative_at_ratio (by rw [← h_loc_19514, h, zero_mul])
    have he0 : v.asIdeal.ramificationIdxIn (𝓞 E) ≠ 0 := fun h =>
      has_matrix_derivative_at_ratio (by rw [← h_loc_19514, h, zero_mul, mul_zero])
    have eq_zero_of_rat_mul_integral : v.asIdeal.inertiaDegIn (𝓞 E) ≠ 0 := fun h =>
      has_matrix_derivative_at_ratio (by rw [← h_loc_19514, h, mul_zero, mul_zero])
    have exc_101 : t ≠ 0 := by
      rintro rfl
      simp at hj
    rw [Nat.mul_div_cancel_left t (Nat.pos_of_ne_zero eq_zero_of_rat_mul_integral)]
    push_cast
    field_simp
  · simp

end ExtendedRiemannHypothesis_1.ideal_growth_bound.DedekindIdeal_1
