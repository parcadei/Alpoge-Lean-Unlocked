module

public import P.GaloisSeries_M82919
public import P.TwoLeAbsNormMaximalIdeal_M75049
public import P.IdealGaloisPairsFormula_M21485
public import P.ExistsResidueDegreeOfFrobenius_M24656

@[expose] public section

namespace ExtendedRiemannHypothesis_1.FiniteModularConfigurations

open NumberField IsDedekindDomain PrimeIdealExtension

variable {M : Type} [Field M] [NumberField M] [IsGalois ℚ M]

theorem frobenius_prime_power_formula {K : Type} [Field K] [NumberField K] [Algebra K M] [IsGalois K M]
    (φ : Gal(M/K) → ℂ) (p : HeightOneSpectrum (𝓞 ℚ)) (n : ℕ) (hn : 1 ≤ n) :
    frobenius_power_value (K := ℚ) (induced_function_condition (distinguished_galois_subgroup K M) (subgroup_character_sum φ)) p n / n =
      ∑ᶠ (vj : HeightOneSpectrum (𝓞 K) × ℕ)
        (_ : vj.1.asIdeal.comap (algebraMap (𝓞 ℚ) (𝓞 K)) = p.asIdeal ∧ 1 ≤ vj.2 ∧
          Ideal.absNorm vj.1.asIdeal ^ vj.2 = Ideal.absNorm p.asIdeal ^ n),
        frobenius_power_value φ vj.1 vj.2 / vj.2 := by
  classical
  set X := ideal_galois_pairs (K := ℚ) (L := M) p n with h_loc_21112
  have h_loc_16121 : X.Finite := ideal_galois_pairs_at_prime p n
  set H := distinguished_galois_subgroup K M
  let g : Gal(M/ℚ) → ℂ := fun σ => if h : σ ∈ H then subgroup_character_sum φ ⟨σ, h⟩ else 0
  set S := {vj : HeightOneSpectrum (𝓞 K) × ℕ |
    vj.1.asIdeal.comap (algebraMap (𝓞 ℚ) (𝓞 K)) = p.asIdeal ∧ 1 ≤ vj.2 ∧
      Ideal.absNorm vj.1.asIdeal ^ vj.2 = Ideal.absNorm p.asIdeal ^ n} with h_loc_17124
  have h_finite_53 : S.Finite := by
    refine ((finite_primes_above_1 K p).prod (Set.finite_Iic (Ideal.absNorm p.asIdeal ^ n))).subset ?_
    rintro ⟨v, j⟩ ⟨wed_100, -, hN⟩
    refine ⟨wed_100, ?_⟩
    change j ≤ Ideal.absNorm p.asIdeal ^ n
    rw [← hN]
    exact (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left (two_le_abs_norm_maximal_ideal v) j)
  have hA : ∑ᶠ x ∈ X, induced_function_condition H (subgroup_character_sum φ) x.2 =
      (Nat.card H : ℂ)⁻¹ * (Fintype.card Gal(M/ℚ)) * ∑ᶠ x ∈ X, g x.2 := by
    rw [finsum_mem_eq_finite_toFinset_sum _ h_loc_16121, finsum_mem_eq_finite_toFinset_sum _ h_loc_16121]
    have key : ∀ τ : Gal(M/ℚ), ∑ x ∈ h_loc_16121.toFinset, g (τ⁻¹ * x.2 * τ) =
        ∑ x ∈ h_loc_16121.toFinset, g x.2 := by
      intro τ
      refine Finset.sum_nbij'
        (fun x => (x.1.comap (MulSemiringAction.toRingHom Gal(M/ℚ) (𝓞 M) τ), τ⁻¹ * x.2 * τ))
        (fun x => (x.1.comap (MulSemiringAction.toRingHom Gal(M/ℚ) (𝓞 M) τ⁻¹), τ * x.2 * τ⁻¹))
        ?_ ?_ ?_ ?_ ?_
      · intro x hx
        rw [Set.Finite.mem_toFinset] at hx ⊢
        simpa using ideal_galois_pair_property hx τ⁻¹
      · intro x hx
        rw [Set.Finite.mem_toFinset] at hx ⊢
        exact ideal_galois_pair_property hx τ
      · intro x _
        refine Prod.ext ?_ ?_
        · ext y
          simp [Ideal.mem_comap]
        · simp [mul_assoc]
      · intro x _
        refine Prod.ext ?_ ?_
        · ext y
          simp [Ideal.mem_comap]
        · simp [mul_assoc]
      · intro x _
        rfl
    calc ∑ x ∈ h_loc_16121.toFinset, induced_function_condition H (subgroup_character_sum φ) x.2
        = ∑ x ∈ h_loc_16121.toFinset, (Nat.card H : ℂ)⁻¹ * ∑ τ : Gal(M/ℚ), g (τ⁻¹ * x.2 * τ) := rfl
      _ = (Nat.card H : ℂ)⁻¹ * ∑ τ : Gal(M/ℚ), ∑ x ∈ h_loc_16121.toFinset, g (τ⁻¹ * x.2 * τ) := by
        rw [← Finset.mul_sum, Finset.sum_comm]
      _ = (Nat.card H : ℂ)⁻¹ * ∑ h_arg_5252 : Gal(M/ℚ), ∑ x ∈ h_loc_16121.toFinset, g x.2 := by
        simp_rw [key]
      _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring
  have hC : ∀ vj ∈ S, ((ideal_galois_pairs (L := M) vj.1 vj.2).ncard : ℂ)⁻¹ * (vj.2 : ℂ)⁻¹ =
      (Nat.card H : ℂ)⁻¹ * (Fintype.card Gal(M/ℚ)) * (X.ncard : ℂ)⁻¹ * (n : ℂ)⁻¹ := by
    rintro ⟨v, j⟩ ⟨wed_100, hj, hN⟩
    dsimp only at wed_100 hj hN ⊢
    haveI := v.isPrime
    obtain ⟨Q, -, hQ, h_loc_6778⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (S := 𝓞 M) v.asIdeal ⊥
      (Ideal.comap_bot_le_of_injective _ (RingOfIntegers.algebraMap.injective (K := K) (L := M)))
    have h_loc_18077 : Q.comap (algebraMap (𝓞 K) (𝓞 M)) = v.asIdeal := h_loc_6778
    have hQp : Q.comap (algebraMap (𝓞 ℚ) (𝓞 M)) = p.asIdeal := by
      rw [← integers_algebra_map_comp (K := K) (M := M), ← Ideal.comap_comap, h_loc_18077, wed_100]
    have h1 := residue_card_pow_finrank (K := K) (L := M) v j Q hQ h_loc_18077
    have h2 := residue_card_pow_finrank (K := ℚ) (L := M) p n Q hQ hQp
    rw [card_quotient_eq_abs_norm] at h1 h2
    rw [← h_loc_21112] at h2
    set a := Ideal.absNorm p.asIdeal
    set b := Ideal.absNorm v.asIdeal
    set c := Nat.card (𝓞 M ⧸ Q)
    set A := (ideal_galois_pairs (L := M) v j).ncard
    set x := X.ncard
    set transform_generated_degree := Module.finrank K M
    set d := Module.finrank ℚ M
    have ha : 2 ≤ a := two_le_abs_norm_maximal_ideal p
    have hd : 0 < d := Module.finrank_pos
    have hx : x ≠ 0 := by
      intro h0
      rw [h0, pow_zero] at h2
      have : 2 ^ d ≤ a ^ d := Nat.pow_le_pow_left ha d
      have : 2 ≤ 2 ^ d := by
        calc 2 = 2 ^ 1 := rfl
          _ ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hd
      omega
    have key : n * x * transform_generated_degree = d * A * j := by
      apply Nat.pow_right_injective ha
      dsimp only
      calc a ^ (n * x * transform_generated_degree) = (a ^ n) ^ (x * transform_generated_degree) := by rw [← pow_mul, mul_assoc]
        _ = (b ^ transform_generated_degree) ^ (j * x) := by rw [← hN, ← pow_mul,    ← pow_mul]; ring_nf
        _ = (c ^ x) ^ (A * j) := by rw [h1, ← pow_mul, ←          pow_mul]; ring_nf
        _ = a ^ (d * A * j) := by rw [← h2, ← pow_mul, mul_assoc]
    have h_loc_1026 : 0 < transform_generated_degree := Module.finrank_pos
    have h_ne_zero_861 : A ≠ 0 := by
      intro h0; rw [h0] at key; simp at key; omega
    have hj0 : j ≠ 0 := by omega
    rw [card_galois_subgroup_eq_finrank, Fintype.card_eq_nat_card, IsGalois.card_aut_eq_finrank]
    have h_loc_7217 : (n : ℂ) * x * transform_generated_degree = d * A * j := by exact_mod_cast key
    have h1 : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    have h2 : (x : ℂ) ≠ 0 := by exact_mod_cast hx
    have h3 : (transform_generated_degree : ℂ) ≠ 0 := by exact_mod_cast h_loc_1026.ne'
    have h4 : (A : ℂ) ≠ 0 := by exact_mod_cast h_ne_zero_861
    have h5 : (j : ℂ) ≠ 0 := by exact_mod_cast hj0
    rw [← mul_inv, eq_comm, mul_inv_eq_iff_eq_mul₀ h1, mul_inv_eq_iff_eq_mul₀ h2, inv_mul_eq_iff_eq_mul₀ h3]
    rw [eq_comm, ← sub_eq_zero]
    have abv_100 : (A : ℂ) * j ≠ 0 := mul_ne_zero h4 h5
    field_simp
    linear_combination h_loc_7217
  have hD : ∑ᶠ x ∈ X, g x.2 = ∑ᶠ vj ∈ S, ∑ᶠ y ∈ ideal_galois_pairs (L := M) vj.1 vj.2, φ y.2 := by
    have h_finite_2 : ∀ vj : HeightOneSpectrum (𝓞 K) × ℕ,
        (ideal_galois_pairs (L := M) vj.1 vj.2).Finite := fun vj => ideal_galois_pairs_at_prime _ _
    rw [finsum_mem_eq_finite_toFinset_sum _ h_loc_16121, finsum_mem_eq_finite_toFinset_sum _ h_finite_53]
    rw [Finset.sum_congr rfl fun vj _ => finsum_mem_eq_finite_toFinset_sum _ (h_finite_2 vj)]
    rw [Finset.sum_sigma', ← Finset.sum_filter_of_ne (p := fun x => x.2 ∈ H)
      (fun x _ hx => by by_contra h; exact hx (dif_neg h))]
    symm
    refine Finset.sum_bij (fun z _ => (z.2.1, restrict_scalars_galois z.2.2)) ?_ ?_ ?_ ?_
    · rintro ⟨⟨v, j⟩, ⟨Q, h⟩⟩ hz
      rw [Finset.mem_sigma, Set.Finite.mem_toFinset, Set.Finite.mem_toFinset] at hz
      obtain ⟨⟨wed_100, -, hN⟩, hQ, h_loc_18077, hf⟩ := hz
      rw [Finset.mem_filter, Set.Finite.mem_toFinset]
      refine ⟨⟨hQ, ?_, fun y => ?_⟩, restrict_mem_galois_subgroup h⟩
      · change Q.comap (algebraMap (𝓞 ℚ) (𝓞 M)) = p.asIdeal
        rw [← integers_algebra_map_comp (K := K) (M := M), ← Ideal.comap_comap, h_loc_18077, wed_100]
      · rw [galois_lift_smul, card_quotient_eq_abs_norm, ← hN, ← card_quotient_eq_abs_norm]
        exact hf y
    · rintro ⟨⟨v, j⟩, ⟨Q, h⟩⟩ hz ⟨⟨v', j'⟩, ⟨Q', h'⟩⟩ hz' he
      rw [Finset.mem_sigma, Set.Finite.mem_toFinset, Set.Finite.mem_toFinset] at hz hz'
      obtain ⟨⟨-, -, hN⟩, -, h_loc_18077, -⟩ := hz
      obtain ⟨⟨-, -, hN'⟩, -, h_loc_6778, -⟩ := hz'
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, he⟩ := he
      have hh : h = h' := AlgEquiv.ext fun y => congrArg (fun σ : Gal(M/ℚ) => σ y) he
      have h_loc_23247 : v = v' := HeightOneSpectrum.ext (h_loc_18077.symm.trans h_loc_6778)
      subst hh h_loc_23247
      have h_loc_15441 : j = j' := Nat.pow_right_injective (two_le_abs_norm_maximal_ideal v) (hN.trans hN'.symm)
      subst h_loc_15441
      rfl
    · rintro ⟨Q, σ⟩ hx
      rw [Finset.mem_filter, Set.Finite.mem_toFinset] at hx
      obtain ⟨⟨hQ, hQp, hf⟩, hσ⟩ := hx
      have eva_108 : Q.comap (algebraMap (𝓞 K) (𝓞 M)) ≠ ⊥ := by
        intro hbot
        apply p.ne_bot
        change Q.comap (algebraMap (𝓞 ℚ) (𝓞 M)) = p.asIdeal at hQp
        rw [← hQp, ← integers_algebra_map_comp (K := K) (M := M), ← Ideal.comap_comap, hbot]
        exact Ideal.comap_bot_of_injective _ (RingOfIntegers.algebraMap.injective ℚ K)
      let v : HeightOneSpectrum (𝓞 K) := ⟨Q.comap (algebraMap (𝓞 K) (𝓞 M)), Ideal.IsPrime.comap _, eva_108⟩
      have hvp : v.asIdeal.comap (algebraMap (𝓞 ℚ) (𝓞 K)) = p.asIdeal := by
        change (Q.comap _).comap _ = _
        rw [Ideal.comap_comap, integers_algebra_map_comp (K := K) (M := M)]
        exact hQp
      have hfix : ∀ z : 𝓞 K, z ^ (Nat.card (𝓞 ℚ ⧸ p.asIdeal) ^ n) - z ∈ v.asIdeal := by
        intro z
        change algebraMap (𝓞 K) (𝓞 M) _ ∈ Q
        have h1 := hf (algebraMap (𝓞 K) (𝓞 M) z)
        have h2 : σ • algebraMap (𝓞 K) (𝓞 M) z = algebraMap (𝓞 K) (𝓞 M) z :=
          RingOfIntegers.ext (hσ (z : K))
        rw [h2] at h1
        rw [map_sub, map_pow, ← neg_sub]
        exact Q.neg_mem_iff.mpr h1
      obtain ⟨j, hj⟩ := exists_residue_degree_of_frobenius v p hvp n hfix
      have hj1 : 1 ≤ j := by
        rcases Nat.eq_zero_or_pos j with h0 | h0
        · subst h0
          rw [pow_zero, card_quotient_eq_abs_norm] at hj
          have h2 : 2 ≤ Ideal.absNorm p.asIdeal ^ n :=
            (two_le_abs_norm_maximal_ideal p).trans (Nat.le_self_pow (by omega) _)
          omega
        · exact h0
      refine ⟨⟨(v, j), (Q, distinguished_automorphism ⟨σ, hσ⟩)⟩, ?_, ?_⟩
      · rw [Finset.mem_sigma, Set.Finite.mem_toFinset, Set.Finite.mem_toFinset]
        refine ⟨⟨hvp, hj1, ?_⟩, hQ, rfl, fun y => ?_⟩
        · rw [← card_quotient_eq_abs_norm, ← card_quotient_eq_abs_norm]
          exact hj
        · rw [subgroup_restrict_smul, hj]
          exact hf y
      · exact Prod.ext rfl (galois_subgroup_roundtrip ⟨σ, hσ⟩)
    · rintro ⟨⟨v, j⟩, ⟨Q, h⟩⟩ -
      change φ h = (if h' : restrict_scalars_galois h ∈ H then subgroup_character_sum φ ⟨restrict_scalars_galois h, h'⟩ else 0)
      rw [dif_pos (restrict_mem_galois_subgroup h)]
      exact (congrArg φ (galois_lift_restrict h)).symm
  change frobenius_power_value (K := ℚ) (induced_function_condition H (subgroup_character_sum φ)) p n / n = ∑ᶠ vj ∈ S, frobenius_power_value φ vj.1 vj.2 / vj.2
  have hR : ∑ᶠ vj ∈ S, frobenius_power_value φ vj.1 vj.2 / vj.2 = ∑ᶠ vj ∈ S,
      (Nat.card H : ℂ)⁻¹ * (Fintype.card Gal(M/ℚ)) * (X.ncard : ℂ)⁻¹ * (n : ℂ)⁻¹ *
        ∑ᶠ y ∈ ideal_galois_pairs (L := M) vj.1 vj.2, φ y.2 := by
    refine finsum_mem_congr rfl fun vj h_loc_9170 => ?_
    rw [← hC vj h_loc_9170, frobenius_power_value]
    ring
  rw [hR, ← mul_finsum_mem, ← hD, frobenius_power_value, hA]
  ring

end ExtendedRiemannHypothesis_1.FiniteModularConfigurations
