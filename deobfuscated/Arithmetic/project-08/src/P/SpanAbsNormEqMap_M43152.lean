module
public import P.IndexedCoordinatePolynomialNeZero_M14306

@[expose] public section

namespace w_arith.V.PolynomialFieldExtensions

open NumberField IsDedekindDomain MvPolynomial AbcStatement_1

noncomputable def rational_integers_equiv_int : 𝓞 ℚ ≃+* ℤ := Rat.ringOfIntegersEquiv

theorem mem_map_rat_int_iff (I : Ideal (𝓞 ℚ)) (x : 𝓞 ℚ) :
    rational_integers_equiv_int x ∈ I.map rational_integers_equiv_int ↔ x ∈ I := by
  constructor
  · intro h
    obtain ⟨y, hy, hyx⟩ :=
      (Ideal.mem_map_iff_of_surjective rational_integers_equiv_int rational_integers_equiv_int.surjective).1 h
    exact rational_integers_equiv_int.injective hyx ▸ hy
  · exact Ideal.mem_map_of_mem rational_integers_equiv_int

theorem abs_norm_map_rat_integers (I : Ideal (𝓞 ℚ)) :
    Ideal.absNorm I = Ideal.absNorm (I.map rational_integers_equiv_int) := by
  rw [Ideal.absNorm_apply, Ideal.absNorm_apply, Submodule.cardQuot_apply, Submodule.cardQuot_apply]
  exact Nat.card_congr (Ideal.quotientEquiv I (I.map rational_integers_equiv_int) rational_integers_equiv_int rfl).toEquiv

theorem span_abs_norm_eq_map_2 (I : Ideal (𝓞 ℚ)) :
    Ideal.span {((Ideal.absNorm I : ℕ) : ℤ)} = I.map rational_integers_equiv_int := by
  rw [abs_norm_map_rat_integers]
  exact Int.ideal_span_absNorm_eq_self _

theorem int_cast_mem_iff_abs_norm_dvd_1 (I : Ideal (𝓞 ℚ)) (n : ℤ) :
    (n : 𝓞 ℚ) ∈ I ↔ ((Ideal.absNorm I : ℕ) : ℤ) ∣ n := by
  rw [← Ideal.mem_span_singleton, span_abs_norm_eq_map_2, ← mem_map_rat_int_iff, map_intCast, Int.cast_id]

theorem abs_norm_height_one_prime (v : HeightOneSpectrum (𝓞 ℚ)) : (Ideal.absNorm v.asIdeal).Prime := by
  haveI := v.isPrime
  have blo_104 : (v.asIdeal.map rational_integers_equiv_int).IsPrime := Ideal.map_isPrime_of_equiv rational_integers_equiv_int
  rw [← span_abs_norm_eq_map_2] at blo_104
  have h0 : ((Ideal.absNorm v.asIdeal : ℕ) : ℤ) ≠ 0 := by
    rw [Nat.cast_ne_zero, Ne, Ideal.absNorm_eq_zero_iff]
    exact v.ne_bot
  exact Nat.prime_iff_prime_int.2 ((Ideal.span_singleton_prime h0).1 blo_104)

theorem valuation_ne_one_iff_abs_norm_dvd (v : HeightOneSpectrum (𝓞 ℚ)) (n : ℤ) :
    v.valuation ℚ (n : ℚ) ≠ 1 ↔ ((Ideal.absNorm v.asIdeal : ℕ) : ℤ) ∣ n := by
  have h2 : v.valuation ℚ (n : ℚ) = v.intValuation (n : 𝓞 ℚ) := by
    have := HeightOneSpectrum.valuation_of_algebraMap (K := ℚ) v (n : 𝓞 ℚ)
    simpa using this
  rw [h2, ← int_cast_mem_iff_abs_norm_dvd_1, ← HeightOneSpectrum.intValuation_lt_one_iff_mem]
  exact ⟨fun h => lt_of_le_of_ne (HeightOneSpectrum.intValuation_le_one v _) h, ne_of_lt⟩

theorem abs_norm_injective_rat_places : Function.Injective fun v : HeightOneSpectrum (𝓞 ℚ) => Ideal.absNorm v.asIdeal := by
  intro v w h
  have h1 : Ideal.absNorm v.asIdeal = Ideal.absNorm w.asIdeal := h
  have h' : v.asIdeal.map rational_integers_equiv_int = w.asIdeal.map rational_integers_equiv_int := by
    rw [← span_abs_norm_eq_map_2, ← span_abs_norm_eq_map_2, h1]
  apply HeightOneSpectrum.ext
  ext x
  rw [← mem_map_rat_int_iff, h', mem_map_rat_int_iff]

variable {k : ℕ}

theorem valuation_aeval_lt_ratio_pow (a : Fin (k + 2) → ℤ) (ha : ∀ i, a i ≠ 0) (v : HeightOneSpectrum (𝓞 ℚ))
    (wed_100 : ∀ j : Fin 1, ∃ b : Fin (k + 2), v.valuation ℚ (aeval (fun i => (a i : ℚ) / a 0) (prod_coordinate_variables k)) <
      v.valuation ℚ ((a b : ℚ) / a 0) ^ (k + 2)) :
    Ideal.absNorm v.asIdeal ∈ (∏ j, a j).natAbs.primeFactors := by
  have height_bound_prod : ∏ j, a j ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => ha j
  have hdvd : ((Ideal.absNorm v.asIdeal : ℕ) : ℤ) ∣ ∏ j, a j := by
    by_contra hnd
    have bounded_field_representation_one : ∀ i, v.valuation ℚ (a i : ℚ) = 1 := by
      intro i
      by_contra hi
      exact hnd (((valuation_ne_one_iff_abs_norm_dvd v (a i)).1 hi).trans (Finset.dvd_prod_of_mem a (Finset.mem_univ i)))
    obtain ⟨b, hb⟩ := wed_100 0
    simp only [prod_coordinate_variables, map_prod, aeval_X, map_div₀, bounded_field_representation_one, div_one, Finset.prod_const_one, one_pow] at hb
    exact lt_irrefl _ hb
  rw [Nat.mem_primeFactors]
  exact ⟨abs_norm_height_one_prime v, Int.natCast_dvd.1 hdvd, Int.natAbs_ne_zero.2 height_bound_prod⟩

theorem projective_height_integer_tuple (a : Fin (k + 2) → ℤ) (ha : ∀ i, a i ≠ 0) :
    (coefficient_field_pair k).projective_height_1 (F := ℚ) (fun i : Fin (k + 2) => (a i : ℚ) / a 0) ≤
      Real.log (naturalRadical_1 (∏ j, a j).natAbs) := by
  unfold Pair.projective_height_1
  rw [Module.finrank_self, Nat.cast_one, div_one]
  set S : Set (HeightOneSpectrum (𝓞 ℚ)) := {v | ∀ j : Fin 1, ∃ b : Fin (k + 2),
    v.valuation ℚ (aeval (fun i => (a i : ℚ) / a 0) (prod_coordinate_variables k)) <
      v.valuation ℚ ((a b : ℚ) / a 0) ^ (k + 2)} with hS
  change ∑ᶠ v ∈ S, Real.log ((Ideal.absNorm v.asIdeal : ℕ) : ℝ) ≤ _
  have hsub : (fun v : HeightOneSpectrum (𝓞 ℚ) => Ideal.absNorm v.asIdeal) '' S ⊆
      (((∏ j, a j).natAbs.primeFactors : Finset ℕ) : Set ℕ) := by
    rintro _ ⟨v, wed_100, rfl⟩
    exact valuation_aeval_lt_ratio_pow a ha v wed_100
  have hinj : Set.InjOn (fun v : HeightOneSpectrum (𝓞 ℚ) => Ideal.absNorm v.asIdeal) S :=
    abs_norm_injective_rat_places.injOn
  have hfin : ((fun v : HeightOneSpectrum (𝓞 ℚ) => Ideal.absNorm v.asIdeal) '' S).Finite :=
    (Finset.finite_toSet _).subset hsub
  calc ∑ᶠ v ∈ S, Real.log ((Ideal.absNorm v.asIdeal : ℕ) : ℝ)
      = ∑ᶠ p ∈ (fun v : HeightOneSpectrum (𝓞 ℚ) => Ideal.absNorm v.asIdeal) '' S, Real.log (p : ℝ) :=
        (finsum_mem_image (f := fun p : ℕ => Real.log (p : ℝ)) hinj).symm
    _ = ∑ p ∈ hfin.toFinset, Real.log (p : ℝ) := finsum_mem_eq_finite_toFinset_sum _ hfin
    _ ≤ ∑ p ∈ (∏ j, a j).natAbs.primeFactors, Real.log (p : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (hfin.toFinset_subset.mpr hsub)
          (fun p _ _ => Real.log_natCast_nonneg p)
    _ = Real.log (naturalRadical_1 (∏ j, a j).natAbs : ℝ) := by
        rw [naturalRadical_1, Nat.cast_prod, Real.log_prod]
        intro p hp
        exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero

end w_arith.V.PolynomialFieldExtensions
