module
public import P.TopDifferentialForm_M06618

@[expose] public section

noncomputable section
namespace w_arith.FinitePolynomialEstimates
open NumberField IsDedekindDomain

namespace number_field_polynomial_degree_condition_1

theorem mem_map_ring_of_integers_equiv (I : Ideal (𝓞 ℚ)) (x : 𝓞 ℚ) :
    Rat.ringOfIntegersEquiv x ∈ I.map Rat.ringOfIntegersEquiv ↔ x ∈ I := by
  constructor
  · intro h
    obtain ⟨y, hy, hyx⟩ :=
      (Ideal.mem_map_iff_of_surjective _ Rat.ringOfIntegersEquiv.surjective).1 h
    exact Rat.ringOfIntegersEquiv.injective hyx ▸ hy
  · exact Ideal.mem_map_of_mem _

theorem span_abs_norm_eq_map_1 (I : Ideal (𝓞 ℚ)) :
    Ideal.span {((Ideal.absNorm I : ℕ) : ℤ)} = I.map Rat.ringOfIntegersEquiv := by
  have h : Ideal.absNorm I = Ideal.absNorm (I.map Rat.ringOfIntegersEquiv) := by
    rw [Ideal.absNorm_apply, Ideal.absNorm_apply, Submodule.cardQuot_apply, Submodule.cardQuot_apply]
    exact Nat.card_congr (Ideal.quotientEquiv I _ Rat.ringOfIntegersEquiv rfl).toEquiv
  rw [h]
  exact Int.ideal_span_absNorm_eq_self _

theorem int_cast_mem_iff_dvd (I : Ideal (𝓞 ℚ)) (n : ℤ) :
    (n : 𝓞 ℚ) ∈ I ↔ ((Ideal.absNorm I : ℕ) : ℤ) ∣ n := by
  rw [← Ideal.mem_span_singleton, span_abs_norm_eq_map_1, ← mem_map_ring_of_integers_equiv, map_intCast, Int.cast_id]

theorem abs_norm_prime_rational (v : HeightOneSpectrum (𝓞 ℚ)) : (Ideal.absNorm v.asIdeal).Prime := by
  have := v.isPrime
  have blo_104 : (v.asIdeal.map Rat.ringOfIntegersEquiv).IsPrime :=
    Ideal.map_isPrime_of_equiv Rat.ringOfIntegersEquiv
  rw [← span_abs_norm_eq_map_1] at blo_104
  have h0 : ((Ideal.absNorm v.asIdeal : ℕ) : ℤ) ≠ 0 := by
    rw [Nat.cast_ne_zero, Ne, Ideal.absNorm_eq_zero_iff]
    exact v.ne_bot
  exact Nat.prime_iff_prime_int.2 ((Ideal.span_singleton_prime h0).1 blo_104)

theorem rational_prime_norm_injective :
    Function.Injective fun v : HeightOneSpectrum (𝓞 ℚ) => Ideal.absNorm v.asIdeal := by
  intro v w h
  have h' : v.asIdeal.map Rat.ringOfIntegersEquiv = w.asIdeal.map Rat.ringOfIntegersEquiv := by
    rw [← span_abs_norm_eq_map_1, ← span_abs_norm_eq_map_1]
    exact congrArg (fun n : ℕ => Ideal.span {(n : ℤ)}) h
  apply HeightOneSpectrum.ext
  ext x
  rw [← mem_map_ring_of_integers_equiv, h', mem_map_ring_of_integers_equiv]

theorem max_int_valuation_eq_one_of_coprime (v : HeightOneSpectrum (𝓞 ℚ)) {a b : ℤ} (hab : IsCoprime a b) :
    max (v.intValuation (a : 𝓞 ℚ)) (v.intValuation (b : 𝓞 ℚ)) = 1 := by
  have hc : IsCoprime (a : 𝓞 ℚ) (b : 𝓞 ℚ) := hab.intCast
  refine le_antisymm (max_le (v.intValuation_le_one _) (v.intValuation_le_one _)) ?_
  by_cases ha : (a : 𝓞 ℚ) ∈ v.asIdeal
  · have hb : (b : 𝓞 ℚ) ∉ v.asIdeal := fun hb =>
      v.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 (by
        obtain ⟨u, w, huw⟩ := hc
        rw [← huw]
        exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ ha) (Ideal.mul_mem_left _ _ hb)))
    exact le_max_of_le_right (HeightOneSpectrum.intValuation_eq_one_iff.2 hb).ge
  · exact le_max_of_le_left (HeightOneSpectrum.intValuation_eq_one_iff.2 ha).ge

theorem valuation_drop_iff_abs_norm_dvd (v : HeightOneSpectrum (𝓞 ℚ)) (q : ℕ) {a b c : ℤ} (hab : IsCoprime a b) :
    v.intValuation (c : 𝓞 ℚ) < max (v.intValuation (a : 𝓞 ℚ)) (v.intValuation (b : 𝓞 ℚ)) ^ q ↔
      ((Ideal.absNorm v.asIdeal : ℕ) : ℤ) ∣ c := by
  rw [max_int_valuation_eq_one_of_coprime v hab, one_pow, HeightOneSpectrum.intValuation_lt_one_iff_mem,
    int_cast_mem_iff_dvd]

end number_field_polynomial_degree_condition_1

open number_field_polynomial_degree_condition_1 in
theorem polynomial_degree_spec : number_field_polynomial_degree_condition_1 := by
  intro q G a b c hab hc hG
  unfold w_arith.ridout_form_condition.binary_eval_weight
  rw [hG, Module.finrank_self, Nat.cast_one, div_one]
  simp_rw [valuation_drop_iff_abs_norm_dvd _ q hab]
  set S : Set (HeightOneSpectrum (𝓞 ℚ)) := {v | ((Ideal.absNorm v.asIdeal : ℕ) : ℤ) ∣ c}
  have hmaps : ∀ v ∈ S, Ideal.absNorm v.asIdeal ∈ c.natAbs.primeFactors := fun v wed_100 =>
    Nat.mem_primeFactors.2 ⟨abs_norm_prime_rational v, Int.natCast_dvd.1 wed_100, Int.natAbs_ne_zero.2 hc⟩
  have hinj : Set.InjOn (fun v : HeightOneSpectrum (𝓞 ℚ) => Ideal.absNorm v.asIdeal) S :=
    rational_prime_norm_injective.injOn
  have hfin : S.Finite := Set.Finite.of_finite_image
    ((c.natAbs.primeFactors.finite_toSet).subset (Set.image_subset_iff.2 hmaps)) hinj
  show ∑ᶠ v ∈ S, Real.log (Ideal.absNorm v.asIdeal) ≤ _
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
  calc ∑ v ∈ hfin.toFinset, Real.log (Ideal.absNorm v.asIdeal)
      = ∑ p ∈ hfin.toFinset.image (fun v => Ideal.absNorm v.asIdeal), Real.log p :=
        (Finset.sum_image (f := fun p : ℕ => Real.log p) fun v wed_100 w hw h => hinj (hfin.mem_toFinset.1 wed_100) (hfin.mem_toFinset.1 hw) h).symm
    _ ≤ ∑ p ∈ c.natAbs.primeFactors, Real.log p := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun p _ _ => Real.log_natCast_nonneg p
        intro p hp
        obtain ⟨v, wed_100, rfl⟩ := Finset.mem_image.1 hp
        exact hmaps v (hfin.mem_toFinset.1 wed_100)
    _ = Real.log (AbcStatement_1.naturalRadical_1 c.natAbs) := by
        rw [AbcStatement_1.naturalRadical_1, Nat.cast_prod, Real.log_prod]
        intro p hp
        exact Nat.cast_ne_zero.2 (Nat.prime_of_mem_primeFactors hp).ne_zero

end w_arith.FinitePolynomialEstimates
