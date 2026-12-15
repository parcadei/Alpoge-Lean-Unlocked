module
public import P.ShortWeierstrassForm_M43139

@[expose] public section

namespace Corollaries_1

open IsDedekindDomain NumberField WeierstrassCurve Module

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]

omit [NumberField L] in
theorem exists_prime_above_2 (v : HeightOneSpectrum (𝓞 F)) :
    ∃ P : HeightOneSpectrum (𝓞 L), P.asIdeal.comap (algebraMap (𝓞 F) (𝓞 L)) = v.asIdeal := by
  obtain ⟨Q, hQ, h_loc_18077⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) v.asIdeal
  exact ⟨⟨Q, hQ.isPrime, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q⟩, h_loc_18077.over.symm⟩

omit [NumberField F] in
private theorem inertia_sub_valuation_lt_one (P : HeightOneSpectrum (𝓞 L))
    {σ : L ≃ₐ[F] L} (hσ : σ ∈ P.asIdeal.inertia (L ≃ₐ[F] L)) {y : L}
    (hy : P.valuation L y ≤ 1) : P.valuation L (σ y - y) < 1 := by
  have hint : ∀ x : 𝓞 L, P.valuation L (σ (x : L) - x) < 1 := by
    intro x
    have h := (P.valuation_lt_one_iff_mem (K := L) (σ • x - x)).2 (Ideal.mem_inertia.1 hσ x)
    exact h
  obtain ⟨n, d, hnd⟩ := P.exists_primeCompl_mul_eq_of_integer y hy
  have hd : P.valuation L ((d : 𝓞 L) : L) = 1 :=
    (P.valuation_eq_one_iff_notMem (K := L)).2 d.prop
  have h_loc_6959 : P.valuation L (σ ((d : 𝓞 L) : L)) = 1 := by
    have h : σ ((d : 𝓞 L) : L) = ((d : 𝓞 L) : L) + (σ ((d : 𝓞 L) : L) - (d : 𝓞 L)) := by ring
    rw [h, Valuation.map_add_eq_of_lt_left _ (by rw [hd]; exact hint _), hd]
  have h_loc_8075 : σ y * σ ((d : 𝓞 L) : L) = σ ((n : 𝓞 L) : L) := by
    rw [← map_mul]
    exact congrArg σ hnd
  have key : (σ y - y) * σ ((d : 𝓞 L) : L) =
      (σ ((n : 𝓞 L) : L) - (n : 𝓞 L)) - y * (σ ((d : 𝓞 L) : L) - (d : 𝓞 L)) := by
    linear_combination h_loc_8075 - hnd
  have hlt : P.valuation L ((σ y - y) * σ ((d : 𝓞 L) : L)) < 1 := by
    rw [key]
    refine Valuation.map_sub_lt _ (hint n) ?_
    rw [map_mul]
    calc P.valuation L y * P.valuation L (σ ((d : 𝓞 L) : L) - (d : 𝓞 L))
        ≤ 1 * P.valuation L (σ ((d : 𝓞 L) : L) - (d : 𝓞 L)) := by gcongr
      _ < 1 := by rw [one_mul]; exact hint d
  rwa [map_mul, h_loc_6959, mul_one] at hlt

omit [NumberField F] in
private theorem inertia_group_eq_ideal_inertia (P : HeightOneSpectrum (𝓞 L)) :
    prime_stabilizer_1 F P = P.asIdeal.inertia (L ≃ₐ[F] L) := by
  ext σ
  refine ⟨fun hσ => Ideal.mem_inertia.2 fun x => ?_, fun hσ y hy =>
    ⟨inertia_sub_valuation_lt_one P hσ hy,
      inertia_sub_valuation_lt_one P (inv_mem hσ) hy⟩⟩
  rw [← P.valuation_lt_one_iff_mem (K := L)]
  exact (hσ (x : L) (P.valuation_le_one (K := L) x)).1

theorem finite_place_order_eq_inertia_card_mul [IsGalois F L] (v : HeightOneSpectrum (𝓞 F))
    (P : HeightOneSpectrum (𝓞 L))
    (h_mem_1051 : P.asIdeal.comap (algebraMap (𝓞 F) (𝓞 L)) = v.asIdeal) (r : F) :
    finite_place_order P (algebraMap F L r) = Nat.card (prime_stabilizer_1 F P) * finite_place_order v r := by
  have : P.asIdeal.LiesOver v.asIdeal := ⟨h_mem_1051.symm⟩
  have h_loc_11950 :
      finite_place_order P (algebraMap F L r) = (v.asIdeal.ramificationIdx' P.asIdeal : ℤ) * finite_place_order v r := by
    simp only [finite_place_order, ← HeightOneSpectrum.valuation_liesOver L v P r, WithZero.log_pow,
      nsmul_eq_mul, mul_neg]
  rw [h_loc_11950, inertia_group_eq_ideal_inertia, Ideal.card_inertia_eq_ramificationIdxIn v.asIdeal P.asIdeal,
    Ideal.ramificationIdxIn_eq_ramificationIdx v.asIdeal P.asIdeal (L ≃ₐ[F] L),
    Ideal.ramificationIdx'_eq_ramificationIdx v.asIdeal P.asIdeal v.ne_bot]

end Corollaries_1
