import Mathlib
import P.CubicSplittingHeightData_M33870
import P.FrobeniusScalingOfPowMemSubring_M96595
import P.ComplexOfPrimitiveRoot_M54518
import P.GaloisCharacterEqValue_M28548
import P.ClosureFrobeniusPrimes_M27635

namespace Deduction_1

namespace two_operator_vanishing_principle

open NumberField NumberField.InfinitePlace

noncomputable section

theorem prime_bound_of_dirichlet_series (hH : ideal_character_series_continuation) (h₁ : galois_measure_principle)
    (h₂ : galois_coefficient_condition) {E L : Type} [Field E] [NumberField E] [Field L] [NumberField L]
    [Algebra E L] [IsGalois E L] (ψ : Gal(L/E) →* ℂˣ) (hψ : Function.Injective ψ) {Q : ℕ}
    (hQ : Q.Prime) (h_le_3344 : 2 < Q) {ζ : 𝓞 L} (hζ : IsPrimitiveRoot ζ Q)
    (h_loc_9240 : ∀ g : Gal(L/E), g • ζ = ζ → g = 1) :
    ∃ m₀ : Ideal (𝓞 E), m₀ ≠ ⊥ ∧ (∀ p : Ideal (𝓞 E), p.IsMaximal → (m₀ ≤ p ↔ ideal_galois_condition E L p)) ∧
      ∀ m : Ideal (𝓞 E), m ≠ ⊥ → m ≤ m₀ → m ≤ Ideal.span {(Q : 𝓞 E)} →
        ∀ I : Ideal (𝓞 E), I ≠ ⊥ → IsCoprime I m →
          (galois_character_on_ideal E L ψ I = 1 ↔ ideal_congruent E L m I ⊤) := by
  have hab : ∀ a b : Gal(L/E), a * b = b * a := fun a b =>
    hψ (by rw [map_mul, map_mul, mul_comm])
  have hc : IsCyclic Gal(L/E) := is_cyclic_of_injective_character ψ hψ
  obtain ⟨m₀, hm₀, hsupp, h_loc_20680⟩ := h₁ E L hc
  refine ⟨m₀, hm₀, hsupp, ?_⟩
  intro m hm h_le_1495 h_loc_17958
  have hidx : ideal_index_2 E L m = Module.finrank E L :=
    le_antisymm (h₂ E L m hm) (h_loc_20680 m hm h_le_1495)
  have h_loc_23217 : ∀ p : Ideal (𝓞 E), p.IsMaximal → ideal_galois_condition E L p → m ≤ p :=
    fun p hp hr => h_le_1495.trans ((hsupp p hp).2 hr)
  have hsurj := closure_frobenius_primes h₁ hc m hm
  have szp_100 : ∀ v : {v : InfinitePlace E // v.IsReal}, v ∈ real_places_1 E L := by
    intro v
    obtain ⟨w, hw⟩ := InfinitePlace.comap_surjective (K := L) (k := E) v.1
    simp only [real_places_1, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨w, hw, complex_of_primitive_root h_le_3344 hζ w⟩
  have h_loc_7585 : ∀ c : 𝓞 E, ideal_element_condition_3 E L m c → galois_character_on_ideal E L ψ (Ideal.span {c}) = 1 := by
    rintro c ⟨hc0, hc1, hcpos⟩
    have h_loc_16318 : c - 1 ∈ Ideal.span {(Q : 𝓞 E)} := h_loc_17958 hc1
    have hpos : ∀ w : InfinitePlace E, ∀ hw : w.IsReal, 0 < embedding_of_isReal hw (c : E) :=
      fun w hw => hcpos ⟨w, hw⟩ (szp_100 ⟨w, hw⟩)
    have orbit_height := principal_norm_bound hc0 h_loc_16318 hpos
    have hcop : IsCoprime (Ideal.span {c}) (Ideal.span {(Q : 𝓞 E)}) := by
      rw [Ideal.isCoprime_iff_add, Ideal.one_eq_top, Ideal.eq_top_iff_one]
      have h1 : (1 : 𝓞 E) = c + -(c - 1) := by ring
      rw [h1]
      exact Submodule.add_mem_sup (Ideal.subset_span rfl) (neg_mem h_loc_16318)
    have hlo_136 : Ideal.span {c} ≠ ⊥ := by
      rwa [Ne, Ideal.span_singleton_eq_bot]
    obtain ⟨g, hg1, hg2⟩ := coprime_ideal_estimate ψ hQ hζ.pow_eq_one hlo_136 hcop
    have hN : Ideal.absNorm (Ideal.span {c}) % Q = 1 := by
      have h := (ZMod.natCast_eq_natCast_iff (Ideal.absNorm (Ideal.span {c})) 1 Q).1
        (by simpa using orbit_height)
      unfold Nat.ModEq at h
      rw [h]
      exact Nat.mod_eq_of_lt (by omega)
    have ten_101 : ζ ^ Ideal.absNorm (Ideal.span {c}) = ζ := by
      calc ζ ^ Ideal.absNorm (Ideal.span {c})
          = ζ ^ (Q * (Ideal.absNorm (Ideal.span {c}) / Q) +
              Ideal.absNorm (Ideal.span {c}) % Q) := by rw [Nat.div_add_mod]
        _ = ζ := by rw [hN, pow_add, pow_mul, hζ.pow_eq_one, one_pow, one_mul, pow_one]
    have hg : g = 1 := h_loc_9240 g (hg2.trans ten_101)
    rw [hg1, hg, map_one, Units.val_one]
  refine ideal_index_of_generators ψ hψ hm h_loc_23217 hidx hsurj ?_
  intro I hI hIm hrel
  obtain ⟨a, b, A, B, ha, hb, hA, hB, h_measurable_7, weight_le, heq⟩ := hrel
  rw [Ideal.mul_top] at heq
  have hsa : Ideal.span {a} ≠ ⊥ := by rw [Ne, Ideal.span_singleton_eq_bot]; exact ha.1
  have qua_113 : Ideal.span {b} ≠ ⊥ := by rw [Ne, Ideal.span_singleton_eq_bot]; exact hb.1
  have hnA : Ideal.relNorm (𝓞 E) A ≠ ⊥ := by rwa [Ne, Ideal.relNorm_eq_bot_iff]
  have hnB : Ideal.relNorm (𝓞 E) B ≠ ⊥ := by rwa [Ne, Ideal.relNorm_eq_bot_iff]
  have key := congrArg (galois_character_on_ideal E L ψ) heq
  rw [galois_character_on_ideal_mul ψ (mul_ne_zero hsa hnA) hI, galois_character_on_ideal_mul ψ hsa hnA,
    galois_character_on_ideal_mul ψ qua_113 hnB, h_loc_7585 a ha, h_loc_7585 b hb, ideal_galois_condition_of_maximal hab ψ h_loc_23217 hA h_measurable_7,
    ideal_galois_condition_of_maximal hab ψ h_loc_23217 hB weight_le] at key
  simpa using key

end

end two_operator_vanishing_principle

end Deduction_1
