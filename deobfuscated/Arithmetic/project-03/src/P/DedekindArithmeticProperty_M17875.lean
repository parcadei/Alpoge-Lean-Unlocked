module
public import P.AffineChartToSections_M13684

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open NumberField Polynomial

variable {g M : ℕ}

private lemma mem_of_integral_over_integers {R K : Type} [CommRing R] [Field K] (f : R →+* K)
    (O : ValuationSubring K) (hO : ∀ a, f a ∈ O) {x : K} (hx : f.IsIntegralElem x) : x ∈ O := by
  obtain ⟨p, hp, hpx⟩ := hx
  let φ : R →+* O := f.codRestrict O.toSubring hO
  have hφ : (algebraMap O K).comp φ = f := by ext; rfl
  have hint : IsIntegral O x := by
    refine ⟨p.map φ, hp.map φ, ?_⟩
    rw [eval₂_map, hφ, hpx]
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  exact y.2

private lemma evaluation_field_integrality {L F : Type} [Field L] [NumberField L] [Field F] [Algebra L F]
    (hM : 0 < M) (ρ : MvPolynomial (Der_100 g M) L →ₐ[L] F) (b : Der_100 g M)
    (O : ValuationSubring (evaluation_field hM ρ))
    (hO : ∀ a : 𝓞 L, algebraMap L (evaluation_field hM ρ) a ∈ O)
    (hb : ∀ c, evaluation_coordinate hM ρ c / evaluation_coordinate hM ρ b ∈ O) :
    evaluation_subring hM ρ b ≤ O.toSubring := by
  rw [evaluation_subring, Subring.closure_le]
  rintro x (hx | ⟨c, rfl⟩)
  · exact mem_of_integral_over_integers _ O hO hx
  · exact hb c

theorem dedekind_arithmetic_property : abelian_height_hypothesis := by
  intro hcover hlo_136 g
  obtain ⟨M₀, h_loc_3537, h⟩ := hlo_136 g
  refine ⟨M₀, h_loc_3537, fun M hM hdvd τ hτ L _ _ i y hy F _ _ ρ hρ m hm => ?_⟩
  obtain ⟨c, hc, hcs⟩ := h M hM hdvd τ hτ L i y hy F ρ hρ m hm
  let e := Fintype.equivFin (Der_100 g M)
  refine ⟨c, Fintype.card (Der_100 g M), fun k => evaluation_subring hM ρ (e.symm k), hc,
    fun O hO => ?_, fun k => hcs _⟩
  obtain ⟨b, hb⟩ := hcover g M hM τ hτ L i F ρ hρ O
  refine ⟨e b, ?_⟩
  simpa only [Equiv.symm_apply_apply] using evaluation_field_integrality hM ρ b O hO hb

end w_arith.AbelianHeights_1
