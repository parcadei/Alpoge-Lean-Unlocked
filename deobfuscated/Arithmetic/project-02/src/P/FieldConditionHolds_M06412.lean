import P.EventuallyDimensionAddGenus_M28362
import P.FiniteDimensionalOverTranscendental_M25763

noncomputable section

open Module Filter IntermediateField
open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.Field.IntegralFieldExtensions_1
open Genus_1 Genus_1.OppositeUnipotentFactorization
open DifferentialExactness (laurent_subalgebra_condition)

variable {k K : Type} [Field k] [Field K] [Algebra k K] {g : ℕ} {A : Subalgebra k k⸨X⸩}
  {j : K →ₐ[k] k⸨X⸩} {ι : A →ₐ[k] K}

theorem field_growth_of_pole (c : CoreHypotheses) (h : laurent_subalgebra_condition g A) (hn : IsIntegrallyClosed A) (hι : ∀ a, j (ι a) = a)
    (hK : ∀ f, ∃ a b : A, b ≠ 0 ∧ f * ι b = ι a) (f : K) : regular_at_laurent_place j f ↔ f ∈ ι.range := by
  have inj : Function.Injective ι := fun a b e => Subtype.ext (by rw [← hι, ← hι, e])
  have := dedekind_affine_ring c h hn
  refine ⟨fun hf => ?_, ?_⟩
  · obtain ⟨y, -, hy⟩ := taylor_valuation_estimate c h (e := 2 * g + 1) (by omega)
    obtain ⟨z, -, hz⟩ := mem_ideal_of_mem_localizations (ι := ι) (I := ⊤) (y := f) fun p hp => by
      obtain ⟨P, hP⟩ := exists_valuation_subring_at_prime hK inj p
      have hA : ∀ a, ι a ∈ P := fun a => (hP _).2 ⟨1, (Ideal.ne_top_iff_one p).1 hp.ne_top, a, by simp⟩
      obtain ⟨x, hx, z, hz⟩ := (hP f).1 (hf P (fun a => ι.commutes a ▸ hA _) ⟨ι y, hA y, by rw [hι, hy]; omega⟩)
      exact ⟨x, hx, z, trivial, hz⟩
    exact ⟨z, hz⟩
  · rintro ⟨a, rfl⟩ P hk ⟨y, hy, ho⟩
    by_contra ha
    exact ho.not_ge ((mem_valuation_subring_iff_order_nonneg_1 c h hι hK P hk ha y).1 hy)

theorem field_condition_holds : reduction_at_place_of_model_hypotheses := by
  intro c _ _ s i k K _ _ _ _ g j A h hn ⟨hA, hj⟩
  let ι : A →ₐ[k] K := ((AlgEquiv.ofInjectiveField j).symm : j.range →ₐ[k] K).comp (Subalgebra.inclusion hA)
  have hι : ∀ a, j (ι a) = a := fun a =>
    congrArg Subtype.val ((AlgEquiv.ofInjectiveField j).apply_symm_apply (Subalgebra.inclusion hA a))
  have h0 : ∀ a ≠ 0, ι a ≠ 0 := fun a a0 e => a0 (Subtype.ext (by rw [← hι, e, map_zero]; rfl))
  have hK : ∀ f, ∃ a b : A, b ≠ 0 ∧ f * ι b = ι a := fun f => by
    obtain ⟨b, hb, exi_122, ha⟩ := hj f
    exact ⟨⟨_, ha⟩, ⟨b, hb⟩, fun e => exi_122 (congrArg Subtype.val e), j.injective (by simp [hι, mul_comm])⟩
  obtain ⟨x, x0, hx⟩ := taylor_valuation_estimate c h (e := 2 * g) le_rfl
  obtain ⟨y, frame_residual, hy⟩ := taylor_valuation_estimate c h (e := 2 * g + 1) (by omega)
  refine ⟨⟨⟨ι y, ?_⟩, fun φ hφ => ?_⟩, ⟨ι x * (ι y)⁻¹, ?_⟩, ?_⟩
  · rintro ⟨a, ha⟩
    have := order_algebra_map_eq_zero j a
    rw [ha, hι, hy] at this
    omega
  · have ht := transcendental_of_not_mem_valuation j hφ
    have := finite_dimensional_over_transcendental c h hι hK ht
    exact ⟨ht, this, transcendental_fraction_field_estimate c s i h hn hι hK ht⟩
  · rw [order_map_mul_2 j (h0 x x0) (inv_ne_zero (h0 y frame_residual)), order_inv_eq_neg_order, hι, hι, hx, hy]
    omega
  · refine (congrArg (Algebra.adjoin k) (Set.ext fun z => ⟨?_, fun hz => ?_⟩)).trans (Algebra.adjoin_eq A)
    · rintro ⟨f, hf, rfl⟩
      obtain ⟨a, rfl⟩ := (field_growth_of_pole c h hn hι hK f).1 hf
      exact (hι a).symm ▸ a.2
    · exact ⟨ι ⟨z, hz⟩, (field_growth_of_pole c h hn hι hK _).2 ⟨_, rfl⟩, hι _⟩

end w_arith.PolynomialLinearAlgebra_1.Field.IntegralFieldExtensions_1
