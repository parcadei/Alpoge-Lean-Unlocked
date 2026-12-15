import Mathlib
import P.CubicSplittingHeightData_M33870
import P.FrobeniusScalingOfPowMemSubring_M96595
import P.ExistsEmbeddingConjugation_M28464
import P.MemRealPlacesIffConjNeOne_M73119

namespace Deduction_1

namespace two_operator_vanishing_principle

namespace submodule_group_condition_8

namespace ScaleSeparationBounds

open NumberField NumberField.InfinitePlace

open scoped ComplexOrder

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

private theorem positive_of_finite_invariant {α : Type} [DecidableEq α] (g : α → α) (f : α → ℂ)
    (hg : ∀ a, g (g a) = a) (hfix : ∀ a, g a ≠ a) (hf : ∀ a, f (g a) = star (f a))
    (eva_108 : ∀ a, f a ≠ 0) :
    ∀ (n : ℕ) (s : Finset α), s.card = n → (∀ a ∈ s, g a ∈ s) → 0 < ∏ a ∈ s, f a := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro s hs nonvanishing_on_closed_ball_of_frequently
  rcases s.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · simp
  have hga : g a ∈ s.erase a := Finset.mem_erase.2 ⟨hfix a, nonvanishing_on_closed_ball_of_frequently a ha⟩
  have hc1 := Finset.card_erase_of_mem ha
  have nor_101 := Finset.card_erase_of_mem hga
  have hpos : 0 < s.card := Finset.card_pos.2 ⟨a, ha⟩
  have htcl : ∀ b ∈ (s.erase a).erase (g a), g b ∈ (s.erase a).erase (g a) := by
    intro b hb
    simp only [Finset.mem_erase] at hb ⊢
    obtain ⟨hb1, hb2, h_mem_2364⟩ := hb
    refine ⟨?_, ?_, nonvanishing_on_closed_ball_of_frequently b h_mem_2364⟩
    · intro h
      apply hb2
      have := congrArg g h
      rwa [hg, hg] at this
    · intro h
      apply hb1
      rw [← h, hg]
  rw [← Finset.mul_prod_erase s f ha, ← Finset.mul_prod_erase _ f hga, ← mul_assoc]
  apply mul_pos
  · rw [hf a, ← starRingEnd_apply, Complex.mul_conj]
    exact Complex.zero_lt_real.2 (Complex.normSq_pos.2 (eva_108 a))
  · exact ih _ (by omega) _ rfl htcl

theorem real_embedding_norm_pos (x : M) (hx : x ≠ 0) (v : {v : InfinitePlace K // v.IsReal})
    (wed_100 : v ∈ real_places_1 K M) : 0 < embedding_of_isReal v.2 (Algebra.norm K x) := by
  classical
  obtain ⟨φ, τ, hφ, hτ⟩ := Deduction_1.is_admissible_shift.exists_embedding_conjugation (L := M) v
  have hτ1 : τ ≠ 1 := (Deduction_1.two_operator_vanishing_principle.integer_polynomial_pair_condition.mem_real_places_iff_conj_ne_one v φ τ hφ hτ).1 wed_100
  have hinv : ∀ σ : Gal(M/K), τ * (τ * σ) = σ := by
    intro σ
    ext y
    apply φ.injective
    simp only [AlgEquiv.mul_apply, hτ.eq, star_star]
  have hfix : ∀ σ : Gal(M/K), τ * σ ≠ σ := fun σ h => hτ1 (mul_eq_right.1 h)
  have hf : ∀ σ : Gal(M/K), φ ((τ * σ) x) = star (φ (σ x)) := fun σ => by
    rw [AlgEquiv.mul_apply, hτ.eq]
  have eva_108 : ∀ σ : Gal(M/K), φ (σ x) ≠ 0 := fun σ =>
    (map_ne_zero φ).2 ((map_ne_zero σ).2 hx)
  have hP := positive_of_finite_invariant (fun σ : Gal(M/K) => τ * σ) (fun σ => φ (σ x)) hinv hfix hf
    eva_108 _ Finset.univ rfl (fun a _ => Finset.mem_univ _)
  have heq : ((embedding_of_isReal v.2 (Algebra.norm K x) : ℝ) : ℂ) = ∏ σ : Gal(M/K), φ (σ x) := by
    rw [embedding_of_isReal_apply, ← hφ, RingHom.comp_apply, Algebra.norm_eq_prod_automorphisms,
      map_prod]
  rw [← heq] at hP
  exact Complex.zero_lt_real.1 hP

end ScaleSeparationBounds

end submodule_group_condition_8

end two_operator_vanishing_principle

end Deduction_1
