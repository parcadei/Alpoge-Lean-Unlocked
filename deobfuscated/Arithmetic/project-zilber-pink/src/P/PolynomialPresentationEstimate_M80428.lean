module
public import P.UniformModelCondition_M38986

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open MvPolynomial

private lemma quotient_factor_on_adjoin {ι : Type} {P Q : Ideal (MvPolynomial ι ℂ)} (hPQ : P ≤ Q)
    {n : ℕ} (w : Fin n → MvPolynomial ι ℂ ⧸ P)
    (wed_100 : AlgebraicIndependent ℂ (Ideal.Quotient.factorₐ ℂ hPQ ∘ w))
    (s : Algebra.adjoin ℂ (Set.range w)) (hs : Ideal.Quotient.factorₐ ℂ hPQ (s : _) = 0) :
    s = 0 := by
  obtain ⟨f, hf⟩ : (s : MvPolynomial ι ℂ ⧸ P) ∈ (aeval (R := ℂ) w).range := by
    rw [← Algebra.adjoin_range_eq_range_aeval]
    exact s.2
  have eq_zero_of_rat_mul_integral : aeval (Ideal.Quotient.factorₐ ℂ hPQ ∘ w) f = 0 := by
    change aeval (fun i => Ideal.Quotient.factorₐ ℂ hPQ (w i)) f = 0
    rw [← MvPolynomial.comp_aeval_apply, ← hs, ← hf]
    rfl
  have : f = 0 := by
    rw [algebraicIndependent_iff_injective_aeval] at wed_100
    exact wed_100 (by rw [eq_zero_of_rat_mul_integral, map_zero])
  apply Subtype.ext
  rw [← hf, this, map_zero]
  rfl

theorem polynomial_presentation_estimate : prime_eq_of_equal_transcendence_degree := by
  intro ι _ P Q n hP _ hPQ ⟨v, wed_100⟩ hP1
  by_contra eva_108
  obtain ⟨q, h_loc_1783, h_loc_17231⟩ : ∃ q ∈ Q, q ∉ P := SetLike.exists_of_lt (lt_of_le_of_ne hPQ eva_108)
  choose a ha using fun j => Ideal.Quotient.mk_surjective (I := Q) (v j)
  set w : Fin n → MvPolynomial ι ℂ ⧸ P := fun j => Ideal.Quotient.mk P (a j)
  have hφw : Ideal.Quotient.factorₐ ℂ hPQ ∘ w = v := funext fun j => ha j
  have hw : AlgebraicIndependent ℂ w :=
    AlgebraicIndependent.of_comp (Ideal.Quotient.factorₐ ℂ hPQ) (hφw ▸ wed_100)
  have halg : IsAlgebraic (Algebra.adjoin ℂ (Set.range w)) (Ideal.Quotient.mk P q) := by
    by_contra trace_bound_of_entry_bounds
    have h_loc_20420 := (hw.option_iff_transcendental _).mpr trace_bound_of_entry_bounds
    exact hP1 _ (h_loc_20420.comp (finSuccEquiv n) (finSuccEquiv n).injective)
  have h_ne_zero_207 : Ideal.Quotient.mk P q ≠ 0 := by
    rwa [Ne, Ideal.Quotient.eq_zero_iff_mem]
  have hmem : Ideal.Quotient.mk P q ∈ RingHom.ker (Ideal.Quotient.factorₐ ℂ hPQ) := by
    rw [RingHom.mem_ker]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr h_loc_1783
  apply Ideal.under_ne_bot_of_algebraic_mem h_ne_zero_207 hmem halg
  rw [eq_bot_iff]
  intro s hs
  rw [Ideal.mem_bot]
  exact quotient_factor_on_adjoin hPQ w (hφw ▸ wed_100) s hs

end w_arith.AbelianHeights_1
