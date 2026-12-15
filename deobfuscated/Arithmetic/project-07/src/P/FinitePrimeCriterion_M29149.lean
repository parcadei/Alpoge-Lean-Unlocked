module

public import P.LocalCoordinateWeight_M31874
import P.StalkResidueOfSubMemMaximalIdeal_M94072

@[expose] public section

noncomputable section
namespace w_arith.PolynomialMeasure_10.Fra_100
open NumberField MvPolynomial w_arith.V w_arith.V.EffectiveForm_1 Corollaries_1.DifferentialMatrixModel

variable {Z σ ν : Type} [Fintype σ] [DecidableEq σ]

private lemma log_infinite_place_minor (x : σ ⊕ ν → ℚ) (v : σ → σ ⊕ ν → ℚ) (a : InfinitePlace ℚ → σ → σ ⊕ ν) :
    ∑ w : InfinitePlace ℚ, w.mult * Real.log (w (coordinate_minor x v (a w))) =
      Real.log |((coordinate_minor x v (a Rat.infinitePlace) : ℚ) : ℝ)| := by
  rw [Fintype.sum_unique]
  rw [Subsingleton.elim (default : InfinitePlace ℚ) Rat.infinitePlace, Rat.isReal_infinitePlace.mult_eq_one,
    Rat.infinitePlace_apply]
  simp

open Classical in
private lemma rational_place_minor_bound_1 (e : FinitePlace ℚ ≃ Nat.Primes)
    (he : ∀ w : FinitePlace ℚ, Ideal.absNorm w.maximalIdeal.asIdeal = (e w : ℕ) ∧
      ∀ t : ℚ, w t = w_arith.V.weighted_order_bound.rational_place_norm (some (e w)) t)
    (z : Z → ℚ) (x : σ ⊕ ν → ℚ) (v : σ → σ ⊕ ν → ℚ) (b : Nat.Primes → σ → σ ⊕ ν) :
    ∑ᶠ w : FinitePlace ℚ, (Real.log (w (coordinate_minor x v (b (e w)))) -
        if (∀ j, z j ≠ 0 → w (z j) = 1) ∧ ∃ s, w (x (b (e w) s)) ≠ 1 then AffineRatioCover.log_residue_norm w else 0) =
      ∑ᶠ q : Nat.Primes, (Real.log ((padicNorm q (coordinate_minor x v (b q)) : ℚ) : ℝ) -
        if (∀ j, z j ≠ 0 → padicNorm q (z j) = 1) ∧ ∃ s, padicNorm q (x (b q s)) ≠ 1 then
          Real.log (q : ℕ) else 0) := by
  rw [← finsum_comp_equiv e]
  refine finsum_congr fun w => ?_
  have com_102 : ∀ t : ℚ, w t = ((padicNorm (e w) t : ℚ) : ℝ) := (he w).2
  simp only [com_102, AffineRatioCover.log_residue_norm, (he w).1]
  have h_exists_120 : ((∀ j, z j ≠ 0 → ((padicNorm (e w) (z j) : ℚ) : ℝ) = 1) ∧
      ∃ s, ((padicNorm (e w) (x (b (e w) s)) : ℚ) : ℝ) ≠ 1) ↔
      ((∀ j, z j ≠ 0 → padicNorm (e w) (z j) = 1) ∧ ∃ s, padicNorm (e w) (x (b (e w) s)) ≠ 1) := by
    norm_cast
  rw [if_congr h_exists_120 rfl rfl]

theorem finite_prime_criterion_4 : padic_norm_polynomial_condition := by
  intro Z σ ν _ _ _ _ z x v E
  obtain ⟨e, he⟩ := w_arith.V.weighted_order_bound.directional_derivative_nonneg_criterion.intermediate_field_iteration_condition_holds
  unfold projective_integrality_at
  constructor
  · intro h I b hI hb
    have hsum := h (fun _ => I) (fun w => b (e w)) (fun _ => hI) (fun w => hb _)
    rw [log_infinite_place_minor, rational_place_minor_bound_1 e he] at hsum
    exact hsum
  · intro h a b ha hb
    obtain ⟨c, rfl⟩ : ∃ c : Nat.Primes → σ → σ ⊕ ν, b = fun w => c (e w) :=
      ⟨fun q => b (e.symm q), by simp⟩
    rw [log_infinite_place_minor, rational_place_minor_bound_1 e he]
    exact h (a Rat.infinitePlace) c (ha _) (fun q => by simpa using hb (e.symm q))

end w_arith.PolynomialMeasure_10.Fra_100
