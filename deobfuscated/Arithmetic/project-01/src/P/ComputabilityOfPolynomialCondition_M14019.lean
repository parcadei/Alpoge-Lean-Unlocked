import P.FiniteCoordinateConditionHolds_M07130
import P.SubIsRelativeDerivationIff_M83381
import P.ExistsPreimageOfAlgebraic_M62269

namespace NumberFieldEmbeddings_1

open Eff_100 NumberFieldPolynomials_2 NumberField Height Matrix Module ComplexArithmetic.K

def number_field_matrix_condition_12 : Prop := ∀ g, ∃ (n : ℕ) (K : Equ_100) (_ : NumberField K) (X : Abe_100 K) (S : Finset (Pad_200 K))
  (σ : K →+* ℂ) (U : _) (t : Fin (dim X) → _) (u : _ →+ WittCoordinateLift X σ) (Ω N : Matrix (Fin (dim X)) (Fin (dim X)) ℂ),
  dim X = g ∧ (∀ w ∉ S, iterated_derivative_bound X w) ∧ (∀ (w : Pad_200 K) (E : TaggedMatrixPreservation w), n < E.p → iterated_derivative_bound X w) ∧ AbelianUniformizationCondition (U := U) t u ∧ Adj_101 Ω ∧
    N.det ≠ 0 ∧ ∀ v, u (N *ᵥ v) = 0 ↔ ∃ m : _ ⊕ Fin (dim X) → ℤ, v = fromCols Ω 1 *ᵥ fun j => (m j : ℂ)

theorem number_field_matrix_property : number_field_matrix_condition_12 := fun g => by
  obtain ⟨K, _, X, σ, U, t, u, Ω, N, a, b⟩ := preimage_number_field_extension_condition g
  obtain ⟨⟨n, hn⟩, S, hS⟩ := number_field_ideal_finset K X
  exact ⟨n, K, inferInstance, X, S, σ, U, t, u, Ω, N, a, hS, hn, b⟩

def number_field_matrix_bound_7 : Prop := ∃ (M : ℕ → ℕ) (D A : ℕ × ℕ × ℕ → ℕ), Computable M ∧ Computable D ∧ Computable A ∧
  ∀ g, M g ≠ 0 ∧ 8 ∣ M g ∧ ∀ d k, k ≠ 0 → uniform_ideal_bound_condition g (M g) d k (D (g, d, k)) (A (g, d, k))

theorem computability_of_polynomial_condition (h : number_field_polynomial_condition_19) : number_field_matrix_bound_7 := by
  obtain ⟨e, C, he, hC, pow_dvd_of_mem_sup_span⟩ := h
  obtain ⟨M, C, hM, hC, h⟩ := (integer_ring_of_bounds e C pow_dvd_of_mem_sup_span).2 he hC
  obtain ⟨D, hD, p⟩ := number_field_computability_1
  have add := Primrec.nat_add.to_comp
  have n : Computable fun x : ℕ × ℕ × ℕ => D (x.1 + M x.1 + x.2.1 + x.2.2) :=
    hD.comp (add.comp (add.comp (add.comp .fst (hM.comp .fst)) (Computable.fst.comp .snd)) (Computable.snd.comp .snd))
  let s (g k : ℕ) : ℕ := k.rec 0 fun i r => r + C g i
  have le (g k) : ∀ i < k, C g i ≤ s g k := by
    induction k with
    | zero => exact nofun
    | succ k r =>
      exact fun i l => (Nat.lt_succ_iff_lt_or_eq.1 l).elim (fun l => (r i l).trans le_self_add) fun q => q ▸ le_add_self
  refine ⟨M, _, fun x => D (x.1 + M x.1 + x.2.1 + x.2.2) * s x.1 (D (x.1 + M x.1 + x.2.1 + x.2.2) + 1), hM, n,
    Primrec.nat_mul.to_comp.comp n (Computable.nat_rec (Computable.succ.comp n) (.const 0)
      (add.comp (Computable.snd.comp .snd) (hC.comp (Computable.fst.comp .fst)
        (Computable.fst.comp .snd))).to₂), fun g => ?_⟩
  obtain ⟨a, b, c⟩ := h g
  exact ⟨a, b, fun d k z => p g _ d k _ _ a b z c fun i l => le g _ i (Nat.lt_succ_of_le l)⟩

end NumberFieldEmbeddings_1
