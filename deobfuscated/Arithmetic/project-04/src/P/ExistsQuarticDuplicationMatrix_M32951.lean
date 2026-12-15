import P.EqvOfAffineRelation_M53586
import P.AlgebraicIndependentOfAdjoinEqTop_M32886

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.NormalizedMultiplicativeWeight
open Polynomial
open scoped Classical
attribute [-instance] instDecidableEqProd

variable {K K' Γ Γ' : Type} [Field K] [Field K'] [IsAlgClosed K] [IsAlgClosed K'] [LinearOrderedCommGroupWithZero Γ]
  [LinearOrderedCommGroupWithZero Γ'] {v : Valuation K Γ} {v' : Valuation K' Γ'}
theorem exists_quartic_duplication_matrix (mul_le_small_rpow : ∃ ρ, 1 < v ρ) (h_arg_2405 : ∃ ρ, 1 < v' ρ) : estimate_le_of_index_le.Core (v · ≤ v ·) (v' · ≤ v' ·) := fun d S fin h b => by
  lift S to Finset (K × K') using fin
  have l' := exists_exponential_counting_parameters d
  have c := algebraic_independent_of_adjoin_eq_top (S := S) (P := fun k x => x ∈ estimate_le_of_index_le.is_algebraic_of_mem_adjoin_1 (k + 1) (S : Set (K × K'))) (fun _ => estimate_le_of_index_le.exists_valuation_adapted_coordinates) ⟨estimate_le_of_index_le.annihilate_creation_prod_of_vanish, estimate_le_of_index_le.box_divisibility_of_separation, estimate_le_of_index_le.exi_106 estimate_le_of_index_le.box_divisibility_of_separation⟩
    fun _ _ _ p q => ⟨estimate_le_of_index_le.add p q, estimate_le_of_index_le.mul p q⟩
  obtain ⟨b', g⟩ := finite_closure_of_mul_sub_mul mul_le_small_rpow h_arg_2405 (S := S) (d := d + 1 + (d + 1)) (fun x p y q => h x (estimate_le_of_index_le.up (c _ x p) l') y (estimate_le_of_index_le.up (c _ y q) l')) b
  have e : ∀ f ∈ estimate_le_of_index_le.is_polynomial_map d (estimate_le_of_index_le.is_algebraic_of_mem_adjoin_1 0 (S : Set (K × K'))), f.eval (b, b') ∈ T (insert (b, b') S) (d + 1 + (d + 1)) := fun f p => by
    rw [eval_eq_sum_range' (Nat.lt_succ_of_le p.1)]
    refine mono (pol_100 fun i m => mul (k := d) ?_ (mono (pow (k := 0) (exists_valuation_adapted_coordinates (Finset.mem_insert_self _ _)) i)
      (by have := Finset.mem_range.1 m; omega))) (by rw [Finset.card_range])
    rcases p.2 i with e | e | e
    exacts [e ▸ exists_bounded_local_ideal_expansion, e ▸ tendsto_of_flat_valuation_transfer, exists_valuation_adapted_coordinates (Finset.mem_insert_of_mem e)]
  exact ⟨b', by rintro _ ⟨f, p, rfl⟩ _ ⟨f', q, rfl⟩; exact g _ (e f p) _ (e f' q)⟩
omit [IsAlgClosed K] in
theorem partial_derivative_relations : estimate_le_of_index_le.CanonicalAnticommutationRelations (v · ≤ v ·) := ⟨by simp, fun x y z o => by simp [mul_le_mul_iff_left₀ (pow_pos (v.pos_iff.2 o) 2)]⟩
omit [IsAlgClosed K] in
theorem mul_le_small_rpow {O : ValuationSubring K} (h : O ≠ ⊤) : ∃ ρ, 1 < O.valuation ρ := by_contra fun q =>
  h (eq_top_iff.2 fun x _ => (O.valuation_le_one_iff x).1 (not_lt.1 fun l => q ⟨x, l⟩))
theorem complex_automorphic_norm_spec : PolynomialMethods.K.finite_valuation_hypothesis := estimate_le_of_index_le.automorphic_norm_of_valuation (T := complex_automorphic_norm) (fun w : {O : ValuationSubring ℂ // O ≠ ⊤} => partial_derivative_relations (v := w.1.valuation))
  fun w w' : {O : ValuationSubring ℂ // O ≠ ⊤} => exists_quartic_duplication_matrix (mul_le_small_rpow w.2) (mul_le_small_rpow w'.2)

end PolynomialMethods.NormalizedMultiplicativeWeight
