module

public import P.SiegelValueLeOfPolynomialMap_M86327

@[expose] public section

open Finset

namespace Ari_102.ProjectiveKobayashiChain

set_option linter.unusedSectionVars false

variable {V : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] {P : Type}
  (F : MonotoneTensorFunctional P)

theorem filtered_evaluation_le (φ : ∀ v, X v → ℕ) (e : ℕ) (T : (∀ v, X v) → ℚ)
    (h : ∀ x, T x ≠ 0 → e ≤ ∑ v, φ v (x v)) (y : V → P) :
    F.val (is_term_eval_section (fun x => if ∑ v, φ v (x v) = e then T x else 0) y) ≤ F.val (is_term_eval_section T y) := by
  classical
  refine F.siegel_value_le_of_polynomial_map (A := fun v a b => if b = a then Polynomial.X ^ φ v a else 0) (e := e)
    (fun x i hi => ?_) y
  rw [sum_eq_single x (fun z _ hz => ?_) (by simp)]
  · simp only [↓reduceIte, prod_pow_eq_pow_sum, Polynomial.X_pow_mul,
      Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coeff_monomial]
    by_cases hT : T x = 0
    · simp [hT]
    · have := h x hT
      split_ifs <;> first | rfl | omega
  · obtain ⟨v, wed_100⟩ := Function.ne_iff.mp hz
    exact mul_eq_zero_of_left (prod_eq_zero (mem_univ v) (if_neg wed_100)) _

def update_color (e : Fin 3) (b : Bool) : Fin 3 := if b then e + 1 else e

def exi_200 (m : ℕ) : (Fin 3 → Fin 3 → Fin (m + 1)) → ℚ := eval_section_eq_edge_sum update_color fun _ => Fin (m + 1)

def ternary_index_weight (m : ℕ) (v : Fin 3) (a : Fin 3 → Fin (m + 1)) : ℕ :=
  (m - a v) ^ 2 + 2 * a v * a (v + 2)

theorem spanning_family_indicator_eq (m : ℕ) (z : Fin 3 → Fin 3 → Fin (m + 1)) :
    exi_200 m z = if z 0 0 = z 1 0 ∧ z 1 1 = z 2 1 ∧ z 2 2 = z 0 2 then 1 else 0 := by
  unfold exi_200 eval_section_eq_edge_sum
  congr 1
  exact propext ⟨fun h => ⟨h 0, h 1, h 2⟩, fun h e => by fin_cases e; exacts [h.1, h.2.1, h.2.2]⟩

theorem triple_sum_eq_diagonal_square {m : ℕ} {z : Fin 3 → Fin 3 → Fin (m + 1)}
    (h : z 0 0 = z 1 0 ∧ z 1 1 = z 2 1 ∧ z 2 2 = z 0 2) :
    ((∑ v, ternary_index_weight m v (z v) : ℕ) : ℤ) =
      2 * m ^ 2 + ((z 0 0 : ℕ) + (z 1 1 : ℕ) + (z 2 2 : ℕ) - m) ^ 2 := by
  obtain ⟨h0, h1, h2⟩ := h
  have a0 := Nat.le_of_lt_succ (z 0 0).isLt
  have a1 := Nat.le_of_lt_succ (z 1 1).isLt
  have a2 := Nat.le_of_lt_succ (z 2 2).isLt
  simp only [Fin.sum_univ_three, ternary_index_weight, show (0 : Fin 3) + 2 = 2 by decide,
    show (1 : Fin 3) + 2 = 0 by decide, show (2 : Fin 3) + 2 = 1 by decide, ← h0, ← h1, ← h2]
  push_cast [Nat.cast_sub a0, Nat.cast_sub a1, Nat.cast_sub a2]
  ring

theorem triangle_sum_eq_iff {m : ℕ} {z : Fin 3 → Fin 3 → Fin (m + 1)}
    (h : z 0 0 = z 1 0 ∧ z 1 1 = z 2 1 ∧ z 2 2 = z 0 2) :
    ∑ v, ternary_index_weight m v (z v) = 2 * m ^ 2 ↔ (z 0 0 : ℕ) + z 1 1 + z 2 2 = m := by
  have key := triple_sum_eq_diagonal_square h
  constructor
  · intro he
    rw [he] at key
    push_cast at key
    have hs := pow_eq_zero_iff two_ne_zero |>.mp (by linarith : (((z 0 0 : ℕ) : ℤ) + (z 1 1 : ℕ)
      + (z 2 2 : ℕ) - m) ^ 2 = 0)
    omega
  · intro hs
    have hz : (((z 0 0 : ℕ) : ℤ) + (z 1 1 : ℕ) + (z 2 2 : ℕ)) = m := by exact_mod_cast hs
    have : ((∑ v, ternary_index_weight m v (z v) : ℕ) : ℤ) = ((2 * m ^ 2 : ℕ) : ℤ) := by
      rw [key, hz]; push_cast; ring
    exact_mod_cast this

def triple_index_of_pair (k : ℕ) (p : Fin (k + 1) × Fin (k + 1)) : Fin 3 → Fin (2 * k + 1) :=
  ![⟨p.1, by omega⟩, ⟨p.2, by omega⟩, ⟨2 * k - p.1 - p.2, by omega⟩]

theorem based_comparison_product (k : ℕ) : BasedComparisonFamily (finite_product_integrality (A := Fin (k + 1) × Fin (k + 1)) (univ : Finset (Fin 3)))
    fun z => if ∑ v, ternary_index_weight (2 * k) v (z v) = 2 * (2 * k) ^ 2 then exi_200 (2 * k) z else 0 := by
  refine BasedComparisonFamily.sub' (fun _ => triple_index_of_pair k) fun p => ?_
  have t0 : ∀ q, (triple_index_of_pair k q 0 : ℕ) = q.1 := fun _ => rfl
  have t1 : ∀ q, (triple_index_of_pair k q 1 : ℕ) = q.2 := fun _ => rfl
  have t2 : ∀ q : Fin (k + 1) × Fin (k + 1), (triple_index_of_pair k q 2 : ℕ) = 2 * k - q.1 - q.2 := fun _ => rfl
  simp only [spanning_family_indicator_eq, finite_product_integrality]
  by_cases hc : triple_index_of_pair k (p 0) 0 = triple_index_of_pair k (p 1) 0 ∧ triple_index_of_pair k (p 1) 1 = triple_index_of_pair k (p 2) 1 ∧
      triple_index_of_pair k (p 2) 2 = triple_index_of_pair k (p 0) 2
  · rw [if_pos hc]
    simp only [triangle_sum_eq_iff (z := fun v => triple_index_of_pair k (p v)) hc]
    congr 1
    refine propext ?_
    simp only [Fin.ext_iff, t0, t1, t2] at hc ⊢
    obtain ⟨c0, c1, c2⟩ := hc
    have b := fun v => And.intro (Nat.le_of_lt_succ (p v).1.isLt) (Nat.le_of_lt_succ (p v).2.isLt)
    obtain ⟨exi_122, h_loc_8465⟩ := b 0
    obtain ⟨blm_100, h_loc_12487⟩ := b 2
    constructor
    · intro h
      rw [h 1 (mem_univ _) 0 (mem_univ _), h 2 (mem_univ _) 0 (mem_univ _)]
      omega
    · intro hs
      have e1 : p 1 = p 0 := Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
      have e2 : p 2 = p 0 := Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
      have szp_100 : ∀ u, p u = p 0 := fun u => by fin_cases u; exacts [rfl, e1, e2]
      intro u _ v _
      rw [szp_100 u, szp_100 v]
  · rw [if_neg hc, ite_self, if_neg]
    intro h
    apply hc
    rw [h 1 (mem_univ _) 0 (mem_univ _), h 2 (mem_univ _) 0 (mem_univ _)]
    exact ⟨rfl, rfl, rfl⟩

theorem logarithmic_perimeter_bound (y : Fin 3 → P) (k : ℕ) : F.g y * (2 * Real.log (k + 1)) ≤
    (F.d (y 0) (y 1) + F.d (y 1) (y 2) + F.d (y 2) (y 0)) * Real.log (2 * k + 1) := by
  have hs : ∀ x, exi_200 (2 * k) x ≠ 0 → 2 * (2 * k) ^ 2 ≤ ∑ v, ternary_index_weight (2 * k) v (x v) := by
    intro x hx
    rw [spanning_family_indicator_eq] at hx
    split_ifs at hx with hc
    · have h : ((2 * (2 * k) ^ 2 : ℕ) : ℤ) ≤ ((∑ v, ternary_index_weight (2 * k) v (x v) : ℕ) : ℤ) := by
        rw [triple_sum_eq_diagonal_square hc]; push_cast; exact le_add_of_nonneg_right (sq_nonneg _)
      exact_mod_cast h
    · exact absurd rfl hx
  calc F.g y * (2 * Real.log (k + 1))
      = F.val (is_term_eval_section (finite_product_integrality (A := Fin (k + 1) × Fin (k + 1)) univ) y) := by
        rw [F.exists_adjoin_coeffs_of_valuation_cover, Fintype.card_prod, Fintype.card_fin, ← sq, Nat.cast_pow, Real.log_pow]
        push_cast; ring
    _ ≤ F.val (is_term_eval_section (fun x => if ∑ v, ternary_index_weight (2 * k) v (x v) = 2 * (2 * k) ^ 2
          then exi_200 (2 * k) x else 0) y) := F.mono _ _ y (based_comparison_product k) (finite_assignment_bound _)
    _ ≤ F.val (is_term_eval_section (exi_200 (2 * k)) y) := filtered_evaluation_le F (fun v => ternary_index_weight (2 * k) v) _ _ hs y
    _ = _ := by
        rw [show F.val (is_term_eval_section (exi_200 (2 * k)) y) = _ from
          F.eval_section_eq_edge_sum update_color (fun _ => Fin (2 * k + 1)) y]
        simp [Fin.sum_univ_three, update_color]
        ring

end Ari_102.ProjectiveKobayashiChain
