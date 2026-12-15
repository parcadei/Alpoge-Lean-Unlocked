module
public import P.ValuationExponentEqNegDivisor_M14472

@[expose] public section

noncomputable section

open has_bounded_polynomial_representation.V IntermediateFieldArithmetic Polynomial IntermediateField
open scoped WithZero Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [Mie_100 k F]

omit [IsAlgClosed k] [Mie_100 k F] in
theorem mul_mem_power_span {x : F} {n j : ℕ} {f g : F} (hf : f ∈ power_span_1 k x n) (hg : g ∈ power_span_1 k x j) :
    f * g ∈ power_span_1 k x (n + j) := by
  unfold power_span_1 at *
  rw [Nat.cast_add, add_smul]
  exact mul_mem_divisor_space_add hf hg

omit [IsAlgClosed k] [Mie_100 k F] in
theorem prod_mul_mem_power_span {x : F} {n j m : ℕ} {f : Fin m → F} {η : F}
    (hf : ∀ s, f s ∈ power_span_1 k x n) (hη : η ∈ power_span_1 k x j) :
    (∏ s, f s) * η ∈ power_span_1 k x (n * m + j) := by
  induction m with
  | zero => simpa using hη
  | succ m ih =>
    rw [Fin.prod_univ_succ, mul_assoc, show n * (m + 1) + j = n + (n * m + j) by ring]
    exact mul_mem_power_span (hf 0) (ih fun s => hf s.succ)

theorem power_span_le_span_products {x : F} (hx : valuation_tuple_condition k x) (hg : 2 ≤ prime_matrix_condition_of_siegel_geometry k F) {n j : ℕ}
    (hn : 2 ≤ n) (hj : n + 2 ≤ j) {ι κ : Type} {f : ι → F} {η : κ → F}
    (hf : power_span_1 k x n ≤ Submodule.span k (Set.range f))
    (hη : power_span_1 k x j ≤ Submodule.span k (Set.range η)) (m : ℕ) :
    power_span_1 k x (n * m + j) ≤
      Submodule.span k (Set.range fun q : (Fin m → ι) × κ => (∏ s, f (q.1 s)) * η q.2) := by
  induction m with
  | zero =>
    rw [mul_zero, zero_add]
    refine hη.trans (Submodule.span_mono ?_)
    rintro _ ⟨c, rfl⟩
    exact ⟨(Fin.elim0, c), by simp⟩
  | succ m ih =>
    have hle : n + 2 ≤ n * m + j := hj.trans (Nat.le_add_left _ _)
    rw [show n * (m + 1) + j = n + (n * m + j) by ring, ← span_mul_power_span hx hn hle hg,
      Submodule.span_le]
    rintro _ ⟨a, ha, b, hb, rfl⟩
    have hab := Submodule.mul_mem_mul (hf ha) (ih hb)
    rw [Submodule.span_mul_span] at hab
    refine Submodule.span_mono ?_ hab
    rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨q, rfl⟩, rfl⟩
    refine ⟨(Fin.cons i q.1, q.2), ?_⟩
    simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, mul_assoc]

end w_arith.scalar_extension_condition_1
