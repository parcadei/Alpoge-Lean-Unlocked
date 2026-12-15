module
public import P.MvPolynomialReductionCondition_M00728
public import P.IteratedDerivationFinCons_M88142

@[expose] public section

noncomputable section
namespace w_arith.V.EffectiveHeightBounds.MatrixImplicationChain

open w_arith.V.weighted_order_bound.MatrixImplicationChain (exists_eventual_affine_exponent polynomial_reduction_condition)
open w_arith.V.weighted_order_bound.MatrixImplicationChain.polynomial_reduction_condition (iterated_derivation_coordinates iterated_derivation_fin_cons)
open Fintype (card)

variable {K : Type} [Field K] [CharZero K] {r : ℕ} {τ : Type}

private def iterated_derivative_span (v : Fin r → Derivation ℚ K K) (x : τ → K) (j : ℕ) : Submodule K (τ → K) :=
  Submodule.span K (iterated_derivation_coordinates v x '' {p | p.1 < j})

private def derivation_order_condition_1 (v : Fin r → Derivation ℚ K K) (x : τ → K) (j : ℕ) : Prop :=
  ∀ a : Fin j → Fin r, iterated_derivation_coordinates v x ⟨j, a⟩ ∈ iterated_derivative_span v x j

private theorem term_mem_filtration_of_lt (v : Fin r → Derivation ℚ K K) (x : τ → K) {j : ℕ}
    (p : Σ m, Fin m → Fin r) (hp : p.1 < j) : iterated_derivation_coordinates v x p ∈ iterated_derivative_span v x j :=
  Submodule.subset_span ⟨p, hp, rfl⟩

private theorem submodule_mono (v : Fin r → Derivation ℚ K K) (x : τ → K) {j k : ℕ} (h : j ≤ k) :
    iterated_derivative_span v x j ≤ iterated_derivative_span v x k :=
  Submodule.span_mono (Set.image_mono fun _ hp => lt_of_lt_of_le hp h)

private theorem derivation_mem_succ_span (v : Fin r → Derivation ℚ K K) (x : τ → K) {j : ℕ}
    (b : Fin r) {y : τ → K} (hy : y ∈ iterated_derivative_span v x j) :
    (fun l => v b (y l)) ∈ iterated_derivative_span v x (j + 1) := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨⟨m, a⟩, hm, rfl⟩ := hy
    have hm' : m < j := hm
    have height_bihomogeneous_le : (fun l => v b (iterated_derivation_coordinates v x ⟨m, a⟩ l)) = iterated_derivation_coordinates v x ⟨m + 1, Fin.cons b a⟩ := by
      funext l
      simp only [iterated_derivation_coordinates, iterated_derivation_fin_cons]
    rw [height_bihomogeneous_le]
    exact term_mem_filtration_of_lt v x _ (show m + 1 < j + 1 by omega)
  | zero =>
    convert (iterated_derivative_span v x (j + 1)).zero_mem using 1
    funext l
    simp
  | add y z _ _ hy hz =>
    have hsum : (fun l => v b ((y + z) l)) = (fun l => v b (y l)) + fun l => v b (z l) := by
      funext l
      simp
    rw [hsum]
    exact add_mem hy hz
  | smul k y hy' hy =>
    have height_bound_prod : (fun l => v b ((k • y) l)) = k • (fun l => v b (y l)) + v b k • y := by
      funext l
      simp only [Pi.smul_apply, smul_eq_mul, Derivation.leibniz, Pi.add_apply]
      ring
    rw [height_bound_prod]
    exact add_mem (Submodule.smul_mem _ _ hy)
      (Submodule.smul_mem _ _ (submodule_mono v x (Nat.le_succ j) hy'))

private theorem derivation_stability_succ (v : Fin r → Derivation ℚ K K) (x : τ → K) {j : ℕ}
    (h : derivation_order_condition_1 v x j) : derivation_order_condition_1 v x (j + 1) := by
  intro a
  have height_bihomogeneous_le : iterated_derivation_coordinates v x ⟨j + 1, a⟩ = fun l => v (a 0) (iterated_derivation_coordinates v x ⟨j, Fin.tail a⟩ l) := by
    funext l
    conv_lhs => rw [← Fin.cons_self_tail a]
    simp only [iterated_derivation_coordinates, iterated_derivation_fin_cons]
  rw [height_bihomogeneous_le]
  exact derivation_mem_succ_span v x (a 0) (h _)

private theorem derivation_stability_mono (v : Fin r → Derivation ℚ K K) (x : τ → K) {j k : ℕ}
    (h : derivation_order_condition_1 v x j) (hjk : j ≤ k) : derivation_order_condition_1 v x k := by
  induction k, hjk using Nat.le_induction with
  | base => exact h
  | succ k _ ih => exact derivation_stability_succ v x ih

private theorem succ_span_le_of_stable (v : Fin r → Derivation ℚ K K) (x : τ → K) {j : ℕ}
    (h : derivation_order_condition_1 v x j) : iterated_derivative_span v x (j + 1) ≤ iterated_derivative_span v x j := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨⟨m, a⟩, hm, rfl⟩
  have hm' : m < j + 1 := hm
  rcases Nat.lt_succ_iff_lt_or_eq.mp hm' with hlt | rfl
  · exact term_mem_filtration_of_lt v x _ hlt
  · exact h a

private theorem span_eq_top_of_stable (v : Fin r → Derivation ℚ K K) (x : τ → K)
    (htop : Submodule.span K (Set.range (iterated_derivation_coordinates v x)) = ⊤) {j : ℕ} (h : derivation_order_condition_1 v x j) :
    iterated_derivative_span v x j = ⊤ := by
  have hle : ∀ k, j ≤ k → iterated_derivative_span v x k ≤ iterated_derivative_span v x j := by
    intro k hjk
    induction k, hjk using Nat.le_induction with
    | base => exact le_rfl
    | succ k hjk ih => exact (succ_span_le_of_stable v x (derivation_stability_mono v x h hjk)).trans ih
  refine eq_top_iff.mpr ?_
  rw [← htop]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨p, rfl⟩
  exact hle (max j (p.1 + 1)) (le_max_left _ _)
    (term_mem_filtration_of_lt v x p (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)))

private theorem span_eq_top_or_le_finrank [Fintype τ] (v : Fin r → Derivation ℚ K K) (x : τ → K)
    (htop : Submodule.span K (Set.range (iterated_derivation_coordinates v x)) = ⊤) (j : ℕ) :
    iterated_derivative_span v x j = ⊤ ∨ j ≤ Module.finrank K (iterated_derivative_span v x j) := by
  induction j with
  | zero => exact Or.inr (Nat.zero_le _)
  | succ j ih =>
    by_cases hs : derivation_order_condition_1 v x j
    · left
      have hmono := submodule_mono v x (Nat.le_succ j)
      rw [span_eq_top_of_stable v x htop hs] at hmono
      exact top_le_iff.mp hmono
    · right
      obtain ⟨a, ha⟩ := not_forall.mp hs
      have hlt : iterated_derivative_span v x j < iterated_derivative_span v x (j + 1) := by
        refine lt_of_le_of_ne (submodule_mono v x (Nat.le_succ j)) fun heq => ha ?_
        rw [heq]
        exact term_mem_filtration_of_lt v x ⟨j, a⟩ (Nat.lt_succ_self j)
      rcases ih with h | h
      · exact (ha (by rw [h]; exact Submodule.mem_top)).elim
      · have := Submodule.finrank_lt_finrank_of_lt hlt
        omega

private theorem span_card_eq_top [Fintype τ] (v : Fin r → Derivation ℚ K K) (x : τ → K)
    (htop : Submodule.span K (Set.range (iterated_derivation_coordinates v x)) = ⊤) : iterated_derivative_span v x (card τ) = ⊤ := by
  rcases span_eq_top_or_le_finrank v x htop (card τ) with h | h
  · exact h
  · apply Submodule.eq_top_of_finrank_eq
    have hle := Submodule.finrank_le (iterated_derivative_span v x (card τ))
    rw [Module.finrank_fintype_fun_eq_card] at hle ⊢
    omega

theorem linear_independence_polynomial_criterion : degree_condition_of_polynomial_reduction := by
  intro hW K _ _ r τ _ _ v x hx
  obtain ⟨m₀, a₀, dif_105⟩ := hW K r τ v x hx
  have htop : Submodule.span K (Set.range (iterated_derivation_coordinates v x)) = ⊤ := by
    have hli : LinearIndependent K fun b => iterated_derivation_coordinates v x ⟨m₀ b, a₀ b⟩ :=
      Matrix.linearIndependent_rows_iff_isUnit.mpr
        ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr dif_105))
    have h1 := hli.span_eq_top_of_card_eq_finrank' (Module.finrank_fintype_fun_eq_card K).symm
    refine top_le_iff.mp ?_
    rw [← h1]
    exact Submodule.span_mono (Set.range_subset_iff.mpr fun b => ⟨_, rfl⟩)
  obtain ⟨s, hs, hlo_136, hli⟩ := exists_linearIndependent K (iterated_derivation_coordinates v x '' {p | p.1 < card τ})
  have h_mem_1482 : ⊤ ≤ Submodule.span K (Set.range ((↑) : s → τ → K)) := by
    rw [Subtype.range_coe, hlo_136]
    exact (span_card_eq_top v x htop).ge
  let e : τ ≃ s := (Pi.basisFun K τ).indexEquiv (Module.Basis.mk hli h_mem_1482)
  have hmem : ∀ b, ∃ p : Σ m, Fin m → Fin r, p.1 < card τ ∧ iterated_derivation_coordinates v x p = (e b : τ → K) :=
    fun b => hs (e b).2
  choose p hp hpe using hmem
  refine ⟨fun b => (p b).1, fun b => (p b).2, hp, ?_⟩
  have hM : (Matrix.of fun b l => exists_eventual_affine_exponent (v ∘ (p b).2) (x l)) = Matrix.of fun b => (e b : τ → K) := by
    ext b l
    exact congrFun (hpe b) l
  rw [hM, ← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.linearIndependent_rows_iff_isUnit]
  exact hli.comp e e.injective

end w_arith.V.EffectiveHeightBounds.MatrixImplicationChain
