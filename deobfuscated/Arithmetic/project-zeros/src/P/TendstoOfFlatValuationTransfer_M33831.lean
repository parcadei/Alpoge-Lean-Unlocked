module

public import P.ExistsUniformValuationBoundOfIsAlgebra_M22201

@[expose] public section

open Finset

namespace Ari_102.FieldValuedPoint

variable {V V' : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)]

def tendsto_of_flat_valuation_transfer (V : Type) : (V → Unit) → ℚ := fun _ => 1

omit [Fintype V] [DecidableEq V] in
theorem one_ne_zero' : tendsto_of_flat_valuation_transfer V ≠ 0 :=
  fun h => by simpa [tendsto_of_flat_valuation_transfer] using congrFun h fun _ => ()

theorem based_comparison_of_product_expansion [Nonempty V] {A : Type} [Fintype A] [DecidableEq A]
    {S : (∀ v, X v) → ℚ}
    (α : A → ∀ v, X v → ℚ) (h : ∀ z, S z = ∑ a, ∏ v, α a v (z v)) :
    BasedComparisonFamily S (finite_product_integrality (A := A) (univ : Finset V)) := by
  rw [show S = ∑ a, fun x => ∏ v, α a v (x v) from
    funext fun z => by simp [h, Finset.sum_apply]]
  exact (BasedComparisonFamily.pol_100 (T := tendsto_of_flat_valuation_transfer V) fun a => BasedComparisonFamily.product_comparison_of_ne_zero (α a) one_ne_zero').trans
    (BasedComparisonFamily.sub' (fun _ x => x.1) fun z => by simp [exists_bounded_integer_kernel_generators, tendsto_of_flat_valuation_transfer])

theorem based_comparison_push_1 [Nonempty V] [Fintype V'] [DecidableEq V'] (h : V → V') :
    BasedComparisonFamily (push h (finite_product_integrality (A := Bool) (univ : Finset V)))
      (finite_product_integrality (A := Bool) (univ : Finset V')) := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  haveI : Nonempty V' := ⟨h v₀⟩
  refine based_comparison_of_product_expansion (fun b v' x => if ∀ v, h v = v' → x v = b then 1 else 0) fun z => ?_
  have key : ∀ b, (∀ v' v, h v = v' → z v' v = b) ↔ ∀ v, z (h v) v = b :=
    fun b => ⟨fun H v => H _ v rfl, fun H v' v wed_100 => wed_100 ▸ H v⟩
  simp only [push, finite_product_integrality, Fintype.prod_boole, key, mem_univ, true_implies]
  rw [sum_eq_single (z (h v₀) v₀) (fun b _ hb => if_neg fun H => hb (H v₀).symm) (by simp)]
  exact if_congr ⟨fun H v => H v v₀, fun H u v => (H u).trans (H v).symm⟩ rfl rfl

theorem span_power_product_bound (S T : (∀ v, X v) → ℚ) {n k : ℕ} (s : Finset (Fin n)) (hs : s.card = k) :
    BasedComparisonFamily (fun z : ∀ v, Fin n → X v =>
            (∏ i ∈ s, S fun v => z v i) * ∏ i ∈ sᶜ, T fun v => z v i)
      (exists_bounded_integer_kernel_generators (exists_uniform_valuation_bound_of_is_algebraic k S) (exists_uniform_valuation_bound_of_is_algebraic (n - k) T)) := by
  let eval_sum_smul_basis := (Fintype.equivFinOfCardEq ((Fintype.card_coe s).trans hs)).symm
  let aeval_tower_eq_eval_map := (Fintype.equivFinOfCardEq ((Fintype.card_coe sᶜ).trans
    (by rw [card_compl, Fintype.card_fin, hs]))).symm
  refine BasedComparisonFamily.sub' (fun v x => (fun j => x (eval_sum_smul_basis j), fun j => x (aeval_tower_eq_eval_map j))) fun z => ?_
  simp only [exists_bounded_integer_kernel_generators, exists_uniform_valuation_bound_of_is_algebraic]
  rw [← prod_coe_sort s, ← prod_coe_sort sᶜ]
  congr 1 <;> exact (Equiv.prod_comp _ _).symm

theorem product_comparison_family [Nonempty V] (S T : (∀ v, X v) → ℚ) (n : ℕ) :
    ∃ W : ℕ → (∀ v, Fin n → X v) → ℚ, exists_uniform_valuation_bound_of_is_algebraic n (S + T) = ∑ k ∈ range (n + 1), W k ∧ ∀ k,
      BasedComparisonFamily (W k) (exists_bounded_integer_kernel_generators (finite_product_integrality (A := powersetCard k (univ : Finset (Fin n))) univ)
        (exists_bounded_integer_kernel_generators (exists_uniform_valuation_bound_of_is_algebraic k S) (exists_uniform_valuation_bound_of_is_algebraic (n - k) T))) := by
  refine ⟨fun k => ∑ t : powersetCard k (univ : Finset (Fin n)), fun z =>
    (∏ i ∈ t.1, S fun v => z v i) * ∏ i ∈ t.1ᶜ, T fun v => z v i, ?_, fun k =>
    BasedComparisonFamily.pol_100 fun t => span_power_product_bound S T t.1 (mem_powersetCard.1 t.2).2⟩
  funext z
  simp only [exists_uniform_valuation_bound_of_is_algebraic, Pi.add_apply, Finset.sum_apply, prod_add, sum_powerset, card_univ,
    Fintype.card_fin, compl_eq_univ_sdiff]
  exact sum_congr rfl fun k _ => (sum_coe_sort _ _).symm

omit [Fintype V] in
theorem product_pair_eq_indicator {A : Type} [DecidableEq A] (u v : V) (z : V → A) :
    finite_product_integrality {u, v} z = if z u = z v then 1 else 0 := by
  by_cases h : z u = z v
  · simp [finite_product_integrality, h]
  · simp [finite_product_integrality, h, Ne.symm h]

omit [Fintype V] in
theorem edge_sum_eq_family_comparison {E : Type} [Fintype E] [DecidableEq E] (en : E → Bool → V) (A : E → Type)
    [∀ e, DecidableEq (A e)] :
    eval_section_eq_edge_sum en A =
      family_comparison_of_pointwise (X := fun e _ => A e) fun e => finite_product_integrality (A := A e) {en e false, en e true} := by
  funext z; simp only [eval_section_eq_edge_sum, family_comparison_of_pointwise, product_pair_eq_indicator, Fintype.prod_boole]

theorem nonpos_of_nonneg_mul_le {a c : ℝ} (h : ∀ n : ℕ, n * a ≤ c) : a ≤ 0 := by
  by_contra ha
  obtain ⟨n, hn⟩ := exists_nat_gt (c / a)
  exact (h n).not_gt ((div_lt_iff₀ (not_le.1 ha)).1 hn)

end Ari_102.FieldValuedPoint
