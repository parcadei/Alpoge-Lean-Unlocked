module

public import P.ExistsUniformValuationBoundOfIsAlgebra_M22201

@[expose] public section

open Finset

namespace Ari_102.FieldValuedPoint

variable {V V' : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]

def tendsto_of_flat_valuation_transfer (V : Type) : (V → Unit) → ℚ := fun _ => 1

omit [Fintype V] [DecidableEq V] in
theorem one_ne_zero' : tendsto_of_flat_valuation_transfer V ≠ 0 := fun h => by simpa [tendsto_of_flat_valuation_transfer] using congrFun h fun _ => ()

theorem based_comparison_of_product_expansion [Nonempty V] {A : Type} [Fintype A] [DecidableEq A] {S : (∀ v, X v) → ℚ}
    (α : A → ∀ v, X v → ℚ) (h : ∀ z, S z = ∑ a, ∏ v, α a v (z v)) :
    BasedComparisonFamily S (finite_product_integrality (A := A) (univ : Finset V)) := by
  have hS : S = ∑ a, fun z : ∀ v, X v => ∏ v, α a v (z v) := funext fun z => by simp [h]
  rw [hS]
  refine (BasedComparisonFamily.pol_100 fun a => BasedComparisonFamily.product_comparison_of_ne_zero (α a) (one_ne_zero' (V := V))).trans ?_
  exact BasedComparisonFamily.sub' (fun _ x => x.1) fun x => by simp [exists_bounded_integer_kernel_generators, tendsto_of_flat_valuation_transfer]

theorem based_comparison_push_1 [Nonempty V] [Fintype V'] [DecidableEq V'] (h : V → V') :
    BasedComparisonFamily (push h (finite_product_integrality (A := Bool) (univ : Finset V))) (finite_product_integrality (A := Bool) (univ : Finset V')) := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have : Nonempty V' := ⟨h v₀⟩
  refine based_comparison_of_product_expansion (fun b v' x => if ∀ v, h v = v' → x v = b then 1 else 0) fun z => ?_
  have key : ∀ b : Bool, (∀ v' v, h v = v' → z v' v = b) ↔ ∀ v, z (h v) v = b :=
    fun b => ⟨fun H v => H _ v rfl, fun H v' v wed_100 => wed_100 ▸ H v⟩
  simp only [Fintype.prod_boole, key, push, finite_product_integrality, mem_univ, forall_const]
  rw [Fintype.sum_eq_single (z (h v₀) v₀)]
  · exact if_congr ⟨fun H v => H v v₀, fun H u v => (H u).trans (H v).symm⟩ rfl rfl
  · exact fun b hb => ite_eq_right fun H => hb (H v₀).symm

theorem span_power_product_bound (S T : (∀ v, X v) → ℚ) {n k : ℕ} (s : Finset (Fin n)) (hs : s.card = k) :
    BasedComparisonFamily (fun z : ∀ v, Fin n → X v => (∏ i ∈ s, S fun v => z v i) * ∏ i ∈ sᶜ, T fun v => z v i)
      (exists_bounded_integer_kernel_generators (exists_uniform_valuation_bound_of_is_algebraic k S) (exists_uniform_valuation_bound_of_is_algebraic (n - k) T)) := by
  have hc : sᶜ.card = n - k := by rw [card_compl, Fintype.card_fin, hs]
  refine BasedComparisonFamily.sub' (fun _ x => (fun j => x ((s.equivFinOfCardEq hs).symm j),
    fun j => x ((sᶜ.equivFinOfCardEq hc).symm j))) fun z => ?_
  simp only [exists_bounded_integer_kernel_generators, exists_uniform_valuation_bound_of_is_algebraic]
  rw [← prod_coe_sort s, ← prod_coe_sort sᶜ, ← (s.equivFinOfCardEq hs).symm.prod_comp,
    ← (sᶜ.equivFinOfCardEq hc).symm.prod_comp]

theorem product_comparison_family [Nonempty V] (S T : (∀ v, X v) → ℚ) (n : ℕ) :
    ∃ W : ℕ → (∀ v, Fin n → X v) → ℚ, exists_uniform_valuation_bound_of_is_algebraic n (S + T) = ∑ k ∈ range (n + 1), W k ∧ ∀ k,
      BasedComparisonFamily (W k) (exists_bounded_integer_kernel_generators (finite_product_integrality (A := powersetCard k (univ : Finset (Fin n))) univ) (exists_bounded_integer_kernel_generators (exists_uniform_valuation_bound_of_is_algebraic k S) (exists_uniform_valuation_bound_of_is_algebraic (n - k) T))) := by
  refine ⟨fun k => ∑ s : powersetCard k (univ : Finset (Fin n)),
    fun z => (∏ i ∈ s.1, S fun v => z v i) * ∏ i ∈ s.1ᶜ, T fun v => z v i, funext fun z => ?_,
    fun k => BasedComparisonFamily.pol_100 fun s => span_power_product_bound S T s.1 (mem_powersetCard.1 s.2).2⟩
  simp only [exists_uniform_valuation_bound_of_is_algebraic, Pi.add_apply, Finset.sum_apply]
  rw [prod_add, sum_powerset, card_univ, Fintype.card_fin]
  refine sum_congr rfl fun k _ => ?_
  rw [← sum_coe_sort]
  simp only [compl_eq_univ_sdiff]

omit [Fintype V] in
theorem product_pair_eq_indicator {A : Type} [DecidableEq A] (u v : V) (z : V → A) :
    finite_product_integrality {u, v} z = if z u = z v then 1 else 0 := by
  refine if_congr ?_ rfl rfl
  simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq, true_and, and_true]
  exact ⟨fun H => H.1, fun H => ⟨H, H.symm⟩⟩

omit [Fintype V] in
theorem edge_sum_eq_family_comparison {E : Type} [Fintype E] [DecidableEq E] (en : E → Bool → V) (A : E → Type)
    [∀ e, DecidableEq (A e)] :
    eval_section_eq_edge_sum en A = family_comparison_of_pointwise (X := fun e _ => A e) fun e => finite_product_integrality (A := A e) {en e false, en e true} := by
  funext z
  simp only [eval_section_eq_edge_sum, family_comparison_of_pointwise, product_pair_eq_indicator, Fintype.prod_boole]

theorem nonpos_of_nonneg_mul_le {a c : ℝ} (h : ∀ n : ℕ, n * a ≤ c) : a ≤ 0 := by
  by_contra ha
  obtain ⟨n, hn⟩ := exists_nat_gt (c / a)
  exact absurd (h n) (not_le.2 ((div_lt_iff₀ (not_le.1 ha)).1 hn))

end Ari_102.FieldValuedPoint
