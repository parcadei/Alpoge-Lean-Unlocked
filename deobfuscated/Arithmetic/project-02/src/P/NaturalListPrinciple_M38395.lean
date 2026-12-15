import P.CMFieldProperties_M94889

namespace w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility.FiniteGroupActions
open w_arith.PolynomialLinearAlgebra_1.Order w_arith.PolynomialLinearAlgebra_1.FiniteGroupBounds

section
variable {d : ℕ}

private def index_path (p q : Fin d) (k : ℕ) : List (Fin d) := (List.replicate k [p, q]).flatten

private lemma alternating_word_compatible {p q : Fin d} (h : p ≠ q) (k : ℕ) :
    CompatibleValuationFamily (index_path p q k) ∧ CompatibleValuationFamily (q :: index_path p q k) := by
  induction k with
  | zero => exact ⟨List.IsChain.nil, List.IsChain.singleton _⟩
  | succ k ih =>
    have hs : index_path p q (k + 1) = p :: q :: index_path p q k := by
      simp [index_path, List.replicate_succ]
    have h1 : CompatibleValuationFamily (p :: q :: index_path p q k) := List.IsChain.cons_cons h ih.2
    rw [hs]
    exact ⟨h1, List.IsChain.cons_cons (Ne.symm h) h1⟩

private lemma alternating_word_product_eq_pow (p q : Fin d) (k : ℕ) :
    exists_eventual_affine_exponent (index_path p q k) = (gen p * gen q) ^ k := by
  induction k with
  | zero => simp [index_path, exists_eventual_affine_exponent]
  | succ k ih =>
    rw [pow_succ', ← ih]
    simp [index_path, exists_eventual_affine_exponent, List.replicate_succ, mul_assoc]

private lemma generator_product_infinite_order (exists_bounded_lattice_generators_1 : BoundedIntegralPolynomialData) {p q : Fin d} (h : p ≠ q) :
    ¬IsOfFinOrder (gen p * gen q) := by
  rw [isOfFinOrder_iff_pow_eq_one]
  rintro ⟨k, hk, val_151⟩
  have hl := (exists_bounded_lattice_generators_1 d 1).unique ⟨(alternating_word_compatible h k).1, (alternating_word_product_eq_pow p q k).trans val_151⟩
    ⟨List.IsChain.nil, by simp [exists_eventual_affine_exponent]⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  simp [index_path, List.replicate_succ] at hl

end

theorem natural_list_principle : existence_condition_10 := by
  intro differential_membership_iff d V _ _ ε S v p hp q hq hpq hεp h_le_3146 nonvanishing_on_closed_ball_of_frequently
  have W := differential_membership_iff.compatibility_condition_15 d V ε v
  have hgen : ∀ i, ε i = s(v, v) → paired_branch_step ε v (gen i) = v ∧ exists_real_invertible_intertwiner ε v (gen i) = gen i := by
    intro i hi
    rw [(W.2.2.2.1 i).1, (W.2.2.2.1 i).2, hi]
    simp [FiniteGroupBounds.flat_condition_transpose]
  set x : Order.DirectionalValuationData (d + 2) := gen p * gen q with hx
  have hxv : paired_branch_step ε v x = v ∧ exists_real_invertible_intertwiner ε v x = x := by
    rw [hx, ((W.2.2.2.2 (gen p)).1 (gen q)).1, ((W.2.2.2.2 (gen p)).1 (gen q)).2, (hgen p hεp).1,
      (hgen p hεp).2, (hgen q h_le_3146).1, (hgen q h_le_3146).2]
    exact ⟨rfl, rfl⟩
  have ten_101 : ∀ k : ℕ, paired_branch_step ε v (x ^ k) = v ∧ exists_real_invertible_intertwiner ε v (x ^ k) = x ^ k := by
    intro k
    induction k with
    | zero => simp [W.2.1, W.2.2.1]
    | succ k ih =>
      rw [pow_succ, ((W.2.2.2.2 (x ^ k)).1 x).1, ((W.2.2.2.2 (x ^ k)).1 x).2, ih.1, ih.2, hxv.1, hxv.2]
      exact ⟨rfl, rfl⟩
  have hxS : x ∈ fg_adjoin_and_is_transcendence_basis S :=
    Subgroup.mul_mem _ (Subgroup.subset_closure ⟨p, hp, rfl⟩) (Subgroup.subset_closure ⟨q, hq, rfl⟩)
  obtain ⟨N, hN, hN1⟩ := nonvanishing_on_closed_ball_of_frequently
  have h_loc_15339 : paired_branch_step ε v (card_le_of_derivative_lower_bound S ^ N) = v := by
    rw [← (W.2.2.2.2 (card_le_of_derivative_lower_bound S ^ N)).2.1, hN1, W.2.1]
  set f : ℤ → Order.DirectionalValuationData (d + 2) := fun n => exists_real_invertible_intertwiner ε v (card_le_of_derivative_lower_bound S ^ n) with hf
  have hper : Function.Periodic f N := by
    intro n
    simp only [hf]
    rw [add_comm n, zpow_add, zpow_natCast, ((W.2.2.2.2 (card_le_of_derivative_lower_bound S ^ N)).1 _).2, hN1, h_loc_15339, one_mul]
  have hsub : Set.range (fun k : ℕ => x ^ k) ⊆ f '' Set.Ico 0 N := by
    rintro _ ⟨k, rfl⟩
    have hoff : ¬uniform_polynomial_criterion ε S v (x ^ k) := fun hoff =>
      ((differential_membership_iff.chain d V ε S v).2 (x ^ k) (Subgroup.pow_mem _ hxS k) hoff).1 ⟨N, hN, hN1⟩
    simp only [uniform_polynomial_criterion, not_forall, not_not] at hoff
    obtain ⟨n, hn⟩ := hoff
    obtain ⟨m, hm, hfm⟩ := hper.exists_mem_Ico₀ (by exact_mod_cast hN) n
    exact ⟨m, hm, by rw [← hfm, hf]; simp only; rw [← hn, (ten_101 k).2]⟩
  have hinj : Function.Injective fun k : ℕ => x ^ k :=
    injective_pow_iff_not_isOfFinOrder.2 (generator_product_infinite_order differential_membership_iff.normalForm hpq)
  exact Set.infinite_range_of_injective hinj (((Set.finite_Ico 0 (N : ℤ)).image f).subset hsub)

end w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility.FiniteGroupActions
