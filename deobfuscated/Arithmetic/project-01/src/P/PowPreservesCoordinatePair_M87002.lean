module
public import P.IteratedDerivationSucc_M07842

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.Neron_1.affine_function_field_condition

variable {L K : Type} [CommRing L] [CommRing K] [Algebra L K]

omit [CommRing L] [CommRing K] [Algebra L K] in
theorem degree_eq_head_add_tail {g : ℕ} (α : Fin (g + 1) →₀ ℕ) : α.degree = α 0 + α.tail.degree := by
  rw [Finsupp.degree_eq_sum, Finsupp.degree_eq_sum, Fin.sum_univ_succ]
  simp [Finsupp.tail_apply]

omit [CommRing L] [CommRing K] [Algebra L K] in
theorem degree_one_finsupp_eq_single {g : ℕ} {t : Fin g →₀ ℕ} (ht : t.degree = 1) :
    ∃ j, t = Finsupp.single j 1 := by
  have exc_101 : t ≠ 0 := by
    rintro rfl
    simp at ht
  obtain ⟨j, hj⟩ : ∃ j, t j ≠ 0 := by
    by_contra! h
    exact exc_101 (Finsupp.ext h)
  have hle : t j ≤ 1 := by
    rw [← ht, Finsupp.degree_eq_sum]
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  have h_loc_6107 : Finsupp.single j 1 ≤ t := by
    intro i
    rw [Finsupp.single_apply]
    split_ifs with h
    · subst h
      omega
    · exact Nat.zero_le _
  have exists_weighted_homogeneous_monic_relation : (t - Finsupp.single j 1).degree = 0 := by
    have := congrArg Finsupp.degree (add_tsub_cancel_of_le h_loc_6107)
    rw [map_add, Finsupp.degree_single, ht] at this
    omega
  refine ⟨j, ?_⟩
  rw [← add_tsub_cancel_of_le h_loc_6107, (Finsupp.degree_eq_zero_iff _).1 exists_weighted_homogeneous_monic_relation, add_zero]

theorem derivation_product_zero {g : ℕ} (D : Fin g → Derivation L K K) : ordered_multiindex_derivation D 0 = 1 := by
  simp [ordered_multiindex_derivation]

theorem pow_preserves_coordinate_pair (R : Subring K) (D : Derivation L K K) (hD : ∀ r ∈ R, D r ∈ R) (n : ℕ) :
    ∀ r ∈ R, ((D : K →ₗ[L] K) ^ n) r ∈ R := by
  induction n with
  | zero => intro r hr; simpa using hr
  | succ n ih =>
    intro r hr
    rw [pow_succ', Module.End.mul_apply]
    exact hD _ (ih r hr)

theorem iterated_derivation_mem (R : Subring K) {g : ℕ} (D : Fin g → Derivation L K K)
    (hD : ∀ j, ∀ r ∈ R, D j r ∈ R) (α : Fin g →₀ ℕ) : ∀ r ∈ R, ordered_multiindex_derivation D α r ∈ R := by
  induction g with
  | zero =>
    intro r hr
    have : α = 0 := Subsingleton.elim _ _
    rw [this, derivation_product_zero]
    exact hr
  | succ g ih =>
    intro r hr
    rw [iterated_derivation_succ_1, Module.End.mul_apply]
    exact pow_preserves_coordinate_pair R (D 0) (hD 0) _ _ (ih (fun i => D i.succ) (fun j => hD j.succ) α.tail r hr)

theorem derivation_pow_eq_zero_of_apply_eq_zero (D : Derivation L K K) {x : K} (hx : D x = 0) {n : ℕ} (hn : n ≠ 0) :
    ((D : K →ₗ[L] K) ^ n) x = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rw [pow_succ, Module.End.mul_apply, Derivation.coeFn_coe, hx, map_zero]

theorem iterated_derivation_constant_1 {g : ℕ} (D : Fin g → Derivation L K K) {x : K} (hx : ∀ j, D j x = 0)
    {α : Fin g →₀ ℕ} (hα : α ≠ 0) : ordered_multiindex_derivation D α x = 0 := by
  induction g with
  | zero => exact absurd (Subsingleton.elim α 0) hα
  | succ g ih =>
    rw [iterated_derivation_succ_1, Module.End.mul_apply]
    by_cases ht : α.tail = 0
    · rw [ht, derivation_product_zero, Module.End.one_apply]
      refine derivation_pow_eq_zero_of_apply_eq_zero _ (hx 0) fun h0 => hα ?_
      rw [← Finsupp.cons_tail α, h0, ht, Finsupp.cons_zero_zero]
    · rw [ih (fun i => D i.succ) (fun j => hx j.succ) ht, map_zero]

theorem iterated_derivation_single {g : ℕ} (D : Fin g → Derivation L K K) (x : K) (j : Fin g) :
    ordered_multiindex_derivation D (Finsupp.single j 1) x = D j x := by
  induction g with
  | zero => exact j.elim0
  | succ g ih =>
    refine Fin.cases ?_ (fun j' => ?_) j
    · rw [← Finsupp.cons_zero_eq_single_zero, iterated_derivation_succ_1, Finsupp.cons_zero, Finsupp.tail_cons,
        derivation_product_zero, Module.End.mul_apply, Module.End.one_apply, pow_one, Derivation.coeFn_coe]
    · rw [← Finsupp.cons_zero_single_eq_single_succ, iterated_derivation_succ_1, Finsupp.cons_zero, Finsupp.tail_cons,
        pow_zero, one_mul, ih (fun i => D i.succ) j']

theorem iterated_derivation_eq_zero_of_degree_ge_two {g : ℕ} (D : Fin g → Derivation L K K) {x : K}
    (hx : ∀ j k, D k (D j x) = 0) {α : Fin g →₀ ℕ} (hα : 2 ≤ α.degree) : ordered_multiindex_derivation D α x = 0 := by
  induction g with
  | zero =>
    rw [Subsingleton.elim α 0] at hα
    simp at hα
  | succ g ih =>
    rw [iterated_derivation_succ_1, Module.End.mul_apply]
    rw [degree_eq_head_add_tail] at hα
    rcases Nat.lt_or_ge α.tail.degree 2 with h | h
    · interval_cases htd : α.tail.degree
      · rw [(Finsupp.degree_eq_zero_iff _).1 htd, derivation_product_zero, Module.End.one_apply]
        obtain ⟨m, hm⟩ : ∃ m, α 0 = m + 1 := ⟨α 0 - 1, by omega⟩
        rw [hm, pow_succ, Module.End.mul_apply]
        exact derivation_pow_eq_zero_of_apply_eq_zero _ (hx 0 0) (by omega)
      · obtain ⟨j, hj⟩ := degree_one_finsupp_eq_single htd
        rw [hj, iterated_derivation_single]
        exact derivation_pow_eq_zero_of_apply_eq_zero _ (hx j.succ 0) (by omega)
    · rw [ih (fun i => D i.succ) (fun j k => hx j.succ k.succ) h, map_zero]

end w_arith.AbelianHeights_1.Neron_1.affine_function_field_condition
