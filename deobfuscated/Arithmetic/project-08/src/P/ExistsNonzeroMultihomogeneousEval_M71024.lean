module

public import P.DimensionDegreeBound_M83363

public section

namespace Corollaries_1.ArithmeticHeights_1

open NumberField Module MvPolynomial Corollaries_1.DifferentialMatrixModel w_arith.V.EffectiveForm_1

private lemma sum_nat_abs_coeff_eq_sum_support {σ : Type} (P : MvPolynomial σ ℤ)
    {s : Finset (σ →₀ ℕ)} (h : P.support ⊆ s) :
    ∑ a ∈ s, (P.coeff a).natAbs = ∑ a ∈ P.support, (P.coeff a).natAbs :=
  (Finset.sum_subset h fun a _ ha => by simp [notMem_support_iff.mp ha]).symm

private lemma sum_nat_abs_coeff_add_le {σ : Type} (P Q : MvPolynomial σ ℤ) :
    ∑ a ∈ (P + Q).support, ((P + Q).coeff a).natAbs ≤
      ∑ a ∈ P.support, (P.coeff a).natAbs + ∑ a ∈ Q.support, (Q.coeff a).natAbs := by
  classical
  rw [← sum_nat_abs_coeff_eq_sum_support P (Finset.subset_union_left (s₂ := Q.support)),
    ← sum_nat_abs_coeff_eq_sum_support Q (Finset.subset_union_right (s₁ := P.support)),
    ← sum_nat_abs_coeff_eq_sum_support (P + Q) support_add, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by simpa using Int.natAbs_add_le (P.coeff a) (Q.coeff a)

private lemma sum_nat_abs_coeff_variable {σ : Type} (i : σ) :
    ∑ a ∈ (X i : MvPolynomial σ ℤ).support, ((X i : MvPolynomial σ ℤ).coeff a).natAbs = 1 := by
  classical
  simp [support_X, coeff_X]

private lemma coeff_norm_sum_neg {σ : Type} (P : MvPolynomial σ ℤ) :
    ∑ a ∈ (-P).support, ((-P).coeff a).natAbs = ∑ a ∈ P.support, (P.coeff a).natAbs := by
  simp [support_neg]

private abbrev coordinate_index_1 (M : ℕ) : Type :=
  ((Fin M ⊕ Fin M) ⊕ (Fin M × Fin M ⊕ Fin M × Fin M)) ⊕ Unit ⊕ Fin M

private noncomputable def coordinate_difference_add_variable {M : ℕ} (a : Fin M) : MvPolynomial (coordinate_index_1 M) ℤ :=
  X (.inr (.inr a)) - X (.inr (.inl ())) + X (.inl (.inl (.inl a)))

private lemma coordinate_polynomial_bounded_1 {M g : ℕ} (hg : 2 ≤ g) (a : Fin M) :
    Bounded_1 g (coordinate_difference_add_variable a) := by
  refine ⟨?_, ?_⟩
  · refine (totalDegree_add _ _).trans
      (max_le ((totalDegree_sub _ _).trans (max_le ?_ ?_)) ?_) <;>
      simp only [totalDegree_X] <;> omega
  · calc _ ≤ 3 := by
          refine (sum_nat_abs_coeff_add_le _ _).trans ?_
          rw [sub_eq_add_neg]
          refine (Nat.add_le_add_right (sum_nat_abs_coeff_add_le _ _) _).trans ?_
          simp only [coeff_norm_sum_neg, sum_nat_abs_coeff_variable]
          norm_num
      _ ≤ 2 ^ 2 := by norm_num
      _ ≤ 2 ^ g := Nat.pow_le_pow_right two_pos hg

private lemma witt_coordinate_lift_compatibility {K : Type} [Field K] {M : ℕ} (e e' : Fin M → K) (x : K) :
    polynomial_direction_condition_2 coordinate_difference_add_variable (pair_product_coordinates e e') (witt_coordinate_lift_of_vector_1 e x) fun _ _ => 1 := by
  refine ⟨fun a => ?_, ?_, fun _ _ => by simp, fun _ a => ?_⟩
  · simp [coordinate_difference_add_variable, pair_product_coordinates, witt_coordinate_lift_of_vector_1]
  · convert one_ne_zero (α := K)
    convert Matrix.det_one (n := Fin M) (R := K)
    ext i j
    simp [coordinate_difference_add_variable, pderiv_X, Pi.single_apply, Matrix.one_apply]
  · simp [coordinate_difference_add_variable, pderiv_X, Pi.single_apply]

private lemma exists_nonzero_multihomogeneous_eval {K : Type} [Field K] {N : ℕ} {S : Set K}
    (hS : (N : ℕ∞) < S.encard) (H : MvPolynomial Unit K) (hH : H ≠ 0) (exists_weighted_homogeneous_monic_relation : H.totalDegree ≤ N) :
    ∃ x ∈ S, eval (fun _ => x) H ≠ 0 := by
  obtain ⟨S', h_subset_6, hS'⟩ := Set.exists_subset_encard_eq (Order.add_one_le_of_lt hS)
  have hfin : S'.Finite := Set.finite_of_encard_eq_coe hS'
  by_contra! h
  refine hH (eq_zero_of_eval_zero_at_prod_finset H (fun _ => hfin.toFinset) (fun _ => ?_)
    fun y hy => ?_)
  · have hcard : hfin.toFinset.card = N + 1 := by
      rw [← Nat.cast_inj (R := ℕ∞), ← Set.Finite.encard_eq_coe_toFinset_card, hS']
      rfl
    rw [hcard]
    exact Nat.lt_succ_of_le ((degreeOf_le_totalDegree H _).trans exists_weighted_homogeneous_monic_relation)
  · have hy' : y = fun _ => y () := funext fun _ => rfl
    rw [hy']
    exact h _ (h_subset_6 ((Set.Finite.mem_toFinset hfin).mp (hy ())))

theorem finite_field_family_property_1 : local_valuation_property := by
  intro G g M K _ _ e e' T hG hg hK hT
  classical
  set S := T \ Set.range e with h_loc_17124
  have hrange : (Set.range e).encard ≤ M := by
    have : Set.range e = ((Finset.univ.image e : Finset K) : Set K) := by simp
    rw [this, Set.encard_coe_eq_coe_finsetCard, Nat.cast_le]
    exact Finset.card_image_le.trans (by simp)
  have hS : ((G g : ℕ) : ℕ∞) < S.encard := by
    by_contra! h
    have : T.encard ≤ ((G g + M : ℕ) : ℕ∞) := by
      calc T.encard ≤ (S ∪ Set.range e).encard := Set.encard_le_encard (by simp [h_loc_17124])
        _ ≤ S.encard + (Set.range e).encard := Set.encard_union_le _ _
        _ ≤ _ := by push_cast; exact add_le_add h hrange
    exact absurd hT (not_lt.mpr this)
  obtain ⟨p, hp, h_loc_18716⟩ := hG g _ Unit (Fin M) coordinate_difference_add_variable
    (by simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_prod, Fintype.card_unit]
        nlinarith)
    (fun a => coordinate_polynomial_bounded_1 (by nlinarith) a) K hK (pair_product_coordinates e e')
    ((fun x => (witt_coordinate_lift_of_vector_1 e x, fun _ _ => (1 : K))) '' S)
    (by rintro _ ⟨x, _, rfl⟩; exact witt_coordinate_lift_compatibility e e' x)
    (fun H hH exists_weighted_homogeneous_monic_relation => by
      obtain ⟨x, hx, eva_108⟩ := exists_nonzero_multihomogeneous_eval hS H hH exists_weighted_homogeneous_monic_relation
      exact ⟨_, ⟨x, hx, rfl⟩, eva_108⟩)
  obtain ⟨x, ⟨h_loc_6446, hxe⟩, rfl⟩ := hp
  exact ⟨x, h_loc_6446, fun a h => hxe ⟨a, h.symm⟩, h_loc_18716⟩

end Corollaries_1.ArithmeticHeights_1
