module
public import P.ValEqHomOfMem_M20902

@[expose] public section

noncomputable section
namespace w_arith.V.number_field_polynomial_2.is_independent_mod_prime
open Matrix Height w_arith.V.EffectiveForm_1 w_arith.V.weighted_order_bound
open Fintype (card)

private theorem scale_zero_of_scale_two {F : Type} [Field F] {𝒢 : Germ F} {a X L : ℕ} (h : 𝒢.ArithmeticScaleConditions a X L 2) : 𝒢.ArithmeticScaleConditions a X L 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1, h2, h3, fun H hH hS => h4 H hH ?_⟩
  obtain ⟨hd, hn⟩ := hS
  have log_height_le_of_size_bound : size (L + submodule_dimension_bound_of_span a 0) ≤ size (L + submodule_dimension_bound_of_span a 2) :=
    PolynomialSubstitution_25.polynomial_size_bounds_mono_2 (Nat.add_le_add_left (PolynomialSubstitution_25.genus_bound_mono a (by norm_num)) L)
  exact ⟨hd.trans log_height_le_of_size_bound, hn.trans (Nat.pow_le_pow_right (by omega) log_height_le_of_size_bound)⟩

open MvPolynomial in
private theorem coefficient_height_add_le {σ : Type} (P Q : MvPolynomial σ ℤ) :
    exists_symplectic_action_with_shift.IntegralPolynomialModel_1.coefficient_height (P + Q) ≤ exists_symplectic_action_with_shift.IntegralPolynomialModel_1.coefficient_height P + exists_symplectic_action_with_shift.IntegralPolynomialModel_1.coefficient_height Q := by
  classical
  have key : ∀ (R : MvPolynomial σ ℤ) (S : Finset (σ →₀ ℕ)), R.support ⊆ S →
      exists_symplectic_action_with_shift.IntegralPolynomialModel_1.coefficient_height R = ∑ m ∈ S, (R.coeff m).natAbs := fun R S hS =>
    Finset.sum_subset hS fun m _ hm => by rw [mem_support_iff, not_not] at hm; rw [hm, Int.natAbs_zero]
  rw [key _ _ (support_add (p := P) (q := Q)), key P _ Finset.subset_union_left,
    key Q _ Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ => by simpa using Int.natAbs_add_le (P.coeff m) (Q.coeff m)

open MvPolynomial in
private theorem trilinear_sum_complexity_bound {κ : Type} [Fintype κ] {X L : ℕ} (hX : 2 ≤ X) (hL : 1 ≤ L) (hκ : card κ ≤ 2 ^ L) :
    exists_symplectic_action_with_shift.IntegralPolynomialModel_1.projective_point_field_condition X (size L) (∑ i : κ, MvPolynomial.X (Sum.inl i) * MvPolynomial.X (Sum.inr (Sum.inl i)) * MvPolynomial.X (Sum.inr (Sum.inr i)) :
      MvPolynomial (κ ⊕ κ ⊕ κ) ℤ) := by
  classical
  have h4 : 4 ≤ size L := PolynomialSubstitution_25.polynomial_size_bounds_mono_2 hL
  constructor
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_)
    refine (totalDegree_mul _ _).trans ?_
    refine (Nat.add_le_add_right (totalDegree_mul _ _) _).trans ?_
    simp only [totalDegree_X]
    omega
  · have h_loc_5629 : ∀ i : κ, exists_symplectic_action_with_shift.IntegralPolynomialModel_1.coefficient_height (MvPolynomial.X (Sum.inl i) * MvPolynomial.X (Sum.inr (Sum.inl i)) * MvPolynomial.X (Sum.inr (Sum.inr i)) :
        MvPolynomial (κ ⊕ κ ⊕ κ) ℤ) ≤ 1 := by
      intro i
      simp only [MvPolynomial.X, monomial_mul_monomial, mul_one]
      unfold exists_symplectic_action_with_shift.IntegralPolynomialModel_1.coefficient_height
      rw [support_monomial]
      split_ifs <;> simp [coeff_monomial]
    have hsum : ∀ s : Finset κ, exists_symplectic_action_with_shift.IntegralPolynomialModel_1.coefficient_height (∑ i ∈ s, MvPolynomial.X (Sum.inl i) * MvPolynomial.X (Sum.inr (Sum.inl i)) *
        MvPolynomial.X (Sum.inr (Sum.inr i)) : MvPolynomial (κ ⊕ κ ⊕ κ) ℤ) ≤ s.card := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [exists_symplectic_action_with_shift.IntegralPolynomialModel_1.coefficient_height]
      | insert j s hj ih =>
        rw [Finset.sum_insert hj, Finset.card_insert_of_notMem hj]
        exact (coefficient_height_add_le _ _).trans (by have := h_loc_5629 j; omega)
    have h_le_610 : L ≤ size L := by
      unfold size
      exact (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_right (by norm_num) (Nat.lt_two_pow_self).le)
    calc exists_symplectic_action_with_shift.IntegralPolynomialModel_1.coefficient_height _ ≤ (Finset.univ : Finset κ).card := hsum _
      _ = card κ := Finset.card_univ
      _ ≤ 2 ^ L := hκ
      _ ≤ X ^ L := Nat.pow_le_pow_left hX L
      _ ≤ X ^ size L := Nat.pow_le_pow_right (by omega) h_le_610

theorem derivation_scale_estimate_1 (h_loc_8440 : absolute_value_integral_condition) {F : Type} [Field F] [CharZero F] {𝒢 : Germ F} {a X L : ℕ} {κ : Type}
    [Fintype κ] (t g : κ → 𝒢.K) (d : Derivation ℚ 𝒢.K 𝒢.K) (hR : 𝒢.ArithmeticScaleConditions a X L 2) (hκ : 3 * card κ ≤ 2 ^ a)
    (ht : ∀ i, 𝒢.EquivariantDomainMap X L (t i)) (hg : ∀ i, 𝒢.EquivariantDomainMap X L (g i)) (hd : ∀ i, 𝒢.EquivariantDomainMap X L (d (𝒢.T i))) :
    𝒢.EquivariantDomainMap X (L + submodule_dimension_bound_of_span a 3) (reflected_polynomial_derivation_bound t g d) := by
  classical
  obtain ⟨hsa, h_ne_zero_72, hX, -⟩ := id hR
  have h_loc_23921 := h_loc_8440 F 𝒢 a X L
  have hc1 : 1 ≤ submodule_dimension_bound_of_span a 2 := PolynomialSubstitution_25.one_le_one_add_log_discr_1 a 2
  set L₁ := L + submodule_dimension_bound_of_span a 2 with hL₁
  let y : κ ⊕ κ ⊕ κ → 𝒢.K := Sum.elim g (Sum.elim (fun i => d (t i)) fun i => (t i)⁻¹)
  have hy : ∀ l, 𝒢.EquivariantDomainMap X L₁ (y l) := by
    rintro (i | i | i)
    · exact PolynomialSubstitution_25.equivariant_domain_map_mono_1 (by omega) le_rfl (by omega) (hg i)
    · exact h_loc_23921.2.2.2.2.2.1 (t i) d hR (ht i) hd
    ·
      exact PolynomialSubstitution_25.equivariant_domain_map_mono_1 (by omega) le_rfl (by omega) (h_loc_23921.2.2.2.2.1 (t i) (scale_zero_of_scale_two hR) (ht i)).2
  have hcard : card (κ ⊕ κ ⊕ κ) ≤ 2 ^ a := by simp only [Fintype.card_sum]; omega
  have h_loc_13632 : card κ ≤ 2 ^ L₁ := (by omega : card κ ≤ 2 ^ a).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hP := (h_loc_8440 F 𝒢 a X L₁).2.2.2.1 (κ ⊕ κ ⊕ κ) y _ hsa (by omega) hX hcard hy
    (trilinear_sum_complexity_bound hX (by omega) h_loc_13632)
  have heq : MvPolynomial.aeval y (∑ i : κ, MvPolynomial.X (Sum.inl i) * MvPolynomial.X (Sum.inr (Sum.inl i)) *
      MvPolynomial.X (Sum.inr (Sum.inr i)) : MvPolynomial (κ ⊕ κ ⊕ κ) ℤ) = reflected_polynomial_derivation_bound t g d := by
    simp [reflected_polynomial_derivation_bound, y, div_eq_mul_inv, mul_assoc]
  rw [heq] at hP
  have h_loc_3226 : submodule_dimension_bound_of_span a 2 + submodule_dimension_bound_of_span a 1 ≤ submodule_dimension_bound_of_span a 3 := PolynomialSubstitution_25.genus_bound_add_le_1 a 2 1
  exact PolynomialSubstitution_25.equivariant_domain_map_mono_1 (by omega) le_rfl (by omega) hP

theorem row_submatrix_eq_selector_mul {m m' n : Type} [Fintype m] [DecidableEq m] (M : Matrix m n ℚ) (σ : m' → m) :
    M.submatrix σ id = (Matrix.of fun y i => if i = σ y then (1 : ℚ) else 0) * M := by
  ext y l
  simp [Matrix.mul_apply]

theorem rational_matrix_bound_reindex_1 (h_loc_23519 : rational_matrix_bound_transfer_and_empty_rows) {ι ι' κ β : Type} [Fintype κ] [Fintype β] [DecidableEq β] (e : ι' ≃ ι)
    {x : ι → ℚ} {V : Matrix κ ι ℚ} {U : Matrix β ι ℚ} {G : ℝ} (h : rational_matrix_bound_3 x V U G) :
    rational_matrix_bound_3 (x ∘ e) (V.submatrix id e) (U.submatrix id e) G := by
  classical
  have hx : (x ∘ e) ∘ e.symm = x := by funext l; simp
  refine h_loc_23519.1 ι ι' κ κ β β (x ∘ e) e.symm V U (V.submatrix id e) (U.submatrix id e) 1 0 1 (Equiv.refl β) G G
    le_rfl ?_ ?_ (by simp) (by rw [hx]; exact h)
  · ext k l; simp
  · ext k l; simp

theorem linear_independence_reindex {𝒢 : Germ ℚ} {a X L : ℕ} {J : ℝ} {ι ι' β : Type} [Fintype ι] [Fintype ι'] [Fintype β]
    [DecidableEq β] {r : ℕ} {f : ι → 𝒢.K} {v : Fin r → Derivation ℚ 𝒢.K 𝒢.K} {u : β → Derivation ℚ 𝒢.K 𝒢.K}
    (e : ι' ≃ ι) (h : 𝒢.matrix_independence_condition_6 a X L J f v u) : 𝒢.matrix_independence_condition_6 a X L J (f ∘ e) v u := by
  obtain ⟨⟨⟨hcard, hreg⟩, hsum⟩, hind, hB, hinv⟩ := h
  refine ⟨⟨⟨(Fintype.card_congr e).le.trans hcard, fun l => hreg (e l)⟩, ?_⟩, ?_, hB, hinv⟩
  · rw [show (∑ l : ι', Height.logHeight₁ (𝒢.z.val ((f ∘ e) l))) = ∑ l : ι, Height.logHeight₁ (𝒢.z.val (f l)) from
      Equiv.sum_comp e fun l => Height.logHeight₁ (𝒢.z.val (f l))]
    exact hsum
  · have exists_det_difference_representation : LinearMap.ker (LinearMap.funLeft ℚ ℚ e) = ⊥ :=
      LinearMap.ker_eq_bot.2 (LinearMap.funLeft_injective_of_surjective ℚ ℚ e e.surjective)
    exact hind.map' (LinearMap.funLeft ℚ ℚ e) exists_det_difference_representation

end w_arith.V.number_field_polynomial_2.is_independent_mod_prime
