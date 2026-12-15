import P.ModelLiftingPrinciples_M96740
import P.LiftUnique_M45434
import P.FiniteNormConditionHolds_M40785

namespace w_arith.PolynomialLinearAlgebra_1.BoxMeasureSpace.GroupProduct

open w_arith.PolynomialLinearAlgebra_1.Order w_arith.PolynomialLinearAlgebra_1.FiniteGroupBounds Equiv

variable {d : ℕ}

theorem compatible_lift_unique_1 {π : Perm (Fin d)} {φ φ' : MulAut (DirectionalValuationData d)} (h : CompatibleReductionLift π φ) (h' : CompatibleReductionLift π φ') :
    φ = φ' := by
  have : φ.toMonoidHom = φ'.toMonoidHom := PresentedGroup.ext fun i => (h i).trans (h' i).symm
  exact MulEquiv.ext fun g => DFunLike.congr_fun this g

theorem compatible_reduction_lift_one : CompatibleReductionLift (1 : Perm (Fin d)) 1 := by
  intro p
  have : (Finset.univ.filter fun q => (1 : Perm (Fin d)) p < q ∧ (1 : Perm (Fin d))⁻¹ q < p) = ∅ :=
    Finset.filter_eq_empty_iff.2 fun q _ h => lt_asymm h.1 (by simpa using h.2)
  rw [this]
  simp [card_le_of_derivative_lower_bound, exists_eventual_affine_exponent]

private theorem lt_of_swap_lt {a b x y : Fin d} (hab : (b : ℕ) = a + 1) (h : swap a b x < swap a b y)
    (eva_108 : ¬(x = b ∧ y = a)) : x < y := by
  rw [swap_apply_def, swap_apply_def] at h
  split_ifs at h <;> simp only [Fin.lt_def, Fin.ext_iff] at * <;> omega

private theorem permutation_map_list (π : Perm (Fin d)) : ∃ φ : MulAut (DirectionalValuationData d), CompatibleReductionLift π φ ∧
    ∀ P : Finset (Fin d), (∀ p ∈ P, ∀ q ∉ P, q < p → π q < π p) →
      φ (card_le_of_derivative_lower_bound P) = card_le_of_derivative_lower_bound (P.map π.toEmbedding) := by
  refine finite_norm_condition_holds_1 d (fun π => ∃ φ : MulAut (DirectionalValuationData d), CompatibleReductionLift π φ ∧
    ∀ P : Finset (Fin d), (∀ p ∈ P, ∀ q ∉ P, q < p → π q < π p) →
      φ (card_le_of_derivative_lower_bound P) = card_le_of_derivative_lower_bound (P.map π.toEmbedding)) ⟨1, compatible_reduction_lift_one, fun P _ => ?_⟩ ?_ π
  · have hP : P.map (1 : Perm (Fin d)).toEmbedding = P := by
      ext x
      simp only [Finset.mem_map_equiv]
      exact Iff.rfl
    rw [hP]
    rfl
  · rintro π a b hab hlt ⟨ψ, hψ, h_loc_15578⟩
    obtain ⟨φ, hφ⟩ := (finite_group_index_bound d a b).1 hab
    refine ⟨φ * ψ, ((finite_group_index_bound d a b).2 φ hφ).2 π ψ hlt hψ, fun P hP => ?_⟩
    have h_lt_441 : ∀ p ∈ P, ∀ q ∉ P, q < p → π q < π p := fun p hp q hq hqp => by
      refine lt_of_swap_lt hab (hP p hp q hq hqp) ?_
      rintro ⟨h1, h2⟩
      have e1 : q = π⁻¹ b := by rw [← h1]; simp
      have e2 : p = π⁻¹ a := by rw [← h2]; simp
      rw [e1, e2] at hqp
      exact lt_asymm hqp hlt
    have hba : b ∈ P.map π.toEmbedding → a ∈ P.map π.toEmbedding := by
      intro hb
      rw [Finset.mem_map_equiv] at hb ⊢
      by_contra ha
      have := hP _ hb _ ha hlt
      simp [Perm.mul_apply] at this
      rw [Fin.lt_def] at this
      omega
    rw [MulAut.mul_apply, h_loc_15578 P h_lt_441, ((finite_group_index_bound d a b).2 φ hφ).1 _ hba, Finset.map_map]
    rfl

theorem exists_compatible_reduction_lift (π : Perm (Fin d)) : ∃ φ : MulAut (DirectionalValuationData d), CompatibleReductionLift π φ :=
  (permutation_map_list π).imp fun _ h => h.1

theorem map_ordered_product {π : Perm (Fin d)} {φ : MulAut (DirectionalValuationData d)} (h : CompatibleReductionLift π φ) (P : Finset (Fin d))
    (hP : ∀ p ∈ P, ∀ q ∉ P, q < p → π q < π p) : φ (card_le_of_derivative_lower_bound P) = card_le_of_derivative_lower_bound (P.map π.toEmbedding) := by
  obtain ⟨ψ, hψ, hc⟩ := permutation_map_list π
  rw [compatible_lift_unique_1 h hψ]
  exact hc P hP

theorem compatible_reduction_lift_mul {π π' : Perm (Fin d)} {φ φ' : MulAut (DirectionalValuationData d)} (h : CompatibleReductionLift π φ) (h' : CompatibleReductionLift π' φ')
    (log_height_add_le_of_finrank_le : perm_related π π') : CompatibleReductionLift (π' * π) (φ' * φ) := by
  choose lift hlift using exists_compatible_reduction_lift (d := d)
  have key : ∀ π' : Perm (Fin d), ∀ π, perm_related π π' → ∀ ψ, CompatibleReductionLift π ψ → CompatibleReductionLift (π' * π) (lift π' * ψ) := by
    refine finite_norm_condition_holds_1 d (fun π' => ∀ π, perm_related π π' → ∀ ψ, CompatibleReductionLift π ψ → CompatibleReductionLift (π' * π) (lift π' * ψ))
      ?_ ?_
    · intro π _ ψ hψ
      rw [compatible_lift_unique_1 (hlift 1) compatible_reduction_lift_one]
      simpa using hψ
    · rintro π' a b hab hlt IH π log_height_add_le_of_finrank_le ψ hψ
      obtain ⟨φ, hφ⟩ := (finite_group_index_bound d a b).1 hab
      have h1 : lift (swap a b * π') = φ * lift π' :=
        compatible_lift_unique_1 (hlift _) (((finite_group_index_bound d a b).2 φ hφ).2 π' _ hlt (hlift π'))
      have h_loc_4675 : perm_related π π' := fun p q hpq hinv => by
        refine lt_of_swap_lt hab (by simpa [Perm.mul_apply] using log_height_add_le_of_finrank_le p q hpq hinv) ?_
        rintro ⟨h1, h2⟩
        have e1 : π q = π'⁻¹ b := by rw [← h1]; simp
        have e2 : π p = π'⁻¹ a := by rw [← h2]; simp
        rw [e1, e2] at hinv
        exact lt_asymm hinv hlt
      have hlt' : (π' * π)⁻¹ a < (π' * π)⁻¹ b := by
        rcases lt_trichotomy ((π' * π)⁻¹ a) ((π' * π)⁻¹ b) with h | h | h
        · exact h
        · have := (π' * π)⁻¹.injective h
          rw [this] at hab
          omega
        · exfalso
          have := log_height_add_le_of_finrank_le _ _ h (by simpa [mul_inv_rev, Perm.mul_apply] using hlt)
          simp [mul_inv_rev, Perm.mul_apply] at this
          rw [Fin.lt_def] at this
          omega
      rw [h1, mul_assoc, mul_assoc]
      exact ((finite_group_index_bound d a b).2 φ hφ).2 _ _ hlt' (IH π h_loc_4675 ψ hψ)
  rw [compatible_lift_unique_1 h' (hlift π')]
  exact key π' π log_height_add_le_of_finrank_le φ h

private theorem filter_union_eq_append {P Q : Finset (Fin d)} (h : ∀ p ∈ P, ∀ q ∈ Q, p < q) :
    ∀ l : List (Fin d), l.Pairwise (· < ·) →
      l.filter (· ∈ P ∪ Q) = l.filter (· ∈ P) ++ l.filter (· ∈ Q)
  | [], _ => rfl
  | a :: t, hl => by
    rw [List.pairwise_cons] at hl
    have ih := filter_union_eq_append h t hl.2
    by_cases ha : a ∈ P
    · have h_loc_11852 : a ∉ Q := fun hq => lt_irrefl a (h a ha a hq)
      simp only [List.filter_cons, ha, h_loc_11852, Finset.mem_union, true_or, decide_true, ite_true, decide_false,
        Bool.false_eq_true, ite_false, List.cons_append, List.cons.injEq, true_and]
      simpa using ih
    · by_cases hb : a ∈ Q
      · have hnil : t.filter (· ∈ P) = [] := by
          rw [List.filter_eq_nil_iff]
          intro x hx hxP
          have := h x (by simpa using hxP) a hb
          exact lt_asymm this (hl.1 x hx)
        simp only [List.filter_cons, ha, hb, Finset.mem_union, or_true, decide_true, ite_true,
          decide_false, Bool.false_eq_true, ite_false, hnil, List.nil_append, List.cons.injEq, true_and]
        simpa [hnil] using ih
      · simp only [List.filter_cons, ha, hb, Finset.mem_union, or_self, decide_false, Bool.false_eq_true,
          ite_false]
        simpa using ih

theorem product_union_1 {P Q : Finset (Fin d)} (h : ∀ p ∈ P, ∀ q ∈ Q, p < q) :
    card_le_of_derivative_lower_bound (P ∪ Q) = card_le_of_derivative_lower_bound P * card_le_of_derivative_lower_bound Q := by
  simp only [card_le_of_derivative_lower_bound, exists_eventual_affine_exponent]
  rw [filter_union_eq_append h _ (List.pairwise_lt_finRange d), List.map_append, List.prod_append]

theorem finset_word_singleton (i : Fin d) : card_le_of_derivative_lower_bound {i} = gen i := by
  have h : (List.finRange d).filter (· ∈ ({i} : Finset (Fin d))) = [i] := by
    simp only [Finset.mem_singleton]
    rw [List.filter_eq, List.count_eq_one_of_mem (List.nodup_finRange d) (List.mem_finRange i)]
    rfl
  simp only [card_le_of_derivative_lower_bound, exists_eventual_affine_exponent, h, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]

theorem compatible_reduction_lift_inverse_iterate {col : Fin d → ℕ} (hcol : Monotone col) {ρ : Perm (Fin d)}
    (h1 : ∀ i j, col i < col j → ρ i < ρ j) (h2 : ∀ i j, col i = col j → i < j → ρ j < ρ i)
    {φ φ' : MulAut (DirectionalValuationData d)} (hφ : CompatibleReductionLift ρ φ) (hφ' : CompatibleReductionLift ρ⁻¹ φ') (n : ℕ) :
    preserves_valuation_coloring col n ((φ' * φ) ^ n) := by
  have hei_109 : ∀ a k, col k ≠ col a → ρ k < ρ a → k < a := by
    intro a k eva_108 hlt
    rcases lt_or_gt_of_ne eva_108 with h | h
    · by_contra hka
      exact absurd (hcol (not_lt.1 hka)) (not_le.2 h)
    · exact absurd (h1 a k h) (not_lt.2 hlt.le)
  have h_lt_220 : ∀ p q, col q ≠ col p → q < p → col q < col p := fun p q eva_108 hqp =>
    lt_of_le_of_ne (hcol hqp.le) eva_108
  have hB : ∀ i j, j ∈ bal_100 col i ↔ col j = col i := fun i j => by simp [bal_100]
  have h_loc_17051 : ∀ P : Finset (Fin d), (P.map ρ.toEmbedding).map (ρ⁻¹ : Perm (Fin d)).toEmbedding = P := by
    intro P
    ext x
    simp [Finset.mem_map_equiv, Perm.inv_def]
  have key : ∀ i (J : Finset (Fin d)), J ⊆ bal_100 col i → (∀ a ∈ J, ∀ b ∈ bal_100 col i, b < a → b ∈ J) →
      (φ' * φ) (card_le_of_derivative_lower_bound J) = (card_le_of_derivative_lower_bound (bal_100 col i))⁻¹ * card_le_of_derivative_lower_bound J * card_le_of_derivative_lower_bound (bal_100 col i) ∧
        (φ' * φ) (card_le_of_derivative_lower_bound (bal_100 col i)) = card_le_of_derivative_lower_bound (bal_100 col i) := by
    intro i J hJB blo_104
    set B := bal_100 col i with h_arg_4920
    set J' := B \ J with hJ'
    have h_loc_15134 : ∀ j, j ∈ B ↔ col j = col i := hB i
    have h_loc_24985 : ∀ a ∈ J, ∀ b ∈ J', a < b := by
      intro a ha b hb
      rw [Finset.mem_sdiff] at hb
      rcases lt_trichotomy a b with h | h | h
      · exact h
      · exact absurd (h ▸ ha) hb.2
      · exact absurd (blo_104 a ha b hb.1 h) hb.2
    have h_loc_13168 : B = J ∪ J' := (Finset.union_sdiff_of_subset hJB).symm
    have hsplit : card_le_of_derivative_lower_bound B = card_le_of_derivative_lower_bound J * card_le_of_derivative_lower_bound J' := by rw [h_loc_13168]; exact product_union_1 h_loc_24985
    have e1 : φ (card_le_of_derivative_lower_bound J) = card_le_of_derivative_lower_bound (J.map ρ.toEmbedding) := map_ordered_product hφ J fun p hp q hq hqp => by
      have h_monic_25 := (h_loc_15134 p).1 (hJB hp)
      have h_loc_18040 : ¬col q = col i := fun h => hq (blo_104 p hp q ((h_loc_15134 q).2 h) hqp)
      exact h1 q p (h_lt_220 p q (fun h => h_loc_18040 (h.trans h_monic_25)) hqp)
    have finite_prime_condition_of_max_valuation_diff : φ (card_le_of_derivative_lower_bound B) = card_le_of_derivative_lower_bound (B.map ρ.toEmbedding) := map_ordered_product hφ B fun p hp q hq hqp => by
      have h_monic_25 := (h_loc_15134 p).1 hp
      have h_loc_18040 : ¬col q = col i := fun h => hq ((h_loc_15134 q).2 h)
      exact h1 q p (h_lt_220 p q (fun h => h_loc_18040 (h.trans h_monic_25)) hqp)
    have e2 : card_le_of_derivative_lower_bound (B.map ρ.toEmbedding) = card_le_of_derivative_lower_bound (J'.map ρ.toEmbedding) * card_le_of_derivative_lower_bound (J.map ρ.toEmbedding) := by
      rw [h_loc_13168, Finset.map_union, Finset.union_comm]
      refine product_union_1 ?_
      rintro _ hx _ hy
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hx
      obtain ⟨b, hb, rfl⟩ := Finset.mem_map.1 hy
      have hab := h_loc_24985 b hb a ha
      have hca : col a = col i := (h_loc_15134 a).1 (Finset.mem_sdiff.1 ha).1
      have hcb : col b = col i := (h_loc_15134 b).1 (hJB hb)
      simpa using h2 b a (hcb.trans hca.symm) hab
    have spe_100 : φ' (card_le_of_derivative_lower_bound (J'.map ρ.toEmbedding)) = card_le_of_derivative_lower_bound J' := by
      rw [map_ordered_product hφ' _ ?_, h_loc_17051]
      rintro _ hp q hq hqp
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hp
      obtain ⟨k, rfl⟩ := ρ.surjective q
      have hk : k ∉ J' := fun hk => hq (Finset.mem_map.2 ⟨k, hk, rfl⟩)
      simp only [Equiv.toEmbedding_apply] at hqp ⊢
      simp only [Perm.inv_def, Equiv.symm_apply_apply]
      by_cases h_loc_22556 : k ∈ B
      · have h_loc_12468 : k ∈ J := by
          by_contra h
          exact hk (Finset.mem_sdiff.2 ⟨h_loc_22556, h⟩)
        exact h_loc_24985 k h_loc_12468 a ha
      · have hca : col a = col i := (h_loc_15134 a).1 (Finset.mem_sdiff.1 ha).1
        exact hei_109 a k (fun h => h_loc_22556 ((h_loc_15134 k).2 (h.trans hca))) hqp
    have h_loc_7183 : φ' (card_le_of_derivative_lower_bound (B.map ρ.toEmbedding)) = card_le_of_derivative_lower_bound B := by
      rw [map_ordered_product hφ' _ ?_, h_loc_17051]
      rintro _ hp q hq hqp
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hp
      obtain ⟨k, rfl⟩ := ρ.surjective q
      have h_loc_22556 : k ∉ B := fun hk => hq (Finset.mem_map.2 ⟨k, hk, rfl⟩)
      simp only [Equiv.toEmbedding_apply] at hqp ⊢
      simp only [Perm.inv_def, Equiv.symm_apply_apply]
      have hca : col a = col i := (h_loc_15134 a).1 ha
      exact hei_109 a k (fun h => h_loc_22556 ((h_loc_15134 k).2 (h.trans hca))) hqp
    have h_loc_17283 : card_le_of_derivative_lower_bound (J.map ρ.toEmbedding) = (card_le_of_derivative_lower_bound (J'.map ρ.toEmbedding))⁻¹ * card_le_of_derivative_lower_bound (B.map ρ.toEmbedding) := by
      rw [e2]; group
    refine ⟨?_, ?_⟩
    · rw [MulAut.mul_apply, e1, h_loc_17283, map_mul, map_inv, spe_100, h_loc_7183, hsplit]
      group
    · rw [MulAut.mul_apply, finite_prime_condition_of_max_valuation_diff, h_loc_7183]
  have hgen : ∀ i, (φ' * φ) (gen i) = (card_le_of_derivative_lower_bound (bal_100 col i))⁻¹ * gen i * card_le_of_derivative_lower_bound (bal_100 col i) ∧
      (φ' * φ) (card_le_of_derivative_lower_bound (bal_100 col i)) = card_le_of_derivative_lower_bound (bal_100 col i) := by
    intro i
    set complex_sequence_estimate := (bal_100 col i).filter (· < i)
    set mutual_dependence_and_separation_1 := (bal_100 col i).filter (· ≤ i)
    have hi : i ∈ bal_100 col i := (hB i i).2 rfl
    have hJ2 : mutual_dependence_and_separation_1 = complex_sequence_estimate ∪ {i} := by
      ext j
      simp only [complex_sequence_estimate, mutual_dependence_and_separation_1, Finset.mem_filter, Finset.mem_union, Finset.mem_singleton]
      constructor
      · rintro ⟨hj, hji⟩
        rcases lt_or_eq_of_le hji with h | h
        · exact Or.inl ⟨hj, h⟩
        · exact Or.inr h
      · rintro (⟨hj, h⟩ | rfl)
        · exact ⟨hj, h.le⟩
        · exact ⟨hi, le_rfl⟩
    have nor_101 : card_le_of_derivative_lower_bound mutual_dependence_and_separation_1 = card_le_of_derivative_lower_bound complex_sequence_estimate * gen i := by
      rw [hJ2, product_union_1, finset_word_singleton]
      intro p hp q hq
      rw [Finset.mem_singleton] at hq
      subst hq
      exact (Finset.mem_filter.1 hp).2
    have shifted_commutator_sandwich_eq_zero := key i complex_sequence_estimate (Finset.filter_subset _ _) fun a ha b hb hba =>
      Finset.mem_filter.2 ⟨hb, hba.trans (Finset.mem_filter.1 ha).2⟩
    have mul_106 := key i mutual_dependence_and_separation_1 (Finset.filter_subset _ _) fun a ha b hb hba =>
      Finset.mem_filter.2 ⟨hb, hba.le.trans (Finset.mem_filter.1 ha).2⟩
    have hg : gen i = (card_le_of_derivative_lower_bound complex_sequence_estimate)⁻¹ * card_le_of_derivative_lower_bound mutual_dependence_and_separation_1 := by rw [nor_101]; group
    refine ⟨?_, shifted_commutator_sandwich_eq_zero.2⟩
    rw [hg, map_mul, map_inv, shifted_commutator_sandwich_eq_zero.1, mul_106.1]
    group
  intro i
  obtain ⟨hg, hC⟩ := hgen i
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', MulAut.mul_apply, ih, map_mul, map_mul, map_inv, map_pow, hC, hg]
    group

end w_arith.PolynomialLinearAlgebra_1.BoxMeasureSpace.GroupProduct
