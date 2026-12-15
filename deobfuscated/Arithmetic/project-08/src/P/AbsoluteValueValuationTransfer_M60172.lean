module
public import P.AbsoluteValueExtensionPoint_M73884

@[expose] public section

noncomputable section
namespace w_arith.V.bombieri_lang_height_hypothesis
open Polynomial IntermediateField

theorem derivation_valuation_bound_zero {M : Type} [Field M] [CharZero M] (O : ValuationSubring M) (strict : Prop) (D : Derivation ℚ M M) :
    log_derivative_valuation_condition O strict D 0 := by
  constructor
  · simp
  · intro _ h
    simp at h

theorem eval_derivative_prod_linear {M : Type} [Field M] (x : M) (R : Multiset M) :
    (derivative ((X - C x) * (R.map fun y => X - C y).prod)).eval x = (R.map fun y => x - y).prod := by
  simp [derivative_mul, eval_multiset_prod, Multiset.map_map]

theorem derivation_bound_of_not_mem (simple : is_search_approximation) (exists_uniform_weight_relation : absolute_value_valuation_condition_14) {M : Type} [Field M] [CharZero M]
    (O : ValuationSubring M) (strict : Prop) (D : Derivation ℚ M M) (x : M) (R : Multiset M) (hx : x ≠ 0)
    (hR : x ∉ R) (wed_100 : ∀ y ∈ R, O.valuation x ≤ O.valuation (x - y))
    (hc : ∀ i j, log_derivative_valuation_condition O strict D (((X - C x) * (R.map fun y => X - C y).prod).coeff i /
      ((X - C x) * (R.map fun y => X - C y).prod).coeff j)) : log_derivative_valuation_condition O strict D x := by
  have eva_108 : (R.map fun y => x - y).prod ≠ 0 := by
    refine Multiset.prod_ne_zero fun h => ?_
    obtain ⟨y, hy, hxy⟩ := Multiset.mem_map.1 h
    refine hR ?_
    rw [sub_eq_zero.1 hxy]
    exact hy
  refine simple M O strict D _ x (by simp) ?_ (fun j => ?_) hc
  · rw [eval_derivative_prod_linear]
    exact mul_ne_zero hx eva_108
  · rw [eval_derivative_prod_linear]
    exact exists_uniform_weight_relation M O x R wed_100 j

theorem derivation_bound_of_close {M : Type} [Field M] [CharZero M] (O : ValuationSubring M) (strict : Prop) (D : Derivation ℚ M M)
    (x a : M) (hx : x ≠ 0) (hlt : O.valuation (x - a) < O.valuation x) (hxa : log_derivative_valuation_condition O strict D (x - a))
    (ha : log_derivative_valuation_condition O strict D a) : log_derivative_valuation_condition O strict D x := by
  have hva : O.valuation a = O.valuation x := by
    simpa using O.valuation.map_sub_eq_of_lt_left hlt
  by_cases h0 : x - a = 0
  · rwa [sub_eq_zero.1 h0]
  have hvx : O.valuation x ≠ 0 := O.valuation.ne_zero_iff.2 hx
  have ha0 : a ≠ 0 := fun h => hvx (by rw [← hva, h, map_zero])
  have e : D x / x = D (x - a) / (x - a) * ((x - a) / x) + D a / a * (a / x) := by
    rw [map_sub]
    field_simp
    ring
  have h1 : O.valuation (D (x - a) / (x - a) * ((x - a) / x)) < 1 := by
    rw [map_mul]
    refine lt_of_le_of_lt (mul_le_mul_left hxa.1 _) ?_
    rw [one_mul, map_div₀, div_lt_one₀ (zero_lt_iff.2 hvx)]
    exact hlt
  have h2 : O.valuation (D a / a * (a / x)) = O.valuation (D a / a) := by
    rw [map_mul, map_div₀ _ a x, hva, div_self hvx, mul_one]
  refine ⟨?_, fun hs h => ?_⟩
  · rw [e]
    exact O.valuation.map_add_le h1.le (h2.trans_le ha.1)
  · rw [e]
    exact O.valuation.map_add_lt h1 (h2.trans_lt (ha.2 hs (hva.trans h)))

theorem derivation_bound_of_coeff_ratios {M : Type} [Field M] [CharZero M] (O : ValuationSubring M) (strict : Prop) (D : Derivation ℚ M M)
    (P : M[X]) (i j : ℕ) (h : i ∈ P.support → j ∈ P.support → log_derivative_valuation_condition O strict D (P.coeff i / P.coeff j)) :
    log_derivative_valuation_condition O strict D (P.coeff i / P.coeff j) := by
  by_cases hi : P.coeff i = 0
  · rw [hi, zero_div]
    exact derivation_valuation_bound_zero O strict D
  by_cases hj : P.coeff j = 0
  · rw [hj, div_zero]
    exact derivation_valuation_bound_zero O strict D
  exact h (mem_support_iff.2 hi) (mem_support_iff.2 hj)

theorem translate_prod_linear_factors {M : Type} [Field M] (x a : M) (R : Multiset M) :
    ((X - C x) * (R.map fun y => X - C y).prod).comp (X + C a) =
      (X - C (x - a)) * ((R.map fun y => y - a).map fun y => X - C y).prod := by
  have h : ∀ b : M, (X - C b).comp (X + C a) = X - C (b - a) := fun b => by
    simp only [sub_comp, X_comp, C_comp, C_sub]
    ring
  rw [mul_comp, multiset_prod_comp, Multiset.map_map, Multiset.map_map]
  simp only [Function.comp_def, h]

theorem absolute_value_valuation_transfer : absolute_value_bound_of_search_approximation := by
  intro simple exists_uniform_weight_relation mab_100 M _ _ _ O hO K₀ x hx
  classical
  suffices H : ∀ N : ℕ, ∀ x : M, IsIntegral K₀ x → (minpoly K₀ x).natDegree = N →
      ∃ h_loc_11587 : Finset M, (∀ g ∈ h_loc_11587, g ∈ K₀) ∧ ∀ strict D, (∀ g ∈ h_loc_11587, log_derivative_valuation_condition O strict D g) →
        log_derivative_valuation_condition O strict D x from H _ x hx.isIntegral rfl
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro x hxi hN
  by_cases hx0 : x = 0
  · exact ⟨∅, by simp, fun strict D _ => hx0 ▸ derivation_valuation_bound_zero O strict D⟩
  set F := (minpoly K₀ x).map (algebraMap K₀ M) with hF
  have h_monic_17 : F.Monic := (minpoly.monic hxi).map _
  have scaled_root_bound : x ∈ F.roots :=
    (mem_roots h_monic_17.ne_zero).2 (by rw [IsRoot, hF, eval_map_algebraMap, minpoly.aeval])
  obtain ⟨R, h_loc_21359⟩ : ∃ R, F.roots = x ::ₘ R := ⟨_, (Multiset.cons_erase scaled_root_bound).symm⟩
  have hxR : x ∉ R := by
    have h := nodup_roots ((minpoly.irreducible hxi).separable.map (f := algebraMap K₀ M))
    rw [← hF, h_loc_21359] at h
    exact (Multiset.nodup_cons.1 h).1
  have hne_107 : F = (X - C x) * (R.map fun y => X - C y).prod := by
    have h := (IsAlgClosed.splits F).eq_prod_roots_of_monic h_monic_17
    rwa [h_loc_21359, Multiset.map_cons, Multiset.prod_cons] at h
  by_cases h_le_8549 : ∀ y ∈ R, O.valuation x ≤ O.valuation (x - y)
  · refine ⟨(F.support ×ˢ F.support).image fun weighted_polynomial_degree => F.coeff weighted_polynomial_degree.1 / F.coeff weighted_polynomial_degree.2, ?_, ?_⟩
    · intro g hg
      obtain ⟨weighted_polynomial_degree, -, rfl⟩ := Finset.mem_image.1 hg
      rw [hF, coeff_map, coeff_map]
      exact K₀.div_mem (Subtype.prop _) (Subtype.prop _)
    · intro strict D hD
      refine derivation_bound_of_not_mem simple exists_uniform_weight_relation O strict D x R hx0 hxR h_le_8549 fun i j => ?_
      rw [← hne_107]
      exact derivation_bound_of_coeff_ratios O strict D F i j fun hi hj =>
        hD _ (Finset.mem_image.2 ⟨(i, j), Finset.mem_product.2 ⟨hi, hj⟩, rfl⟩)
  simp only [not_forall, not_le] at h_le_8549
  obtain ⟨y₁, h_arg_8714, hy₁⟩ := h_le_8549
  obtain ⟨y₀, h_arg_12705, stable_subspace_of_commuting_span⟩ := R.toFinset.exists_min_image (fun y => O.valuation (x - y))
    ⟨y₁, Multiset.mem_toFinset.2 h_arg_8714⟩
  rw [Multiset.mem_toFinset] at h_arg_12705
  have h_loc_21585 : ∀ y ∈ R, O.valuation (x - y₀) ≤ O.valuation (x - y) :=
    fun y hy => stable_subspace_of_commuting_span y (Multiset.mem_toFinset.2 hy)
  have h_ne_43 : y₀ ≠ x := fun h => hxR (h ▸ h_arg_12705)
  have hlt : O.valuation (x - y₀) < O.valuation x := (h_loc_21585 y₁ h_arg_8714).trans_lt hy₁
  obtain ⟨a, ha, hva⟩ := mab_100 M O hO x y₀ R h_arg_12705 h_ne_43 h_loc_21585
  rw [← hne_107, hF, derivative_map, eval_map_algebraMap] at ha
  have hf1 : (minpoly K₀ x).natDegree ≠ 0 := (minpoly.natDegree_pos hxi).ne'
  have has_matrix_derivative_at_ratio : derivative (minpoly K₀ x) ≠ 0 := derivative_ne_zero.2 hf1
  have hai : IsIntegral K₀ a := isAlgebraic_iff_isIntegral.1 ⟨_, has_matrix_derivative_at_ratio, ha⟩
  have h_lt_673 : (minpoly K₀ a).natDegree < N := by
    rw [← hN]
    exact (natDegree_le_of_dvd (minpoly.dvd K₀ a ha) has_matrix_derivative_at_ratio).trans_lt (natDegree_derivative_lt hf1)
  obtain ⟨h_arg_13988, h_arg_6292, h_loc_23056⟩ := ih _ h_lt_673 a hai rfl
  have : FiniteDimensional K₀ (adjoin K₀ {a}) := adjoin.finiteDimensional hai
  have : Module.Free K₀ (adjoin K₀ {a}) := Module.Free.of_divisionRing _ _
  have hL : ∀ c ∈ adjoin K₀ {a}, ∃ Ξ : Finset M, (∀ g ∈ Ξ, g ∈ K₀) ∧
      ∀ strict D, (∀ g ∈ Ξ, log_derivative_valuation_condition O strict D g) → log_derivative_valuation_condition O strict D c := by
    intro c hc
    refine ih _ ?_ c ((isIntegral_iff (x := (⟨c, hc⟩ : adjoin K₀ {a}))).1 (IsIntegral.of_finite K₀ _)) rfl
    calc (minpoly K₀ c).natDegree = (minpoly K₀ (⟨c, hc⟩ : adjoin K₀ {a})).natDegree := by rw [minpoly_eq]
      _ ≤ Module.finrank K₀ (adjoin K₀ {a}) := minpoly.natDegree_le _
      _ < N := (adjoin.finrank hai).trans_lt h_lt_673
  choose! h_arg_1553 h_arg_12632 h_arg_7028 using hL
  set G := (X - C (x - a)) * ((R.map fun y => y - a).map fun y => X - C y).prod with hG
  have h_loc_23519 : ∀ i, G.coeff i ∈ adjoin K₀ {a} := by
    intro i
    have e : G = (((minpoly K₀ x).map (algebraMap K₀ (adjoin K₀ {a}))).comp
        (X + C (⟨a, mem_adjoin_simple_self K₀ a⟩ : adjoin K₀ {a}))).map (algebraMap (adjoin K₀ {a}) M) := by
      rw [hG, ← translate_prod_linear_factors, ← hne_107, hF, map_comp, Polynomial.map_map, ← IsScalarTower.algebraMap_eq]
      simp
    rw [e, coeff_map]
    exact Subtype.prop _
  have h_ne_zero_950 : x - a ≠ 0 := by
    intro h
    rw [h, map_zero] at hva
    exact sub_ne_zero.2 h_ne_43.symm ((Valuation.zero_iff _).1 hva.symm)
  refine ⟨h_arg_13988 ∪ (G.support ×ˢ G.support).biUnion fun weighted_polynomial_degree => h_arg_1553 (G.coeff weighted_polynomial_degree.1 / G.coeff weighted_polynomial_degree.2), ?_, ?_⟩
  · intro g hg
    rcases Finset.mem_union.1 hg with hg | hg
    · exact h_arg_6292 g hg
    · obtain ⟨weighted_polynomial_degree, -, hg⟩ := Finset.mem_biUnion.1 hg
      exact h_arg_12632 _ ((adjoin K₀ {a}).div_mem (h_loc_23519 _) (h_loc_23519 _)) g hg
  intro strict D hD
  have h_loc_15059 := h_loc_23056 strict D fun g hg => hD g (Finset.mem_union_left _ hg)
  refine derivation_bound_of_close O strict D x a hx0 (hva.trans_lt hlt) ?_ h_loc_15059
  refine derivation_bound_of_not_mem simple exists_uniform_weight_relation O strict D (x - a) (R.map fun y => y - a) h_ne_zero_950 ?_ ?_ fun i j => ?_
  · intro h
    obtain ⟨y, hy, hya⟩ := Multiset.mem_map.1 h
    exact hxR (by rwa [sub_left_inj.1 hya] at hy)
  · intro y' hy'
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hy'
    rw [sub_sub_sub_cancel_right, hva]
    exact h_loc_21585 y hy
  · exact derivation_bound_of_coeff_ratios O strict D G i j fun hi hj =>
      h_arg_7028 _ ((adjoin K₀ {a}).div_mem (h_loc_23519 i) (h_loc_23519 j)) strict D fun g hg =>
        hD g (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨(i, j), Finset.mem_product.2 ⟨hi, hj⟩, hg⟩))

end w_arith.V.bombieri_lang_height_hypothesis
