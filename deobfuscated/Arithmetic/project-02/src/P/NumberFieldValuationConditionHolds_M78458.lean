import P.NumberFieldCoordinateConditions_M92955
import P.PeriodPairSmul_M49963
import P.ValuationEqExpNegOrder_M32220

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.SaturatedSiegelFamilyData

open Module IntermediateFieldIndependence_2 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

theorem initial_difference_le_slope (d : ℕ → ℝ) (s C : ℝ) (h : ∀ j, 2 * d (j + 1) ≤ d j + d (j + 2)) (hb : ∀ j, d j ≤ j * s + C) :
    d 1 - d 0 ≤ s := by
  have h1 : ∀ j, d 1 - d 0 ≤ d (j + 1) - d j := fun j => by
    induction j with
    | zero => exact le_rfl
    | succ j ih => linarith [h j]
  have h2 : ∀ j : ℕ, d 0 + j * (d 1 - d 0) ≤ d j := fun j => by
    induction j with
    | zero => simp
    | succ j ih => push_cast; linarith [h1 j]
  by_contra hn
  push Not at hn
  obtain ⟨j, hj⟩ := exists_nat_gt ((C - d 0) / (d 1 - d 0 - s))
  rw [div_lt_iff₀ (by linarith)] at hj
  linarith [h2 j, hb j]

theorem number_field_valuation_condition_holds_3 : valuation_condition_of_normal_level_subgroup := by
  intro formHeight_1 h_loc_3291 h_loc_22617 h_loc_8475 L Ω K _ _ _ _ _ t x ht hx B hB F _ _ _ _ _ y hy Y ι _ _ _ _ _ Λ N hT l D a hl hm hP hH
  have := hx.closed
  obtain ⟨u, rfl⟩ := List.length_eq_one_iff.mp hl
  obtain ⟨_, p, hp⟩ := hT.eventually_filtration_succ_eq
  have hF := formHeight_1 L Ω K t x ht hx B hB
  set A := is_algebraic_of_mem_adjoin_1 K ({1, u} : Finset F) with hA
  have eA : EffectiveForm_1 L Ω A := effective_form_of_polynomial_relation (pair_one_admissible u)
  have is_term_of_coordinate_selection : interpolant_of_list K [u] = A := by simp [interpolant_of_list, hA]
  rw [is_term_of_coordinate_selection] at hH
  let E : ℕ → is_metric_interpolant K := fun j => D + (j : ℚ) • A
  have decode_assignment : ∀ j, E (j + 1) = E j + A := fun j => by simp only [E]; push_cast; module
  have hpos : ∀ j i, AlgebraicCoordinateData L t y B (N i + E j) := fun j i => by
    have e : N i + E j = N i + D + (j : ℚ) • A := (add_assoc _ _ _).symm
    refine ⟨e ▸ (hP i).1.add ((absval_matrix_of_finite_lift (pair_one_admissible u)).local_data_add_nsmul j), (hP i).2.trans ?_⟩
    have := hF.2.2.2.2 _ (effective_form_smul (q := j) (by positivity) eA)
    rw [e, dot_singleton_coordinate, dot_singleton_coordinate, map_add _ (N i + D)]
    gcongr; linarith
  let r : ℕ → ℝ := fun j => ∑ i, commute_or_bounded_common_multiple t y B (N i + E j)
  have hr : ∀ j, r j + r (j + 2) = 2 * r (j + 1) := fun j => by
    simp only [r, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [decode_assignment, commute_or_bounded_common_multiple, dot_singleton_coordinate, map_add]; ring
  let S : ℕ → Set ℝ := fun j => {z | ∃ (ν : AbsoluteValueExtensionPoint L t → Y → ℝ≥0) (U : Submodule Ω Y), sub_100 (Λ (E j)) ν U ∧
    (finrank Ω U : ℝ) = r j ∧ weighted_subspace_height ν U = z}
  choose C hC using fun i => h_loc_8475 L Ω K t x ht hx B hB F y hy (N i + D) u (hP i) hm
  have hb : ∀ j, ∀ z ∈ S j, z ≤ j * (∑ i, dot_singleton_coordinate Ω y B (N i + D) A) + ∑ i, C i := by
    rintro j _ ⟨ν, U, h1, h2, rfl⟩
    obtain ⟨ν', U', -, e, shifted_commutator_sandwich_eq_zero, mul_106⟩ := h_loc_22617 L Ω K t x ht hx B hB F y hy Y ι _ p _ ν U (hp (E j)) h1
    rw [e, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => hC i j _ _ ?_ ?_
    · rw [add_assoc]; exact (shifted_commutator_sandwich_eq_zero i).1
    · rw [add_assoc]; exact (mul_106 (hpos j)).2 h2 i
  have hs : ∀ j, ∀ z ∈ S (j + 1), ∃ z₀ ∈ S j, ∃ z₂ ∈ S (j + 2), z₀ + z₂ = 2 * z := by
    rintro j _ ⟨ν, U, h1, h2, rfl⟩
    obtain ⟨finset_spec, ν₂, U₀, U₂, a₀, a₂, e1, e2, k₀, k₂⟩ := h_loc_3291 L Ω t ht Y ν U
      ((LinearMap.lsmul F Y u).restrictScalars Ω) h1.1
    have i₀ : sub_100 (Λ (E j)) finset_spec U₀ := ⟨a₀, fun b V hV φ hφ hn => by
      obtain ⟨m1, dot_product_singleton_words, ad_cube_apply_eq_ad_apply, number_field_polynomial_data_2⟩ := k₀ b φ hφ hn
      have n1 := h1.2 b V hV _ m1 dot_product_singleton_words
      have power_growth_estimate_of_le_pow := h1.2 b V hV _ ad_cube_apply_eq_ad_apply number_field_polynomial_data_2
      rw [decode_assignment] at n1 power_growth_estimate_of_le_pow
      exact hT.down _ u V φ n1 power_growth_estimate_of_le_pow⟩
    have i₂ : sub_100 (Λ (E (j + 2))) ν₂ U₂ := ⟨a₂, fun b V hV φ hφ hn => by
      obtain ⟨ψ, m1, χ, dot_product_singleton_words, ad_cube_apply_eq_ad_apply, number_field_polynomial_data_2, rfl⟩ := k₂ b φ hφ hn
      rw [decode_assignment]
      exact hT.up _ u V ψ (h1.2 b V hV _ m1 ad_cube_apply_eq_ad_apply) χ (h1.2 b V hV _ dot_product_singleton_words number_field_polynomial_data_2)⟩
    obtain ⟨_, _, -, -, -, k⟩ := h_loc_22617 L Ω K t x ht hx B hB F y hy Y ι _ p _ finset_spec U₀ (hp _) i₀
    obtain ⟨_, _, -, -, -, k'⟩ := h_loc_22617 L Ω K t x ht hx B hB F y hy Y ι _ p _ ν₂ U₂ (hp _) i₂
    have b₀ : (finrank Ω U₀ : ℝ) ≤ r j := (k (hpos j)).1
    have b₂ : (finrank Ω U₂ : ℝ) ≤ r (j + 2) := (k' (hpos _)).1
    have h_loc_19995 : (finrank Ω U₀ : ℝ) + finrank Ω U₂ = 2 * finrank Ω U := by exact_mod_cast e1
    exact ⟨_, ⟨finset_spec, U₀, i₀, by linarith [hr j], rfl⟩, _, ⟨ν₂, U₂, i₂, by linarith [hr j], rfl⟩, e2⟩
  obtain ⟨ν, U, h1, h2, h3⟩ := hH
  have e1 : E 1 = D + A := by simp [E]
  have e0 : E 0 = D := by simp [E]
  have m1 : weighted_subspace_height ν U ∈ S 1 := ⟨ν, U, e1 ▸ h1, by simp only [r, e1]; exact h2, rfl⟩
  have nat_cast_add_one_ne_zero : ∀ j, (S (j + 1)).Nonempty := fun j => by
    induction j with
    | zero => exact ⟨_, m1⟩
    | succ j ih =>
      obtain ⟨z, hz⟩ := ih
      obtain ⟨_, -, z₂, h, -⟩ := hs j z hz
      exact ⟨z₂, h⟩
  have ne : ∀ j, (S j).Nonempty := fun j => by
    obtain ⟨z, hz⟩ := nat_cast_add_one_ne_zero j
    obtain ⟨z₀, h, -⟩ := hs j z hz
    exact ⟨z₀, h⟩
  have norm_sq_mul_pow_le_sum_of_squares : ∀ j, BddAbove (S j) := fun j => ⟨_, hb j⟩
  have key := initial_difference_le_slope (fun j => sSup (S j)) _ _ (fun j => by
    have : sSup (S (j + 1)) ≤ (sSup (S j) + sSup (S (j + 2))) / 2 := csSup_le (ne _) fun z hz => by
      obtain ⟨z₀, h₀, z₂, h₂, e⟩ := hs j z hz
      linarith [le_csSup (norm_sq_mul_pow_le_sum_of_squares _) h₀, le_csSup (norm_sq_mul_pow_le_sum_of_squares _) h₂]
    linarith) fun j => csSup_le (ne j) (hb j)
  obtain ⟨_, ⟨finset_spec, U₀, i₀, r₀, rfl⟩, hz⟩ := exists_lt_of_lt_csSup (ne 0) (sub_one_lt (sSup (S 0)))
  refine ⟨finset_spec, U₀, e0 ▸ i₀, by simpa only [r, e0] using r₀, ?_⟩
  have h4 := le_csSup (norm_sq_mul_pow_le_sum_of_squares 1) m1
  have h5 : ∑ i, dot_singleton_coordinate Ω y B (N i + D) (N i + D) / 2 + ∑ i, dot_singleton_coordinate Ω y B (N i + D) A ≤
      ∑ i, dot_singleton_coordinate Ω y B (N i + (D + A)) (N i + (D + A)) / 2 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have := mul_nonneg (Nat.cast_nonneg (α := ℝ) (finrank Ω⟮y⟯ F)) (effective_form_bound_nonneg hB (pair_one_admissible u) eA)
    rw [← add_assoc]
    generalize N i + D = M
    simp only [dot_singleton_coordinate, map_add, LinearMap.add_apply, hB.symm A M]
    linarith
  simp only [List.length_singleton, Nat.cast_one] at key ⊢
  linarith

theorem valuation_adjoin_criterion : valued_intermediate_field_approximation := by
  intro formHeight_1 h_loc_6388 L Ω K _ _ _ _ _ t x ht hx B hB F _ _ _ _ _ y hy Y ι _ _ _ _ _ Λ N hT l
  have := hx.closed
  have hF := formHeight_1 L Ω K t x ht hx B hB
  induction l with
  | nil => intro D a _ _ _ h; simpa [interpolant_nil] using h
  | cons u l ih =>
    intro D a _ hm hP h
    rw [interpolant_cons, ← add_assoc] at h
    have h1 := ih _ a trivial (fun v wed_100 => hm v (by simp [wed_100])) (fun i => by
      rw [← add_assoc]
      refine ⟨(hP i).1.add (absval_matrix_of_finite_lift (pair_one_admissible u)), (hP i).2.trans ?_⟩
      have := hF.2.2.2.2 _ (effective_form_of_polynomial_relation (pair_one_admissible u))
      rw [dot_singleton_coordinate, dot_singleton_coordinate, map_add _ (N i + D)]
      gcongr; linarith) h
    have h2 := h_loc_6388 L Ω K t x ht hx B hB F y hy Y ι Λ N hT [u] D (a + l.length) rfl
      (fun v wed_100 => hm v (by simp [List.mem_singleton.mp wed_100])) hP (by simpa [interpolant_of_list] using h1)
    simpa [add_assoc] using h2

end w_arith.ValuedFieldExtensions_5.SaturatedSiegelFamilyData
