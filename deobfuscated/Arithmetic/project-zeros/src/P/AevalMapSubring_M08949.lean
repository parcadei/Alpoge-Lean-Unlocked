module

public import P.ExistsEquivMapOfNodupComplete_M33940
public import P.ScaledIntervalSumReindex_M40556
public import P.ConcatenateIntervalsShift_M24226

@[expose] public section

namespace ExtendedRiemannHypothesis_1.siegel_family_valued_extension_condition

open com_125 com_125.Field.Quantitative_1

variable (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]

structure IndexedGrowthParameters (F : Type) where
  is_admissible_complex_vector : ℕ → ℕ
  Int_101 : ℕ → ℕ
  Q : ℕ → ℕ
  g : ∀ n, Fin (is_admissible_complex_vector n) → ℤ → ℕ
  g' : ∀ n, Fin (Int_101 n) → Bool → ℤ → ℕ
  y : ∀ n, Fin (is_admissible_complex_vector n) × Fin (Q n) → F
  injective_at_each_index : ∀ n, Function.Injective (y n)

def aeval_map_subring (h_loc_4083 : ℕ) (f : ℤ → ℕ) : ℕ → ℕ := fun j => f ((h_loc_4083 : ℤ) - 1 - j)

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {ι : Type} [Fintype ι] [DecidableEq ι]

open Classical in
noncomputable def IndexedGrowthParameters.ρ (D : IndexedGrowthParameters F) (n : ℕ) (u : F) : Option (Fin (D.is_admissible_complex_vector n)) :=
  if h : ∃ p, D.y n p = u then some (Classical.choose h).1 else none

abbrev growth_parameter_space (D : IndexedGrowthParameters F) (num : ι → ℕ) : Type :=
  Σ k : ι, F × Fin (D.Q (num k)) × (Fin (D.is_admissible_complex_vector (num k)) ⊕ Fin (D.Int_101 (num k)))

abbrev indexed_growth_space (D : IndexedGrowthParameters F) (num : ι → ℕ) : Type :=
  (F × F) ⊕ (Σ k : ι, F × Fin (D.Q (num k)) × Fin (D.Int_101 (num k)))

def affine_difference_map (D : IndexedGrowthParameters F) (e : ι → F) (num : ι → ℕ) : growth_parameter_space D num → indexed_growth_space D num
  | ⟨k, a, r, .inl t⟩ => .inl (a, D.y (num k) (t, r) - a * e k)
  | ⟨k, a, r, .inr t⟩ => .inr ⟨k, a, r, t⟩

open Classical in
noncomputable def galois_exponent_profile (D : IndexedGrowthParameters F) (num : ι → ℕ) (scaled_pair_sum : ι → (L ≃ₐ[ℚ] L)) (h_loc_4083 : ℕ) :
    growth_parameter_space D num → (L ≃ₐ[ℚ] L) → ℕ → ℕ
  | ⟨k, _, _, .inl t⟩ => fun τ => if τ = scaled_pair_sum k then aeval_map_subring h_loc_4083 (D.g (num k) t) else fun _ => 0
  | ⟨k, _, _, .inr t⟩ => fun τ => aeval_map_subring h_loc_4083 (D.g' (num k) t (decide (τ = scaled_pair_sum k)))

def galois_coordinate_value (D : IndexedGrowthParameters F) (h_loc_4083 : ℕ) (n : ℕ) (t : Fin (D.is_admissible_complex_vector n)) (j : ℕ) : ℝ :=
  (aeval_map_subring h_loc_4083 (D.g n t) j : ℝ)

theorem indexed_exponent_profile (D : IndexedGrowthParameters F) (e : ι → F) (he : Function.Injective e) (scaled_pair_sum : ι → (L ≃ₐ[ℚ] L))
    (num start : ι → ℕ) (h_loc_4083 : ℕ) (η : ℝ) (a b : F) :
    galois_weight_function_1 L η (affine_difference_map D e num) (fun n => start n.1) (galois_exponent_profile L D num scaled_pair_sum h_loc_4083) (.inl (a, b)) =
      paired_integrand e (localized_weight_function η (fun n => Fin (D.is_admissible_complex_vector n)) (galois_coordinate_value D h_loc_4083) D.ρ scaled_pair_sum num start) (a, b) := by
  classical
  funext τ u
  simp only [galois_weight_function_1, paired_integrand, localized_weight_function, Finset.sum_apply]
  rw [Finset.sum_filter, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hex : ∃ p, D.y (num k) p = a * e k + b
  · obtain ⟨p₀, hp₀⟩ := hex
    have hρ : D.ρ (num k) (a * e k + b) = some p₀.1 := by
      unfold IndexedGrowthParameters.ρ
      rw [dif_pos ⟨p₀, hp₀⟩]
      have hc := Classical.choose_spec (⟨p₀, hp₀⟩ : ∃ p, D.y (num k) p = a * e k + b)
      rw [D.injective_at_each_index (num k) (hc.trans hp₀.symm)]
    rw [Finset.sum_eq_single (a, p₀.2, .inl p₀.1)]
    · have h_loc_11788 : affine_difference_map D e num ⟨k, a, p₀.2, .inl p₀.1⟩ = .inl (a, b) := by
        simp [affine_difference_map, hp₀]
      rw [if_pos h_loc_11788, hρ]
      by_cases hτ : τ = scaled_pair_sum k
      · subst hτ
        simp [galois_exponent_profile, option_extend_zero]
        try rfl
      · have hτ' : ¬scaled_pair_sum k = τ := fun h => hτ h.symm
        simp [galois_exponent_profile, hτ, hτ', distance_sq_extrapolation_bound]
    · rintro ⟨a', r, x⟩ _ eva_108
      split_ifs with hb
      · exfalso
        apply eva_108
        rcases x with t | t
        · simp only [affine_difference_map, Sum.inl.injEq, Prod.mk.injEq] at hb
          obtain ⟨rfl, hb2⟩ := hb
          have hy : D.y (num k) (t, r) = D.y (num k) p₀ := by
            rw [hp₀]; linear_combination hb2
          have := D.injective_at_each_index _ hy
          subst this
          rfl
        · simp [affine_difference_map] at hb
      · rfl
    · intro h
      exact absurd (Finset.mem_univ _) h
  · have hρ : D.ρ (num k) (a * e k + b) = none := by
      unfold IndexedGrowthParameters.ρ
      rw [dif_neg hex]
    rw [hρ, Finset.sum_eq_zero]
    · simp [option_extend_zero, distance_sq_extrapolation_bound]
    · rintro ⟨a', r, x⟩ _
      split_ifs with hb
      · exfalso
        rcases x with t | t
        · simp only [affine_difference_map, Sum.inl.injEq, Prod.mk.injEq] at hb
          obtain ⟨rfl, hb2⟩ := hb
          exact hex ⟨(t, r), by linear_combination hb2⟩
        · simp [affine_difference_map] at hb
      · rfl

open Classical in
theorem affine_difference_galois_weight (D : IndexedGrowthParameters F) (e : ι → F) (scaled_pair_sum : ι → (L ≃ₐ[ℚ] L)) (num start : ι → ℕ)
    (h_loc_4083 : ℕ) (η : ℝ) (k : ι) (a : F) (r : Fin (D.Q (num k))) (t : Fin (D.Int_101 (num k))) :
    galois_weight_function_1 L η (affine_difference_map D e num) (fun n => start n.1) (galois_exponent_profile L D num scaled_pair_sum h_loc_4083) (.inr ⟨k, a, r, t⟩) =
      fun τ u => distance_sq_extrapolation_bound η (fun j => (aeval_map_subring h_loc_4083 (D.g' (num k) t (decide (τ = scaled_pair_sum k))) j : ℝ))
        (start k) u := by
  funext τ u
  simp only [galois_weight_function_1]
  rw [Finset.sum_eq_single_of_mem (⟨k, a, r, .inr t⟩ : growth_parameter_space D num)]
  · rfl
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    try rfl
  · intro n hn eva_108
    exfalso
    apply eva_108
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hn
    have hn' := hn
    obtain ⟨k', a', r', x⟩ := n
    rcases x with t' | t'
    · simp [affine_difference_map] at hn'
    · simp only [affine_difference_map, Sum.inr.injEq] at hn'
      cases hn'
      rfl

theorem affine_parameter_card (D : IndexedGrowthParameters F) (num : ι → ℕ) :
    Fintype.card (growth_parameter_space D num) =
      ∑ k, Fintype.card F * (D.Q (num k) * (D.is_admissible_complex_vector (num k) + D.Int_101 (num k))) := by
  simp [growth_parameter_space, Fintype.card_sigma, Fintype.card_prod, Fintype.card_sum]

theorem extended_parameter_card (D : IndexedGrowthParameters F) (num : ι → ℕ) :
    Fintype.card (indexed_growth_space D num) =
      Fintype.card F ^ 2 + ∑ k, Fintype.card F * (D.Q (num k) * D.Int_101 (num k)) := by
  simp [indexed_growth_space, Fintype.card_sigma, Fintype.card_prod, Fintype.card_sum, sq]

theorem card_affine_difference_fiber_le (D : IndexedGrowthParameters F) (e : ι → F) (num : ι → ℕ) (b : indexed_growth_space D num) :
    (Finset.univ.filter fun n : growth_parameter_space D num => affine_difference_map D e num n = b).card ≤ Fintype.card ι := by
  calc _ ≤ (Finset.univ : Finset ι).card := by
        have key : ∀ n n' : growth_parameter_space D num, affine_difference_map D e num n = affine_difference_map D e num n' → n.1 = n'.1 → n = n' := by
          intro n n' hb hk
          obtain ⟨k, a, r, x⟩ := n
          obtain ⟨k', a', r', x'⟩ := n'
          simp only at hk
          subst hk
          rcases x with t | t <;> rcases x' with t' | t'
          · simp only [affine_difference_map, Sum.inl.injEq, Prod.mk.injEq] at hb
            obtain ⟨rfl, hb2⟩ := hb
            have := D.injective_at_each_index _ (sub_left_injective hb2)
            simp only [Prod.mk.injEq] at this
            obtain ⟨rfl, rfl⟩ := this
            rfl
          · simp [affine_difference_map] at hb
          · simp [affine_difference_map] at hb
          · simp only [affine_difference_map, Sum.inr.injEq] at hb
            cases hb
            rfl
        refine Finset.card_le_card_of_injOn (fun n => n.1) (fun _ _ => Finset.mem_univ _) ?_
        intro n hn n' hn' hk
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hn hn'
        exact key n n' (hn.trans hn'.symm) hk
    _ = Fintype.card ι := Finset.card_univ

theorem galois_profile_of_affine_difference_eq (D : IndexedGrowthParameters F) (e : ι → F) (num : ι → ℕ) (scaled_pair_sum : ι → (L ≃ₐ[ℚ] L)) (h_loc_4083 : ℕ)
    (n n' : growth_parameter_space D num) (eva_108 : n ≠ n') (hb : affine_difference_map D e num n = affine_difference_map D e num n') (τ : L ≃ₐ[ℚ] L)
    (h1 : ∃ j, galois_exponent_profile L D num scaled_pair_sum h_loc_4083 n τ j ≠ 0) (h2 : ∃ j, galois_exponent_profile L D num scaled_pair_sum h_loc_4083 n' τ j ≠ 0) :
    n.1 ≠ n'.1 ∧ scaled_pair_sum n.1 = τ ∧ scaled_pair_sum n'.1 = τ := by
  have hl : ∀ (k : ι) (a : F) (r : Fin (D.Q (num k))) (t : Fin (D.is_admissible_complex_vector (num k))),
      (∃ j, galois_exponent_profile L D num scaled_pair_sum h_loc_4083 ⟨k, a, r, .inl t⟩ τ j ≠ 0) → scaled_pair_sum k = τ := by
    rintro k a r t ⟨j, hj⟩
    by_contra eva_108
    have : τ ≠ scaled_pair_sum k := fun h => eva_108 h.symm
    simp [galois_exponent_profile, this] at hj
  obtain ⟨k, a, r, x⟩ := n
  obtain ⟨k', a', r', x'⟩ := n'
  rcases x with t | t <;> rcases x' with t' | t'
  · refine ⟨?_, hl k a r t h1, hl k' a' r' t' h2⟩
    intro hk
    simp only at hk
    subst hk
    apply eva_108
    simp only [affine_difference_map, Sum.inl.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, hb2⟩ := hb
    have := D.injective_at_each_index _ (sub_left_injective hb2)
    simp only [Prod.mk.injEq] at this
    obtain ⟨rfl, rfl⟩ := this
    rfl
  · simp [affine_difference_map] at hb
  · simp [affine_difference_map] at hb
  · simp only [affine_difference_map, Sum.inr.injEq] at hb
    cases hb
    exact absurd rfl eva_108

end ExtendedRiemannHypothesis_1.siegel_family_valued_extension_condition
