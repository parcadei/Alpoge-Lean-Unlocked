module
public import P.Bounded_M83086
public import P.FgAdjoinAndIsTranscendenceBasis_M43165
public import P.ExistsCommonPolynomialDenominator_M16045
public import P.ArithmeticProductNonneg_M07825

@[expose] public section

noncomputable section
namespace w_arith.exists_symplectic_action_with_shift.Loc.Sized_1
open arithmetic_system_criterion Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.exists_symplectic_action_with_shift.Core

theorem witt_parameter_estimate (h_loc_8050 : cyclotomic_coordinate_condition) {γ σ ν η ζ φ : Type} [Fintype σ] [Fintype ν] [Fintype η] [Fintype ζ] [Fintype φ]
    (𝒜 : NaturalScalarFamilyCondition γ (σ ⊕ ν) η ζ φ) {δ n isa_101 infinite_place_bounds_1 k upper_half_plane_twist even_height_reindex k' κ m J₀' Q' J₀ Q : ℕ} (hn : 0 < n) (hk : 0 < k) (h_loc_999 : 𝒜.W.natDegree ≤ δ)
    (h_arg_7604 : ∀ f i, (𝒜.prime_ideal_matrix_lift f i).natDegree ≤ δ) (h_loc_24499 : parametric_degree_condition δ n isa_101)
    {D' : Option φ → MvPolynomial (γ ⊕ (σ ⊕ NilpotentPeriodMap ν ζ φ δ)) ℤ} {M N : Option φ → ℕ}
    {b' : ∀ f, Fin (M f) → MvPolynomial (γ ⊕ (σ ⊕ NilpotentPeriodMap ν ζ φ δ)) ℤ}
    (h_loc_16015 : ∀ f, polynomial_list_bound (period_polynomial_bounds 𝒜 δ f) (isa_101 * infinite_place_bounds_1) (mul_106 isa_101 infinite_place_bounds_1 k) (D' f) (N f) (b' f))
    (hF : ∀ g, local_nilpotent_parameter_condition 𝒜 δ k (isa_101 * infinite_place_bounds_1) (N (some g)) g (D' (some g)) (b' (some g)) upper_half_plane_twist)
    (hI : nilpotent_parameter_condition 𝒜 δ k (N none) (D' none) (b' none) even_height_reindex) (hk' : 2 * k + 2 * mul_106 isa_101 infinite_place_bounds_1 k + 2 + upper_half_plane_twist + even_height_reindex ≤ k')
    (hS : ∀ (J : ℝ) (c : γ → ℤ), J₀ ≤ J → (∀ g, Q * derivation_finset_prod (c g) ≤ J) → has_negligible_height k' Q' J (normalized_residue_map c X (exists_common_polynomial_denominator D' N)) ∧
      (∀ f w, has_negligible_height k' Q' J (normalized_residue_map c X (auxiliary_variable_polynomial_transform D' N M b' f w))) ∧ ∀ w, has_negligible_height k' Q' J (normalized_residue_map c X (paired_bounds_of_iterate_le D' N M w)))
    (h_loc_14065 : arithmetic_parameter_condition_2 σ (NilpotentPeriodMap ν ζ φ δ) (PolynomialVariable σ φ M) (Option φ) n k' κ m J₀' Q') (hJ₀ : J₀' + 2 * k + 2 * Q' * even_height_reindex + 1 ≤ J₀)
    (hQ : 2 * Q' * even_height_reindex + 1 ≤ Q) : four_term_bounds.parametric_height_bounds 𝒜 δ n (δ * (δ + 1) ^ 4 * (isa_101 + 1)) infinite_place_bounds_1 k κ m J₀ Q := by
  classical
  let h_loc_11901 : Option (Option φ) → PolynomialVariable σ φ M → MvPolynomial (γ ⊕ (σ ⊕ NilpotentPeriodMap ν ζ φ δ)) ℤ := fun o =>
    o.elim (auxiliary_variable_polynomial_transform D' N M b' none) fun o' => o'.elim (paired_bounds_of_iterate_le D' N M) fun g => auxiliary_variable_polynomial_transform D' N M b' (some g)
  let h_loc_10878 : Option (Option φ) → NilpotentPeriodMap ν ζ φ δ := fun o =>
    o.elim (.inr (.inr (none, .inr (.inr 1)))) fun o' => o'.elim (.inr (.inl ())) fun g => .inr (.inr (some g, .inr (.inr 1)))
  intro J c t entrywise_intertwining_condition blo_104 hc h_loc_22819 h_loc_3150 hD0 hsep hM hMb L _ _ _ ϑ Ps cls w τ h_loc_19729 hWs h_arg_5096 theta_pos_1 hbv hPs h_loc_1950 h_arg_2134 hyv bounded_specialize_integer_variables
    h_loc_4271 complex_function_pairing
  replace hS := hS J c blo_104 hc
  have hJ' := (Nat.cast_le.2 hJ₀).trans blo_104
  have hQ' := (Nat.cast_le (α := ℝ)).2 hQ
  push_cast at hJ' hQ'
  generalize (Q : ℝ) = FilteredSectionBounds at hc hyv bounded_specialize_integer_variables hQ'
  have h_le_3003 : (0 : ℝ) ≤ J₀' := Nat.cast_nonneg _
  have h_ne_zero_301 : (0 : ℝ) ≤ Q' * even_height_reindex := by positivity
  have matrix_comparison_of_local_data : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hJ1 : 1 ≤ J := by linarith
  have h_loc_16021 : 0 ≤ J := by linarith
  have h_loc_3705 : 1 ≤ FilteredSectionBounds := by linarith
  have h_lt_421 : 0 < FilteredSectionBounds := by linarith
  have h_loc_7048 : ∀ g, derivation_finset_prod (c g) ≤ J := fun g =>
    le_trans (le_mul_of_one_le_left (Real.log_nonneg (le_max_left _ _)) h_loc_3705) (hc g)
  have h_loc_11712 : ParametricSpecializationBounds 𝒜 δ k J c t L ϑ := ⟨⟨h_loc_999, h_arg_7604⟩, ⟨hJ1, h_loc_7048, h_loc_3150⟩, ⟨h_loc_22819, hD0, hsep⟩, ⟨h_loc_19729, hWs, h_arg_5096, theta_pos_1⟩, hbv⟩
  have hY := fun g : φ => hF g J c t L ϑ (Ps.filter fun q => cls q = g) w h_loc_11712
    ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun q _ _ => Real.log_natCast_nonneg _).trans
      h_loc_1950) (fun q hq => by obtain ⟨hq', rfl⟩ := Finset.mem_filter.1 hq; exact h_arg_2134 q hq')
  choose valued_extension_condition_3 h_le_4025 h_ne_zero_726 h_mem_868 h_loc_24746 using hY
  set h := J / FilteredSectionBounds with hh
  have log_height_linear_family : 0 ≤ h := div_nonneg h_loc_16021 h_lt_421.le
  obtain ⟨prime_place_data, h_arg_4177, h_arg_2080, h_arg_384, h_arg_566⟩ := hI J c t L ϑ τ h h_loc_11712 log_height_linear_family (fun i => le_exp_of_mul_log_le h_lt_421 (hyv i))
    (fun i => le_exp_of_mul_log_le h_lt_421 (bounded_specialize_integer_variables i))
  let t' : σ ⊕ NilpotentPeriodMap ν ζ φ δ → ℚ :=
    Sum.elim (fun l => t (.inl l)) (Sum.elim (fun l => t (.inr l)) (Sum.elim (fun _ => 1) fun s => s.1.elim prime_place_data valued_extension_condition_3 s.2))
  have h_loc_780 : t' ∘ padic_complex_valuation_partial_deriv = t := by funext l; rcases l with l | l <;> rfl
  have h_le_7677 : ∀ f, normalized_residue_map c t' (D' f) ≠ 0 := fun f => by
    cases f with
    | none => exact (h_arg_566 t' h_loc_780 fun _ => rfl).1
    | some g => exact (h_loc_24746 g t' h_loc_780 fun _ => rfl).1
  have hu : t' (.inr (.inr (.inl ()))) = 1 := rfl
  have hden : normalized_residue_map c t' (exists_common_polynomial_denominator D' N) ≠ 0 := by
    rw [normalized_residue_product, hu, one_mul]
    exact Finset.prod_ne_zero_iff.2 fun f _ => pow_ne_zero _ (h_le_7677 f)
  have h_loc_13875 : 0 < 𝒜.W.natDegree := by
    rcases Nat.eq_zero_or_pos 𝒜.W.natDegree with h0 | h0
    · exfalso
      rw [Polynomial.eq_one_of_monic_natDegree_zero 𝒜.monic.1 h0] at theta_pos_1
      simp [residue_weighted_subobject] at theta_pos_1
    · exact h0
  have h_le_515 : (k : ℝ) ≤ k' := by exact_mod_cast (by omega : k ≤ k')
  refine h_loc_14065 J t' (normalized_residue_map c X (exists_common_polynomial_denominator D' N)) (fun o w => normalized_residue_map c X (h_loc_11901 o w)) h_loc_10878
    (fun q => if q ∈ Ps then some (cls q) else none) entrywise_intertwining_condition ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hM ?_ ?_
  · linarith
  · rintro (l | l | ⟨⟩ | ⟨_ | g, v⟩)
    · exact (h_loc_3150 (.inl l)).trans (mul_le_mul_of_nonneg_right h_le_515 h_loc_16021)
    · exact (h_loc_3150 (.inr l)).trans (mul_le_mul_of_nonneg_right h_le_515 h_loc_16021)
    · show Height.logHeight₁ (1 : ℚ) ≤ _
      rw [Height.logHeight₁_one]
      positivity
    · exact (h_arg_4177 v).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : even_height_reindex ≤ k')) h_loc_16021)
    · exact (h_le_4025 g v).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : upper_half_plane_twist ≤ k')) h_loc_16021)
  · exact hS.1
  · rintro (_ | _ | g) w'
    exacts [hS.2.1 none w', hS.2.2 w', hS.2.1 (some g) w']
  · rw [complexify_bivariate_identity]
    exact hden
  · rintro (_ | _ | g)
    · exact h_arg_2080
    · exact one_ne_zero
    · exact h_ne_zero_726 g
  · intro q w'
    rw [complexify_bivariate_identity, complexify_bivariate_identity]
    by_cases hq : q ∈ Ps
    · simp only [hq, ↓reduceIte]
      rcases w' with s | l
      · show 0 ≤ padicValRat q (normalized_residue_map c t' (auxiliary_variable_polynomial_transform D' N M b' (some (cls q)) (.inl s)) / normalized_residue_map c t' (exists_common_polynomial_denominator D' N))
        rw [normalized_residue_map_formula D' N M b' c t' hu h_le_7677]
        split_ifs with hs
        · obtain ⟨g', a⟩ := s
          simp only at hs
          subst hs
          exact (h_loc_24746 (cls q) t' h_loc_780 fun _ => rfl).2 q (Finset.mem_filter.2 ⟨hq, rfl⟩) a
        · simp
      · show 0 ≤ padicValRat q (normalized_residue_map c t' 0 / _)
        simp
    · simp only [hq, ↓reduceIte]
      rcases w' with s | l | u
      · show 0 ≤ padicValRat q (normalized_residue_map c t' 0 / _)
        simp
      · show 0 ≤ padicValRat q (normalized_residue_map c t' (paired_bounds_of_iterate_le D' N M (.inr (.inl l))) / _)
        rw [normalized_quotient_eq_coordinate D' N M c t' hden]
        exact hPs q hq l
      · show 0 ≤ padicValRat q (normalized_residue_map c t' (paired_bounds_of_iterate_le D' N M (.inr (.inr ()))) / _)
        rw [normalized_quotient_eq_one D' N M c t' hu hden]
        simp
  · have h_loc_4795 : 2 * ((Q' : ℝ) * even_height_reindex) ≤ FilteredSectionBounds := by linarith
    have e2 : h * FilteredSectionBounds = J := by rw [hh]; field_simp
    have hQe : (Q' : ℝ) * (even_height_reindex * (h + 1)) ≤ J :=         by nlinarith [mul_le_mul_of_nonneg_left h_loc_4795 log_height_linear_family]
    intro w'
    rw [complexify_bivariate_identity, complexify_bivariate_identity]
    have hbound : |((normalized_residue_map c t' (h_loc_11901 none w') / normalized_residue_map c t' (exists_common_polynomial_denominator D' N) : ℚ) : ℝ)| ≤ Real.exp (even_height_reindex * (h + 1)) := by
      rcases w' with s | l
      · show |((normalized_residue_map c t' (auxiliary_variable_polynomial_transform D' N M b' none (.inl   s)) / normalized_residue_map c t' (exists_common_polynomial_denominator D' N) : ℚ) : ℝ)| ≤ _
        rw [normalized_residue_map_formula D' N M b' c t' hu h_le_7677]
        split_ifs with hs
        · obtain ⟨g', a⟩ := s
          simp only at hs
          subst hs
          exact (h_arg_566 t' h_loc_780 fun _ => rfl).2          a
        · simp only [Rat.cast_zero, abs_zero]
          positivity
      · show |((normalized_residue_map c t' 0 / _ : ℚ) : ℝ)| ≤ _
        simp only [map_zero, zero_div, Rat.cast_zero,        abs_zero]
        positivity
    have hmax : max 1 |((normalized_residue_map c t' (h_loc_11901 none w')      / normalized_residue_map c t' (exists_common_polynomial_denominator D' N) : ℚ) : ℝ)| ≤ Real.exp (even_height_reindex * (h + 1)) :=
      max_le (Real.one_le_exp (by positivity)) hbound
    calc (Q' : ℝ) * Real.log (max 1 |((normalized_residue_map c t'          (h_loc_11901 none w') / normalized_residue_map c t' (exists_common_polynomial_denominator D' N) : ℚ) : ℝ)|)
        ≤ Q' * (even_height_reindex * (h + 1)) := by
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          calc _ ≤ Real.log (Real.exp (even_height_reindex * (h +        1))) := Real.log_le_log (by positivity) hmax
            _ = _ := Real.log_exp _
      _ ≤ J := hQe
  · have hfin : ∑ᶠ q : Nat.Primes, (padicValRat q (t' (.inr (h_loc_10878 (some (if q ∈ Ps then some (cls q) else none))))) : ℝ) *
        Real.log (q : ℕ) = ∑ q ∈ Ps, (padicValRat q (valued_extension_condition_3 (cls q) (.inr (.inr 1))) : ℝ) * Real.log (q : ℕ) := by
      rw [finsum_eq_sum_of_support_subset _ (s := Ps) ?_]
      · refine Finset.sum_congr rfl fun q hq => ?_
        simp only [hq, ↓reduceIte]
        rfl
      · intro q hq
        rw [Function.mem_support] at hq
        by_contra hq'
        apply hq
        simp only [Finset.mem_coe] at hq'
        simp only [hq', ↓reduceIte]
        show (padicValRat q (1 : ℚ) : ℝ) * _ = 0
        simp
    rw [hfin]
    have h_loc_5629 : ∀ q ∈ Ps, (exists_invariant_of_bounded_degree (w q) q (𝒜.bilinear_map_mem_of_compatible c t ϑ (cls q)) - 1 -
        if 𝒜.ideal_multiplicity_le (cls q) then ((δ * (δ + 1) ^ 4 * (isa_101 + 1) : ℕ) : ℝ) * (infinite_place_bounds_1 + 1) else 0) * Real.log (q : ℕ) ≤
        (padicValRat q (valued_extension_condition_3 (cls q) (.inr (.inr 1))) : ℝ) * Real.log (q : ℕ) := by
      intro q hq
      refine mul_le_mul_of_nonneg_right ?_ (Real.log_natCast_nonneg _)
      have h1 := h_mem_868 (cls q) q (Finset.mem_filter.2 ⟨hq, rfl⟩)
      refine le_trans ?_ h1
      have : (complex_structure_intertwine δ (𝒜.ideal_multiplicity_le (cls q)) : ℝ) * (((isa_101 * infinite_place_bounds_1 : ℕ) : ℝ) + 1) ≤
          if 𝒜.ideal_multiplicity_le (cls q) then ((δ * (δ + 1) ^ 4 * (isa_101 + 1) : ℕ) : ℝ) * (infinite_place_bounds_1 + 1) else 0 := by
        unfold complex_structure_intertwine
        split_ifs
        · push_cast
          have hd : (0 : ℝ) ≤ δ * (δ + 1) ^ 4 := by positivity
          have hc0 : (0 : ℝ) ≤ isa_101 := Nat.cast_nonneg _
          have h_loc_8506 : (0 : ℝ) ≤ infinite_place_bounds_1 := Nat.cast_nonneg _
          nlinarith [mul_nonneg hd hc0, mul_nonneg hd h_loc_8506]
        · simp
      push_cast at this ⊢
      linarith
    have hsum := Finset.sum_le_sum h_loc_5629
    have h_lt_633 : 0 < ‖τ (𝒜.bilinear_map_mem_of_compatible c t ϑ 𝒜.inf)‖ := norm_pos_iff.2 ((map_ne_zero τ).2 (hbv _))
    have h_loc_20638 : 0 < |(prime_place_data (.inr (.inr 1)) : ℝ)| := abs_pos.2 (by exact_mod_cast h_arg_2080)
    have exh_100 : Real.log |(prime_place_data (.inr (.inr 1)) : ℝ)| ≤ Real.log 2 + Real.log ‖τ (𝒜.bilinear_map_mem_of_compatible c t ϑ 𝒜.inf)‖ := by
      rw [← Real.log_mul two_ne_zero h_lt_633.ne']
      exact Real.log_le_log h_loc_20638 h_arg_384
    have exc_100 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
    have h_lt_380 : (0 : ℝ) < k := by exact_mod_cast hk
    have valuation_condition_of_analytic_hypotheses : 2 * (k : ℝ) ≤ k' := by exact_mod_cast (by omega : 2 * k ≤ k')
    have h_le_4501 : 2 * (k : ℝ) ≤ J := by linarith
    have height_ratio_le : J / k' ≤ J / (2 * k) := div_le_div_of_nonneg_left h_loc_16021 (by positivity) valuation_condition_of_analytic_hypotheses
    have h_loc_2946 : J / (2 * k) = J / k - J / (2 * k) := by field_simp; ring
    have h1 : 1 ≤ J / (2 * k) := by rw [le_div_iff₀ (by positivity)]; linarith
    show J / k' ≤ _ - Real.log |((prime_place_data (.inr (.inr 1)) : ℚ) : ℝ)|
    linarith
  · exact hMb.trans (mul_le_mul_of_nonneg_right h_le_515 h_loc_16021)
  · intro p _ hp h_loc_18412
    obtain ⟨Q₀, R, h_ne_zero_368, h_mem_811, hR⟩ := complex_function_pairing p (by omega) h_loc_18412
    have hprime : ∀ f : Option φ, ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) Ω] [CharP Ω p]
        (x : WittCoordinateLift p (σ ⊕ NilpotentPeriodMap ν ζ φ δ) Ω) (r : WittCoordinateLift p (Fin (M f)) Ω), (normalized_residue_map c x (D' f)).coeff 0 ≠ 0 →
        (∀ a, normalized_residue_map c x (D' f) ^ N f * r a = normalized_residue_map c x (b' f a)) →
        ∃ R' ∈ weight_filtration_1 p (fun _ : Fin (M f) => n) (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) 1 ((2 * mul_106 isa_101 infinite_place_bounds_1 k + 2 : ℕ) : ℝ),
          ev _ _ (fun l => x (.inl l)) Q₀ = (x (slice_intersection_dimension_bound f (.inr (.inr 1)))).coeff 0 ^ p ^ (n - 1) * ev _ _ r R' :=
      fun f Ω _ _ _ _ x r hx hr => h_loc_24499 γ σ ν η ζ φ 𝒜 infinite_place_bounds_1 k (M f) (N f) f (D' f) (b' f) c p Ω x r Q₀
        (R (f.getD 𝒜.inf)) hn h_loc_13875 (fun i => h_arg_7604 _ i) (h_loc_16015 f) h_loc_22819 (hR _).1 (hR _).2.1 (hR _).2.2 hx hr
    have hK1 : ((2 * mul_106 isa_101 infinite_place_bounds_1 k + 2 : ℕ) : ℝ) ≤ k' := by exact_mod_cast (by omega : 2 * mul_106 isa_101 infinite_place_bounds_1 k + 2 ≤ k')
    have hK2 : (k : ℝ) + 1 ≤ k' := by exact_mod_cast (by omega : k + 1 ≤ k')
    have h_mem_1036 : ∀ o : Option (Option φ), ∃ R' ∈ weight_filtration_1 p (fun _ : PolynomialVariable σ φ M => n) (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) 1 (k' : ℝ),
        local_atlas_condition p n (normalized_residue_map c X (exists_common_polynomial_denominator D' N)) (fun w => normalized_residue_map c X (h_loc_11901 o w)) (h_loc_10878 o) Q₀ R' := by
      rintro (_ | _ | g)
      · obtain ⟨R', h1, h2⟩ := cyclotomic_coordinate_estimate D' N M b' c h_loc_8050 n hn none Q₀ _ (hprime none)
        exact ⟨R', mem_weight_filtration_mono_2 hK1 h1, h2⟩
      · obtain ⟨R', h1, h2⟩ := exists_weight_filtration_representative D' N M c h_loc_8050 n hn Q₀ k h_mem_811
        exact ⟨R', mem_weight_filtration_mono_2 hK2 h1, h2⟩
      · obtain ⟨R', h1, h2⟩ := cyclotomic_coordinate_estimate D' N M b' c h_loc_8050 n hn (some g) Q₀ _ (hprime (some g))
        exact ⟨R', mem_weight_filtration_mono_2 hK1 h1, h2⟩
    choose h_arg_3844 h_arg_223 using h_mem_1036
    exact ⟨Q₀, h_arg_3844, h_ne_zero_368, mem_weight_filtration_mono_2 h_le_515 h_mem_811, h_arg_223⟩

theorem bounded_family_weight_estimate {γ ι : Type} [Fintype γ] {F : MvPolynomial (γ ⊕ ι) ℤ} {s g Q T : ℕ} {J : ℝ} {c : γ → ℤ}
    (hF : four_term_bounds.Bounded_1 s F) (hγ : Fintype.card γ ≤ g) (hT : 2 * Q * s * (g + 1) ≤ T) (blo_104 : T ≤ J)
    (hc : ∀ x, T * derivation_finset_prod (c x) ≤ J) : has_negligible_height s Q J (normalized_residue_map c X F) := by
  refine ⟨(total_degree_residue_map_le c F).trans hF.1, fun a => ?_⟩
  have analytic_at_of_local_condition : ∀ x, 0 ≤ derivation_finset_prod (c x) := fun x => Real.log_nonneg (le_max_left _ _)
  have S0 : 0 ≤ ∑ x, derivation_finset_prod (c x) := Finset.sum_nonneg fun x _ => analytic_at_of_local_condition x
  have h₁ : derivation_finset_prod ((normalized_residue_map c (X : ι → MvPolynomial ι ℤ) F).coeff a) ≤ s + s * ∑ x, derivation_finset_prod (c x) := by
    refine (Real.log_le_iff_le_exp (by positivity)).2 (max_le (Real.one_le_exp (by positivity))
      ((abs_coeff_residue_map_le c F a).trans ?_))
    rw [Real.exp_add, Finset.mul_sum, Real.exp_sum]
    refine mul_le_mul ?_ (Finset.prod_le_prod₀ (fun _ _ => by positivity) fun x _ => ?_) (by positivity) (by positivity)
    · rw [← mul_one (s : ℝ), Real.exp_nat_mul]
      exact le_trans (by exact_mod_cast hF.2) (pow_le_pow_left₀ zero_le_two (by linarith [Real.add_one_le_exp (1 : ℝ)]) s)
    · rw [Real.exp_nat_mul, derivation_finset_prod, Real.exp_log (by positivity)]
      exact pow_le_pow_right₀ (le_max_left _ _) hF.1
  have hT' : (2 * Q * s * (g + 1) : ℝ) ≤ T := by exact_mod_cast hT
  have complex_block_matrix : 0 ≤ J := (Nat.cast_nonneg T).trans blo_104
  have h₂ : T * ∑ x, derivation_finset_prod (c x) ≤ (g + 1) * J := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_card_nsmul _ _ J fun x _ => hc x).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hγ.trans g.le_succ) complex_block_matrix
  have h₃ : 2 * Q * s * ∑ x, derivation_finset_prod (c x) ≤ J := le_of_mul_le_mul_left
    (a := (g : ℝ) + 1) (by linarith [mul_le_mul_of_nonneg_right hT' S0]) (by positivity)
  have h₄ : (0 : ℝ) ≤ Q * s * g := by positivity
  linarith [mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α := ℝ) Q)]

theorem degree_coeff_bound_variable {ι : Type} (v : ι) : four_term_bounds.Bounded_1 1 (X v : MvPolynomial ι ℤ) :=
  ⟨(totalDegree_X v).le, (IntegralPolynomialModel_1.coefficient_height_monomial_le _ _).trans_le (by norm_num)⟩

theorem bounded_rename_of_le {ι ι' : Type} (f : ι → ι') {g G : ℕ} (hG : g ≤ G) {P : MvPolynomial ι ℤ} (h : four_term_bounds.Bounded_1 g P) :
    four_term_bounds.Bounded_1 G (rename f P) := by
  refine (int_mvpoly_bifiltration ι').mono ⟨(totalDegree_rename_le f P).trans h.1, le_trans ?_ h.2⟩ hG
  conv_lhs => rw [P.as_sum, map_sum]
  refine (IntegralPolynomialModel_1.coefficient_height_sum_le_2 _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [rename_monomial, IntegralPolynomialModel_1.coefficient_height_monomial_le]

theorem period_polynomial_bounded {γ σ ν η ζ φ : Type} {𝒜 : NaturalScalarFamilyCondition γ (σ ⊕ ν) η ζ φ} {δ g G : ℕ} (h : four_term_bounds.parametric_polynomial_condition_1 g 𝒜) (hδ : δ ≤ g)
    (hG : g + 1 ≤ G) (f : Option φ) : (period_polynomial_bounds 𝒜 δ f).Bounded_1 G := by
  obtain ⟨h1, h2, h3, h4, h5, abv_100, h7⟩ := h
  have up : ∀ {q}, four_term_bounds.height_polynomial_bound g q → four_term_bounds.height_polynomial_bound G (q.map
      (rename (R := ℤ) (Sum.map (id : γ → γ) (padic_complex_valuation_partial_deriv (σ := σ) (ν := ν) (ζ := ζ) (φ := φ) (δ := δ)))).toRingHom) := fun hq =>
    ⟨Polynomial.natDegree_map_le.trans (hq.1.trans (by omega)), fun k => by
      rw [Polynomial.coeff_map]
      exact bounded_rename_of_le _ (by omega) (hq.2 k)⟩
  have var : ∀ v, four_term_bounds.Bounded_1 G (X v : MvPolynomial (γ ⊕ (σ ⊕ NilpotentPeriodMap ν ζ φ δ)) ℤ) := fun v =>
    (int_mvpoly_bifiltration _).mono (degree_coeff_bound_variable v) (by omega)
  have new : ∀ v : Fin δ → γ ⊕ (σ ⊕ NilpotentPeriodMap ν ζ φ δ),
      four_term_bounds.height_polynomial_bound G (∑ k : Fin δ, Polynomial.C (X (v k) : MvPolynomial _ ℤ) * Polynomial.X ^ (k : ℕ)) := fun v =>
    ⟨Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ =>
      (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega), fun k => by
      rw [Polynomial.finset_sum_coeff]
      refine (int_mvpoly_bifiltration _).mono ((int_mvpoly_bifiltration _).bound_of_disjoint_prime_supports (a := 1) (c := δ) _ _ (by simp) fun j _ => ?_) (by omega)
      rw [Polynomial.coeff_C_mul_X_pow]
      split_ifs
      exacts [degree_coeff_bound_variable _, (int_mvpoly_bifiltration _).exists_bounded_local_ideal_expansion 1]⟩
  exact ⟨⟨bounded_rename_of_le _ (by omega) h1, var _, var _⟩, ⟨up h2, up (h3 _), new _⟩, fun j => up (h4 _ j),
    fun i => ⟨up (h5 _ i), up (abv_100 _ i), up (h7 _ i), new _, new _⟩⟩

variable (isa_101 : ℕ → ℕ → ℕ) (upper_half_plane_twist even_height_reindex ce : ℕ → ℕ)

def degree_scaled_generator_bound (δ n : ℕ) : ℕ := δ * (δ + 1) ^ 4 * (isa_101 δ n + 1)
def genus_polynomial_size_bound (g : ℕ) : ℕ := isa_101 g g * g + mul_106 (isa_101 g g) g g + g + 1
def polynomial_degree_cutoff_1 (g : ℕ) : ℕ :=
  (g + 1) * ((ce (genus_polynomial_size_bound isa_101 g) + 1) * ce (genus_polynomial_size_bound isa_101 g)) + 2 * ce (genus_polynomial_size_bound isa_101 g) + 2
def polynomial_height_cutoff (g : ℕ) : ℕ :=
  2 * genus_polynomial_size_bound isa_101 g + upper_half_plane_twist (genus_polynomial_size_bound isa_101 g) + even_height_reindex (genus_polynomial_size_bound isa_101 g) + polynomial_degree_cutoff_1 isa_101 ce g
def matrix_card_bound_1 (g : ℕ) : ℕ :=
  2 * polynomial_height_cutoff isa_101 upper_half_plane_twist even_height_reindex ce g * (g + 1) + (g + 1) * (g * (2 * g) + (g + 2)) + (g + 1) * ce (genus_polynomial_size_bound isa_101 g) + 6 * g + 4

variable {isa_101 upper_half_plane_twist even_height_reindex ce}

theorem four_term_bound_of_family_growth (h_loc_8050 : cyclotomic_coordinate_condition) (hP : ∀ δ n, parametric_degree_condition δ n (isa_101 δ n)) (h_loc_24499 : ∀ δ n g, δ ≤ g → n ≤ g → isa_101 δ n ≤ isa_101 g g)
    (hF : number_field_exponent_condition upper_half_plane_twist) (hI : polynomial_exponent_bound_1 even_height_reindex) (hC : finite_family_growth_condition_1 ce) :
    four_term_bounds.local_height_size_condition (degree_scaled_generator_bound isa_101) (matrix_card_bound_1 isa_101 upper_half_plane_twist even_height_reindex ce) := by
  classical
  intro exists_integral_lift_of_integer intertwining_operator_comparison h_loc_22416 δ n γ σ ν η ζ φ _ _ _ _ _ _ 𝒜 infinite_place_bounds_1 k g m hn hk h_loc_999 h_arg_7604 hg hA
  have c1 := h_loc_24499 δ n g (by omega) (by omega)
  have c2 : isa_101 δ n * infinite_place_bounds_1 ≤ isa_101 g g * g := Nat.mul_le_mul c1 (by omega)
  have curve_point_vanishing_of_fiber_hypotheses : mul_106 (isa_101 δ n) infinite_place_bounds_1 k ≤ mul_106 (isa_101 g g) g g := by
    unfold mul_106
    gcongr <;> omega
  simp only [four_term_bounds.comparison_size_bound, Function.comp]
  obtain ⟨S, hS⟩ : ∃ S, S = matrix_card_bound_1 isa_101 upper_half_plane_twist even_height_reindex ce g := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K, K = polynomial_height_cutoff isa_101 upper_half_plane_twist even_height_reindex ce g := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = polynomial_degree_cutoff_1 isa_101 ce g := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G, G = genus_polynomial_size_bound isa_101 g := ⟨_, rfl⟩
  rw [← hS]
  rw [matrix_card_bound_1, ← hK, ← hG] at hS
  rw [polynomial_height_cutoff, ← hs, ← hG] at hK
  rw [polynomial_degree_cutoff_1, ← hG] at hs
  rw [genus_polynomial_size_bound] at hG
  have poly : ∀ {q : Polynomial (MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ)}, four_term_bounds.height_polynomial_bound g q → four_term_bounds.height_polynomial_bound G q := fun h =>
    ⟨h.1.trans (by omega), fun i => (int_mvpoly_bifiltration _).mono (h.2 i) (by omega)⟩
  have hA' : four_term_bounds.parametric_polynomial_condition_1 G 𝒜 := ⟨(int_mvpoly_bifiltration _).mono hA.1 (by omega), poly hA.2.1, fun f => poly (hA.2.2.1 f),
    fun f i => poly (hA.2.2.2.1 f i), fun f i => poly (hA.2.2.2.2.1 f i), fun f i => poly (hA.2.2.2.2.2.1 f i),
    fun f i => poly (hA.2.2.2.2.2.2 f i)⟩
  choose D' M N b' h_loc_16015 hM hN hD hb using fun f : Option φ => hC _ η ζ (period_polynomial_bounds 𝒜 δ f) (isa_101 δ n * infinite_place_bounds_1) (mul_106 (isa_101 δ n) infinite_place_bounds_1 k) G
    (𝒜.monic.1.map _) (fun i => (𝒜.monic.2 _ i).map _) (by omega) (period_polynomial_bounded hA (by omega) (by omega) f)
  have period_growth_bounds : Fintype.card (Option φ) ≤ g + 1 := by rw [Fintype.card_option]; omega
  have local_section_transform_1 : 2 * K + 2 * K * g ≤ 2 * K * (g + 1) := le_of_eq (by ring)
  have h_loc_14065 := h_loc_22416 σ (NilpotentPeriodMap ν ζ φ δ) (PolynomialVariable σ φ M) (Option φ) n K S m hn (by omega) (by
    have h₁ : ∑ f, M f ≤ (g + 1) * ce G :=
      (Finset.sum_le_card_nsmul _ _ _ fun f _ => hM f).trans (Nat.mul_le_mul_right _ period_growth_bounds)
    have h₂ : (Fintype.card φ + 1) * (Fintype.card ζ * (2 * δ) + (δ + 2)) ≤ (g + 1) * (g * (2 * g) + (g + 2)) := by
      gcongr <;> omega
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_option, Fintype.card_sigma,
      Fintype.card_unit]
    omega)
  generalize intertwining_operator_comparison S m = T at h_loc_14065 ⊢
  have t1 : T * (2 * even_height_reindex G + 1) ≤ T * S := Nat.mul_le_mul_left T (by omega)
  have t2 : T * (2 * K * (g + 1)) ≤ T * S := Nat.mul_le_mul_left T (by omega)
  have hk₂ : 0 < mul_106 (isa_101 δ n) infinite_place_bounds_1 k := Nat.succ_pos _
  refine witt_parameter_estimate h_loc_8050 𝒜 hn hk h_loc_999 h_arg_7604 (hP δ n) h_loc_16015
    (fun f => hF γ σ ν η ζ φ 𝒜 δ k _ _ _ _ G f _ _ hA' (by omega) hk₂ (h_loc_16015 _))
    (hI γ σ ν η ζ φ 𝒜 δ k _ _ _ _ G _ _ hA' (by omega) hk₂ (h_loc_16015 _)) (by omega) (fun J c blo_104 hc => ?_) h_loc_14065
    (by linarith [show 2 * k + 1 ≤ S by omega]) (by linarith [show 1 ≤ S by omega, Nat.zero_le T])
  have negligible_height_of_weight_bound : ∀ {a} {F : MvPolynomial (γ ⊕ (σ ⊕ NilpotentPeriodMap ν ζ φ δ)) ℤ}, (int_mvpoly_bifiltration _).F a F → a ≤ K → has_negligible_height K T J (normalized_residue_map c X F) :=
    fun h ha => bounded_family_weight_estimate ((int_mvpoly_bifiltration _).mono h ha) (by omega : Fintype.card γ ≤ g) (by linarith [Nat.zero_le S]) blo_104 hc
  have prod : ∀ t : Finset (Option φ), (int_mvpoly_bifiltration _).F ((g + 1) * ((ce G + 1) * ce G)) (∏ f ∈ t, D' f ^ (N f + 1)) :=
    fun t => (int_mvpoly_bifiltration _).witt_filtration_finset_prod _ _ ((Finset.card_le_univ t).trans period_growth_bounds) fun f _ =>
      (int_mvpoly_bifiltration _).pow (hD f) (Nat.succ_le_succ (hN f))
  have den := (int_mvpoly_bifiltration _).mul (degree_coeff_bound_variable period_variable) (prod Finset.univ)
  refine ⟨negligible_height_of_weight_bound den (by omega), ?_, ?_⟩
  · rintro f (w | w)
    · rw [auxiliary_variable_polynomial_transform, Sum.elim_inl]
      split_ifs
      · exact negligible_height_of_weight_bound ((int_mvpoly_bifiltration _).mul ((int_mvpoly_bifiltration _).mul ((int_mvpoly_bifiltration _).mul (degree_coeff_bound_variable _) (hb _ _)) (hD _)) (prod _)) (by omega)
      · exact negligible_height_of_weight_bound ((int_mvpoly_bifiltration _).exists_bounded_local_ideal_expansion 0) K.zero_le
    · exact negligible_height_of_weight_bound ((int_mvpoly_bifiltration _).exists_bounded_local_ideal_expansion 0) K.zero_le
  · rintro (w | w | w)
    exacts [negligible_height_of_weight_bound ((int_mvpoly_bifiltration _).exists_bounded_local_ideal_expansion 0) K.zero_le, negligible_height_of_weight_bound ((int_mvpoly_bifiltration _).mul den (degree_coeff_bound_variable _)) (by omega),
      negligible_height_of_weight_bound (prod _) (by omega)]

end w_arith.exists_symplectic_action_with_shift.Loc.Sized_1
