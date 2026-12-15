module
public import P.LevelPolynomialData_M77217
public import P.DiscriminantErrorAbsorption_M84285
public import P.EtaleSolutionCombinedBound_M98778

@[expose] public section

noncomputable section
namespace w_arith.Roth_1

theorem elimination_degree_bound_spec (n d t : ℕ) :
    n ≤ level_elimination_degree_bound n d t ∧ 3 ≤ level_elimination_degree_bound n d t ∧ 2 * level_degree_growth_bound n d t ^ 2 + 7 ≤ level_elimination_degree_bound n d t := by
  have h : n ≤ polynomial_elimination_degree_bound n d t := by
    unfold polynomial_elimination_degree_bound polynomial_degree_bound_of_dimension_and_order
    generalize polynomial_rank_bound (2 * (n - 1)) (polynomial_degree_bound_three_params n d t) = a
    generalize polynomial_complexity_bound_5 n d t = b
    generalize polynomial_degree_bound_three_params n d t = c
    omega
  unfold level_elimination_degree_bound
  generalize level_degree_growth_bound n d t ^ 2 = a
  generalize polynomial_elimination_degree_bound n d t = b at h ⊢
  generalize (d + 2 * degree_growth_bound_6 d t + 2) ^ 8 = c
  refine ⟨?_, by omega, by omega⟩
  nlinarith

theorem degree_growth_le_elimination_bound (n d t : ℕ) :
    Fintype.card (level_polynomial_data (level_degree_growth_bound n d t ^ 2 + 1)) ≤ level_elimination_degree_bound n d t ∧
      Fintype.card (level_polynomial_index (level_degree_growth_bound n d t ^ 2 + 1)) ≤ level_elimination_degree_bound n d t ∧
      Fintype.card (bounded_index_type (level_degree_growth_bound n d t ^ 2 + 1)) ≤ level_elimination_degree_bound n d t := by
  have hk := (elimination_degree_bound_spec n d t).2.2
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  generalize level_degree_growth_bound n d t ^ 2 = a at hk ⊢
  omega

theorem polynomial_estimate_mono_beta {n d : ℕ} {κ β β' C : ℝ} {F : MvPolynomial (Fin 2) ℤ} (hC : 0 ≤ C) (hβ : β' ≤ β)
    (h : binary_form_size_condition n d κ β' C F) : binary_form_size_condition n d κ β C F := by
  intro x y hxy hm hH
  have hL := log_coeff_mass_nonneg F
  have h0 : 0 ≤ Real.log (adic_lifting_index x y) := le_trans (mul_nonneg hC (by linarith)) hH
  have h1 := h x y hxy hm hH
  nlinarith [mul_nonneg (sub_nonneg.2 hβ) h0]

theorem auxiliary_estimate_mono_beta {n d : ℕ} {κ β β' C : ℝ} {F : MvPolynomial (Fin 2) ℤ} (hC : 0 ≤ C) (hβ : β' ≤ β)
    (h : ridout_polynomial_bound n d κ β' C F) : ridout_polynomial_bound n d κ β C F := by
  intro S hS x y hxy hm hH
  have hL := log_coeff_mass_nonneg F
  have h0 : 0 ≤ Real.log (adic_lifting_index x y) := le_trans (mul_nonneg hC (by linarith)) hH
  have h1 := h S hS x y hxy hm hH
  nlinarith [mul_nonneg (sub_nonneg.2 hβ) h0]

theorem degree_estimate_mono_beta {n d : ℕ} {κ β β' C : ℝ} {F : MvPolynomial (Fin 2) ℤ} (hC : 0 ≤ C) (hβ : β' ≤ β)
    (h : ridout_form_bound n d κ β' C F) : ridout_form_bound n d κ β C F := by
  intro S hS x y hxy hm h_loc_22687
  rcases h S hS x y hxy hm h_loc_22687 with h1 | h1
  · exact Or.inl h1
  · by_cases hH : C * (1 + Real.log (CompatibleTorsionAction F)) ≤ Real.log (adic_lifting_index x y)
    · have hL := log_coeff_mass_nonneg F
      have h0 : 0 ≤ Real.log (adic_lifting_index x y) := le_trans (mul_nonneg hC (by linarith)) hH
      exact Or.inr (by nlinarith [mul_nonneg (sub_nonneg.2 hβ) h0])
    · exact Or.inl (not_le.mp hH)

theorem polynomial_estimate_of_neg_exponent {n d : ℕ} {κ β C : ℝ} {F : MvPolynomial (Fin 2) ℤ} (hC : 1 ≤ C)
    (hneg : (d : ℝ) - κ - 2 * β < 0) : binary_form_size_condition n d κ β C F := by
  intro x y _ _ hH
  have hL := log_coeff_mass_nonneg F
  have h0 : 0 < Real.log (adic_lifting_index x y) := by nlinarith
  have hN : 0 ≤ projective_height_1 (n - 1) (exists_partial_specialization_lift F x y) := Finset.sum_nonneg fun l hl =>
    mul_nonneg (Nat.cast_nonneg _)
      (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hl).one_lt.le))
  nlinarith [mul_neg_of_neg_of_pos hneg h0]

theorem polynomial_estimate_of_uniform_bound {C : ℕ → ℕ → ℕ → ℕ} (h : ridout_binary_size_spec C) : ridout_approximation_condition_1 := by
  intro n d hn hd β hβ _
  obtain ⟨t, ht⟩ := exists_nat_one_div_lt hβ
  exact ⟨C n d t, fun κ hκ F hF => polynomial_estimate_mono_beta (Nat.cast_nonneg _) ht.le (h n d t hn hd κ hκ F hF)⟩

theorem auxiliary_estimate_of_uniform_bound {C : ℕ → ℕ → ℕ → ℕ} (h : effective_ridout_bound C) : ridout_height_condition := by
  intro n d hn hd β hβ _
  obtain ⟨t, ht⟩ := exists_nat_one_div_lt hβ
  exact ⟨C n d t, fun κ hκ F hF => auxiliary_estimate_mono_beta (Nat.cast_nonneg _) ht.le (h n d t hn hd κ hκ F hF)⟩

theorem degree_estimate_of_uniform_bound {C : ℕ → ℕ → ℕ → ℕ} (h : ridout_constant_spec C) : ridout_exponent_condition := by
  intro n d hn hd β hβ _
  obtain ⟨t, ht⟩ := exists_nat_one_div_lt hβ
  exact ⟨C n d t, fun κ hκ F hF => degree_estimate_mono_beta (Nat.cast_nonneg _) ht.le (h n d t hn hd κ hκ F hF)⟩

theorem ridout_of_explicit_bound {C : ℕ → ℕ → ℕ} (h : RidoutWith_1 C) : effective_ridout_condition_2 := by
  intro d hd ε hε _
  obtain ⟨t, ht⟩ := exists_nat_one_div_lt hε
  refine ⟨C d t, fun f hf hirr α hα S hS x y hx hy hxy hY => ?_⟩
  have h1 : (1 : ℝ) ≤ y := by exact_mod_cast hy
  exact lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_le h1 (by linarith))
    (h d t hd f hf hirr α hα S hS x y hx hy hxy hY)

theorem uniform_estimate_of_explicit_bound {C : ℕ → ℕ} (h : ridout_bound_at_reciprocal_successors C) : ridout_bound_condition := by
  intro ε hε
  obtain ⟨t, ht⟩ := exists_nat_one_div_lt hε
  refine ⟨C t, fun a b c ha hb hab hc hC => ?_⟩
  have hr : (1 : ℝ) ≤ ((∏ p ∈ (a * b * c).primeFactors, p : ℕ) : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2
      (Finset.prod_ne_zero_iff.2 fun p hp => (Nat.prime_of_mem_primeFactors hp).ne_zero)
  exact lt_of_lt_of_le (h t a b c ha hb hab hc hC) (Real.rpow_le_rpow_of_exponent_le hr (by linarith))

theorem elimination_degree_estimate {adm : ℕ → ℕ → ℝ → Prop} {J₀ Q : ℕ → ℕ → ℕ → ℕ}
    (hC : ∀ n d t : ℕ, 2 ≤ n → 3 ≤ d →
      DifferentialHypotheses (level_polynomial_data (level_degree_growth_bound n d t ^ 2 + 1)) (level_polynomial_index (level_degree_growth_bound n d t ^ 2 + 1)) (bounded_index_type (level_degree_growth_bound n d t ^ 2 + 1))
        n 2 (level_elimination_degree_bound n d t) (J₀ n d t) (Q n d t))
    (hP : admissible_degree_condition adm) (hL : polynomial_approximation_criterion) (hS : polynomial_reduction_property_1) :
    admissible_complexity_condition adm fun n d t => elimination_degree_bound (auxiliary_degree_bound (J₀ n d t) (Q n d t) (level_elimination_degree_bound n d t)) d := by
  intro n d t hn hd κ hκ F hF
  by_cases hβ : 2 * (1 / ((t : ℝ) + 1)) ≤ d - κ
  swap
  · exact polynomial_estimate_of_neg_exponent (by unfold elimination_degree_bound; exact_mod_cast Nat.one_le_iff_ne_zero.2 (by positivity))
      (by linarith)
  obtain ⟨K, h, e, t₀, hG, hN⟩ := hP n d t hn hd κ hκ hβ
  exact hS n d _ κ _ hd
    (fun F' hF' ha => hL n d _ _ K h e t₀ _ _ κ _ hd hG hN (hC n d t hn hd) F' hF' ha) F hF

theorem elimination_degree_growth_bound {constantSizeC_1 : ℕ → ℕ} (hM : exists_polynomial_trace_realization_2) (hC : constant_size_condition constantSizeC_1) (n d t : ℕ) (hn : 0 < n) :
    ∃ J₀ Q : ℕ, DifferentialHypotheses (level_polynomial_data (level_degree_growth_bound n d t ^ 2 + 1)) (level_polynomial_index (level_degree_growth_bound n d t ^ 2 + 1))
      (bounded_index_type (level_degree_growth_bound n d t ^ 2 + 1)) n 2 (level_elimination_degree_bound n d t) J₀ Q := by
  have hk := elimination_degree_bound_spec n d t
  have hc := degree_growth_le_elimination_bound n d t
  obtain ⟨𝒯, hT, h⟩ := hC (level_polynomial_data _) (level_polynomial_index _) (bounded_index_type _) n 2 (level_elimination_degree_bound n d t) hc.1 hc.2.1 hc.2.2 hn
    hk.1 (by omega)
  obtain ⟨J₀, Q, hH⟩ := exists_uniform_polynomial_trace_realization hM 𝒯 fun T hT' => (hT T hT').1
  exact ⟨_, _, h J₀ Q hH⟩

theorem restrict_admissible_degree_bound {adm h_loc_106 : ℕ → ℕ → ℝ → Prop} {C : ℕ → ℕ → ℕ → ℕ} (hA : ∀ n d κ, h_loc_106 n d κ → adm n d κ)
    (h : admissible_complexity_condition adm C) : admissible_complexity_condition h_loc_106 C :=
  fun n d t hn hd κ hκ F hF => h n d t hn hd κ (hA n d κ hκ) F hF

theorem restrict_admissible_height_bound {adm h_loc_106 : ℕ → ℕ → ℝ → Prop} {C : ℕ → ℕ → ℕ → ℕ} (hA : ∀ n d κ, h_loc_106 n d κ → adm n d κ)
    (h : admissible_bound_condition adm C) : admissible_bound_condition h_loc_106 C :=
  fun n d t hn hd κ hκ F hF => h n d t hn hd κ (hA n d κ hκ) F hF

theorem joint_polynomial_estimates {constantSizeC_1 : ℕ → ℕ} (hM : exists_polynomial_trace_realization_2) (hC : constant_size_condition constantSizeC_1) (hP : polynomial_bound_condition_1) (hL : polynomial_approximation_criterion)
    (hS : polynomial_reduction_property_1) (hCS : admissible_bound_of_complexity_condition) (h_le_1485 : weight_filtration_condition) (hR : polynomial_atlas_property) (hA : local_polynomial_lift_condition) (hK : effective_ridout_of_degree_dimension) :
    ridout_approximation_condition_1 ∧ ridout_height_condition ∧ ridout_exponent_condition ∧ effective_ridout_condition_2 ∧ ridout_bound_condition := by
  choose! J₀ Q h_loc_10616 using elimination_degree_growth_bound hM hC
  have h := elimination_degree_estimate (J₀ := J₀) (Q := Q) (fun n d t hn _ => h_loc_10616 n d t (by omega)) hP hL hS
  have hs := hCS _ _ h
  exact ⟨polynomial_estimate_of_uniform_bound h, auxiliary_estimate_of_uniform_bound hs, degree_estimate_of_uniform_bound (h_le_1485 _ _ hs), ridout_of_explicit_bound (hR _ (restrict_admissible_height_bound hK hs)),
    uniform_estimate_of_explicit_bound (hA _ (restrict_admissible_degree_bound hK h))⟩

theorem exists_degree_dimension_bound {constantSizeC_1 : ℕ → ℕ} (hM : exists_polynomial_trace_realization_2) (hC : constant_size_condition constantSizeC_1) (hP : admissible_degree_condition degree_dimension_condition)
    (hL : polynomial_approximation_criterion) (hS : polynomial_reduction_property_1) (hCS : admissible_bound_of_complexity_condition) (h_le_1485 : weight_filtration_condition) (hR : polynomial_atlas_property) (hA : local_polynomial_lift_condition) :
    (∃ C : ℕ → ℕ → ℕ → ℕ, admissible_complexity_condition degree_dimension_condition C ∧ admissible_bound_condition degree_dimension_condition C ∧ admissible_polynomial_bound_1 degree_dimension_condition C) ∧
      effective_ridout_condition_2 ∧ ridout_bound_condition := by
  choose! J₀ Q h_loc_10616 using elimination_degree_growth_bound hM hC
  have h := elimination_degree_estimate (J₀ := J₀) (Q := Q) (fun n d t hn _ => h_loc_10616 n d t (by omega)) hP hL hS
  have hs := hCS _ _ h
  exact ⟨⟨_, h, hs, h_le_1485 _ _ hs⟩, ridout_of_explicit_bound (hR _ hs), uniform_estimate_of_explicit_bound (hA _ h)⟩

theorem iterated_degree_bound_spec {B : ℕ → ℕ} (hB : polynomial_bound_condition B) (hP : polynomial_bound_condition_1) (hL : polynomial_approximation_criterion)
    (hS : polynomial_reduction_property_1) (hCS : admissible_bound_of_complexity_condition) (h_le_1485 : weight_filtration_condition) (hR : polynomial_atlas_property) (hA : local_polynomial_lift_condition) (hK : effective_ridout_of_degree_dimension) :
    ridout_binary_size_spec (iterated_degree_bound_of_growth_function B) ∧ effective_ridout_bound (iterated_degree_bound_of_growth_function B) ∧ ridout_constant_spec (iterated_degree_bound_of_growth_function B) ∧ RidoutWith_1 (derived_uniform_bound (iterated_degree_bound_of_growth_function B)) ∧
      ridout_bound_at_reciprocal_successors (iterated_degree_bound_3 (iterated_degree_bound_of_growth_function B)) := by
  have h : ridout_binary_size_spec (iterated_degree_bound_of_growth_function B) := elimination_degree_estimate (J₀ := fun n d t => B (level_elimination_degree_bound n d t))
    (Q := fun n d t => B (level_elimination_degree_bound n d t))
    (fun n d t hn _ => hB _ _ _ n 2 (level_elimination_degree_bound n d t) (degree_growth_le_elimination_bound n d t).1 (degree_growth_le_elimination_bound n d t).2.1
      (degree_growth_le_elimination_bound n d t).2.2 (by omega) (elimination_degree_bound_spec n d t).1 (by have := (elimination_degree_bound_spec n d t).2.1; omega))
    hP hL hS
  have hs := hCS _ _ h
  exact ⟨h, hs, h_le_1485 _ _ hs, hR _ (restrict_admissible_height_bound hK hs), hA _ (restrict_admissible_degree_bound hK h)⟩

theorem differential_hypotheses_of_polynomial_bound {B : ℕ → ℕ} (hB : polynomial_bound_condition B) (n d t : ℕ) (hn : 2 ≤ n) :
    DifferentialHypotheses (level_polynomial_data (level_degree_growth_bound n d t ^ 2 + 1)) (level_polynomial_index (level_degree_growth_bound n d t ^ 2 + 1)) (bounded_index_type (level_degree_growth_bound n d t ^ 2 + 1))
      n 2 (level_elimination_degree_bound n d t) (B (level_elimination_degree_bound n d t)) (B (level_elimination_degree_bound n d t)) :=
  hB _ _ _ n 2 (level_elimination_degree_bound n d t) (degree_growth_le_elimination_bound n d t).1 (degree_growth_le_elimination_bound n d t).2.1 (degree_growth_le_elimination_bound n d t).2.2
    (by omega) (elimination_degree_bound_spec n d t).1 (by have := (elimination_degree_bound_spec n d t).2.1; omega)

theorem iterated_degree_bounds {B : ℕ → ℕ} (hB : polynomial_bound_condition B) (hP : admissible_degree_condition degree_dimension_condition) (hL : polynomial_approximation_criterion)
    (hS : polynomial_reduction_property_1) (hCS : admissible_bound_of_complexity_condition) (h_le_1485 : weight_filtration_condition) (hR : polynomial_atlas_property) (hA : local_polynomial_lift_condition) :
    admissible_complexity_condition degree_dimension_condition (iterated_degree_bound_of_growth_function B) ∧ admissible_bound_condition degree_dimension_condition (iterated_degree_bound_of_growth_function B) ∧ admissible_polynomial_bound_1 degree_dimension_condition (iterated_degree_bound_of_growth_function B) ∧
      RidoutWith_1 (derived_uniform_bound (iterated_degree_bound_of_growth_function B)) ∧ ridout_bound_at_reciprocal_successors (iterated_degree_bound_3 (iterated_degree_bound_of_growth_function B)) := by
  have h : admissible_complexity_condition degree_dimension_condition (iterated_degree_bound_of_growth_function B) := elimination_degree_estimate (J₀ := fun n d t => B (level_elimination_degree_bound n d t))
    (Q := fun n d t => B (level_elimination_degree_bound n d t)) (fun n d t hn _ => differential_hypotheses_of_polynomial_bound hB n d t hn) hP hL hS
  have hs := hCS _ _ h
  exact ⟨h, hs, h_le_1485 _ _ hs, hR _ hs, hA _ h⟩

def iterated_degree_and_uniform_bounds_computable : Prop := ∀ B : ℕ → ℕ, Computable B →
  Computable (fun a : ℕ × ℕ × ℕ => iterated_degree_bound_of_growth_function B a.1 a.2.1 a.2.2) ∧
    Computable (fun a : ℕ × ℕ => derived_uniform_bound (iterated_degree_bound_of_growth_function B) a.1 a.2)

theorem joint_effective_estimates {B : ℕ → ℕ} (hB : polynomial_bound_condition B) (coordinate_transform : Computable B) (hc : iterated_degree_and_uniform_bounds_computable)
    (hP : polynomial_bound_condition_1) (hL : polynomial_approximation_criterion) (hS : polynomial_reduction_property_1) (hCS : admissible_bound_of_complexity_condition) (h_le_1485 : weight_filtration_condition)
    (hR : polynomial_atlas_property) (hA : local_polynomial_lift_condition) (hK : effective_ridout_of_degree_dimension) : ridout_local_condition ∧ ridout_bound_spec ∧ effective_ridout_conjecture := by
  obtain ⟨h1, -, h3, h4, -⟩ := iterated_degree_bound_spec hB hP hL hS hCS h_le_1485 hR hA hK
  exact ⟨⟨_, (hc B coordinate_transform).1, h1⟩, ⟨_, (hc B coordinate_transform).1, h3⟩, ⟨_, (hc B coordinate_transform).2, h4⟩⟩

theorem degree_growth_composition_bound {B : ℕ → ℕ} (hB : polynomial_bound_condition B) (hP : admissible_degree_condition degree_dimension_condition) (hL : polynomial_approximation_criterion)
    (hS : polynomial_reduction_property_1) (hCS : admissible_bound_of_complexity_condition) (h_le_1485 : weight_filtration_condition) (hR : polynomial_atlas_property) (hA : local_polynomial_lift_condition) (h_loc_17789 : degree_growth_condition_7) :
    polynomial_system_bounds_1 degree_growth_bound_3 (fun d t => iterated_degree_bound_of_growth_function B (degree_growth_bound_3 d t) d (unary_polynomial_degree_bound t)) ∧
      uniform_system_bounds degree_growth_bound_3 (fun d t => iterated_degree_bound_of_growth_function B (degree_growth_bound_3 d t) d (unary_polynomial_degree_bound t)) := by
  obtain ⟨h1, h2, -⟩ := iterated_degree_bounds hB hP hL hS hCS h_le_1485 hR hA
  exact h_loc_17789 _ h1 h2

theorem computable_bounds_of_dimension {B : ℕ → ℕ} (hB : polynomial_bound_condition B) (coordinate_transform : Computable B) (hc : iterated_degree_and_uniform_bounds_computable)
    (hP : admissible_degree_condition degree_dimension_condition) (hL : polynomial_approximation_criterion) (hS : polynomial_reduction_property_1) (hCS : admissible_bound_of_complexity_condition) (h_le_1485 : weight_filtration_condition)
    (hR : polynomial_atlas_property) (hA : local_polynomial_lift_condition) : exists_computable_admissible_complexity ∧ effective_ridout_conjecture := by
  obtain ⟨h1, -, -, h4, -⟩ := iterated_degree_bounds hB hP hL hS hCS h_le_1485 hR hA
  exact ⟨⟨_, (hc B coordinate_transform).1, h1⟩, ⟨_, (hc B coordinate_transform).2, h4⟩⟩

end w_arith.Roth_1
