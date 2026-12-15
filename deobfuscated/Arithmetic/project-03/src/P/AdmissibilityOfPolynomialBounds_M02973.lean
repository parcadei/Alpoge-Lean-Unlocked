module
public import P.DegreeGrowthBound_M10391
public import P.DiscriminantErrorAbsorption_M84285
public import P.EtaleSolutionCombinedBound_M98778

@[expose] public section

noncomputable section
namespace w_arith.Roth_1

theorem elimination_degree_bound_lower_bounds (n d t : ℕ) : n ≤ polynomial_elimination_degree_bound n d t ∧ 3 ≤ polynomial_elimination_degree_bound n d t ∧ 4 * (d + 2) ≤ polynomial_elimination_degree_bound n d t := by
  unfold polynomial_elimination_degree_bound polynomial_degree_bound_of_dimension_and_order
  generalize polynomial_rank_bound (2 * (n - 1)) (polynomial_degree_bound_three_params n d t) = a
  generalize polynomial_complexity_bound_5 n d t = b
  generalize polynomial_degree_bound_three_params n d t = c
  omega

theorem shift_parameter_to_error {d : ℕ} {κ β C : ℝ} {F : MvPolynomial (Fin 2) ℤ} (h : binary_polynomial_growth d (κ + β) 0 C F) :
    binary_polynomial_growth d κ β C F := by
  intro x y hxy hm hH
  have e : (d : ℝ) - κ - β = d - (κ + β) - 0 := by ring
  rw [e]
  exact h x y hxy hm hH

theorem error_bound_mono {d : ℕ} {κ β β' C : ℝ} {F : MvPolynomial (Fin 2) ℤ} (hC : 0 ≤ C) (hβ : β' ≤ β)
    (h : binary_polynomial_growth d κ β' C F) : binary_polynomial_growth d κ β C F := by
  intro x y hxy hm hH
  have hL := log_coeff_mass_nonneg F
  have h0 : 0 ≤ Real.log (adic_lifting_index x y) := le_trans (mul_nonneg hC (by linarith)) hH
  have h1 := h x y hxy hm hH
  nlinarith [mul_nonneg (sub_nonneg.2 hβ) h0]

theorem admissibility_of_polynomial_bounds {adm : ℕ → ℕ → ℝ → Prop} {J₀ Q : ℕ → ℕ → ℕ}
    (hC : ∀ n d t : ℕ, 2 ≤ n → 3 ≤ d →
      DifferentialHypotheses (Fin 3) Unit (Fin 2) n 2 (polynomial_elimination_degree_bound n d t) (J₀ n (polynomial_elimination_degree_bound n d t)) (Q n (polynomial_elimination_degree_bound n d t)))
    (hP : admissible_polynomial_family adm) (hL : polynomial_reduction_condition_3) (hS : degree_growth_polynomial_complexity_condition) :
    admissible_polynomial_bound adm fun n d t => elimination_degree_bound (auxiliary_degree_bound (J₀ n (polynomial_elimination_degree_bound n d t)) (Q n (polynomial_elimination_degree_bound n d t)) (polynomial_elimination_degree_bound n d t)) d := by
  intro n d t hn hd κ hκ hβ F hF
  obtain ⟨K, h, e, t₀, hG, hN⟩ := hP n d t hn hd κ hκ hβ
  exact shift_parameter_to_error (hS d _ _ hd
    (fun F' hF' ha => hL n d _ K h e t₀ _ _ _ hd hG hN (hC n d t hn hd) F' hF' ha) F hF)

theorem elimination_bound_of_polynomial_bound {B : ℕ → ℕ} (hB : polynomial_bound_condition B) (n d t : ℕ) (hn : 2 ≤ n) :
    DifferentialHypotheses (Fin 3) Unit (Fin 2) n 2 (polynomial_elimination_degree_bound n d t) (B (polynomial_elimination_degree_bound n d t)) (B (polynomial_elimination_degree_bound n d t)) :=
  hB (Fin 3) Unit (Fin 2) n 2 (polynomial_elimination_degree_bound n d t)
    (by rw [Fintype.card_fin]; exact (elimination_degree_bound_lower_bounds n d t).2.1)
    (by rw [Fintype.card_unit]; have := (elimination_degree_bound_lower_bounds n d t).2.1; omega)
    (by rw [Fintype.card_fin]; have := (elimination_degree_bound_lower_bounds n d t).2.1; omega)
    (by omega) (elimination_degree_bound_lower_bounds n d t).1 (by have := (elimination_degree_bound_lower_bounds n d t).2.1; omega)

theorem polynomial_bound_of_uniform_bound_1 {C : ℕ → ℕ → ℕ → ℕ} (h : ridout_binary_growth_spec C) : effective_ridout_condition := by
  intro n d hn hd β hβ _
  obtain ⟨t, ht⟩ := exists_nat_one_div_lt hβ
  exact ⟨C n d t, fun κ hκ h_arg_6632 F hF =>
    error_bound_mono (Nat.cast_nonneg _) ht.le (h n d t hn hd κ hκ (by linarith) F hF)⟩

theorem polynomial_bound_of_uniform_bound {C : ℕ → ℕ → ℕ} (h : binary_bound_condition C) : effective_ridout_bound_1 := by
  intro d hd ε hε _
  obtain ⟨t, ht⟩ := exists_nat_one_div_lt hε
  refine ⟨C d t, fun f hf hirr α hα x y hy hY => ?_⟩
  have h1 : (1 : ℝ) ≤ y := by exact_mod_cast hy
  exact lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_le h1 (by linarith)) (h d t hd f hf hirr α hα x y hy hY)

theorem exists_differential_hypotheses {constantSizeC_1 : ℕ → ℕ} (hM : exists_polynomial_trace_realization_2) (hC : constant_size_condition constantSizeC_1) (n k : ℕ) (hn : 0 < n) (hnk : n ≤ k)
    (hk : 3 ≤ k) : ∃ J₀ Q : ℕ, DifferentialHypotheses (Fin 3) Unit (Fin 2) n 2 k J₀ Q := by
  obtain ⟨𝒯, hT, h⟩ := hC (Fin 3) Unit (Fin 2) n 2 k (by rw [Fintype.card_fin]; omega)
    (by rw [Fintype.card_unit]; omega) (by rw [Fintype.card_fin]; omega) hn hnk (by omega)
  obtain ⟨J₀, Q, hH⟩ := exists_uniform_polynomial_trace_realization hM 𝒯 fun T hT' => (hT T hT').1
  exact ⟨_, _, h J₀ Q hH⟩

theorem elimination_bound_of_constant_size {constantSizeC_1 : ℕ → ℕ} (hM : exists_polynomial_trace_realization_2) (hC : constant_size_condition constantSizeC_1) :
    ∃ J₀ Q : ℕ → ℕ → ℕ, ∀ n d t : ℕ, 2 ≤ n → 3 ≤ d →
      DifferentialHypotheses (Fin 3) Unit (Fin 2) n 2 (polynomial_elimination_degree_bound n d t) (J₀ n (polynomial_elimination_degree_bound n d t)) (Q n (polynomial_elimination_degree_bound n d t)) := by
  choose! J₀ Q h_loc_10616 using exists_differential_hypotheses hM hC
  exact ⟨J₀, Q, fun n d t hn _ => h_loc_10616 n _ (by omega) (elimination_degree_bound_lower_bounds n d t).1 (elimination_degree_bound_lower_bounds n d t).2.1⟩

theorem polynomial_bound_of_reduction_1 {constantSizeC_1 : ℕ → ℕ} (hM : exists_polynomial_trace_realization_2) (hC : constant_size_condition constantSizeC_1) (h_loc_13446 : admissible_polynomial_family degree_growth_condition_with_real_parameter)
    (hL : polynomial_reduction_condition_3) (hS : degree_growth_polynomial_complexity_condition) (hR : binary_bound_of_ridout_spec) : effective_ridout_bound_1 := by
  obtain ⟨J₀, Q, hk⟩ := elimination_bound_of_constant_size hM hC
  exact polynomial_bound_of_uniform_bound (hR _ (admissibility_of_polynomial_bounds hk h_loc_13446 hL hS))

theorem polynomial_bound_of_local_conditions {constantSizeC_1 : ℕ → ℕ} (hM : exists_polynomial_trace_realization_2) (hC : constant_size_condition constantSizeC_1) (hP : polynomial_identity_condition_4) (hL : polynomial_reduction_condition_3)
    (hS : degree_growth_polynomial_complexity_condition) : effective_ridout_condition := by
  obtain ⟨J₀, Q, hk⟩ := elimination_bound_of_constant_size hM hC
  exact polynomial_bound_of_uniform_bound_1 (admissibility_of_polynomial_bounds hk hP hL hS)

theorem polynomial_estimate_of_scale {B : ℕ → ℕ} (hB : polynomial_bound_condition B) (hP : polynomial_identity_condition_4) (hL : polynomial_reduction_condition_3) (hS : degree_growth_polynomial_complexity_condition) :
    ridout_binary_growth_spec (elimination_bound B) :=
  admissibility_of_polynomial_bounds (J₀ := fun _ k => B k) (Q := fun _ k => B k) (fun n d t hn _ => elimination_bound_of_polynomial_bound hB n d t hn)
    hP hL hS

theorem composite_polynomial_estimate {B : ℕ → ℕ} (hB : polynomial_bound_condition B) (h_loc_13446 : admissible_polynomial_family degree_growth_condition_with_real_parameter) (hL : polynomial_reduction_condition_3)
    (hS : degree_growth_polynomial_complexity_condition) (hR : binary_bound_of_ridout_spec) : binary_bound_condition (scaled_degree_growth_bound (elimination_bound B)) :=
  hR _ (admissibility_of_polynomial_bounds (J₀ := fun _ k => B k) (Q := fun _ k => B k)
    (fun n d t hn _ => elimination_bound_of_polynomial_bound hB n d t hn) h_loc_13446 hL hS)

def elimination_and_size_bounds_computable : Prop := ∀ B : ℕ → ℕ, Computable B →
  Computable (fun a : ℕ × ℕ × ℕ => elimination_bound B a.1 a.2.1 a.2.2) ∧
    Computable (fun a : ℕ × ℕ => scaled_degree_growth_bound (elimination_bound B) a.1 a.2)

theorem computable_of_polynomial_reduction {B : ℕ → ℕ} (hB : polynomial_bound_condition B) (coordinate_transform : Computable B) (hc : elimination_and_size_bounds_computable)
    (h_loc_13446 : admissible_polynomial_family degree_growth_condition_with_real_parameter) (hL : polynomial_reduction_condition_3) (hS : degree_growth_polynomial_complexity_condition) (hR : binary_bound_of_ridout_spec) : ridout_approximation_condition :=
  ⟨_, (hc B coordinate_transform).2, composite_polynomial_estimate hB h_loc_13446 hL hS hR⟩

theorem computable_of_local_conditions {B : ℕ → ℕ} (hB : polynomial_bound_condition B) (coordinate_transform : Computable B) (hc : elimination_and_size_bounds_computable) (hP : polynomial_identity_condition_4)
    (hL : polynomial_reduction_condition_3) (hS : degree_growth_polynomial_complexity_condition) : exists_computable_ridout_bound :=
  ⟨_, (hc B coordinate_transform).1, polynomial_estimate_of_scale hB hP hL hS⟩

end w_arith.Roth_1
