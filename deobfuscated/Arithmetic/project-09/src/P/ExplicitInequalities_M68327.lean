import P.FinsumOverFiberEqBaseAddIte_M06603
import P.ProjectiveImageCriterion_M11438

noncomputable section
namespace w_arith.witt_homogeneous_certificate
open NumberFieldPolynomials_2 AbcStatement_1 NumberField Height MvPolynomial Module V V.ValuationIntegralityCriterion

def system_height_weight (S : System) (Λ : Set (S.σ ⊕ S.ν)) {F : Type} [Field F] [NumberField F] (x : S.σ ⊕ S.ν → F)
    (v : S.σ → S.σ ⊕ S.ν → F) : ℝ :=
  logHeight fun p : {p : (S.σ → S.σ ⊕ S.ν) × (S.σ → S.σ ⊕ S.ν) // S.β ∘ p.1 = S.β ∘ .inl ∧ S.β ∘ p.2 = S.β ∘ .inl} =>
    jacobian_minor Λ x v p.1.1 p.1.2

def good_specialization_condition (S : System) (Λ : Set (S.σ ⊕ S.ν)) (𝒟 : Set ℕ) (a b : ℕ) (ε : ℝ)
    (good : ∀ (F : Type) [Field F], (S.σ ⊕ S.ν → F) → Prop) : Prop :=
  ∃ (e : ℕ) (C : ℕ → ℝ), ∀ (F : Type) [Field F] [NumberField F] (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F),
    finrank ℚ F ∈ 𝒟 → (∀ l ∈ Λ, x l ≠ 0) → S.CubicSplittingHeightData x v → good F x → S.Exceptional_1 e x ∨
      system_height_weight S Λ x v ≤ ∑ s, fib_104 S.β x (S.β (.inl s)) + ε * ∑ k, fib_104 S.β x k + affine_ratio_height S.β Λ x +
        a * Real.log |(discr F : ℝ)| + C (finrank ℚ F) * (1 + b * Real.log |(discr F : ℝ)|)

def witt_polynomial_condition_3 : Prop := ∀ (𝒟 : Set ℕ) (a b : ℕ),
  (∀ S Λ, ∀ ε > (0 : ℝ), good_specialization_condition S Λ 𝒟 a b ε fun _ _ _ => True) →
    ∃ e C, uniform_place_evaluation_bound True 𝒟 e (fun n d => a + b * C n d) C

def algebraic_coefficient_condition_2 : Prop := ∀ (S : System) Λ 𝒟 a b, ∀ ε > (0 : ℝ),
  (∀ lead, S.valid_leading_assignment lead → good_specialization_condition S Λ 𝒟 a b ε fun _ _ x => S.leading_coordinate_condition_1 lead x) →
    good_specialization_condition S Λ 𝒟 a b ε fun _ _ _ => True

def system_height_le_adelic_and_fiber_bound : Prop := ∀ (S : System) (Λ : Set (S.σ ⊕ S.ν)) (lead : S.B → S.σ), S.valid_leading_assignment lead → ∃ c : ℝ,
  ∀ (F : Type) [Field F] [NumberField F] (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F), (∀ l ∈ Λ, x l ≠ 0) →
    S.CubicSplittingHeightData x v → S.leading_coordinate_condition_1 lead x → ∃ (a : InfinitePlace F → S.Frame) (b : FinitePlace F → S.Frame),
      (∀ w, S.evaluate_indexed_coordinates lead x v (a w) ≠ 0 ∧ ∀ t, S.triple_frame_value lead x (a w) t ≠ 0) ∧
      (∀ w, S.evaluate_indexed_coordinates lead x v (b w) ≠ 0 ∧ ∀ t, S.triple_frame_value lead x (b w) t ≠ 0) ∧
      system_height_weight S Λ x v ≤ adelic_height (S.evaluate_indexed_coordinates lead x v) (S.triple_frame_value lead x) a b +
        ∑ s, fib_104 S.β x (S.β (.inl s)) + affine_ratio_height S.β Λ x + c * finrank ℚ F

def degree_error_bound_1 (𝒟 : Set ℕ) (err : ℝ → ℝ → ℝ) : Prop :=
  ∀ (S : System) (lead : S.B → S.σ) (M : S.ProjectiveImageCriterion lead), ∀ ε > (0 : ℝ),
  ∃ G : Finset M.P.K, ∀ d ∈ 𝒟, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F) (z : FieldValuedPoint M.P.K F), S.CubicSplittingHeightData x v → S.leading_coordinate_condition_1 lead x →
      (∀ g ∈ G, g ∈ z.A) → (∀ q : ℚ, (q : M.P.K) ∈ z.A) → (∀ l, ∃ h : M.X l ∈ z.A, z.φ ⟨_, h⟩ = x l) →
      ∀ (a : InfinitePlace F → S.Frame) (b : FinitePlace F → S.Frame),
        (∀ w, S.evaluate_indexed_coordinates lead x v (a w) ≠ 0 ∧ ∀ t, S.triple_frame_value lead x (a w) t ≠ 0) →
        (∀ w, S.evaluate_indexed_coordinates lead x v (b w) ≠ 0 ∧ ∀ t, S.triple_frame_value lead x (b w) t ≠ 0) →
        adelic_height (S.evaluate_indexed_coordinates lead x v) (S.triple_frame_value lead x) a b ≤
          ε * logHeight (fun i => z.val (M.P.x i)) + err C (Real.log |(discr F : ℝ)|)

def degree_error_bound_of_admissible : Prop := ∀ 𝒟 err, admissible_error_bound 𝒟 err → degree_error_bound_1 𝒟 err

def good_specialization_for_leading_assignments : Prop := (∀ (S : System) (lead : S.B → S.σ), S.valid_leading_assignment lead → S.finite_projective_image_cover lead) →
  system_height_le_adelic_and_fiber_bound → log_height_le_sum_fiber_heights → projective_number_field_polynomial_condition → ∀ (𝒟 : Set ℕ) (a b : ℕ),
    degree_error_bound_1 𝒟 (fun C L => a * L + C * (1 + b * L)) → ∀ (S : System) Λ, ∀ ε > (0 : ℝ), ∀ lead, S.valid_leading_assignment lead →
      good_specialization_condition S Λ 𝒟 a b ε fun _ _ x => S.leading_coordinate_condition_1 lead x

def exists_uniform_place_bound_of_admissible_error : Prop := ∀ (𝒟 : Set ℕ) (a b : ℕ), admissible_error_bound 𝒟 (fun C L => a * L + C * (1 + b * L)) →
  ∃ e C, uniform_place_evaluation_bound True 𝒟 e (fun n d => a + b * C n d) C

theorem galois_estimate_of_euler (bounded_forms : witt_polynomial_condition_3) (normal : algebraic_coefficient_condition_2) (exists_finsupp_finite_place_exponents : system_height_le_adelic_and_fiber_bound)
    (frames : degree_error_bound_of_admissible) (bound : good_specialization_for_leading_assignments)
    (covering : ∀ (S : System) (lead : S.B → S.σ), S.valid_leading_assignment lead → S.finite_projective_image_cover lead) (eventually_uniform_galois_estimate : log_height_le_sum_fiber_heights)
    (euler : projective_number_field_polynomial_condition) : exists_uniform_place_bound_of_admissible_error := fun 𝒟 a b h =>
  bounded_forms 𝒟 a b fun S Λ ε hε => normal S Λ 𝒟 a b ε hε fun lead hl =>
    bound covering exists_finsupp_finite_place_exponents eventually_uniform_galois_estimate euler 𝒟 a b (frames _ _ h) S Λ ε hε lead hl

def ExplicitInequalities_1 : Prop := ∀ evaluation_at_injective_places 𝒟 e B C, uniform_place_evaluation_bound evaluation_at_injective_places 𝒟 e B C →
  evaluation_bound_condition evaluation_at_injective_places 𝒟 (finsum_over_fiber_eq_base_add_ite e) (lift e B) (lift e C) ∧ effective_evaluation_condition evaluation_at_injective_places 𝒟 (finsum_over_fiber_eq_base_add_ite e) (lift e B) (lift e C)

theorem valuation_descent_of_reduction (named : ExplicitInequalities_1) (pow_dvd_of_mem_sup_span : exists_uniform_place_bound_of_admissible_error) (h : admissible_error_bound Set.univ fun C L => C * (1 + L)) :
    witt_homogeneous_certificate.Uniform_1 := by
  obtain ⟨e, C, hG⟩ := pow_dvd_of_mem_sup_span Set.univ 0 1 (by simpa using h)
  have hG' : uniform_place_evaluation_bound True Set.univ e C C := by simpa using hG
  exact ⟨_, _, named _ _ _ _ _ hG'⟩

theorem sharp_abc_reduction (named : ExplicitInequalities_1) (pow_dvd_of_mem_sup_span : exists_uniform_place_bound_of_admissible_error) (h : ∀ d, admissible_error_bound {d} fun C L => L + C) : weighted_order_bound := by
  intro d
  obtain ⟨e, C, hG⟩ := pow_dvd_of_mem_sup_span {d} 1 0 (by simpa using h d)
  have hG' : uniform_place_evaluation_bound True {d} e (fun _ _ => 1) C := by simpa using hG
  have one : lift e (fun _ _ => 1) = fun _ _ => 1 := by
    funext n d'
    exact Finset.sup_const ⟨0, Finset.mem_range.2 (Nat.succ_pos _)⟩ 1
  exact ⟨_, _, one ▸ named _ _ _ _ _ hG'⟩

theorem polynomial_system_of_valuation_bounds (named : ExplicitInequalities_1) (plain : universal_parameter_bound) (comp : polynomial_coefficient_condition_15) (h : number_field_polynomial_condition_19) :
    residue_model_polynomial_vector_condition :=
  let ⟨e, C, he, hC, hG⟩ := h
  ⟨_, _, (comp e C he hC).1, (comp e C he hC).2, named _ _ _ _ _ (plain e C hG)⟩

theorem all_degrees_of_uniform_bound (named : ExplicitInequalities_1) {e B : ℕ → ℕ} {C : ℕ → ℕ → ℕ}
    (h : uniform_place_evaluation_bound True Set.univ e (fun n _ => B n) C) : AllDegreesForm_1 := by
  have free : lift e (fun n _ => B n) = fun n _ => lift e (fun n _ => B n) n 0 := by
    funext n d
    simp only [lift, degree_bound_of_unary_and_binary_functions]
  have hN := named _ _ _ _ _ h
  rw [free] at hN
  exact ⟨finsum_over_fiber_eq_base_add_ite e, fun n => lift e (fun n _ => B n) n 0, lift e C, hN⟩

end w_arith.witt_homogeneous_certificate
