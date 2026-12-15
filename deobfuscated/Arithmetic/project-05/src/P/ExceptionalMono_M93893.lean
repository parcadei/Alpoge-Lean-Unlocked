module
public import P.WeightedHeightInequalityWithError_M16860
public import P.ContDiffClmApplyOfContDiff_M17508
public import P.MultivariateBoundsSpec_M26772

@[expose] public section

noncomputable section

namespace Corollaries_1.NumberFieldPolynomials_4

open NumberField Module AbcStatement_1 w_arith.V.EffectiveForm_1

def finite_family_growth_condition (G : ℕ → ℕ) : Prop := multivariate_bounds_spec G fun g d => G (g + d)

def finite_family_uniform_bound (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (L : Type) [Field L] [NumberField L] (N : ℕ) (e : Fin N → L) (A : Finset (Fin N)),
    N ≤ g → (∀ a, ht (e a) ≤ g) → Set.InjOn e A → ∀ x : L, (∀ a ∈ A, x ≠ e a) →
      ((A.card : ℝ) - 1) * ht x ≤ is_local_equation_pair.family_height (IntegralWeierstrassModels_1.update_coordinates A e x) + G g

def finite_number_field_condition_1 : Prop := ∀ G G', Lift G G' → log_abs_le_height_of_primitive_tuple → finite_family_uniform_bound G'

def finite_field_data_condition : Prop :=
  ∀ G G', Lift G G' → log_abs_le_height_of_primitive_tuple → valuation_condition_on_number_fields_2 → uniform_scaled_minpoly_condition G → finite_family_uniform_bound G →
    finite_family_growth_condition G → weighted_height_inequality_with_error G'

def number_field_finset_condition_1 : Prop := ∃ g S p, planar_configuration_condition g S p

theorem exceptional_mono_1 {e e' : ℕ} {σ F : Type} [CommRing F] {t : σ → F} (h : Exceptional_1 e t)
    (he : e ≤ e') : Exceptional_1 e' t := by
  obtain ⟨H, h₀, hb, wed_100⟩ := h
  exact ⟨H, h₀, ⟨hb.1.trans he, hb.2.trans (Nat.pow_le_pow_right (by norm_num) he)⟩, wed_100⟩

theorem arithmetic_bound_of_additive_estimates {B : ℕ → ℕ} {C : ℕ → ℕ → ℕ} (h : multivariate_bounds_spec B C)
    {G : ℕ → ℕ} (hG : ∀ b, specialize_arithmetic_bound (fun e _ d _ => B e + C e d) b ≤ G b) : finite_family_growth_condition G := by
  intro g N k m P I hN hP hB S hS L _ _ e x hz hf hx
  refine (h g N k m P I hN hP hB S hS L e x hz hf hx).imp (fun h₁ => exceptional_mono_1 h₁ ?_)
    fun h₂ => h₂.trans ?_
  · exact (Nat.le_add_right _ _).trans ((neg_le_specialized_bound (fun e _ d _ => B e + C e d) le_rfl le_rfl
      le_rfl le_rfl).trans (hG g))
  · have h₃ := (Nat.le_add_left _ _).trans ((neg_le_specialized_bound (fun e _ d _ => B e + C e d)
      (Nat.le_add_right g (finrank ℚ L)) le_rfl (Nat.le_add_left _ g) le_rfl).trans (hG _))
    have h₄ : 0 ≤ Real.log |(discr L : ℝ)| := by
      rw [← Int.cast_abs]
      exact Real.log_intCast_nonneg _
    gcongr

theorem combine_number_field_conditions (h_arg_13520 : arithmetic_place_condition_1) (h_arg_2635 : valuation_condition_on_number_fields_2)
    (h_arg_2374 : uniform_field_bound_of_lift) (h_arg_9116 : number_field_orbit_condition)
    (h_arg_12959 : dedekind_growth_condition_11) (h_arg_8666 : log_abs_le_height_of_primitive_tuple)
    (h_arg_1322 : finite_number_field_condition_1) (h_arg_9378 : finite_field_data_condition)
    (h_arg_14097 : fin_106)
    (h_arg_5891 : number_field_finiteness_condition) (h_arg_11785 : field_family_uniformity_condition)
    (h_arg_7995 : finite_extension_family_condition)
    {B : ℕ → ℕ} {C : ℕ → ℕ → ℕ} (h : multivariate_bounds_spec B C) :
    polynomial_complexity_bound_condition (diagonal_growth_bound_3 fun e _ d _ => B e + C e d) := by
  have hG := specialized_bound_prime_power_window fun e _ d _ => B e + C e d
  have l₀ := lift_of_lt_prime_power_window hG (by norm_num : 0 < 1)
  have l₁ := lift_of_lt_prime_power_window hG (by norm_num : 1 < 2)
  have l₂ := lift_of_lt_prime_power_window hG (by norm_num : 2 < 3)
  have a₂ := h_arg_9378 _ _ l₁ h_arg_8666 h_arg_2635 (h_arg_2374 _ _ l₀)
    (h_arg_1322 _ _ l₀ h_arg_8666)
    (arithmetic_bound_of_additive_estimates h (le_unimodular_lift_bound hG 1))
  exact h_arg_7995 _ _ (lift_of_lt_prime_power_window hG (by norm_num : 3 < 12)) h_arg_13520
    (h_arg_5891 _ _ l₂ a₂ (h_arg_14097 _ _ l₁ h_arg_2635))
    (h_arg_11785 _ _ l₂ h_arg_13520 (h_arg_9116 _ _ l₁)
      (h_arg_12959 _ _ l₁))

end Corollaries_1.NumberFieldPolynomials_4
