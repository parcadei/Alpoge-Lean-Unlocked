import P.BoundedIntegralFrame_M67895

noncomputable section
namespace w_arith.AllDegreesForm_1
open NumberField Module

def exp_neg_log_discriminant_le_house : Prop := ∀ (F : Type) [Field F] [NumberField F] (x : F),
  integral_family_condition (id : 𝓞 F → 𝓞 F) x → x ≠ 0 → Real.exp (-log_discriminant F) ≤ house x

def integral_family_condition_1 : Prop := ∀ (F : Type) [Field F] [NumberField F] (g : F) (R ε : ℝ),
  0 ≤ R → 0 ≤ ε → 4 * R * ε < Real.exp (-log_discriminant F) →
  ∃ (y : F) (I : Ideal (𝓞 F)), I ≠ ⊥ ∧
    (∀ s : 𝓞 F, s ∈ I ↔ integral_family_condition (id : 𝓞 F → 𝓞 F) ((s : F) * y)) ∧
    ∀ s : 𝓞 F, house (s : F) ≤ R →
      (∃ η, integral_family_condition (id : 𝓞 F → 𝓞 F) η ∧ house ((s : F) * g - η) ≤ ε) →
      s ∈ I ∧ house ((s : F) * (g - y)) ≤ ε

def integral_family_of_ideal_norm : Prop := exp_neg_log_discriminant_le_house → integral_family_condition_1

def ideal_height_condition_6 : Prop := ∀ (F : Type) [Field F] [NumberField F] (R : ℝ), 0 ≤ R →
  (R / (4 * degree_exponential_bound F)) ^ finrank ℚ F ≤
    (({x : 𝓞 F | house (x : F) ≤ R}.ncard : ℕ) : ℝ)

def bounded_integral_family_representatives : Prop := ∀ (F : Type) [Field F] [NumberField F]
  (b : Fin (finrank ℚ F) → 𝓞 F) (G : ℝ), integral_basis_bound b G →
  ∃ T : Finset F, (T.card : ℝ) ≤ (2 * finrank ℚ F * G) ^ finrank ℚ F ∧ (∀ t ∈ T, integral_family_condition b t) ∧
    ∀ g, integral_family_condition b g → ∃ t ∈ T, integral_family_condition (id : 𝓞 F → 𝓞 F) (g - t)

def ideal_box_count_bound_by_norm : Prop := ∀ (F : Type) [Field F] [NumberField F] (I : Ideal (𝓞 F))
  (ρ : InfinitePlace F → ℝ), I ≠ ⊥ → (∀ w, 0 ≤ ρ w) →
  (({s : 𝓞 F | s ∈ I ∧ ∀ w : InfinitePlace F, w (s : F) ≤ ρ w}.ncard : ℕ) : ℝ) ≤
    (1 + 4 * ((∏ w, ρ w ^ w.mult) / (Ideal.absNorm I : ℝ)) ^ ((finrank ℚ F : ℝ)⁻¹)) ^
      finrank ℚ F

def field_height_condition_2 : Prop := ∀ (F : Type) [Field F] [NumberField F] {ι : Type}
  (b : ι → 𝓞 F) (T : Finset F) (g : F) (R ε : ℝ),
  (∀ l, integral_family_condition b l → ∃ t ∈ T, integral_family_condition (id : 𝓞 F → 𝓞 F) (l - t)) →
  (({s : 𝓞 F | house (s : F) ≤ R ∧ integral_approximation_condition b ((s : F) * g) ε}.ncard : ℕ) : ℝ) ≤
    T.card * (({s : 𝓞 F | house (s : F) ≤ 2 * R ∧
      ∃ η, integral_family_condition (id : 𝓞 F → 𝓞 F) η ∧ house ((s : F) * g - η) ≤ 2 * ε}.ncard : ℕ) : ℝ)

def polynomial_condition_of_integral_family : Prop := ideal_height_condition_6 → bounded_integral_family_representatives → ideal_box_count_bound_by_norm →
  field_height_condition_2 → integral_family_condition_1 → local_approximation_of_integral_approximation

theorem logarithmic_bound_of_ideal_condition (hl : exp_neg_log_discriminant_le_house) (hlo : integral_family_of_ideal_norm)
    (hb : ideal_height_condition_6) (hc : bounded_integral_family_representatives) (hi : ideal_box_count_bound_by_norm) (hn : field_height_condition_2)
    (h : polynomial_condition_of_integral_family) : local_approximation_of_integral_approximation :=
  h hb hc hi hn (hlo hl)

end w_arith.AllDegreesForm_1
