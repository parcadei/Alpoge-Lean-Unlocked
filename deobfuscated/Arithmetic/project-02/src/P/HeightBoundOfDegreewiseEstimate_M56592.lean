module
public import P.GeneratingPointData_M79251
public import P.CoordinateHeightNonneg_M26918

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1
open NumberField Height Module

namespace HomogeneousCoefficientSystem
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : HomogeneousCoefficientSystem ρ}
  {K : Type} [Field K] [Algebra k K] {ξ : Fin (r + 1) → K}
  {Q Q' Q₁ Q₂ : ∀ (F : Type) [Field F] [NumberField F], w_arith.V.FieldValuedPoint K F → ℝ → Prop}

theorem one_le_one_add_log_discr (F : Type) [Field F] [NumberField F] :
    1 ≤ 1 + Real.log |(discr F : ℝ)| := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    have := Int.one_le_abs (discr_ne_zero F)
    exact_mod_cast this
  linarith [Real.log_nonneg h]

theorem projective_point_field_condition.hei_100 (A : ℝ) (𝒢 : Finset K)
    (h : ∀ d : ℕ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ z : w_arith.V.FieldValuedPoint K F,
      (∀ g ∈ 𝒢, g ∈ z.A) → (∀ c : k, algebraMap k K c ∈ z.A) → ∀ t, Q F z t →
        t ≤ A * ω.filtered_finite_place_log_norm_sum (fun l => z.val (ξ l)) + C * (1 + Real.log |(discr F : ℝ)|)) :
    ω.projective_point_field_condition ξ Q := by
  refine ⟨A, fun ε hε => ⟨𝒢, fun d => ?_⟩⟩
  obtain ⟨C, hC⟩ := h d
  refine ⟨C, fun F _ _ hd z hz hk t ht => ?_⟩
  have e := hC F hd z hz hk t ht
  have := mul_nonneg hε.le (logHeight_nonneg (fun l => z.val (ξ l)))
  linarith

theorem projective_point_field_condition.mono (h : ω.projective_point_field_condition ξ Q) (h_loc_21800 : Finset K) (A₀ : ℝ)
    (hQ : ∀ d : ℕ, ∃ c : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ z : w_arith.V.FieldValuedPoint K F,
      (∀ g ∈ h_loc_21800, g ∈ z.A) → (∀ c : k, algebraMap k K c ∈ z.A) → ∀ t, Q' F z t →
        ∃ t', Q F z t' ∧
          t ≤ t' + A₀ * ω.filtered_finite_place_log_norm_sum (fun l => z.val (ξ l)) + c * (1 + Real.log |(discr F : ℝ)|)) :
    ω.projective_point_field_condition ξ Q' := by
  classical
  obtain ⟨A, hA⟩ := h
  refine ⟨A + A₀, fun ε hε => ?_⟩
  obtain ⟨𝒢, h𝒢⟩ := hA ε hε
  refine ⟨𝒢 ∪ h_loc_21800, fun d => ?_⟩
  obtain ⟨C, hC⟩ := h𝒢 d
  obtain ⟨c, hc⟩ := hQ d
  refine ⟨C + c, fun F _ _ hd z hz hk t ht => ?_⟩
  obtain ⟨t', ht', hle⟩ := hc F hd z (fun g hg => hz g (Finset.mem_union_right _ hg)) hk t ht
  have e := hC F hd z (fun g hg => hz g (Finset.mem_union_left _ hg)) hk t' ht'
  linarith [add_mul A A₀ (ω.filtered_finite_place_log_norm_sum fun l => z.val (ξ l)), add_mul C c (1 + Real.log |(discr F : ℝ)|)]

theorem projective_point_field_condition.projective_point_condition_mono (h : ω.projective_point_field_condition ξ Q)
    (hQ : ∀ (F : Type) [Field F] [NumberField F] (z : w_arith.V.FieldValuedPoint K F) (t : ℝ), Q' F z t → ∃ t', Q F z t' ∧ t ≤ t') :
    ω.projective_point_field_condition ξ Q' :=
  h.mono ∅ 0 fun _ => ⟨0, fun F _ _ _ z _ _ t ht =>
    let ⟨t', h₁, h₂⟩ := hQ F z t ht
    ⟨t', h₁, by simpa using h₂⟩⟩

theorem projective_point_field_condition.add (h₁ : ω.projective_point_field_condition ξ Q₁) (h₂ : ω.projective_point_field_condition ξ Q₂) :
    ω.projective_point_field_condition ξ fun F _ _ z t => ∃ t₁ t₂, Q₁ F z t₁ ∧ Q₂ F z t₂ ∧ t ≤ t₁ + t₂ := by
  classical
  obtain ⟨A₁, hA₁⟩ := h₁
  obtain ⟨A₂, hA₂⟩ := h₂
  refine ⟨A₁ + A₂, fun ε hε => ?_⟩
  obtain ⟨h_loc_2025, h_arg_247⟩ := hA₁ (ε / 2) (half_pos hε)
  obtain ⟨h_arg_1104, h_arg_1732⟩ := hA₂ (ε / 2) (half_pos hε)
  refine ⟨h_loc_2025 ∪ h_arg_1104, fun d => ?_⟩
  obtain ⟨C₁, hC₁⟩ := h_arg_247 d
  obtain ⟨C₂, hC₂⟩ := h_arg_1732 d
  refine ⟨C₁ + C₂, fun F _ _ hd z hz hk t ⟨t₁, t₂, ht₁, ht₂, ht⟩ => ?_⟩
  have e₁ := hC₁ F hd z (fun g hg => hz g (Finset.mem_union_left _ hg)) hk t₁ ht₁
  have e₂ := hC₂ F hd z (fun g hg => hz g (Finset.mem_union_right _ hg)) hk t₂ ht₂
  have hε2 : ε / 2 * logHeight (fun l => z.val (ξ l)) + ε / 2 * logHeight (fun l => z.val (ξ l)) =
      ε * logHeight (fun l => z.val (ξ l)) := by ring
  linarith [add_mul A₁ A₂ (ω.filtered_finite_place_log_norm_sum fun l => z.val (ξ l)), add_mul C₁ C₂ (1 + Real.log |(discr F : ℝ)|)]

theorem projective_point_field_condition.mul (h : ω.projective_point_field_condition ξ Q) {a : ℝ} (ha : 0 ≤ a) :
    ω.projective_point_field_condition ξ fun F _ _ z t => ∃ t', Q F z t' ∧ t ≤ a * t' := by
  obtain ⟨A, hA⟩ := h
  refine ⟨a * A, fun ε hε => ?_⟩
  obtain ⟨𝒢, h𝒢⟩ := hA (ε / (a + 1)) (div_pos hε (by linarith))
  refine ⟨𝒢, fun d => ?_⟩
  obtain ⟨C, hC⟩ := h𝒢 d
  refine ⟨a * C, fun F _ _ hd z hz hk t ⟨t', ht', ht⟩ => ?_⟩
  have e := mul_le_mul_of_nonneg_left (hC F hd z hz hk t' ht') ha
  have hH := logHeight_nonneg (fun l => z.val (ξ l))
  have h₁ : a * (ε / (a + 1)) ≤ ε := by
    rw [mul_div_assoc', div_le_iff₀ (by linarith)]
    nlinarith
  have h₂ := mul_le_mul_of_nonneg_right h₁ hH
  have h₃ : a * (ε / (a + 1) * logHeight (fun l => z.val (ξ l)) + A * ω.filtered_finite_place_log_norm_sum (fun l => z.val (ξ l)) +
      C * (1 + Real.log |(discr F : ℝ)|)) = a * (ε / (a + 1)) * logHeight (fun l => z.val (ξ l)) +
      a * A * ω.filtered_finite_place_log_norm_sum (fun l => z.val (ξ l)) + a * C * (1 + Real.log |(discr F : ℝ)|) := by ring
  linarith

theorem projective_point_field_condition.pol_100 {α : Type} (s : Finset α)
    {P : α → ∀ (F : Type) [Field F] [NumberField F], w_arith.V.FieldValuedPoint K F → ℝ → Prop}
    (h : ∀ i ∈ s, ω.projective_point_field_condition ξ (P i)) :
    ω.projective_point_field_condition ξ fun F _ _ z t => ∃ f : α → ℝ, (∀ i ∈ s, P i F z (f i)) ∧ t ≤ ∑ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact projective_point_field_condition.hei_100 0 ∅ fun _ => ⟨0, fun F _ _ _ z _ _ t ⟨f, _, ht⟩ => by simpa using ht⟩
  | insert a s ha ih =>
    refine ((h a (Finset.mem_insert_self a s)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))).projective_point_condition_mono ?_
    rintro F _ _ z t ⟨f, hf, ht⟩
    exact ⟨t, ⟨f a, ∑ i ∈ s, f i, hf a (Finset.mem_insert_self a s),
      ⟨f, fun i hi => hf i (Finset.mem_insert_of_mem hi), le_rfl⟩, by rwa [Finset.sum_insert ha] at ht⟩, le_rfl⟩

theorem projective_point_field_condition.lattice_spanning_witness_of_partition (h₁ : ω.projective_point_field_condition ξ Q₁) (h₂ : ω.projective_point_field_condition ξ Q₂) :
    ω.projective_point_field_condition ξ fun F _ _ z t => Q₁ F z t ∨ Q₂ F z t := by
  classical
  obtain ⟨A₁, hA₁⟩ := h₁
  obtain ⟨A₂, hA₂⟩ := h₂
  refine ⟨max A₁ A₂, fun ε hε => ?_⟩
  obtain ⟨h_loc_2025, h_arg_247⟩ := hA₁ ε hε
  obtain ⟨h_arg_1104, h_arg_1732⟩ := hA₂ ε hε
  refine ⟨h_loc_2025 ∪ h_arg_1104, fun d => ?_⟩
  obtain ⟨C₁, hC₁⟩ := h_arg_247 d
  obtain ⟨C₂, hC₂⟩ := h_arg_1732 d
  refine ⟨max C₁ C₂, fun F _ _ hd z hz hk t ht => ?_⟩
  have hN := ω.coordinate_height_nonneg (fun l => z.val (ξ l))
  have hL : (0 : ℝ) ≤ 1 + Real.log |(discr F : ℝ)| := by linarith [one_le_one_add_log_discr F]
  have a₁ := mul_le_mul_of_nonneg_right (le_max_left A₁ A₂) hN
  have a₂ := mul_le_mul_of_nonneg_right (le_max_right A₁ A₂) hN
  have c₁ := mul_le_mul_of_nonneg_right (le_max_left C₁ C₂) hL
  have c₂ := mul_le_mul_of_nonneg_right (le_max_right C₁ C₂) hL
  rcases ht with ht | ht
  · linarith [hC₁ F hd z (fun g hg => hz g (Finset.mem_union_left _ hg)) hk t ht]
  · linarith [hC₂ F hd z (fun g hg => hz g (Finset.mem_union_right _ hg)) hk t ht]

end HomogeneousCoefficientSystem

end Corollaries_1.LogCotangent_1
