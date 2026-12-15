module
public import P.LocalPolynomialEstimate_M48850
public import P.IsMeromorphicUnitAtCusp_M61609

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module AbcStatement_1 Polynomial IntermediateField has_bounded_polynomial_representation.V IntermediateFieldArithmetic
open scoped Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1

variable {hT : FramePoleHypotheses} {s : WeightedBasisData} {d : ℕ} {Ω : Type}

theorem LocalHeightFamily.lambda_coordinate_bound (h_loc_22416 : padic_number_field_polynomial_condition) (hs : s.SeparatedBasisData) (V : LocalHeightFamily hT s d Ω)
    {δ : ℝ} (hδ : 0 < δ) : ∃ ρ > (0 : ℝ), ∀ o, (V.X o).size ≤ ρ * V.J o →
      ∀ a, Real.exp (-(δ * V.J o)) ≤ V.lam o ⟨ValuationUnitChart.exists_bounded_power_expansion s.σ.g s.σ.two_le, a⟩ := by
  classical
  obtain ⟨R, A, ρ₁, h_le_7006, aev_102⟩ := V.exists_jump_bound hδ
  rcases isEmpty_or_nonempty Ω with h_mem_2487 | ⟨⟨h_loc_18639⟩⟩
  · exact ⟨1, one_pos, fun o => isEmptyElim o⟩
  have root : Fin s.β.r := ⟨0, by have := (V.C h_loc_18639).two_le; omega⟩
  have h_loc_15316 : ∀ o, ((V.X o).size ≤ ρ₁ * V.J o ∧
      ∃ a, V.lam o ⟨ValuationUnitChart.exists_bounded_power_expansion s.σ.g s.σ.two_le, a⟩ < Real.exp (-(δ * V.J o))) →
      ∃ (τ : weighted_basis_index s R) (hτ : τ.IsMeromorphicUnitAtCusp root),
        Nonempty ((V.C o).PlaceAssignment (τ.affine_chart_of_stalk_condition A root hτ) (V.lam o) (δ * V.J o)) := by
    rintro o ⟨hs, a, ha⟩
    obtain ⟨U, q, h⟩ := aev_102 o hs
    exact h.perfect_field_injective_family hT ha.le root
  choose τ hτ hF using h_loc_15316
  let σ : Ω → Option (weighted_basis_index s R) := fun o =>
    if h : (V.X o).size ≤ ρ₁ * V.J o ∧
      ∃ a, V.lam o ⟨ValuationUnitChart.exists_bounded_power_expansion s.σ.g s.σ.two_le, a⟩ < Real.exp (-(δ * V.J o)) then some (τ o h) else none
  refine exists_uniform_radius_of_fiberwise σ
    (P := fun ρ o => (V.X o).size ≤ ρ * V.J o →
      ∀ a, Real.exp (-(δ * V.J o)) ≤ V.lam o ⟨ValuationUnitChart.exists_bounded_power_expansion s.σ.g s.σ.two_le, a⟩) ?_ ?_
  · intro ρ ρ' o _ hle hP hs
    exact hP (hs.trans (mul_le_mul_of_nonneg_right hle (zero_le_one.trans (V.one_le_log_norm_discr_sum o))))
  rintro (_ | t)
  · refine ⟨ρ₁, h_le_7006, fun o ho hs a => ?_⟩
    by_contra hlt
    have hb : (V.X o).size ≤ ρ₁ * V.J o ∧
        ∃ a, V.lam o ⟨ValuationUnitChart.exists_bounded_power_expansion s.σ.g s.σ.two_le, a⟩ < Real.exp (-(δ * V.J o)) :=
      ⟨hs, a, not_le.1 hlt⟩
    simp [σ, hb] at ho
  by_cases ht : t.IsMeromorphicUnitAtCusp root
  swap
  · refine ⟨1, one_pos, fun o ho => ?_⟩
    simp only [σ] at ho
    split_ifs at ho with hb
    cases Option.some_inj.1 ho
    exact absurd (hτ o hb) ht
  have key : ∀ o : {o // σ o = some t},
      Nonempty ((V.C o.1).PlaceAssignment (t.affine_chart_of_stalk_condition A root ht) (V.lam o.1) (δ * V.J o.1)) := by
    rintro ⟨o, ho⟩
    simp only [σ] at ho
    split_ifs at ho with hb
    obtain rfl := Option.some_inj.1 ho
    exact hF o hb
  obtain ⟨ρ, hρ, hlt⟩ := (V.exi_108 (Subtype.val : {o // σ o = some t} → Ω)).local_polynomial_estimate_2 h_loc_22416 hs
    (t.affine_chart_of_stalk_condition A root ht) rfl (fun _ => rfl) hδ fun o => Classical.choice (key o)
  exact ⟨ρ, hρ, fun o ho hs => absurd hs (not_le.2 (hlt ⟨o, ho⟩))⟩

end w_arith.scalar_extension_condition_1
