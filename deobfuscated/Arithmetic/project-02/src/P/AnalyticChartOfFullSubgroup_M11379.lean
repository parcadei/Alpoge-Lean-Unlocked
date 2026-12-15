module
public import P.ToFinsetCardLeOfEncardLe_M38538
public import P.ExistsNormalizedIntegralCoordinates_M45269

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1.nonarchimedean_valuation_condition
open MvPolynomial cone_polynomial_condition_2

theorem analytic_chart_of_full_subgroup (S : SmoothHomogeneousPresentation) (h_loc_22470 : witt_subtraction_valuation_condition) (h_le_2234 : WittLiftSubtractionCompatibility)
    {O : ValuationSubring S.E}
    (hlo_168 : S.iterated_derivative_bound O) {p : ℕ} (hp : p.Prime) (h_loc_17970 : O.valuation (p : S.E) < 1) (R : AnalyticSubgroupChart S O)
    (hG₀ : R.G₀ = ⊤) (hunit : O.valuation (R.n : S.E) = 1) (I : Set (S.E ≃ₐ[S.k] S.E))
    (hI : ∀ τ ∈ I, (∀ l m, τ ((R.f l).coeff m) = (R.f l).coeff m) ∧ ∀ l, τ (R.e l) = R.e l)
    (h_loc_20058 : valuation_inertia_condition O p I) (σ : S.E ≃ₐ[S.k] S.E) (Φ₀ : Polynomial ℤ)
    (h_mem_2415 : ∀ u : S.G.FieldValuedPoint S.E, IsOfFinAddOrder u → S.congruent_mod_valuation O (Polynomial.aeval
        (S.arithmeticAction_1 σ) Φ₀ u) 0)
    {A : Set (S.G.FieldValuedPoint S.E)} (h_loc_2928 : ∀ x ∈ A, S.arithmeticAction_1 σ x ∈ A) (combine_arithmetic_bounds : ∀ τ ∈ I, ∀ x ∈ A,
        S.arithmeticAction_1 τ x - x ∈ R.S₀)
    {x x' : S.G.FieldValuedPoint S.E} (hx : x ∈ A) (hx' : x' ∈ A) (h_loc_13670 : IsOfFinAddOrder (x' - x)) :
    Polynomial.aeval (S.arithmeticAction_1 σ) ((R.n * p ^ h_loc_20058.toFinset.card) • Φ₀) (x' - x) ∈ R.S₀ := by
  obtain ⟨-, H₁, -, hH₁, -⟩ := h_loc_22470 S O hlo_168
  set y := Polynomial.aeval (S.arithmeticAction_1 σ) Φ₀ (x' - x) with hy
  have hyc : S.congruent_mod_valuation O y 0 := h_mem_2415 _ h_loc_13670
  have field_condition_of_dehomogenization_1 : IsOfFinAddOrder y := by
    obtain ⟨m, hm, h_le_8158⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 h_loc_13670
    exact isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨m, hm, by rw [hy, ← map_nsmul, h_le_8158, map_zero]⟩
  obtain ⟨a, ha⟩ := intermediate_polynomial_reduction.torsion_reduction_criterion S hp h_loc_17970 (h_le_2234 S O hlo_168).2 hH₁
      ((hH₁ y).2 hyc)
    field_condition_of_dehomogenization_1.addOrderOf_pos.ne' (addOrderOf_nsmul_eq_zero y)
  have h_loc_21255 : ∀ j : ℕ, ∀ t ∈ A, (S.arithmeticAction_1 σ ^ j) t ∈ A := by
    intro j
    induction j with
    | zero => intro t ht; simpa using ht
    | succ j ih => intro t ht; rw [pow_succ, Module.End.mul_apply]; exact ih _ (h_loc_2928 t ht)
  have homogeneous_component_mem_move : ∀ τ ∈ I, S.arithmeticAction_1 τ y - y ∈ R.S₀ := by
    intro τ hτ
    let M : AddSubgroup (S.G.FieldValuedPoint S.E) :=
      R.S₀.comap (S.arithmeticAction_1 τ - 1 : Module.End ℤ (S.G.FieldValuedPoint S.E)).toAddMonoidHom
    have h_iff_18 : ∀ z, z ∈ M ↔ S.arithmeticAction_1 τ z - z ∈ R.S₀ := fun z => Iff.rfl
    have h_loc_24416 : ∀ i : ℕ, ((S.arithmeticAction_1 σ) ^ i) (x' - x) ∈ M := by
      intro i
      rw [h_iff_18, map_sub, map_sub, show ∀ a b : S.G.FieldValuedPoint S.E, S.arithmeticAction_1 τ a - S.arithmeticAction_1 τ b - (a - b) =
        (S.arithmeticAction_1 τ a - a) - (S.arithmeticAction_1 τ b - b) from fun a b => by abel]
      exact sub_mem (combine_arithmetic_bounds τ hτ _ (h_loc_21255 i _ hx')) (combine_arithmetic_bounds τ hτ _ (h_loc_21255 i _ hx))
    have wed_100 : y ∈ M := by
      rw [hy, Polynomial.aeval_eq_sum_range, LinearMap.sum_apply]
      exact M.sum_mem fun i _ => by rw [LinearMap.smul_apply]; exact M.zsmul_mem (h_loc_24416 i) _
    exact (h_iff_18 _).1 wed_100
  have h := chart_automorphism_family_bound R hunit p hp h_loc_17970 I hI h_loc_20058 y a (by rw [hG₀]; trivial)
    (AnalyticLocalSection.point_condition_of_congruent_zero R.toAnalyticLocalSection hyc) ha homogeneous_component_mem_move
  rw [map_nsmul, LinearMap.smul_apply]
  exact h

end Corollaries_1.LogCotangent_1.nonarchimedean_valuation_condition
