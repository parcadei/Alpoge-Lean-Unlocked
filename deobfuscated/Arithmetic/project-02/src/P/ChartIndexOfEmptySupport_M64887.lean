module
public import P.NormalizedCoefficientValue_M87027

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1.transformed_parameter_compatibility
open MvPolynomial
variable {S : Type} [Fintype S] [DecidableEq S] {r : ℕ} {k : Type} [Field k] {ι : Type}
  {ρ : ι → MvPolynomial (Fin (r + 1)) k}

private theorem chart_index_of_empty_support {ω : HomogeneousCoefficientSystem ρ} {L : Type} [Field L] [Algebra k L]
    {o' : Fin (dim S r + 1)} {x : Fin (dim S r + 1) → L} (hx : (transport_coefficient_system S ω).projective_chart_condition_1 o' x) :
    ∃ o, o' = one_le_valuation_of_integral_ratios S r (o, none) ∧ ω.Λ o = ∅ := by
  obtain ⟨h1, h2⟩ := induced_index_condition (S := S) (Λ := ω.Λ) hx.1
  refine ⟨((one_le_valuation_of_integral_ratios S r).symm o').1, ?_, h2⟩
  rw [← h1, Prod.mk.eta, Equiv.apply_symm_apply]

private theorem chart_equations_vanish {L : Type} [Field L] [Algebra k L] {x : Fin (dim S r + 1) → L}
    (hx : ∀ i, aeval x (eqns (S := S) ρ i) = 0) {o : Fin (r + 1)} (ho : x (one_le_valuation_of_integral_ratios S r (o, none)) = 1) (s : S)
    (t : Fin 2) : x (one_le_valuation_of_integral_ratios S r (o, exists_exponential_counting_parameters s t)) * x (one_le_valuation_of_integral_ratios S r (o, den s t)) = 1 := by
  obtain ⟨h0, -, h2⟩ := auxiliary_coordinate_add hx o s
  rw [ho, one_pow] at h0 h2
  fin_cases t
  · simpa [exists_exponential_counting_parameters, den] using h0
  · simpa [exists_exponential_counting_parameters, den] using h2

private theorem projected_chart_condition {ω : HomogeneousCoefficientSystem ρ} {L : Type} [Field L] [Algebra k L] {x : Fin (dim S r + 1) → L}
    {o : Fin (r + 1)} (hx : (transport_coefficient_system S ω).projective_chart_condition_1 (one_le_valuation_of_integral_ratios S r (o, none)) x) (hΛ : ω.Λ o = ∅) :
    ω.projective_chart_condition_1 o (fun l => x (one_le_valuation_of_integral_ratios S r (l, none))) := by
  refine ⟨hΛ, hx.2.1, fun i => ?_⟩
  simpa [eqns, aeval_rename, Function.comp_def] using hx.2.2 (.inr (.inl (i, none)))

theorem integral_subset_monomials_restrict {ω : HomogeneousCoefficientSystem ρ} (h : ω.IntegralSubsetMonomials) : (transport_coefficient_system S ω).IntegralSubsetMonomials := by
  intro L _ _ o' x hx D hD
  obtain ⟨o, rfl, h_loc_3064⟩ := chart_index_of_empty_support hx
  have hx1 := hx.2.1
  have hrel := chart_equations_vanish hx.2.2 hx1
  have hDz : ∀ l, D (x (one_le_valuation_of_integral_ratios S r (l, none))) = 0 := by
    refine h L o _ (projected_chart_condition hx h_loc_3064) D fun a => ?_
    simpa [extended_system_value ω a o hx1] using hD (sum_index_equiv_1 S ω.g (.inl a))
  have hnum : ∀ s t, D (x (one_le_valuation_of_integral_ratios S r (o, exists_exponential_counting_parameters s t))) = 0 := by
    intro s t
    have h0 := hD (sum_index_equiv_1 S ω.g (.inr (s, t)))
    rw [normalized_coefficient_value ω s t o hx1] at h0
    exact (mul_eq_zero.mp h0).resolve_left (right_ne_zero_of_mul_eq_one (hrel s t))
  have hden : ∀ s t, D (x (one_le_valuation_of_integral_ratios S r (o, den s t))) = 0 := by
    intro s t
    have h0 := congrArg D (hrel s t)
    rw [Derivation.leibniz, Derivation.map_one_eq_zero, hnum, smul_zero, add_zero, smul_eq_mul] at h0
    exact (mul_eq_zero.mp h0).resolve_left (left_ne_zero_of_mul_eq_one (hrel s t))
  have hcol : ∀ κ, D (x (one_le_valuation_of_integral_ratios S r (o, κ))) = 0 := by
    rintro (_ | ⟨s, t⟩)
    · exact hDz o
    · fin_cases t
      · exact hnum s 0
      · exact hden s 0
      · exact hnum s 1
      · exact hden s 1
  intro j
  obtain ⟨⟨l, κ⟩, rfl⟩ := (one_le_valuation_of_integral_ratios S r).surjective j
  rw [chart_cross_product_identity hx.2.2 hx1 l κ, Derivation.leibniz, hDz, hcol, smul_zero, smul_zero, add_zero]

theorem closed_induced_coefficient_system {ω : HomogeneousCoefficientSystem ρ} (h : ω.Closed_1) : (transport_coefficient_system S ω).Closed_1 := by
  intro L _ _ o' x hx a D D'
  obtain ⟨o, rfl, h_loc_3064⟩ := chart_index_of_empty_support hx
  have hx1 := hx.2.1
  obtain ⟨e, rfl⟩ := (sum_index_equiv_1 S ω.g).surjective a
  rcases e with a | ⟨s, t⟩
  · simp only [extended_system_value ω a o hx1]
    exact h L o _ (projected_chart_condition hx h_loc_3064) a D D'
  · have hrel := chart_equations_vanish hx.2.2 hx1 s t
    simp only [normalized_coefficient_value ω s t o hx1]
    set v := x (one_le_valuation_of_integral_ratios S r (o, exists_exponential_counting_parameters s t))
    set u := x (one_le_valuation_of_integral_ratios S r (o, den s t))
    have e1 := congrArg D hrel
    have e2 := congrArg D' hrel
    rw [Derivation.leibniz, Derivation.map_one_eq_zero, smul_eq_mul, smul_eq_mul] at e1 e2
    rw [Derivation.commutator_apply, Derivation.leibniz, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul]
    linear_combination (u * D' v) * e1 - (u * D v) * e2 - (D u * D' v - D' u * D v) * hrel

end Corollaries_1.LogCotangent_1.transformed_parameter_compatibility
