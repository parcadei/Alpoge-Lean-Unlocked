module

public import P.FiniteRelationWitnesses_M29448
public import P.WittCharacter_M62172

@[expose] public section

noncomputable section
namespace Ari_102.Pri_101.prime_power_bound_condition.PolynomialSupport_4
open MvPolynomial

theorem exists_aeval_of_commute {K A σ : Type} [CommRing K] [Ring A] [Algebra K A] (ν : σ → A)
    (h : ∀ a b, Commute (ν a) (ν b)) :
    ∃ μ : MvPolynomial σ K →ₐ[K] A, ∀ a, μ (X a) = ν a := by
  have := Algebra.isMulCommutative_adjoin K (s := Set.range ν)
    (by rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ _; exact h a b)
  open scoped IsMulCommutative in
  exact ⟨(Algebra.adjoin K (Set.range ν)).val.comp
    (aeval fun a => ⟨ν a, Algebra.subset_adjoin ⟨a, rfl⟩⟩), fun a => by simp⟩

theorem exists_filtered_section_pair {K V σ : Type} [Field K] [AddCommGroup V] [Module K V]
    (π : MvPolynomial σ K →ₗ[K] V) (s : Set (σ →₀ ℕ)) (surj : Function.Surjective π)
    (ker : LinearMap.ker π = restrictSupport K sᶜ) :
    ∃ b : Module.Basis s K V, ∀ a, b a = π (monomial a.1 1) := by
  have commuting_matrix_polynomial_relation : Submodule.span K (Set.range fun a : s => (monomial a.1 1 : MvPolynomial σ K)) =
      restrictSupport K s := by
    rw [restrictSupport_eq_span, Set.image_eq_range]
  have hd : Disjoint (restrictSupport K s) (LinearMap.ker π) := by
    rw [ker, Submodule.disjoint_def]
    exact fun x h1 h2 => support_eq_empty.1 (Finset.coe_eq_empty.1
      (Set.subset_empty_iff.1 fun m hm => h2 hm (h1 hm)))
  have hsup : restrictSupport K s ⊔ restrictSupport K sᶜ = ⊤ := by
    rw [restrictSupport_eq_span, restrictSupport_eq_span, ← Submodule.span_union, ← Set.image_union,
      Set.union_compl_self, ← restrictSupport_eq_span, restrictSupport_univ]
  have e := congrArg (Submodule.map π) hsup
  rw [Submodule.map_sup, ← ker, show (LinearMap.ker π).map π = ⊥ from
    eq_bot_iff.2 (Submodule.map_le_iff_le_comap.2 le_rfl), sup_bot_eq, Submodule.map_top,
    LinearMap.range_eq_top.2 surj, ← commuting_matrix_polynomial_relation, ← Submodule.span_image, ← Set.range_comp] at e
  have li : LinearIndependent K fun a : s => (monomial a.1 1 : MvPolynomial σ K) := by
    simpa [Function.comp_def] using
      (basisMonomials σ K).linearIndependent.comp _ Subtype.val_injective
  exact ⟨Module.Basis.mk (li.map (commuting_matrix_polynomial_relation ▸ hd)) e.ge, fun a => Module.Basis.mk_apply _ _ _⟩

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
variable {K : Type} [Field K] [Infinite K] {E : Type} [Ring E] [Algebra K E]
  {t : PolynomialElimination_2.Mat_100 dep →₀ E}

theorem commute_of_mem_cutoffs (h : PolynomialElimination_2.PeriodicSubmodule p K t) {Q Q' : (ι → ℕ) → Prop} {x y : E}
    (hx : x ∈ PolynomialElimination_2.local_sq_error_cutoff_estimate p K t Q)
    (hy : y ∈ PolynomialElimination_2.local_sq_error_cutoff_estimate p K t Q') : Commute x y := by
  refine Commute.span_left (fun a ha => Commute.span_right (fun b hb => ?_) y hy) x hx
  obtain ⟨I, -, rfl⟩ := ha
  obtain ⟨J, -, rfl⟩ := hb
  exact h.smooth_second_derivative I J

omit [DecidableEq ι] [Infinite K] in
theorem monomial_eval_eq_list_prod (μ : PolynomialElimination_2.Pol_101 K dep →ₐ[K] E) (a : PolynomialElimination_2.Mat_100 dep) :
    μ (monomial a 1) = (Finset.univ.toList.map fun β => μ (X β) ^ a β).prod := by
  rw [monomial_eq, Finsupp.prod_fintype _ _ fun _ => pow_zero _, ← Finset.prod_map_toList, map_mul,
    map_list_prod, C_1, map_one, one_mul, List.map_map]
  simp only [Function.comp_def, map_pow]

omit [Fact p.Prime] in
theorem relation_value_eq_sum (ω : ι → ℝ) (a : PolynomialElimination_2.Mat_100 dep) :
    PolynomialElimination_2.weighted_span_value p ω a =
      ∑ l, ω l * PolynomialElimination_2.weighted_span_value p (PolynomialElimination_2.coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {l}) a := by
  simp only [PolynomialElimination_2.weighted_span_value, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [Finset.sum_eq_single β.1.1 (fun l _ hl => by simp [PolynomialElimination_2.coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero, Ne.symm hl])
    (fun h => absurd (Finset.mem_univ _) h)]
  simp [PolynomialElimination_2.coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero, nsmul_eq_mul]
  ring

omit [Fact p.Prime] in
theorem weighted_span_value_eq {s a : PolynomialElimination_2.Mat_100 dep}
    (h : ∀ l, PolynomialElimination_2.weighted_span_value p (PolynomialElimination_2.coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {l}) s =
      PolynomialElimination_2.weighted_span_value p (PolynomialElimination_2.coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {l}) a) (ω : ι → ℝ) :
    PolynomialElimination_2.weighted_span_value p ω s = PolynomialElimination_2.weighted_span_value p ω a := by
  rw [relation_value_eq_sum, relation_value_eq_sum]
  simp only [h]

end Ari_102.Pri_101.prime_power_bound_condition.PolynomialSupport_4
