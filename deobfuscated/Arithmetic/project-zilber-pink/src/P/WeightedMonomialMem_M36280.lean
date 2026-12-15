import P.ExistsQuarticDuplicationMatrix_M08156
import P.ExistsKernelVectorOrBoundedMultiplier_M67318

set_option autoImplicit false
namespace PolynomialMethods.K.IntermediateFieldArithmetic_1
open Polynomial Module IntermediateField Matrix

theorem weighted_monomial_mem (arithmetic_valuation_condition_holds : arithmetic_valuation_condition) {R : ℕ} (exi_138 : 4 ≤ R) : ∃ (M : ℕ) (c : ℂ → ℕ → ℤ), Ari_100 R 143 M ∧ (∀ z, is_dependent_over_set R z → ∀ m, |c z m| ≤ M) ∧
    ∀ (σ : Type) [Fintype σ] (l : σ → ℂ) (x : σ → ℚ), (∀ i, is_dependent_over_set R (l i)) →
      (l ⬝ᵥ (fun i => (x i : ℂ)) = 0 ↔ ∀ m, ∑ i, c (l i) m * x i = 0) := by
  obtain ⟨-, -, _, ζ, M, Δ, m, sum_imaginary_smul_eq, top, -, -, padic_field_derivation, -, -, co⟩ := exists_quartic_duplication_matrix arithmetic_valuation_condition_holds exi_138 (finite_dependent_elements R).toFinset fun z => (finite_dependent_elements R).mem_toFinset.1
  choose! q bracket_quadratic_form_le definable_formula_exists_arrays c c1 c2 using fun z (h : is_dependent_over_set R z) => co z ((finite_dependent_elements R).mem_toFinset.2 h)
  refine ⟨M, c, m, c1, fun σ _ l x h => ?_⟩
  have e : aeval (ζ : ℂ) (∑ i, x i • q (l i)) = R.factorial * l ⬝ᵥ fun i => (x i : ℂ) := by
    rw [map_sum, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, definable_formula_exists_arrays _ (h i), Rat.smul_def]; ring
  have f : ∀ m, ∑ i, c (l i) m * x i = Δ * (∑ i, x i • q (l i)).coeff m := fun m => by
    rw [finset_sum_coeff, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [← c2 _ (h i), coeff_smul, smul_eq_mul]; ring
  have g := mem_degreeLT.1 (Submodule.sum_mem _ (t := Finset.univ) fun i _ => Submodule.smul_mem _ (x i) (mem_degreeLT.2 (bracket_quadratic_form_le _ (h i))))
  simp only [f]
  generalize ∑ i, x i • q (l i) = Q at e g
  refine ⟨fun z m => ?_, fun z => ?_⟩
  · rw [show Q = 0 from by_contra fun entry_condition => g.not_ge ?_, coeff_zero, mul_zero]
    rw [← (Field.primitive_element_iff_minpoly_natDegree_eq ℚ ζ).1 top, ← degree_eq_natDegree (minpoly.ne_zero sum_imaginary_smul_eq.tower_top)]
    exact minpoly.degree_le_of_ne_zero ℚ ζ entry_condition (Subtype.ext ((aeval_algHom_apply (IntermediateField.val _) ζ Q).symm.trans
      (e.trans (by rw [z, mul_zero]; rfl))))
  · rw [show Q = 0 from Polynomial.ext fun m => (mul_eq_zero.1 (z m)).resolve_left (Int.cast_ne_zero.2 padic_field_derivation), map_zero] at e
    exact (mul_eq_zero.1 e.symm).resolve_left (Nat.cast_ne_zero.2 R.factorial_ne_zero)

theorem number_field_valuation_of_arithmetic (arithmetic_valuation_condition_holds : arithmetic_valuation_condition) : power_series_evaluation_valuation_condition := by
  intro σ _ R 𝓛 exi_138 n h
  have exi_138 : 65536 ≤ R := exi_138
  obtain ⟨M, c, m, c1, e⟩ := weighted_monomial_mem arithmetic_valuation_condition_holds (R := R) (by omega)
  have r : Ari_100 R 0 R := ⟨by omega, le_rfl⟩
  have t : Ari_100 R 0 2 := r.reindex_bounded_family (by omega)
  refine exists_kernel_vector_or_bounded_multiplier {v | ∃ l ∈ 𝓛, ∃ k, v = fun i => c (l i) k} (M := M) ?_ (by omega) n
    ((r.mul (r.mul (((t.mul (r.mul m)).add (t.reindex_bounded_family one_le_two)).pow (t.pow r)))).fin (by omega)) _ fun x =>
    ⟨?_, fun k l a => (e σ l x fun i => h l a (i, ())).2 fun j => k _ ⟨l, a, j, rfl⟩⟩
  · rintro _ ⟨l, a, k, rfl⟩ i
    exact c1 _ (h l a (i, ())) k
  · rintro k _ ⟨l, a, j, rfl⟩
    exact (e σ l x fun i => h l a (i, ())).1 (k l a) j

end PolynomialMethods.K.IntermediateFieldArithmetic_1
