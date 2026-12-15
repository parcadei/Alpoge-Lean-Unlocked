import P.IterateGrowthBounds_M33989
import P.PrimeDvdOfDerivEqZeroOfResidueEqZero_M19154
import P.Valuation_Integral_M52257

set_option autoImplicit false
noncomputable section
namespace UniformPoints_1.ValuationBasis.W
open MvPolynomial Set
open UniformBounds_1 (ThetaAdditionLaw EtaleSolution mem_valuation_submodule_iff)
open UniformPoints_1.IntegralValuations_2

theorem exists_base_coordinates_of_galois_stable_line (mem_of_iterate_smul_relation : UniformPoints_1.W.theta_locus_cardinality_criterion) (uniform_points_of_dehomogenization_1 : UniformPoints_1.intermediate_field_descent_condition_4) (uniform_algebra_bounds_of_dehomogenization : UniformBounds_1.ideal_extension_condition) (dvd_of_frequently_pow_dvd : UniformBounds_1.valuation_minimal_transcendence_basis_criterion) : UniformPoints_1.W.valuation_extension_hypothesis_5 := by
  intro s k K _ _ _ _ fg σ _ _ z D exists_valuation_comparison_family _ _ _ M _ x l u x1 top algebraic_descent_of_valuation_tests rel exists_witness_of_auxiliary_minor _ j f hf
  have lv := uniform_algebra_bounds_of_dehomogenization k K fg σ z D exists_valuation_comparison_family
  choose p p0 hp using fun q : Fin M × (σ → Fin M) => bou_100.den (k := k) (fun a => x (q.2 a) / x q.1) f
  obtain ⟨e, he⟩ : ∃ e, ∀ q, (s + 1) * (p q).totalDegree ≤ e :=
    ⟨Finset.univ.sup fun q => (s + 1) * (p q).totalDegree, fun q => Finset.le_sup (f := fun q => (s + 1) * (p q).totalDegree) (Finset.mem_univ q)⟩
  have cont_diff_at_smul_fderiv_apply : ∀ O m t γ, EtaleSolution D O m t γ → O.valuation f * γ ≤ 1 → EtaleSolution D O m (f * t) 1 := by
    rintro O m t γ ⟨w, h1, h2⟩ h3
    refine ⟨w, h1, ?_⟩
    rw [map_mul]
    exact (mul_le_mul_right h2 _).trans (by rw [← mul_assoc]; exact mul_le_mul_left h3 _)
  have u1 : u ∈ ThetaAdditionLaw D l := mem_valuation_submodule_iff.2 fun O o => by
    obtain ⟨w, h1, h2⟩ := exists_witness_of_auxiliary_minor.2.2.1 O o
    exact ⟨w, h1, h2.trans (mul_le_mul_left (inv_le_one_of_one_le₀ (le_max_left _ _)) _)⟩
  have un : ∀ n, u ^ n ∈ ThetaAdditionLaw D (l * n) := fun n => by
    induction n with
    | zero => exact mem_valuation_submodule_iff.2 fun O _ => ⟨fun _ => 0, fun _ => O.zero_mem, by simp⟩
    | succ n ih =>
      rw [pow_succ, Nat.mul_succ]
      exact (lv _).2.1 _ (Submodule.mul_mem_mul ih u1)
  refine (isIntegral_of_smul_mem_submodule (ThetaAdditionLaw D (l * j * e)) (fun h => ?_) (lv _).1 f fun t ht => ?_).isAlgebraic
  · have h1 := un (j * e)
    rw [← mul_assoc, h] at h1
    exact pow_ne_zero _ exists_witness_of_auxiliary_minor.2.1 h1
  refine algebraic_descent_of_valuation_tests _ _ fun O b J go => ?_
  obtain ⟨w, i, exists_monic_division_degree_bound, -⟩ := go.1.2.2
  obtain ⟨bounded_complexity_of_uniform_implication, -, ⟨π, hπ⟩, -⟩ := dvd_of_frequently_pow_dvd k K fg σ O w i exists_monic_division_degree_bound
  rcases hf O b J π go hπ with g | g
  · have l := he (b, J)
    rw [add_mul, one_mul] at l
    obtain ⟨tb, h1⟩ : IsTranscendenceBasis k (fun a => x (J a) / x b) ∧ O.valuation π ^ e ≤ O.valuation (aeval (fun a => x (J a) / x b) (p (b, J))) := by
      rcases go.2 with lie_generators_eq_smul | ⟨r, i', d⟩
      · exact ⟨lie_generators_eq_smul.2.elim fun _ h => h.1.tb, (pow_le_pow_right_of_le_one' hπ.2.1.le (le_of_add_le_right l)).trans ((uniform_points_of_dehomogenization_1 k K fg σ z D exists_valuation_comparison_family O _ bounded_complexity_of_uniform_implication.2 lie_generators_eq_smul).2.2 π hπ _ (p0 (b, J)))⟩
      · exact ⟨d.1, (pow_le_pow_right_of_le_one' hπ.2.1.le (le_of_add_le_left l)).trans (((mem_of_iterate_smul_relation k K fg σ z D exists_valuation_comparison_family _ x top s _ i' x1 rel r).2 O π d hπ).1 _ (p0 (b, J)))⟩
    have h2 := (O.valuation_le_one_iff _).2 (hp (b, J) tb O bounded_complexity_of_uniform_implication.2 fun a => go.1.2.1 _)
    rw [map_mul, mul_comm] at h2
    exact cont_diff_at_smul_fderiv_apply O _ t _ (g e t ht) ((mul_le_mul_right h1 _).trans h2)
  · exact cont_diff_at_smul_fderiv_apply O _ t _ (mem_valuation_submodule_iff.1 ht O bounded_complexity_of_uniform_implication) (by rw [mul_one]; exact (O.valuation_le_one_iff _).2 g)

end UniformPoints_1.ValuationBasis.W
