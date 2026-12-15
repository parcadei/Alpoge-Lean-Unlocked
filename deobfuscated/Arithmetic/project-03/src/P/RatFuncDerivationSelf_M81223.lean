module
public import P.NormalizedSectionMembership_M83127
public import P.NestedAevalEqMapEval_M35521

@[expose] public section

noncomputable section

namespace w_arith.scalar_extension_condition_1

open has_bounded_polynomial_representation.V IntermediateFieldArithmetic IntermediateField Module Polynomial
open scoped Polynomial.Bivariate

namespace ResidueFieldSpecialization

variable {k L analytic_growth_bound_of_local_estimates ArithmeticCompatibility : Type} [Field k] [Field L] [Algebra k L] [Field analytic_growth_bound_of_local_estimates] [Field ArithmeticCompatibility] [Algebra analytic_growth_bound_of_local_estimates ArithmeticCompatibility]
  {R : ResidueFieldSpecialization k L analytic_growth_bound_of_local_estimates ArithmeticCompatibility}
variable {F K : Type} [Field F] [Field K] [Algebra F K] [Algebra F k] [Algebra K L] [Algebra F L]
  [IsScalarTower F K L] [IsScalarTower F k L]

theorem NormalizedSectionMembership.smul {x z h : K} {n : ℕ} (hh : R.NormalizedSectionMembership F x z n h) {c : F}
    (hc : algebraMap F L c ∈ R.W) : R.NormalizedSectionMembership F x z n (c • h) := by
  refine ⟨Submodule.smul_mem _ c hh.mem_sections, ?_⟩
  rw [smul_div_assoc, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply F K L]
  exact mul_mem hc hh.mem

variable [Algebra.IsPushout F K k L] [IsAlgClosed k] [Mie_100 k L] [IsGalois F k] [CharZero F] {x z : K} {n : ℕ}

variable (k L) in
include k L in
theorem rat_func_derivation_self (hx : Transcendental F x) : rat_func_derivation F x x = 1 :=
  (algebraMap K L).injective (by
    rw [map_rat_func_derivation k L hx, rat_func_derivation_self_1 (algebra_map_condition_of_transcendental k L hx), map_one])

theorem normalized_section_iff_exists_coefficients (hx : Transcendental F x) {h : K} :
    R.NormalizedSectionMembership F x x n h ↔ h ∈ exists_polynomial_of_independent_ratios F k L x n ∧ algebraMap K L h ∈ R.W := by
  have e : h / rat_func_derivation F x x ^ n = h := by rw [rat_func_derivation_self k L hx, one_pow, div_one]
  constructor
  · intro hh
    have hm := hh.mem
    rw [e] at hm
    exact ⟨hh.mem_sections, hm⟩
  · rintro ⟨hs, hm⟩
    refine ⟨hs, ?_⟩
    rwa [e]

theorem ResidueIndependentFamily.normalized_section_iff_exists_coefficients (hx : Transcendental F x) {ι : Type} [Fintype ι] {e : ι → K}
    (he : Submodule.span F (Set.range e) = exists_polynomial_of_independent_ratios F k L x n)
    (ho : R.ResidueIndependentFamily fun a => algebraMap K L (e a)) {h : K} :
    R.NormalizedSectionMembership F x x n h ↔ ∃ c : ι → F, (∀ a, algebraMap F L (c a) ∈ R.W) ∧ h = ∑ a, c a • e a := by
  have e1 : ∀ g : K, g / rat_func_derivation F x x ^ n = g := fun g =>
    by rw [rat_func_derivation_self k L hx, one_pow, div_one]
  have lie_bracket_eq_zero_of_ne : ∀ a, e a ∈ exists_polynomial_of_independent_ratios F k L x n := fun a => he ▸ Submodule.subset_span ⟨a, rfl⟩
  have ho' : R.ResidueIndependentFamily fun a => algebraMap K L (e a / rat_func_derivation F x x ^ n) := by simpa only [e1] using ho
  constructor
  · intro hh
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun F).1 (he ▸ hh.mem_sections)
    exact ⟨c, (ResidueIndependentFamily.normalized_sum_mem_iff lie_bracket_eq_zero_of_ne ho' c).1 hh, rfl⟩
  · rintro ⟨c, hc, rfl⟩
    exact (ResidueIndependentFamily.normalized_sum_mem_iff lie_bracket_eq_zero_of_ne ho' c).2 hc

variable [IsAlgClosed analytic_growth_bound_of_local_estimates] [Mie_100 analytic_growth_bound_of_local_estimates ArithmeticCompatibility]

theorem IntegralDifferentialBasis.separating_element_valuation_bound (hx : Transcendental F x)
    (hz : R.SeparatingIntegralElement (algebraMap K L z)) {u w y h : K} {N : ℕ}
    (hf : R.IntegralDifferentialBasis (algebraMap K L u) fun j : Fin N => algebraMap K L w ^ (j : ℕ))
    (hu : R.SeparatingIntegralElement (algebraMap K L u)) (hy : R.induced_real_valuation (algebraMap K L y) = 1)
    (hh : h ∈ exists_polynomial_of_independent_ratios F k L x n) {A : F[X][Y]} (hA : A.degree < N)
    (he : aevalAeval u w A * rat_func_derivation F x u ^ n = h * y) :
    R.NormalizedSectionMembership F x z n h ↔ ∀ j i, algebraMap F L ((A.coeff j).coeff i) ∈ R.W := by
  rw [normalized_section_membership_congr hx hz hu]
  have hd : rat_func_derivation F x u ^ n ≠ 0 := pow_ne_zero _ (hu.derivation_ne_zero_of_separating_element hx)
  have hy0 : y ≠ 0 := by
    rintro rfl
    simp at hy
  have e : h / rat_func_derivation F x u ^ n = aevalAeval u w A / y := by
    rw [div_eq_div_iff hd hy0]
    exact he.symm
  have wed_100 : algebraMap K L (h / rat_func_derivation F x u ^ n) ∈ R.W ↔ algebraMap K L (aevalAeval u w A) ∈ R.W := by
    rw [e, map_div₀, mem_iff_valuation_le_one, mem_iff_valuation_le_one, map_div₀, hy, div_one]
  rw [← hf.eval_mem_iff_coeffs_mem hA, ← wed_100]
  exact ⟨fun hh' => hh'.mem, fun hm => ⟨hh, hm⟩⟩

theorem NormalizedSectionMembership.normalized_section_division {sp : PadicComplexValuation k L → PadicComplexValuation analytic_growth_bound_of_local_estimates ArithmeticCompatibility} (commuting_matrix_polynomial_relation : R.specialization_place_condition sp)
    (hg : R.PointTransferHypotheses) (hx : Transcendental F x) (hz : R.SeparatingIntegralElement (algebraMap K L z)) {h : K}
    (hh : R.NormalizedSectionMembership F x z n h) :
    algebraMap K L (h / rat_func_derivation F x z ^ n) ∈ power_span_1 k (algebraMap K L z) n ∧
      R.exists_surjective_residue_map_1 (algebraMap K L (h / rat_func_derivation F x z ^ n)) ∈ power_span_1 analytic_growth_bound_of_local_estimates (R.exists_surjective_residue_map_1 (algebraMap K L z)) n := by
  have h1 : algebraMap K L (h / rat_func_derivation F x z ^ n) ∈ power_span_1 k (algebraMap K L z) n :=
    (independent_ratio_mem_iff hx (hz.transcendental_of_separating F)).2 hh.mem_sections
  refine ⟨h1, ?_⟩
  rw [commuting_matrix_polynomial_relation.specialize_multiple_divisor hg hz n]
  exact commuting_matrix_polynomial_relation _ _ h1

end ResidueFieldSpecialization

end w_arith.scalar_extension_condition_1
