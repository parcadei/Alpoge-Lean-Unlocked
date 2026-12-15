module
public import P.ExistsFiniteGeneratorsAffineImage_M60685

@[expose] public section

noncomputable section

namespace w_arith.scalar_extension_condition_1

open has_bounded_polynomial_representation.V IntermediateFieldArithmetic IntermediateField Module Polynomial

namespace ResidueFieldSpecialization

variable {k L analytic_growth_bound_of_local_estimates ArithmeticCompatibility : Type} [Field k] [Field L] [Algebra k L] [Field analytic_growth_bound_of_local_estimates] [Field ArithmeticCompatibility] [Algebra analytic_growth_bound_of_local_estimates ArithmeticCompatibility]
  {R : ResidueFieldSpecialization k L analytic_growth_bound_of_local_estimates ArithmeticCompatibility}

variable {x : L}

theorem exists_fraction_with_unit_denominator (hx : Transcendental analytic_growth_bound_of_local_estimates (R.exists_surjective_residue_map_1 x)) {c : L} (hc : c ∈ k⟮x⟯)
    (hW : c ∈ R.W) : ∃ a b : R.base_valuation_subring[X], R.induced_real_valuation (aeval x b) = 1 ∧ c = aeval x a / aeval x b := by
  classical
  obtain ⟨r, s, rfl⟩ := (mem_adjoin_simple_iff k _).mp hc
  by_cases hs : aeval x s = 0
  · exact ⟨0, 1, by simp, by simp [hs]⟩
  obtain ⟨-, i, hi⟩ := exists_coeff_valuation_eq (R := R) hx s
  have hsi : s.coeff i ≠ 0 := by
    intro h0
    apply hs
    rw [← Valuation.zero_iff R.induced_real_valuation, hi, h0, map_zero, map_zero]
  have hu : algebraMap k L (s.coeff i)⁻¹ ≠ 0 := by simpa using hsi
  have hs' : R.induced_real_valuation (aeval x (C (s.coeff i)⁻¹ * s)) = 1 := by
    rw [map_mul, aeval_C, map_mul, hi, ← map_mul, ← map_mul, inv_mul_cancel₀ hsi, map_one, map_one]
  have hq : aeval x r / aeval x s = aeval x (C (s.coeff i)⁻¹ * r) / aeval x (C (s.coeff i)⁻¹ * s) := by
    simp only [map_mul, aeval_C]
    rw [mul_div_mul_left _ _ hu]
  have hs0 : aeval x (C (s.coeff i)⁻¹ * s) ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hs'
    exact zero_ne_one hs'
  have hr' : R.induced_real_valuation (aeval x (C (s.coeff i)⁻¹ * r)) ≤ 1 := by
    have : aeval x (C (s.coeff i)⁻¹ * r) = aeval x r / aeval x s * aeval x (C (s.coeff i)⁻¹ * s) := by
      rw [hq, div_mul_cancel₀ _ hs0]
    rw [this, map_mul, hs', mul_one]
    exact mem_iff_valuation_le_one.mp hW
  have hcoeff : ∀ p : k[X], R.induced_real_valuation (aeval x p) ≤ 1 → ∀ j, p.coeff j ∈ R.base_valuation_subring := fun p hp j =>
    ValuationSubring.mem_comap.mpr
      (mem_iff_valuation_le_one.mpr (((exists_coeff_valuation_eq (R := R) hx p).1 j).trans hp))
  obtain ⟨a, ha, -⟩ := exists_algebraic_polynomial_lift (hcoeff _ hr')
  obtain ⟨b, hb, -⟩ := exists_algebraic_polynomial_lift (hcoeff _ hs'.le)
  refine ⟨a, b, ?_, ?_⟩
  · rw [← aeval_map_algebraMap k, hb, hs']
  · rw [hq, ← ha, ← hb, aeval_map_algebraMap, aeval_map_algebraMap]

theorem residue_of_mem_adjoin (hx : Transcendental analytic_growth_bound_of_local_estimates (R.exists_surjective_residue_map_1 x)) {c : L} (hc : c ∈ k⟮x⟯) :
    R.exists_surjective_residue_map_1 c ∈ analytic_growth_bound_of_local_estimates⟮R.exists_surjective_residue_map_1 x⟯ := by
  by_cases hW : c ∈ R.W
  · obtain ⟨a, b, hb, rfl⟩ := exists_fraction_with_unit_denominator hx hc hW
    have hxW : x ∈ R.W := mem_iff_valuation_le_one.mpr (valuation_eq_one_of_residue hx).le
    rw [(residue_factorization_div (residue_comp_eq hxW a).1 hb).2, (residue_comp_eq hxW a).2, (residue_comp_eq hxW b).2]
    have hmem : ∀ p : analytic_growth_bound_of_local_estimates[X], aeval (R.exists_surjective_residue_map_1 x) p ∈ analytic_growth_bound_of_local_estimates⟮R.exists_surjective_residue_map_1 x⟯ := fun p =>
      algebra_adjoin_le_adjoin analytic_growth_bound_of_local_estimates _ (aeval_mem_adjoin_singleton analytic_growth_bound_of_local_estimates _)
    exact div_mem (hmem _) (hmem _)
  · rw [residue_eq_zero_of_not_mem hW]
    exact zero_mem _

variable {ι : Type} [Fintype ι] {y : ι → L}

theorem IntegralDifferentialBasis.valuation_coeff_le_sum (h : R.IntegralDifferentialBasis x y) (c : ι → k⟮x⟯) (j : ι) :
    R.induced_real_valuation (c j : L) ≤ R.induced_real_valuation (∑ j, c j • y j) := by
  refine residue_independent_of_relation (M := k⟮x⟯) h.mem (fun s d hd i hi => ?_) Finset.univ c
    (Finset.mem_univ j)
  have hmem : ∀ i, R.exists_surjective_residue_map_1 (d i : L) ∈ analytic_growth_bound_of_local_estimates⟮R.exists_surjective_residue_map_1 x⟯ := fun i =>
    residue_of_mem_adjoin h.dedekind_data_2.transcendental (d i).2
  have := linearIndependent_iff'.mp h.linearIndependent s (fun i => ⟨_, hmem i⟩) hd i hi
  exact congrArg Subtype.val this

theorem IntegralDifferentialBasis.sum_smul_mem_iff_coeff_mem (h : R.IntegralDifferentialBasis x y) (c : ι → k⟮x⟯) :
    ∑ j, c j • y j ∈ R.W ↔ ∀ j, (c j : L) ∈ R.W := by
  constructor
  · intro hs j
    exact mem_iff_valuation_le_one.mpr ((h.valuation_coeff_le_sum c j).trans (mem_iff_valuation_le_one.mp hs))
  · intro hc
    refine R.W.sum_mem fun j _ => ?_
    rw [Algebra.smul_def]
    exact mul_mem (hc j) (h.mem j)

theorem IntegralDifferentialBasis.exists_even_period_witnesses [Mie_100 k L] (h : R.IntegralDifferentialBasis x y) {f : L} (hf : f ∈ R.W) :
    ∃ c : ι → k⟮x⟯, (∀ j, (c j : L) ∈ R.W) ∧ f = ∑ j, c j • y j := by
  have hmem : f ∈ Submodule.span k⟮x⟯ (Set.range y) := by
    rw [h.span_lifted_field_basis]
    exact Submodule.mem_top
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun k⟮x⟯).mp hmem
  exact ⟨c, (h.sum_smul_mem_iff_coeff_mem c).mp (hc ▸ hf), hc.symm⟩

theorem IntegralDifferentialBasis.henselian_comap_finite_extension [Mie_100 k L] (h : R.IntegralDifferentialBasis x y) {f : L} (hf : f ∈ R.W) (i : ℕ) :
    ((minpoly k⟮x⟯ f).coeff i : L) ∈ R.W := by
  set O : ValuationSubring k⟮x⟯ := R.W.comap (algebraMap k⟮x⟯ L)
  let N : Submodule O L := Submodule.span O (Set.range y)
  have hN : ∀ g ∈ R.W, g ∈ N := by
    intro g hg
    obtain ⟨c, hc, rfl⟩ := h.exists_even_period_witnesses hg
    refine Submodule.sum_mem _ fun j _ => ?_
    have : c j • y j = (⟨c j, ValuationSubring.mem_comap.mpr (hc j)⟩ : O) • y j := rfl
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have h_loc_12515 : ∀ g ∈ N, g ∈ R.W := by
    intro g hg
    induction hg using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨j, rfl⟩ := hg
      exact h.mem j
    | zero => exact zero_mem _
    | add _ _ _ _ ha hb => exact add_mem ha hb
    | smul a g _ hg =>
      rw [Algebra.smul_def]
      exact mul_mem (ValuationSubring.mem_comap.mp a.2) hg
  have hint : IsIntegral O f := by
    refine isIntegral_of_smul_mem_submodule N ?_ (Submodule.fg_span (Set.finite_range y)) f fun g hg => ?_
    · intro hb
      have h1 := hN 1 R.W.one_mem
      rw [hb, Submodule.mem_bot] at h1
      exact one_ne_zero h1
    · exact hN _ (mul_mem hf (h_loc_12515 g hg))
  rw [minpoly.isIntegrallyClosed_eq_field_fractions' k⟮x⟯ hint, coeff_map]
  exact ValuationSubring.mem_comap.mp ((minpoly O f).coeff i).2

end ResidueFieldSpecialization

end w_arith.scalar_extension_condition_1
