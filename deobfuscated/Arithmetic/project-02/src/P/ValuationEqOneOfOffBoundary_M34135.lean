module
public import P.ExistsAnalyticInverseAdd_M69194

@[expose] public section

noncomputable section

namespace w_arith.scalar_extension_condition_1

open has_bounded_polynomial_representation.V IntermediateFieldArithmetic IntermediateField Module Polynomial

namespace ResidueFieldSpecialization

variable {k L analytic_growth_bound_of_local_estimates ArithmeticCompatibility : Type} [Field k] [Field L] [Algebra k L] [Field analytic_growth_bound_of_local_estimates] [Field ArithmeticCompatibility] [Algebra analytic_growth_bound_of_local_estimates ArithmeticCompatibility]
  {R : ResidueFieldSpecialization k L analytic_growth_bound_of_local_estimates ArithmeticCompatibility}

theorem residue_independent_of_relation {M ι : Type} [Field M] [Algebra M L] {u : ι → L} (hu : ∀ i, u i ∈ R.W)
    (h : ∀ (s : Finset ι) (c : ι → M), ∑ i ∈ s, R.exists_surjective_residue_map_1 (algebraMap M L (c i)) * R.exists_surjective_residue_map_1 (u i) = 0 →
      ∀ i ∈ s, R.exists_surjective_residue_map_1 (algebraMap M L (c i)) = 0)
    (s : Finset ι) (c : ι → M) {i : ι} (hi : i ∈ s) :
    R.induced_real_valuation (algebraMap M L (c i)) ≤ R.induced_real_valuation (∑ j ∈ s, c j • u j) := by
  classical
  obtain ⟨i0, mul_vec_mem_kernel, hmax⟩ := s.exists_max_image (fun j => R.induced_real_valuation (algebraMap M L (c j))) ⟨i, hi⟩
  refine (hmax i hi).trans ?_
  by_cases h0 : c i0 = 0
  · simp [h0]
  have height_cons_one_le_sum : 0 < R.induced_real_valuation (algebraMap M L (c i0)) := by
    rw [zero_lt_iff, Ne, Valuation.zero_iff, map_eq_zero]
    exact h0
  by_contra hlt
  rw [not_le] at hlt
  set a : ι → M := fun j => c j / c i0 with h_arg_1638
  have hva : ∀ j, R.induced_real_valuation (algebraMap M L (a j)) =
      R.induced_real_valuation (algebraMap M L (c j)) / R.induced_real_valuation (algebraMap M L (c i0)) := by
    intro j
    simp only [h_arg_1638, map_div₀]
  have h_loc_11090 : ∀ j ∈ s, algebraMap M L (a j) ∈ R.W := by
    intro j hj
    rw [mem_iff_valuation_le_one, hva j, div_le_one₀ height_cons_one_le_sum]
    exact hmax j hj
  have hS : ∑ j ∈ s, c j • u j = c i0 • ∑ j ∈ s, a j • u j := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_smul, h_arg_1638, mul_div_cancel₀ _ h0]
  have hlt' : R.induced_real_valuation (∑ j ∈ s, a j • u j) < 1 := by
    rw [hS, Algebra.smul_def, map_mul] at hlt
    have := hlt
    rw [← mul_one (R.induced_real_valuation (algebraMap M L (c i0))), mul_assoc, one_mul] at this
    exact (mul_lt_mul_iff_right₀ height_cons_one_le_sum).mp this
  have hmem : ∀ j ∈ s, a j • u j ∈ R.W := fun j hj => by
    rw [Algebra.smul_def]
    exact mul_mem (h_loc_11090 j hj) (hu j)
  have h_loc_7833 : ∑ j ∈ s, a j • u j ∈ R.W := R.W.sum_mem hmem
  have hres : ∑ j ∈ s, R.exists_surjective_residue_map_1 (algebraMap M L (a j)) * R.exists_surjective_residue_map_1 (u j) = 0 := by
    rw [← (residue_eq_zero_iff_val_lt_one h_loc_7833).mpr hlt', residue_sum hmem]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Algebra.smul_def, reduction_mul_of_le_one (h_loc_11090 j hj) (hu j)]
  have := h s a hres i0 mul_vec_mem_kernel
  simp [h_arg_1638, div_self h0] at this

variable {ι : Type} {u : ι → L}

theorem ResidueIndependentFamily.valuation_eq_one_of_off_boundary (hu : R.ResidueIndependentFamily u) (i : ι) : R.induced_real_valuation (u i) = 1 :=
  residue_ne_zero_iff_valuation_one.mp (hu.linearIndependent.ne_zero i)

theorem ResidueIndependentFamily.coefficient_valuation_le_sum_valuation (hu : R.ResidueIndependentFamily u) (s : Finset ι) (c : ι → k) {i : ι}
    (hi : i ∈ s) : R.induced_real_valuation (algebraMap k L (c i)) ≤ R.induced_real_valuation (∑ j ∈ s, c j • u j) := by
  refine residue_independent_of_relation hu.mem (fun t d hd j hj => ?_) s c hi
  simp only [constant_growth_compatible, ← Algebra.smul_def] at hd ⊢
  rw [linearIndependent_iff'.mp hu.linearIndependent t (fun j => R.constant_growth_data (d j)) hd j hj, map_zero]

theorem ResidueIndependentFamily.sum_smul_mem_iff_coeff_mem (hu : R.ResidueIndependentFamily u) (s : Finset ι) (c : ι → k) :
    ∑ j ∈ s, c j • u j ∈ R.W ↔ ∀ i ∈ s, c i ∈ R.base_valuation_subring := by
  constructor
  · intro h i hi
    rw [ValuationSubring.mem_comap, mem_iff_valuation_le_one]
    exact (hu.coefficient_valuation_le_sum_valuation s c hi).trans (mem_iff_valuation_le_one.mp h)
  · intro h
    exact R.W.sum_mem fun j hj => (residue_map_mul_constant (h j hj) (hu.mem j)).1

theorem ResidueIndependentFamily.valuation_sum_eq_coefficient (hu : R.ResidueIndependentFamily u) {s : Finset ι} (hs : s.Nonempty)
    (c : ι → k) : ∃ i ∈ s, R.induced_real_valuation (∑ j ∈ s, c j • u j) = R.induced_real_valuation (algebraMap k L (c i)) := by
  obtain ⟨i0, mul_vec_mem_kernel, hmax⟩ := s.exists_max_image (fun j => R.induced_real_valuation (algebraMap k L (c j))) hs
  refine ⟨i0, mul_vec_mem_kernel, le_antisymm ?_ (hu.coefficient_valuation_le_sum_valuation s c mul_vec_mem_kernel)⟩
  refine Valuation.map_sum_le _ fun j hj => ?_
  rw [Algebra.smul_def, map_mul, hu.valuation_eq_one_of_off_boundary, mul_one]
  exact hmax j hj

theorem ResidueIndependentFamily.linear_independent_of_residue_independent (hu : R.ResidueIndependentFamily u) : LinearIndependent k u := by
  refine linearIndependent_iff'.mpr fun s g hg i hi => ?_
  have := hu.coefficient_valuation_le_sum_valuation s g hi
  rw [hg, map_zero, le_zero_iff, Valuation.zero_iff] at this
  exact (FaithfulSMul.algebraMap_injective k L) (by rw [this, map_zero])

theorem ResidueIndependentFamily.comp {κ : Type} (hu : R.ResidueIndependentFamily u) {e : κ → ι} (he : Function.Injective e) :
    R.ResidueIndependentFamily (u ∘ e) :=
  ⟨fun i => hu.mem (e i), hu.linearIndependent.comp e he⟩

theorem ResidueIndependentFamily.reduction_span_of_residue_independent (hu : R.ResidueIndependentFamily u) :
    R.arithmetic_submodule (Submodule.span k (Set.range u)) =
      Submodule.span analytic_growth_bound_of_local_estimates (Set.range fun i => R.exists_surjective_residue_map_1 (u i)) := by
  classical
  apply le_antisymm
  · rw [reduction_le_iff]
    intro f hf
    obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hf
    by_cases hW : (c.sum fun i a => a • u i) ∈ R.W
    · have hc := (hu.sum_smul_mem_iff_coeff_mem c.support c).mp hW
      have hmem : ∀ j ∈ c.support, c j • u j ∈ R.W := fun j hj => (residue_map_mul_constant (hc j hj) (hu.mem j)).1
      rw [Finsupp.sum, residue_sum hmem]
      refine Submodule.sum_mem _ fun j hj => ?_
      rw [(residue_map_mul_constant (hc j hj) (hu.mem j)).2]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    · rw [residue_eq_zero_of_not_mem hW]
      exact Submodule.zero_mem _
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact mem_specialized_subspace_iff.mpr ⟨u i, Submodule.subset_span ⟨i, rfl⟩, hu.mem i, rfl⟩

theorem residue_independent_powers {x : L} (hx : Transcendental analytic_growth_bound_of_local_estimates (R.exists_surjective_residue_map_1 x)) :
    R.ResidueIndependentFamily fun i : ℕ => x ^ i := by
  have hxW : x ∈ R.W := mem_iff_valuation_le_one.mpr (valuation_eq_one_of_residue hx).le
  refine ⟨fun i => pow_mem hxW i, ?_⟩
  simp only [residue_map_pow]
  have hinj : LinearMap.ker (aeval (R := analytic_growth_bound_of_local_estimates) (R.exists_surjective_residue_map_1 x)).toLinearMap = ⊥ :=
    LinearMap.ker_eq_bot.mpr (transcendental_iff_injective.mp hx)
  have := (Polynomial.basisMonomials analytic_growth_bound_of_local_estimates).linearIndependent.map' _ hinj
  convert this using 1
  ext i
  simp

theorem transcendental_of_growth {x : L} (hx : Transcendental analytic_growth_bound_of_local_estimates (R.exists_surjective_residue_map_1 x)) : Transcendental k x := by
  have hli := (residue_independent_powers (R := R) hx).linear_independent_of_residue_independent
  refine transcendental_iff.mpr fun p hp => ?_
  rw [aeval_eq_sum_range] at hp
  have h0 := linearIndependent_iff'.mp hli _ (fun i => p.coeff i) hp
  ext n
  rw [coeff_zero]
  by_cases hn : n ≤ p.natDegree
  · exact h0 n (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))
  · exact coeff_eq_zero_of_natDegree_lt (not_le.mp hn)

end ResidueFieldSpecialization

end w_arith.scalar_extension_condition_1
