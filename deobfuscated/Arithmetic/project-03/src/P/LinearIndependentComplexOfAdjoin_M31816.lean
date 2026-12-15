module
public import P.FourierCoefficientEqZeroOfNotTriangula_M21756
public import P.FiniteThetaWeightSublevel_M32868

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Matrix Complex

variable {g : ℕ}

open w_arith.AnalyticHypotheses

theorem linear_independent_complex_of_adjoin {M : ℕ} (hM : 0 < M) : field_polynomial_bound g M := by
  intro ι F hF hK
  set K := IntermediateField.adjoin ℚ {residue_character_component M}
  have eval2_smul_of_is_homogeneous : ∀ (k : K) (x : polynomial_index_space_1 g), k • x = (k : ℂ) • x := fun _ _ => rfl
  have h_loc_20671 : ∀ i, defined_over_with_bound (complex_subfield M) M (F i) := fun i =>
    defined_over_of_mem_alg_fin hM (rational_polynomial_subalgebra_le g M (hF i))
  have hcoeff : ∀ i d m, fourier_coefficient_linear_map M d m (F i) ∈ K := fun i d m => (h_loc_20671 i).fourier_coefficient_mem_field hM d m
  rw [linearIndependent_iff'] at hK ⊢
  intro s c hc
  let b := Module.Free.chooseBasis K ℂ
  have key : ∀ j, ∀ i ∈ s, b.repr (c i) j = 0 := by
    intro j
    apply hK s (fun i => b.repr (c i) j)
    simp only [eval2_smul_of_is_homogeneous]
    have h_loc_3150 : defined_over_with_bound ⊤ M (∑ i ∈ s, ((b.repr (c i) j : K) : ℂ) • F i) := by
      refine Finset.sum_induction _ (defined_over_with_bound ⊤ M) (fun _ _ => defined_over_with_bound.add) ?_ ?_
      · simpa using defined_over_algebra_map (g := g) (L := ⊤) M (Subfield.zero_mem _)
      · intro i _
        exact ((h_loc_20671 i).mono le_top).smul (Subfield.mem_top _)
    refine h_loc_3150.zero_of_fourier_coefficients_vanish hM fun d m => ?_
    have h0 := congrArg (fourier_coefficient_linear_map M d m) hc
    simp only [map_sum, map_smul, smul_eq_mul, map_zero] at h0
    let a : ι → K := fun i => ⟨fourier_coefficient_linear_map M d m (F i), hcoeff i d m⟩
    have h1 : ∑ i ∈ s, a i • c i = 0 := by
      rw [← h0]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Algebra.smul_def, mul_comm]
      rfl
    have h2 := congrArg (fun z => b.repr z j) h1
    simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply,
      smul_eq_mul, map_zero, Finsupp.coe_zero, Pi.zero_apply] at h2
    have h3 : ∑ i ∈ s, (a i : ℂ) * ((b.repr (c i) j : K) : ℂ) = 0 := by
      have := congrArg (fun z : K => (z : ℂ)) h2
      push_cast at this
      exact this
    simp only [map_sum, map_smul, smul_eq_mul]
    rw [← h3]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_comm]
  intro i hi
  exact (b.repr.map_eq_zero_iff).1 (Finsupp.ext fun j => key j i hi)

end w_arith.AbelianHeights_1
