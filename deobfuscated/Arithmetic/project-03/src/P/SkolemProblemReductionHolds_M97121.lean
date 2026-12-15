module
public import P.SkolemZerosPeriodic_M75280

@[expose] public section

noncomputable section
namespace w_arith.Roth_1.Subspace_1
open NumberField Polynomial

private theorem exists_embedding_one_le_norm {K : Type} [Field K] [NumberField K] {x : K}
    (hx : IsIntegral ℤ x) (h0 : x ≠ 0) : ∃ σ : K →+* ℂ, 1 ≤ ‖σ x‖ := by
  let a : 𝓞 K := ⟨x, hx⟩
  have ha : a ≠ 0 := fun h => h0 (congrArg (fun y : 𝓞 K => (y : K)) h)
  obtain ⟨w₀⟩ : Nonempty (InfinitePlace K) := inferInstance
  by_cases h : ∀ ⦃z⦄, z ≠ w₀ → z a < 1
  · exact ⟨w₀.embedding, by
      rw [InfinitePlace.norm_embedding_eq]; exact InfinitePlace.one_le_of_lt_one ha h⟩
  · push Not at h
    obtain ⟨z, -, hz⟩ := h
    exact ⟨z.embedding, by rw [InfinitePlace.norm_embedding_eq]; exact hz⟩

theorem skolem_problem_reduction_holds : skolem_problem_reduction := by
  intro K _ _ R Q hQ hR hcoeff k hk
  have hlead : Q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hQ
  obtain ⟨σ, hσ⟩ :=
    exists_embedding_one_le_norm (x := Q.leadingCoeff) (hcoeff Q.natDegree).1 hlead
  set P : ℂ[X] := Q.map σ with h_loc_20177
  have hP : P ≠ 0 := (Polynomial.map_ne_zero_iff σ.injective).mpr hQ
  have scaled_root_bound : P.IsRoot (k : ℂ) := by
    rw [IsRoot.def, show (k : ℂ) = σ (k : K) by simp, h_loc_20177, eval_map_apply, hk, map_zero]
  have hlt := scaled_root_bound.norm_lt_cauchyBound hP
  have hbound : (cauchyBound P : ℝ) ≤ R + 1 := by
    have hlo_118 : (0 : ℝ) ≤ R := by linarith
    have hsup : (((Finset.range P.natDegree).sup (‖P.coeff ·‖₊) : NNReal) : ℝ) ≤ R := by
      have hle : (Finset.range P.natDegree).sup (‖P.coeff ·‖₊) ≤ R.toNNReal := by
        refine Finset.sup_le fun i _ => ?_
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hlo_118, coe_nnnorm, h_loc_20177, coeff_map]
        exact (hcoeff i).2 σ
      calc _ ≤ (R.toNNReal : ℝ) := by exact_mod_cast hle
        _ = R := Real.coe_toNNReal _ hlo_118
    have hl : (1 : ℝ) ≤ (‖P.leadingCoeff‖₊ : ℝ) := by
      rw [coe_nnnorm, h_loc_20177, leadingCoeff_map]; exact hσ
    rw [cauchyBound, NNReal.coe_add, NNReal.coe_div, NNReal.coe_one]
    gcongr
    exact (div_le_self (NNReal.coe_nonneg _) hl).trans hsup
  have hk' : ‖(k : ℂ)‖ < cauchyBound P := by
    rw [← coe_nnnorm]; exact NNReal.coe_lt_coe.mpr hlt
  rw [Complex.norm_intCast] at hk'
  exact hk'.le.trans hbound

end w_arith.Roth_1.Subspace_1
