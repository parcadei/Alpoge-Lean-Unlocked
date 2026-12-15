module
public import P.ValuationConditionOfWeightedFrame_M33697
public import P.LinearIndependentPowMul_M31829
public import P.FgTopOfPolynomialReconstruction_M30170

@[expose] public section

noncomputable section
namespace w_arith.MonotoneChainCompleteness.finite_set_bound_reduction
open w_arith.MonotoneChainCompleteness w_arith.MonotoneChainCompleteness.ProperIntegralVariety w_arith.V Module

variable {k : Type} [Field k] {V : ProperIntegralVariety k}

variable [NumberField k]

theorem not_projective_measure_of_transcendental (hP : independent_family_card_le_degree_power) (hE : number_field_valuation_hypothesis_5) (hD : adapted_derivation_basis) (hC : exists_valuation_center_1)
    (A : V.CartierDivisor) {y : V.K} (hy : Transcendental (field_generated_by_family A) y) : ¬ A.projective_measure_condition := by
  rintro ⟨c, hc, h_exists_106⟩
  obtain ⟨q, s, 𝒜, -, h_loc_5482⟩ := hE k V Unit fun _ => A
  choose a ha using h_loc_5482 ()
  obtain ⟨C, h_loc_3918⟩ := hP k V.K (Fin (q + 1) ⊕ Unit) V.dim 𝒜.τ
    (Sum.elim (fun i => (a i)⁻¹) fun _ : Unit => y)
    (reconstruction_transcendence_basis hD 𝒜) (fg_top_of_polynomial_reconstruction 𝒜)
  set n := V.dim
  obtain ⟨m, h_le_3312, hmM⟩ :=
    (h_exists_106.and_eventually (Filter.eventually_ge_atTop (⌈(C : ℝ) * 3 ^ n / c⌉₊ + 1))).exists
  rw [weighted_frame_set_eq] at h_le_3312
  have hm : 0 < m := by omega
  have h_loc_23855 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hpos : (0 : ℝ) < c * (m : ℝ) ^ n := by positivity
  have hfin : 0 < finrank k (exists_polynomial_of_independent_ratios A m) := by exact_mod_cast hpos.trans_le h_le_3312
  have := Module.finite_of_finrank_pos hfin
  set h := finrank k (exists_polynomial_of_independent_ratios A m)
  let f : Fin h → V.K := fun i => (Module.finBasis k (exists_polynomial_of_independent_ratios A m) i : V.K)
  have hf : LinearIndependent k f :=
    (Module.finBasis k (exists_polynomial_of_independent_ratios A m)).linearIndependent.map' (exists_polynomial_of_independent_ratios A m).subtype
      (Submodule.ker_subtype _)
  have hs : ∀ i, A.Wei_100 m (f i) := fun i => (Module.finBasis k (exists_polynomial_of_independent_ratios A m) i).2
  have hind := linear_independent_pow_mul A hm f hf hs hy
  have hbound := h_loc_3918 (2 * m) ((m + 1) * h)
    ((fun p : Fin (m + 1) × Fin h => y ^ (p.1 : ℕ) * f p.2) ∘ finProdFinEquiv.symm)
    (hind.comp _ finProdFinEquiv.symm.injective)
    fun j => valuation_condition_of_weighted_frame A hC 𝒜.U 𝒜.covers a ha y
      (Nat.lt_succ_iff.mp (finProdFinEquiv.symm j).1.2) (hs _)
  have h_le_182 : ((m : ℝ) + 1) * h ≤ C * (2 * m + 1) ^ n := by exact_mod_cast hbound
  have h3 : ((2 : ℝ) * m + 1) ^ n ≤ 3 ^ n * (m : ℝ) ^ n := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith) n
  have hmn : (0 : ℝ) < (m : ℝ) ^ n := by positivity
  have key : c * ((m : ℝ) + 1) ≤ C * 3 ^ n := by
    have h1 : c * (m : ℝ) ^ n * ((m : ℝ) + 1) ≤ (C * 3 ^ n) * (m : ℝ) ^ n := by
      calc c * (m : ℝ) ^ n * ((m : ℝ) + 1) ≤ (h : ℝ) * ((m : ℝ) + 1) :=
            mul_le_mul_of_nonneg_right h_le_3312 (by positivity)
        _ = ((m : ℝ) + 1) * h := mul_comm _ _
        _ ≤ C * (2 * m + 1) ^ n := h_le_182
        _ ≤ C * (3 ^ n * (m : ℝ) ^ n) := mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = (C * 3 ^ n) * (m : ℝ) ^ n := by ring
    nlinarith
  have hceil : (C : ℝ) * 3 ^ n / c < m := by
    have := Nat.le_ceil ((C : ℝ) * 3 ^ n / c)
    have hM : ((⌈(C : ℝ) * 3 ^ n / c⌉₊ + 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast hmM
    push_cast at hM
    linarith
  rw [div_lt_iff₀ hc] at hceil
  nlinarith

end w_arith.MonotoneChainCompleteness.finite_set_bound_reduction
