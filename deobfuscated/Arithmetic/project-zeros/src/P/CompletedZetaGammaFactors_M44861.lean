import Mathlib
import P.CubicSplittingHeightData_M33870
import P.ExistsAevalCompatibleSpecialization_M00242
import P.ExistsPeriodicLatticeConstants_M56506
import P.DedekindZetaClassSum_M45357
import P.EntireEqOfEqRightHalfPlane_M12218

namespace Deduction_1

namespace graded_family_bound_2

open NumberField NumberField.InfinitePlace Complex

variable {K : Type*} [Field K] [NumberField K]

private lemma simplify_discriminant_power (a D c : ℝ) (ha : 0 < a) (hD : 0 < D) (hc : 0 < c) (s : ℂ) :
    (D : ℂ) ^ ((1 - s) / 2) * (a : ℂ) ^ (1 - s) * (1 / ((a : ℂ) * ((Real.sqrt D : ℝ) : ℂ))) *
      ((a * D * c : ℝ) : ℂ) ^ s = (D : ℂ) ^ (s / 2) * (c : ℂ) ^ s := by
  have e : ∀ x : ℝ, 0 < x → ∀ y : ℂ, (x : ℂ) ^ y = exp ((Real.log x : ℂ) * y) := fun x hx y => by
    rw [cpow_def_of_ne_zero (by exact_mod_cast hx.ne'), Complex.ofReal_log hx.le]
  have complex_linear_part_basis : (a : ℂ) = exp (Real.log a : ℂ) := by
    rw [← Complex.ofReal_exp, Real.exp_log ha]
  have lie_derivation_defects : ((Real.sqrt D : ℝ) : ℂ) = exp ((Real.log D : ℂ) * (1 / 2)) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hD, Complex.ofReal_exp]
    push_cast
    ring_nf
  have h_loc_2260 : Real.log (a * D * c) = Real.log a + Real.log D + Real.log c := by
    rw [Real.log_mul (by positivity) hc.ne', Real.log_mul ha.ne' hD.ne']
  rw [e (a * D * c) (by positivity), h_loc_2260, e D hD, e D hD, e c hc, e a ha, lie_derivation_defects, complex_linear_part_basis]
  simp only [one_div, mul_inv, ← Complex.exp_neg, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma lattice_coset_sum_eq_one (L : AddSubgroup K) (b : K)
    (hb : ∀ a ∈ (L : Set K), ∃ z : ℤ, Algebra.trace ℚ K (a * b) = z) :
    weighted_lattice_coset_sum L L (fun _ ↦ (1 : ℂ)) b = 1 := by
  unfold weighted_lattice_coset_sum
  have hsub : Subsingleton (L ⧸ L.addSubgroupOf L) := by
    rw [AddSubgroup.addSubgroupOf_self]
    exact QuotientAddGroup.subsingleton_quotient_top
  let _ : Unique (L ⧸ L.addSubgroupOf L) := uniqueOfSubsingleton 0
  rw [finsum_unique, Nat.card_unique]
  obtain ⟨z, hz⟩ := hb _ (Quotient.out (default : L ⧸ L.addSubgroupOf L)).2
  rw [hz]
  have : exp (2 * Real.pi * I * (((z : ℚ) : ℂ))) = 1 := by
    rw [← Complex.exp_int_mul_two_pi_mul_I z]
    congr 1
    push_cast
    ring
  rw [this]
  simp

theorem completed_zeta_gamma_factors (K : Type) [Field K] [NumberField K] : ∃ ξ : ℂ → ℂ, Differentiable ℂ ξ ∧
    (∀ s : ℂ, ξ (1 - s) = ξ s) ∧
    ∀ s : ℂ, 1 < s.re → ξ s = s * (s - 1) * ((|(discr K : ℝ)| : ℝ) : ℂ) ^ (s / 2) *
      Gammaℝ s ^ nrRealPlaces K * Gammaℂ s ^ nrComplexPlaces K * dedekindZeta K s := by
  classical
  obtain ⟨n, J, σ, blo_104, hζ, h_loc_16134⟩ := dedekind_zeta_class_sum K
  obtain ⟨ρ, ρ', hP⟩ := exists_periodic_lattice_constants K
  have key := fun i => hP (J i) (J i) ∅ (fun _ ↦ (1 : ℂ)) 1 (blo_104 i) (blo_104 i) le_rfl (by simp)
    (by simp) (by simp [real_place_product])
  choose E Ê hE h_loc_23810 h_loc_19097 h_arg_12100 h_mem_588 using key
  clear hP
  have hD : 0 < |(discr K : ℝ)| := abs_pos.mpr (by exact_mod_cast discr_ne_zero K)
  have h_le_1119 : ∀ i, 0 < ((FractionalIdeal.absNorm (J i : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℚ) : ℝ) := by
    intro i
    have h0 := FractionalIdeal.absNorm_nonneg (J i : FractionalIdeal (nonZeroDivisors (𝓞 K)) K)
    have h1 : FractionalIdeal.absNorm (J i : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) ≠ 0 := by
      rw [Ne, FractionalIdeal.absNorm_eq_zero_iff]
      exact blo_104 i
    exact_mod_cast lt_of_le_of_ne h0 (Ne.symm h1)
  have h_loc_1298 : ∀ i, ((FractionalIdeal.absNorm (J i : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℚ) : ℂ) ≠ 0 := by
    intro i
    rw [← Complex.ofReal_ratCast]
    exact_mod_cast (h_le_1119 i).ne'
  have h_loc_14352 : ((|(discr K : ℝ)| : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
  have h_lt_86 : ∀ i s, 1 < s.re → E i s = s * (s - 1) * real_place_factor_3 (∅ : Finset {v : InfinitePlace K // v.IsReal}) s *
      weighted_dirichlet_series (J i : Set K) (fun _ ↦ 1) s := by
    intro i s hs
    rw [h_loc_19097 i s hs]
    simp only [real_place_product, Finset.prod_empty, mul_one]
  have h_lt_1309 : ∀ i s, 1 < s.re → Ê i s = s * (s - 1) * real_place_factor_3 (∅ : Finset {v : InfinitePlace K // v.IsReal}) s *
      weighted_dirichlet_series (curve_integrality_corollary (J i : Set K)) (fun _ ↦ 1) s := by
    intro i s hs
    rw [h_arg_12100 i s hs]
    congr 1
    unfold weighted_dirichlet_series
    refine tsum_congr fun x => ?_
    congr 1
    simp only [real_place_product, Finset.prod_empty, mul_one]
    exact lattice_coset_sum_eq_one _ _ x.2.1
  have hrel : ∀ i s, E i s = 1 / (((FractionalIdeal.absNorm (J i : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℚ) : ℂ) *
      ((Real.sqrt |(discr K : ℝ)| : ℝ) : ℂ)) * Ê i (1 - s) := by
    intro i s
    obtain ⟨u, -, hu1, hus⟩ := (h_mem_588 i).1
    rw [hus s, hu1 rfl]
  have hβ : ∀ i, (((FractionalIdeal.absNorm (J i : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) *
      |(discr K : ℚ)| * FractionalIdeal.absNorm (J (σ i) : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℚ) : ℂ)) =
      ((((FractionalIdeal.absNorm (J i : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℚ) : ℝ) * |(discr K : ℝ)| *
        ((FractionalIdeal.absNorm (J (σ i) : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℚ) : ℝ) : ℝ) : ℂ) := by
    intro i
    rw [← Complex.ofReal_ratCast]
    congr 1
    push_cast
    ring
  have h_loc_1480 : ∀ i s, Ê i s = (((FractionalIdeal.absNorm (J i : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℚ) : ℝ) *
      |(discr K : ℝ)| * ((FractionalIdeal.absNorm (J (σ i) : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℚ) : ℝ) : ℝ) ^ s *
      E (σ i) s := by
    intro i s
    have eva_108 : ((((FractionalIdeal.absNorm (J i : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℚ) : ℝ) *
        |(discr K : ℝ)| * ((FractionalIdeal.absNorm (J (σ i) : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℚ) : ℝ) :
        ℝ) : ℂ) ≠ 0 := by
      have := mul_pos (mul_pos (h_le_1119 i) hD) (h_le_1119 (σ i))
      exact_mod_cast this.ne'
    have h := entire_eq_of_eq_right_half_plane (h_loc_23810 i)
      ((differentiable_id.const_cpow (Or.inl eva_108)).mul (hE (σ i))) (fun s hs => by
        dsimp only [Pi.mul_apply, id_eq]
        rw [h_lt_1309 i s hs, h_loc_16134 i s hs, h_lt_86 (σ i) s hs, hβ i]
        ring)
    exact congrFun h s
  refine ⟨fun s => ((Units.torsionOrder K : ℕ) : ℂ)⁻¹ * ∑ i, ((|(discr K : ℝ)| : ℝ) : ℂ) ^ (s / 2) *
    ((FractionalIdeal.absNorm (J i : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℚ) : ℂ) ^ s * E i s, ?_, ?_, ?_⟩
  · refine Differentiable.const_mul (Differentiable.fun_sum fun i _ => ?_) _
    exact (((differentiable_id.div_const 2).const_cpow (Or.inl h_loc_14352)).mul
      (differentiable_id.const_cpow (Or.inl (h_loc_1298 i)))).mul (hE i)
  · intro s
    simp only
    congr 1
    rw [← Equiv.sum_comp σ (fun i => ((|(discr K : ℝ)| : ℝ) : ℂ) ^ (s / 2) *
      ((FractionalIdeal.absNorm (J i : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℚ) : ℂ) ^ s * E i s)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hrel i (1 - s), sub_sub_cancel, h_loc_1480 i s]
    have hc := simplify_discriminant_power _ _ _ (h_le_1119 i) hD (h_le_1119 (σ i)) s
    rw [Complex.ofReal_ratCast, Complex.ofReal_ratCast] at hc
    calc _ = ((|(discr K : ℝ)| : ℝ) : ℂ) ^ ((1 - s) / 2) *
          ((FractionalIdeal.absNorm (J i : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℚ) : ℂ) ^ (1 - s) *
          (1 / (((FractionalIdeal.absNorm (J i : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℚ) : ℂ) *
            ((Real.sqrt |(discr K : ℝ)| : ℝ) : ℂ))) *
          ((((FractionalIdeal.absNorm (J i : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℚ) : ℝ) * |(discr K : ℝ)| *
            ((FractionalIdeal.absNorm (J (σ i) : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℚ) : ℝ) : ℝ) : ℂ) ^ s *
          E (σ i) s := by ring
      _ = _ := by rw [hc]
  · intro s hs
    simp only
    have hg : real_place_factor_3 (∅ : Finset {v : InfinitePlace K // v.IsReal}) s =
        Gammaℝ s ^ nrRealPlaces K * Gammaℂ s ^ nrComplexPlaces K := by
      simp [real_place_factor_3]
    rw [hζ s hs]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [h_lt_86 i s hs, hg]
    ring

end graded_family_bound_2

end Deduction_1
