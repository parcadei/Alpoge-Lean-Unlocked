import P.ModelLiftingPrinciples_M25476

noncomputable section

namespace w_arith.uniform_bombieri_lang

open w_arith.ValuedFieldExtensions_1

namespace mv_polynomial_specialization

open MvPolynomial w_arith.V.SchemeSetting_1

def exists_homogeneous_substitution {n : ℕ} (e : ℕ) (g : MvPolynomial (Fin (n + 1)) ℂ) :
    MvPolynomial (Fin (n + 1)) ℂ :=
  ∑ i ∈ Finset.range (e + 1), X 0 ^ (e - i) * homogeneousComponent i g

theorem homogeneous_substitution_is_homogeneous {n : ℕ} (e : ℕ) (g : MvPolynomial (Fin (n + 1)) ℂ) :
    (exists_homogeneous_substitution e g).IsHomogeneous e := by
  apply IsHomogeneous.sum
  intro i hi
  have hi' : i ≤ e := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have := (isHomogeneous_X_pow (R := ℂ) (0 : Fin (n + 1)) (e - i)).mul
    (homogeneousComponent_isHomogeneous i g)
  rwa [Nat.sub_add_cancel hi'] at this

theorem sum_homogeneous_components_eq_self {n e : ℕ} (g : MvPolynomial (Fin (n + 1)) ℂ) (he : g.totalDegree ≤ e) :
    ∑ i ∈ Finset.range (e + 1), homogeneousComponent i g = g := by
  conv_rhs => rw [← sum_homogeneousComponent g]
  symm
  apply Finset.sum_subset
  · intro i hi
    simp only [Finset.mem_range] at *
    omega
  · intro i _ hi
    apply homogeneousComponent_eq_zero
    simp only [Finset.mem_range] at hi
    omega

theorem aeval_homogeneous_substitution_1 {n : ℕ} {A : Type} [CommRing A] [Algebra ℂ A] (y : Fin (n + 1) → A)
    (hy : y 0 = 1) {e : ℕ} (g : MvPolynomial (Fin (n + 1)) ℂ) (he : g.totalDegree ≤ e) :
    aeval y (exists_homogeneous_substitution e g) = aeval y g := by
  conv_rhs => rw [← sum_homogeneous_components_eq_self g he]
  simp [exists_homogeneous_substitution, map_sum, hy]

theorem cone_condition_of_prime_windows {K : Type} [Field K] [Algebra ℂ K] (X : ProjectiveImageCriterion ℂ K)
    (h : MvPolynomial (Fin (X.M + 1)) ℂ) (hh : aeval X.x h ≠ 0) :
    ∃ y, point_character_compatible X y ∧ y 0 = 1 ∧ aeval y h ≠ 0 := by
  classical
  set P : Ideal (MvPolynomial (Fin (X.M + 1)) ℂ) := RingHom.ker (aeval (R := ℂ) X.x)
  have : P.IsPrime := RingHom.ker_isPrime _
  have hP : h ∉ vanishingIdeal ℂ (zeroLocus ℂ P) := by
    rw [IsPrime.vanishingIdeal_zeroLocus (K := ℂ) P]
    exact fun hm => hh (RingHom.mem_ker.mp hm)
  simp only [mem_vanishingIdeal_iff, not_forall] at hP
  obtain ⟨y, hy, hyh⟩ := hP
  have h0 : y 0 = 1 := by
    have hm : (MvPolynomial.X 0 - 1 : MvPolynomial (Fin (X.M + 1)) ℂ) ∈ P := by
      rw [RingHom.mem_ker]
      simp [w_arith.V.SchemeSetting_1.ProjectiveImageCriterion.x_zero]
    have := hy _ hm
    simp only [map_sub, aeval_X, map_one] at this
    exact sub_eq_zero.mp this
  refine ⟨y, ⟨fun hz => ?_, fun G e _ hG => hy G (RingHom.mem_ker.mpr hG)⟩, h0, hyh⟩
  have := congrFun hz 0
  simp [h0] at this

end mv_polynomial_specialization

theorem mv_polynomial_specialization : valuation_subring_hypothesis := by
  intro K _ _ X
  classical
  refine ⟨fun G e _ szp_100 => ?_, fun T => ?_⟩
  · by_contra eva_108
    obtain ⟨y, hy, -, h_loc_7876⟩ := w_arith.uniform_bombieri_lang.mv_polynomial_specialization.cone_condition_of_prime_windows X G eva_108
    exact h_loc_7876 (szp_100 y hy)
  · have rep : ∀ r : K, ∃ g h : MvPolynomial (Fin (X.M + 1)) ℂ,
        MvPolynomial.aeval X.x h ≠ 0 ∧
          r = MvPolynomial.aeval X.x g / MvPolynomial.aeval X.x h := by
      intro r
      obtain ⟨a, s, ha, hs, hs0, rfl⟩ := exists_factor_of_residue_zero X 0 r
      have hx : (fun i => X.x i / X.x 0) = X.x := by
        funext i
        rw [X.x_zero, div_one]
      rw [w_arith.V.SchemeSetting_1.ProjectiveImageCriterion.exists_chart_for_parameter_fiber, hx, Algebra.adjoin_range_eq_range_aeval] at ha hs
      obtain ⟨g, rfl⟩ := (AlgHom.mem_range _).mp ha
      obtain ⟨h, rfl⟩ := (AlgHom.mem_range _).mp hs
      exact ⟨g, h, hs0, rfl⟩
    choose g h hh hr using rep
    have height_bound_prod : MvPolynomial.aeval X.x (∏ r ∈ T, h r) ≠ 0 := by
      rw [map_prod]
      exact Finset.prod_ne_zero_iff.mpr fun r _ => hh r
    obtain ⟨y, hy, hy0, hyh⟩ := w_arith.uniform_bombieri_lang.mv_polynomial_specialization.cone_condition_of_prime_windows X _ height_bound_prod
    rw [map_prod] at hyh
    refine ⟨y, hy, fun r h_mem_771 => ?_⟩
    have hyr : MvPolynomial.aeval y (h r) ≠ 0 := Finset.prod_ne_zero_iff.mp hyh r h_mem_771
    set e := max (g r).totalDegree (h r).totalDegree
    have hg : (g r).totalDegree ≤ e := le_max_left _ _
    have hh' : (h r).totalDegree ≤ e := le_max_right _ _
    refine ⟨_, w_arith.uniform_bombieri_lang.mv_polynomial_specialization.exists_homogeneous_substitution e (g r),
      w_arith.uniform_bombieri_lang.mv_polynomial_specialization.exists_homogeneous_substitution e (h r), e,
      w_arith.uniform_bombieri_lang.mv_polynomial_specialization.homogeneous_substitution_is_homogeneous e _,
      w_arith.uniform_bombieri_lang.mv_polynomial_specialization.homogeneous_substitution_is_homogeneous e _, ?_, ?_, rfl⟩
    · rwa [w_arith.uniform_bombieri_lang.mv_polynomial_specialization.aeval_homogeneous_substitution_1 y hy0 _ hh']
    · rw [w_arith.uniform_bombieri_lang.mv_polynomial_specialization.aeval_homogeneous_substitution_1 X.x X.x_zero _ hg,
        w_arith.uniform_bombieri_lang.mv_polynomial_specialization.aeval_homogeneous_substitution_1 X.x X.x_zero _ hh']
      exact hr r

end w_arith.uniform_bombieri_lang
