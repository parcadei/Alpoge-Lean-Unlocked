import P.SubstitutionOfIntegralPolynomialTests_M61363

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex Matrix
open scoped ContDiff ComplexOrder

namespace w_arith.Hyperbolic_1.DifferentialIntegration.analytic_derivative_bound_condition.AnalyticDeterminants

variable {N k : ℕ}

def min_115 (B : Fin k → Space_1 N) : Space_1 (Fintype.card (Fin k → Fin N)) :=
  fun m => row_100 B ((Fintype.equivFin (Fin k → Fin N)).symm m)

private lemma minor_determinant_identity (B : Fin k → Space_1 N) : exists_bounded_radical_certificate (min_115 B) = exists_bounded_radical_certificate (row_100 B) := by
  unfold exists_bounded_radical_certificate min_115
  exact Equiv.sum_comp (Fintype.equivFin (Fin k → Fin N)).symm (fun α => ‖row_100 B α‖ ^ 2)

private lemma radical_bound_eq_zero_iff {ι : Type} [Fintype ι] (v : ι → ℂ) : exists_bounded_radical_certificate v = 0 ↔ v = 0 := by
  unfold exists_bounded_radical_certificate
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by positivity)]
  constructor
  · intro h
    funext i
    simpa using h i (Finset.mem_univ i)
  · rintro rfl i _
    simp

theorem minor_ne_zero_iff_linear_independent (hG : PrimeFamilyEstimates) (B : Fin k → Space_1 N) : min_115 B ≠ 0 ↔ LinearIndependent ℂ B := by
  obtain ⟨h1, h2, -⟩ := (hG N k).1 B
  have hk : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
  have hg : 0 ≤ sum_100 B := by
    have : 0 ≤ exists_bounded_radical_certificate (row_100 B) := Finset.sum_nonneg fun _ _ => by positivity
    rw [← h1] at this
    exact (mul_nonneg_iff_of_pos_left hk).mp this
  rw [← h2, Ne, ← radical_bound_eq_zero_iff, minor_determinant_identity, ← h1, mul_eq_zero]
  constructor
  · intro h
    rcases lt_or_eq_of_le hg with hlt | heq
    · exact hlt
    · exact absurd (Or.inr heq.symm) h
  · rintro h (h0 | h0)
    · exact hk.ne' h0
    · exact h.ne' h0

private lemma analytic_at_coefficient_det {B : ℂ → Fin k → Space_1 N} {z : ℂ} (hB : AnalyticAt ℂ B z) (α : Fin k → Fin N) :
    AnalyticAt ℂ (fun t => row_100 (B t) α) z := by
  have he : ∀ a i, AnalyticAt ℂ (fun t => B t a i) z := fun a i =>
    analyticAt_pi_iff.mp (analyticAt_pi_iff.mp hB a) i
  unfold row_100
  simp only [Matrix.det_apply', Matrix.of_apply]
  refine (Finset.univ.analyticAt_fun_sum fun σ _ => ?_)
  exact analyticAt_const.mul (Finset.univ.analyticAt_fun_prod fun i _ => he _ _)

theorem analytic_at_minor {B : ℂ → Fin k → Space_1 N} {z : ℂ} (hB : AnalyticAt ℂ B z) :
    AnalyticAt ℂ (fun t => min_115 (B t)) z :=
  analyticAt_pi_iff.mpr fun _ => analytic_at_coefficient_det hB _

theorem analytic_frame_derivative_identity (hL : matrix_analyticity_hypothesis) (hG : PrimeFamilyEstimates) {B : ℂ → Fin k → Space_1 N} {z : ℂ} (hB : AnalyticAt ℂ B z)
    (hli : LinearIndependent ℂ (B z)) :
    mem_weight_subgroup_of_block_diagonal (fun t => Real.log (sum_100 (B t))) z 1 = measurable_fiber_integral_sum (min_115 (B z)) (deriv (fun t => min_115 (B t)) z) := by
  set g := fun t => min_115 (B t) with h_arg_10410
  have hga : AnalyticAt ℂ g z := analytic_at_minor hB
  have h_ne_zero_105 : g z ≠ 0 := (minor_ne_zero_iff_linear_independent hG _).mpr hli
  have exi_115 : ∀ᶠ t in 𝓝 z, g t ≠ 0 := hga.continuousAt.eventually_ne h_ne_zero_105
  have hk : (k.factorial : ℝ) ≠ 0 := by positivity
  have heq : (fun t => Real.log (sum_100 (B t))) =ᶠ[𝓝 z]
      fun t => Real.log (exists_bounded_radical_certificate (g t)) - Real.log k.factorial := by
    filter_upwards [exi_115] with t ht
    have h1 := ((hG N k).1 (B t)).1
    have hn : exists_bounded_radical_certificate (g t) ≠ 0 := fun h => ht ((radical_bound_eq_zero_iff _).mp h)
    rw [← Real.log_div hn hk, h_arg_10410]
    dsimp only
    rw [minor_determinant_identity, ← h1]
    field_simp
  have hsub : fderiv ℝ (fun t => Real.log (exists_bounded_radical_certificate (g t)) - Real.log k.factorial) =
      fderiv ℝ (fun t => Real.log (exists_bounded_radical_certificate (g t))) := funext fun x => fderiv_sub_const _
  have h_loc_1296 : mem_weight_subgroup_of_block_diagonal (fun t => Real.log (sum_100 (B t))) z 1 = mem_weight_subgroup_of_block_diagonal (fun t => Real.log (exists_bounded_radical_certificate (g t))) z 1 := by
    unfold mem_weight_subgroup_of_block_diagonal
    rw [(heq.fderiv (𝕜 := ℝ)).fderiv_eq, hsub]
  have h_loc_16538 : ContDiff ℝ 2 (fun w : Space_1 (Fintype.card (Fin k → Fin N)) => exists_bounded_radical_certificate w) := by
    unfold exists_bounded_radical_certificate
    exact ContDiff.sum fun i _ => (contDiff_norm_sq ℝ).comp (contDiff_apply ℝ ℂ i)
  have hnz : exists_bounded_radical_certificate (g z) ≠ 0 := fun h => h_ne_zero_105 ((radical_bound_eq_zero_iff _).mp h)
  have hcd : ContDiffAt ℝ 2 (fun w : Space_1 (Fintype.card (Fin k → Fin N)) => Real.log (exists_bounded_radical_certificate w)) (g z) :=
    (Real.contDiffAt_log.mpr hnz).comp (g z) h_loc_16538.contDiffAt
  rw [h_loc_1296]
  have hchain := hL.2.1 ℂ (Space_1 (Fintype.card (Fin k → Fin N))) (fun w => Real.log (exists_bounded_radical_certificate w)) g z 1 hcd hga
  exact hchain.trans ((((hG _ 0).2 (g z) h_ne_zero_105).2 (deriv g z)).1)

private lemma derivation_det_change_of_basis {B B' : Fin k → Space_1 N} (h : ∀ a, B' a ∈ Submodule.span ℂ (Set.range B)) :
    ∃ M : Matrix (Fin k) (Fin k) ℂ, ∀ β, row_100 B' β = M.det * row_100 B β := by
  choose M hM using fun a => (Submodule.mem_span_range_iff_exists_fun ℂ).mp (h a)
  refine ⟨Matrix.of M, fun β => ?_⟩
  unfold row_100
  rw [← Matrix.det_mul]
  congr 1
  ext a b
  simp [Matrix.mul_apply, ← hM a, Finset.sum_apply]

theorem frame_change_of_eventual_span (hG : PrimeFamilyEstimates) {B B' : ℂ → Fin k → Space_1 N} {z : ℂ} (hB : AnalyticAt ℂ B z)
    (hB' : AnalyticAt ℂ B' z) (hli : LinearIndependent ℂ (B z)) (h_linIndep_29 : LinearIndependent ℂ (B' z))
    (hlo_136 : ∀ᶠ t in 𝓝 z, ∀ a, B' t a ∈ Submodule.span ℂ (Set.range (B t))) :
    measurable_fiber_integral_sum (min_115 (B z)) (deriv (fun t => min_115 (B t)) z) =
      measurable_fiber_integral_sum (min_115 (B' z)) (deriv (fun t => min_115 (B' t)) z) := by
  set g := fun t => min_115 (B t) with h_arg_10410
  set g' := fun t => min_115 (B' t) with h_arg_8295
  have hga : AnalyticAt ℂ g z := analytic_at_minor hB
  have h_ne_zero_105 : g z ≠ 0 := (minor_ne_zero_iff_linear_independent hG _).mpr hli
  have h_ne_zero_284 : g' z ≠ 0 := (minor_ne_zero_iff_linear_independent hG _).mpr h_linIndep_29
  obtain ⟨m, hm0⟩ := Function.ne_iff.mp h_ne_zero_105
  have hm : g z m ≠ 0 := by simpa using hm0
  have commute_adjoin_of_commute_pow : AnalyticAt ℂ (fun t => g t m) z := analytic_at_coefficient_det hB _
  have h_loc_22289 : AnalyticAt ℂ (fun t => g' t m) z := analytic_at_coefficient_det hB' _
  set r := fun t => g' t m / g t m with h_arg_1849
  have hra : AnalyticAt ℂ r z := h_loc_22289.div commute_adjoin_of_commute_pow hm
  have exi_115 : ∀ᶠ t in 𝓝 z, g t m ≠ 0 := commute_adjoin_of_commute_pow.continuousAt.eventually_ne hm
  have h_loc_14390 : g' =ᶠ[𝓝 z] fun t => r t • g t := by
    filter_upwards [exi_115, hlo_136] with t ht hs
    obtain ⟨M, hM⟩ := derivation_det_change_of_basis hs
    have dif_105 : M.det = r t := by
      have h0 := hM ((Fintype.equivFin _).symm m)
      rw [h_arg_1849]
      dsimp only
      rw [eq_div_iff ht]
      exact h0.symm
    funext β
    simp only [Pi.smul_apply, smul_eq_mul, h_arg_10410, h_arg_8295, min_115]
    rw [hM, dif_105]
  have hd : deriv g' z = r z • deriv g z + deriv r z • g z := by
    rw [h_loc_14390.deriv_eq]
    exact deriv_fun_smul hra.differentiableAt hga.differentiableAt
  have hz : g' z = r z • g z := h_loc_14390.eq_of_nhds
  have h_ne_zero_640 : r z ≠ 0 := by
    intro h0
    apply h_ne_zero_284
    rw [hz, h0, zero_smul]
  show measurable_fiber_integral_sum (g z) (deriv g z) = measurable_fiber_integral_sum (g' z) (deriv g' z)
  rw [hd, hz]
  exact ((((hG _ 0).2 (g z) h_ne_zero_105).2 (deriv g z)).2.2.2 (r z) (deriv r z) h_ne_zero_640).symm

end w_arith.Hyperbolic_1.DifferentialIntegration.analytic_derivative_bound_condition.AnalyticDeterminants
