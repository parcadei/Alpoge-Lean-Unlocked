import P.LaurentSeriesSmulEqMul_M45309
import P.AevalPderivPolynomialAeval_M24923

noncomputable section

namespace w_arith.PolynomialLinearAlgebra_1.ConePolynomialSystem

open MeasureTheory Set Filter Topology Metric Polynomial
open scoped LaurentSeries ENNReal ComplexOrder
open Genus_1 ArithmeticProducts
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate)
open Genus_1 ArithmeticProducts
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate)

namespace analytic_regularity_holds

theorem norm_sq_lower_bound_near {P : ℂ → Prop} (h : ∀ᶠ s in 𝓝[≠] (0 : ℂ), P s) :
    ∃ ε > (0 : ℝ), ∀ s : ℂ, s ≠ 0 → ‖s‖ < ε → P s := by
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h
  obtain ⟨ε, hε, h⟩ := h
  exact ⟨ε, hε, fun s hs hlt => h (by simpa [dist_zero_right] using hlt) hs⟩

theorem eventually_mem_meromorphic_domain {e : ℕ} {r : ℝ} (he : 0 < e) (hr : 0 < r) :
    ∀ᶠ s in 𝓝[≠] (0 : ℂ), s ∈ meromorphic_domain e r := by
  have h1 : Tendsto (fun s : ℂ => ‖s‖ ^ e) (𝓝 0) (𝓝 0) := by
    have := (show Continuous fun s : ℂ => ‖s‖ ^ e by fun_prop).tendsto (0 : ℂ)
    simpa [zero_pow he.ne'] using this
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (h1.eventually_lt_const hr)]
    with s hs hlt
  exact ⟨hs, hlt⟩

theorem order_nonpos_of_regular {X : Type} {σ : ℂ → X} {ψ : X → ℝ} {b K : ℝ}
    (hK : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ψ (σ s) ≤ K) (hb : complex_pullback_growth_condition σ ψ (-b)) : b ≤ 0 := by
  obtain ⟨c, hc⟩ := hb
  by_contra hpos
  push_neg at hpos
  have ht : Tendsto (fun s : ℂ => (2 * b) * Real.log ‖s‖) (𝓝[≠] (0 : ℂ)) atBot :=
    (Real.tendsto_log_nhdsGT_zero.comp tendsto_norm_nhdsNE_zero).const_mul_atBot (by linarith)
  obtain ⟨s, h1, h2, h3⟩ := (hc.and (hK.and (ht.eventually_lt_atBot (-c - K)))).exists
  have hl : Real.log (‖s‖ ^ 2) = 2 * Real.log ‖s‖ := by rw [Real.log_pow]; norm_num
  rw [hl] at h1
  have := (abs_le.mp h1).1
  nlinarith

theorem padic_depth_difference {g : ℕ} {C C' : FixedPairDecomposition ℂ g} (weight_difference_bound : C.card_mul_error_le = C'.card_mul_error_le) (hE : C.BlockNormalForm)
    (hle_121 : C'.BlockNormalForm) (hc : ∀ j w : ℕ, C.c j w = C'.c j w) : C = C' := by
  have hf : C.f = C'.f := by
    funext j
    ext n
    by_cases hn : n + j < 0
    · have h1 := hE j (n + j) hn
      have h2 := hle_121 j (n + j) hn
      simp only [FixedPairDecomposition.c, add_sub_cancel_right] at h1 h2
      rw [h1, h2]
    · push_neg at hn
      have h := hc j (n + j).toNat
      rw [Int.toNat_of_nonneg hn] at h
      simpa only [FixedPairDecomposition.c, add_sub_cancel_right] using h
  cases C
  cases C'
  simp only [FixedPairDecomposition.mk.injEq]
  exact ⟨weight_difference_bound, hf⟩

theorem constant_of_bounded_differentiable (exists_bihomogeneous_coordinates : EquivariantRadialContraction) {n : ℕ} {X : Type} [TopologicalSpace X] {U : BoundaryClosedFlags X n}
    (hU : U.radial_contraction_and_connected) {f : X → ℂ} (hf : U.DifferentiablePointGerm f) {M : ℝ} (hM : ∀ x ∈ U.Ω, ‖f x‖ ≤ M) :
    ∀ x ∈ U.Ω, ∀ x' ∈ U.Ω, f x = f x' := by
  classical
  set d := U.finrank_adjoin_le_card_of_galois_labels
  let g : Fin (d + 1) → X → ℂ := fun m x => if x ∈ U.Ω then f x ^ (m : ℕ) else 0
  have hg : ∀ m, g m ∈ U.derivation_coordinate_valuation (((0 : ℕ) : ℝ) • U.α) := by
    intro m
    refine ⟨?_, ?_, ?_⟩
    · intro O σ hσ
      refine ((hf O σ hσ).pow (m : ℕ)).congr fun ξ hξ => ?_
      simp [g, (hσ.2.2 ξ hξ).1]
    · intro x hx
      simp [g, hx]
    · refine ⟨max M 1 ^ (2 * d), fun x hx => ?_⟩
      simp only [g, if_pos hx, Nat.cast_zero, zero_smul, Pi.zero_apply, Real.exp_zero, mul_one]
      rw [norm_pow, ← pow_mul]
      calc ‖f x‖ ^ ((m : ℕ) * 2) ≤ max M 1 ^ ((m : ℕ) * 2) :=
            pow_le_pow_left₀ (norm_nonneg _) ((hM x hx).trans (le_max_left _ _)) _
        _ ≤ max M 1 ^ (2 * d) :=
            pow_le_pow_right₀ (le_max_right _ _) (by have := m.is_lt; omega)
  have hfin := exists_bihomogeneous_coordinates.module_condition n X U hU.1
  have h_loc_3113 : U.IsMeromorphicUnitAtCusp (((0 : ℕ) : ℝ) • U.α) := by
    rw [Nat.cast_zero, zero_smul]
    exact Submodule.zero_mem _
  obtain ⟨-, orbit_height, -⟩ := hfin.2 _ h_loc_3113
  have := orbit_height
  have hdim : Module.finrank ℂ (Submodule.span ℂ (U.derivation_coordinate_valuation (((0 : ℕ) : ℝ) • U.α))) ≤ d := by
    have := hfin.1 0
    simpa [dim] using this
  let v : Fin (d + 1) → Submodule.span ℂ (U.derivation_coordinate_valuation (((0 : ℕ) : ℝ) • U.α)) :=
    fun m => ⟨g m, Submodule.subset_span (hg m)⟩
  have hnot : ¬ LinearIndependent ℂ v := by
    intro hli
    have := hli.fintype_card_le_finrank
    simp only [Fintype.card_fin] at this
    omega
  obtain ⟨a, ha, i, hi⟩ := Fintype.not_linearIndependent_iff.mp hnot
  have com_102 : ∀ x ∈ U.Ω, ∑ m, a m * f x ^ (m : ℕ) = 0 := by
    intro x hx
    have := congrArg (fun w : Submodule.span ℂ (U.derivation_coordinate_valuation (((0 : ℕ) : ℝ) • U.α)) =>
      (w : X → ℂ) x) ha
    simpa [v, g, hx, Finset.sum_apply] using this
  set P : ℂ[X] := ∑ m : Fin (d + 1), Polynomial.monomial (m : ℕ) (a m) with h_loc_20177
  have hP : P ≠ 0 := by
    intro h
    apply hi
    have := congrArg (fun q : ℂ[X] => q.coeff (i : ℕ)) h
    simpa [h_loc_20177, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Fin.val_inj] using this
  have scaled_root_bound : ∀ x ∈ U.Ω, f x ∈ {z : ℂ | P.IsRoot z} := by
    intro x hx
    simpa [h_loc_20177, Polynomial.eval_finsetSum, Polynomial.eval_monomial] using com_102 x hx
  intro x hx x' hx'
  exact hU.2.isPreconnected.constant_of_mapsTo (Polynomial.finite_setOfPred_isRoot hP).isDiscrete
    ((exists_bihomogeneous_coordinates.analytic_family_specialization_1 n X U hU.1).2.2.2.2.2.1 f hf) (fun y hy => scaled_root_bound y hy) hx hx'

theorem bounded_punctured_extension {X : Type} [TopologicalSpace X] {U : BoundaryClosedFlags X 1} {k : ℕ}
    {β : Fin k → Option ℂ} {e : Fin k → ℕ} {σ : Fin k → ℂ → X} {r : ℝ}
    (hE : U.boundary_chart_condition β e σ r) {f : X → ℂ} (hf : U.is_differentiable_function f)
    (hb : ∀ i, ∃ M, ∀ᶠ s in 𝓝[≠] (0 : ℂ), ‖f (σ i s)‖ ≤ M) :
    ∃ M, ∀ x ∈ U.Ω, ‖f x‖ ≤ M := by
  obtain ⟨hr, hroots, h_loc_5964, huniq⟩ := hE
  choose M hM using hb
  choose ε hε h_le_2164 using fun i => norm_sq_lower_bound_near (hM i)
  set S : Finset ℝ := insert r (Finset.univ.image fun i => ε i ^ e i) with hS
  have h_loc_22759 : S.Nonempty := Finset.insert_nonempty _ _
  set t := S.min' h_loc_22759 with ht
  have htS : t ∈ S := Finset.min'_mem _ _
  have h_lt_269 : 0 < t := by
    rw [hS, Finset.mem_insert, Finset.mem_image] at htS
    rcases htS with h | ⟨i, -, h⟩
    · rw [h]; exact hr
    · rw [← h]; exact pow_pos (hε i) _
  have trace_bound_of_entry_bounds : t ≤ r := Finset.min'_le _ _ (Finset.mem_insert_self _ _)
  have h_loc_7013 : ∀ i, t ≤ ε i ^ e i := fun i =>
    Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  have h_loc_19040 : ∀ x ∈ U.Ω, (t⁻¹ < ‖U.p x 0‖ ∨ ∃ b, MvPolynomial.eval (fun _ => b) U.Δ = 0 ∧
      ‖U.p x 0 - b‖ < t) → ‖f x‖ ≤ ∑ i, |M i| := by
    intro x hx hA
    have hA' : r⁻¹ < ‖U.p x 0‖ ∨ ∃ b, MvPolynomial.eval (fun _ => b) U.Δ = 0 ∧
        ‖U.p x 0 - b‖ < r := by
      rcases hA with h | ⟨b, analytic_polynomial_condition_of_special_linear, hb⟩
      · exact Or.inl (lt_of_le_of_lt (inv_anti₀ h_lt_269 trace_bound_of_entry_bounds) h)
      · exact Or.inr ⟨b, analytic_polynomial_condition_of_special_linear, lt_of_lt_of_le hb trace_bound_of_entry_bounds⟩
    obtain ⟨⟨i, s⟩, ⟨h_loc_15195, hsx⟩, -⟩ := huniq x hx hA'
    obtain ⟨five_dimensional_bracket, hβ, -, hσ⟩ := h_loc_5964 i
    have hpx : U.p x 0 = meromorphic_factor (β i) (e i) s := by rw [← hsx]; exact (hσ s h_loc_15195).2
    have hs0 : s ≠ 0 := h_loc_15195.1
    have hsr : ‖s‖ ^ e i < r := h_loc_15195.2
    have h_lt_710 : 0 < ‖s‖ ^ e i := pow_pos (norm_pos_iff.mpr hs0) _
    have hst : ‖s‖ ^ e i < t := by
      rcases h_loc_12144 : β i with _ | exi_122
      · rw [h_loc_12144] at hpx
        simp only [meromorphic_factor, Option.elim] at hpx
        have hn : ‖U.p x 0‖ = (‖s‖ ^ e i)⁻¹ := by rw [hpx, norm_inv, norm_pow]
        rcases hA with h | ⟨b, analytic_polynomial_condition_of_special_linear, hb⟩
        · rw [hn] at h
          exact (inv_lt_inv₀ h_lt_269 h_lt_710).mp h
        · exfalso
          have h1 := (hroots b analytic_polynomial_condition_of_special_linear).1
          have h2 := norm_sub_norm_le (U.p x 0) b
          have h3 : r⁻¹ < ‖U.p x 0‖ := by rw [hn]; exact (inv_lt_inv₀ hr h_lt_710).mpr hsr
          linarith
      · rw [h_loc_12144] at hpx
        simp only [meromorphic_factor, Option.elim] at hpx
        have h_loc_18123 := hβ exi_122 h_loc_12144
        have hn : ‖U.p x 0 - exi_122‖ = ‖s‖ ^ e i := by rw [hpx, add_sub_cancel_left, norm_pow]
        rcases hA with h | ⟨b, analytic_polynomial_condition_of_special_linear, hb⟩
        · exfalso
          have h1 := (hroots exi_122 h_loc_18123).1
          have h2 := norm_sub_norm_le (U.p x 0) exi_122
          have h3 : r⁻¹ ≤ t⁻¹ := inv_anti₀ h_lt_269 trace_bound_of_entry_bounds
          linarith
        · by_cases h_ne_zero_1195 : b = exi_122
          · rw [← hn, ← h_ne_zero_1195]; exact hb
          · exfalso
            have h1 := (hroots exi_122 h_loc_18123).2 b analytic_polynomial_condition_of_special_linear h_ne_zero_1195
            have h2 := norm_sub_le_norm_sub_add_norm_sub b (U.p x 0) exi_122
            rw [norm_sub_rev b (U.p x 0)] at h2
            linarith
    have h_lt_263 : ‖s‖ < ε i :=
      (pow_lt_pow_iff_left₀ (norm_nonneg _) (hε i).le five_dimensional_bracket.ne').mp (lt_of_lt_of_le hst (h_loc_7013 i))
    have := h_le_2164 i s hs0 h_lt_263
    rw [hsx] at this
    exact this.trans ((le_abs_self _).trans
      (Finset.single_le_sum (fun j _ => abs_nonneg (M j)) (Finset.mem_univ i)))
  obtain ⟨-, a, FilteredCoefficientConditions, mem_of_coeff_mem⟩ := hf
  let F : ℂ → ℝ := fun z => ‖MvPolynomial.eval (fun _ : Fin 1 => z) U.Δ‖
  have hFc : Continuous F :=
    ((MvPolynomial.continuous_eval U.Δ).comp (continuous_pi fun _ => continuous_id)).norm
  let K' : Set ℂ := closedBall 0 t⁻¹ ∩
    ⋂ b ∈ {b : ℂ | MvPolynomial.eval (fun _ : Fin 1 => b) U.Δ = 0}, {z : ℂ | t ≤ ‖z - b‖}
  have hKc : IsCompact K' := (isCompact_closedBall _ _).inter_right
    (isClosed_biInter fun b _ =>
      isClosed_le continuous_const (continuous_id.sub continuous_const).norm)
  obtain ⟨δ, hδ, h_loc_19991⟩ : ∃ δ > (0 : ℝ), ∀ z ∈ K', δ ≤ F z := by
    rcases K'.eq_empty_or_nonempty with h | h
    · refine ⟨1, one_pos, fun z hz => ?_⟩
      rw [h] at hz
      simp at hz
    · obtain ⟨z0, h_loc_8439, stable_subspace_of_commuting_span⟩ := hKc.exists_isMinOn h hFc.continuousOn
      refine ⟨F z0, norm_pos_iff.mpr fun h0 => ?_, fun z hz => isMinOn_iff.mp stable_subspace_of_commuting_span z hz⟩
      have := (mem_iInter₂.mp h_loc_8439.2) z0 h0
      simp only [Set.mem_setOf_eq, sub_self, norm_zero] at this
      linarith
  refine ⟨max (∑ i, |M i|) (|FilteredCoefficientConditions| * (1 + t⁻¹ ^ 2) ^ (a * (U.Δ.totalDegree + 1)) / δ ^ a),
    fun x hx => ?_⟩
  by_cases hA : t⁻¹ < ‖U.p x 0‖ ∨ ∃ b, MvPolynomial.eval (fun _ => b) U.Δ = 0 ∧
      ‖U.p x 0 - b‖ < t
  · exact (h_loc_19040 x hx hA).trans (le_max_left _ _)
  · push_neg at hA
    obtain ⟨h1, h2⟩ := hA
    have hpx : U.p x = fun _ => U.p x 0 := funext fun i => by rw [Subsingleton.elim i 0]
    have hmem : U.p x 0 ∈ K' :=
      ⟨mem_closedBall_zero_iff.mpr h1, mem_iInter₂.mpr fun b hb => h2 b hb⟩
    have h_loc_5722 : δ ≤ ‖MvPolynomial.eval (U.p x) U.Δ‖ := by rw [hpx]; exact h_loc_19991 _ hmem
    have h_loc_18290 : 0 ≤ exists_bounded_radical_certificate (U.p x) := Finset.sum_nonneg fun i _ => by positivity
    have h_loc_16538 : exists_bounded_radical_certificate (U.p x) ≤ t⁻¹ ^ 2 := by
      simp only [exists_bounded_radical_certificate, Fin.sum_univ_one]
      exact pow_le_pow_left₀ (norm_nonneg _) h1 2
    refine le_trans ?_ (le_max_right _ _)
    rw [le_div_iff₀ (pow_pos hδ a)]
    calc ‖f x‖ * δ ^ a ≤ ‖f x‖ * ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ a :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ.le h_loc_5722 a) (norm_nonneg _)
      _ = ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ a * ‖f x‖ := mul_comm _ _
      _ ≤ FilteredCoefficientConditions * (1 + exists_bounded_radical_certificate (U.p x)) ^ (a * (U.Δ.totalDegree + 1)) := mem_of_coeff_mem x hx
      _ ≤ |FilteredCoefficientConditions| * (1 + exists_bounded_radical_certificate (U.p x)) ^ (a * (U.Δ.totalDegree + 1)) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg (by linarith) _)
      _ ≤ |FilteredCoefficientConditions| * (1 + t⁻¹ ^ 2) ^ (a * (U.Δ.totalDegree + 1)) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) _)
            (abs_nonneg _)

end analytic_regularity_holds

theorem analytic_regularity_holds : finite_integral_of_contraction_and_growth := by
  unfold finite_integral_of_contraction_and_growth finite_integral_condition
  intro exists_bihomogeneous_coordinates exists_large_parameter_threshold g X _ U C G ψ hV hN h_loc_16413 x hx x' hx'
  obtain ⟨k, β, e, σ, r, hE⟩ := exists_bihomogeneous_coordinates.level_seven_fiber_relations X U hV.1
  obtain ⟨b, v, hsum, hi⟩ := exists_large_parameter_threshold g X U C G ψ k β e σ r hV.1 hE hN
  obtain ⟨K, hK⟩ := h_loc_16413
  have hb : ∀ i, b i ≤ 0 := by
    intro i
    refine analytic_regularity_holds.order_nonpos_of_regular (K := K) ?_ (hi i).2.1
    obtain ⟨five_dimensional_bracket, -, -, hσ⟩ := hE.2.2.1 i
    filter_upwards [analytic_regularity_holds.eventually_mem_meromorphic_domain five_dimensional_bracket hE.1] with s hs
    simpa using hK _ (hσ s hs).1
  have wed_100 : ∀ i, v i = 0 := by
    have h1 : ∑ i, v i ≤ 0 := hsum.trans (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _)
      (Finset.sum_nonpos fun i _ => hb i))
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => (hi i).1)).mp
      (le_antisymm h1 (Finset.sum_nonneg fun i _ => (hi i).1))
    exact fun i => h2 i (Finset.mem_univ i)
  have hconst : ∀ j w : ℕ, (C x).c j w = (C x').c j w := by
    intro j w
    have noe_100 : ∀ i, ∃ M, ∀ᶠ s in 𝓝[≠] (0 : ℂ), ‖(C (σ i s)).c j w‖ ≤ M := by
      intro i
      obtain ⟨M, hM⟩ := (hi i).2.2 j w
      refine ⟨M, ?_⟩
      filter_upwards [hM, self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) one_pos)] with s hs hs0 hs1
      rw [wed_100 i, add_zero] at hs
      have h1 : 1 ≤ ‖s‖ ^ ((w : ℝ) * b i) :=
        Real.one_le_rpow_of_pos_of_le_one_of_nonpos (norm_pos_iff.mpr hs0)
          (mem_ball_zero_iff.mp hs1).le
          (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (hb i))
      exact (le_mul_of_one_le_right (norm_nonneg _) h1).trans hs
    obtain ⟨M, hM⟩ := analytic_regularity_holds.bounded_punctured_extension hE (hN.germ_control_of_bounded_norm j w) noe_100
    exact analytic_regularity_holds.constant_of_bounded_differentiable exists_bihomogeneous_coordinates hV (hN.germ_control_of_bounded_norm j w).1 hM x hx x' hx'
  exact analytic_regularity_holds.padic_depth_difference ((hN.fibre x).2.2.2.1.trans (hN.fibre x').2.2.2.1.symm)
    (hN.fibre x).2.1 (hN.fibre x').2.1 hconst

end w_arith.PolynomialLinearAlgebra_1.ConePolynomialSystem
