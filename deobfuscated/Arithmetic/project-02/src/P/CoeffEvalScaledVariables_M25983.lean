import P.DirectionalValuationData_M17190

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w_arith.PolynomialLinearAlgebra_1.valued_extension_condition_1
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate)

open MvPolynomial in
private theorem eval_scale_variables {ι : Type} (c z : ι → ℂ) (F : MvPolynomial ι ℂ) :
    eval z (aeval (fun i => C (c i) * X i) F) = eval (fun i => c i * z i) F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp only [aeval_C, algebraMap_eq, eval_C]
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, hp, aeval_X, eval_C, eval_X]

open MvPolynomial in
private theorem coeff_eval_scaled_variables_1 {ι : Type} [Fintype ι] (c : ι → ℂ) (F : MvPolynomial ι ℂ) (e : ι →₀ ℕ) :
    (aeval (fun i => C (c i) * X i) F).coeff e = (∏ i, c i ^ e i) * F.coeff e := by
  classical
  have h_monic_17 : ∀ (d : ι →₀ ℕ) (a : ℂ),
      aeval (fun i => C (c i) * X i) (monomial d a) = monomial d ((∏ i, c i ^ d i) * a) := by
    intro d a
    rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _), monomial_eq,
      Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
    simp only [mul_pow, Finset.prod_mul_distrib, ← map_pow, ← map_prod, algebraMap_eq, map_mul]
    ring
  conv_lhs => rw [F.as_sum]
  rw [map_sum, coeff_sum]
  simp only [h_monic_17, coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, mul_zero]

open MvPolynomial in
private theorem exists_relation_on_coordinate_powers {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ} (hm : 0 < m)
    {Q : MvPolynomial ι ℂ} (hQ : Q ≠ 0) : ∃ R : MvPolynomial ι ℂ, R ≠ 0 ∧
      ∀ z : ι → ℂ, MvPolynomial.eval z Q = 0 → MvPolynomial.eval (fun i => z i ^ m) R = 0 := by
  classical
  have : NeZero m := ⟨hm.ne'⟩
  let : Fintype (rootsOfUnity m ℂ) := Fintype.ofFinite _
  have hω : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / m)) m := Complex.isPrimitiveRoot_exp m hm.ne'
  set ω := Complex.exp (2 * Real.pi * Complex.I / m)
  let c : (ι → rootsOfUnity m ℂ) → ι → ℂ := fun g i => ((g i : ℂˣ) : ℂ)
  have hc : ∀ g h i, c (g * h) i = c g i * c h i := fun g h i => by simp [c]
  set P : MvPolynomial ι ℂ := ∏ g : ι → rootsOfUnity m ℂ, aeval (fun i => C (c g i) * X i) Q with h_loc_20177
  have h_loc_20946 : ∀ z, eval z P = ∏ g : ι → rootsOfUnity m ℂ, eval (fun i => c g i * z i) Q := by
    intro z
    simp only [h_loc_20177, map_prod, eval_scale_variables]
  have hP : P ≠ 0 := by
    rw [h_loc_20177, Finset.prod_ne_zero_iff]
    intro g _ hg
    apply hQ
    refine MvPolynomial.funext fun w => ?_
    have h0 := congrArg (eval fun i => (c g i)⁻¹ * w i) hg
    rw [eval_scale_variables, map_zero] at h0
    have eva_108 : ∀ i, c g i ≠ 0 := fun i => Units.ne_zero _
    simpa [mul_inv_cancel_left₀ (eva_108 _)] using h0
  have hinv : ∀ h z, eval (fun i => c h i * z i) P = eval z P := by
    intro h z
    rw [h_loc_20946, h_loc_20946]
    exact Fintype.prod_equiv (Equiv.mulRight h) _ _ fun g => by simp only [Equiv.coe_mulRight, hc, mul_assoc]
  have hdvd : ∀ e, P.coeff e ≠ 0 → ∀ i, m ∣ e i := by
    intro e he i
    have hSP : aeval (fun j => C (c (Pi.mulSingle i hω.toRootsOfUnity) j) * X j) P = P :=
      MvPolynomial.funext fun z => by rw [eval_scale_variables]; exact hinv _ z
    have h1 := congrArg (fun p : MvPolynomial ι ℂ => p.coeff e) hSP
    rw [coeff_eval_scaled_variables_1] at h1
    have height_bound_prod : ∏ j, c (Pi.mulSingle i hω.toRootsOfUnity) j ^ e j = ω ^ e i := by
      rw [Finset.prod_eq_single i]
      · simp [c]
      · intro j _ hj
        simp [c, Pi.mulSingle_eq_of_ne hj]
      · simp
    rw [height_bound_prod] at h1
    have h_loc_17721 : ω ^ e i = 1 := mul_right_cancel₀ he (h1.trans (one_mul _).symm)
    exact (hω.pow_eq_one_iff_dvd _).mp h_loc_17721
  let mat_110 : (ι →₀ ℕ) → (ι →₀ ℕ) := fun e => Finsupp.mapRange (fun k => k / m) (Nat.zero_div m) e
  have h_loc_24017 : ∀ z, eval (fun i => z i ^ m) (∑ e ∈ P.support, monomial (mat_110 e) (P.coeff e)) = eval z P := by
    intro z
    conv_rhs => rw [P.as_sum]
    simp only [map_sum, eval_monomial]
    refine Finset.sum_congr rfl fun e he => ?_
    congr 1
    rw [Finsupp.prod_fintype _ _ (fun i => pow_zero _), Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← pow_mul]
    congr 1
    simpa [mat_110] using Nat.mul_div_cancel' (hdvd e (mem_support_iff.mp he) i)
  refine ⟨∑ e ∈ P.support, monomial (mat_110 e) (P.coeff e), fun hR => hP (MvPolynomial.funext fun z => ?_),
    fun z hz => ?_⟩
  · rw [← h_loc_24017, hR, map_zero, map_zero]
  · rw [h_loc_24017, h_loc_20946]
    exact Finset.prod_eq_zero (Finset.mem_univ 1) (by simpa [c] using hz)

private theorem indep_of_indep_pow {X ι : Type} [Fintype ι] [DecidableEq ι] {n m : ℕ} (hm : 0 < m) (U : BoundaryClosedFlags X n)
    (f g : ι → X → ℂ) (hfg : ∀ i, ∀ x ∈ U.Ω, f i x ^ m = g i x) (hg : U.Indep g 1) : U.Indep f 1 := by
  intro Q hQ
  obtain ⟨R, hR, matrix_submodule_condition_23⟩ := exists_relation_on_coordinate_powers hm hQ
  obtain ⟨x, hx, -, h_loc_15028⟩ := hg R hR
  refine ⟨x, hx, one_ne_zero, fun hQx => h_loc_15028 ?_⟩
  have h' : (fun i => (f i x / (1 : X → ℂ) x) ^ m) = fun i => g i x / (1 : X → ℂ) x := by
    funext i
    simp [hfg i x hx]
  rw [← h']
  exact matrix_submodule_condition_23 _ hQx

private theorem sum_pow_le_card_pow_mul_sum {κ : Type} [Fintype κ] {m : ℕ} (hm : 0 < m) (t : κ → ℝ)
    (ht : ∀ i, 0 ≤ t i) : (∑ i, t i) ^ m ≤ (Fintype.card κ : ℝ) ^ (m - 1) * ∑ i, t i ^ m := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  simpa using pow_sum_le_card_mul_sum_pow (s := Finset.univ) (fun i _ => ht i) k

theorem differentiable_continuity_criterion_1 : differential_compatibility_condition := by
  intro exists_bihomogeneous_coordinates differential_continuity_4 differential_continuity_12 differential_continuity_3 star n d μ m E X _ U y b L hE hU hy h_loc_10636 hL hμ hm hroots η hη
  obtain ⟨exists_mvpolynomial_of_bivariate, -, h_loc_24305, -⟩ := exists_bihomogeneous_coordinates.germ_control_of_bounded_norm _ _ U hU.1
  have scaled_root_bound : ∀ j, ∃ r : X → ℂ, U.is_differentiable_function r ∧ ∀ x ∈ U.Ω, r x ^ m = y x j := by
    intro j
    by_cases hj : j = 0
    · subst hj
      refine ⟨0, h_loc_24305 _ _ (exists_mvpolynomial_of_bivariate 0) fun x _ => by simp, fun x _ => ?_⟩
      simp [(hy.2.1 x).2.1, hm.ne']
    · obtain ⟨r, hr, hrx⟩ := hroots j 0 hj
      exact ⟨r, hr, fun x hx => by rw [hrx x hx, (hy.2.1 x).2.1, sub_zero]⟩
  choose r h_arg_13757 h_loc_10152 using scaled_root_bound
  let W : Option (Fin (d + 2)) → X → ℂ := fun o => o.elim 1 r
  have h_loc_5916 : ∀ o, U.is_differentiable_function (W o) := by
    rintro (_ | j)
    · exact h_loc_24305 _ _ (exists_mvpolynomial_of_bivariate 1) fun x _ => by simp [W]
    · exact h_arg_13757 j
  have h_loc_20369 : U.Indep (W ∘ fun i => some (b i)) (W none) :=
    indep_of_indep_pow hm U (fun i => r (b i)) (fun i x => y x (b i)) (fun i x hx => h_loc_10152 (b i) x hx) h_loc_10636
  obtain ⟨V, J, h, C, hV, h_loc_3725, h_loc_5717⟩ :=
    exists_bihomogeneous_coordinates.homogeneous_ideal_dependence (n + 1) X U (Option (Fin (d + 2))) W none (fun i => some (b i)) hU h_loc_5916 h_loc_20369
  obtain ⟨h_loc_14454, h_arg_12103, -, h_arg_1414⟩ := exists_bihomogeneous_coordinates.change (n + 1) X U V J hU hV
  obtain ⟨hψ, -, -, h_arg_748, hcover, -⟩ := differential_continuity_3 (n + 1) d X U y hU.1 hy
  obtain ⟨B, B', hB, hB', h_arg_6826⟩ := hL
  have hLU : U.IsMeromorphicUnitAtCusp L := h_arg_6826 ▸ Submodule.sub_mem _ (Submodule.subset_span hB) (Submodule.subset_span hB')
  have h_loc_21044 : V.IsMeromorphicUnitAtCusp L := h_arg_6826 ▸ Submodule.sub_mem _ (Submodule.subset_span (h_arg_12103 B hB))
    (Submodule.subset_span (h_arg_12103 B' hB'))
  have h_loc_11794 : U.IsMeromorphicUnitAtCusp (exists_bounded_degree_map y) := Submodule.subset_span hψ
  have h_mem_661 : V.IsMeromorphicUnitAtCusp (exists_bounded_degree_map y) := Submodule.subset_span (h_arg_12103 _ hψ)
  have h_loc_13645 : V.IsMeromorphicUnitAtCusp V.α := Submodule.subset_span (exists_bihomogeneous_coordinates.germ_control_of_bounded_norm _ _ V h_loc_14454.1).2.2.2.2.2.2.1
  have h_loc_11811 : V.EffectiveForm_1 (exists_bounded_degree_map y - (m : ℝ) • V.α) := by
    obtain ⟨x₀, hx₀⟩ := hV.2.1
    obtain ⟨h₀, -, h_subset_104, -⟩ := hV.2.2.1
    have h_loc_23680 : V.DifferentiablePointGerm h := (hV.2.2.2.1 h h_loc_3725).1
    have hsub : V.Ω ⊆ U.Ω := fun x hx => by rw [h_subset_104] at hx; exact hx.1
    refine ⟨1, one_pos, V.Ω.indicator fun x => h x ^ m, ⟨fun O σ hσ => ?_, fun x hx => indicator_of_notMem hx _,
      2 * |C| ^ m * (Fintype.card (Option (Fin (d + 2))) : ℝ) ^ (m - 1), fun x hx => ?_⟩, fun h0 => ?_⟩
    · refine ((h_loc_23680 O σ hσ).pow m).congr fun ξ hξ => ?_
      simp [indicator_of_mem (hσ.2.2 ξ hξ).1]
    · obtain ⟨-, -, hei_109⟩ := h_loc_5717 x hx
      have hxU := hsub hx
      have h_loc_10296 : sq_le_sum_norm_pow_sq W x = ∑ o, ‖W o x‖ ^ 2 := rfl
      have h_le_7572 : 0 ≤ exists_bounded_radical_certificate (V.p x) := Finset.sum_nonneg fun _ _ => by positivity
      set D := 1 + exists_bounded_radical_certificate (V.p x) with hD
      have hD0 : 0 < D := by linarith
      set N := exists_bounded_radical_certificate (y x) with hN
      have h_loc_3203 : N = ∑ j, ‖y x j‖ ^ 2 := rfl
      have hN1 : 1 ≤ N := by
        have := Finset.single_le_sum (f := fun j => ‖y x j‖ ^ 2) (fun j _ => by positivity) (Finset.mem_univ 1)
        simpa [← h_loc_3203, (hy.2.1 x).2.2] using this
      have hS0 : 0 ≤ sq_le_sum_norm_pow_sq W x := by rw [h_loc_10296]; exact Finset.sum_nonneg fun _ _ => by positivity
      have h_loc_22687 : sq_le_sum_norm_pow_sq W x ^ m ≤ (Fintype.card (Option (Fin (d + 2))) : ℝ) ^ (m - 1) * (2 * N) := by
        rw [h_loc_10296]
        refine (sum_pow_le_card_pow_mul_sum hm (fun o => ‖W o x‖ ^ 2) fun _ => by positivity).trans
          (mul_le_mul_of_nonneg_left ?_ (by positivity))
        rw [Fintype.sum_option]
        have hr : ∑ j, (‖W (some j) x‖ ^ 2) ^ m = N := by
          rw [h_loc_3203]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← pow_mul, mul_comm, pow_mul, ← norm_pow]
          exact congrArg (fun z : ℂ => ‖z‖ ^ 2) (h_loc_10152 j x hxU)
        have polynomial_condition_6 : (‖W none x‖ ^ 2) ^ m = 1 := by simp [W]
        rw [hr, polynomial_condition_6]
        linarith
      have parabolic_lie_automorphism_exp_of_nilpotent_ad : Real.exp (exists_bounded_degree_map y x - (m : ℝ) * V.α x) = N / D ^ m := by
        simp only [exists_bounded_degree_map, BoundaryClosedFlags.α]
        rw [Real.exp_sub, Real.exp_nat_mul, Real.exp_log (by linarith), Real.exp_log hD0]
      simp only [Nat.cast_one, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, one_mul]
      rw [parabolic_lie_automorphism_exp_of_nilpotent_ad, indicator_of_mem hx, norm_pow, ← pow_mul, mul_comm m 2, pow_mul, ← mul_div_assoc,
        le_div_iff₀ (pow_pos hD0 m)]
      calc (‖h x‖ ^ 2) ^ m * D ^ m = (‖h x‖ ^ 2 * D) ^ m := (mul_pow _ _ _).symm
        _ ≤ (|C| * sq_le_sum_norm_pow_sq W x) ^ m :=
          pow_le_pow_left₀ (by positivity) (hei_109.trans (mul_le_mul_of_nonneg_right (le_abs_self C) hS0)) m
        _ = |C| ^ m * sq_le_sum_norm_pow_sq W x ^ m := mul_pow _ _ _
        _ ≤ |C| ^ m * ((Fintype.card (Option (Fin (d + 2))) : ℝ) ^ (m - 1) * (2 * N)) :=
          mul_le_mul_of_nonneg_left h_loc_22687 (by positivity)
        _ = 2 * |C| ^ m * (Fintype.card (Option (Fin (d + 2))) : ℝ) ^ (m - 1) * N := by ring
    · have := congrFun h0 x₀
      simp [indicator_of_mem hx₀, (h_loc_5717 x₀ hx₀).1] at this
  have h_loc_8752 : V.IsMeromorphicUnitAtCusp (L - (1 / 2 : ℝ) • exists_bounded_degree_map y + (μ + 1 : ℝ) • V.α) :=
    Submodule.add_mem _ (Submodule.sub_mem _ h_loc_21044 (Submodule.smul_mem _ _ h_mem_661)) (Submodule.smul_mem _ _ h_loc_13645)
  have h_loc_11616 : U.IsMeromorphicUnitAtCusp (L - (1 / 2 - (μ + 1) / m : ℝ) • exists_bounded_degree_map y) :=
    Submodule.sub_mem _ hLU (Submodule.smul_mem _ _ h_loc_11794)
  have hvol : V.compact_chart_density_gluing (L - (1 / 2 : ℝ) • exists_bounded_degree_map y + (μ + 1 : ℝ) • V.α) ≤ U.compact_chart_density_gluing (L - (1 / 2 - (μ + 1) / m : ℝ) • exists_bounded_degree_map y) := by
    have hmono := (differential_continuity_4 n X V _ h_loc_14454 h_loc_8752).2.2.2.1 _ (Submodule.sub_mem _ h_mem_661 (Submodule.smul_mem _ _ h_loc_13645)) h_loc_11811
      ((μ + 1) / m) (by positivity)
    rw [← (differential_continuity_12 n X U V J _ hU hV h_loc_11616).1]
    convert hmono using 2
    have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
    funext x
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
    ring
  have h_loc_6437 := star n d μ E X V y L hE h_loc_14454 (h_arg_748 V J hV) ⟨B, B', h_arg_12103 B hB, h_arg_12103 B' hB', h_arg_6826⟩ hμ η hη
  filter_upwards [h_loc_6437] with j hj
  obtain ⟨h_loc_17325, h_arg_12181⟩ := hcover (E j)
  have h_cont_64 : ContinuousOn (L ∘ (E j).proj y) ((E j).proj y ⁻¹' U.Ω) :=
    ((exists_bihomogeneous_coordinates.germ_control_of_bounded_norm _ _ U hU.1).2.2.2.2.2.2.2.2 L hLU).1.comp h_loc_17325.continuousOn fun z hz => hz
  have hdim := ((h_arg_1414 _ _ _ h_arg_12181).2.2.2.2 _ h_cont_64).2.2.2
  rw [← hdim]
  refine hj.trans ?_
  gcongr

end w_arith.PolynomialLinearAlgebra_1.valued_extension_condition_1
