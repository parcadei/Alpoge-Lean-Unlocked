module

public import P.ExistsAlgClosedValuationExtension_M33387
public import P.HeightEstimateOfQuarticDuplication_M47348
public import P.DetMapIntCastReal_M35532
public import P.ExpNegPiDivPrimeLtOne_M38459

@[expose] public section

namespace PrimeValuations.E
open Corollaries_1 hiding prime_residue_space_2 modular_expansion_condition_1 residue_character_sum residue_kernel_1 modular_pair_value residue_theta_value residue_component_value residue_kernel modular_kernel
  residue_integer_value two_variable_modular_kernel paired_residue_value residue_pair_coefficient local_bivariate_series transform_residue_function polynomial_coefficient_product matrix_residue_weight_1 PrimeKernelExpansionData

open UpperHalfPlane Matrix Real Function.Periodic Filter Topology
open scoped MatrixGroups Manifold Nat

private theorem analytic_at_zero_and_iterated_deriv {a : ℕ → ℂ} {z₀ : ℂ} (h₀ : z₀ ≠ 0)
    (h : Summable fun n => a n * z₀ ^ n) :
    AnalyticAt ℂ (fun z => ∑' n, a n * z ^ n) 0 ∧
      ∀ n, iteratedDeriv n (fun z => ∑' k, a k * z ^ k) 0 = n ! * a n := by
  set P := FormalMultilinearSeries.ofScalars ℂ a
  have h_loc_1568 : (‖z₀‖₊ : ENNReal) ≤ P.radius := by
    refine P.le_radius_of_summable_norm ((summable_norm_iff.mpr h).congr fun n => ?_)
    simp [P, norm_pow]
  have hP := P.hasFPowerSeriesOnBall (lt_of_lt_of_le (by simpa using h₀) h_loc_1568)
  have hsum : P.sum = fun z => ∑' n, a n * z ^ n := by
    funext z
    simp [P, FormalMultilinearSeries.sum, smul_eq_mul, mul_comm]
  rw [hsum] at hP
  refine ⟨hP.analyticAt, fun n => ?_⟩
  rw [iteratedDeriv_eq_iteratedFDeriv, ← hP.factorial_smul 1 n]
  simp [P, nsmul_eq_mul]

private theorem eventually_at_im_infty_of_exists {P : ℍ → Prop} (h : ∃ Y : ℝ, ∀ τ : ℍ, Y < τ.im → P τ) :
    ∀ᶠ τ in atImInfty, P τ := by
  obtain ⟨Y, hY⟩ := h
  exact (atImInfty_mem _).mpr ⟨Y + 1, fun τ hτ => hY τ (by linarith)⟩

private theorem exists_im_bound_of_eventually {P : ℍ → Prop} (h : ∀ᶠ τ in atImInfty, P τ) :
    ∃ Y : ℝ, ∀ τ : ℍ, Y < τ.im → P τ := by
  obtain ⟨Y, hY⟩ := (atImInfty_mem _).mp h
  exact ⟨Y, fun τ hτ => hY τ hτ.le⟩

private theorem fourier_coefficients_unique {h : ℝ} (hh : 0 < h) {b c : ℕ → ℂ} {f : ℍ → ℂ}
    (hb : ∀ᶠ τ : ℍ in atImInfty, HasSum (fun n => b n * qParam h τ ^ n) (f τ))
    (hc : ∀ᶠ τ : ℍ in atImInfty, HasSum (fun n => c n * qParam h τ ^ n) (f τ)) : b = c := by
  obtain ⟨τ, h_loc_13544, h_loc_13229⟩ := (hb.and hc).exists
  obtain ⟨norm_bound_operator_action, pulled_back_operator_condition⟩ := analytic_at_zero_and_iterated_deriv (qParam_ne_zero _) h_loc_13544.summable
  obtain ⟨ac, bounded_polynomial_projection⟩ := analytic_at_zero_and_iterated_deriv (qParam_ne_zero _) h_loc_13229.summable
  have hq : Tendsto (fun τ : ℍ => qParam h τ) atImInfty (𝓝[≠] 0) :=
    (qParam_tendsto hh).comp tendsto_coe_atImInfty
  have exi_115 : (fun z => ∑' n, b n * z ^ n) =ᶠ[𝓝 0] fun z => ∑' n, c n * z ^ n := by
    refine (norm_bound_operator_action.frequently_eq_iff_eventually_eq ac).mp (hq.frequently ?_)
    exact ((hb.and hc).mono fun τ hτ => hτ.1.tsum_eq.trans hτ.2.tsum_eq.symm).frequently
  funext n
  have h1 := exi_115.iteratedDeriv_eq n
  rw [pulled_back_operator_condition, bounded_polynomial_projection] at h1
  exact mul_left_cancel₀ (by exact_mod_cast n.factorial_ne_zero) h1

private theorem has_sum_q_expansion {h : ℝ} (hh : 0 < h) {G : ℍ → ℂ} (hG : MDiff G)
    (hper : ∀ τ : ℍ, G (h +ᵥ τ) = G τ) {a : ℕ → ℂ}
    (ha : ∀ᶠ τ : ℍ in atImInfty, HasSum (fun n => a n * qParam h τ ^ n) (G τ)) (τ : ℍ) :
    HasSum (fun n => a n * qParam h τ ^ n) (G τ) := by
  obtain ⟨τ₀, h₀⟩ := ha.exists
  have han := (analytic_at_zero_and_iterated_deriv (qParam_ne_zero _) h₀.summable).1
  have hlim := (han.continuousAt.tendsto.comp (qParam_tendsto_atImInfty hh)).congr'
    (ha.mono fun τ hτ => hτ.tsum_eq)
  have hq := hasSum_qExpansion hh (periodic_comp_ofComplex hper) hG (hlim.isBigO_one ℝ)
  rw [fourier_coefficients_unique hh ha (.of_forall hq)]
  exact hq τ

private theorem has_sum_shift {a : ℕ → ℂ} {z s : ℂ} (h : HasSum (fun n => a n * z ^ n) s) (u : ℕ) :
    HasSum (fun n => (if n < u then 0 else a (n - u)) * z ^ n) (z ^ u * s) := by
  rw [← hasSum_nat_add_iff' u, Finset.sum_eq_zero fun i hi => by simp [Finset.mem_range.mp hi],
    sub_zero]
  convert h.mul_left (z ^ u) using 2 with n
  simp [pow_add]
  ring

private theorem q_expansion_shift {h : ℝ} (hh : 0 < h) {a b : ℕ → ℂ} {f : ℍ → ℂ}
    {d : ℤ} (ha : ∀ᶠ τ : ℍ in atImInfty, HasSum (fun n => a n * qParam h τ ^ n)
      (qParam h τ ^ d * f τ))
    (hb : ∀ᶠ τ : ℍ in atImInfty, HasSum (fun n => b n * qParam h τ ^ n) (f τ)) (k : ℕ) :
    a k = if (k : ℤ) < d then 0 else b ((k : ℤ) - d).toNat := by
  obtain ⟨u, rfl | rfl⟩ := Int.eq_nat_or_neg d
  · have h1 := fourier_coefficients_unique hh ha (hb.mono fun τ hτ => by
      simpa only [zpow_natCast] using has_sum_shift hτ u)
    rw [h1]
    simp
  · have h1 := fourier_coefficients_unique hh hb (ha.mono fun τ hτ => by
      have h2 := has_sum_shift hτ u
      rwa [_root_.zpow_neg, zpow_natCast, mul_inv_cancel_left₀ (pow_ne_zero _ (qParam_ne_zero _))]
        at h2)
    have h3 : ((k : ℤ) - -(u : ℤ)).toNat = k + u := by omega
    have h4 : ¬(k : ℤ) < -(u : ℤ) := by omega
    rw [h3, h1]
    simp [h4]

private def analytic_order_condition_1 (i : ℕ) (F : ℍ → ℂ → ℂ) : Prop :=
  (∀ w, AnalyticAt ℂ (F w) 0) ∧ ∀ j < i, MDiff fun w => iteratedDeriv j (F w) 0

section LocalSectionAxioms

variable {i : ℕ} {F G : ℍ → ℂ → ℂ}

private theorem analytic_order_condition_1.const {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) : analytic_order_condition_1 i fun _ => f :=
  ⟨fun _ => hf, fun _ _ => mdifferentiable_const⟩

private theorem analytic_order_condition_1.scalar_of_frame_preserved {s : ℍ → ℂ} (hs : MDiff s) : analytic_order_condition_1 i fun w _ => s w := by
  refine ⟨fun _ => analyticAt_const, fun j _ => ?_⟩
  simp only [iteratedDeriv_const]
  split_ifs
  · exact hs
  · exact mdifferentiable_const

private theorem analytic_order_condition_1.congr (hF : analytic_order_condition_1 i F) (h : ∀ w, F w =ᶠ[𝓝 0] G w) : analytic_order_condition_1 i G :=
  ⟨fun w => (hF.1 w).congr (h w), fun j hj => by
    simpa only [fun w => (h w).iteratedDeriv_eq j] using hF.2 j hj⟩

private theorem analytic_order_condition_1.fg_adjoin_and_is_transcendence_basis (hF : analytic_order_condition_1 i F) (hG : analytic_order_condition_1 i G) :
    analytic_order_condition_1 i fun w z => F w z - G w z := by
  refine ⟨fun w => (hF.1 w).sub (hG.1 w), fun j hj => ?_⟩
  simp only [fun w => iteratedDeriv_fun_sub (n := j) (hF.1 w).contDiffAt (hG.1 w).contDiffAt]
  exact (hF.2 j hj).sub (hG.2 j hj)

private theorem analytic_order_condition_1.mul (hF : analytic_order_condition_1 i F) (hG : analytic_order_condition_1 i G) :
    analytic_order_condition_1 i fun w z => F w z * G w z := by
  refine ⟨fun w => (hF.1 w).mul (hG.1 w), fun j hj => ?_⟩
  simp only [fun w => iteratedDeriv_fun_mul (n := j) (hF.1 w).contDiffAt (hG.1 w).contDiffAt]
  refine UpperHalfPlane.mdifferentiable_iff.mpr ?_
  refine DifferentiableOn.fun_sum (u := Finset.range (j + 1)) fun l hl => ?_
  have hl' := Finset.mem_range.mp hl
  exact UpperHalfPlane.mdifferentiable_iff.mp
    ((mdifferentiable_const.mul (hF.2 l (by omega))).mul (hG.2 (j - l) (by omega)))

private theorem analytic_order_condition_1.pow (hF : analytic_order_condition_1 i F) (n : ℕ) : analytic_order_condition_1 i fun w z => F w z ^ n := by
  induction n with
  | zero => simpa using analytic_order_condition_1.const (i := i) (f := fun _ => (1 : ℂ)) analyticAt_const
  | succ n ih => simpa [pow_succ] using ih.mul hF

private theorem analytic_order_condition_1.derivation_complexity_bound (hF : analytic_order_condition_1 (i + 1) F) : analytic_order_condition_1 i fun w => deriv (F w) :=
  ⟨fun w => (hF.1 w).deriv, fun j hj => by
    simpa only [iteratedDeriv_succ'] using hF.2 (j + 1) (by omega)⟩

private theorem analytic_order_condition_1.locally_bounded_iterate (han : ∀ w, AnalyticAt ℂ (F w) 0) (h0 : MDiff fun w => F w 0)
    (hd : ∀ i, analytic_order_condition_1 i F → analytic_order_condition_1 i fun w => _root_.deriv (F w)) (i : ℕ) : analytic_order_condition_1 i F := by
  induction i with
  | zero => exact ⟨han, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  | succ i ih =>
    refine ⟨han, fun j hj => ?_⟩
    rcases j with _ | j
    · simpa using h0
    · simpa only [iteratedDeriv_succ'] using (hd i ih).2 j (by omega)

private theorem analytic_order_condition_1.exp (hF : ∀ i, analytic_order_condition_1 i F) (i : ℕ) :
    analytic_order_condition_1 i fun w z => Complex.exp (F w z) := by
  have h0 : MDiff fun w => F w 0 := by simpa using (hF 1).2 0 one_pos
  refine analytic_order_condition_1.locally_bounded_iterate (fun w => ((hF 0).1 w).cexp) (UpperHalfPlane.mdifferentiable_iff.mpr
    (UpperHalfPlane.mdifferentiable_iff.mp h0).cexp) (fun i hi => ?_) i
  refine (hi.mul (hF (i + 1)).derivation_complexity_bound).congr fun w => ?_
  filter_upwards [((hF 0).1 w).eventually_analyticAt] with z hz
  exact (deriv_cexp hz.differentiableAt).symm

private theorem analytic_order_condition_1.exi_104 (hF : ∀ i, analytic_order_condition_1 i F) (eva_108 : ∀ w, F w 0 ≠ 0) (i : ℕ) :
    analytic_order_condition_1 i fun w z => (F w z)⁻¹ := by
  have h0 : MDiff fun w => F w 0 := by simpa using (hF 1).2 0 one_pos
  have h1 : MDiff fun w => (F w 0)⁻¹ := by
    convert (mdifferentiable_const (c := (1 : ℂ))).div h0 eva_108 using 2
    simp
  refine analytic_order_condition_1.locally_bounded_iterate (fun w => ((hF 0).1 w).inv (eva_108 w)) h1 (fun i hi => ?_) i
  refine (((analytic_order_condition_1.const (f := fun _ => (-1 : ℂ)) analyticAt_const).mul
    (hF (i + 1)).derivation_complexity_bound).mul (hi.pow 2)).congr fun w => ?_
  filter_upwards [((hF 0).1 w).eventually_analyticAt,
    ((hF 0).1 w).continuousAt.eventually_ne (eva_108 w)] with z hz h_loc_8439
  rw [deriv_inv'' hz.differentiableAt h_loc_8439, Pi.inv_apply]
  field_simp

private theorem analytic_order_condition_1.adjoin_zpow_and_map (hF : ∀ i, analytic_order_condition_1 i F) (eva_108 : ∀ w, F w 0 ≠ 0) (n : ℤ) (i : ℕ) :
    analytic_order_condition_1 i fun w z => F w z ^ n := by
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · simpa using (hF i).pow m
  · simpa using (analytic_order_condition_1.exi_104 hF eva_108 i).pow m

private theorem analytic_order_condition_1.analytic_order_tsum {a : ℕ → ℍ → ℂ} (ha : ∀ n, MDiff (a n))
    (hs : ∀ w, ∃ z₀ : ℂ, z₀ ≠ 0 ∧ Summable fun n => a n w * z₀ ^ n) :
    analytic_order_condition_1 i fun w z => ∑' n, a n w * z ^ n := by
  choose z₀ h₀ hs using hs
  refine ⟨fun w => (analytic_at_zero_and_iterated_deriv (h₀ w) (hs w)).1, fun j _ => ?_⟩
  simp only [fun w => (analytic_at_zero_and_iterated_deriv (h₀ w) (hs w)).2 j]
  exact mdifferentiable_const.mul (ha j)

end LocalSectionAxioms

private theorem has_sum_taylor_q_param {h : ℝ} (hh : 0 < h) {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) :
    ∀ᶠ τ : ℍ in atImInfty,
      HasSum (fun n => (n ! : ℂ)⁻¹ * iteratedDeriv n f 0 * qParam h τ ^ n) (f (qParam h τ)) := by
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp hf.eventually_analyticAt
  filter_upwards [(qParam_tendsto_atImInfty hh).eventually (Metric.ball_mem_nhds 0 hr)] with τ hτ
  convert Complex.hasSum_taylorSeries_on_ball
    (fun z hz => (hball z hz).differentiableAt.differentiableWithinAt) hτ using 2 with n
  simp only [sub_zero, smul_eq_mul]
  ring

variable {p : ℕ} [Fact p.Prime] {t : ℕ × ℕ} {N₀ m₀ : ℕ} {c : prime_residue_space_2 p}
  {F : PairedCoordinateIndices p → residue_ring_mod_nat p → ℍ → ℂ} {ψ : PairedCoordinateIndices p}

private theorem q_param_one_eq_pow (z : ℂ) : qParam 1 z = qParam p z ^ p := by
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [qParam, qParam, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  field_simp

private theorem mdifferentiable_discriminant : MDiff modular_discriminant :=
  ((ModularFormClass.holo ModularForm.E₄).pow 3).div
    (ModularFormClass.holo CuspForm.discriminant) ModularForm.discriminant_ne_zero

private theorem exists_normalized_q_expansion : ∃ J : ℂ → ℂ, AnalyticAt ℂ J 0 ∧ J 0 = 1 ∧
    ∀ τ : ℍ, J (qParam p τ) = qParam p τ ^ p * modular_discriminant τ := by
  obtain ⟨a, ha0, -, ha⟩ := ModularForm.q_parameter_identity
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  obtain ⟨han, hd⟩ := analytic_at_zero_and_iterated_deriv (qParam_ne_zero _) (ha I).summable
  refine ⟨fun z => ∑' n, (a n : ℂ) * (z ^ p) ^ n,
    han.comp_of_eq (analyticAt_id.pow p) (zero_pow hp), ?_, fun τ => ?_⟩
  · simpa [zero_pow hp, ha0] using hd 0
  · simp only [← q_param_one_eq_pow]
    exact (ha τ).tsum_eq

private theorem exists_discriminant_unit : ∃ D : ℂ → ℂ, AnalyticAt ℂ D 0 ∧ D 0 = 1 ∧
    ∀ τ : ℍ, ModularForm.discriminant τ = qParam p τ ^ p * D (qParam p τ) := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have han := (ModularForm.differentiableOn_tprod_one_sub_pow_pow 24).analyticAt
    (Metric.ball_mem_nhds (0 : ℂ) one_pos)
  refine ⟨fun z => ∏' n, (1 - (z ^ p) ^ (n + 1)) ^ 24,
    han.comp_of_eq (analyticAt_id.pow p) (zero_pow hp), by simp [zero_pow hp], fun τ => ?_⟩
  simp only [← q_param_one_eq_pow]
  exact ModularForm.discriminant_eq_q_prod τ

private theorem eventually_discriminant_ne_at_infty (τ₂ : ℍ) : ∀ᶠ τ₁ in atImInfty, modular_discriminant τ₁ ≠ modular_discriminant τ₂ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨J, blo_104, h_loc_16021, h_le_8361⟩ := exists_normalized_q_expansion (p := 2)
  have hc : ContinuousAt (fun z => J z - z ^ 2 * modular_discriminant τ₂) 0 := blo_104.continuousAt.sub (by fun_prop)
  filter_upwards [(qParam_tendsto_atImInfty (h := (2 : ℕ)) (by norm_num)).eventually
    (hc.eventually_ne (y := 0) (by simp [h_loc_16021]))] with τ₁ h₁ h
  exact h₁ (by rw [h_le_8361, h, sub_self])

private theorem modular_expansion_condition_1.exists_kernel_q_germ (H : modular_expansion_condition_1 t N₀ m₀ c F) (ht : t ≠ 0)
    (hψ : ψ.GeneratedFunctionAlgebra t) {A : ℕ} (hA : residue_pair_coefficient 0 c ψ m₀ N₀ ≤ A) :
    ∃ Φ : ℍ → ℂ → ℂ, (∀ i, analytic_order_condition_1 i Φ) ∧ ∀ τ₂ : ℍ, ∀ᶠ τ₁ : ℍ in atImInfty,
      Φ τ₂ (qParam p τ₁) = qParam p τ₁ ^ A * two_variable_modular_kernel c ψ m₀ N₀ τ₁ τ₂ := by
  obtain ⟨h, h_loc_23680, -, exh_100⟩ := H.exists_equivariant_modular_family
  obtain ⟨J, blo_104, h_loc_16021, h_le_8361⟩ := exists_normalized_q_expansion (p := p)
  obtain ⟨D, hD, hD0, h_ne_zero_248⟩ := exists_discriminant_unit (p := p)
  obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hA)
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have exi_115 := fun τ₂ => eventually_at_im_infty_of_exists (exh_100 ψ hψ τ₂)
  have hs : MDiff fun w : ℍ => (p : ℂ) ^ (12 * algebraic_relation_of_cofinite_specializations 0 c ψ none) * paired_modular_sum 1 c ψ N₀ w :=
    mdifferentiable_const.mul (mdifferentiable_const.mul (discriminant_product_differentiable _))
  obtain ⟨L, hL, h_loc_13970⟩ : ∃ L : ℂ → ℂ, AnalyticAt ℂ L 0 ∧ ∀ τ : ℍ,
      L (qParam p τ) = qParam p τ ^ (-projective_residue_sum (ext 0 ψ N₀)) * projective_modular_product (ext 0 ψ N₀) τ := by
    obtain ⟨V, hV, -⟩ := has_sum_laurent_expansion (p := p)
    exact ⟨_, (analytic_at_zero_and_iterated_deriv (qParam_ne_zero _) ((hV _).2 I).summable).1, fun τ => ((hV _).2 τ).tsum_eq⟩
  have h_loc_20671 : ∀ i, analytic_order_condition_1 i fun w z => ∑' M, h ψ M w * z ^ M := fun i =>
    analytic_order_condition_1.analytic_order_tsum (h_loc_23680 ψ) fun w => (exi_115 w).exists.elim fun τ hτ => ⟨_, qParam_ne_zero _, hτ.1⟩
  have hj : ∀ i, analytic_order_condition_1 i fun w z => J z - z ^ p * modular_discriminant w := fun i =>
    (analytic_order_condition_1.const blo_104).fg_adjoin_and_is_transcendence_basis ((analytic_order_condition_1.const (analyticAt_id.pow p)).mul
      (analytic_order_condition_1.scalar_of_frame_preserved mdifferentiable_discriminant))
  have hD' : AnalyticAt ℂ
      (fun z => z ^ a * ((p : ℂ) ^ (12 * ext 0 ψ N₀ none) * L z) * (D z ^ c ψ 0 0)⁻¹) 0 :=
    ((analyticAt_id.pow a).mul (analyticAt_const.mul hL)).mul
      ((hD.zpow (by simp [hD0])).inv (by simp [hD0]))
  refine ⟨_, fun i => (((analytic_order_condition_1.const hD').mul ((analytic_order_condition_1.exp h_loc_20671 i).pow 24)).mul
    (analytic_order_condition_1.scalar_of_frame_preserved hs)).mul (analytic_order_condition_1.adjoin_zpow_and_map hj (fun w => by simp [h_loc_16021, hp])
      (-residue_integer_value c ψ m₀) i), fun τ₂ => (exi_115 τ₂).mono fun τ₁ h₁ => ?_⟩
  have hT : qParam p τ₁ ≠ 0 := qParam_ne_zero _
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : qParam p τ₁ ^ a * qParam p τ₁ ^ (-projective_residue_sum (ext 0 ψ N₀)) = qParam p τ₁ ^ A *
      qParam p τ₁ ^ paired_residue_value c ψ m₀ N₀ * (qParam p τ₁ ^ p) ^ residue_integer_value c ψ m₀ := by
    simp only [← zpow_natCast, ← _root_.zpow_mul, ← zpow_add₀ hT]
    congr 1
    rw [← ha, residue_pair_coefficient, paired_residue_value, residue_transform_add]
    push_cast
    ring
  have hE : (qParam p τ₁ ^ p) ^ residue_integer_value c ψ m₀ ≠ 0 := zpow_ne_zero _ (pow_ne_zero _ hT)
  have h_loc_14352 : D (qParam p τ₁) ≠ 0 := fun h0 =>
    ModularForm.discriminant_ne_zero τ₁ (by rw [h_ne_zero_248, h0, mul_zero])
  have hK : D (qParam p τ₁) ^ c ψ 0 0 ≠ 0 := zpow_ne_zero _ h_loc_14352
  rw [H.discriminant_q_factorization hψ, (div_eq_iff (pow_ne_zero p hT)).2 ((h_ne_zero_248 τ₁).trans (mul_comm _ _))]
  generalize D (qParam p τ₁) ^ c ψ 0 0 = k at hK ⊢
  have hO := zpow_ne_zero (-projective_residue_sum (ext 0 ψ N₀)) hT
  rw [← h₁.2, h_le_8361, ← mul_sub, _root_.zpow_neg, mul_zpow, h_loc_13970, (eq_div_iff hO).mpr parabolic_lie_automorphism_exp_of_nilpotent_ad,
    mul_inv, div_eq_mul_inv _ ((modular_discriminant τ₁ - modular_discriminant τ₂) ^ residue_integer_value c ψ m₀)]
  generalize ((modular_discriminant τ₁ - modular_discriminant τ₂) ^ residue_integer_value c ψ m₀)⁻¹ = K
  generalize qParam p τ₁ ^ (-projective_residue_sum (ext 0 ψ N₀)) = O at hO ⊢
  generalize (qParam p τ₁ ^ p) ^ residue_integer_value c ψ m₀ = E at hE ⊢
  field_simp

private theorem has_sum_bivariate_rows {s : (Fin 2 →₀ ℕ) → ℂ} {x y v : ℂ} (hx : x ≠ 0)
    (h : HasSum (fun e : Fin 2 →₀ ℕ => s e * x ^ e 0 * y ^ e 1) v) :
    (∀ k, Summable fun j => s (Finsupp.single 0 k + Finsupp.single 1 j) * y ^ j) ∧
      HasSum (fun k => (∑' j, s (Finsupp.single 0 k + Finsupp.single 1 j) * y ^ j) * x ^ k) v := by
  have h1 : HasSum (fun e : ℕ × ℕ =>
      s (Finsupp.single 0 e.1 + Finsupp.single 1 e.2) * y ^ e.2 * x ^ e.1) v := by
    convert (finTwoArrowEquiv' ℕ).symm.hasSum_iff.mpr h using 2 with e
    have he : (finTwoArrowEquiv' ℕ).symm e = Finsupp.single 0 e.1 + Finsupp.single 1 e.2 := by
      ext l
      fin_cases l <;> simp
    simp only [Function.comp_apply, he]
    simp
    ring
  have h2 : ∀ k, Summable fun j => s (Finsupp.single 0 k + Finsupp.single 1 j) * y ^ j := fun k =>
    (summable_mul_right_iff (pow_ne_zero k hx)).mp (h1.summable.prod_factor k)
  exact ⟨h2, h1.prod_fiberwise fun k => (h2 k).hasSum.mul_right (x ^ k)⟩

theorem modular_expansion_condition_1.exists_matrix_power_series (H : modular_expansion_condition_1 t N₀ m₀ c F) (hp : 37 ≤ p)
    (ht : t ≠ 0) {A : ℕ}
    (hA : ∀ ψ : PairedCoordinateIndices p, ψ.GeneratedFunctionAlgebra t → ∀ k, residue_pair_coefficient k c ψ m₀ N₀ ≤ A) :
    ∃ (cusp_norm_bounds : PairedCoordinateIndices p → ℕ → ℍ → ℂ) (S : PairedCoordinateIndices p → MvPowerSeries (Fin 2) (prime_complex_subring p)),
      ∀ ψ : PairedCoordinateIndices p, ψ.GeneratedFunctionAlgebra t → represents_bivariate_expansion A (two_variable_modular_kernel c ψ m₀ N₀) (S ψ) ∧
        (∀ k, has_fourier_expansion_2 p A (cusp_norm_bounds ψ k) fun j =>
          ((MvPowerSeries.coeff (Finsupp.single 0 k + Finsupp.single 1 j) (S ψ) :
            prime_complex_subring p) : ℂ)) ∧
        (∀ (g : SL(2, ℤ)) (k : ℕ) τ, cusp_norm_bounds (g.1.map ((↑) : ℤ → ZMod p) * ψ) k (g • τ) =
          if (k : ℤ) <
              paired_residue_value c (g.1.map ((↑) : ℤ → ZMod p) * ψ) m₀ N₀ - paired_residue_value c ψ m₀ N₀
            then 0
          else cusp_norm_bounds ψ ((k : ℤ) - (paired_residue_value c (g.1.map ((↑) : ℤ → ZMod p) * ψ) m₀ N₀ -
            paired_residue_value c ψ m₀ N₀)).toNat τ) ∧
        ∀ τ₂ : ℍ, ∃ Y : ℝ, ∀ τ₁ : ℍ, Y < τ₁.im → modular_discriminant τ₁ ≠ modular_discriminant τ₂ →
          HasSum (fun k => cusp_norm_bounds ψ k τ₂ * qParam p τ₁ ^ k)
            (qParam p τ₁ ^ A * two_variable_modular_kernel c ψ m₀ N₀ τ₁ τ₂) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  obtain ⟨G, hG, -⟩ := H.modular_kernel_expansion_1 ht hA
  choose! Φ hΦ h_mem_2074 using fun (ψ : PairedCoordinateIndices p) (hψ : ψ.GeneratedFunctionAlgebra t) =>
    H.exists_kernel_q_germ ht hψ (hA ψ hψ 0)
  obtain ⟨cusp_norm_bounds, hrf⟩ : ∃ cusp_norm_bounds : PairedCoordinateIndices p → ℕ → ℍ → ℂ,
      ∀ ψ k τ, cusp_norm_bounds ψ k τ = (k ! : ℂ)⁻¹ * iteratedDeriv k (Φ ψ τ) 0 := ⟨_, fun _ _ _ => rfl⟩
  have hsum : ∀ ψ : PairedCoordinateIndices p, ψ.GeneratedFunctionAlgebra t → ∀ τ₂ : ℍ, ∀ᶠ τ₁ : ℍ in atImInfty,
      HasSum (fun k => cusp_norm_bounds ψ k τ₂ * qParam p τ₁ ^ k)
        (qParam p τ₁ ^ A * two_variable_modular_kernel c ψ m₀ N₀ τ₁ τ₂) := fun ψ hψ τ₂ => by
    filter_upwards [has_sum_taylor_q_param hp0 ((hΦ ψ hψ 0).1 τ₂), h_mem_2074 ψ hψ τ₂] with τ₁ h₁ h₂
    simpa only [hrf, h₂] using h₁
  have h_loc_11455 : ∀ ψ : PairedCoordinateIndices p, ψ.GeneratedFunctionAlgebra t → ∀ (g : SL(2, ℤ)) (k : ℕ) τ,
      cusp_norm_bounds (g.1.map ((↑) : ℤ → ZMod p) * ψ) k (g • τ) =
        if (k : ℤ) < paired_residue_value c (g.1.map ((↑) : ℤ → ZMod p) * ψ) m₀ N₀ -
          paired_residue_value c ψ m₀ N₀ then 0
        else cusp_norm_bounds ψ ((k : ℤ) - (paired_residue_value c (g.1.map ((↑) : ℤ → ZMod p) * ψ) m₀ N₀ -
          paired_residue_value c ψ m₀ N₀)).toNat τ := fun ψ hψ g k τ => by
    refine q_expansion_shift hp0
      (a := fun k => cusp_norm_bounds (g.1.map ((↑) : ℤ → ZMod p) * ψ) k (g • τ)) ?_ (hsum ψ hψ τ) k
    filter_upwards [hsum _ (hψ.height_estimate_of_quartic_duplication g) (g • τ),
      eventually_at_im_infty_of_exists (H.paired_residue_transform_smul ht hψ g τ)] with τ₁ h₁ h₂
    rwa [h₂, mul_left_comm] at h₁
  refine ⟨cusp_norm_bounds, fun ψ => local_bivariate_series c ψ m₀ * G ψ, fun ψ hψ => ⟨hG ψ hψ, fun k => ?_, h_loc_11455 ψ hψ,
    fun τ₂ => exists_im_bound_of_eventually ((hsum ψ hψ τ₂).mono fun τ₁ h₁ _ => h₁)⟩⟩
  have h_loc_23680 : MDiff (cusp_norm_bounds ψ k) := by
    rw [funext (hrf ψ k)]
    exact mdifferentiable_const.mul ((hΦ ψ hψ (k + 1)).2 k k.lt_succ_self)
  have hq : MDiff fun τ : ℍ => qParam p τ :=
    UpperHalfPlane.mdifferentiable_iff.mpr
      ((differentiable_qParam (h := p)).differentiableOn.congr fun z hz => by
        simp [ofComplex_apply_of_im_pos hz])
  refine ⟨h_loc_23680, has_sum_q_expansion hp0 ((hq.pow A).mul h_loc_23680) (fun τ => ?_) ?_⟩
  · have hT : (ModularGroup.T ^ (p : ℤ)).1.map ((↑) : ℤ → ZMod p) = 1 := by
      rw [ModularGroup.coe_T_zpow]
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    have h1 := h_loc_11455 ψ hψ (ModularGroup.T ^ (p : ℤ)) k τ
    rw [hT, PairedCoordinateIndices.one_mul_paired_coordinates, modular_T_zpow_smul, sub_self, Int.cast_natCast] at h1
    have h2 : qParam p (((p : ℝ) +ᵥ τ : ℍ) : ℂ) = qParam p τ := by
      have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp0.ne'
      rw [coe_vadd, qParam, qParam, ← Complex.exp_periodic (2 * π * Complex.I * τ / (p : ℝ))]
      congr 1
      push_cast
      field_simp
      ring
    have h3 : ¬(k : ℤ) < 0 := by omega
    simp only [Pi.mul_apply, Pi.pow_apply, h1, h2, h3, ↓reduceIte, sub_zero, Int.toNat_natCast]
  · obtain ⟨Y, hY⟩ := hG ψ hψ
    refine eventually_at_im_infty_of_exists ⟨Y, fun τ₂ h₂ => ?_⟩
    have hrows := ((eventually_at_im_infty_of_exists ⟨Y, fun τ₁ h₁ => hY τ₁ τ₂ h₁ h₂⟩).and
      (eventually_discriminant_ne_at_infty τ₂)).mono fun τ₁ h₁ => has_sum_bivariate_rows (qParam_ne_zero _) (h₁.1 h₁.2)
    have heq := fourier_coefficients_unique hp0 (hrows.mono fun τ₁ h₁ => h₁.2)
      (c := fun k => qParam p τ₂ ^ A * cusp_norm_bounds ψ k τ₂) ((hsum ψ hψ τ₂).mono fun τ₁ h₁ => by
        convert h₁.mul_left (qParam p τ₂ ^ A) using 1
        · funext n
          ring
        · ring)
    obtain ⟨τ₁, h₁⟩ := hrows.exists
    have h₃ := (h₁.1 k).hasSum
    rwa [congrFun heq k] at h₃

end PrimeValuations.E
