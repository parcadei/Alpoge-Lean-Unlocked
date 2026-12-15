module
public import P.ThetaCoefficientFormula_M41154

@[expose] public section

noncomputable section

namespace w_arith.Variants_1.is_surjective_mod_prime

open Corollaries_1 UpperHalfPlane CongruenceSubgroup Filter Topology Function
open scoped MatrixGroups ModularForm Manifold

namespace DifferentiableMap_2

lemma summable_norm_q_coeff {f : ℍ → ℂ} {c : ℕ → ℂ} {h : ℝ} (hh : 0 < h)
    (hf : ∀ τ : ℍ, HasSum (fun m ↦ c m * Periodic.qParam h τ ^ m) (f τ)) {r : ℝ} (hr0 : 0 < r) (hr : r < 1) :
    Summable fun m ↦ ‖c m‖ * r ^ m := by
  have hq : ‖(r : ℂ)‖ < 1 := by simpa [abs_of_pos hr0] using hr
  have tangent_size_one_of_height_axioms : (r : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
  let τ : ℍ := ⟨Periodic.invQParam h r, Periodic.im_invQParam_pos_of_norm_lt_one hh hq tangent_size_one_of_height_axioms⟩
  have hτ : Periodic.qParam h τ = r := Periodic.qParam_right_inv hh.ne' tangent_size_one_of_height_axioms
  simpa [hτ, norm_mul, norm_pow, abs_of_pos hr0] using (hf τ).summable.norm

lemma analytic_series_radius_ge_one {f : ℍ → ℂ} {c : ℕ → ℂ} {h : ℝ} (hh : 0 < h)
    (hf : ∀ τ : ℍ, HasSum (fun m ↦ c m * Periodic.qParam h τ ^ m) (f τ)) :
    1 ≤ (FormalMultilinearSeries.ofScalars ℂ c).radius := by
  refine le_of_forall_lt_imp_le_of_dense fun r hr ↦ ?_
  rcases eq_or_ne r 0 with rfl | hr'
  · simp
  lift r to NNReal using hr.ne_top
  apply FormalMultilinearSeries.le_radius_of_summable
  have h1 : (r : ℝ) < 1 := by exact_mod_cast hr
  have h0 : (0 : ℝ) < r := by
    have : r ≠ 0 := by exact_mod_cast hr'
    exact_mod_cast pos_iff_ne_zero.mpr this
  simpa [FormalMultilinearSeries.ofScalars_norm] using summable_norm_q_coeff hh hf h0 h1

lemma mdiff_of_q_expansion {f : ℍ → ℂ} {c : ℕ → ℂ} {h : ℝ} (hh : 0 < h)
    (hf : ∀ τ : ℍ, HasSum (fun m ↦ c m * Periodic.qParam h τ ^ m) (f τ)) : MDiff f := by
  set P := FormalMultilinearSeries.ofScalars ℂ c
  have hR := analytic_series_radius_ge_one hh hf
  have hP : HasFPowerSeriesOnBall P.sum P 0 1 :=
    (P.hasFPowerSeriesOnBall (zero_lt_one.trans_le hR)).mono zero_lt_one hR
  have hball : ∀ z : ℂ, 0 < z.im → Periodic.qParam h z ∈ Metric.eball (0 : ℂ) 1 := fun z hz ↦ by
    rw [← ENNReal.coe_one, Metric.eball_coe, NNReal.coe_one, mem_ball_zero_iff]
    exact Periodic.norm_qParam_lt_one hh hz
  have heq : ∀ τ : ℍ, f τ = P.sum (Periodic.qParam h τ) := fun τ ↦ by
    have := hP.hasSum (hball τ τ.im_pos)
    simp only [zero_add, P, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul] at this
    exact (hf τ).unique this
  rw [mdifferentiable_iff]
  intro z hz
  have hd : DifferentiableAt ℂ (fun w ↦ P.sum (Periodic.qParam h w)) z := by
    have h1 : DifferentiableAt ℂ P.sum (Periodic.qParam h z) :=
      hP.differentiableOn.differentiableAt (Metric.isOpen_eball.mem_nhds (hball z hz))
    have h2 : DifferentiableAt ℂ (Periodic.qParam h) z := by unfold Periodic.qParam; fun_prop
    exact h1.comp z h2
  refine hd.differentiableWithinAt.congr (fun w hw ↦ ?_) ?_
  · simp [heq, ofComplex_apply_of_im_pos hw]
  · simp [heq, ofComplex_apply_of_im_pos hz]

lemma q_series_tendsto_constant {f : ℍ → ℂ} {c : ℕ → ℂ} {h : ℝ} (hh : 0 < h)
    (hf : ∀ τ : ℍ, HasSum (fun m ↦ c m * Periodic.qParam h τ ^ m) (f τ)) : Tendsto f atImInfty (𝓝 (c 0)) :=
  tendsto_atImInfty_of_hasSum_qExpansion hh (by simpa [smul_eq_mul] using hf)

lemma tendsto_div_qparam_pow {f : ℍ → ℂ} {c : ℕ → ℂ} {h : ℝ} (hh : 0 < h)
    (hf : ∀ τ : ℍ, HasSum (fun m ↦ c m * Periodic.qParam h τ ^ m) (f τ)) {m : ℕ} (hc : ∀ i < m, c i = 0) :
    Tendsto (fun τ ↦ f τ / Periodic.qParam h τ ^ m) atImInfty (𝓝 (c m)) := by
  have hs : ∀ τ : ℍ, HasSum (fun i ↦ c (i + m) * Periodic.qParam h τ ^ i) (f τ / Periodic.qParam h τ ^ m) := by
    intro τ
    have hq : Periodic.qParam h τ ≠ 0 := Periodic.qParam_ne_zero _
    have h1 := ((hasSum_nat_add_iff' m).mpr (hf τ)).div_const (Periodic.qParam h τ ^ m)
    have h2 : ∑ i ∈ Finset.range m, c i * Periodic.qParam h τ ^ i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by simp [hc i (Finset.mem_range.mp hi)]
    rw [h2, sub_zero] at h1
    convert h1 using 1
    funext i
    rw [pow_add]
    field_simp
  simpa using q_series_tendsto_constant hh hs

lemma q_series_coeff_zero_below_order {f : ℍ → ℂ} {c : ℕ → ℂ} {h : ℝ} (hh : 0 < h)
    (hf : ∀ τ : ℍ, HasSum (fun m ↦ c m * Periodic.qParam h τ ^ m) (f τ)) {N : ℕ} {L : ℂ}
    (hL : Tendsto (fun τ ↦ f τ / Periodic.qParam h τ ^ N) atImInfty (𝓝 L)) : (∀ m < N, c m = 0) ∧ c N = L := by
  have hei_109 : ∀ m ≤ N, ∀ i < m, c i = 0 := by
    intro m
    induction m with
    | zero => intro _ i hi; exact absurd hi (Nat.not_lt_zero _)
    | succ m ih =>
      intro hm i hi
      have ih' := ih (by omega)
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · exact ih' i hi
      · have h1 := tendsto_div_qparam_pow hh hf ih'
        have h2 : Tendsto (fun τ ↦ f τ / Periodic.qParam h τ ^ i) atImInfty (𝓝 (L * 0 ^ (N - i))) := by
          refine (hL.mul ((qParam_tendsto_atImInfty hh).pow (N - i))).congr fun τ ↦ ?_
          have hq : Periodic.qParam h τ ≠ 0 := Periodic.qParam_ne_zero _
          have hN : Periodic.qParam h τ ^ N = Periodic.qParam h τ ^ i * Periodic.qParam h τ ^ (N - i) := by
            rw [← pow_add]; congr 1; omega
          rw [hN]
          field_simp
        rw [zero_pow (by omega), mul_zero] at h2
        exact tendsto_nhds_unique h1 h2
  exact ⟨fun m hm ↦ hei_109 N le_rfl m hm, tendsto_nhds_unique (tendsto_div_qparam_pow hh hf (hei_109 N le_rfl)) hL⟩

lemma eta_product_tendsto_one : Tendsto (fun τ : ℍ ↦ ∏' n, (1 - ModularForm.eta_q n τ)) atImInfty (𝓝 1) := by
  have hc : ContinuousAt (fun q : ℂ ↦ ∏' n, (1 - q ^ (n + 1))) 0 :=
    (ModularForm.differentiableOn_tprod_one_sub_pow.differentiableAt
      (Metric.ball_mem_nhds 0 one_pos)).continuousAt
  have h1 : Tendsto (fun q : ℂ ↦ ∏' n, (1 - q ^ (n + 1))) (𝓝 0) (𝓝 1) := by
    simpa using hc.tendsto
  refine (h1.comp (qParam_tendsto_atImInfty (h := 1) one_pos)).congr fun τ ↦ ?_
  simp [ModularForm.eta_q_eq_pow, Periodic.qParam]

lemma q_param_pow_mul {p n s N : ℕ} (hp : 0 < p) (hN : n + s * p = 24 * N) (τ : ℂ) :
    Periodic.qParam (24 * p) τ ^ n * Periodic.qParam 24 τ ^ s = Periodic.qParam p τ ^ N := by
  simp only [Periodic.qParam, ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  have h : (n : ℂ) + s * p = 24 * N := by exact_mod_cast hN
  have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  push_cast
  field_simp
  linear_combination τ * h

lemma torsion_congruence_divisible {p n s k : ℕ} (h : torsion_bound_condition_1 p n s k) : 24 ∣ n + s * p := by
  obtain ⟨hn, h_loc_9582, hs⟩ := h
  rcases hs with ⟨hp, rfl, -⟩ | ⟨hp, rfl, -⟩ <;> omega

lemma tensor_action_one {p : ℕ} [Fact p.Prime] (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    (φ : (Fin 3 → ZMod p) → ℂ) (x : Fin 3 → ZMod p) : tensor_action_1 ρ 1 φ x = φ x := by
  simp only [tensor_action_1, map_one, Matrix.one_apply]
  rw [Finset.sum_eq_single x]
  · simp
  · intro y _ hy
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
      by_contra! hxy
      exact hy (funext hxy).symm
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi]), zero_mul]
  · simp

def torsion_slash_equivariance {p s k : ℕ} [Fact p.Prime] {κ : (Fin 3 → ℤ) → ℤ}
    {ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ}
    (h_loc_6759 : ∀ (γ : SL(2, ℤ)) (τ : ℍ) (x : Fin 3 → ZMod p),
      ((fun τ ↦ torsion_coordinate_value κ s τ x) ∣[(k : ℤ)] γ) τ =
        tensor_action_1 ρ (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ) (torsion_coordinate_value κ s τ) x)
    (a : (Fin 3 → ZMod p) → ℕ → ℂ)
    (ha : ∀ y (τ : ℍ), HasSum (fun m ↦ a y m * Periodic.qParam p τ ^ m) (torsion_coordinate_value κ s τ y)) (x : Fin 3 → ZMod p) :
    ModularForm (Gamma p) k where
  toFun τ := torsion_coordinate_value κ s τ x
  slash_action_eq' := by
    rintro _ ⟨γ, hγ, rfl⟩
    funext τ
    have h1 := h_loc_6759 γ τ x
    rw [Gamma_mem'.mp hγ, tensor_action_one] at h1
    rw [ModularForm.SL_slash] at h1
    exact h1
  holo' := mdiff_of_q_expansion (Nat.cast_pos.mpr (Fact.out : p.Prime).pos) (ha x)
  bdd_at_cusps' := fun {c} hc ↦ by
    have hle : (Gamma p : Subgroup (GL (Fin 2) ℝ)) ≤ 𝒮ℒ := by
      rintro _ ⟨γ, -, rfl⟩
      exact ⟨γ, rfl⟩
    refine (OnePoint.isBoundedAt_iff_forall_SL2Z (hc.mono hle)).mpr fun γ _ ↦ ?_
    have h_loc_24996 : (fun τ ↦ torsion_coordinate_value κ s τ x) ∣[(k : ℤ)] γ =
        fun τ ↦ tensor_action_1 ρ (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ)
          (torsion_coordinate_value κ s τ) x := funext fun τ ↦ h_loc_6759 γ τ x
    change IsBoundedAtImInfty ((fun τ ↦ torsion_coordinate_value κ s τ x) ∣[(k : ℤ)] γ)
    rw [h_loc_24996]
    simp only [tensor_action_1]
    exact (tendsto_finsetSum _ fun y _ ↦ (q_series_tendsto_constant
      (Nat.cast_pos.mpr (Fact.out : p.Prime).pos) (ha y)).const_mul _).isBigO_one ℝ

end DifferentiableMap_2

open DifferentiableMap_2 in
theorem prime_residue_differential_criterion : prime_level_expansion_condition := by
  intro hT p n s k _ κ ρ h_le_7115 hθ hκ hρ x
  obtain ⟨h_loc_6759, parabolic_lie_automorphism_exp_of_nilpotent_ad⟩ := hT p n s k κ ρ h_le_7115 hθ hκ hρ
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  choose a b hab analytic_polynomial_condition_of_special_linear using parabolic_lie_automorphism_exp_of_nilpotent_ad
  let F := torsion_slash_equivariance (k := k) h_loc_6759 (fun y m ↦ (a y m : ℂ)) (fun y τ ↦ (hab y τ).1) x
  have hF : ∀ τ, F τ = torsion_coordinate_value κ s τ x := fun _ ↦ rfl
  have hΓ : (p : ℝ) ∈ (Gamma p : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
    simp [AddSubgroup.mem_zmultiples]
  have hab' : ∀ τ : ℍ, HasSum (fun m ↦ (a x m : ℂ) • Periodic.qParam p τ ^ m) (F τ) := fun τ ↦ by
    rw [hF]; simpa [smul_eq_mul] using (hab x τ).1
  have hq : ∀ τ : ℍ, HasSum (fun m ↦ (qExpansion p F).coeff m * Periodic.qParam p τ ^ m) (F τ) := fun τ ↦ by
    simpa [smul_eq_mul] using hasSum_qExpansion hp
      (SlashInvariantFormClass.periodic_comp_ofComplex F hΓ) F.holo'
      (isBoundedAtImInfty_of_hasSum_qExpansion hp hab') τ
  have hcoeff : ∀ m, (qExpansion p F).coeff m = a x m := fun m ↦ by
    have hd : ∀ τ : ℍ, HasSum (fun m ↦ ((qExpansion p F).coeff m - a x m) * Periodic.qParam p τ ^ m) 0 :=
      fun τ ↦ by simpa [sub_mul, hF] using (hq τ).sub (hab x τ).1
    have := (q_series_coeff_zero_below_order (N := m) (L := 0) hp hd (by simp)).2
    exact sub_eq_zero.mp this
  obtain ⟨N, hN⟩ := torsion_congruence_divisible hθ
  have h_loc_23336 : (n + s * p) / 24 = N := by omega
  have hL : Tendsto (fun τ ↦ torsion_coordinate_value κ s τ x / Periodic.qParam p τ ^ N) atImInfty (𝓝 (b x 0 : ℂ)) := by
    have h1 := (q_series_tendsto_constant hp fun τ ↦ (hab x τ).2).mul (eta_product_tendsto_one.pow s)
    rw [one_pow, mul_one] at h1
    refine h1.congr fun τ ↦ ?_
    have h_loc_8400 : Periodic.qParam (24 * p) τ ≠ 0 := Periodic.qParam_ne_zero _
    have tangent_size_one_of_height_axioms : Periodic.qParam 24 τ ≠ 0 := Periodic.qParam_ne_zero _
    rw [← q_param_pow_mul (Fact.out : p.Prime).pos hN, torsion_coordinate_value, ModularForm.eta, mul_pow]
    field_simp
  obtain ⟨hei_109, hlead⟩ := q_series_coeff_zero_below_order hp (fun τ ↦ (hab x τ).1) hL
  refine ⟨F, fun τ ↦ rfl, fun m ↦ ⟨a x m, hcoeff m⟩, fun m hm ↦ ?_, ?_⟩
  · rw [hcoeff, hei_109 m (h_loc_23336 ▸ hm)]
  · rw [h_loc_23336, hcoeff, hlead, analytic_polynomial_condition_of_special_linear x]
    exact ((Int.castAddHom ℂ).map_finsum_of_injective Int.cast_injective _).trans
      (finsum_congr fun v ↦ (Int.castAddHom ℂ).map_finsum_of_injective Int.cast_injective _)

end w_arith.Variants_1.is_surjective_mod_prime
