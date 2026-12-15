module
public import P.ModularResidueValue_M31420

@[expose] public section

namespace Corollaries_1.uniform_multiple_field_point_existence

open AbcStatement_1 UpperHalfPlane Matrix CongruenceSubgroup Filter
open scoped MatrixGroups ModularForm Classical Topology Manifold

private lemma tensor_action_one {p : ℕ} [Fact p.Prime] (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    (φ : (Fin 3 → ZMod p) → ℂ) (x : Fin 3 → ZMod p) : tensor_action_1 ρ 1 φ x = φ x := by
  simp only [tensor_action_1, map_one]
  rw [Finset.sum_eq_single x]
  · simp
  · intro y _ hy
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
      by_contra h
      push Not at h
      exact hy (funext h).symm
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [Matrix.one_apply_ne hi])]
    simp
  · simp

private lemma mem_unit_eball_of_norm_lt_one {q : ℂ} (hq : ‖q‖ < 1) : q ∈ Metric.eball (0 : ℂ) 1 := by
  rw [Metric.mem_eball, edist_dist, dist_zero_right]
  exact ENNReal.ofReal_lt_one.mpr hq

private lemma mdiff_of_q_expansion {h : ℝ} (hh : 0 < h) {f : ℍ → ℂ} {c : ℕ → ℂ}
    (hf : ∀ τ : ℍ, HasSum (fun m ↦ c m * Function.Periodic.qParam h τ ^ m) (f τ)) : MDiff f := by
  set P := FormalMultilinearSeries.ofScalars ℂ c
  have h_loc_1568 : 1 ≤ P.radius := by
    refine ENNReal.le_of_forall_pos_nnreal_lt fun r hr hr1 => ?_
    have h_le_6257 : (r : ℝ) < 1 := by exact_mod_cast hr1
    have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
    set t : ℝ := -h * Real.log r / (2 * Real.pi)
    have ht : 0 < t := by
      have := Real.log_neg hr0 h_le_6257
      have : 0 < -h * Real.log r := by nlinarith
      positivity
    let τ : ℍ := ⟨Complex.I * t, by simpa using ht⟩
    have hq : ‖Function.Periodic.qParam h τ‖ = r := by
      rw [Function.Periodic.norm_qParam]
      have : (τ : ℂ).im = t := by simp [τ]
      rw [this]
      simp only [t]
      rw [show -2 * Real.pi * (-h * Real.log r / (2 * Real.pi)) / h = Real.log r by
        field_simp]
      exact Real.exp_log hr0
    refine P.le_radius_of_tendsto (l := 0) ?_
    have := (hf τ).summable.tendsto_atTop_zero.norm
    simp only [norm_mul, norm_pow, hq, norm_zero] at this
    simpa [P, FormalMultilinearSeries.ofScalars_norm] using this
  have hP : HasFPowerSeriesOnBall P.sum P 0 P.radius :=
    P.hasFPowerSeriesOnBall (lt_of_lt_of_le zero_lt_one h_loc_1568)
  have com_102 : ∀ z : ℂ, 0 < z.im → P.sum (Function.Periodic.qParam h z) =
      f (ofComplex z) := by
    intro z hz
    have hz' : (ofComplex z : ℂ) = z := by simp [UpperHalfPlane.ofComplex_apply_of_im_pos hz]
    have hmem : Function.Periodic.qParam h z ∈ Metric.eball (0 : ℂ) P.radius := by
      refine Metric.eball_subset_eball h_loc_1568 ?_
      exact mem_unit_eball_of_norm_lt_one (Function.Periodic.norm_qParam_lt_one hh hz)
    have h1 := hP.hasSum hmem
    simp only [zero_add, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, P] at h1
    have h2 := hf (ofComplex z)
    rw [hz'] at h2
    exact h1.unique h2
  rw [UpperHalfPlane.mdifferentiable_iff]
  refine DifferentiableOn.congr (f := fun z => P.sum (Function.Periodic.qParam h z)) ?_ ?_
  · intro z hz
    have hmem : Function.Periodic.qParam h z ∈ Metric.eball (0 : ℂ) P.radius := by
      refine Metric.eball_subset_eball h_loc_1568 ?_
      exact mem_unit_eball_of_norm_lt_one (Function.Periodic.norm_qParam_lt_one hh hz)
    exact ((hP.differentiableOn _ hmem).differentiableAt
      (Metric.isOpen_eball.mem_nhds hmem)).comp z
      (Function.Periodic.differentiable_qParam z) |>.differentiableWithinAt
  · intro z hz
    exact (com_102 z hz).symm

theorem exists_modular_function (hMod : weierstrass_character_condition_1) (p n s k : ℕ) [Fact p.Prime]
    (κ : (Fin 3 → ℤ) → ℤ) (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) (hp : 20 ≤ p)
    (hT : torsion_bound_condition_1 p n s k) (hκ : modular_weight_condition_1 n κ) (hρ : representation_condition ρ) (x : Fin 3 → ZMod p) :
    ∃ f : ModularForm (Gamma p) k, (⇑f = fun τ => torsion_coordinate_value κ s τ x) ∧
      ∀ m, ∃ c : ℤ, (qExpansion p f).coeff m = c := by
  obtain ⟨h_loc_6759, parabolic_lie_automorphism_exp_of_nilpotent_ad⟩ := hMod p n s k κ ρ hp hT hκ hρ
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hsum : ∀ y : Fin 3 → ZMod p, ∃ a : ℕ → ℤ, ∀ τ : ℍ,
      HasSum (fun m => (a m : ℂ) * Function.Periodic.qParam p τ ^ m) (torsion_coordinate_value κ s τ y) :=
    fun y => by
      obtain ⟨a, b, h, -⟩ := parabolic_lie_automorphism_exp_of_nilpotent_ad y
      exact ⟨a, fun τ => (h τ).1⟩
  have hbdd : ∀ y : Fin 3 → ZMod p, IsBoundedAtImInfty (fun τ => torsion_coordinate_value κ s τ y) := fun y => by
    obtain ⟨a, ha⟩ := hsum y
    exact isBoundedAtImInfty_of_hasSum_qExpansion hp0 (fun τ => by simpa [smul_eq_mul] using ha τ)
  obtain ⟨a, ha⟩ := hsum x
  let f : ModularForm (Gamma p) k :=
    { toFun := fun τ => torsion_coordinate_value κ s τ x
      slash_action_eq' := by
        intro γ hγ
        obtain ⟨A, hA, rfl⟩ := hγ
        ext τ
        calc _ = ((fun τ => torsion_coordinate_value κ s τ x) ∣[(k : ℤ)] A) τ := rfl
          _ = _ := by rw [h_loc_6759 A τ x, Gamma_mem'.mp hA, tensor_action_one]
      holo' := mdiff_of_q_expansion hp0 ha
      bdd_at_cusps' := by
        intro c hc
        rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
        rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
        intro γ _
        have h_loc_24996 : (fun τ => torsion_coordinate_value κ s τ x) ∣[(k : ℤ)] γ = fun τ =>
            ∑ y, (∏ i, ρ (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ) (x i) (y i)) *
              torsion_coordinate_value κ s τ y := funext fun τ => h_loc_6759 γ τ x
        change IsBoundedAtImInfty ((fun τ => torsion_coordinate_value κ s τ x) ∣[(k : ℤ)] γ)
        rw [h_loc_24996]
        exact Asymptotics.IsBigO.fun_sum fun y _ => (hbdd y).const_mul_left _ }
  refine ⟨f, rfl, fun m => ⟨a m, ?_⟩⟩
  have hΓ : (p : ℝ) ∈ (Gamma p : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
    rw [strictPeriods_Gamma]
    exact AddSubgroup.mem_zmultiples _
  exact (ModularFormClass.qExpansion_coeff_unique hp0 hΓ (f := f)
    (fun τ => by
      rw [show f τ = torsion_coordinate_value κ s τ x from rfl]
      simpa [smul_eq_mul] using ha τ) m).symm

end Corollaries_1.uniform_multiple_field_point_existence
