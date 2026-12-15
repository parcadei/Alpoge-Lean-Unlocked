module

public import P.ScaleRadiusOneIff_M73340
public import P.FiltrationSumProjection_M65838

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
open MetricCone Had_100

namespace scale_radius_condition_1
variable {L : Type} [CompleteValuedLattice L] {y : Mri_100 L} {δ R R' : ℝ}

theorem exists_computable_growth_exponent (hy : scale_radius_condition_1 y δ R) : y.BoundedFiltration R :=
  ⟨fun _ ha => top_le_iff.1 (hy.2.1 ▸ y.anti ha), hy.2.2⟩

theorem scale_radius_of_rounded_steps (h : ∀ a, y.step a = y.step (δ * ⌈a / δ⌉)) (hR : y.BoundedFiltration R) : scale_radius_condition_1 y δ R :=
  ⟨h, hR.low _ le_rfl, hR.high⟩

theorem scale_radius_mono (hy : scale_radius_condition_1 y δ R) (h : R ≤ R') : scale_radius_condition_1 y δ R' :=
  ⟨hy.1, hy.exists_computable_growth_exponent.low _ (neg_le_neg h), fun a ha => hy.2.2 a (h.trans_lt ha)⟩

theorem scale_radius_floor (hδ : 0 < δ) (hy : scale_radius_condition_1 y δ R) : scale_radius_condition_1 y δ (⌊R / δ⌋₊ * δ) := by
  rcases le_or_gt 0 R with hR | hR
  · refine ⟨hy.1, ?_, fun a ha => ?_⟩
    · rw [← hy.2.1, hy.1 (-R), neg_div, Int.ceil_neg, ← Int.natCast_floor_eq_floor (div_nonneg hR hδ.le)]
      simp [mul_comm]
    · rw [hy.1 a]
      refine hy.2.2 _ ?_
      have h₁ : ((⌊R / δ⌋₊ : ℤ) : ℝ) < a / δ := by rwa [lt_div_iff₀ hδ]
      have h₂ : ((⌊R / δ⌋₊ : ℤ) : ℝ) + 1 ≤ ⌈a / δ⌉ := by exact_mod_cast Int.lt_ceil.2 h₁
      have h₃ := Nat.lt_floor_add_one (R / δ)
      rw [gt_iff_lt, ← div_lt_iff₀' hδ]
      exact h₃.trans_le h₂
  · exact hy.scale_radius_mono (hR.le.trans (by positivity))

theorem finite_range_of_map_mem_finset (hδ : 0 < δ) (hy : scale_radius_condition_1 y δ R) : (range y.step).Finite := by
  refine (((finite_Icc ⌈-R / δ⌉ ⌈R / δ⌉).image fun k : ℤ => y.step (δ * k)).insert ⊥ |>.insert ⊤).subset ?_
  rintro _ ⟨a, rfl⟩
  rcases le_or_gt a (-R) with h₁ | h₁
  · simp [hy.exists_computable_growth_exponent.low a h₁]
  rcases le_or_gt a R with h₂ | h₂
  · refine .inr (.inr ⟨⌈a / δ⌉, ⟨Int.ceil_mono ?_, Int.ceil_mono ?_⟩, (hy.1 a).symm⟩) <;> gcongr
  · simp [hy.2.2 a h₂]

theorem ultraproduct_order_hom_transfer {L' : Type} [CompleteValuedLattice L'] (f : L →o L') (wed_100) (ht) (hy : scale_radius_condition_1 y δ R) :
    scale_radius_condition_1 (Mri_100.ultraproduct_order_hom_transfer f wed_100 ht y) δ R := by
  refine ⟨fun a => congrArg f (hy.1 a), (congrArg f hy.2.1).trans ht, fun a ha => ?_⟩
  rw [Mri_100.map_filtration_step, hy.2.2 a ha]
  exact CompleteValuedLattice.eq_bot_of_val_nonpos (by rw [wed_100, CompleteValuedLattice.val_bot])
end scale_radius_condition_1

namespace Mri_100
variable {L : Type} [CompleteValuedLattice L] {y : Mri_100 L} {δ R : ℝ}

theorem scale_radius_translate (hδ : 0 < δ) (hR : y.BoundedFiltration R) {θ : ℝ} (hθ : θ ∈ Ico 0 δ) :
    scale_radius_condition_1 ((y.modular_transition δ θ hδ).represents_ultralimit_scalar_action (-θ)) δ (R + 2 * δ) := by
  have step : ∀ a, ((y.modular_transition δ θ hδ).represents_ultralimit_scalar_action (-θ)).step a = y.step (θ + δ * ⌈a / δ⌉) := fun a => by simp
  refine .scale_radius_of_rounded_steps (fun a => ?_) ⟨fun a ha => ?_, fun a ha => ?_⟩
  · rw [step, step, mul_div_cancel_left₀ _ hδ.ne', Int.ceil_intCast]
  · have := Int.ceil_lt_add_one (a / δ)
    rw [← sub_lt_iff_lt_add, lt_div_iff₀ hδ] at this
    exact (step a).trans (hR.low _ (by linarith [hθ.2]))
  · have := Int.le_ceil (a / δ)
    rw [div_le_iff₀ hδ] at this
    exact (step a).trans (hR.high _ (by linarith [hθ.1]))

theorem exists_shift_integral_le (hy : (range y.step).Finite) (hδ : 0 < δ) (χ : L → ℝ) (h₀ : χ ⊥ = 0) (h₁ : χ ⊤ = 0)
    (hχ : ∀ a, 0 ≤ χ (y.step a)) :
    ∃ θ ∈ Ico 0 δ, ∫ a, χ ((y.modular_transition δ θ hδ).step a) ≤ ∫ a, χ (y.step a) := by
  obtain ⟨R, hR⟩ := exists_bound_of_finite_step_range hy
  obtain ⟨r, hr⟩ := exists_nat_ge ((R + 2 * δ) / δ)
  rw [div_le_iff₀ hδ] at hr
  set g : ℝ → ℝ := fun u => χ (y.step (δ * u)) with hg
  have int : Integrable g := (integrable_comp_step_1 hy χ h₀ h₁).comp_mul_left' hδ.ne'
  set G : ℝ → ℝ := fun u => ∑ i ∈ Finset.Ioc (-(r : ℤ)) r, g (u + i) with hG
  have h_loc_6587 : ∀ i : ℤ, IntegrableOn (fun u => g (u + i)) (Ico 0 1) := fun i => (int.comp_add_right i).integrableOn
  have mean : ∫ u in Ico 0 1, G u ≤ ∫ u, g u := by
    rw [hG, integral_finsetSum _ fun i _ => h_loc_6587 i]
    simp only [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    exact sum_le_hasSum _ (fun i _ => intervalIntegral.integral_nonneg zero_le_one fun u _ => hχ _)
      int.hasSum_intervalIntegral_comp_add_int
  obtain ⟨u, hu, le⟩ := exists_le_setAverage (μ := volume) (s := Ico (0 : ℝ) 1) (f := G) (by simp) (by simp)
    (integrable_finsetSum _ fun i _ => h_loc_6587 i)
  have hθ : δ * u ∈ Ico 0 δ := ⟨mul_nonneg hδ.le hu.1, mul_lt_of_lt_one_right hδ hu.2⟩
  refine ⟨δ * u, hθ, ?_⟩
  have sum := (scale_radius_translate hδ hR hθ).integral_step_eq_sum_1 hδ χ h₀ h₁ hr
  have exists_int_of_linear_tests : δ * ∫ u, g u = ∫ a, χ (y.step a) := by
    rw [hg, Measure.integral_comp_mul_left (fun a => χ (y.step a)), abs_of_pos (inv_pos.2 hδ), smul_eq_mul,
      mul_inv_cancel_left₀ hδ.ne']
  simp only [shift_step] at sum
  rw [integral_sub_right_eq_self (fun a => χ ((y.modular_transition δ (δ * u) hδ).step a))] at sum
  rw [setAverage_eq] at le
  rw [sum, ← exists_int_of_linear_tests]
  refine mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) (le.trans (by simpa using mean))) hδ.le
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [hg, hδ.ne', mul_add]
end Mri_100

namespace SubspaceDegree
variable {A : DenseRationalPlaceSystem} (d : SubspaceDegree A) {y z : A.M.F} {δ R : ℝ}
include d

theorem weighted_prime_sum_estimate (hδ : 0 < δ) (hR : δ ≤ R) (exists_map_of_commuting_action : A.type_a_weight_parity_condition y) (finite_of_separating_valuations : A.type_a_weight_parity_condition z) (hy : scale_radius_condition_1 y δ R)
    (hz : scale_radius_condition_1 z δ R) (χ : A.M.Sub Unit → ℝ) (h₀ : χ ⊥ = 0) (h₁ : χ ⊤ = 0) (w : Nat.Primes → ℝ) (c : ℝ)
    (hw : ∀ ℓ, |w ℓ| ≤ c * Real.log ℓ) (e : ℝ) (he : 0 ≤ e) (hχ : ∀ S S', A.GeneratedSublattice S → A.GeneratedSublattice S' →
      χ S + χ S' + ∑' ℓ, w ℓ * A.prime_local_discrepancy ℓ S S' - e ≤ χ (S ⊔ S') + χ (S ⊓ S')) :
    (∫ a, χ (y.step a)) + (∫ a, χ (z.step a)) + ∑' ℓ, w ℓ * A.homogeneous_gradient_estimate ℓ y z - 24 * R * Real.log (2 * R / δ) * e ≤
      ∫ a, χ ((y ⊞₂ z).step a) := by
  have h := d.exists_common_support hδ hR exists_map_of_commuting_action finite_of_separating_valuations hy hz χ h₀ w c hw e he hχ
  have hy' := hy.scale_radius_floor hδ
  have hz' := hz.scale_radius_floor hδ
  rw [hy'.integral_step_eq_sum_1 hδ χ h₀ h₁ le_rfl, hz'.integral_step_eq_sum_1 hδ χ h₀ h₁ le_rfl,
    (hy'.box hδ hz').integral_step_eq_sum_1 hδ χ h₀ h₁ (r := 2 * ⌊R / δ⌋₊) (by push_cast; linarith), ← mul_add,
    ← Finset.sum_add_distrib]
  exact_mod_cast h

end SubspaceDegree
end Ari_102
