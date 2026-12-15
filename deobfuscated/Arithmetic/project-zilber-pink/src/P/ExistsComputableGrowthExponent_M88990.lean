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
  ⟨fun _ ha => top_unique (hy.2.1 ▸ y.anti ha), hy.2.2⟩

theorem scale_radius_of_rounded_steps (h : ∀ a, y.step a = y.step (δ * ⌈a / δ⌉)) (hR : y.BoundedFiltration R) : scale_radius_condition_1 y δ R :=
  ⟨h, hR.low _ le_rfl, hR.high⟩

theorem scale_radius_mono (hy : scale_radius_condition_1 y δ R) (h : R ≤ R') : scale_radius_condition_1 y δ R' :=
  scale_radius_of_rounded_steps hy.1 ⟨fun a ha => (exists_computable_growth_exponent hy).low a (by linarith), fun a ha => (exists_computable_growth_exponent hy).high a (by linarith)⟩

theorem scale_radius_floor (hδ : 0 < δ) (hy : scale_radius_condition_1 y δ R) : scale_radius_condition_1 y δ (⌊R / δ⌋₊ * δ) := by
  have hN : R < (⌊R / δ⌋₊ + 1) * δ := (div_lt_iff₀ hδ).1 (Nat.lt_floor_add_one _)
  refine ⟨hy.1, top_unique ?_, fun a ha => ?_⟩
  · calc ⊤ = y.step (δ * ⌈-R / δ⌉) := by rw [← hy.1 (-R), hy.2.1]
      _ ≤ _ := y.anti ?_
    have c : -(⌊R / δ⌋₊ : ℝ) ≤ ⌈-R / δ⌉ := by
      exact_mod_cast (Int.le_ceil_iff (z := -(⌊R / δ⌋₊ : ℤ))).2 (by push_cast; rw [lt_div_iff₀ hδ]; linarith)
    linarith [mul_le_mul_of_nonneg_left c hδ.le]
  · have c : (⌊R / δ⌋₊ : ℤ) < ⌈a / δ⌉ := Int.lt_ceil.2 (by push_cast; rwa [lt_div_iff₀ hδ])
    have c' : (⌊R / δ⌋₊ : ℝ) + 1 ≤ ⌈a / δ⌉ := by exact_mod_cast Int.add_one_le_iff.2 c
    rw [hy.1 a]
    exact hy.2.2 _ (by linarith [mul_le_mul_of_nonneg_left c' hδ.le])

theorem finite_range_of_map_mem_finset (hδ : 0 < δ) (hy : scale_radius_condition_1 y δ R) : (range y.step).Finite := by
  refine (((finite_Icc ⌈-R / δ⌉ ⌈R / δ⌉).image fun k : ℤ => y.step (δ * k)).insert ⊥ |>.insert ⊤).subset ?_
  rintro _ ⟨a, rfl⟩
  rcases le_or_gt a (-R) with h | h
  · exact .inl ((exists_computable_growth_exponent hy).low a h)
  rcases le_or_gt a R with h' | h'
  · refine .inr (.inr ⟨⌈a / δ⌉, ⟨Int.ceil_mono ?_, Int.ceil_mono ?_⟩, (hy.1 a).symm⟩) <;>
      exact (div_le_div_iff_of_pos_right hδ).2 (by linarith)
  · exact .inr (.inl (hy.2.2 a h'))

theorem ultraproduct_order_hom_transfer {L' : Type} [CompleteValuedLattice L'] (f : L →o L') (wed_100) (ht) (hy : scale_radius_condition_1 y δ R) :
    scale_radius_condition_1 (Mri_100.ultraproduct_order_hom_transfer f wed_100 ht y) δ R :=
  ⟨fun a => by rw [Mri_100.map_filtration_step, Mri_100.map_filtration_step, ← hy.1 a], by rw [Mri_100.map_filtration_step, hy.2.1, ht],
    fun a ha => by rw [Mri_100.map_filtration_step, hy.2.2 a ha]; exact CompleteValuedLattice.eq_bot_of_val_nonpos_1 (by rw [wed_100, CompleteValuedLattice.val_bot])⟩
end scale_radius_condition_1

namespace Mri_100
variable {L : Type} [CompleteValuedLattice L] {y : Mri_100 L} {δ R : ℝ}

theorem scale_radius_translate (hδ : 0 < δ) (hR : y.BoundedFiltration R) {θ : ℝ} (hθ : θ ∈ Ico 0 δ) :
    scale_radius_condition_1 ((y.modular_transition δ θ hδ).represents_ultralimit_scalar_action (-θ)) δ (R + 2 * δ) := by
  have e : ∀ a, ((y.modular_transition δ θ hδ).represents_ultralimit_scalar_action (-θ)).step a = y.step (θ + δ * ⌈a / δ⌉) := fun a => by
    rw [shift_step, rounded_filtration_step, sub_neg_eq_add, add_sub_cancel_right]
  refine ⟨fun a => by rw [e, e, mul_div_cancel_left₀ _ hδ.ne', Int.ceil_intCast],
    (e _).trans (hR.low _ ?_), fun a ha => (e a).trans (hR.high _ ?_)⟩
  · have := mul_lt_mul_of_pos_left (Int.ceil_lt_add_one (-(R + 2 * δ) / δ)) hδ
    rw [mul_add, mul_div_cancel₀ _ hδ.ne'] at this
    linarith [hθ.2]
  · have := mul_le_mul_of_nonneg_left (Int.le_ceil (a / δ)) hδ.le
    rw [mul_div_cancel₀ _ hδ.ne'] at this
    linarith [hθ.1]

theorem exists_shift_integral_le (hy : (range y.step).Finite) (hδ : 0 < δ) (χ : L → ℝ) (h₀ : χ ⊥ = 0) (h₁ : χ ⊤ = 0)
    (hχ : ∀ a, 0 ≤ χ (y.step a)) :
    ∃ θ ∈ Ico 0 δ, ∫ a, χ ((y.modular_transition δ θ hδ).step a) ≤ ∫ a, χ (y.step a) := by
  obtain ⟨R, hR⟩ := exists_bound_of_finite_step_range hy
  have gi := integrable_comp_step_1 hy χ h₀ h₁
  obtain ⟨K, hK⟩ := exists_nat_ge ((R + 2 * δ) / δ)
  rw [div_le_iff₀ hδ] at hK
  obtain ⟨G, hG⟩ : ∃ G : ℝ → ℝ, G = fun θ => δ * ∑ i ∈ Finset.Ioc (-(K : ℤ)) K, χ (y.step (θ + δ * i)) :=
    ⟨_, rfl⟩
  have F : ∀ θ ∈ Icc 0 δ, ∫ a, χ ((y.modular_transition δ θ hδ).step a) = G θ := fun θ hθ => by
    have c := fun a : ℝ => mul_lt_mul_of_pos_left (Int.ceil_lt_add_one (a / δ)) hδ
    have c' := fun a : ℝ => mul_le_mul_of_nonneg_left (Int.le_ceil (a / δ)) hδ.le
    simp only [mul_add, mul_div_cancel₀ _ hδ.ne', mul_one] at c c'
    calc ∫ a, χ ((y.modular_transition δ θ hδ).step a) = ∫ a, (fun t => χ (y.step (θ + δ * ⌈t / δ⌉))) (a - θ) := by
          simp only [rounded_filtration_step]
      _ = ∫ t, χ (y.step (θ + δ * ⌈t / δ⌉)) := integral_sub_right_eq_self (fun t => χ (y.step (θ + δ * ⌈t / δ⌉))) θ
      _ = G θ := by
          rw [integral_step_eq_sum (f := fun t => χ (y.step (θ + δ * ⌈t / δ⌉))) hδ (r := K)
            (fun a => by simp only [mul_div_cancel_left₀ _ hδ.ne', Int.ceil_intCast])
            (fun a ha => by rw [hR.low _ (by linarith [c a, hθ.2]), h₁])
            (fun a ha => by rw [hR.high _ (by linarith [c' a, hθ.1]), h₀]), hG]
          simp only [mul_div_cancel_right₀ _ hδ.ne', Int.ceil_intCast]
  have exists_derivative_valuation_step : ∀ N : ℕ, ∑ i ∈ Finset.Ioc (-(K : ℤ)) (-K + N), ∫ x in (δ * i)..(δ + δ * i), χ (y.step x) =
      ∫ x in (δ * (-(K : ℤ) + 1 : ℤ))..(δ * (-(K : ℤ) + N + 1 : ℤ)), χ (y.step x) := fun N => by
    induction N with
    | zero => simp
    | succ N ih =>
      have e : Finset.Ioc (-(K : ℤ)) (-K + (N + 1 : ℕ)) = insert (-(K : ℤ) + N + 1) (Finset.Ioc (-(K : ℤ)) (-K + N)) := by
        ext i
        simp only [Finset.mem_Ioc, Finset.mem_insert]
        omega
      rw [e, Finset.sum_insert (by simp only [Finset.mem_Ioc]; omega), add_comm, ih,
        intervalIntegral.integral_add_adjacent_intervals gi.intervalIntegrable gi.intervalIntegrable]
      congr 1
      push_cast
      ring
  have rational_matrix_algebra_extension_condition : Integrable G := by
    rw [hG]; exact (integrable_finsetSum _ fun i _ => gi.comp_add_right _).const_mul δ
  have avg : ∫ θ in (0)..δ, G θ = δ * ∫ a, χ (y.step a) := by
    have supp : ∫ x in (δ * (-(K : ℤ) + 1 : ℤ))..(δ * (K + 1 : ℤ)), χ (y.step x) = ∫ a, χ (y.step a) := by
      refine intervalIntegral.integral_eq_integral_of_support_subset fun x hx => ?_
      rw [Function.mem_support] at hx
      by_contra hn
      rcases not_and_or.1 hn with h' | h'
      · have := not_lt.1 h'
        push_cast at this
        exact hx (by rw [hR.low x (by linarith), h₁])
      · have := not_le.1 h'
        push_cast at this
        exact hx (by rw [hR.high x (by linarith), h₀])
    have e₁ : -(K : ℤ) + (2 * K : ℕ) = K := by push_cast; ring
    have := exists_derivative_valuation_step (2 * K)
    rw [e₁] at this
    simp only [hG]
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_finsetSum fun i _ => (gi.comp_add_right _).intervalIntegrable, ← supp, ← this]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [intervalIntegral.integral_comp_add_right (fun x => χ (y.step x)), zero_add]
  by_contra H
  simp only [not_exists, not_and, not_le] at H
  have pos : 0 < ∫ θ in (0)..δ, (G θ - ∫ a, χ (y.step a)) :=
    intervalIntegral.intervalIntegral_pos_of_pos_on (rational_matrix_algebra_extension_condition.intervalIntegrable.sub intervalIntegrable_const)
      (fun θ hθ => sub_pos.2 ((F θ ⟨hθ.1.le, hθ.2.le⟩) ▸ H θ ⟨hθ.1.le, hθ.2⟩)) hδ
  rw [intervalIntegral.integral_sub rational_matrix_algebra_extension_condition.intervalIntegrable intervalIntegrable_const, avg,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul] at pos
  linarith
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
