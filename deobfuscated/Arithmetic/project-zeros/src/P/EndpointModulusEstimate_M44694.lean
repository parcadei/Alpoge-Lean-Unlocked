module
public import P.PrimeUltrascaleBounds_M93821
public import P.ApproximationExponentLe_M83637
public import P.ExistsUniformWeightPowerBound_M38826
public import P.MeasureLiftAddErrorLe_M30674
public import P.EventFunctionalMono_M01722
public import P.NumberFieldCoordinateConditions_M81766

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.CyclicMeasure

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.BlockNormalForm

theorem endpoint_modulus_estimate_1 {Pl h_arg_11590 σ : Type} [Fintype σ] [DecidableEq σ] (e : endpoint_order_condition Pl h_arg_11590 σ)
    {N Q Q₂ : σ → ℕ} [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] [∀ α, NeZero (Q₂ α)] (u : ℤ) {t : ℝ}
    (ht : 0 ≤ t) (hN : ∀ α, (N α : ℝ) ≤ t * Q α) (hQ : ∀ α, (Q α : ℝ) ≤ t * Q₂ α)
    (weight_difference_bound : ∀ π, |(u : ℝ)| * Q (e.lo π) ≤ t * Q (e.up π))
    {B' : characteristic_locus → Box Q} {Z : characteristic_locus → Box N} {D : characteristic_locus → Box Q₂} (hU : siegel_uniformization_1 fun o => (B' o, Z o, D o)) (α : σ) :
    thi_100 (fun o => exists_uniform_adjoint_residual_bound (valuation_of_directional_difference (fun o => e.finite_polynomial_system_estimate u (D o) α) (exists_uniform_adjoint_residual_bound fun o => e.finite_polynomial_system_estimate u (combine_residue_families_1 (B' o) (Z o)) α)) o ≠
      exists_uniform_adjoint_residual_bound (fun o => e.finite_polynomial_system_estimate u (combine_residue_families_1 (D o + fun β => ((B' o β).val : ZMod (Q₂ β))) (Z o)) α) o) ≤ 4 * t := by
  classical
  have h_loc_7071 : ∀ π, ¬ e.torus_realization_condition (e.lo π) := by
    rintro π ⟨π', h⟩
    have := e.injective h
    simp at this
  by_cases hα : e.torus_realization_condition α
  · obtain ⟨π, rfl⟩ := hα
    have hab : e.up π ≠ e.lo π := by
      intro h
      have := e.injective h
      simp at this
    let g : Box Q × Box N × Box Q₂ →+ ZMod (Q₂ (e.lo π)) × ZMod (Q (e.up π)) × ZMod (Q (e.lo π)) ×
        ZMod (N (e.lo π)) × ZMod (N (e.up π)) :=
      { toFun := fun p => (p.2.2 (e.lo π), p.1 (e.up π), p.1 (e.lo π), p.2.1 (e.lo π), p.2.1 (e.up π))
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    have hg : Function.Surjective g := by
      rintro ⟨d, a, b, y, z⟩
      refine ⟨(Pi.single (e.up π) a + Pi.single (e.lo π) b, Pi.single (e.lo π) y + Pi.single (e.up π) z,
        Pi.single (e.lo π) d), ?_⟩
      simp [g, hab, hab.symm]
    have h_loc_12483 : siegel_uniformization_1 (exi_114 (fun o => D o (e.lo π)) (exi_114 (fun o => B' o (e.up π))
        (exi_114 (fun o => B' o (e.lo π)) (exi_114 (fun o => Z o (e.lo π)) (fun o => Z o (e.up π)))))) :=
      hU.comp (prime_condition_of_surjective g hg)
    obtain ⟨hd, h1, h_loc_2131⟩ := uniform_pair_iff.1 h_loc_12483
    obtain ⟨ha, h2, haI⟩ := uniform_pair_iff.1 h1
    obtain ⟨hb, h3, h_loc_14671⟩ := uniform_pair_iff.1 h2
    set h_loc_2747 : characteristic_locus → ZMod (Q (e.lo π)) := fun o =>
      B' o (e.lo π) + (((Z o (e.lo π)).val : ℕ) : ZMod (Q (e.lo π))) with h_loc_5345
    set V : characteristic_locus → ℤ := fun o => ((Z o (e.up π)).val : ℤ) + u * ((h_loc_2747 o).val : ℤ) with hV
    have h_loc_22335 : (0 : ℝ) < Q (e.up π) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    have h_loc_8283 : (0 : ℝ) < Q (e.lo π) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    have h_lt_1235 : (0 : ℝ) < Q₂ (e.lo π) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    have pb : thi_100 (fun o => (((B' o (e.lo π) + ((((Z o (e.lo π)).val : ℤ)) : ZMod (Q (e.lo π)))).val : ℤ) ≠
        ((B' o (e.lo π)).val : ℤ) + ((Z o (e.lo π)).val : ℤ))) ≤ t := by
      refine (ResidueSums.measure_lift_add_error_le hb (h_loc_14671.mono (fun _ _ h => h) ?_) (b := N (e.lo π)) ?_).trans ?_
      · intro o o' h
        simp only [exi_114, Prod.mk.injEq] at h
        simp [h.1]
      · intro o
        have := ZMod.val_lt (Z o (e.lo π))
        rw [abs_of_nonneg (by positivity)]
        exact_mod_cast this.le
      · rw [div_le_iff₀ h_loc_8283]; linarith [hN (e.lo π)]
    have pa : thi_100 (fun o => (((D o (e.lo π) + ((((h_loc_2747 o).val : ℤ)) : ZMod (Q₂ (e.lo π)))).val : ℤ) ≠
        ((D o (e.lo π)).val : ℤ) + ((h_loc_2747 o).val : ℤ))) ≤ t := by
      refine (ResidueSums.measure_lift_add_error_le hd (h_loc_2131.mono (fun _ _ h => h) ?_) (b := Q (e.lo π)) ?_).trans ?_
      · intro o o' h
        simp only [exi_114, Prod.mk.injEq] at h
        simp [h_loc_5345, h.2.1, h.2.2.1]
      · intro o
        have := ZMod.val_lt (h_loc_2747 o)
        rw [abs_of_nonneg (by positivity)]
        exact_mod_cast this.le
      · rw [div_le_iff₀ h_lt_1235]; linarith [hQ (e.lo π)]
    have pc : thi_100 (fun o => (((B' o (e.up π) + ((V o : ℤ) : ZMod (Q (e.up π)))).val : ℤ) ≠
        ((B' o (e.up π)).val : ℤ) + V o)) ≤ 2 * t := by
      refine (ResidueSums.measure_lift_add_error_le ha (haI.mono (fun _ _ h => h) ?_) (b := N (e.up π) + |(u : ℝ)| * Q (e.lo π)) ?_).trans ?_
      · intro o o' h
        simp only [exi_114, Prod.mk.injEq] at h
        simp [hV, h_loc_5345, h.1, h.2.1, h.2.2]
      · intro o
        have hz := ZMod.val_lt (Z o (e.up π))
        have hx := ZMod.val_lt (h_loc_2747 o)
        have hz' : ((Z o (e.up π)).val : ℝ) ≤ N (e.up π) := by exact_mod_cast hz.le
        have hx' : ((h_loc_2747 o).val : ℝ) ≤ Q (e.lo π) := by exact_mod_cast hx.le
        simp only [hV]
        push_cast
        calc |((Z o (e.up π)).val : ℝ) + (u : ℝ) * ((h_loc_2747 o).val : ℝ)|
            ≤ |((Z o (e.up π)).val : ℝ)| + |(u : ℝ) * ((h_loc_2747 o).val : ℝ)| := abs_add_le _ _
          _ ≤ N (e.up π) + |(u : ℝ)| * Q (e.lo π) := by
            rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((Z o (e.up π)).val : ℝ)),
              abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((h_loc_2747 o).val : ℝ))]
            exact add_le_add hz' (mul_le_mul_of_nonneg_left hx' (abs_nonneg _))
      · rw [div_le_iff₀ h_loc_22335]; linarith [hN (e.up π), weight_difference_bound π]
    refine le_trans (ResidueSums.event_functional_mono (B := fun o =>
      ((((D o (e.lo π) + ((((h_loc_2747 o).val : ℤ)) : ZMod (Q₂ (e.lo π)))).val : ℤ) ≠
        ((D o (e.lo π)).val : ℤ) + ((h_loc_2747 o).val : ℤ)) ∨
      (((B' o (e.lo π) + ((((Z o (e.lo π)).val : ℤ)) : ZMod (Q (e.lo π)))).val : ℤ) ≠
        ((B' o (e.lo π)).val : ℤ) + ((Z o (e.lo π)).val : ℤ))) ∨
      (((B' o (e.up π) + ((V o : ℤ) : ZMod (Q (e.up π)))).val : ℤ) ≠ ((B' o (e.up π)).val : ℤ) + V o)) ?_) ?_
    · intro o eva_108
      by_contra hcon
      simp only [not_or, not_not] at hcon
      obtain ⟨⟨complex_linear_part_basis, antilinear_part_eq⟩, aeval_tower_eq_eval_map⟩ := hcon
      apply eva_108
      have hX1 : e.finite_polynomial_system_estimate u (combine_residue_families_1 (B' o) (Z o)) (e.up π) =
          B' o (e.up π) + ((V o : ℤ) : ZMod (Q (e.up π))) := by
        rw [endpoint_order_condition.system_estimate_up]
        simp only [combine_residue_families_1, hV, h_loc_5345]
        push_cast
        ring
      have h_loc_20026 : (((e.finite_polynomial_system_estimate u (combine_residue_families_1 (B' o) (Z o)) (e.up π)).val : ℤ)) = ((B' o (e.up π)).val : ℤ) + V o := by
        rw [hX1]; exact aeval_tower_eq_eval_map
      have h_loc_14820 : ((h_loc_2747 o).val : ℤ) = ((B' o (e.lo π)).val : ℤ) + ((Z o (e.lo π)).val : ℤ) := by
        have := antilinear_part_eq
        simp only [Int.cast_natCast] at this
        exact this
      have h_le_3419 : (combine_residue_families_1 (D o + fun β => ((B' o β).val : ZMod (Q₂ β))) (Z o)) (e.lo π) =
          D o (e.lo π) + ((((h_loc_2747 o).val : ℤ)) : ZMod (Q₂ (e.lo π))) := by
        simp only [combine_residue_families_1, Pi.add_apply]
        rw [h_loc_14820]
        push_cast
        ring
      have hR : e.finite_polynomial_system_estimate u (combine_residue_families_1 (D o + fun β => ((B' o β).val : ZMod (Q₂ β))) (Z o)) (e.up π) =
          e.finite_polynomial_system_estimate u (D o) (e.up π) + ((((B' o (e.up π)).val : ℤ) + V o : ℤ) : ZMod (Q₂ (e.up π))) := by
        rw [endpoint_order_condition.system_estimate_up, endpoint_order_condition.system_estimate_up, h_le_3419, complex_linear_part_basis]
        simp only [combine_residue_families_1, Pi.add_apply, hV]
        push_cast
        ring
      simp only [exists_uniform_adjoint_residual_bound, valuation_of_directional_difference]
      rw [h_loc_20026, hR]
    · refine (com_125.ModularIntegration.measure_or_le _ _).trans ?_
      refine (add_le_add (com_125.ModularIntegration.measure_or_le _ _) pc).trans ?_
      linarith
  · have hX1 : ∀ o, e.finite_polynomial_system_estimate u (combine_residue_families_1 (B' o) (Z o)) α =
        B' o α + ((((Z o α).val : ℤ)) : ZMod (Q α)) := by
      intro o
      rw [e.box_update_apply_of_inactive u _ α hα]
      simp [combine_residue_families_1]
    have hDs : ∀ o, e.finite_polynomial_system_estimate u (D o) α = D o α := fun o => e.box_update_apply_of_inactive u _ α hα
    have hX2 : ∀ o, e.finite_polynomial_system_estimate u (combine_residue_families_1 (D o + fun β => ((B' o β).val : ZMod (Q₂ β))) (Z o)) α =
        D o α + ((B' o α).val : ZMod (Q₂ α)) + ((Z o α).val : ZMod (Q₂ α)) := by
      intro o
      rw [e.box_update_apply_of_inactive u _ α hα]
      rfl
    let g : Box Q × Box N × Box Q₂ →+ ZMod (Q α) × ZMod (N α) :=
      { toFun := fun p => (p.1 α, p.2.1 α)
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    have hg : Function.Surjective g := by
      rintro ⟨a, z⟩
      exact ⟨(Pi.single α a, Pi.single α z, 0), by simp [g]⟩
    have h_loc_12483 : siegel_uniformization_1 (exi_114 (fun o => B' o α) (fun o => Z o α)) := hU.comp (prime_condition_of_surjective g hg)
    obtain ⟨hb, -, h_loc_14671⟩ := uniform_pair_iff.1 h_loc_12483
    have h_loc_7882 : (0 : ℝ) < Q α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    have pb : thi_100 (fun o => (((B' o α + ((((Z o α).val : ℤ)) : ZMod (Q α))).val : ℤ) ≠
        ((B' o α).val : ℤ) + ((Z o α).val : ℤ))) ≤ t := by
      refine (ResidueSums.measure_lift_add_error_le hb (h_loc_14671.mono (fun _ _ h => h) (fun o o' h => by simp [h])) (b := N α) ?_).trans ?_
      · intro o
        have := ZMod.val_lt (Z o α)
        rw [abs_of_nonneg (by positivity)]
        exact_mod_cast this.le
      · rw [div_le_iff₀ h_loc_7882]; linarith [hN α]
    refine le_trans (ResidueSums.event_functional_mono ?_) (pb.trans (by linarith))
    intro o eva_108
    by_contra hcon
    apply eva_108
    have wed_100 := hcon
    simp only [exists_uniform_adjoint_residual_bound, valuation_of_directional_difference]
    rw [hX1, wed_100, hDs, hX2]
    congr 1
    push_cast
    ring_nf


theorem small_error_scale_estimate_1 {T T₃ M e₂ τ : ℝ} (c c₂ c' : ℕ) (hc : 8 * c₂ + 40 ≤ c) (hc' : 8 * c₂ + 40 ≤ c')
    (hT : 100 ≤ T) (h_arg_6909 : 0 ≤ T₃) (hT₃ : T₃ ≤ 2 * T) (hM : M ≤ T) (he0 : 0 ≤ e₂)
    (he : e₂ ≤ (T ^ c')⁻¹) (h_le_4907 : 0 ≤ τ) (hτ : τ ≤ (T ^ c)⁻¹) :
    √M * (50 * e₂ + 4 * exists_uniform_approximation_exponent ((T ^ c)⁻¹ + τ) T₃) +
      M * (20 * e₂ + 20 * exists_uniform_approximation_exponent (2 * (4 * (T ^ c)⁻¹) + 2 * τ) T₃) ≤ (T ^ c₂)⁻¹ := by
  have pol_110 : (1:ℝ) ≤ T := by linarith
  have adj_101 : (0:ℝ) < T := by linarith
  have pairing_neg_left : ∀ a b : ℝ, 0 ≤ exists_uniform_approximation_exponent a b := fun a b => Real.sqrt_nonneg _
  set P : ℝ := T ^ (c₂ + 3) with hP
  have hP1 : 1 ≤ P := one_le_pow₀ pol_110
  have hP0 : 0 < P := by linarith
  set s : ℝ := P⁻¹ with hs
  have hs0 : 0 < s := inv_pos.2 hP0
  have hs1 : s ≤ 1 := inv_le_one_of_one_le₀ hP1
  set y : ℝ := (T ^ c)⁻¹ with hy
  have hy0 : 0 ≤ y := by positivity
  have hme_102 : P ^ 4 * T ^ 28 ≤ T ^ c := by
    rw [hP, ← pow_mul, ← pow_add]
    exact pow_le_pow_right₀ pol_110 (by omega)
  have h_loc_21472 : (405:ℝ) ≤ T ^ 28 := by
    calc (405:ℝ) ≤ 100 ^ 28 := by norm_num
      _ ≤ T ^ 28 := pow_le_pow_left₀ (by norm_num) hT 28
  have h_le_7213 : 40 * T ^ 2 ≤ T ^ c := by
    have h3 : 40 * T ^ 2 ≤ T ^ 3 := by nlinarith [pow_pos adj_101 2]
    exact h3.trans (pow_le_pow_right₀ pol_110 (by omega))
  have h_loc_22316 : 10 * y ≤ 2 * (s / 3) ^ 4 := by
    have h1 : y ≤ (P ^ 4 * T ^ 28)⁻¹ := inv_anti₀ (by positivity) hme_102
    have h2 : 10 * (P ^ 4 * T ^ 28)⁻¹ ≤ 2 * (s / 3) ^ 4 := by
      have ha : 0 < (P ^ 4)⁻¹ := by positivity
      have hb : (T ^ 28)⁻¹ ≤ 1 / 405 := by rw [one_div]; exact inv_anti₀ (by norm_num) h_loc_21472
      have e1 : (P ^ 4 * T ^ 28)⁻¹ = (P ^ 4)⁻¹ * (T ^ 28)⁻¹ := mul_inv _ _
      have e2 : (s / 3) ^ 4 = (P ^ 4)⁻¹ / 81 := by rw [hs, div_pow, inv_pow]; norm_num
      rw [e1, e2]
      nlinarith
    linarith
  have hyT : 10 * y * T₃ ^ 2 ≤ 1 := by
    have h1 : y ≤ (40 * T ^ 2)⁻¹ := inv_anti₀ (by positivity) h_le_7213
    have h2 : T₃ ^ 2 ≤ 4 * T ^ 2 := by nlinarith
    have h3 : y * (40 * T ^ 2) ≤ 1 := by
      calc y * (40 * T ^ 2) ≤ (40 * T ^ 2)⁻¹ * (40 * T ^ 2) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = 1 := inv_mul_cancel₀ (by positivity)
    nlinarith
  have key : ∀ x : ℝ, 0 ≤ x → x ≤ 10 * y → exists_uniform_approximation_exponent x T₃ ≤ s := by
    intro x hx0 hx
    have h4 : x ≤ 2 * (s / 3) ^ 4 := hx.trans h_loc_22316
    have hxh : x ≤ 1 / 2 := by
      have : (s / 3) ^ 4 ≤ (1 / 3) ^ 4 := pow_le_pow_left₀ (by positivity) (by linarith) 4
      norm_num at this
      linarith
    have h_loc_6446 : x * T₃ ≤ √x := by
      have hx2 : x * T₃ ^ 2 ≤ 1 :=
        (mul_le_mul_of_nonneg_right hx (sq_nonneg T₃)).trans hyT
      have hsq : √x * T₃ ≤ 1 := by
        have e : √x * T₃ = √(x * T₃ ^ 2) := by rw [Real.sqrt_mul hx0, Real.sqrt_sq h_arg_6909]
        rw [e]
        calc √(x * T₃ ^ 2) ≤ √1 := Real.sqrt_le_sqrt hx2
          _ = 1 := Real.sqrt_one
      calc x * T₃ = √x * (√x * T₃) := by rw [← mul_assoc, Real.mul_self_sqrt hx0]
        _ ≤ √x * 1 := mul_le_mul_of_nonneg_left hsq (Real.sqrt_nonneg _)
        _ = √x := mul_one _
    have := com_125.approximation_exponent_le hx0 (by positivity : 0 ≤ s / 3) hxh h4 h_loc_6446
    linarith
  have hf1 := key (y + τ) (by positivity) (by linarith)
  have hf2 := key (2 * (4 * y) + 2 * τ) (by positivity) (by linarith)
  have uniform_points_of_dehomogenization : e₂ ≤ s := he.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ pol_110 (by omega)))
  have h_mem_1607 : √M ≤ T := by
    calc √M ≤ √T := Real.sqrt_le_sqrt hM
      _ ≤ √(T ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = T := Real.sqrt_sq adj_101.le
  have hA : 0 ≤ 50 * e₂ + 4 * exists_uniform_approximation_exponent (y + τ) T₃ := by have := pairing_neg_left (y + τ) T₃; positivity
  have hB : 0 ≤ 20 * e₂ + 20 * exists_uniform_approximation_exponent (2 * (4 * y) + 2 * τ) T₃ := by
    have := pairing_neg_left (2 * (4 * y) + 2 * τ) T₃; positivity
  have hP' : P = T ^ c₂ * T ^ 3 := by rw [hP, pow_add]
  have combined_bound_eq : 94 * T ≤ T ^ 3 := by nlinarith [pow_pos adj_101 2]
  have hc0 : 0 < (T ^ c₂)⁻¹ := by positivity
  have hfin : 94 * (T * s) ≤ (T ^ c₂)⁻¹ := by
    rw [hs, hP', mul_inv]
    have h1 : 94 * (T * (T ^ 3)⁻¹) ≤ 1 := by
      rw [← mul_assoc, ← div_eq_mul_inv, div_le_one (by positivity)]; exact combined_bound_eq
    calc 94 * (T * ((T ^ c₂)⁻¹ * (T ^ 3)⁻¹)) = (T ^ c₂)⁻¹ * (94 * (T * (T ^ 3)⁻¹)) := by ring
      _ ≤ (T ^ c₂)⁻¹ * 1 := mul_le_mul_of_nonneg_left h1 hc0.le
      _ = (T ^ c₂)⁻¹ := mul_one _
  calc √M * (50 * e₂ + 4 * exists_uniform_approximation_exponent (y + τ) T₃) + M * (20 * e₂ + 20 * exists_uniform_approximation_exponent (2 * (4 * y) + 2 * τ) T₃)
      ≤ T * (50 * s + 4 * s) + T * (20 * s + 20 * s) :=
        add_le_add (mul_le_mul h_mem_1607 (by linarith) hA adj_101.le) (mul_le_mul hM (by linarith) hB adj_101.le)
    _ = 94 * (T * s) := by ring
    _ ≤ (T ^ c₂)⁻¹ := hfin


end ExtendedRiemannHypothesis_1.CyclicMeasure
