module
public import P.DistLeOfRareResidueError_M61427
import all P.LiftDifferentialSumEq_M01697
import all P.FourierCoefficientsVanish_M12460
import all P.MdifferentiableModularDiscriminant_M46191
import P.DetMapIntCastReal_M66847
import P.ExistsNormalizedKernelExpansion_M98406

@[expose] public section

open Corollaries_1 UpperHalfPlane Matrix Real Function.Periodic
open scoped MatrixGroups Manifold

namespace PrimeValuations.E

abbrev BranchedFiberData (p : ℕ) := Option (ZMod p)

variable {p : ℕ} [Fact p.Prime]

def fiber_representative : BranchedFiberData p → Fin 2 → ZMod p
  | none => ![1, 0]
  | some κ => ![-κ, 1]

def chart_fiber (v : Fin 2 → ZMod p) : BranchedFiberData p := if v 1 = 0 then none else some (-v 0 / v 1)

def transform_fiber (G : residue_ring_mod_nat p) (l : BranchedFiberData p) : BranchedFiberData p := chart_fiber (G *ᵥ fiber_representative l)

noncomputable def hecke_discriminant_branch : BranchedFiberData p → ℍ → ℂ
  | none, τ => ModularForm.discriminant (ofComplex ((p : ℂ) * τ))
  | some κ, τ => ModularForm.discriminant (ofComplex (((τ : ℂ) + (κ.val : ℂ)) / p))

def branched_fiber_index (l : BranchedFiberData p) : ℕ := if l = none then p ^ 2 else 1

noncomputable def branched_fiber_value (l : BranchedFiberData p) (τ : ℍ) : ℂ :=
  (p : ℂ) ^ (if l = none then 12 else 0) * hecke_discriminant_branch l τ / ModularForm.discriminant τ

def localized_weight_function : BranchedFiberData p → residue_ring_mod_nat p
  | none => !![1, 0; 0, 1]
  | some κ => !![-κ, -1; 1, 0]

theorem fiber_representative_ne_zero (l : BranchedFiberData p) : fiber_representative l ≠ 0 := by
  cases l with
  | none => exact fun h => by simpa [fiber_representative] using congrFun h 0
  | some κ => exact fun h => by simpa [fiber_representative] using congrFun h 1

@[simp] theorem chart_fiber_section (l : BranchedFiberData p) : chart_fiber (fiber_representative l) = l := by
  cases l <;> simp [chart_fiber, fiber_representative]

theorem chart_fiber_smul {k : ZMod p} (hk : k ≠ 0) (v : Fin 2 → ZMod p) : chart_fiber (k • v) = chart_fiber v := by
  simp only [chart_fiber, Pi.smul_apply, smul_eq_mul, mul_eq_zero, hk, false_or]
  split_ifs with h
  · rfl
  · congr 1
    field_simp

theorem exists_smul_fiber_representative {v : Fin 2 → ZMod p} (wed_100 : v ≠ 0) : ∃ k : ZMod p, k ≠ 0 ∧ v = k • fiber_representative (chart_fiber v) := by
  unfold chart_fiber
  split_ifs with h
  · refine ⟨v 0, fun h0 => wed_100 ?_, ?_⟩ <;> ext i <;> fin_cases i <;> simp [fiber_representative, *]
  · refine ⟨v 1, h, ?_⟩
    ext i
    fin_cases i
    · simp [fiber_representative]
      field_simp
    · simp [fiber_representative]

theorem exists_projective_action_scalar {G : residue_ring_mod_nat p} (hG : G.det ≠ 0) (l : BranchedFiberData p) :
    ∃ k : ZMod p, k ≠ 0 ∧ G *ᵥ fiber_representative l = k • fiber_representative (transform_fiber G l) :=
  exists_smul_fiber_representative fun h => fiber_representative_ne_zero l (Matrix.eq_zero_of_mulVec_eq_zero hG h)

theorem fiber_action_mul (G : residue_ring_mod_nat p) {G' : residue_ring_mod_nat p} (hG : G'.det ≠ 0) (l : BranchedFiberData p) :
    transform_fiber (G * G') l = transform_fiber G (transform_fiber G' l) := by
  obtain ⟨k, hk, e⟩ := exists_projective_action_scalar hG l
  rw [transform_fiber, ← mulVec_mulVec, e, mulVec_smul, chart_fiber_smul hk]
  rfl

@[simp] theorem fiber_action_one (l : BranchedFiberData p) : transform_fiber 1 l = l := by simp [transform_fiber]

theorem bijective_fiber_action_of_det_ne_zero {G : residue_ring_mod_nat p} (hG : G.det ≠ 0) : Function.Bijective (transform_fiber G) := by
  refine Finite.injective_iff_bijective.1 (Function.LeftInverse.injective (g := transform_fiber G⁻¹) fun l => ?_)
  rw [← fiber_action_mul _ hG, nonsing_inv_mul _ hG.isUnit, fiber_action_one]

theorem diagonal_action_on_branched_fiber {s : ZMod p} (hs : s ≠ 0) (l : BranchedFiberData p) : transform_fiber !![1, 0; 0, s⁻¹] l = l.map (s * ·) := by
  cases l <;> simp [transform_fiber, chart_fiber, fiber_representative, hs, mul_comm]

theorem det_localized_weight (l : BranchedFiberData p) : (localized_weight_function l).det = 1 := by cases l <;> simp [localized_weight_function, det_fin_two]

theorem localized_weight_zero_1 (l : BranchedFiberData p) : (fun i => localized_weight_function l i 0) = fiber_representative l := by
  cases l <;> ext i <;> fin_cases i <;> simp [localized_weight_function, fiber_representative]

theorem chart_fiber_none_iff (v : Fin 2 → ZMod p) : chart_fiber v = none ↔ v 1 = 0 := by simp [chart_fiber]

theorem residue_modular_function_one (ψ : residue_ring_mod_nat p) : residue_modular_function 1 ψ = hecke_discriminant_branch (chart_fiber fun i => ψ i 0) := by
  funext τ
  unfold residue_modular_function chart_fiber
  split_ifs <;> first | rfl | contradiction

theorem residue_index_first_column (ψ : residue_ring_mod_nat p) : prime_residue_index ψ = branched_fiber_index (chart_fiber fun i => ψ i 0) := by
  simp only [prime_residue_index, branched_fiber_index, chart_fiber_none_iff]

theorem fiber_function_eq_residue_modular_function (l : BranchedFiberData p) : hecke_discriminant_branch l = residue_modular_function 1 (localized_weight_function l) := by
  rw [residue_modular_function_one, localized_weight_zero_1, chart_fiber_section]

theorem discriminant_action_invariant (g : SL(2, ℤ)) (l : BranchedFiberData p) (τ : ℍ) : branched_fiber_value (transform_fiber (dist_le_of_rare_residue_error p g.1) l) (g • τ) = branched_fiber_value l τ := by
  have h := discriminant_ratio_transform (ψ := localized_weight_function l) (by rw [det_localized_weight]; exact one_ne_zero) g τ
  have e : (fun i => (dist_le_of_rare_residue_error p g.1 * localized_weight_function l) i 0) = dist_le_of_rare_residue_error p g.1 *ᵥ fiber_representative l := by
    rw [← localized_weight_zero_1]; rfl
  have e1 : (dist_le_of_rare_residue_error p g.1 * localized_weight_function l) 1 0 = 0 ↔ transform_fiber (dist_le_of_rare_residue_error p g.1) l = none := by
    rw [transform_fiber, chart_fiber_none_iff, ← e]
  have e2 : localized_weight_function l 1 0 = 0 ↔ l = none := by cases l <;> simp [localized_weight_function]
  rw [residue_modular_function_one, residue_modular_function_one, e, localized_weight_zero_1, chart_fiber_section] at h
  simp only [e1, e2] at h
  exact h

omit [Fact p.Prime] in
theorem discriminant_factor_ne_zero (l : BranchedFiberData p) (τ : ℍ) : hecke_discriminant_branch l τ ≠ 0 := by
  cases l <;> exact ModularForm.discriminant_ne_zero _

theorem fiber_discriminant_ne_zero (l : BranchedFiberData p) (τ : ℍ) : branched_fiber_value l τ ≠ 0 :=
  div_ne_zero (mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)) (discriminant_factor_ne_zero l τ))
    (ModularForm.discriminant_ne_zero τ)

theorem mdifferentiable_fiber_function (l : BranchedFiberData p) : MDiff (hecke_discriminant_branch l) := fiber_function_eq_residue_modular_function l ▸ mdiff_residue_modular_function_1 1 _

theorem fiber_function_q_expansion :
    ∃ V : BranchedFiberData p → PowerSeries (prime_complex_subring p),
      (∀ l, IsUnit (PowerSeries.constantCoeff (V l)) ∧ ∀ τ : ℍ,
        HasSum (fun n => ((PowerSeries.coeff n (V l) : prime_complex_subring p) : ℂ) * qParam p τ ^ n)
          (qParam p τ ^ ((p : ℤ) - branched_fiber_index l) * hecke_discriminant_branch l τ / ModularForm.discriminant τ)) ∧
      ∀ (σ : prime_complex_subring p ≃+* prime_complex_subring p) (s : ZMod p), s ≠ 0 →
        σ (prime_subring_element p) = prime_subring_element p ^ s.val → ∀ l, PowerSeries.map σ.toRingHom (V l) = V (l.map (s * ·)) := by
  obtain ⟨V, h1, h2⟩ := exists_unit_q_expansions (p := p)
  have d : ∀ l : BranchedFiberData p, (localized_weight_function l).det ≠ 0 := fun l => by rw [det_localized_weight]; exact one_ne_zero
  have k : ∀ l (τ : ℍ), HasSum (fun n => ((PowerSeries.coeff n (V (localized_weight_function l) 1) : prime_complex_subring p) : ℂ) * qParam p τ ^ n)
      (qParam p τ ^ ((p : ℤ) - branched_fiber_index l) * hecke_discriminant_branch l τ / ModularForm.discriminant τ) := fun l τ => by
    have := (h1 _ (d l) 1).2 τ
    rwa [residue_modular_function_one, residue_index_first_column, localized_weight_zero_1, chart_fiber_section] at this
  refine ⟨fun l => V (localized_weight_function l) 1, fun l => ⟨(h1 _ (d l) 1).1, k l⟩, fun σ s hs hσ l => ?_⟩
  rw [h2 σ s hs hσ _ (d l)]
  have e : (chart_fiber fun i => (!![1, 0; 0, s⁻¹] * localized_weight_function l * !![1, 0; 0, s] : residue_ring_mod_nat p) i 0) = l.map (s * ·) := by
    cases l <;> simp [chart_fiber, localized_weight_function, hs, mul_comm]
  have d' : (!![1, 0; 0, s⁻¹] * localized_weight_function l * !![1, 0; 0, s] : residue_ring_mod_nat p).det ≠ 0 := by
    rw [det_mul, det_mul, det_localized_weight]
    simp [det_fin_two_of, hs]
  ext n
  refine sub_eq_zero.1 (fourier_coefficients_vanish (h := p) (Nat.cast_pos.2 (Fact.out : p.Prime).pos)
    (d := fun n => ((PowerSeries.coeff n (V (!![1, 0; 0, s⁻¹] * localized_weight_function l * !![1, 0; 0, s]) 1) : prime_complex_subring p) : ℂ) -
      ((PowerSeries.coeff n (V (localized_weight_function (l.map (s * ·))) 1) : prime_complex_subring p) : ℂ)) (fun τ => ?_) n)
  have := ((h1 _ d' 1).2 τ).sub (k (l.map (s * ·)) τ)
  rw [residue_modular_function_one, residue_index_first_column, e, sub_self] at this
  simpa only [sub_mul] using this

theorem exp_torsion_sum_formula (e : ℕ × ZMod p → ℤ) (w : BranchedFiberData p → ℤ) (c₀ : ℤ) (hw : ∀ l, (p : ℤ) ∣ w l)
    (he : ∀ x, e x = if (x.1 : ZMod p) + 1 = 0 ∧ x.2 = 0 then c₀ else w (chart_fiber ![x.2, -((x.1 : ZMod p) + 1)])) (τ : ℍ) :
    Complex.exp (24 * ∑' x : ℕ × ZMod p, (e x : ℂ) * Complex.log (1 - ZMod.stdAddChar x.2 * qParam p τ ^ (x.1 + 1))) =
      (∏ l, (hecke_discriminant_branch l τ / qParam p τ ^ branched_fiber_index l) ^ w l) *
        (ModularForm.discriminant τ / qParam p τ ^ p) ^ (c₀ - ∑ l, w l) := by
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hT : ‖qParam p (τ : ℂ)‖ < 1 := norm_qParam_lt_one hp0 τ.2
  have adj_101 : qParam p (τ : ℂ) ≠ 0 := qParam_ne_zero _
  have hΔ : ModularForm.discriminant τ = qParam p (τ : ℂ) ^ p *
      (∏' n : ℕ, (1 - (qParam p (τ : ℂ) ^ p) ^ (n + 1))) ^ 24 := by
    rw [discriminant_q_product, q_param_one_eq_pow (p := p)]
  have has_fderiv_at_im_of_has_deriv_at : 0 < ((p : ℂ) * τ).im := by simpa using mul_pos hp0 τ.im_pos
  have h_cont_127 : ∀ κ : ZMod p, 0 < (((τ : ℂ) + (κ.val : ℂ)) / p).im := fun κ => by
    rw [Complex.div_natCast_im, Complex.add_im, Complex.natCast_im, add_zero]
    exact div_pos τ.2 hp0
  rw [(div_eq_iff (pow_ne_zero p adj_101)).2 (hΔ.trans (mul_comm _ _)), Fintype.prod_option, Fintype.sum_option]
  simp only [hecke_discriminant_branch, branched_fiber_index, ↓reduceIte, reduceCtorEq, discriminant_eq_q_product has_fderiv_at_im_of_has_deriv_at, discriminant_eq_q_product (h_cont_127 _),
    q_param_mul_prime, q_param_shift_div_prime, pow_one]
  generalize qParam p (τ : ℂ) = T at hT adj_101
  have hw1 : ∀ κ : ZMod p, ‖ZMod.stdAddChar κ * T‖ < 1 := fun κ => by
    rw [norm_mul, ZMod.stdAddChar_apply]
    simpa using hT
  have hw' : ‖T ^ p‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hT (Fact.out : p.Prime).ne_zero
  obtain ⟨S, hS, h_loc_15994⟩ := exists_log_sum_euler_product (p := p) hT
  have hs : HasSum (fun x : ℕ × ZMod p => (e x : ℂ) * Complex.log (1 - ZMod.stdAddChar x.2 * T ^ (x.1 + 1)))
      (w none * S + ∑ κ : ZMod p, w (some κ) * ∑' n : ℕ, Complex.log (1 - (ZMod.stdAddChar κ * T) ^ (n + 1)) +
        (c₀ - (w none + ∑ κ, w (some κ)) : ℤ) * ∑' n : ℕ, Complex.log (1 - (T ^ p) ^ (n + 1))) := by
    convert ((hS.mul_left (w none : ℂ)).add (hasSum_sum (s := Finset.univ) fun κ _ =>
      (fourier_series_identity hT κ).mul_left (w (some κ) : ℂ))).add
      ((Corollaries_1.has_sum_log_cyclotomic_product (p := p) hT).mul_left ((c₀ - (w none + ∑ κ, w (some κ)) : ℤ) : ℂ)) using 1
    funext x
    simp only [← mul_assoc, ← Finset.sum_mul, ← add_mul]
    congr 1
    rw [he x]
    generalize (x.1 : ZMod p) + 1 = a
    generalize x.2 = b
    by_cases ha : a = 0
    · by_cases hb : b = 0 <;> simp [ha, hb, chart_fiber]
    · have : ∀ κ, b = a * κ ↔ b / a = κ := fun κ => by rw [div_eq_iff ha, mul_comm]
      simp [ha, chart_fiber, this]
  have hz : ∀ κ : ZMod p, (ZMod.stdAddChar κ : ℂ) ^ w (some κ) = 1 := fun κ => by
    obtain ⟨k, hk⟩ := hw (some κ)
    rw [hk, _root_.zpow_mul, zpow_natCast, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_self,
      zero_mul, AddChar.map_zero_eq_one, _root_.one_zpow]
  have h_loc_19667 : ∀ (k : ℤ) (z : ℂ), Complex.exp (24 * (k * z)) = (Complex.exp z ^ 24) ^ k := fun k z => by
    rw [← Complex.exp_nat_mul, ← Complex.exp_int_mul]
    congr 1
    push_cast
    ring
  rw [hs.tsum_eq, mul_add, mul_add, Finset.mul_sum, Complex.exp_add, Complex.exp_add, Complex.exp_sum, h_loc_19667, h_loc_19667, h_loc_15994,
    exp_tsum_log_eq_tprod hw', mul_div_cancel_left₀ _ (pow_ne_zero _ adj_101)]
  congr 2
  refine Finset.prod_congr rfl fun κ _ => ?_
  rw [h_loc_19667, exp_tsum_log_eq_tprod (hw1 κ), mul_right_comm, mul_div_cancel_right₀ _ adj_101, mul_zpow, hz, one_mul]

end PrimeValuations.E
