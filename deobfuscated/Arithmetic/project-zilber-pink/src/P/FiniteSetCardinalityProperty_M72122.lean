import Mathlib
import P.AdjointOrbitApproximation_M06423
set_option autoImplicit false

noncomputable section
namespace finite_scale_index.polynomial_differentiation_condition_1
open Matrix Complex
open Metric Filter Topology
open scoped ComplexOrder

theorem exists_nonzero_prod_dot {r : ℕ} {G : Type} [Fintype G] (w : G → complex_coordinate_condition r ℂ) (hw : ∀ g, w g ≠ 0) :
    ∃ b : complex_coordinate_condition r ℂ, ∏ g, b ⬝ᵥ w g ≠ 0 := by
  classical
  let Q : MvPolynomial (Fin r) ℂ := ∏ g, ∑ i, MvPolynomial.X i * MvPolynomial.C (w g i)
  have key : ∀ (g : G) (b : complex_coordinate_condition r ℂ),
      MvPolynomial.eval b (∑ i, MvPolynomial.X i * MvPolynomial.C (w g i)) = b ⬝ᵥ w g := by
    intro g b
    simp [dotProduct]
  have hQe : ∀ b, MvPolynomial.eval b Q = ∏ g, b ⬝ᵥ w g := by
    intro b
    simp only [Q, map_prod, key]
  have hQ : Q ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro g _ h
    have := congrArg (MvPolynomial.eval (star (w g))) h
    rw [key, map_zero] at this
    exact hw g (dotProduct_star_self_eq_zero.mp this)
  by_contra hcon
  push_neg at hcon
  apply hQ
  apply MvPolynomial.funext
  intro b
  rw [hQe, hcon b, map_zero]

theorem finite_set_cardinality_property : norm_power_le_sum_of_linear_products := by
  intro r G _ A hA
  classical
  by_cases hG : Fintype.card G = 0
  · refine ⟨{0}, 1, fun x => ?_⟩
    haveI : IsEmpty G := Fintype.card_eq_zero_iff.mp hG
    simp [hG]
  set P : complex_coordinate_condition r ℂ → complex_coordinate_condition r ℂ → ℂ := fun b x => ∏ g, b ⬝ᵥ A g *ᵥ x with hP
  have hPc : ∀ b, Continuous (P b) := by
    intro b
    simp only [hP]
    fun_prop
  have h_ne_165 : ∀ x : complex_coordinate_condition r ℂ, x ≠ 0 → ∃ b, P b x ≠ 0 := by
    intro x hx
    exact exists_nonzero_prod_dot (fun g => A g *ᵥ x) (fun g h => hx (Matrix.eq_zero_of_mulVec_eq_zero (hA g) h))
  have hSc : IsCompact (sphere (0 : complex_coordinate_condition r ℂ) 1) := isCompact_sphere 0 1
  have hcov : sphere (0 : complex_coordinate_condition r ℂ) 1 ⊆ ⋃ b, {x | P b x ≠ 0} := by
    intro x hx
    have hx0 : x ≠ 0 := by
      rintro rfl
      simp at hx
    obtain ⟨b, hb⟩ := h_ne_165 x hx0
    exact Set.mem_iUnion.mpr ⟨b, hb⟩
  obtain ⟨t, ht⟩ := hSc.elim_finite_subcover (fun b => {x | P b x ≠ 0})
    (fun b => isOpen_ne_fun (hPc b) continuous_const) hcov
  set f : complex_coordinate_condition r ℂ → ℝ := fun x => ∑ b ∈ t, ‖P b x‖ with hf
  have hfc : Continuous f := by
    simp only [hf]
    exact continuous_finset_sum _ fun b _ => (hPc b).norm
  have h_loc_15643 : ∀ u ∈ sphere (0 : complex_coordinate_condition r ℂ) 1, 0 < f u := by
    intro u hu
    have := ht hu
    simp only [Set.mem_iUnion, Set.mem_setOf_eq] at this
    obtain ⟨b, hbt, hb⟩ := this
    calc (0 : ℝ) < ‖P b u‖ := norm_pos_iff.mpr hb
      _ ≤ f u := Finset.single_le_sum (f := fun b => ‖P b u‖) (fun _ _ => norm_nonneg _) hbt
  obtain ⟨m, hm, hmf⟩ : ∃ m : ℝ, 0 < m ∧ ∀ u ∈ sphere (0 : complex_coordinate_condition r ℂ) 1, m ≤ f u := by
    rcases (sphere (0 : complex_coordinate_condition r ℂ) 1).eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, by simp [h]⟩
    · obtain ⟨u₀, h_mem_1062, stable_subspace_of_commuting_span⟩ := hSc.exists_isMinOn h hfc.continuousOn
      exact ⟨f u₀, h_loc_15643 u₀ h_mem_1062, fun u hu => stable_subspace_of_commuting_span hu⟩
  refine ⟨t, 1 / m, fun x => ?_⟩
  show ‖x‖ ^ Fintype.card G ≤ 1 / m * f x
  by_cases hx : x = 0
  · subst hx
    rw [norm_zero, zero_pow hG]
    exact mul_nonneg (one_div_nonneg.mpr hm.le) (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  set c : ℂ := (‖x‖ : ℂ) with h_arg_12545
  have hc : c ≠ 0 := by
    rw [h_arg_12545]; exact_mod_cast hxn.ne'
  have uniform_point_valuation_bound : ‖c‖ = ‖x‖ := by
    rw [h_arg_12545, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hxn]
  set u := c⁻¹ • x with h_arg_9824
  have hu : u ∈ sphere (0 : complex_coordinate_condition r ℂ) 1 := by
    rw [mem_sphere_zero_iff_norm, h_arg_9824, norm_smul, norm_inv, uniform_point_valuation_bound, inv_mul_cancel₀ hxn.ne']
  have hxu : x = c • u := by
    rw [h_arg_9824, smul_inv_smul₀ hc]
  have h_loc_15897 : ∀ b, P b x = c ^ Fintype.card G * P b u := by
    intro b
    rw [hxu]
    simp only [hP, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ]
  have hfx : f x = ‖x‖ ^ Fintype.card G * f u := by
    simp only [hf, h_loc_15897, norm_mul, norm_pow, uniform_point_valuation_bound, Finset.mul_sum]
  rw [hfx]
  have h1 := hmf u hu
  have hk : 0 < ‖x‖ ^ Fintype.card G := pow_pos hxn _
  calc ‖x‖ ^ Fintype.card G = 1 / m * (‖x‖ ^ Fintype.card G * m) := by field_simp
    _ ≤ 1 / m * (‖x‖ ^ Fintype.card G * f u) := by gcongr

end finite_scale_index.polynomial_differentiation_condition_1
