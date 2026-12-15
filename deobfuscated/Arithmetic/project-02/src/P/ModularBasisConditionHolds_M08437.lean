import P.ModelLiftingPrinciples_M25476

noncomputable section

namespace w_arith.uniform_bombieri_lang

open w_arith.ValuedFieldExtensions_1

namespace modular_basis_condition_holds

open MeasureTheory Set Complex Filter Topology
open scoped ComplexConjugate

variable {n : ℕ}

lemma omit_coordinate_add_smul (l : Fin n) (w u : Fin n → ℂ) (hu : ∀ i, i ≠ l → u i = 0) (t : ℝ) :
    omit_coordinate l (w + t • u) = omit_coordinate l w := by
  unfold omit_coordinate
  refine Finset.prod_congr rfl fun i hi => ?_
  simp [hu i (Finset.ne_of_mem_erase hi)]

def D (χ : (Fin n → ℂ) → ℝ) (b h : (Fin n → ℂ) → ℂ) (u w : Fin n → ℂ) : ℂ :=
  (fderiv ℝ χ w u : ℂ) * b w * conj (h w) + (χ w : ℂ) * fderiv ℂ b w u * conj (h w) +
    (χ w : ℂ) * b w * conj (fderiv ℂ h w u)

lemma line_derivative_cutoff_product (χ : (Fin n → ℂ) → ℝ) (b h : (Fin n → ℂ) → ℂ) (u w : Fin n → ℂ)
    (hχ : DifferentiableAt ℝ χ w) (hb : DifferentiableAt ℂ b w) (hh : DifferentiableAt ℂ h w) :
    HasLineDerivAt ℝ (fun w => (χ w : ℂ) * b w * conj (h w)) (D χ b h u w) w u := by
  have h1 : HasLineDerivAt ℝ χ (fderiv ℝ χ w u) w u := hχ.hasFDerivAt.hasLineDerivAt u
  have h2 : HasLineDerivAt ℝ b (fderiv ℂ b w u) w u :=
    (hb.hasFDerivAt.restrictScalars ℝ).hasLineDerivAt u
  have h3 : HasLineDerivAt ℝ h (fderiv ℂ h w u) w u :=
    (hh.hasFDerivAt.restrictScalars ℝ).hasLineDerivAt u
  unfold HasLineDerivAt at *
  have := (h1.ofReal_comp.mul h2).mul h3.star
  convert this using 1
  · funext t; rfl
  · have hs : ∀ z : ℂ, star z = conj z := fun _ => rfl
    simp only [D, zero_smul, add_zero, Pi.mul_apply, hs]
    ring

lemma eventually_siegel_along_line {s : Set (Fin n → ℂ)} {w : Fin n → ℂ} (u : Fin n → ℂ) (hs : s ∈ 𝓝 w) :
    ∀ᶠ t in 𝓝 (0 : ℝ), w + t • u ∈ s := by
  have hc : Continuous (fun t : ℝ => w + t • u) := by fun_prop
  have := hc.tendsto 0
  simp only [zero_smul, add_zero] at this
  exact this.eventually hs

lemma compact_cutoff_derivative_bound (l : Fin n) (U C : Set (Fin n → ℂ)) (χ : (Fin n → ℂ) → ℝ)
    (b h : (Fin n → ℂ) → ℂ) (u : Fin n → ℂ) (hu : ∀ i, i ≠ l → u i = 0) (hU : IsOpen U)
    (hC : IsCompact C) (h_loc_19445 : C ⊆ U) (hχ : ContDiffOn ℝ 1 χ U) (h_le_4882 : ∀ w ∈ U \ C, χ w = 0)
    (hb : ContDiffOn ℂ 1 b U) (hh : ContDiffOn ℂ 1 h U) (w : Fin n → ℂ) :
    HasLineDerivAt ℝ (U.indicator fun w => (χ w : ℂ) * b w * conj (h w) / omit_coordinate l w)
      (U.indicator (fun w => D χ b h u w / omit_coordinate l w) w) w u := by
  unfold HasLineDerivAt
  by_cases hw : w ∈ U
  · rw [indicator_of_mem hw]
    have hn := hU.mem_nhds hw
    have hG := line_derivative_cutoff_product χ b h u w
      ((hχ.differentiableOn one_ne_zero).differentiableAt hn)
      ((hb.differentiableOn one_ne_zero).differentiableAt hn)
      ((hh.differentiableOn one_ne_zero).differentiableAt hn)
    unfold HasLineDerivAt at hG
    refine (hG.div_const (omit_coordinate l w)).congr_of_eventuallyEq ?_
    filter_upwards [eventually_siegel_along_line u hn] with t ht
    rw [indicator_of_mem ht, omit_coordinate_add_smul l w u hu]
  · rw [indicator_of_notMem hw]
    have h_loc_23529 : w ∉ C := fun h => hw (h_loc_19445 h)
    refine (hasDerivAt_const (0 : ℝ) (0 : ℂ)).congr_of_eventuallyEq ?_
    filter_upwards [eventually_siegel_along_line u (hC.isClosed.isOpen_compl.mem_nhds h_loc_23529)] with t ht
    by_cases htU : w + t • u ∈ U
    · rw [indicator_of_mem htU, h_le_4882 _ ⟨htU, ht⟩]
      simp
    · rw [indicator_of_notMem htU]

lemma smooth_cutoff_aux (U C : Set (Fin n → ℂ)) (χ : (Fin n → ℂ) → ℝ) (b h : (Fin n → ℂ) → ℂ)
    (u : Fin n → ℂ) (hU : IsOpen U) (hC : IsCompact C) (hχ : ContDiffOn ℝ 1 χ U)
    (h_le_4882 : ∀ w ∈ U \ C, χ w = 0) (hb : ContDiffOn ℂ 1 b U) (hh : ContDiffOn ℂ 1 h U) :
    ContinuousOn (D χ b h u) U ∧ ∀ w ∈ U \ C, D χ b h u w = 0 := by
  constructor
  · have h1 := (hχ.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply
      (continuousOn_const (c := u))
    have h2 := (hb.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply
      (continuousOn_const (c := u))
    have h3 := (hh.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply
      (continuousOn_const (c := u))
    have h4 := hχ.continuousOn
    have h5 := hb.continuousOn
    have abv_100 := hh.continuousOn
    unfold D
    fun_prop
  · intro w hw
    have hloc : χ =ᶠ[𝓝 w] fun _ => (0 : ℝ) := by
      filter_upwards [(hU.inter hC.isClosed.isOpen_compl).mem_nhds hw] with x hx
      exact h_le_4882 x hx
    have hd : fderiv ℝ χ w = 0 := by rw [hloc.fderiv_eq]; simp
    simp [D, hd, h_le_4882 w hw]

lemma integral_line_derivative_eq_zero (f f' : (Fin n → ℂ) → ℂ) (u : Fin n → ℂ) (hf : Integrable f)
    (hf' : Integrable f') (hd : ∀ x, HasLineDerivAt ℝ f (f' x) x u) : ∫ x, f' x = 0 := by
  have := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable (μ := volume)
    (B := ContinuousLinearMap.mul ℝ ℂ) (f := f) (f' := f') (g := fun _ => (1 : ℂ))
    (g' := fun _ => 0) (v := u) (by simpa using hf') (by simp) (by simpa using hf)
    (fun x _ => hd x) (fun x _ => by unfold HasLineDerivAt; exact hasDerivAt_const _ _)
  simpa using this.symm

end modular_basis_condition_holds

theorem modular_basis_condition_holds : parameter_control_of_graded_coefficients := by
  intro h_mem_2304 n U C χ b h l hU hC h_loc_19445 hχ h_le_4882 hb hh
  have hint : ∀ g : (Fin n → ℂ) → ℂ, ContinuousOn g U → (∀ w ∈ U \ C, g w = 0) →
      MeasureTheory.Integrable (U.indicator fun w => g w / omit_coordinate l w) := fun g hg hg0 =>
    (MeasureTheory.integrable_indicator_iff hU.measurableSet).2 (h_mem_2304 n U C g l hU hC h_loc_19445 hg hg0)
  have hF : MeasureTheory.Integrable
      (U.indicator fun w => (χ w : ℂ) * b w * starRingEnd ℂ (h w) / omit_coordinate l w) := by
    refine hint _ ?_ ?_
    · have h4 := hχ.continuousOn
      have h5 := hb.continuousOn
      have abv_100 := hh.continuousOn
      fun_prop
    · intro w hw
      simp [h_le_4882 w hw]
  have key : ∀ u : Fin n → ℂ, (∀ i, i ≠ l → u i = 0) →
      ∫ w, U.indicator (fun w => modular_basis_condition_holds.D χ b h u w / omit_coordinate l w) w = 0 := by
    intro u hu
    obtain ⟨hc, h0⟩ := modular_basis_condition_holds.smooth_cutoff_aux U C χ b h u hU hC hχ h_le_4882 hb hh
    exact modular_basis_condition_holds.integral_line_derivative_eq_zero _ _ u hF (hint _ hc h0)
      (modular_basis_condition_holds.compact_cutoff_derivative_bound l U C χ b h u hu hU hC h_loc_19445 hχ h_le_4882 hb hh)
  set e : Fin n → ℂ := Pi.single l 1 with he
  have he0 : ∀ i, i ≠ l → e i = 0 := fun i hi => by simp [he, hi]
  have h_ne_32 : ∀ i, i ≠ l → (Complex.I • e) i = 0 := fun i hi => by simp [he, hi]
  have sublattice_degree_inequalities := key e he0
  have two_mul_I_ne_zero := key (Complex.I • e) h_ne_32
  have hi1 := hint _ (modular_basis_condition_holds.smooth_cutoff_aux U C χ b h e hU hC hχ h_le_4882 hb hh).1
    (modular_basis_condition_holds.smooth_cutoff_aux U C χ b h e hU hC hχ h_le_4882 hb hh).2
  have norm_inv_two_mul_i_le_one := hint _ (modular_basis_condition_holds.smooth_cutoff_aux U C χ b h (Complex.I • e) hU hC hχ h_le_4882 hb hh).1
    (modular_basis_condition_holds.smooth_cutoff_aux U C χ b h (Complex.I • e) hU hC hχ h_le_4882 hb hh).2
  rw [← MeasureTheory.integral_indicator hU.measurableSet]
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ w, U.indicator (fun w => ((χ w : ℂ) * fderiv ℂ b w e + exists_real_invertible_intertwiner χ w e * b w) *
      starRingEnd ℂ (h w) / omit_coordinate l w) w =
      (U.indicator (fun w => modular_basis_condition_holds.D χ b h e w / omit_coordinate l w) w -
        Complex.I * U.indicator (fun w => modular_basis_condition_holds.D χ b h (Complex.I • e) w / omit_coordinate l w) w)
        / 2 := by
    intro w
    by_cases hw : w ∈ U
    · simp only [Set.indicator_of_mem hw, modular_basis_condition_holds.D, exists_real_invertible_intertwiner, map_smul, smul_eq_mul, map_mul,
        Complex.conj_I]
      linear_combination ((χ w : ℂ) * fderiv ℂ b w e * starRingEnd ℂ (h w) / omit_coordinate l w -
        (χ w : ℂ) * b w * starRingEnd ℂ (fderiv ℂ h w e) / omit_coordinate l w) / 2 * Complex.I_sq
    · simp [Set.indicator_of_notMem hw]
  simp_rw [exists_ad_nilpotent_eigenvector_of_row_pairings]
  rw [MeasureTheory.integral_div, MeasureTheory.integral_sub hi1 (norm_inv_two_mul_i_le_one.const_mul _),
    MeasureTheory.integral_const_mul, sublattice_degree_inequalities, two_mul_I_ne_zero]
  simp

end w_arith.uniform_bombieri_lang
