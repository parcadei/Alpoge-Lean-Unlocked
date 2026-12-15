import Mathlib
import P.ExistsSymplecticActionWithShift_M65277

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace SiegelGeometry.holds_for_admissible_forms

private theorem residue_weighted_subobject_option_equiv_left {d : Type} (Q : MvPolynomial (Option d) ℂ) (w : d → ℂ) (y : ℂ) :
    residue_weighted_subobject (MvPolynomial.optionEquivLeft ℂ d Q) w y = MvPolynomial.eval (fun o => o.elim y w) Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [residue_weighted_subobject, MvPolynomial.optionEquivLeft_C]
  | add p q hp hq => simp only [residue_weighted_subobject, map_add, Polynomial.map_add, Polynomial.eval_add] at *; rw [hp, hq]
  | mul_X p i hp =>
    simp only [residue_weighted_subobject, map_mul, Polynomial.map_mul, Polynomial.eval_mul] at *
    rw [hp]
    cases i <;> simp [MvPolynomial.optionEquivLeft_X_none, MvPolynomial.optionEquivLeft_X_some]

private theorem has_deriv_at_polynomial_eval {σ : Type} [Fintype σ] (p : MvPolynomial σ ℂ) {v : ℂ → σ → ℂ}
    {v' : σ → ℂ} {t₀ : ℂ} (wed_100 : ∀ j, HasDerivAt (fun t => v t j) (v' j) t₀) :
    HasDerivAt (fun t => MvPolynomial.eval (v t) p)
      (∑ j, v' j * MvPolynomial.eval (v t₀) (MvPolynomial.pderiv j p)) t₀ := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simpa using hasDerivAt_const t₀ a
  | add p q hp hq =>
    simp only [map_add, mul_add, Finset.sum_add_distrib]
    exact hp.add hq
  | mul_X p i hp =>
    convert hp.mul (wed_100 i) using 1
    · ext t; simp
    · simp only [Derivation.leibniz, MvPolynomial.pderiv_X, smul_eq_mul, map_add, map_mul, mul_add,
        Finset.sum_add_distrib, Finset.sum_mul, MvPolynomial.eval_X]
      rw [add_comm]
      congr 1
      · refine Finset.sum_congr rfl fun j _ => ?_
        ring
      · simp [Pi.single_apply, mul_comm]

private theorem residue_derivative_relation {d : Type} (P : Polynomial (MvPolynomial d ℂ)) (w : d → ℂ) (y : ℂ) :
    HasDerivAt (fun y => residue_weighted_subobject P w y) (residue_weighted_subobject (Polynomial.derivative P) w y) y := by
  simpa [residue_weighted_subobject, Polynomial.derivative_map] using (P.map (MvPolynomial.eval w)).hasDerivAt y

private theorem residue_vanishing_transfer {d : Type} {P R : Polynomial (MvPolynomial d ℂ)} {n : ℕ}
    (hn : 0 < n) (h : P ∣ R ^ n) {w : d → ℂ} {y : ℂ} (hP : residue_weighted_subobject P w y = 0) : residue_weighted_subobject R w y = 0 := by
  obtain ⟨c, hc⟩ := h
  have h1 : residue_weighted_subobject (R ^ n) w y = 0 := by
    simp only [hc, residue_weighted_subobject, Polynomial.map_mul, Polynomial.eval_mul]
    exact mul_eq_zero_of_left hP _
  have h2 : residue_weighted_subobject (R ^ n) w y = residue_weighted_subobject R w y ^ n := by simp [residue_weighted_subobject, Polynomial.map_pow, Polynomial.eval_pow]
  exact (pow_eq_zero_iff hn.ne').mp (h2 ▸ h1)

private theorem residue_product_derivative_identity {d : Type} {P u v : Polynomial (MvPolynomial d ℂ)} {h : MvPolynomial d ℂ}
    (huv : u * P + v * Polynomial.derivative P = Polynomial.C h) {w : d → ℂ} {y : ℂ} (hP : residue_weighted_subobject P w y = 0) :
    residue_weighted_subobject v w y * residue_weighted_subobject (Polynomial.derivative P) w y = MvPolynomial.eval w h := by
  have := congrArg (fun R => residue_weighted_subobject R w y) huv
  simp only [residue_weighted_subobject, Polynomial.map_add, Polynomial.map_mul, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.map_C, Polynomial.eval_C] at this hP
  simp only [hP, mul_zero, zero_add] at this
  exact this

private theorem eval_pderiv_none {d : Type} [Fintype d] (Q : MvPolynomial (Option d) ℂ) (w : d → ℂ) (y : ℂ) :
    MvPolynomial.eval (fun o => o.elim y w) (MvPolynomial.pderiv none Q) =
      residue_weighted_subobject (Polynomial.derivative (MvPolynomial.optionEquivLeft ℂ d Q)) w y := by
  classical
  have h1 := has_deriv_at_polynomial_eval Q (v := fun t o => o.elim (y + t) w) (v' := fun o => o.elim 1 0)
    (t₀ := 0) fun o => by
      cases o
      · simpa using (hasDerivAt_id (0 : ℂ)).const_add y
      · simpa using hasDerivAt_const (0 : ℂ) _
  have h2 : HasDerivAt (fun t => residue_weighted_subobject (MvPolynomial.optionEquivLeft ℂ d Q) w (y + t))
      (residue_weighted_subobject (Polynomial.derivative (MvPolynomial.optionEquivLeft ℂ d Q)) w y) 0 :=
    HasDerivAt.comp_const_add y 0 (by simpa using residue_derivative_relation _ w y)
  simp only [residue_weighted_subobject_option_equiv_left] at h2
  have := h1.unique h2
  simpa [Fintype.sum_option] using this

private theorem analytic_on_domain_fderiv_apply (n0 : is_compatible_lie_extension) (polynomial_compatibility_14 : symplectic_action_continuity_condition) {d : Type} [Fintype d] {D : Set (d → ℂ)}
    {φ : (d → ℂ) → ℂ} (z : d → ℂ) (hD : IsOpen D) (hφ : AnalyticOnNhd ℂ φ D) (hN : analytic_on_domain D φ) :
    analytic_on_domain D fun w => fderiv ℂ φ w z := by
  classical
  obtain ⟨P, hP0, hP⟩ := hN
  obtain ⟨Q, hQ⟩ := polynomial_compatibility_14 d Unit (fun _ => P) fun _ => hP0
  obtain ⟨n, hn, hdvd⟩ := hQ ()
  obtain ⟨u, v, huv⟩ := Q.sep ()
  have hR : ∀ w ∈ D, residue_weighted_subobject (Q.P ()) w (φ w) = 0 := fun w hw => residue_vanishing_transfer hn hdvd (hP w hw)
  set ArithmeticProjectorData := (MvPolynomial.optionEquivLeft ℂ d).symm (Q.P ())
  have h_loc_7742 : MvPolynomial.optionEquivLeft ℂ d ArithmeticProjectorData = Q.P () := AlgEquiv.apply_symm_apply _ _
  set S : MvPolynomial (Option d) ℂ := -((MvPolynomial.optionEquivLeft ℂ d).symm v *
    ∑ i, MvPolynomial.C (z i) * MvPolynomial.pderiv (some i) ArithmeticProjectorData)
  have key : ∀ w ∈ D, MvPolynomial.eval w Q.h * fderiv ℂ φ w z =
      MvPolynomial.eval (fun o => o.elim (φ w) w) S := by
    intro w hw
    have h_loc_17868 : HasDerivAt (fun t : ℂ => w + t • z) z 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).smul_const z).const_add w
    have hf : HasDerivAt (fun t : ℂ => φ (w + t • z)) (fderiv ℂ φ w z) 0 :=
      (hφ w hw).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 h_loc_17868 (by simp)
    have h_loc_18213 : ∀ o : Option d, HasDerivAt (fun t : ℂ => o.elim (φ (w + t • z)) (w + t • z))
        (o.elim (fderiv ℂ φ w z) z) 0 := by
      intro o
      cases o with
      | none => exact hf
      | some i => simpa using ((hasDerivAt_id (0 : ℂ)).mul_const (z i)).const_add (w i)
    have hD' : ∀ᶠ t in 𝓝 (0 : ℂ), w + t • z ∈ D :=
      h_loc_17868.continuousAt.preimage_mem_nhds (by simpa using hD.mem_nhds hw)
    have h0 : HasDerivAt (fun t : ℂ =>
        MvPolynomial.eval (fun o => o.elim (φ (w + t • z)) (w + t • z)) ArithmeticProjectorData) 0 0 :=
      (hasDerivAt_const (0 : ℂ) (0 : ℂ)).congr_of_eventuallyEq (hD'.mono fun t ht => by
        simp only
        rw [← residue_weighted_subobject_option_equiv_left, h_loc_7742]
        exact hR _ ht)
    have has_deriv_at_radial_eval := (has_deriv_at_polynomial_eval ArithmeticProjectorData h_loc_18213).unique h0
    simp only [Fintype.sum_option, Option.elim_none, Option.elim_some, zero_smul, add_zero] at has_deriv_at_radial_eval
    rw [eval_pderiv_none, h_loc_7742] at has_deriv_at_radial_eval
    rw [← residue_product_derivative_identity huv (hR w hw)]
    have wed_100 : MvPolynomial.eval (fun o => o.elim (φ w) w) ((MvPolynomial.optionEquivLeft ℂ d).symm v) =
        residue_weighted_subobject v w (φ w) := by
      rw [← residue_weighted_subobject_option_equiv_left, AlgEquiv.apply_symm_apply]
    simp only [S, map_neg, map_mul, map_sum, MvPolynomial.eval_C, wed_100]
    linear_combination residue_weighted_subobject v w (φ w) * has_deriv_at_radial_eval
  have hχ : ∀ o : Option d, has_polynomial_relation_on D id fun w => o.elim (φ w) w := by
    intro o
    cases o with
    | none => exact ⟨P, hP0, hP⟩
    | some i => simpa using (n0 (d → ℂ) d D id).2.1 (MvPolynomial.X i)
  obtain ⟨T, adj_101, hT⟩ := (n0 (d → ℂ) d D id).1 (Option d) (fun w o => o.elim (φ w) w) S hχ
  refine (n0 (d → ℂ) d D id).2.2.2.2.1 _ Q.h Q.ne ⟨T, adj_101, fun w hw => ?_⟩
  show residue_weighted_subobject T w (MvPolynomial.eval w Q.h * fderiv ℂ φ w z) = 0
  rw [key w hw]
  exact hT w hw

private theorem analytic_coordinate_fderiv (polynomial_compatibility_14 : symplectic_action_continuity_condition) {d1 d2 : Type} [Fintype d1] [Fintype d2]
    {D : Set (d1 ⊕ d2 → ℂ)} {φ : (d1 ⊕ d2 → ℂ) → ℂ} (hD : IsOpen D) (hφ : AnalyticOnNhd ℂ φ D)
    (hA : has_polynomial_relation_on D (fun w i => w (.inl i)) φ) (z : d1 ⊕ d2 → ℂ) (hz : ∀ i, z (.inl i) = 0) :
    ∀ w ∈ D, fderiv ℂ φ w z = 0 := by
  classical
  obtain ⟨P, hP0, hP⟩ := hA
  obtain ⟨Q, hQ⟩ := polynomial_compatibility_14 d1 Unit (fun _ => P) fun _ => hP0
  obtain ⟨n, hn, hdvd⟩ := hQ ()
  obtain ⟨u, v, huv⟩ := Q.sep ()
  have hR : ∀ w ∈ D, residue_weighted_subobject (Q.P ()) (fun i => w (.inl i)) (φ w) = 0 := fun w hw =>
    residue_vanishing_transfer hn hdvd (hP w hw)
  have house_zero_2 : ∀ w ∈ D, MvPolynomial.eval (fun i => w (.inl i)) Q.h * fderiv ℂ φ w z = 0 := by
    intro w hw
    have h_loc_17868 : HasDerivAt (fun t : ℂ => w + t • z) z 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).smul_const z).const_add w
    have hf : HasDerivAt (fun t : ℂ => φ (w + t • z)) (fderiv ℂ φ w z) 0 :=
      (hφ w hw).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 h_loc_17868 (by simp)
    have hg := (residue_derivative_relation (Q.P ()) (fun i => w (.inl i)) (φ w)).comp_of_eq 0 hf (by simp)
    have hD' : ∀ᶠ t in 𝓝 (0 : ℂ), w + t • z ∈ D :=
      h_loc_17868.continuousAt.preimage_mem_nhds (by simpa using hD.mem_nhds hw)
    have h0 := hg.unique ((hasDerivAt_const (0 : ℂ) (0 : ℂ)).congr_of_eventuallyEq (hD'.mono fun t ht => by
      have hw' : (fun i => (w + t • z) (.inl i)) = fun i => w (.inl i) := by
        ext i
        simp [hz]
      have := hR _ ht
      rw [hw'] at this
      exact this))
    rw [← residue_product_derivative_identity huv (hR w hw), mul_assoc, h0, mul_zero]
  intro w hw
  obtain ⟨x, hx⟩ : ∃ x, MvPolynomial.eval x Q.h ≠ 0 := by
    by_contra! H
    exact Q.ne (MvPolynomial.funext fun x => by simp [H x])
  set c : d1 ⊕ d2 → ℂ := Sum.elim (x - fun i => w (.inl i)) 0
  set g : ℂ → ℂ := fun t => MvPolynomial.eval (fun i => (w + t • c) (.inl i)) Q.h
  have hg1 : g 1 ≠ 0 := by simpa [g, c] using hx
  have hgd : Differentiable ℂ g := fun t =>
    (has_deriv_at_polynomial_eval Q.h (v' := fun i => c (.inl i)) (t₀ := t) fun i => by
      simpa using ((hasDerivAt_id t).mul_const (c (.inl i))).const_add (w (.inl i))).differentiableAt
  rcases (hgd.analyticAt 0).eventually_eq_zero_or_eventually_ne_zero with h | h
  · have hgu : AnalyticOnNhd ℂ g Set.univ := fun t _ => hgd.analyticAt t
    exact absurd (hgu.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
      (Set.mem_univ 0) h (Set.mem_univ 1)) hg1
  · have hlc : Continuous fun t : ℂ => w + t • c := by fun_prop
    have hD' : ∀ᶠ t in 𝓝 (0 : ℂ), w + t • c ∈ D :=
      hlc.continuousAt.preimage_mem_nhds (by simpa using hD.mem_nhds hw)
    have hψ : ContinuousAt (fun w' => fderiv ℂ φ w' z) w :=
      (hφ.fderiv w hw).continuousAt.clm_apply continuousAt_const
    have hc0 : ContinuousAt (fun t : ℂ => fderiv ℂ φ (w + t • c) z) 0 :=
      hψ.comp_of_eq hlc.continuousAt (by simp)
    have ht := hc0.tendsto
    simp only [zero_smul, add_zero] at ht
    have exi_115 : ∀ᶠ t in 𝓝[≠] (0 : ℂ), fderiv ℂ φ (w + t • c) z = 0 := by
      filter_upwards [h, nhdsWithin_le_nhds hD'] with t hgt h_loc_6324
      exact (mul_eq_zero.mp (house_zero_2 _ h_loc_6324)).resolve_left hgt
    exact tendsto_nhds_unique (tendsto_nhdsWithin_of_tendsto_nhds ht)
      (tendsto_const_nhds.congr' (exi_115.mono fun t ht => ht.symm))

theorem analytic_differential_continuity : analytic_continuity_bound_3 := by
  intro n0 polynomial_compatibility_14
  refine ⟨fun d _ D φ z hD hφ hN => analytic_on_domain_fderiv_apply n0 polynomial_compatibility_14 z hD hφ hN, ?_⟩
  intro d1 d2 _ _ D φ hD hφ hA w hw z hz
  exact analytic_coordinate_fderiv polynomial_compatibility_14 hD hφ hA z hz w hw

end SiegelGeometry.holds_for_admissible_forms
