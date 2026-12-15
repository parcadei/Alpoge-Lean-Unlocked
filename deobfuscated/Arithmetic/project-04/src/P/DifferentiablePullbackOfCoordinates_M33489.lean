import P.ModelLiftingPrinciples_M51216

noncomputable section

open Set Filter Topology

namespace w_arith.PolynomialLinearAlgebra_1.FiltrationBreakpoints.DifferentialContinuity
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate)

variable {X : Type} {n : ℕ}

private lemma one_le_one_add_radical_bound (v : Space_1 n) : 1 ≤ 1 + exists_bounded_radical_certificate v :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => by positivity)

private lemma norm_coordinate_le_one_add_bound (v : Space_1 n) (i : Fin n) : ‖v i‖ ≤ 1 + exists_bounded_radical_certificate v := by
  have h : ‖v i‖ ^ 2 ≤ exists_bounded_radical_certificate v :=
    Finset.single_le_sum (f := fun j => ‖v j‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ i)
  nlinarith [sq_nonneg (‖v i‖ - 1), norm_nonneg (v i)]

private lemma exists_boundary_eval_norm_le (Q : MvPolynomial (Fin n) ℂ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ ξ : Space_1 n, ‖MvPolynomial.eval ξ Q‖ ≤ K * (1 + exists_bounded_radical_certificate ξ) ^ Q.totalDegree := by
  refine ⟨∑ m ∈ Q.support, ‖Q.coeff m‖, Finset.sum_nonneg fun _ _ => norm_nonneg _, fun ξ => ?_⟩
  rw [MvPolynomial.eval_eq', Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm => ?_)
  rw [norm_mul, norm_prod]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  calc ∏ i, ‖ξ i ^ m i‖ ≤ ∏ i, (1 + exists_bounded_radical_certificate ξ) ^ m i := by
        gcongr with i
        rw [norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_coordinate_le_one_add_bound ξ i) _
    _ = (1 + exists_bounded_radical_certificate ξ) ^ ∑ i, m i := Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ (1 + exists_bounded_radical_certificate ξ) ^ Q.totalDegree := by
        refine pow_le_pow_right₀ (one_le_one_add_radical_bound ξ) ?_
        have h := MvPolynomial.le_totalDegree hm
        rwa [Finsupp.sum_fintype _ _ fun _ => rfl] at h

private def polynomial_growth_in_rational_combinations (W : BoundaryClosedFlags X n) (φ : X → ℝ) : Prop :=
  ∃ (a b : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ x ∈ W.Ω,
    ‖MvPolynomial.eval (W.p x) W.Δ‖ ^ a * φ x ≤ C * (1 + exists_bounded_radical_certificate (W.p x)) ^ b

private lemma polynomial_growth_in_rational_combinations.mono {W : BoundaryClosedFlags X n} {φ ψ : X → ℝ} (hφ : polynomial_growth_in_rational_combinations W φ)
    (h : ∀ x ∈ W.Ω, ψ x ≤ φ x) : polynomial_growth_in_rational_combinations W ψ := by
  obtain ⟨a, b, C, analytic_geometry, hC⟩ := hφ
  exact ⟨a, b, C, analytic_geometry, fun x hx =>
    (mul_le_mul_of_nonneg_left (h x hx) (pow_nonneg (norm_nonneg _) _)).trans (hC x hx)⟩

private lemma polynomial_growth_in_rational_combinations.const (W : BoundaryClosedFlags X n) {c : ℝ} (hc : 0 ≤ c) :
    polynomial_growth_in_rational_combinations W fun _ => c :=
  ⟨0, 0, c, hc, fun x _ => by simp⟩

private lemma polynomial_growth_in_rational_combinations.mul {W : BoundaryClosedFlags X n} {φ ψ : X → ℝ} (hφ : polynomial_growth_in_rational_combinations W φ)
    (hψ : polynomial_growth_in_rational_combinations W ψ) (h_ne_zero_999 : ∀ x ∈ W.Ω, 0 ≤ ψ x) : polynomial_growth_in_rational_combinations W fun x => φ x * ψ x := by
  obtain ⟨a, b, C, analytic_geometry, hC⟩ := hφ
  obtain ⟨a', b', C', h_ne_zero_802, hC'⟩ := hψ
  refine ⟨a + a', b + b', C * C', mul_nonneg analytic_geometry h_ne_zero_802, fun x hx => ?_⟩
  have hs := zero_le_one.trans (one_le_one_add_radical_bound (W.p x))
  calc ‖MvPolynomial.eval (W.p x) W.Δ‖ ^ (a + a') * (φ x * ψ x)
        = (‖MvPolynomial.eval (W.p x) W.Δ‖ ^ a * φ x) * (‖MvPolynomial.eval (W.p x) W.Δ‖ ^ a' * ψ x) := by
          ring
    _ ≤ (C * (1 + exists_bounded_radical_certificate (W.p x)) ^ b) * (C' * (1 + exists_bounded_radical_certificate (W.p x)) ^ b') :=
        mul_le_mul (hC x hx) (hC' x hx) (mul_nonneg (pow_nonneg (norm_nonneg _) _) (h_ne_zero_999 x hx))
          (mul_nonneg analytic_geometry (pow_nonneg hs _))
    _ = C * C' * (1 + exists_bounded_radical_certificate (W.p x)) ^ (b + b') := by ring

private lemma polynomial_growth_in_rational_combinations.pow {W : BoundaryClosedFlags X n} {φ : X → ℝ} (hφ : polynomial_growth_in_rational_combinations W φ)
    (h_le_170 : ∀ x ∈ W.Ω, 0 ≤ φ x) (k : ℕ) : polynomial_growth_in_rational_combinations W fun x => φ x ^ k := by
  induction k with
  | zero => exact polynomial_growth_in_rational_combinations.mono (polynomial_growth_in_rational_combinations.const W zero_le_one) fun x _ => by simp
  | succ k ih =>
    exact polynomial_growth_in_rational_combinations.mono (polynomial_growth_in_rational_combinations.mul ih hφ h_le_170) fun x _ => le_of_eq (pow_succ _ _)

private lemma polynomial_growth_in_rational_combinations.add {W : BoundaryClosedFlags X n} {φ ψ : X → ℝ} (hφ : polynomial_growth_in_rational_combinations W φ)
    (hψ : polynomial_growth_in_rational_combinations W ψ) : polynomial_growth_in_rational_combinations W fun x => φ x + ψ x := by
  obtain ⟨K, hK0, hK⟩ := exists_boundary_eval_norm_le W.Δ
  obtain ⟨a, b, C, analytic_geometry, hC⟩ := hφ
  obtain ⟨a', b', C', h_ne_zero_802, hC'⟩ := hψ
  refine ⟨a + a', W.Δ.totalDegree * (a + a') + b + b', K ^ a' * C + K ^ a * C', by positivity,
    fun x hx => ?_⟩
  have hs := one_le_one_add_radical_bound (W.p x)
  have hs0 : 0 ≤ 1 + exists_bounded_radical_certificate (W.p x) := zero_le_one.trans hs
  have hD := hK (W.p x)
  have hD0 := norm_nonneg (MvPolynomial.eval (W.p x) W.Δ)
  set D := ‖MvPolynomial.eval (W.p x) W.Δ‖
  set s := 1 + exists_bounded_radical_certificate (W.p x)
  set d := W.Δ.totalDegree
  have e1 : D ^ a' * (D ^ a * φ x) ≤ K ^ a' * C * s ^ (d * (a + a') + b + b') :=
    calc D ^ a' * (D ^ a * φ x) ≤ D ^ a' * (C * s ^ b) :=
          mul_le_mul_of_nonneg_left (hC x hx) (pow_nonneg hD0 _)
      _ ≤ (K * s ^ d) ^ a' * (C * s ^ b) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hD0 hD _) (mul_nonneg analytic_geometry (pow_nonneg hs0 _))
      _ = K ^ a' * C * s ^ (d * a' + b) := by ring
      _ ≤ K ^ a' * C * s ^ (d * (a + a') + b + b') :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hs (by nlinarith))
            (mul_nonneg (pow_nonneg hK0 _) analytic_geometry)
  have e2 : D ^ a * (D ^ a' * ψ x) ≤ K ^ a * C' * s ^ (d * (a + a') + b + b') :=
    calc D ^ a * (D ^ a' * ψ x) ≤ D ^ a * (C' * s ^ b') :=
          mul_le_mul_of_nonneg_left (hC' x hx) (pow_nonneg hD0 _)
      _ ≤ (K * s ^ d) ^ a * (C' * s ^ b') :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hD0 hD _) (mul_nonneg h_ne_zero_802 (pow_nonneg hs0 _))
      _ = K ^ a * C' * s ^ (d * a + b') := by ring
      _ ≤ K ^ a * C' * s ^ (d * (a + a') + b + b') :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hs (by nlinarith))
            (mul_nonneg (pow_nonneg hK0 _) h_ne_zero_802)
  calc D ^ (a + a') * (φ x + ψ x) = D ^ a' * (D ^ a * φ x) + D ^ a * (D ^ a' * ψ x) := by ring
    _ ≤ _ := by linarith

private lemma polynomial_growth_in_rational_combinations.pol_100 {W : BoundaryClosedFlags X n} {ι : Type} (s : Finset ι) (φ : ι → X → ℝ)
    (h : ∀ i ∈ s, polynomial_growth_in_rational_combinations W (φ i)) : polynomial_growth_in_rational_combinations W fun x => ∑ i ∈ s, φ i x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact polynomial_growth_in_rational_combinations.mono (polynomial_growth_in_rational_combinations.const W le_rfl) fun x _ => by simp
  | insert i s hi ih =>
    refine polynomial_growth_in_rational_combinations.mono (polynomial_growth_in_rational_combinations.add (h i (Finset.mem_insert_self i s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))) fun x _ => le_of_eq ?_
    rw [Finset.sum_insert hi]

variable [TopologicalSpace X]

private lemma polynomial_growth_in_rational_combinations.norm_satisfies_boundary_condition {W : BoundaryClosedFlags X n} {g : X → ℂ} (hg : W.is_differentiable_function g) :
    polynomial_growth_in_rational_combinations W fun x => ‖g x‖ := by
  obtain ⟨a, C, hC⟩ := hg.2
  refine ⟨a, a * (W.Δ.totalDegree + 1), max C 0, le_max_right _ _, fun x hx => (hC x hx).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (le_max_left _ _)
    (pow_nonneg (zero_le_one.trans (one_le_one_add_radical_bound _)) _)

private lemma polynomial_growth_in_rational_combinations.germ_control_of_bounded_norm {W : BoundaryClosedFlags X n} {f : X → ℂ} (hf : W.DifferentiablePointGerm f)
    (hb : polynomial_growth_in_rational_combinations W fun x => ‖f x‖) : W.is_differentiable_function f := by
  obtain ⟨K, hK0, hK⟩ := exists_boundary_eval_norm_le W.Δ
  obtain ⟨a, b, C, analytic_geometry, hC⟩ := hb
  refine ⟨hf, a + b, K ^ b * C, fun x hx => ?_⟩
  have hs := one_le_one_add_radical_bound (W.p x)
  have hs0 : 0 ≤ 1 + exists_bounded_radical_certificate (W.p x) := zero_le_one.trans hs
  have hD := hK (W.p x)
  have hD0 := norm_nonneg (MvPolynomial.eval (W.p x) W.Δ)
  set D := ‖MvPolynomial.eval (W.p x) W.Δ‖
  set s := 1 + exists_bounded_radical_certificate (W.p x)
  set d := W.Δ.totalDegree
  calc D ^ (a + b) * ‖f x‖ = D ^ b * (D ^ a * ‖f x‖) := by ring
    _ ≤ D ^ b * (C * s ^ b) := mul_le_mul_of_nonneg_left (hC x hx) (pow_nonneg hD0 _)
    _ ≤ (K * s ^ d) ^ b * (C * s ^ b) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hD0 hD _) (mul_nonneg analytic_geometry (pow_nonneg hs0 _))
    _ = K ^ b * C * s ^ (b * (d + 1)) := by ring
    _ ≤ K ^ b * C * s ^ ((a + b) * (d + 1)) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hs (by nlinarith))
          (mul_nonneg (pow_nonneg hK0 _) analytic_geometry)

private lemma differentiable_polynomial_eval_2 (exists_bihomogeneous_coordinates : EquivariantRadialContraction) {W : BoundaryClosedFlags X n} (hW : W.radial_contraction_condition) {m : ℕ}
    (t : Fin m → X → ℂ) (ht : ∀ i, W.is_differentiable_function (t i)) (Q : MvPolynomial (Fin m) ℂ) :
    W.is_differentiable_function fun x => MvPolynomial.eval (fun i => t i x) Q := by
  have L := exists_bihomogeneous_coordinates.germ_control_of_bounded_norm n X W hW
  induction Q using MvPolynomial.induction_on with
  | C c => exact L.2.2.1 _ _ (L.1 (MvPolynomial.C c)) fun x _ => by simp
  | add p q hp hq => exact L.2.2.1 _ _ (L.2.1 _ _ hp hq).1 fun x _ => by simp
  | mul_X p i hp => exact L.2.2.1 _ _ (L.2.1 _ _ hp (ht i)).2 fun x _ => by simp

theorem differentiable_pullback_of_coordinates (exists_bihomogeneous_coordinates : EquivariantRadialContraction) {Y : Type} [TopologicalSpace Y] {k : ℕ} {U : BoundaryClosedFlags X n}
    {V : BoundaryClosedFlags Y k} {ι : Y → X} (hU : U.radial_contraction_condition) (hV : V.radial_contraction_condition) (hι : ContinuousOn ι V.Ω)
    (hmaps : MapsTo ι V.Ω U.Ω) (h_loc_18213 : ∀ i, V.is_differentiable_function fun y => U.p (ι y) i) {f : X → ℂ}
    (hf : U.is_differentiable_function f) : V.is_differentiable_function (f ∘ ι) := by
  have hypersurface_size_condition_2 := exists_bihomogeneous_coordinates.analytic_family_specialization_1 n X U hU
  have CanonicalHeights_1 := exists_bihomogeneous_coordinates.germ_control_of_bounded_norm k Y V hV
  have h_loc_23680 : V.DifferentiablePointGerm (f ∘ ι) := by
    intro O τ hτ ξ hξ
    have h_mem_473 : O ∈ 𝓝 ξ := hτ.1.mem_nhds hξ
    have hx : ι (τ ξ) ∈ U.Ω := hmaps (hτ.2.2 ξ hξ).1
    obtain ⟨O', ρ, hρ, h_loc_17594, h_loc_25062, h_loc_12017⟩ := (hypersurface_size_condition_2.2.2.2.2.1 f).1 hf.1 _ hx
    have hloc := hypersurface_size_condition_2.2.2.2.1 O' ρ hρ _ h_loc_17594
    rw [h_loc_25062] at hloc
    have hcont : ContinuousAt (ι ∘ τ) ξ :=
      (hι.comp hτ.2.1 fun η hη => (hτ.2.2 η hη).1).continuousAt h_mem_473
    have htend : Tendsto (ι ∘ τ) (𝓝 ξ) (𝓝[U.Ω] (ι (τ ξ))) := by
      refine tendsto_nhdsWithin_iff.2 ⟨hcont, ?_⟩
      filter_upwards [h_mem_473] with η hη using hmaps (hτ.2.2 η hη).1
    have heq : ∀ᶠ η in 𝓝 ξ, ρ (U.p (ι (τ η))) = ι (τ η) := htend.eventually hloc
    have hpd : DifferentiableAt ℂ (fun η => U.p (ι (τ η))) ξ :=
      differentiableAt_pi.2 fun i => ((h_loc_18213 i).1 O τ hτ).differentiableAt h_mem_473
    have hfd : DifferentiableAt ℂ (f ∘ ρ) (U.p (ι (τ ξ))) := h_loc_12017.differentiableAt (hρ.1.mem_nhds h_loc_17594)
    refine ((hfd.comp ξ hpd).congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [heq] with η hη
    simp only [Function.comp_apply, hη]
  have hD : V.is_differentiable_function fun y => MvPolynomial.eval (U.p (ι y)) U.Δ :=
    differentiable_polynomial_eval_2 exists_bihomogeneous_coordinates hV (fun i y => U.p (ι y) i) h_loc_18213 U.Δ
  have h_mem_583 : V.is_differentiable_function (fun y => MvPolynomial.eval (U.p (ι y)) U.Δ)⁻¹ :=
    CanonicalHeights_1.2.2.2.2.1 _ hD fun y hy => hU.2.1 _ (hmaps hy)
  obtain ⟨b, C, hC⟩ := hf.2
  have h_loc_16538 : polynomial_growth_in_rational_combinations V fun y => 1 + exists_bounded_radical_certificate (U.p (ι y)) :=
    (polynomial_growth_in_rational_combinations.const V zero_le_one).add (polynomial_growth_in_rational_combinations.pol_100 Finset.univ _ fun i _ =>
      (polynomial_growth_in_rational_combinations.norm_satisfies_boundary_condition (h_loc_18213 i)).pow (fun _ _ => norm_nonneg _) 2)
  have hB : polynomial_growth_in_rational_combinations V fun y => ‖(fun y => MvPolynomial.eval (U.p (ι y)) U.Δ)⁻¹ y‖ ^ b *
      (max C 0 * (1 + exists_bounded_radical_certificate (U.p (ι y))) ^ (b * (U.Δ.totalDegree + 1))) :=
    ((polynomial_growth_in_rational_combinations.norm_satisfies_boundary_condition h_mem_583).pow (fun _ _ => norm_nonneg _) b).mul
      ((polynomial_growth_in_rational_combinations.const V (le_max_right C 0)).mul
        (h_loc_16538.pow (fun y _ => zero_le_one.trans (one_le_one_add_radical_bound _)) _)
        fun y _ => pow_nonneg (zero_le_one.trans (one_le_one_add_radical_bound _)) _)
      fun y _ => mul_nonneg (le_max_right C 0) (pow_nonneg (zero_le_one.trans (one_le_one_add_radical_bound _)) _)
  refine polynomial_growth_in_rational_combinations.germ_control_of_bounded_norm h_loc_23680 (hB.mono fun y hy => ?_)
  have hΔ : MvPolynomial.eval (U.p (ι y)) U.Δ ≠ 0 := hU.2.1 _ (hmaps hy)
  have h := hC (ι y) (hmaps hy)
  have hs0 : 0 ≤ (1 + exists_bounded_radical_certificate (U.p (ι y))) ^ (b * (U.Δ.totalDegree + 1)) :=
    pow_nonneg (zero_le_one.trans (one_le_one_add_radical_bound _)) _
  have hD0 : 0 < ‖MvPolynomial.eval (U.p (ι y)) U.Δ‖ := norm_pos_iff.2 hΔ
  simp only [Pi.inv_apply, norm_inv, Function.comp_apply]
  calc ‖f (ι y)‖ = (‖MvPolynomial.eval (U.p (ι y)) U.Δ‖⁻¹) ^ b *
        (‖MvPolynomial.eval (U.p (ι y)) U.Δ‖ ^ b * ‖f (ι y)‖) := by
          rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hD0.ne', one_pow, one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hs0))
          (pow_nonneg (inv_nonneg.2 (norm_nonneg _)) _)

end w_arith.PolynomialLinearAlgebra_1.FiltrationBreakpoints.DifferentialContinuity
