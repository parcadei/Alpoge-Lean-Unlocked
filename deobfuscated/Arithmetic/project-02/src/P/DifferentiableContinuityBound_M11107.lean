import P.DirectionalValuationData_M17190

noncomputable section

open Set Filter Topology

namespace w_arith.PolynomialLinearAlgebra_1.valued_extension_condition_1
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

private lemma has_unit_multiplier_inv (exists_bihomogeneous_coordinates : EquivariantRadialContraction) {U V T : BoundaryClosedFlags X n} {J : X → ℂ}
    (hU : U.radial_contraction_condition) (hV : U.has_unit_multiplier V J) (hT : U.has_unit_multiplier T 1) (h_mem_894 : T.p = U.p)
    (h_loc_11000 : T.Ω ⊆ V.Ω) : V.has_unit_multiplier T fun x => (J x)⁻¹ := by
  have hVs : V.radial_contraction_condition := hV.1
  have hTs : T.radial_contraction_condition := hT.1
  obtain ⟨h, hh, h_subset_104, h_loc_18213⟩ := hV.2.2.1
  have hUV : ∀ f, U.is_differentiable_function f → V.is_differentiable_function f := hV.2.2.2.1
  have h_loc_16021 : ∀ x ∈ V.Ω, J x ≠ 0 := hV.2.2.2.2.2.1
  have h_exists_166 := hV.2.2.2.2.2.2
  obtain ⟨g, hg, h_arg_10121, -⟩ := hT.2.2.1
  have hUT : ∀ f, U.is_differentiable_function f → T.is_differentiable_function f := hT.2.2.2.1
  have h_ne_zero_518 : ∀ x ∈ V.Ω, x ∈ U.Ω ∧ h x ≠ 0 := fun x hx => by rw [h_subset_104] at hx; exact hx
  have hTU : ∀ x ∈ T.Ω, x ∈ U.Ω := fun x hx => (h_ne_zero_518 x (h_loc_11000 hx)).1
  have LU := exists_bihomogeneous_coordinates.germ_control_of_bounded_norm n X U hU
  have LT := exists_bihomogeneous_coordinates.germ_control_of_bounded_norm n X T hTs
  have hypersurface_size_condition_2 := exists_bihomogeneous_coordinates.analytic_family_specialization_1 n X U hU
  have weighted_residue_element := exists_bihomogeneous_coordinates.analytic_family_specialization_1 n X V hVs
  have hpU : ∀ i, U.is_differentiable_function fun x => U.p x i := fun i =>
    LU.2.2.1 _ _ (LU.1 (MvPolynomial.X i)) fun x _ => by simp
  have h_loc_13578 : ∀ (O : Set (Space_1 n)) (ρ : Space_1 n → X), U.evaluation_chart_condition O ρ → ∀ η ∈ O, ρ η ∈ V.Ω →
      DifferentiableAt ℂ (V.p ∘ ρ) η := by
    intro O ρ hρ η hη h_loc_7343
    have h_mem_419 : O ∈ 𝓝 η := hρ.1.mem_nhds hη
    have h_le_545 : DifferentiableAt ℂ (h ∘ ρ) η := (hh.1 O ρ hρ).differentiableAt h_mem_419
    have eva_108 : ∀ᶠ ζ in 𝓝 η, ρ ζ ∈ V.Ω := by
      filter_upwards [h_mem_419, h_le_545.continuousAt.eventually_ne (h_ne_zero_518 _ h_loc_7343).2] with ζ hζ hζ'
      rw [h_subset_104]
      exact ⟨(hρ.2.2 ζ hζ).1, hζ'⟩
    refine differentiableAt_pi.2 fun i => ?_
    obtain ⟨group_action_of_lie_data, hfi, h_arg_1598⟩ := h_loc_18213 i
    have h_diff_15 : DifferentiableAt ℂ (group_action_of_lie_data ∘ ρ) η := (hfi.1 O ρ hρ).differentiableAt h_mem_419
    refine (h_diff_15.mul (h_le_545.inv (h_ne_zero_518 _ h_loc_7343).2)).congr_of_eventuallyEq ?_
    filter_upwards [eva_108] with ζ hζ
    show _ = group_action_of_lie_data (ρ ζ) * (h (ρ ζ))⁻¹
    rw [← div_eq_mul_inv]
    exact eq_div_of_mul_eq (h_ne_zero_518 _ hζ).2 (h_arg_1598 _ hζ)
  have hpT : ∀ i, T.is_differentiable_function fun x => V.p x i := by
    intro i
    obtain ⟨group_action_of_lie_data, hfi, h_arg_1598⟩ := h_loc_18213 i
    have hinv : T.is_differentiable_function h⁻¹ := LT.2.2.2.2.1 h (hUT h hh) fun x hx => (h_ne_zero_518 x (h_loc_11000 hx)).2
    refine LT.2.2.1 _ _ (LT.2.1 _ _ (hUT group_action_of_lie_data hfi) hinv).2 fun x hx => ?_
    simp only [Pi.mul_apply, Pi.inv_apply]
    rw [← h_arg_1598 x (h_loc_11000 hx), mul_inv_cancel_right₀ (h_ne_zero_518 x (h_loc_11000 hx)).2]
  have h_mem_1980 : ∀ f, V.is_differentiable_function f → T.is_differentiable_function f := by
    intro f hf
    have h_loc_23680 : T.DifferentiablePointGerm f := by
      intro O σ hσ ξ hξ
      have h_loc_9466 : U.evaluation_chart_condition O σ := ⟨hσ.1, hσ.2.1, fun ζ hζ =>
        ⟨hTU _ (hσ.2.2 ζ hζ).1, by rw [← h_mem_894]; exact (hσ.2.2 ζ hζ).2⟩⟩
      have hx₀ : σ ξ ∈ V.Ω := h_loc_11000 (hσ.2.2 ξ hξ).1
      obtain ⟨O', τ, hτ, h_arg_14521, h_le_367, hfτ⟩ := (weighted_residue_element.2.2.2.2.1 f).1 hf.1 (σ ξ) hx₀
      have h_loc_20095 : Tendsto σ (𝓝 ξ) (𝓝[V.Ω] (σ ξ)) :=
        tendsto_nhdsWithin_iff.2 ⟨hσ.2.1.continuousAt (hσ.1.mem_nhds hξ),
          eventually_of_mem (hσ.1.mem_nhds hξ) fun ζ hζ => h_loc_11000 (hσ.2.2 ζ hζ).1⟩
      have exi_115 : ∀ᶠ ζ in 𝓝 ξ, τ (V.p (σ ζ)) = σ ζ := by
        have hl := weighted_residue_element.2.2.2.1 O' τ hτ (V.p (σ ξ)) h_arg_14521
        rw [h_le_367] at hl
        exact h_loc_20095.eventually hl
      have hd : DifferentiableAt ℂ ((f ∘ τ) ∘ (V.p ∘ σ)) ξ :=
        (hfτ.differentiableAt (hτ.1.mem_nhds h_arg_14521)).comp ξ (h_loc_13578 O σ h_loc_9466 ξ hξ hx₀)
      refine (hd.congr_of_eventuallyEq ?_).differentiableWithinAt
      filter_upwards [exi_115] with ζ hζ
      simp only [Function.comp_apply, hζ]
    refine polynomial_growth_in_rational_combinations.germ_control_of_bounded_norm h_loc_23680 ?_
    obtain ⟨a, C, hC⟩ := hf.2
    have h_ne_zero_829 : ∀ x ∈ T.Ω, MvPolynomial.eval (V.p x) V.Δ ≠ 0 := fun x hx => hVs.2.1 x (h_loc_11000 hx)
    have hΔ : T.is_differentiable_function (fun x => MvPolynomial.eval (V.p x) V.Δ)⁻¹ :=
      LT.2.2.2.2.1 _ (differentiable_polynomial_eval_2 exists_bihomogeneous_coordinates hTs (fun i x => V.p x i) hpT V.Δ) h_ne_zero_829
    have hs : polynomial_growth_in_rational_combinations T fun x => 1 + exists_bounded_radical_certificate (V.p x) :=
      polynomial_growth_in_rational_combinations.add (polynomial_growth_in_rational_combinations.const T zero_le_one)
        (polynomial_growth_in_rational_combinations.pol_100 Finset.univ (fun i x => ‖V.p x i‖ ^ 2) fun i _ =>
          polynomial_growth_in_rational_combinations.pow (polynomial_growth_in_rational_combinations.norm_satisfies_boundary_condition (hpT i)) (fun _ _ => norm_nonneg _) 2)
    have hb := polynomial_growth_in_rational_combinations.mul
      (polynomial_growth_in_rational_combinations.pow (polynomial_growth_in_rational_combinations.norm_satisfies_boundary_condition hΔ) (fun _ _ => norm_nonneg _) a)
      (polynomial_growth_in_rational_combinations.mul (polynomial_growth_in_rational_combinations.const T (abs_nonneg C))
        (polynomial_growth_in_rational_combinations.pow hs (fun x _ => zero_le_one.trans (one_le_one_add_radical_bound _))
          (a * (V.Δ.totalDegree + 1)))
        fun x _ => pow_nonneg (zero_le_one.trans (one_le_one_add_radical_bound _)) _)
      fun x _ => mul_nonneg (abs_nonneg C) (pow_nonneg (zero_le_one.trans (one_le_one_add_radical_bound _)) _)
    refine polynomial_growth_in_rational_combinations.mono hb fun x hx => ?_
    have hD := h_ne_zero_829 x hx
    have hx' := hC x (h_loc_11000 hx)
    set D := MvPolynomial.eval (V.p x) V.Δ
    simp only [Pi.inv_apply]
    calc ‖f x‖ = ‖D⁻¹‖ ^ a * (‖D‖ ^ a * ‖f x‖) := by
          rw [← mul_assoc, ← mul_pow, ← norm_mul, inv_mul_cancel₀ hD, norm_one, one_pow, one_mul]
      _ ≤ ‖D⁻¹‖ ^ a * (|C| * (1 + exists_bounded_radical_certificate (V.p x)) ^ (a * (V.Δ.totalDegree + 1))) :=
          mul_le_mul_of_nonneg_left (hx'.trans (mul_le_mul_of_nonneg_right (le_abs_self C)
            (pow_nonneg (zero_le_one.trans (one_le_one_add_radical_bound _)) _))) (pow_nonneg (norm_nonneg _) _)
  refine ⟨hTs, hT.2.1, ⟨g, hUV g hg, ?_, fun i => ⟨fun x => U.p x i * g x,
    hUV _ (LU.2.1 _ _ (hpU i) hg).2, fun x _ => by rw [h_mem_894]⟩⟩, h_mem_1980,
    LT.2.2.2.2.1 J (h_mem_1980 J hV.2.2.2.2.1) (fun x hx => h_loc_16021 x (h_loc_11000 hx)),
    fun x hx => inv_ne_zero (h_loc_16021 x (h_loc_11000 hx)), ?_⟩
  · ext x
    refine ⟨fun hx => ⟨h_loc_11000 hx, ?_⟩, fun hx => ?_⟩
    · rw [h_arg_10121] at hx
      exact hx.2
    · rw [h_arg_10121]
      exact ⟨(h_ne_zero_518 x hx.1).1, hx.2⟩
  · intro O σ hσ ξ hξ h_loc_23734
    have hxV : σ ξ ∈ V.Ω := h_loc_11000 h_loc_23734
    obtain ⟨O', ρ, hρ, h_arg_14521, h_loc_25062, -⟩ :=
      (hypersurface_size_condition_2.2.2.2.2.1 0).1 (fun _ _ _ => differentiableOn_const 0) (σ ξ) (h_ne_zero_518 _ hxV).1
    have h_mem_2258 : ρ (U.p (σ ξ)) ∈ V.Ω := by rw [h_loc_25062]; exact hxV
    have h_diff_80 : DifferentiableAt ℂ (V.p ∘ ρ) (U.p (σ ξ)) := h_loc_13578 O' ρ hρ _ h_arg_14521 h_mem_2258
    have dif_105 : (fderiv ℂ (V.p ∘ ρ) (U.p (σ ξ))).det = J (σ ξ) := by
      have hj := h_exists_166 O' ρ hρ _ h_arg_14521 h_mem_2258
      rwa [h_loc_25062] at hj
    have h_loc_19712 : DifferentiableAt ℂ (U.p ∘ σ) ξ := differentiableAt_pi.2 fun i =>
      ((hUV _ (hpU i)).1 O σ hσ).differentiableAt (hσ.1.mem_nhds hξ)
    have h_loc_20095 : Tendsto σ (𝓝 ξ) (𝓝[U.Ω] (σ ξ)) :=
      tendsto_nhdsWithin_iff.2 ⟨hσ.2.1.continuousAt (hσ.1.mem_nhds hξ),
        eventually_of_mem (hσ.1.mem_nhds hξ) fun ζ hζ => (h_ne_zero_518 _ (hσ.2.2 ζ hζ).1).1⟩
    have exi_115 : (V.p ∘ ρ) ∘ (U.p ∘ σ) =ᶠ[𝓝 ξ] id := by
      have hl := hypersurface_size_condition_2.2.2.2.1 O' ρ hρ (U.p (σ ξ)) h_arg_14521
      rw [h_loc_25062] at hl
      filter_upwards [h_loc_20095.eventually hl, hσ.1.mem_nhds hξ] with ζ hζ h_mem_2122
      simp only [Function.comp_apply, hζ, id_eq]
      exact (hσ.2.2 ζ h_mem_2122).2
    have local_valuation_transfer_of_variable_family := ((h_diff_80.hasFDerivAt.comp ξ h_loc_19712.hasFDerivAt).congr_of_eventuallyEq exi_115.symm).unique
      (hasFDerivAt_id ξ)
    have h1 : (fderiv ℂ (V.p ∘ ρ) (U.p (σ ξ))).det * (fderiv ℂ (U.p ∘ σ) ξ).det = 1 := by
      rw [ContinuousLinearMap.det, ContinuousLinearMap.det, ← LinearMap.det_comp,
        ← ContinuousLinearMap.toLinearMap_comp, local_valuation_transfer_of_variable_family, ContinuousLinearMap.coe_id, LinearMap.det_id]
    rw [h_mem_894]
    show _ = (J (σ ξ))⁻¹
    rw [← dif_105]
    exact eq_inv_of_mul_eq_one_right h1

theorem differentiable_continuity_bound : invariant_pair_of_radial_contraction := by
  intro exists_bihomogeneous_coordinates n X _ U V V' J J' hU hV hV'
  obtain ⟨h, hh, h_subset_104, -⟩ := hV.2.2.1
  obtain ⟨h', hh', h_arg_10498, -⟩ := hV'.2.2.1
  have LU := exists_bihomogeneous_coordinates.germ_control_of_bounded_norm n X U hU.1
  have hypersurface_size_condition_2 := exists_bihomogeneous_coordinates.analytic_family_specialization_1 n X U hU.1
  have eva_108 : ∃ x ∈ U.Ω, (h * h') x ≠ 0 := by
    obtain ⟨x₀, hx₀⟩ := hV.2.1
    obtain ⟨x', hx'⟩ := hV'.2.1
    rw [h_subset_104] at hx₀
    rw [h_arg_10498] at hx'
    have h_loc_17519 := (hypersurface_size_condition_2.2.2.2.2.2.2.1 hU.2.isPreconnected h hh.1 ⟨x₀, hx₀.1, hx₀.2⟩).1
    have hnb := mem_closure_iff_nhdsWithin_neBot.1 (h_loc_17519 hx'.1)
    have h1 : ∀ᶠ y in 𝓝[U.Ω] x', h' y ≠ 0 :=
      (hypersurface_size_condition_2.2.2.2.2.2.1 h' hh'.1 x' hx'.1).eventually_ne hx'.2
    have h2 := nhdsWithin_mono x' (fun y (hy : y ∈ {x ∈ U.Ω | h x ≠ 0}) => hy.1) h1
    have h3 : ∀ᶠ y in 𝓝[{x ∈ U.Ω | h x ≠ 0}] x', y ∈ {x ∈ U.Ω | h x ≠ 0} := self_mem_nhdsWithin
    obtain ⟨y, hy1, hy2⟩ := (h3.and h2).exists
    exact ⟨y, hy1.1, mul_ne_zero hy1.2 hy2⟩
  obtain ⟨⟨T, hT, h_mem_894, h_le_1198⟩, -⟩ := exists_bihomogeneous_coordinates.finite_index_condition_30 n X U (h * h') hU (LU.2.1 h h' hh hh').2 eva_108
  obtain ⟨g, -, h_arg_10121, -⟩ := hT.2.2.1
  have hTU : ∀ x ∈ T.Ω, x ∈ U.Ω := fun x hx => by rw [h_arg_10121] at hx; exact hx.1
  refine ⟨T, fun x => (J x)⁻¹, fun x => (J' x)⁻¹, h_mem_894,
    has_unit_multiplier_inv exists_bihomogeneous_coordinates hU.1 hV hT h_mem_894 fun x hx => ?_,
    has_unit_multiplier_inv exists_bihomogeneous_coordinates hU.1 hV' hT h_mem_894 fun x hx => ?_⟩
  · rw [h_subset_104]; exact ⟨hTU x hx, left_ne_zero_of_mul (h_le_1198 x hx)⟩
  · rw [h_arg_10498]; exact ⟨hTU x hx, right_ne_zero_of_mul (h_le_1198 x hx)⟩

end w_arith.PolynomialLinearAlgebra_1.valued_extension_condition_1
