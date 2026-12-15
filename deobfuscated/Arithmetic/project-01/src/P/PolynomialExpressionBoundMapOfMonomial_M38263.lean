import P.TrdegOfIndependentCoordinatePolynomial_M61239

noncomputable section

open Filter Topology Complex Set
open scoped ContDiff

namespace ProjectiveVarieties_1.centralizes_rational_vector.CoordinateProportionality

variable {n : ℕ}

theorem wei_130 (y : E n) : coordinate_relation_set n y = I • y := by first | rfl | simp [coordinate_relation_set]

theorem antilinear_part_apply_2 (X : E n →L[ℝ] E n) (y : E n) : dist_le_of_approximates_linear X y = (1 / 2 : ℝ) • (X y + I • X (I • y)) := by
  show (1 / 2 : ℝ) • (X y + coordinate_relation_set n (X (coordinate_relation_set n y))) = _
  rw [wei_130, wei_130]

theorem linear_fraction_generators_smul {P : E n →L[ℝ] E n} (h : is_admissible_operator P) (a : ℂ) (y : E n) : P (a • y) = a • P y := by
  have e : ∀ z : E n, a • z = a.re • z + a.im • (I • z) := fun z => by
    ext i
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, Complex.real_smul]
    linear_combination (-(z i)) * Complex.re_add_im a
  rw [e y, map_add, map_smul, map_smul, h, e (P y)]

theorem antilinear_part_smul_add (a : ℂ) (X Y : E n →L[ℝ] E n) (y : E n) : dist_le_of_approximates_linear (a • X + Y) y = a • dist_le_of_approximates_linear X y + dist_le_of_approximates_linear Y y := by
  rw [antilinear_part_apply_2, antilinear_part_apply_2, antilinear_part_apply_2]
  ext i
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, Complex.real_smul]
  ring

theorem compressed_linear_combination {P Q M M₁ M₂ X₁ X₂ : E n →L[ℝ] E n} (hQ : is_admissible_operator Q) (id : Q ∘L P = .id ℝ _) {a : ℂ}
    (h : dist_le_of_approximates_linear (a • X₁ + X₂) = dist_le_of_approximates_linear (P ∘L M ∘L Q)) (h₁ : dist_le_of_approximates_linear X₁ = dist_le_of_approximates_linear (P ∘L M₁ ∘L Q)) (h₂ : dist_le_of_approximates_linear X₂ = dist_le_of_approximates_linear (P ∘L M₂ ∘L Q)) :
    dist_le_of_approximates_linear M = a • dist_le_of_approximates_linear M₁ + dist_le_of_approximates_linear M₂ := by
  have i : ∀ y, Q (P y) = y := fun y => DFunLike.congr_fun id y
  have q : ∀ y, Q (I • y) = I • Q y := hQ
  have k : ∀ {X M : E n →L[ℝ] E n}, dist_le_of_approximates_linear X = dist_le_of_approximates_linear (P ∘L M ∘L Q) → ∀ y, dist_le_of_approximates_linear M y = Q (dist_le_of_approximates_linear X (P y)) := fun h y => by
    rw [h, antilinear_part_apply_2, antilinear_part_apply_2]
    simp only [ContinuousLinearMap.comp_apply, map_smul, map_add, q, i]
  ext1 y
  rw [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, k h, k h₁, k h₂, ← linear_fraction_generators_smul hQ, ← map_add, antilinear_part_smul_add]

theorem cancel_right_of_det_ne_zero {A X Y : E n →L[ℝ] E n} (hA : A.det ≠ 0) (h : X ∘L A = Y ∘L A) : X = Y := by
  ext1 y
  obtain ⟨z, rfl⟩ := (A.toContinuousLinearEquivOfDetNeZero hA).surjective y
  exact DFunLike.congr_fun h z

theorem exi_104 (e : OpenPartialHomeomorph (E n) (E n)) {f u : E n → E n} {U : Set (E n)} (hU : IsOpen U) (eq : EqOn e f U) (hf : ContDiffOn ℝ ∞ f U)
    (hd : ∀ y ∈ U, (fderiv ℝ f y).det ≠ 0) (hu : ContDiffOn ℝ ∞ u U) {y₀ : E n} (h0 : y₀ ∈ U) (hs : y₀ ∈ e.source) :
    ∀ᶠ y in 𝓝 (e y₀), e.symm y ∈ U ∧ f (e.symm y) = y ∧ ContDiffAt ℝ ∞ (u ∘ e.symm) y ∧
      ∀ X, X ∘L fderiv ℝ f (e.symm y) = fderiv ℝ u (e.symm y) → fderiv ℝ (u ∘ e.symm) y = X := by
  filter_upwards [e.open_target.mem_nhds (e.map_source hs), (e.tendsto_symm hs).eventually (hU.mem_nhds h0)] with y ht m
  have arithmetic_lie_lift := hU.mem_nhds m
  have ev : e =ᶠ[𝓝 (e.symm y)] f := eventually_of_mem arithmetic_lie_lift eq
  have cf := hf.contDiffAt arithmetic_lie_lift
  have eventually_one_le_weighted_norm_sq := hu.contDiffAt arithmetic_lie_lift
  obtain ⟨A, hA⟩ : ∃ A : E n ≃L[ℝ] E n, (A : E n →L[ℝ] E n) = fderiv ℝ f (e.symm y) :=
    ⟨_, ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero _ (hd _ m)⟩
  have d : HasFDerivAt e (A : E n →L[ℝ] E n) (e.symm y) := by
    rw [hA]
    exact (cf.differentiableAt (by simp)).hasFDerivAt.congr_of_eventuallyEq ev
  refine ⟨m, (eq m).symm.trans (e.right_inv ht), eventually_one_le_weighted_norm_sq.comp y (e.contDiffAt_symm ht d (cf.congr_of_eventuallyEq ev)), fun X hX => ?_⟩
  rw [((eventually_one_le_weighted_norm_sq.differentiableAt (by simp)).hasFDerivAt.comp y (e.hasFDerivAt_symm ht d)).fderiv, ← hX, ← hA]
  ext1 z
  simp

variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] {D : Set (E n × B)} {φ : E n × B → E n}

theorem exists_finite_valuation_neighborhood (hD : IsOpen D) (t : B) : IsOpen {y | (y, t) ∈ D} := hD.preimage (Continuous.prodMk_left t)

theorem cont_diff_on_slice (cont_diff_at_smul_fderiv_apply : ContDiffOn ℝ ∞ φ D) (t : B) : ContDiffOn ℝ ∞ (fun y => φ (y, t)) {y | (y, t) ∈ D} :=
  cont_diff_at_smul_fderiv_apply.comp (contDiff_prodMk_left t).contDiffOn fun _ h => h

theorem cont_diff_on_vertical_derivative (hD : IsOpen D) (cont_diff_at_smul_fderiv_apply : ContDiffOn ℝ ∞ φ D) (t v : B) : ContDiffOn ℝ ∞ (fun y => fderiv ℝ φ (y, t) (0, v)) {y | (y, t) ∈ D} :=
  ((cont_diff_at_smul_fderiv_apply.fderiv_of_isOpen hD (m := ∞) (by simp)).comp (contDiff_prodMk_left t).contDiffOn fun _ h => h).clm_apply contDiffOn_const

theorem mixed_derivative_smul_add (hD : IsOpen D) (cont_diff_at_smul_fderiv_apply : ContDiffOn ℝ ∞ φ D) (ho : ∀ q ∈ D, DifferentiableAt ℂ (fun t => φ (q.1, t)) q.2) {t : B} {y : E n} (hy : (y, t) ∈ D)
    (a : ℂ) (v w : B) : fderiv ℝ (fun y => fderiv ℝ φ (y, t) (0, a • v + w)) y =
      a • fderiv ℝ (fun y => fderiv ℝ φ (y, t) (0, v)) y + fderiv ℝ (fun y => fderiv ℝ φ (y, t) (0, w)) y := by
  have arithmetic_lie_lift := (exists_finite_valuation_neighborhood hD t).mem_nhds hy
  have d := fun v => (((cont_diff_on_vertical_derivative hD cont_diff_at_smul_fderiv_apply t v).contDiffAt arithmetic_lie_lift).differentiableAt (by simp)).hasFDerivAt
  refine ((((d v).const_smul a).add (d w)).congr_of_eventuallyEq (eventually_of_mem arithmetic_lie_lift fun z hz => ?_)).fderiv
  have h1 := ((cont_diff_at_smul_fderiv_apply.contDiffAt (hD.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt.comp t (hasFDerivAt_prodMk_right z t)
  have e := h1.unique ((ho _ hz).hasFDerivAt.restrictScalars ℝ)
  have k : ∀ v, fderiv ℝ φ (z, t) (0, v) = fderiv ℂ (fun s => φ (z, s)) t v := fun v => DFunLike.congr_fun e v
  show fderiv ℝ φ (z, t) (0, a • v + w) = a • fderiv ℝ φ (z, t) (0, v) + fderiv ℝ φ (z, t) (0, w)
  rw [k, k, k, map_add, map_smul]

theorem rational_bound_of_scaled_adjoint_pair {Z₀ Z : CompactChartedSpace n} (Ψ : Z₀.M ≃ₜ Z.M) (c : AnalyticLocalSection n Z.M) (x : Z₀.M) : x ∈ (adjoin_generator_comparison Ψ c).source ↔ Ψ x ∈ c.source := by
  simp [adjoin_generator_comparison]

variable {O : Set B} {Z : B → CompactChartedSpace n} {Z₀ : CompactChartedSpace n} {Φ : ∀ t : O, Z₀.M ≃ₜ (Z t).M} {μ : ∀ t, B → (Z t).M → E n →L[ℝ] E n}
  {𝓢 : Set (∀ t, (Z t).M → ℂ)} {c₀ : AnalyticLocalSection n Z₀.M} {c : ∀ t : O, AnalyticLocalSection n (Z t).M} (L : ChartedDeformationData O Z Z₀ Φ μ 𝓢 D c₀ c φ)
  (t : O) {x : Z₀.M} (hx : x ∈ c₀.source) (hD : (c₀ x, t.1) ∈ D)
include L hx hD

theorem minimal_prime_eq_ker_aeval : Φ t x ∈ (c t).source ∧ c t (Φ t x) = φ (c₀ x, t) := by
  have := L.eq t _ hD
  rwa [c₀.left_inv hx] at this

theorem exists_finite_iterate_representatives (v : B) : ∃ W, ResidueBasisLifts (μ t v) (c t) W (Φ t x) := by
  obtain ⟨p1, p2⟩ := minimal_prime_eq_ker_aeval L t hx hD
  have h := exi_104 (c₀.symm.trans (adjoin_generator_comparison (Φ t) (c t))) (exists_finite_valuation_neighborhood L.isOpen t.1) (fun y hy => (L.eq t y hy).2) (cont_diff_on_slice L.smooth t.1)
    (fun y hy => (L.det _ hy).ne') (cont_diff_on_vertical_derivative L.isOpen L.smooth t.1 v) hD (by
      rw [OpenPartialHomeomorph.trans_source]
      exact ⟨c₀.map_source hx, (rational_bound_of_scaled_adjoint_pair _ _ _).2 (L.eq t _ hD).1⟩)
  rw [show (c₀.symm.trans (adjoin_generator_comparison (Φ t) (c t))) (c₀ x) = c t (Φ t x) from (L.eq t _ hD).2.trans p2.symm] at h
  refine ⟨_, L.integral_of_derivation_valuation_bounds t, p1, h.mono fun y hy => ⟨hy.2.2.1, ?_⟩⟩
  obtain ⟨X, x1, deformed_anticommutator⟩ := L.has_deriv_at_matrix_subst t _ v hy.1
  rw [hy.2.2.2 X deformed_anticommutator, x1]
  exact congrArg (fun z => dist_le_of_approximates_linear (local_linear_field (μ t v) (c t) z)) hy.2.1.symm

theorem polynomial_expression_bound_map_of_monomials (hQ : is_admissible_operator (toP (c t) (c t (Φ t x)))) (id : toP (c t) (c t (Φ t x)) ∘L section_linearization (c t) (c t (Φ t x)) = .id ℝ _) (a : ℂ) (v w : B) :
    dist_le_of_approximates_linear (μ t (a • v + w) (Φ t x)) = a • dist_le_of_approximates_linear (μ t v (Φ t x)) + dist_le_of_approximates_linear (μ t w (Φ t x)) := by
  obtain ⟨p1, p2⟩ := minimal_prime_eq_ker_aeval L t hx hD
  choose X x1 deformed_anticommutator using fun v => L.has_deriv_at_matrix_subst t _ v hD
  have k : ∀ v, dist_le_of_approximates_linear (X v) = dist_le_of_approximates_linear (section_linearization (c t) (c t (Φ t x)) ∘L μ t v (Φ t x) ∘L toP (c t) (c t (Φ t x))) := fun v => by
    rw [x1, ← p2, local_linear_field, (c t).left_inv p1]
  have e : X (a • v + w) = a • X v + X w := cancel_right_of_det_ne_zero (L.det _ hD).ne' (by
    rw [ContinuousLinearMap.add_comp, ContinuousLinearMap.smul_comp, deformed_anticommutator, deformed_anticommutator, deformed_anticommutator]
    exact mixed_derivative_smul_add L.isOpen L.smooth L.holo hD a v w)
  exact compressed_linear_combination hQ id (e ▸ k _) (k v) (k w)

theorem abs_val_form_le {c' : AnalyticLocalSection n (Z t).M} (h1 : ContDiffAt ℝ ∞ (c' ∘ (c t).symm) (c t (Φ t x))) (h2 : 0 < (trdeg_of_independent_coordinate_polynomials (c t) c' (c t (Φ t x))).det) :
    ContDiffAt ℝ ∞ (adjoin_generator_comparison (Φ t) c' ∘ c₀.symm) (c₀ x) ∧ 0 < (trdeg_of_independent_coordinate_polynomials c₀ (adjoin_generator_comparison (Φ t) c') (c₀ x)).det := by
  rw [(minimal_prime_eq_ker_aeval L t hx hD).2] at h1 h2
  have arithmetic_lie_lift := (exists_finite_valuation_neighborhood L.isOpen t.1).mem_nhds hD
  have cf := (cont_diff_on_slice L.smooth t.1).contDiffAt arithmetic_lie_lift
  have ev : adjoin_generator_comparison (Φ t) c' ∘ c₀.symm =ᶠ[𝓝 (c₀ x)] (c' ∘ (c t).symm) ∘ fun y => φ (y, t) := eventually_of_mem arithmetic_lie_lift fun y hy => by
    show c' (Φ t (c₀.symm y)) = c' ((c t).symm (φ (y, t)))
    rw [← (L.eq t y hy).2, (c t).left_inv (L.eq t y hy).1]
  refine ⟨(ContDiffAt.comp (f := fun y => φ (y, t.1)) (c₀ x) h1 cf).congr_of_eventuallyEq ev, ?_⟩
  rw [trdeg_of_independent_coordinate_polynomials, ev.fderiv_eq, fderiv_comp (f := fun y => φ (y, t.1)) (c₀ x) (h1.differentiableAt (by simp)) (cf.differentiableAt (by simp))]
  exact (mul_pos h2 (L.det _ hD)).trans_eq (LinearMap.det_comp _ _).symm

end ProjectiveVarieties_1.centralizes_rational_vector.CoordinateProportionality
