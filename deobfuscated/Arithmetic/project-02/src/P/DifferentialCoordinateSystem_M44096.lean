import P.ValuationGrowthHypotheses_M42263

noncomputable section

namespace w_arith.SmoothCurve_1



namespace modular_generator_bound_holds

open Polynomial

variable {F K : Type} [Field F] [Field K] [Algebra F K]

def eval_polynomial_tower_2 (t y : K) : F[X][X] →+* K := eval₂RingHom (eval₂RingHom (algebraMap F K) t) y

def bind_constants_eq_eval (σ : F →+* ℂ) (z w : ℂ) : F[X][X] →+* ℂ := eval₂RingHom (eval₂RingHom σ z) w

def DifferentialCoordinateSystem (σ : F →+* ℂ) (z : ℂ) : Prop := ∀ p : F[X], p.eval₂ σ z = 0 → p = 0

theorem character_comp_polynomial_eval (σ : F →+* ℂ) (χ : K →+* ℂ) (hχ : χ.comp (algebraMap F K) = σ) (t y : K) :
    χ.comp (eval_polynomial_tower_2 t y) = bind_constants_eq_eval σ (χ t) (χ y) := by
  apply Polynomial.ringHom_ext
  · intro a
    simp only [eval_polynomial_tower_2, bind_constants_eq_eval, RingHom.coe_comp, Function.comp_apply, coe_eval₂RingHom, eval₂_C]
    rw [Polynomial.hom_eval₂, hχ]
  · simp [eval_polynomial_tower_2, bind_constants_eq_eval]

theorem clear (t : K) (p : (IntermediateField.adjoin F {t})[X]) :
    ∃ (R : F[X][X]) (c : F[X]), c.eval₂ (algebraMap F K) t ≠ 0 ∧
      R.map (eval₂RingHom (algebraMap F K) t) =
        C (c.eval₂ (algebraMap F K) t) * p.map (algebraMap (IntermediateField.adjoin F {t}) K) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨maximal_valuation_difference, c1, h1, e1⟩ := hp
    obtain ⟨has_prescribed_valuation_weights_1, c2, h2, e2⟩ := hq
    refine ⟨C c2 * maximal_valuation_difference + C c1 * has_prescribed_valuation_weights_1, c1 * c2, ?_, ?_⟩
    · rw [eval₂_mul]; exact mul_ne_zero h1 h2
    · rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, e1, e2, Polynomial.map_add,
        map_C, map_C]
      simp only [coe_eval₂RingHom, eval₂_mul, C_mul]
      ring
  | monomial n a =>
    obtain ⟨r, s, hrs⟩ := (IntermediateField.mem_adjoin_simple_iff F (a : K)).1 a.2
    by_cases hs : aeval t s = 0
    · refine ⟨0, 1, by simp, ?_⟩
      have : (a : K) = 0 := by rw [hrs, hs, div_zero]
      have ha : algebraMap (IntermediateField.adjoin F {t}) K a = 0 := this
      simp [ha]
    · refine ⟨monomial n r, s, by rwa [← aeval_def], ?_⟩
      have ha : algebraMap (IntermediateField.adjoin F {t}) K a = aeval t r / aeval t s := hrs
      rw [Polynomial.map_monomial, Polynomial.map_monomial, ha, C_mul_monomial, coe_eval₂RingHom,
        ← aeval_def, ← aeval_def, mul_div_cancel₀ _ hs]

theorem exists_relation_of_general_position (t w : K) (hw : IsIntegral (IntermediateField.adjoin F {t}) w) :
    ∃ R : F[X][X], R ≠ 0 ∧ eval_polynomial_tower_2 t w R = 0 ∧ (w ≠ 0 → R.coeff 0 ≠ 0) := by
  obtain ⟨R, c, hc, e⟩ := clear t (minpoly (IntermediateField.adjoin F {t}) w)
  have hp := minpoly.ne_zero hw
  have exi_115 : eval_polynomial_tower_2 t w R = 0 := by
    have : eval_polynomial_tower_2 t w R = (R.map (eval₂RingHom (algebraMap F K) t)).eval w := by
      rw [eval_map]; rfl
    rw [this, e, eval_mul, eval_C, eval_map]
    rw [show eval₂ (algebraMap (IntermediateField.adjoin F {t}) K) w
      (minpoly (IntermediateField.adjoin F {t}) w) = 0 from minpoly.aeval _ w, mul_zero]
  refine ⟨R, ?_, exi_115, ?_⟩
  · rintro rfl
    rw [Polynomial.map_zero, zero_eq_mul, C_eq_zero] at e
    rcases e with e | e
    · exact hc e
    · exact hp (Polynomial.map_injective _ (algebraMap _ K).injective (by simpa using e))
  · intro hw0 h0
    have := congrArg (fun q => q.coeff 0) e
    simp only [coeff_map, h0, map_zero, coeff_C_mul] at this
    exact mul_ne_zero hc ((_root_.map_ne_zero _).2 (minpoly.coeff_zero_ne_zero hw hw0)) this.symm

theorem exists_integral_derivation_witness (t y : K) (hy : IsIntegral (IntermediateField.adjoin F {t}) y) :
    ∃ Q : F[X][X], Q ≠ 0 ∧ eval_polynomial_tower_2 t y Q = 0 ∧
      ∀ h : F[X][X], h ≠ 0 → eval_polynomial_tower_2 t y h = 0 → Q.natDegree ≤ h.natDegree := by
  classical
  obtain ⟨R, hlo_118, hR, -⟩ := exists_relation_of_general_position t y hy
  have hex : ∃ n, ∃ h : F[X][X], h ≠ 0 ∧ eval_polynomial_tower_2 t y h = 0 ∧ h.natDegree = n := ⟨_, R, hlo_118, hR, rfl⟩
  obtain ⟨Q, h_ne_zero_368, hQ, h_loc_10099⟩ := Nat.find_spec hex
  exact ⟨Q, h_ne_zero_368, hQ, fun h h0 he => h_loc_10099 ▸ Nat.find_min' hex ⟨h, h0, he, rfl⟩⟩

theorem eval_derivative_ne_zero_of_minimal_degree [CharZero F] (t y : K) (ht : Transcendental F t) (Q : F[X][X]) (h_ne_zero_368 : Q ≠ 0)
    (hQ : eval_polynomial_tower_2 t y Q = 0) (stable_subspace_of_commuting_span : ∀ h : F[X][X], h ≠ 0 → eval_polynomial_tower_2 t y h = 0 → Q.natDegree ≤ h.natDegree) :
    eval_polynomial_tower_2 t y (derivative Q) ≠ 0 := by
  intro hd
  have hn : Q.natDegree ≠ 0 := by
    intro hn
    rw [eq_C_of_natDegree_eq_zero hn] at hQ h_ne_zero_368
    apply ht
    refine ⟨Q.coeff 0, fun h => h_ne_zero_368 (by rw [h, C_0]), ?_⟩
    simpa [eval_polynomial_tower_2, aeval_def] using hQ
  have has_matrix_derivative_at_ratio : derivative Q ≠ 0 := fun h => hn (derivative_eq_zero.1 h)
  exact absurd (stable_subspace_of_commuting_span _ has_matrix_derivative_at_ratio hd) (not_le.2 (natDegree_derivative_lt hn))

theorem kernel (σ : F →+* ℂ) (t y : K) (Q : F[X][X]) (h_ne_zero_368 : Q ≠ 0) (hQ : eval_polynomial_tower_2 t y Q = 0)
    (stable_subspace_of_commuting_span : ∀ h : F[X][X], h ≠ 0 → eval_polynomial_tower_2 t y h = 0 → Q.natDegree ≤ h.natDegree) (z w : ℂ)
    (hz : DifferentialCoordinateSystem σ z) (h_mem_1677 : bind_constants_eq_eval σ z w Q = 0) (h : F[X][X]) (he : eval_polynomial_tower_2 t y h = 0) :
    bind_constants_eq_eval σ z w h = 0 := by
  induction hn : h.natDegree using Nat.strong_induction_on generalizing h with
  | _ n ih =>
  by_cases h0 : h = 0
  · simp [h0]
  have hle := stable_subspace_of_commuting_span h h0 he
  set k := h.natDegree - Q.natDegree
  have h_le_4437 : Q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 h_ne_zero_368
  have hlh : h.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 h0
  set p := C Q.leadingCoeff * h
  set q := C h.leadingCoeff * Polynomial.X ^ k * Q
  have hp0 : p ≠ 0 := mul_ne_zero (by simpa using h_le_4437) h0
  have tan_101 : q ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by simpa using hlh) (pow_ne_zero _ Polynomial.X_ne_zero)) h_ne_zero_368
  have hpd : p.natDegree = n := by
    rw [natDegree_mul (by simpa using h_le_4437) h0, natDegree_C, zero_add, hn]
  have h_loc_3709 : q.natDegree = n := by
    rw [natDegree_mul (mul_ne_zero (by simpa using hlh) (pow_ne_zero _ Polynomial.X_ne_zero)) h_ne_zero_368,
      natDegree_mul (by simpa using hlh) (pow_ne_zero _ Polynomial.X_ne_zero), natDegree_C,
      natDegree_X_pow]
    omega
  have exists_weighted_homogeneous_monic_relation : (p - q).degree < p.degree := by
    apply degree_sub_lt
    · rw [degree_eq_natDegree hp0, degree_eq_natDegree tan_101, hpd, h_loc_3709]
    · exact hp0
    · simp only [p, q, leadingCoeff_mul, leadingCoeff_C, leadingCoeff_X_pow, mul_one]
      ring
  have he₁ : eval_polynomial_tower_2 t y (p - q) = 0 := by simp [p, q, he, hQ]
  have h_loc_11905 : bind_constants_eq_eval σ z w (p - q) = 0 := by
    by_cases h₁ : p - q = 0
    · rw [h₁, map_zero]
    · exact ih _ (hpd ▸ natDegree_lt_natDegree h₁ exists_weighted_homogeneous_monic_relation) _ he₁ rfl
  simp only [p, q, map_sub, map_mul, h_mem_1677, mul_zero, sub_zero] at h_loc_11905
  rcases mul_eq_zero.1 h_loc_11905 with h2 | h2
  · exact absurd (hz _ (by simpa [bind_constants_eq_eval] using h2)) h_le_4437
  · exact h2

theorem integral_tower_specialization (σ : F →+* ℂ) (t y : K) (Q : F[X][X]) (h_ne_zero_368 : Q ≠ 0) (hQ : eval_polynomial_tower_2 t y Q = 0)
    (stable_subspace_of_commuting_span : ∀ h : F[X][X], h ≠ 0 → eval_polynomial_tower_2 t y h = 0 → Q.natDegree ≤ h.natDegree)
    (hint : ∀ v : K, IsIntegral (IntermediateField.adjoin F {t}) v) (z w : ℂ)
    (hz : DifferentialCoordinateSystem σ z) (h_mem_1677 : bind_constants_eq_eval σ z w Q = 0) (h : F[X][X]) (he : bind_constants_eq_eval σ z w h = 0) :
    eval_polynomial_tower_2 t y h = 0 := by
  by_contra eva_108
  obtain ⟨R, -, hR, hlo_118⟩ := exists_relation_of_general_position t (eval_polynomial_tower_2 t y h) (hint _)
  have h1 : eval_polynomial_tower_2 t y (R.comp h) = 0 := by
    simp only [eval_polynomial_tower_2, coe_eval₂RingHom, eval₂_comp] at hR ⊢
    exact hR
  have h2 := kernel σ t y Q h_ne_zero_368 hQ stable_subspace_of_commuting_span z w hz h_mem_1677 _ h1
  simp only [bind_constants_eq_eval, coe_eval₂RingHom, eval₂_comp] at h2 he
  rw [he, eval₂_at_zero] at h2
  exact hlo_118 eva_108 (hz _ h2)

end modular_generator_bound_holds

namespace modular_generator_bound_holds

open Polynomial

variable {F K : Type} [Field F] [Field K] [Algebra F K]

theorem exists_realization_with_prescribed_basis (t y : K) (hadj : IntermediateField.adjoin F {t, y} = ⊤) (ρ : F[X][X] →+* ℂ)
    (exists_det_difference_representation : ∀ h, eval_polynomial_tower_2 t y h = 0 ↔ ρ h = 0) : ∃ χ : K →+* ℂ, χ.comp (eval_polynomial_tower_2 t y) = ρ := by
  classical
  set f := (eval_polynomial_tower_2 (F := F) t y).rangeRestrict
  have hs : Function.Surjective f := RingHom.rangeRestrict_surjective _
  let h_loc_17941 : (eval_polynomial_tower_2 (F := F) t y).range →+* ℂ :=
    f.liftOfRightInverse (Function.surjInv hs) (Function.rightInverse_surjInv hs)
      ⟨ρ, fun h hh => by
        rw [RingHom.mem_ker] at hh ⊢
        exact (exists_det_difference_representation h).1 (by simpa [f] using congrArg Subtype.val hh)⟩
  have h_le_5125 : ∀ h, h_loc_17941 (f h) = ρ h := fun h => RingHom.liftOfRightInverse_comp_apply _ _ _ _ h
  have hinj : Function.Injective h_loc_17941 := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    obtain ⟨h, rfl⟩ := hs a
    rw [h_le_5125] at ha
    exact Subtype.ext (by simpa [f] using (exists_det_difference_representation h).2 ha)
  have : IsFractionRing (eval_polynomial_tower_2 (F := F) t y).range K := by
    apply IsFractionRing.of_field
    intro v
    have wed_100 : v ∈ IntermediateField.adjoin F {t, y} := hadj ▸ IntermediateField.mem_top
    obtain ⟨r, hr, s, hs', rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 wed_100
    have key : ∀ x ∈ Algebra.adjoin F {t, y}, x ∈ (eval_polynomial_tower_2 (F := F) t y).range := by
      intro x hx
      induction hx using Algebra.adjoin_induction with
      | mem x hx =>
        rcases hx with rfl | hx
        · exact ⟨C Polynomial.X, by simp [eval_polynomial_tower_2]⟩
        · rw [Set.mem_singleton_iff] at hx
          subst hx
          exact ⟨Polynomial.X, by simp [eval_polynomial_tower_2]⟩
      | algebraMap r => exact ⟨C (C r), by simp [eval_polynomial_tower_2]⟩
      | add a b _ _ ha hb => exact add_mem ha hb
      | mul a b _ _ ha hb => exact mul_mem ha hb
    exact ⟨⟨r, key r hr⟩, ⟨s, key s hs'⟩, rfl⟩
  refine ⟨IsFractionRing.lift (K := K) hinj, ?_⟩
  refine RingHom.ext fun h => ?_
  show IsFractionRing.lift (K := K) hinj (eval_polynomial_tower_2 t y h) = ρ h
  rw [← h_le_5125, ← IsFractionRing.lift_algebraMap (K := K) hinj (f h)]
  rfl

theorem countable_polynomial [Countable F] : Countable F[X] := by
  exact Function.Injective.countable (f := Polynomial.toFinsupp) Polynomial.toFinsupp_injective

theorem countable_bad_differential_coordinates [Countable F] (σ : F →+* ℂ) : {z : ℂ | ¬ DifferentialCoordinateSystem σ z}.Countable := by
  have hsub : {z : ℂ | ¬ DifferentialCoordinateSystem σ z} ⊆ ⋃ p : {p : F[X] // p ≠ 0}, {z | (p.1.map σ).IsRoot z} := by
    intro z hz
    simp only [Set.mem_ofPred_eq, DifferentialCoordinateSystem, not_forall] at hz
    obtain ⟨p, hp, hp0⟩ := hz
    exact Set.mem_iUnion.2 ⟨⟨p, hp0⟩, by simpa [IsRoot, eval_map] using hp⟩
  have := countable_polynomial (F := F)
  refine Set.Countable.mono hsub (Set.countable_iUnion fun p => ?_)
  exact (Polynomial.finite_setOfPred_isRoot
    ((Polynomial.map_ne_zero_iff σ.injective).2 p.2)).countable

theorem dense_differential_coordinates [Countable F] (σ : F →+* ℂ) : Dense {z : ℂ | DifferentialCoordinateSystem σ z} := by
  have := (countable_bad_differential_coordinates σ).dense_compl ℂ
  simpa [Set.compl_ofPred] using this

theorem formally_smooth_lift (σ : F →+* ℂ) (χ : K →+* ℂ) (hχ : χ.comp (algebraMap F K) = σ) (t : K)
    (ht : Transcendental F t) : DifferentialCoordinateSystem σ (χ t) := by
  intro p hp
  by_contra hp0
  apply ht
  refine ⟨p, hp0, ?_⟩
  apply χ.injective
  rw [map_zero, aeval_def, Polynomial.hom_eval₂, hχ, hp]

end modular_generator_bound_holds


namespace modular_generator_bound_holds

open Polynomial

open Filter Topology

variable {F K : Type} [Field F] [Field K] [Algebra F K]

def bounded_comparison_of_total_degree (σ : F →+* ℂ) (Q : F[X][X]) (v : ℂ × ℂ) : ℂ := bind_constants_eq_eval σ v.1 v.2 Q

theorem eval_eq_sum_support_1 (σ : F →+* ℂ) (Q : F[X][X]) (v : ℂ × ℂ) :
    bounded_comparison_of_total_degree σ Q v = ∑ i ∈ Q.support, ((Q.coeff i).map σ).eval v.1 * v.2 ^ i := by
  simp [bounded_comparison_of_total_degree, bind_constants_eq_eval, eval₂_eq_sum, Polynomial.sum_def, eval_map]

theorem cont_diff_polynomial_comparison (σ : F →+* ℂ) (Q : F[X][X]) (n : WithTop ℕ∞) : ContDiff ℂ n (bounded_comparison_of_total_degree σ Q) := by
  have e : bounded_comparison_of_total_degree σ Q = fun v => ∑ i ∈ Q.support, ((Q.coeff i).map σ).eval v.1 * v.2 ^ i :=
    funext (eval_eq_sum_support_1 σ Q)
  rw [e]
  refine ContDiff.sum fun i _ => ?_
  refine ContDiff.mul ?_ (contDiff_snd.pow i)
  have h := Polynomial.contDiff_aeval (𝕜 := ℂ) ((Q.coeff i).map σ) n
  simp only [coe_aeval_eq_eval] at h
  exact h.comp contDiff_fst

theorem differentiable_on_bind_constants (σ : F →+* ℂ) (h : F[X][X]) (g : ℂ → ℂ) (U : Set ℂ)
    (hg : DifferentiableOn ℂ g U) : DifferentiableOn ℂ (fun z => bind_constants_eq_eval σ z (g z) h) U :=
  ((cont_diff_polynomial_comparison σ h 1).differentiable one_ne_zero).comp_differentiableOn
    (differentiableOn_id.prodMk hg)

theorem homogeneous_pullback_comparison (σ : F →+* ℂ) (Q : F[X][X]) (z₀ w₀ : ℂ) (h0 : bind_constants_eq_eval σ z₀ w₀ Q = 0)
    (hd : bind_constants_eq_eval σ z₀ w₀ (derivative Q) ≠ 0) :
    ∃ (U V : Set ℂ) (g : ℂ → ℂ), IsOpen U ∧ IsOpen V ∧ z₀ ∈ U ∧ w₀ ∈ V ∧
      DifferentiableOn ℂ g U ∧ (∀ z ∈ U, g z ∈ V ∧ bind_constants_eq_eval σ z (g z) Q = 0) ∧
        ∀ z ∈ U, ∀ w ∈ V, bind_constants_eq_eval σ z w Q = 0 → w = g z := by
  have cdf : ContDiffAt ℂ 1 (bounded_comparison_of_total_degree σ Q) (z₀, w₀) := (cont_diff_polynomial_comparison σ Q 1).contDiffAt
  have exists_factorial_unit_bound : (1 : WithTop ℕ∞) ≠ 0 := one_ne_zero
  have shear_error_le_max : HasDerivAt (fun w => bounded_comparison_of_total_degree σ Q (z₀, w)) (bind_constants_eq_eval σ z₀ w₀ (derivative Q)) w₀ := by
    have := (Q.map (eval₂RingHom σ z₀)).hasDerivAt w₀
    simpa [bounded_comparison_of_total_degree, bind_constants_eq_eval, eval_map, derivative_map] using this
  have hinv : (fderiv ℂ (bounded_comparison_of_total_degree σ Q) (z₀, w₀) ∘SL ContinuousLinearMap.inr ℂ ℂ ℂ).IsInvertible := by
    have h1 : HasFDerivAt (fun w => bounded_comparison_of_total_degree σ Q (z₀, w))
        (fderiv ℂ (bounded_comparison_of_total_degree σ Q) (z₀, w₀) ∘L ContinuousLinearMap.inr ℂ ℂ ℂ) w₀ :=
      (((cont_diff_polynomial_comparison σ Q 1).differentiable exists_factorial_unit_bound) (z₀, w₀)).hasFDerivAt.comp w₀
        (hasFDerivAt_prodMk_right z₀ w₀)
    have heq := h1.unique shear_error_le_max.hasFDerivAt
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 _ hd), ?_⟩
    rw [heq]
    ext1
    simp
  set g := cdf.implicitFunction exists_factorial_unit_bound hinv with hg
  have hiff := cdf.eventually_apply_eq_iff_implicitFunction exists_factorial_unit_bound hinv
  have homogeneous_component_eq_self_1 : g z₀ = w₀ := cdf.implicitFunction_apply_self exists_factorial_unit_bound hinv
  have hcd : ∀ᶠ z in 𝓝 z₀, ContDiffAt ℂ 1 g z :=
    (cdf.contDiffAt_implicitFunction exists_factorial_unit_bound hinv).eventually (by simp)
  have hcont : ContinuousAt g z₀ := (cdf.contDiffAt_implicitFunction exists_factorial_unit_bound hinv).continuousAt
  have hpu : bounded_comparison_of_total_degree σ Q (z₀, w₀) = 0 := h0
  obtain ⟨U₁, V, hU₁, hz₁, hV, hw₁, hsub⟩ := mem_nhds_prod_iff'.1 hiff
  have hgV : g ⁻¹' V ∈ 𝓝 z₀ := hcont.preimage_mem_nhds (hV.mem_nhds (homogeneous_component_eq_self_1 ▸ hw₁))
  obtain ⟨U, h_loc_11555, hU, h_loc_11508⟩ := mem_nhds_iff.1 (inter_mem (inter_mem (hU₁.mem_nhds hz₁) hcd) hgV)
  refine ⟨U, V, g, hU, hV, h_loc_11508, hw₁, fun z hz => ?_, fun z hz => ?_, fun z hz w hw hzw => ?_⟩
  · have hc : ContDiffAt ℂ 1 g z := (h_loc_11555 hz).1.2
    exact (hc.differentiableAt one_ne_zero).differentiableWithinAt
  · refine ⟨(h_loc_11555 hz).2, ?_⟩
    have := (hsub ⟨(h_loc_11555 hz).1.1, (h_loc_11555 hz).2⟩ : (z, g z) ∈ _)
    have h' := (this : bounded_comparison_of_total_degree σ Q (z, g z) = bounded_comparison_of_total_degree σ Q (z₀, w₀) ↔ g z = g z).2 rfl
    rw [hpu] at h'
    exact h'
  · have := (hsub ⟨(h_loc_11555 hz).1.1, hw⟩ : (z, w) ∈ _)
    have h' := (this : bounded_comparison_of_total_degree σ Q (z, w) = bounded_comparison_of_total_degree σ Q (z₀, w₀) ↔ g z = w)
    exact (h'.1 (by rw [hpu]; exact hzw)).symm

end modular_generator_bound_holds

namespace modular_generator_bound_holds

open Polynomial

open Filter Topology

variable {F K : Type} [Field F] [Field K] [Algebra F K]

theorem analytic_branch_of_minimal_polynomial [Countable F] (σ : F →+* ℂ) (t y : K) (Q : F[X][X]) (h_ne_zero_368 : Q ≠ 0)
    (hQ : eval_polynomial_tower_2 t y Q = 0)
    (stable_subspace_of_commuting_span : ∀ h : F[X][X], h ≠ 0 → eval_polynomial_tower_2 t y h = 0 → Q.natDegree ≤ h.natDegree)
    (U : Set ℂ) (hU : IsOpen U) (g : ℂ → ℂ) (hg : DifferentiableOn ℂ g U)
    (h_loc_7537 : ∀ z ∈ U, bind_constants_eq_eval σ z (g z) Q = 0) (h : F[X][X]) (he : eval_polynomial_tower_2 t y h = 0) :
    ∀ z ∈ U, bind_constants_eq_eval σ z (g z) h = 0 :=
  Set.EqOn.of_subset_closure (s := U ∩ {z | DifferentialCoordinateSystem σ z}) (t := U)
    (f := fun z => bind_constants_eq_eval σ z (g z) h) (g := fun _ => (0 : ℂ))
    (fun z hz => kernel σ t y Q h_ne_zero_368 hQ stable_subspace_of_commuting_span z (g z) hz.2 (h_loc_7537 z hz.1) h he)
    (differentiable_on_bind_constants σ h g U hg).continuousOn continuousOn_const
    Set.inter_subset_left ((dense_differential_coordinates σ).open_subset_closure_inter hU)

theorem differential_cover_transform (t y : K) (hadj : IntermediateField.adjoin F {t, y} = ⊤) (v : K) :
    ∃ p : F[X][X] × F[X][X], eval_polynomial_tower_2 t y p.2 ≠ 0 ∧ v = eval_polynomial_tower_2 t y p.1 / eval_polynomial_tower_2 t y p.2 := by
  have wed_100 : v ∈ IntermediateField.adjoin F {t, y} := hadj ▸ IntermediateField.mem_top
  obtain ⟨r, hr, s, hs', rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 wed_100
  have key : ∀ x ∈ Algebra.adjoin F {t, y}, x ∈ (eval_polynomial_tower_2 (F := F) t y).range := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with rfl | hx
      · exact ⟨C Polynomial.X, by simp [eval_polynomial_tower_2]⟩
      · rw [Set.mem_singleton_iff] at hx
        subst hx
        exact ⟨Polynomial.X, by simp [eval_polynomial_tower_2]⟩
    | algebraMap r => exact ⟨C (C r), by simp [eval_polynomial_tower_2]⟩
    | add a b _ _ ha hb => exact add_mem ha hb
    | mul a b _ _ ha hb => exact mul_mem ha hb
  by_cases hs0 : s = 0
  · exact ⟨(0, 1), by simp, by simp [hs0]⟩
  obtain ⟨a, rfl⟩ := key r hr
  obtain ⟨b, rfl⟩ := key s hs'
  exact ⟨(a, b), hs0, rfl⟩

theorem analytic_realization_of_field_relations (σ : F →+* ℂ) (t y : K) (hadj : IntermediateField.adjoin F {t, y} = ⊤)
    (U : Set ℂ) (hU : IsOpen U) (g : ℂ → ℂ) (hg : DifferentiableOn ℂ g U)
    (exists_det_difference_representation : ∀ h, eval_polynomial_tower_2 t y h = 0 → ∀ z ∈ U, bind_constants_eq_eval σ z (g z) h = 0)
    (χ : K →+* ℂ) (hχ : χ.comp (algebraMap F K) = σ) (h_ne_zero_439 : χ t ∈ U) (h_loc_5658 : χ y = g (χ t))
    (u d : K) (hud : KaehlerDifferential.D F K u = d • KaehlerDifferential.D F K t)
    (a b : F[X][X]) (hb : eval_polynomial_tower_2 t y b ≠ 0) (hu : u = eval_polynomial_tower_2 t y a / eval_polynomial_tower_2 t y b) :
    χ d = deriv (fun z => bind_constants_eq_eval σ z (g z) a / bind_constants_eq_eval σ z (g z) b) (χ t) := by
  classical
  set z₁ := χ t with hz₁
  have com_102 : ∀ h, bind_constants_eq_eval σ z₁ (g z₁) h = χ (eval_polynomial_tower_2 t y h) := by
    intro h
    rw [← h_loc_5658, ← character_comp_polynomial_eval σ χ hχ t y]
    rfl
  have hdiff : ∀ h, DifferentiableAt ℂ (fun z => bind_constants_eq_eval σ z (g z) h) z₁ := fun h =>
    (differentiable_on_bind_constants σ h g U hg).differentiableAt (hU.mem_nhds h_ne_zero_439)
  have eva_108 : ∀ b, eval_polynomial_tower_2 t y b ≠ 0 → ∀ᶠ z in 𝓝 z₁, bind_constants_eq_eval σ z (g z) b ≠ 0 := fun b hb =>
    (hdiff b).continuousAt.eventually_ne (by rw [com_102]; exact (_root_.map_ne_zero χ).2 hb)
  choose r hr0 hr using differential_cover_transform t y hadj
  let φ : K → ℂ → ℂ := fun v z => bind_constants_eq_eval σ z (g z) (r v).1 / bind_constants_eq_eval σ z (g z) (r v).2
  have h_loc_18476 : ∀ v a b, eval_polynomial_tower_2 t y b ≠ 0 → v = eval_polynomial_tower_2 t y a / eval_polynomial_tower_2 t y b →
      φ v =ᶠ[𝓝 z₁] fun z => bind_constants_eq_eval σ z (g z) a / bind_constants_eq_eval σ z (g z) b := by
    intro v a b hb wed_100
    have hk : eval_polynomial_tower_2 t y ((r v).1 * b - a * (r v).2) = 0 := by
      rw [map_sub, map_mul, map_mul, sub_eq_zero]
      have h2 : eval_polynomial_tower_2 t y a / eval_polynomial_tower_2 t y b = eval_polynomial_tower_2 t y (r v).1 / eval_polynomial_tower_2 t y (r v).2 := by
        rw [← wed_100]; exact hr v
      rw [div_eq_div_iff hb (hr0 v)] at h2
      exact h2.symm
    filter_upwards [hU.mem_nhds h_ne_zero_439, eva_108 _ (hr0 v), eva_108 _ hb] with z hz h1 h2
    have := exists_det_difference_representation _ hk z hz
    rw [map_sub, map_mul, map_mul, sub_eq_zero] at this
    show bind_constants_eq_eval σ z (g z) (r v).1 / bind_constants_eq_eval σ z (g z) (r v).2 = _
    rw [div_eq_div_iff h1 h2]
    exact this
  have hδ : ∀ v a b, eval_polynomial_tower_2 t y b ≠ 0 → v = eval_polynomial_tower_2 t y a / eval_polynomial_tower_2 t y b →
      deriv (φ v) z₁ = deriv (fun z => bind_constants_eq_eval σ z (g z) a / bind_constants_eq_eval σ z (g z) b) z₁ :=
    fun v a b hb wed_100 => (h_loc_18476 v a b hb wed_100).deriv_eq
  have hdi_100 : ∀ a b, eval_polynomial_tower_2 t y b ≠ 0 →
      DifferentiableAt ℂ (fun z => bind_constants_eq_eval σ z (g z) a / bind_constants_eq_eval σ z (g z) b) z₁ :=
    fun a b hb => (hdiff a).div (hdiff b) (by rw [com_102]; exact (_root_.map_ne_zero χ).2 hb)
  have h_loc_4289 : ∀ v, φ v z₁ = χ v := by
    intro v
    show bind_constants_eq_eval σ z₁ (g z₁) (r v).1 / bind_constants_eq_eval σ z₁ (g z₁) (r v).2 = χ v
    rw [com_102, com_102, ← map_div₀, ← hr v]
  letI : Algebra K ℂ := χ.toAlgebra
  letI : Algebra F ℂ := σ.toAlgebra
  haveI : IsScalarTower F K ℂ := IsScalarTower.of_algebraMap_eq fun c => by
    rw [RingHom.algebraMap_toAlgebra, RingHom.algebraMap_toAlgebra, ← hχ]
    rfl
  let h_loc_15714 : K →ₗ[F] ℂ :=
    { toFun := fun v => deriv (φ v) z₁
      map_add' := by
        intro v1 v2
        have hb1 := hr0 v1
        have hb2 := hr0 v2
        have e : v1 + v2 = eval_polynomial_tower_2 t y ((r v1).1 * (r v2).2 + (r v2).1 * (r v1).2) /
            eval_polynomial_tower_2 t y ((r v1).2 * (r v2).2) := by
          conv_lhs => rw [hr v1, hr v2]
          rw [map_add, map_mul, map_mul, map_mul, div_add_div _ _ hb1 hb2]
          ring
        show deriv (φ (v1 + v2)) z₁ = deriv (φ v1) z₁ + deriv (φ v2) z₁
        rw [hδ _ _ _ (by rw [map_mul]; exact mul_ne_zero hb1 hb2) e,
          ← deriv_add (hdi_100 _ _ hb1) (hdi_100 _ _ hb2)]
        apply Filter.EventuallyEq.deriv_eq
        filter_upwards [eva_108 _ hb1, eva_108 _ hb2] with z h1 h2
        simp only [Pi.add_apply, map_add, map_mul]
        rw [div_add_div _ _ h1 h2]
        ring
      map_smul' := by
        intro c v
        have hb1 := hr0 v
        have e : c • v = eval_polynomial_tower_2 t y (C (C c) * (r v).1) / eval_polynomial_tower_2 t y (r v).2 := by
          conv_lhs => rw [hr v]
          rw [map_mul, Algebra.smul_def, mul_div_assoc]
          simp [eval_polynomial_tower_2]
        show deriv (φ (c • v)) z₁ = σ.toAlgebra.toSMul.smul c (deriv (φ v) z₁)
        rw [hδ _ _ _ hb1 e]
        have : (fun z => bind_constants_eq_eval σ z (g z) (C (C c) * (r v).1) / bind_constants_eq_eval σ z (g z) (r v).2) =
            fun z => σ c * (bind_constants_eq_eval σ z (g z) (r v).1 / bind_constants_eq_eval σ z (g z) (r v).2) := by
          funext z
          simp [bind_constants_eq_eval, mul_div_assoc]
        rw [this, deriv_const_mul _ (hdi_100 _ _ hb1)]
        rfl }
  let D' : Derivation F K ℂ := Derivation.mk' h_loc_15714 (by
    intro v1 v2
    have hb1 := hr0 v1
    have hb2 := hr0 v2
    have e : v1 * v2 = eval_polynomial_tower_2 t y ((r v1).1 * (r v2).1) / eval_polynomial_tower_2 t y ((r v1).2 * (r v2).2) := by
      conv_lhs => rw [hr v1, hr v2]
      rw [map_mul, map_mul, div_mul_div_comm]
    show deriv (φ (v1 * v2)) z₁ = χ v1 * deriv (φ v2) z₁ + χ v2 * deriv (φ v1) z₁
    rw [hδ _ _ _ (by rw [map_mul]; exact mul_ne_zero hb1 hb2) e]
    have : (fun z => bind_constants_eq_eval σ z (g z) ((r v1).1 * (r v2).1) / bind_constants_eq_eval σ z (g z) ((r v1).2 * (r v2).2)) =
        φ v1 * φ v2 := by
      funext z
      simp only [Pi.mul_apply, φ, map_mul]
      rw [mul_div_mul_comm]
    have d1 : DifferentiableAt ℂ (φ v1) z₁ := hdi_100 _ _ hb1
    have d2 : DifferentiableAt ℂ (φ v2) z₁ := hdi_100 _ _ hb2
    rw [this, deriv_mul d1 d2, h_loc_4289, h_loc_4289]
    ring)
  have hD := congrArg D'.liftKaehlerDifferential hud
  rw [LinearMap.map_smul, Derivation.liftKaehlerDifferential_comp_D,
    Derivation.liftKaehlerDifferential_comp_D] at hD
  have h_loc_9617 : D' t = 1 := by
    show deriv (φ t) z₁ = 1
    rw [hδ t (C Polynomial.X) 1 (by simp) (by simp [eval_polynomial_tower_2])]
    simp [bind_constants_eq_eval]
  have h_loc_14607 : D' u = deriv (fun z => bind_constants_eq_eval σ z (g z) a / bind_constants_eq_eval σ z (g z) b) z₁ := hδ u a b hb hu
  rw [h_loc_9617, h_loc_14607] at hD
  rw [hD]
  show χ d = χ d * 1
  rw [mul_one]

end modular_generator_bound_holds

theorem modular_generator_bound_holds : modular_generator_bound_1 := by
  intro G F K _ _ _ _ hK σ t y u d χ₀ ht hadj hud
  classical
  have h_loc_18314 : Countable F := (Module.finBasis ℚ F).equivFun.injective.countable
  have hfin : FiniteDimensional (IntermediateField.adjoin F {t}) K :=
    by
      have hK' := hK
      unfold IsFunctionField_1 at hK'
      exact (G.toSlopeComparisonHypotheses.finite_index_condition_42 F K hK'.1).1 t ht
  have hint : ∀ v : K, IsIntegral (IntermediateField.adjoin F {t}) v := fun v =>
    IsIntegral.of_finite _ v
  obtain ⟨Q, h_ne_zero_368, hQ, stable_subspace_of_commuting_span⟩ := modular_generator_bound_holds.exists_integral_derivation_witness t y (hint y)
  have h_diff_32 : ∀ χ : ProjectiveCoordinateCover K σ, ∀ h,
      modular_generator_bound_holds.bind_constants_eq_eval σ (χ.1 t) (χ.1 y) h = χ.1 (modular_generator_bound_holds.eval_polynomial_tower_2 t y h) := by
    intro χ h
    rw [← modular_generator_bound_holds.character_comp_polynomial_eval σ χ.1 χ.2 t y]
    rfl
  have h0 : modular_generator_bound_holds.bind_constants_eq_eval σ (χ₀.1 t) (χ₀.1 y) Q = 0 := by rw [h_diff_32, hQ, map_zero]
  have hd : modular_generator_bound_holds.bind_constants_eq_eval σ (χ₀.1 t) (χ₀.1 y) (Polynomial.derivative Q) ≠ 0 := by
    rw [h_diff_32]
    exact (_root_.map_ne_zero _).2 (modular_generator_bound_holds.eval_derivative_ne_zero_of_minimal_degree t y ht Q h_ne_zero_368 hQ stable_subspace_of_commuting_span)
  obtain ⟨U₀, V, g, hU₀, hV, hz₀, hw₀, hg, hgU, huniq⟩ :=
    modular_generator_bound_holds.homogeneous_pullback_comparison σ Q (χ₀.1 t) (χ₀.1 y) h0 hd
  have exists_det_difference_representation := modular_generator_bound_holds.analytic_branch_of_minimal_polynomial σ t y Q h_ne_zero_368 hQ stable_subspace_of_commuting_span U₀ hU₀ g hg
    (fun z hz => (hgU z hz).2)
  obtain ⟨⟨a, b⟩, hb, hu⟩ := modular_generator_bound_holds.differential_cover_transform t y hadj u
  simp only at hb hu
  have hyg : ∀ χ : ProjectiveCoordinateCover K σ, χ.1 t ∈ U₀ → χ.1 y ∈ V → χ.1 y = g (χ.1 t) := fun χ h1 h2 =>
    huniq _ h1 _ h2 (by rw [h_diff_32, hQ, map_zero])
  have noe_100 := modular_generator_bound_holds.differentiable_on_bind_constants σ b g U₀ hg
  set U := U₀ ∩ (fun z => modular_generator_bound_holds.bind_constants_eq_eval σ z (g z) b) ⁻¹' {0}ᶜ with h_arg_1752
  refine ⟨U, V, fun z => modular_generator_bound_holds.bind_constants_eq_eval σ z (g z) a / modular_generator_bound_holds.bind_constants_eq_eval σ z (g z) b,
    noe_100.continuousOn.isOpen_inter_preimage hU₀ isOpen_compl_singleton, hV, ⟨hz₀, ?_⟩, hw₀,
    ?_, ?_, ?_⟩
  · show modular_generator_bound_holds.bind_constants_eq_eval σ (χ₀.1 t) (g (χ₀.1 t)) b ≠ 0
    rw [← hyg χ₀ hz₀ hw₀, h_diff_32]
    exact (_root_.map_ne_zero _).2 hb
  · exact ((modular_generator_bound_holds.differentiable_on_bind_constants σ a g U₀ hg).mono Set.inter_subset_left).div
      (noe_100.mono Set.inter_subset_left) fun z hz => hz.2
  · intro χ h1 h2
    have hy := hyg χ h1.1 h2
    refine ⟨?_, modular_generator_bound_holds.analytic_realization_of_field_relations σ t y hadj U₀ hU₀ g hg exists_det_difference_representation χ.1 χ.2 h1.1 hy u d hud a b
      hb hu⟩
    show χ.1 u = modular_generator_bound_holds.bind_constants_eq_eval σ (χ.1 t) (g (χ.1 t)) a /
      modular_generator_bound_holds.bind_constants_eq_eval σ (χ.1 t) (g (χ.1 t)) b
    rw [← hy, h_diff_32, h_diff_32, ← map_div₀, ← hu]
  · intro z hz hgen
    have h_ne_zero_105 := hgU z hz.1
    obtain ⟨χ, hχ⟩ := modular_generator_bound_holds.exists_realization_with_prescribed_basis t y hadj (modular_generator_bound_holds.bind_constants_eq_eval σ z (g z)) fun h =>
      ⟨modular_generator_bound_holds.kernel σ t y Q h_ne_zero_368 hQ stable_subspace_of_commuting_span z (g z) hgen h_ne_zero_105.2 h,
        modular_generator_bound_holds.integral_tower_specialization σ t y Q h_ne_zero_368 hQ stable_subspace_of_commuting_span hint z (g z) hgen h_ne_zero_105.2 h⟩
    have happ : ∀ h, χ (modular_generator_bound_holds.eval_polynomial_tower_2 t y h) = modular_generator_bound_holds.bind_constants_eq_eval σ z (g z) h := fun h =>
      RingHom.congr_fun hχ h
    have hσ : χ.comp (algebraMap F K) = σ := by
      refine RingHom.ext fun c => ?_
      have := happ (Polynomial.C (Polynomial.C c))
      simp only [modular_generator_bound_holds.eval_polynomial_tower_2, modular_generator_bound_holds.bind_constants_eq_eval, Polynomial.coe_eval₂RingHom,
        Polynomial.eval₂_C] at this
      exact this
    refine ⟨⟨χ, hσ⟩, ?_, ?_⟩
    · have := happ (Polynomial.C Polynomial.X)
      simpa [modular_generator_bound_holds.eval_polynomial_tower_2, modular_generator_bound_holds.bind_constants_eq_eval] using this
    · have := happ Polynomial.X
      simp only [modular_generator_bound_holds.eval_polynomial_tower_2, modular_generator_bound_holds.bind_constants_eq_eval, Polynomial.coe_eval₂RingHom,
        Polynomial.eval₂_X] at this
      show χ y ∈ V
      rw [this]
      exact h_ne_zero_105.1

end w_arith.SmoothCurve_1
