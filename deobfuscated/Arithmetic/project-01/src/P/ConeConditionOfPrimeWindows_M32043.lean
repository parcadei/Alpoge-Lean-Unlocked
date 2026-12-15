import P.ExistsGeometricBoundOfGenerators_M19575
import P.ProjectiveCoordinateCondition_M71016
import P.ExistsAuxiliaryOfOrbitApproximation_M12172
import P.BoundedParameterFieldCondition_M02884
import P.ExistsGroupHomOfMulOnPoints_M84162

namespace NumberFieldEmbeddings_1

open ComplexArithmetic.K Eff_100 CategoryTheory
open private exists_group_hom_of_mul_on_points from P.ExistsGroupHomOfMulOnPoints_M84162

variable {K : Equ_100} {A : Abe_100 K} {e : Alg_100 →+* ℂ} {g k N m : ℕ}

section
variable {c δ : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {Ω' : Matrix (Fin c) (Fin c) ℂ} {T : V (Fin c) →ₗ[ℝ] V (Fin g)}

open Matrix in
private theorem PeriodMapCompatibility.map_injective_1 (h : PeriodMapCompatibility Ω Ω' T) : Function.Injective T := by
  refine (injective_iff_map_eq_zero _).2 fun a e => ?_
  have e' := h.form a (-a.2, a.1)
  rw [e] at e'
  simp only [sym, Prod.fst_zero, Prod.snd_zero, zero_dotProduct, dotProduct_neg, sub_neg_eq_add, sub_zero] at e'
  have h₁ : 0 ≤ a.1 ⬝ᵥ a.1 := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have h₂ : 0 ≤ a.2 ⬝ᵥ a.2 := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  exact Prod.ext (dotProduct_self_eq_zero.1 (by linarith)) (dotProduct_self_eq_zero.1 (by linarith))

private theorem AbelianUniformizationData.exists_lattice_kernel_model {σ : K →+* ℂ} (X : AbelianUniformizationData A σ g k N m) (N₀ : N ≠ 0)
    (hN : Even N) (h : PeriodMapCompatibility X.Ω Ω' T) (δ₀ : δ ≠ 0) (exponent : ∀ l, δ • exists_kernel_vector_or_bounded_multiplier l ∈ period_preimage_subgroup T) :
    ∃ f Λ, Pro_100 f Λ ∧ (∀ a, eve_101 Ω' a ∈ Λ ↔ X.exists_ring_model_of_galois_rat_func (T a) = 0) ∧
      ∀ a, ∃ κ : ℂ, κ ≠ 0 ∧ (X.form · (T a)) = κ • f (eve_101 Ω' a) := by
  obtain ⟨f, Λ, E, mem, value⟩ := X.exists_lattice_embedding_with_scale N₀ hN
  obtain ⟨P, hP⟩ := X.exi_130.exists_continuous_linear_equiv_uniformization
  obtain ⟨Q, hQ⟩ := h.exi_130.exists_continuous_linear_equiv_uniformization
  obtain ⟨M, hM⟩ := h.linear
  let B : (Fin c → ℂ) →L[ℂ] (Fin g → ℂ) := M.mulVecLin.toContinuousLinearMap
  have hB (a) : B (eve_101 Ω' a) = eve_101 X.Ω (T a) := (hM a).symm
  have mem' (a) : B (eve_101 Ω' a) ∈ Λ ↔ X.exists_ring_model_of_galois_rat_func (T a) = 0 := hB a ▸ mem _
  refine ⟨f ∘ B, Λ.comap B.toLinearMap.toAddMonoidHom,
    ⟨E.differentiable.comp B.differentiable, fun z => E.ne_zero _, fun z t κ q => ?_, fun z w => ?_,
      Q '' Metric.closedBall 0 (k * δ), (isCompact_closedBall _ _).image Q.continuous, fun z => ?_⟩, mem',
    fun a => by simpa only [Function.comp_apply, hB] using value (T a)⟩
  · rw [fderiv_comp z (E.differentiable _) B.differentiableAt, B.fderiv] at q
    obtain ⟨a, rfl⟩ := Q.surjective t
    have e : B (Q a) = 0 := E.projective_derivative_injective _ _ _ q
    rw [hQ, hB, ← hP, P.map_eq_zero_iff, map_eq_zero_iff _ h.map_injective_1] at e
    rw [e, map_zero]
  · exact (E.fibre _ _).trans (by rw [← map_sub]; rfl)
  · obtain ⟨a, rfl⟩ := Q.surjective z
    have p : (0 : ℝ) < k * δ := by have := X.ne_zero; positivity
    obtain ⟨a, rfl⟩ : ∃ a', ((k : ℝ) * δ) • a' = a := ⟨_, smul_inv_smul₀ p.ne' a⟩
    refine ⟨Q (((k : ℝ) * δ) • (fun i => Int.fract (a.1 i), fun i => Int.fract (a.2 i))), ⟨_, ?_, rfl⟩, ?_⟩
    · rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg p.le]
      refine mul_le_of_le_one_right p.le (norm_prod_le_iff.2 ⟨?_, ?_⟩) <;>
        exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => (Int.abs_fract.trans_lt (Int.fract_lt_one _)).le
    · obtain ⟨l, hl⟩ := mem_period_preimage_iff.1 (exponent (fun i => ⌊a.1 i⌋, fun i => ⌊a.2 i⌋))
      have e : a - (fun i => Int.fract (a.1 i), fun i => Int.fract (a.2 i)) =
          exists_kernel_vector_or_bounded_multiplier (fun i => ⌊a.1 i⌋, fun i => ⌊a.2 i⌋) := by ext <;> simp [exists_kernel_vector_or_bounded_multiplier]
      rw [← map_sub, ← smul_sub, e, hQ]
      refine (mem' _).2 ?_
      rw [mul_smul, map_smul, Nat.cast_smul_eq_nsmul ℝ δ, hl, X.map_smul_lattice_eq_zero]

end

private theorem AbelianUniformizationData.cone_condition_of_prime_windows (X : AbelianUniformizationData A (e.comp (algebraMap K Alg_100)) g k N m) {y : Fin m → Alg_100} {x}
    (h : is_etale_polynomial_presentation e y (X.form · x)) : ∃ P : TranslatedThresholdFamily A, X.exists_curve_derivation_bound.represents_in_ratio_cover P.derivation_compatibility_of_realizations y := by
  obtain ⟨u, u₀, q⟩ := h
  let c := X.exists_curve_derivation_bound
  let d : is_dependent_over_set.SmoothCoordinateFrame A.X (Fin m) := ⟨c.1, c.2, c.3, c.4, c.5, c.6, c.7, c.8⟩
  exact (is_dependent_over_set.SmoothCoordinateFrame.EtaleSolution.ten_variable_degree_induction d (algebraMap K Alg_100) e (P := (X.exists_ring_model_of_galois_rat_func x).hom) ((is_dependent_over_set.SmoothCoordinateFrame.EtaleSolution.smul d (X.exists_derivation_test_family x)).2
    ⟨Units.mk0 u⁻¹ (inv_ne_zero u₀), (eq_inv_smul_iff₀ u₀).2 q.symm⟩)).imp fun _ => And.left

theorem AbelianUniformizationData.uniformization_lattice_relation [NumberField K] (X : AbelianUniformizationData A (e.comp (algebraMap K Alg_100)) g k N m)
    (N₀ : N ≠ 0) (hN : Even N) {p : V (Fin g) →ₗ[ℝ] V (Fin g)} {δ : ℕ} (hp : CompatibleSelfAdjointProjection X.Ω p) (ne : p ≠ LinearMap.id)
    (δ₀ : δ ≠ 0) (exists_bounded_rational_representation : ∀ l, ∃ l', δ • p (exists_kernel_vector_or_bounded_multiplier l) = exists_kernel_vector_or_bounded_multiplier l')
    (der_100 : ∀ (τ : RingAut ℂ) h x, ∃ x', WittCoordinateLift.map A (τ : ℂ →+* ℂ) h (X.exists_ring_model_of_galois_rat_func (p x)) = X.exists_ring_model_of_galois_rat_func (p x')) :
    ∃ (B : Abe_100 K) (φ : TranslatedThresholdFamily B →+ TranslatedThresholdFamily A), threshold_hom_compatible φ ∧ dim B < g ∧
      ∀ (Q : TranslatedThresholdFamily A) x, WittCoordinateLift.map A e rfl Q = X.exists_ring_model_of_galois_rat_func (p x) → Q ∈ φ.range := by
  obtain ⟨c, le, Ω', T, hT, range⟩ := hp.exists_period_map X.exi_130 δ₀ exists_bounded_rational_representation
  have lt : c < g := le.lt_of_ne fun q => by
    subst q
    refine ne (LinearMap.ext fun x => ?_)
    obtain ⟨y, rfl⟩ : x ∈ LinearMap.range p := range ▸ LinearMap.injective_iff_surjective.1 hT.map_injective_1 x
    exact hp.idempotent y
  obtain ⟨f, Λ, embeds, mem, value⟩ := X.exists_lattice_kernel_model N₀ hN hT δ₀ (hT.period_subgroup_lift hp δ₀ exists_bounded_rational_representation range).1
  obtain ⟨W, hW⟩ := hT.exi_130.exists_continuous_linear_equiv_uniformization
  rw [← hW] at mem value
  have rep {y : Fin m → Alg_100} (a) : is_etale_polynomial_presentation e y (X.form · (T a)) ↔ is_etale_polynomial_presentation e y (f (W a)) := by
    obtain ⟨κ, infinite_place_bounds_1, q⟩ := value a
    exact ⟨fun ⟨u, u₀, r⟩ => ⟨κ⁻¹ * u, by positivity, by rw [mul_smul, ← r, q, inv_smul_smul₀ infinite_place_bounds_1]⟩,
      fun ⟨u, u₀, r⟩ => ⟨κ * u, by positivity, by rw [mul_smul, ← r, q]⟩⟩
  have point (P : TranslatedThresholdFamily A) (a) (h : WittCoordinateLift.map A e rfl P = X.exists_ring_model_of_galois_rat_func (T a)) : ∃ y, is_etale_polynomial_presentation e y (f (W a)) :=
    (X.exists_factorial_coordinates P).imp fun y k => (rep a).1 ((X.presentation_iff_form e rfl k _).1 h)
  have conj {τ : RingAut ℂ} {h} {a a'} (q : WittCoordinateLift.map A (τ : ℂ →+* ℂ) h (X.exists_ring_model_of_galois_rat_func (T a)) = X.exists_ring_model_of_galois_rat_func (T a')) :
      ∃ t : ℂ, τ ∘ f (W a) = t • f (W a') := by
    obtain ⟨u, u₀, r⟩ := (X.presentation_iff_form _ h (P := X.exists_ring_model_of_galois_rat_func (T a)) (X.exists_derivation_test_family (T a)) _).1 q
    obtain ⟨κ, infinite_place_bounds_1, s⟩ := value a
    obtain ⟨κ', -, s'⟩ := value a'
    have := (map_ne_zero τ).2 infinite_place_bounds_1
    refine ⟨κ' / (u * τ κ), funext fun i => ?_⟩
    have := congrFun (s'.symm.trans (r.trans (congrArg (u • τ ∘ ·) s))) i
    simp only [Pi.smul_apply, smul_eq_mul, Function.comp_apply, map_mul] at this ⊢
    rw [div_mul_eq_mul_div, this]
    field_simp
  obtain ⟨B, F, ch, S, ker, exists_iterate_stable_prime_subset, coord, -⟩ := bounded_parameter_field_condition K (e := e) embeds (fun n z n₀ q => by
      obtain ⟨a, rfl⟩ := W.surjective z
      rw [← map_nsmul, mem, map_nsmul, map_nsmul] at q
      obtain ⟨P, hP⟩ := PairedCoreHypotheses.exists_lift_of_torsion (A := finite_place_sum.ControlledFiberMap.commuting_span_involution_bound A) (PairedCoreHypotheses.field_condition_of_nat_condition is_dependent_over_set.encard_ge_of_short_vector) rfl n₀ q
      exact point P a hP) fun σ => by
    have h : (σ.1 : ℂ →+* ℂ).comp (e.comp (algebraMap K Alg_100)) = e.comp (algebraMap K Alg_100) :=
      RingHom.ext fun z => σ.2 _ ⟨z, z.2, rfl⟩
    refine ⟨map_zero W ▸ conj (h := h) (by simp only [map_zero]), fun z => ?_⟩
    obtain ⟨a, rfl⟩ := W.surjective z
    obtain ⟨x, hx⟩ : T a ∈ LinearMap.range p := range ▸ ⟨a, rfl⟩
    obtain ⟨x', q⟩ := der_100 σ.1 h x
    obtain ⟨a', ha'⟩ : p x' ∈ LinearMap.range T := range ▸ ⟨x', rfl⟩
    exact ⟨W a', conj (hx ▸ ha' ▸ q)⟩
  have inj (C : Abe_100 K) : Function.Injective (WittCoordinateLift.map C (i := algebraMap K Alg_100) e rfl) :=
    PairedCoreHypotheses.point_map_injective (finite_place_sum.ControlledFiberMap.commuting_span_involution_bound C) e rfl
  have param (R : TranslatedThresholdFamily B) : ∃ a, WittCoordinateLift.map B e rfl R = F.exp (S (W a)) :=
    ((F.exp_parameter_spec.surj.comp (S.surjective.comp W.surjective)) _).imp fun _ => Eq.symm
  obtain ⟨u, hu⟩ := exists_group_hom_of_mul_on_points ch X.exists_curve_derivation_bound fun y R k => (param R).elim fun a ha =>
    X.cone_condition_of_prime_windows ((rep a).2 ((coord R y _ ha).1 k))
  let φ (R : TranslatedThresholdFamily B) : TranslatedThresholdFamily A := Additive.ofMul (R.hom ≫ u)
  have key {R : TranslatedThresholdFamily B} {a} (h : WittCoordinateLift.map B e rfl R = F.exp (S (W a))) : WittCoordinateLift.map A e rfl (φ R) = X.exists_ring_model_of_galois_rat_func (T a) := by
    obtain ⟨y, k⟩ : ∃ y, ch.represents_in_ratio_cover R.derivation_compatibility_of_realizations y :=
      is_dependent_over_set.SmoothCoordinateFrame.exists_etale_solution ⟨ch.1, ch.2, ch.3, ch.4, ch.5, ch.6, ch.7, ch.8⟩ R.derivation_compatibility_of_realizations
    have r := (rep a).2 ((coord R y _ h).1 k)
    obtain ⟨P, k'⟩ := X.cone_condition_of_prime_windows r
    rw [show φ R = P from hu y R P k k']
    exact (X.presentation_iff_form e rfl k' _).2 r
  refine ⟨B, .mk' φ fun R R' => inj A ?_, ⟨(injective_iff_map_eq_zero _).2 fun R q => inj B ?_, u, fun _ => rfl⟩,
    F.dim_eq ▸ lt, fun P x h => ?_⟩
  · obtain ⟨a, ha⟩ := param R
    obtain ⟨a', ha'⟩ := param R'
    rw [map_add, key ha, key ha', key (a := a + a') (by simp only [map_add, ha, ha']), map_add, map_add]
  · obtain ⟨a, ha⟩ := param R
    rw [ha, map_zero, ker, mem, ← key ha]
    exact (congrArg _ q).trans (map_zero _)
  · obtain ⟨a, ha⟩ : p x ∈ LinearMap.range T := range ▸ ⟨x, rfl⟩
    obtain ⟨y, hy⟩ := point P a (ha ▸ h)
    obtain ⟨R, hR⟩ := exists_iterate_stable_prime_subset y _ hy
    exact ⟨R, inj A ((key hR).trans (ha ▸ h.symm))⟩

end NumberFieldEmbeddings_1
