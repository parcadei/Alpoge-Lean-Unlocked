import P.ExplicitInequalities_M86570
import P.AnalyticAtMatrixOf_M60607
import P.ConeOfNonvanishingCoordinates_M37745
import P.WeightedFrameOfTorusAction_M14630
import P.ExistsCommonFieldOfDefinition_M96542

namespace NumberFieldEmbeddings_1.exponential_integrability_flag_lifting

open ComplexArithmetic.K Matrix Height Module

open private independent_ratio_specialization from P.IntegralFrameRootEstimate_M84887

namespace operator_matrix_transport_and_adjoint

theorem log_height_scaled_pow {L ι : Type} [Field L] [NumberField L] [Finite ι] {i : L →+* ℂ} {x w : ι → L}
    {v : ι → ℂ} {c : ℂ} {n : ℕ} (c₀ : c ≠ 0) (n₀ : n ≠ 0) (hx : is_etale_polynomial_presentation i x v)
    (hw : is_etale_polynomial_presentation i w fun l => c * v l ^ n) : logHeight w = n * logHeight x := by
  obtain ⟨κ, infinite_place_bounds_1, rfl⟩ := hx
  obtain ⟨μ, μ₀, e⟩ := hw
  have hl : ∀ l, i (w l) = μ⁻¹ * c * κ ^ n * i (x l) ^ n := fun l => by
    have := congrFun e l
    simp only [Pi.smul_apply, Function.comp_apply, smul_eq_mul] at this
    have h2 : μ * i (w l) = c * (κ ^ n * i (x l) ^ n) := by rw [← this]; ring
    rw [mul_assoc, mul_assoc, ← h2, inv_mul_cancel_left₀ μ₀]
  by_cases hx : x = 0
  · have : w = 0 := funext fun l => i.injective (by rw [hl, hx]; simp [zero_pow n₀])
    rw [this, hx]
    simp
  obtain ⟨t, ht⟩ := Function.ne_iff.1 hx
  set ν := w t / x t ^ n
  have hν : i ν = μ⁻¹ * c * κ ^ n := by
    rw [map_div₀, map_pow, hl, mul_div_assoc, div_self (pow_ne_zero _ ((map_ne_zero i).2 ht)), mul_one]
  have finset_spec : ν ≠ 0 := fun h => by
    rw [h, map_zero] at hν
    exact mul_ne_zero (mul_ne_zero (inv_ne_zero μ₀) c₀) (pow_ne_zero _ infinite_place_bounds_1) hν.symm
  have : w = ν • x ^ n := funext fun l => i.injective (by
    rw [Pi.smul_apply, smul_eq_mul, map_mul, hν, Pi.pow_apply, map_pow, hl])
  rw [this, logHeight_smul_eq_logHeight _ finset_spec, logHeight_pow]

theorem etale_presentation_comp {L ι ι' : Type} [Field L] {i : L →+* ℂ} {w : ι → L} {v : ι → ℂ} (h : is_etale_polynomial_presentation i w v)
    (f : ι' → ι) : is_etale_polynomial_presentation i (w ∘ f) (v ∘ f) := by
  obtain ⟨κ, infinite_place_bounds_1, rfl⟩ := h
  exact ⟨κ, infinite_place_bounds_1, rfl⟩

end operator_matrix_transport_and_adjoint

open operator_matrix_transport_and_adjoint in
theorem log_height_embedding_le : lattice_span_and_projective_evaluation → operator_matrix_transport_and_adjoint := by
  intro _ g k Γ X r s ι κ _ _ F G hΓ hF hG ne
  classical
  obtain ⟨L, _, _, i, β, hβ, rep⟩ := exists_common_field_of_definition X hΓ hF hG ne
  have rs₀ : r * s ≠ 0 := mul_ne_zero hF.ne_zero hG.ne_zero
  have h_loc_15810 : Even (r * s) := hF.even.mul_right s
  let P : ι ⊕ κ → V (Fin g) → ℂ := Sum.elim (fun l a => F l a ^ s ^ 2) fun j a => β * G j a ^ r ^ 2
  have hP : ∀ p, NumberFieldEmbeddings_1.Wei_100 k X.Ω ((r * s) ^ 2) (P p) := by
    rintro (l | j)
    · refine weighted_frame_of_torus_action X ?_
      have := pow_mem_scaled_lattice (hF.form l) (s ^ 2)
      rw [show s ^ 2 * r ^ 2 = (r * s) ^ 2 by ring] at this
      exact this
    · refine weighted_frame_of_torus_action X ?_
      have := period_function_condition_const_mul (pow_mem_scaled_lattice (hG.form j) (r ^ 2)) β
      rw [show r ^ 2 * s ^ 2 = (r * s) ^ 2 by ring] at this
      exact this
  obtain ⟨φ, cone, hφ⟩ := exists_map_of_weighted_frames X.exi_130 h_loc_15810 rs₀ X.ne_zero hP
  obtain ⟨R, hR⟩ := X.exi_130.exists_continuous_linear_equiv_uniformization
  let M : Matrix ι (ι ⊕ κ) L := Matrix.of fun l p => if p = .inl l then 1 else 0
  have hM : ∀ {A : Type} [Field A] (f : L →+* A) (z : ι ⊕ κ → A) l, (M.map f *ᵥ z) l = z (.inl l) := by
    intro A _ f z l
    simp [M, Matrix.mulVec, dotProduct, apply_ite f]
  let S : Set (ι ⊕ κ → L) := {w | ∃ a, X.preserves_edge_data a ∧ is_etale_polynomial_presentation i w fun p => P p a}
  obtain ⟨C, hC⟩ := independent_ratio_specialization i M S fun y hy zero => by
    refine cone_of_nonvanishing_coordinates cone (fun u _ => ?_) (fun Q hQ => hy Q fun z ⟨a, _, κ', infinite_place_bounds_1, hz⟩ t => ?_)
      fun l => by simpa [hM] using congrFun zero l
    · obtain ⟨a, rfl⟩ := R.surjective u
      obtain ⟨l, hl⟩ := ne a
      obtain ⟨e, -, he⟩ := hφ a
      refine ⟨l, fun h => hl (pow_eq_zero_iff (pow_ne_zero 2 hG.ne_zero) |>.1 ?_)⟩
      have := he (.inl l)
      rw [← hR, h, mul_zero] at this
      simpa [P] using this
    · obtain ⟨e, e₀, he⟩ := hφ a
      have : t • (i ∘ z) = (t * κ'⁻¹ * e) • fun p => φ (eve_101 X.Ω a) (.inl p) := by
        funext p
        have h1 := congrFun hz p
        have h2 := he p
        simp only [Pi.smul_apply, Function.comp_apply, smul_eq_mul] at h1 ⊢
        have h3 : i (z p) = κ'⁻¹ * (e * φ (eve_101 X.Ω a) (.inl p)) := by
          rw [← h2, h1, inv_mul_cancel_left₀ infinite_place_bounds_1]
        rw [h3]
        ring
      rw [this, ← hR]
      exact hQ _ trivial _
  refine ⟨L, inferInstance, inferInstance, i, C, fun a ha => ?_⟩
  obtain ⟨⟨x, hx⟩, ⟨y, hy⟩, ⟨w, hw⟩⟩ := rep a ha
  have hw' : is_etale_polynomial_presentation i w fun p => P p a := by
    convert hw using 2 with p
    rcases p with l | j <;> rfl
  have key := hC w ⟨a, ha, hw'⟩
  have inl : M *ᵥ w = w ∘ Sum.inl := funext fun l => by simpa using hM (RingHom.id L) w l
  have hl : logHeight (w ∘ Sum.inl) = ((s ^ 2 : ℕ) : ℝ) * logHeight x :=
    log_height_scaled_pow one_ne_zero (pow_ne_zero 2 hG.ne_zero) hx
      (by simpa [Function.comp_def] using etale_presentation_comp hw Sum.inl)
  have le := logHeight_comp_le Sum.inr w
  have nn := logHeight_nonneg w
  rw [inl, hl] at key
  push_cast at key
  refine ⟨x, y, hx, hy, ?_⟩
  rcases hβ with β₀ | zero
  · have hr : logHeight (w ∘ Sum.inr) = ((r ^ 2 : ℕ) : ℝ) * logHeight y :=
      log_height_scaled_pow β₀ (pow_ne_zero 2 hF.ne_zero) hy
        (by simpa [Function.comp_def] using etale_presentation_comp hw Sum.inr)
    push_cast at hr
    linarith
  · have : y = 0 := by
      obtain ⟨κ', infinite_place_bounds_1, e⟩ := hy
      funext j
      refine i.injective ?_
      have := congrFun e j
      simp only [zero j a, Pi.smul_apply, Function.comp_apply, smul_eq_mul, zero_eq_mul] at this
      rw [this.resolve_left infinite_place_bounds_1, Pi.zero_apply, map_zero]
    rw [this, logHeight_zero, mul_zero]
    linarith

end NumberFieldEmbeddings_1.exponential_integrability_flag_lifting
