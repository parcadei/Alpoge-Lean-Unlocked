import P.ModelLiftingPrinciples_M58238

noncomputable section

namespace w_arith.SmoothCurve_1.witt_homogeneous_certificate



open scoped LaurentSeries

namespace nat_field_property

lemma coeff_laurent_derivative {F : Type} [Field F] (f : F⸨X⸩) (n : ℤ) :
    (LaurentSeries.derivative F f).coeff n = (n + 1) • f.coeff (n + 1) := by
  rw [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff, Ring.choose_one_right,
    Nat.cast_one]

lemma order_derivative_nonneg {F : Type} [Field F] (f : F⸨X⸩) (hf : 0 ≤ f.order) :
    0 ≤ (LaurentSeries.derivative F f).order := by
  by_cases h : LaurentSeries.derivative F f = 0
  · simp [h]
  rw [HahnSeries.le_order_iff_forall h]
  intro n hn
  rw [coeff_laurent_derivative]
  rcases lt_or_eq_of_le (show n + 1 ≤ 0 by omega) with h1 | h1
  · rw [HahnSeries.coeff_eq_zero_of_lt_order (lt_of_lt_of_le h1 hf), smul_zero]
  · rw [h1, zero_smul]

lemma derivative_ne_zero_and_order_zero {F : Type} [Field F] (f : F⸨X⸩) (hf : f.order = 1) :
    LaurentSeries.derivative F f ≠ 0 ∧ (LaurentSeries.derivative F f).order = 0 := by
  have eva_108 : f ≠ 0 := by
    rintro rfl
    simp at hf
  have hc : (LaurentSeries.derivative F f).coeff 0 ≠ 0 := by
    rw [coeff_laurent_derivative, zero_add, one_smul, ← hf]
    exact fun h => eva_108 (HahnSeries.coeff_order_eq_zero.1 h)
  have h0 : LaurentSeries.derivative F f ≠ 0 := HahnSeries.ne_zero_of_coeff_ne_zero hc
  exact ⟨h0, le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hc)
    (order_derivative_nonneg f (by rw [hf]; norm_num))⟩

end nat_field_property

theorem nat_field_property : local_degree_condition_3 := by
  intro g F _ _ C x τ hτ
  obtain ⟨j, hj⟩ := (g.valuation_field_data F C).1 x
  have h_loc_11950 : (j τ).order = 1 := ((g.geometric_field_condition_2 F C x j hj).1 τ).1 hτ
  have hff := (g.words' F C).1
  have hmem : ∀ f, f ∈ localRing_1 x.exists_balanced_affine_rescaling ↔ 0 ≤ (j f).order := fun f => (hj.2 f).symm
  have trace_bound_of_entry_bounds : Transcendental F τ := by
    intro halg
    obtain ⟨c, hc⟩ := hff.2 τ halg
    have h0 : (j τ).order = 0 := by
      rw [← hc, AlgHom.commutes, HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply,
        Algebra.algebraMap_self, RingHom.id_apply, HahnSeries.ofPowerSeries_C]
      exact HahnSeries.order_C
    omega
  refine ⟨trace_bound_of_entry_bounds, (hmem τ).2 (by rw [h_loc_11950]; norm_num), fun f hf => ?_⟩
  obtain ⟨s, hs⟩ :=
    ((g.sharp_mordell_conjecture_holds_1 F C 1).2 τ trace_bound_of_entry_bounds).1.2 (exists_joint_modular_model F 1 (KaehlerDifferential.D F C.field f))
  have hD :
      KaehlerDifferential.D F C.field f = s • KaehlerDifferential.D F C.field τ := by
    have h := congrArg
      (PiTensorProduct.subsingletonEquiv (R := C.field) (s := fun _ : Fin 1 => Ω[C.field⁄F]) 0) hs
    simpa [exists_joint_modular_model] using h.symm
  refine ⟨s, ?_, hD⟩
  have hch := g.chain F C.field hff j τ 1 ⟨τ, h_loc_11950⟩ trace_bound_of_entry_bounds one_pos
  have hds := (hch.2 f s).1 hD
  obtain ⟨has_matrix_derivative_at_ratio, h_le_1971⟩ := nat_field_property.derivative_ne_zero_and_order_zero (j τ) h_loc_11950
  rw [hmem]
  by_cases hjs : j s = 0
  · rw [hjs]
    simp
  have hfd := nat_field_property.order_derivative_nonneg (j f) ((hmem f).1 hf)
  rw [hds, HahnSeries.order_mul hjs has_matrix_derivative_at_ratio, h_le_1971, add_zero] at hfd
  exact hfd

end w_arith.SmoothCurve_1.witt_homogeneous_certificate
