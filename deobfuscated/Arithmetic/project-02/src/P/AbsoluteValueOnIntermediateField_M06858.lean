import P.Closed_M25736

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.Scheme

open Module IntermediateFieldIndependence_2 IntermediateField NumberField DynamicalSetting_1 SmoothCurve_1 KaehlerDifferential AlgebraicGeometry
open scoped Classical TensorProduct

namespace absolute_value_on_intermediate_field

theorem transcendental_of_derivation_eq_one_2 {k L : Type} [Field k] [Field L] [Algebra k L] [IsAlgClosed k]
    (D : Derivation k L L) (y : L) (h : D y = 1) : Transcendental k y := by
  intro halg
  have hirr := minpoly.irreducible halg.isIntegral
  obtain ⟨c, hc⟩ := minpoly.mem_range_of_degree_eq_one k y
    (IsAlgClosed.degree_eq_one_of_irreducible k hirr)
  rw [← hc, Derivation.map_algebraMap] at h
  exact zero_ne_one h

end absolute_value_on_intermediate_field

theorem absolute_value_on_intermediate_field : scheme_norm_condition := by
  intro cl sk h_loc_11725
  intro E K₁ _ _ _ _ hff K _ _ _ _ _ _ _ _ X d hadj hx hd F _ _ n C σ m φ t hm ht hC h_loc_18941
  intro Y q p i hY hi hp
  have : IsAlgClosed base_field := IsCurveFunctionField.is_alg_closed (k := base_field) (F := K)
  obtain ⟨t', ht'⟩ := hC _ hY
  have hYX : Y.D = Y.D X.x • X.D := cl.field_algebra_condition_10 base_field K X.D Y.D X.x X.hD
  have hdt : d t = 1 := by
    apply (algebraMap K₁ K).injective
    rw [← hd, ht, X.hD, map_one]
  have h1 : Y.D X.x * algebraMap K₁ K (d t') = 1 := by
    have := congrArg (fun D : Derivation base_field K K => D Y.x) hYX
    simp only [Derivation.smul_apply, smul_eq_mul] at this
    rw [← hd, ht', ← this, Y.hD]
  have h_ne_zero_1137 : d t' ≠ 0 := by
    intro h0
    rw [h0, map_zero, mul_zero] at h1
    exact zero_ne_one h1
  set ψ : K₁ := (d t')⁻¹ with hψ
  have h_loc_10293 : algebraMap K₁ K ψ = Y.D X.x := by
    rw [hψ, map_inv₀]
    exact (eq_inv_of_mul_eq_one_left h1).symm
  have hd' : ∀ a, Y.D (algebraMap K₁ K a) = algebraMap K₁ K ((ψ • d) a) := by
    intro a
    rw [Derivation.smul_apply, smul_eq_mul, map_mul, h_loc_10293, ← hd]
    conv_lhs => rw [hYX]
    rfl
  have h_loc_2708 : Y.x ∈ Set.range (algebraMap K₁ K) := ⟨t', ht'⟩
  have trace_bound_of_entry_bounds : Transcendental E t' := by
    have h := absolute_value_on_intermediate_field.transcendental_of_derivation_eq_one_2 Y.D Y.x Y.hD
    rw [← ht'] at h
    exact (transcendental_algebraMap_iff (algebraMap K₁ K).injective).mp
      (Transcendental.of_tower_top E (L := base_field) h)
  have hp' : Polynomial.aeval (IntermediateField.AdjoinSimple.gen base_field Y.x) p =
      Algebra.trace base_field⟮Y.x⟯ K
        ((algebraMap K₁ K (φ * ψ ^ m) * Polynomial.aeval Y.x q ^ m) ^ i) := by
    rw [hp]
    congr 2
    rw [RingHom.map_mul, RingHom.map_pow, h_loc_10293]
    ring
  have hT := h_loc_11725 E K₁ hff K Y (ψ • d) hadj h_loc_2708 hd' σ m i (φ * ψ ^ m) t' q p hm hi ht' hp'
  have hD : KaehlerDifferential.D E K₁ t = ψ • KaehlerDifferential.D E K₁ t' := by
    obtain ⟨-, ⟨s, hs⟩, hbij⟩ := sk.valuation_growth_of_transcendental E K₁ hff.1
    obtain ⟨a, ha⟩ := (hbij s hs).2 (KaehlerDifferential.D E K₁ t)
    obtain ⟨b, hb⟩ := (hbij s hs).2 (KaehlerDifferential.D E K₁ t')
    beta_reduce at ha hb
    have complex_linear_part_basis := congrArg d.liftKaehlerDifferential ha
    have antilinear_part_eq := congrArg d.liftKaehlerDifferential hb
    simp only [LinearMap.map_smul, Derivation.liftKaehlerDifferential_comp_D, smul_eq_mul] at complex_linear_part_basis antilinear_part_eq
    have analytic_polynomial_condition_of_special_linear : b ≠ 0 := by intro h0; rw [h0, zero_mul] at antilinear_part_eq; exact h_ne_zero_1137 antilinear_part_eq.symm
    have h_loc_20891 : a = (d s)⁻¹ :=
      eq_inv_of_mul_eq_one_left (complex_linear_part_basis.trans hdt)
    rw [← ha, ← hb, smul_smul]
    congr 1
    rw [h_loc_20891, hψ, ← antilinear_part_eq, mul_inv, mul_comm b⁻¹, mul_assoc, inv_mul_cancel₀ analytic_polynomial_condition_of_special_linear, mul_one]
  have h_le_66 := sk.absolute_value_condition_10 E K₁ hff (σ.comp (algebraMap E base_field)) m t' t φ ψ (by omega) trace_bound_of_entry_bounds hD
  rw [h_le_66] at h_loc_18941
  exact hT.trans h_loc_18941

end w_arith.ValuedFieldExtensions_5.Scheme
