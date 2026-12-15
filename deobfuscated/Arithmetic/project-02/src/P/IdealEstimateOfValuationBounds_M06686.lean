import P.ExistsSectionDerivativeMatrix_M83343

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.Scheme

open Module IntermediateFieldIndependence_2 IntermediateField NumberField DynamicalSetting_1 SmoothCurve_1 KaehlerDifferential AlgebraicGeometry IsLocalRing
open scoped Classical TensorProduct

open Polynomial in
theorem ideal_estimate_of_valuation_bounds : Ari_101 → CenteredValuation → absolute_value_bound_condition_6 → discrete_valuation_curve_bound → finite_place_coordinate_condition_3 → arithmetic_place_condition_2 := by
  intro h_arg_4668 h_loc_20039 h_loc_13004 h_le_3895 hCA F K _ _ _ _ _ _ C j h_arg_12832 n P X l ν hg h_loc_22492 hx h_arg_13323
  obtain ⟨t, ht⟩ := (h_loc_22492 X.x).1 hx
  let _ : Algebra C.field K := j.toAlgebra
  let _ : Algebra F K := ((algebraMap base_field K).comp (algebraMap F base_field)).toAlgebra
  have _ : IsScalarTower F C.field K := IsScalarTower.of_algebraMap_eq fun a => (h_arg_12832.1 a).symm
  have _ : IsScalarTower F base_field K := IsScalarTower.of_algebraMap_eq fun a => rfl
  have hj : ∀ a, algebraMap C.field K a = j a := fun a => rfl
  let δ : Derivation F C.field K := (X.D.restrictScalars F).compAlgebraMap C.field
  have hδ : ∀ a, δ a = X.D (j a) := fun a => rfl
  have h_loc_13320 : δ t = 1 := by rw [hδ, ht, X.hD]
  have trace_bound_of_entry_bounds : Transcendental F t := by
    intro halg
    have hint : IsIntegral F t := halg.isIntegral
    have hsep : (minpoly F t).Separable := (minpoly.irreducible hint).separable
    have h0 := congrArg δ (minpoly.aeval F t)
    rw [Derivation.map_aeval, map_zero, h_loc_13320] at h0
    have h1 : aeval t (derivative (minpoly F t)) = 0 := by
      have h2 : j (aeval t (derivative (minpoly F t))) = 0 := by
        rw [← hj, ← mul_one (algebraMap C.field K _), ← Algebra.smul_def]; exact h0
      exact (map_eq_zero_iff j j.injective).1 h2
    exact hsep.aeval_derivative_ne_zero (minpoly.aeval F t) h1
  obtain ⟨d, hdt, h_loc_20489, -⟩ := h_loc_13004 F C t trace_bound_of_entry_bounds
  have hXD : ∀ a, X.D (algebraMap C.field K a) = algebraMap C.field K (d a) := by
    intro a
    have h := congrArg δ.liftKaehlerDifferential (h_loc_20489 a)
    rw [LinearMap.map_smul, Derivation.liftKaehlerDifferential_comp_D,
      Derivation.liftKaehlerDifferential_comp_D, h_loc_13320, Algebra.smul_def, mul_one] at h
    rw [hj, ← hδ]; exact h
  set O := (l.maximalIdeal.valuation F).valuationSubring with hO
  have h_iff_7 : ∀ a, a ∈ O ↔ l a ≤ 1 := by
    intro a
    rw [hO, Valuation.mem_valuationSubring_iff, ← FinitePlace.norm_embedding_eq,
      FinitePlace.norm_embedding, NumberField.HeightOneSpectrum.adicAbv_def,
      NNReal.coe_le_one, WithZeroMulInt.toNNReal_le_one_iff 
        (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal _)]
  have h_ne_111 : O ≠ ⊤ := by
    intro hT
    obtain ⟨π, hπ⟩ := (l.maximalIdeal).valuation_exists_uniformizer F
    have hmem : π⁻¹ ∈ O := hT ▸ ValuationSubring.mem_top _
    rw [hO, Valuation.mem_valuationSubring_iff, map_inv₀, hπ] at hmem
    exact absurd hmem (by simp)
  have hd : d ≠ 0 := by
    intro h0; rw [h0, Derivation.zero_apply] at hdt; exact zero_ne_one hdt
  have := (h_loc_20039 F O h_ne_111).1
  obtain ⟨n', B, θ, ch, hA⟩ := h_le_3895 F C O ν d h_ne_111 hd h_arg_13323
  have h_mem_1663 := (h_arg_4668.differential_membership_iff F C).1
  exact hCA F C.field h_mem_1663 K X d h_arg_12832.2 ⟨t, ht⟩ hXD n P l O n' B θ ch ν h_ne_111 hd hg h_iff_7 h_loc_22492 hA

end w_arith.ValuedFieldExtensions_5.Scheme
