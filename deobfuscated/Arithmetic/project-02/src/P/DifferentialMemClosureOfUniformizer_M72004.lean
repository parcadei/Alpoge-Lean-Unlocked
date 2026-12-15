import P.ExistsRationalShiftDiagonal_M83051
import P.ValuationEqExpNegOrder_M32220

namespace w_arith.IntermediateFieldIndependence_2

open scoped Classical

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]

omit [IsCurveFunctionField k F] in
private theorem lift_differential_smul (Φ : Frame k F) (q s : F) :
    Φ.D.liftKaehlerDifferential (q • KaehlerDifferential.D k F s) = q * Φ.D s := by
  rw [LinearMap.map_smul, Derivation.liftKaehlerDifferential_comp_D, smul_eq_mul]

private theorem lift_kaehler_differential_injective (hO : interpolation_polynomial_extension_condition) (Φ : Frame k F) :
    Function.Injective Φ.D.liftKaehlerDifferential := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro ω hω
  rw [← Module.forall_dual_apply_eq_zero_iff F ω]
  intro ψ
  have hD := hO k F Φ.D (ψ.compDer (KaehlerDifferential.D k F)) Φ.x Φ.hD
  have hψ : ψ = (ψ.compDer (KaehlerDifferential.D k F) Φ.x) • Φ.D.liftKaehlerDifferential := by
    apply LinearMap.ext_on_range (KaehlerDifferential.span_range_derivation k F)
    intro s
    have hs := congrArg (fun d : Derivation k F F => d s) hD
    simp only [Derivation.smul_apply, smul_eq_mul] at hs
    rw [LinearMap.smul_apply, Derivation.liftKaehlerDifferential_comp_D, smul_eq_mul, ← hs]
    rfl
  rw [hψ, LinearMap.smul_apply, hω, smul_zero]

private theorem deriv_div_uniformizer_deriv_mem (hE : frame_nonempty_of_pos) (hO : interpolation_polynomial_extension_condition) (hX : extension_polynomial_criterion)
    (hC : place_order_of_nonzero_constant_eq_zero) (Φ : Frame k F) (P : Place_1 k F) {z : F} (hz : P.valuation_pow_degree_le_of_total_degree_le z = 1) {s : F}
    (hs : s ∈ P.R) : Φ.D s / Φ.D z ∈ P.R := by
  have hDz := Φ.deriv_ne_zero_of_order_one_1 hC hE hO P hz
  let a : Derivation ℤ F F := ((Φ.D z)⁻¹ • Φ.D).restrictScalars ℤ
  have ha : ∀ f, a f = Φ.D f / Φ.D z := fun f => by
    simp [a, div_eq_inv_mul]
  have hb : ∀ c : k, a (algebraMap k F c) = algebraMap k F ((0 : Derivation ℤ k k) c) := by
    intro c
    simp [ha]
  have h1 := (hX k F P z a 0 hz hb).1.mpr (by rw [ha, div_self hDz]; exact P.R.one_mem)
  simpa [ha] using h1 s hs

private theorem differential_mem_closure_of_uniformizer (hE : frame_nonempty_of_pos) (hO : interpolation_polynomial_extension_condition) (hX : extension_polynomial_criterion)
    (hC : place_order_of_nonzero_constant_eq_zero) (hR : intermediate_field_polynomial_principle) (Φ : Frame k F) (P : Place_1 k F) {z : F} (hz : P.valuation_pow_degree_le_of_total_degree_le z = 1)
    (ω : Ω[F⁄k]) :
    ω ∈ AddSubmonoid.closure {η | ∃ r ∈ P.R, ∃ s ∈ P.R, η = r • KaehlerDifferential.D k F s} ↔
      Φ.D.liftKaehlerDifferential ω / Φ.D z ∈ P.R := by
  have hDz := Φ.deriv_ne_zero_of_order_one_1 hC hE hO P hz
  constructor
  · intro h
    induction h using AddSubmonoid.closure_induction with
    | mem η hη =>
      obtain ⟨r, hr, s, hs, rfl⟩ := hη
      rw [lift_differential_smul, mul_div_assoc]
      exact P.R.mul_mem _ _ hr (deriv_div_uniformizer_deriv_mem hE hO hX hC Φ P hz hs)
    | zero => simp
    | add a b _ _ ha hb =>
      rw [map_add, add_div]
      exact P.R.add_mem _ _ ha hb
  · intro h
    apply AddSubmonoid.subset_closure
    refine ⟨_, h, z, (hR k F P z).mpr (Or.inr (by omega)), ?_⟩
    apply lift_kaehler_differential_injective hO Φ
    rw [lift_differential_smul, div_mul_cancel₀ _ hDz]

private theorem order_bound_iff_div_derivative_mem (hE : frame_nonempty_of_pos) (hO : interpolation_polynomial_extension_condition) (hK : interpolation_polynomial_descent_condition) (hM : intermediate_field_polynomial_condition_52)
    (hC : place_order_of_nonzero_constant_eq_zero) (hR : intermediate_field_polynomial_principle) (Φ : Frame k F) (P : Place_1 k F) {z : F} (hz : P.valuation_pow_degree_le_of_total_degree_le z = 1)
    (f : F) : P.finrank_le_sum_local_contributions (-(Φ.K P)) f ↔ f / Φ.D z ∈ P.R := by
  have hDz := Φ.deriv_ne_zero_of_order_one_1 hC hE hO P hz
  rw [hK k F Φ P z hz, neg_neg, hR k F P]
  by_cases hf : f = 0
  · simp [hf, Place_1.finrank_le_sum_local_contributions]
  · rw [P.filtration_iff_le_valuation hf, P.filtration_iff_le_valuation (div_ne_zero hf hDz), P.ord_div hM hf hDz]
    omega

private theorem range_differential_eq_divisor_space (hE : frame_nonempty_of_pos) (hO : interpolation_polynomial_extension_condition) (hK : interpolation_polynomial_descent_condition) (hX : extension_polynomial_criterion)
    (hM : intermediate_field_polynomial_condition_52) (hC : place_order_of_nonzero_constant_eq_zero) (hR : intermediate_field_polynomial_principle) (hP : polynomial_extension_condition_13) (Φ : Frame k F) :
    (differential_submodule k F).map (Φ.D.liftKaehlerDifferential.restrictScalars k) = galois_double_theta_translate k Φ.K := by
  unfold differential_submodule galois_double_theta_translate
  rw [Submodule.map_span]
  congr 1
  ext f
  simp only [Set.mem_image, Set.mem_ofPred_eq, LinearMap.coe_restrictScalars]
  constructor
  · rintro ⟨ω, hω, rfl⟩ P
    have hz := P.rec_101 hP
    rw [order_bound_iff_div_derivative_mem hE hO hK hM hC hR Φ P hz]
    exact (differential_mem_closure_of_uniformizer hE hO hX hC hR Φ P hz ω).mp (hω P)
  · intro hf
    refine ⟨f • KaehlerDifferential.D k F Φ.x, fun P => ?_, ?_⟩
    · have hz := P.rec_101 hP
      rw [differential_mem_closure_of_uniformizer hE hO hX hC hR Φ P hz, lift_differential_smul, Φ.hD, mul_one,
        ← order_bound_iff_div_derivative_mem hE hO hK hM hC hR Φ P hz]
      exact hf P
    · rw [lift_differential_smul, Φ.hD, mul_one]

theorem field_submodule_valuation_condition : valuation_extension_hypothesis_6 := by
  intro hE hO hK _ _ hX hM _ hC hR hP k F _ _ _ _ Φ
  rw [← range_differential_eq_divisor_space hE hO hK hX hM hC hR hP Φ]
  exact (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective (Φ.D.liftKaehlerDifferential.restrictScalars k)
    (lift_kaehler_differential_injective hO Φ) (differential_submodule k F)))

end w_arith.IntermediateFieldIndependence_2
