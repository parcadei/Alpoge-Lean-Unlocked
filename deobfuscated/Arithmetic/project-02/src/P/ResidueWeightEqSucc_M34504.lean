import P.EquivariantRadialContraction_M76444

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.RingExpr.ValuationProlongation

open IntermediateFieldIndependence_2 IntermediateField
open scoped NNReal Pointwise Classical

variable {K : Type} [Field K]

theorem sup_product_valuation_mul (w : K → ℝ≥0) (hmul : ∀ x y, w (x * y) = w x * w y) (A B : Finset K) :
    (A * B).sup w = A.sup w * B.sup w := by
  apply le_antisymm
  · refine Finset.sup_le fun x hx => ?_
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_mul.mp hx
    rw [hmul]
    exact mul_le_mul' (Finset.le_sup ha) (Finset.le_sup hb)
  · rcases A.eq_empty_or_nonempty with rfl | hA
    · simp
    rcases B.eq_empty_or_nonempty with rfl | hB
    · simp
    obtain ⟨a, ha, complex_linear_part_basis⟩ := Finset.exists_mem_eq_sup A hA w
    obtain ⟨b, hb, antilinear_part_eq⟩ := Finset.exists_mem_eq_sup B hB w
    rw [complex_linear_part_basis, antilinear_part_eq, ← hmul]
    exact Finset.le_sup (Finset.mul_mem_mul ha hb)

theorem sup_pow_eq_pow_sup (w : K → ℝ≥0) (h1 : w 1 = 1) (hmul : ∀ x y, w (x * y) = w x * w y) (A : Finset K) :
    ∀ n : ℕ, (A ^ n).sup w = A.sup w ^ n
  | 0 => by simp [h1]
  | n + 1 => by rw [pow_succ, sup_product_valuation_mul w hmul, sup_pow_eq_pow_sup w h1 hmul A n, pow_succ]

omit [Field K] in
theorem size_eq_sum_of_coeff_zero (w : K → ℝ≥0) (A : Finset K) (h : 1 ≤ A.sup w) : ValuativeSubspaces.size w A = A.sup w :=
  sup_eq_right.mpr h

theorem determinant_valuation_bound_1 (w : K → ℝ≥0) (h1 : w 1 = 1) {A : Finset K} (h : (1 : K) ∈ A) : 1 ≤ A.sup w :=
  h1 ▸ Finset.le_sup h

theorem one_mem_inv_singleton_mul {S : Finset K} {s : K} (hs : s ∈ S) (h0 : s ≠ 0) : (1 : K) ∈ {s⁻¹} * S := by
  simpa [inv_mul_cancel₀ h0] using Finset.mul_mem_mul (Finset.mem_singleton_self s⁻¹) hs

theorem estimate_eq_coe_sup {Ω : Type} [Field Ω] (i : K →+* Ω) (b : Valuation Ω ℝ≥0) (A : Finset K)
    (hA : A.Nonempty) : supported_on.ana_100 ⟨Ω, i, measure_estimate_of_continuous_graph b⟩ A = ((A.sup fun a => b (i a) : ℝ≥0) : ℝ) := by
  obtain ⟨y, hy, specialize_coefficients⟩ := Finset.exists_mem_eq_sup A hA fun a => b (i a)
  have : Nonempty A := ⟨⟨y, hy⟩⟩
  apply le_antisymm
  · refine ciSup_le fun a => ?_
    show ((b (i a) : ℝ≥0) : ℝ) ≤ _
    exact_mod_cast Finset.le_sup (f := fun a => b (i a)) a.2
  · rw [specialize_coefficients]
    exact le_ciSup (f := fun a : A => (measure_estimate_of_continuous_graph b) (i a)) (Set.finite_range _).bddAbove ⟨y, hy⟩

theorem valuation_rat_eq_one_1 [CharZero K] {β : Valuation K ℝ≥0} (hβ : real_valuation_condition_2 β) (c : ℚ) (hc : c ≠ 0) :
    β (algebraMap ℚ K c) = 1 := by
  have hint : ∀ z : ℤ, z ≠ 0 → β (z : K) = 1 := by
    intro z hz
    obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg z
    · rw [Int.cast_natCast]
      exact hβ k (by exact_mod_cast hz)
    · rw [Int.cast_neg, Valuation.map_neg, Int.cast_natCast]
      exact hβ k (by rintro rfl; simp at hz)
  rw [eq_ratCast, Rat.cast_def, map_div₀, hint _ (Rat.num_ne_zero.mpr hc), hβ _ c.den_nz, div_one]

theorem size_pow_1 (w : K → ℝ≥0) (h1 : w 1 = 1) (hmul : ∀ x y, w (x * y) = w x * w y) {A : Finset K}
    (hA : (1 : K) ∈ A) (m : ℕ) : ValuativeSubspaces.size w (A ^ m) = ValuativeSubspaces.size w A ^ m := by
  have a1 := determinant_valuation_bound_1 w h1 hA
  have hP : 1 ≤ (A ^ m).sup w := by
    rw [sup_pow_eq_pow_sup w h1 hmul]
    exact one_le_pow₀ a1
  rw [size_eq_sum_of_coeff_zero w _ hP, size_eq_sum_of_coeff_zero w A a1, sup_pow_eq_pow_sup w h1 hmul]

theorem size_pow_mul (w : K → ℝ≥0) (h1 : w 1 = 1) (hmul : ∀ x y, w (x * y) = w x * w y)
    {A B : Finset K} (hA : (1 : K) ∈ A) (hB : (1 : K) ∈ B) (m : ℕ) :
    ValuativeSubspaces.size w (A ^ m * B) = ValuativeSubspaces.size w A ^ m * ValuativeSubspaces.size w B := by
  have a1 := determinant_valuation_bound_1 w h1 hA
  have evr_100 := determinant_valuation_bound_1 w h1 hB
  have hP : 1 ≤ (A ^ m * B).sup w := by
    rw [sup_product_valuation_mul w hmul, sup_pow_eq_pow_sup w h1 hmul]
    exact one_le_mul (one_le_pow₀ a1) evr_100
  rw [size_eq_sum_of_coeff_zero w _ hP, size_eq_sum_of_coeff_zero w A a1, size_eq_sum_of_coeff_zero w B evr_100, sup_product_valuation_mul w hmul, sup_pow_eq_pow_sup w h1 hmul]

omit [Field K] in
theorem size_pos_1 (w : K → ℝ≥0) (A : Finset K) : 0 < (ValuativeSubspaces.size w A : ℝ) := by
  have : (1 : ℝ≥0) ≤ ValuativeSubspaces.size w A := le_sup_left
  exact_mod_cast zero_lt_one.trans_le this

theorem log_size_pow (w : K → ℝ≥0) (h1 : w 1 = 1) (hmul : ∀ x y, w (x * y) = w x * w y)
    {A : Finset K} (hA : (1 : K) ∈ A) (m : ℕ) :
    Real.log (ValuativeSubspaces.size w (A ^ m)) = m * Real.log (ValuativeSubspaces.size w A) := by
  rw [size_pow_1 w h1 hmul hA m, NNReal.coe_pow, Real.log_pow]

theorem log_size_pow_mul (w : K → ℝ≥0) (h1 : w 1 = 1) (hmul : ∀ x y, w (x * y) = w x * w y)
    {A B : Finset K} (hA : (1 : K) ∈ A) (hB : (1 : K) ∈ B) (m : ℕ) :
    Real.log (ValuativeSubspaces.size w (A ^ m * B)) =
      m * Real.log (ValuativeSubspaces.size w A) + Real.log (ValuativeSubspaces.size w B) := by
  rw [size_pow_mul w h1 hmul hA hB m, NNReal.coe_mul, NNReal.coe_pow,
    Real.log_mul (pow_ne_zero _ (size_pos_1 w A).ne') (size_pos_1 w B).ne', Real.log_pow]

section Base

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {τ : Ω}

theorem log_size_embedding_sum (hM : exists_valued_linear_form_bounds) (hB : TrivialPolynomialReduction L τ) (i : K →+* Ω) {A : Finset K} (hA : (1 : K) ∈ A) :
    Isn_100 fun b : AbsoluteValueExtensionPoint L τ => Real.log (ValuativeSubspaces.size (fun a => b.1 (i a)) A) := by
  have hs := ((hM K L Ω τ hB i).2 A 1 hA one_ne_zero).1
  have e : (fun b : AbsoluteValueExtensionPoint L τ => Real.log (ValuativeSubspaces.size (fun a => b.1 (i a)) A)) =
      fun b : AbsoluteValueExtensionPoint L τ => Real.log (supported_on.ana_100 ⟨Ω, i, measure_estimate_of_continuous_graph b.1⟩ A) := by
    funext b
    rw [estimate_eq_coe_sup i b.1 A ⟨1, hA⟩, size_eq_sum_of_coeff_zero _ A (determinant_valuation_bound_1 _ (by simp) hA)]
  rw [e]
  exact hs

theorem finite_action_smul_add (hA : ValuationNormMeanHypotheses) (hB : TrivialPolynomialReduction L τ) (c : ℝ) {φ ψ : AbsoluteValueExtensionPoint L τ → ℝ} (hφ : Isn_100 φ)
    (hψ : Isn_100 ψ) : mul_volume_ball_le_lintegral_of_circle_average (fun b => c * φ b + ψ b) = c * mul_volume_ball_le_lintegral_of_circle_average φ + mul_volume_ball_le_lintegral_of_circle_average ψ := by
  have signed_level_action_growth_bounds := hA.mean L Ω τ hB
  have hs : Isn_100 (c • φ) := signed_level_action_growth_bounds.map₂ (fun x _ => c * x) φ φ (by simp) hφ hφ
  have e : (fun b => c * φ b + ψ b) = c • φ + ψ := rfl
  rw [e, signed_level_action_growth_bounds.valuation_extension_condition_77.add _ _ hs hψ, signed_level_action_growth_bounds.valuation_extension_condition_77.smul c φ hφ]

theorem residue_weight_eq_succ (hA : ValuationNormMeanHypotheses) (hB : TrivialPolynomialReduction L τ) (c : ℝ) {φ : AbsoluteValueExtensionPoint L τ → ℝ} (hφ : Isn_100 φ) :
    mul_volume_ball_le_lintegral_of_circle_average (fun b => c * φ b) = c * mul_volume_ball_le_lintegral_of_circle_average φ :=
  (hA.mean L Ω τ hB).valuation_extension_condition_77.smul c φ hφ

end Base

end w_arith.ValuedFieldExtensions_5.RingExpr.ValuationProlongation

namespace w_arith.ValuedFieldExtensions_5.RingExpr

open IntermediateFieldIndependence_2 IntermediateField ValuationProlongation
open scoped NNReal Pointwise Classical

theorem polynomial_equation_condition_holds : polynomial_equation_condition := by
  rintro hA hD - hM K _ _ _ S T H m h_loc_9798 ⟨s, hs, hs0⟩ ⟨t, ht, exc_101⟩ halg h_loc_21451
  refine (fun hex => ?_) (hD ℚ K ((({s⁻¹} : Finset K) * S) ^ m * H) ((({t⁻¹} : Finset K) * T) ^ m) H
    ({t⁻¹} * T) 1 one_pos halg ?_)
  · obtain ⟨n, f, hf, hdom⟩ := hex
    refine ⟨f * s ^ (m * n) / t ^ (m * n + 1), n,
      div_ne_zero (mul_ne_zero hf (pow_ne_zero _ hs0)) (pow_ne_zero _ exc_101), ?_⟩
    intro β hβ x hx
    have key := hdom β (valuation_rat_eq_one_1 hβ)
    have tez_100 : β 1 = 1 := map_one β
    have transport_cartan_weight : ∀ x y, β (x * y) = β x * β y := map_mul β
    have ha : β s ≠ 0 := (Valuation.ne_zero_iff β).mpr hs0
    have logarithmic_error_bound_1 : (({s⁻¹} : Finset K) * S).sup β = (β s)⁻¹ * S.sup β := by
      rw [sup_product_valuation_mul _ transport_cartan_weight, Finset.sup_singleton, map_inv₀]
    have eT : (({t⁻¹} : Finset K) * T).sup β = (β t)⁻¹ * T.sup β := by
      rw [sup_product_valuation_mul _ transport_cartan_weight, Finset.sup_singleton, map_inv₀]
    have hS1 : 1 ≤ (({s⁻¹} : Finset K) * S).sup β := determinant_valuation_bound_1 _ tez_100 (one_mem_inv_singleton_mul hs hs0)
    have hle_101 : 1 ≤ H.sup β := determinant_valuation_bound_1 _ tez_100 h_loc_9798
    have commutator_of_weight_vector : β f * (((β t)⁻¹ * T.sup β) ^ m) ^ n * ((β t)⁻¹ * T.sup β) ≤
        (((β s)⁻¹ * S.sup β) ^ m * H.sup β) ^ n := by
      have component_mul_projection_apply : ValuativeSubspaces.size β ((({s⁻¹} : Finset K) * S) ^ m * H) =
          ((β s)⁻¹ * S.sup β) ^ m * H.sup β := by
        rw [size_eq_sum_of_coeff_zero _ _ (by rw [sup_product_valuation_mul _ transport_cartan_weight, sup_pow_eq_pow_sup _ tez_100 transport_cartan_weight]; exact one_le_mul (one_le_pow₀ hS1) hle_101),
          sup_product_valuation_mul _ transport_cartan_weight, sup_pow_eq_pow_sup _ tez_100 transport_cartan_weight, logarithmic_error_bound_1]
      have height_one_prime_weight : ((β t)⁻¹ * T.sup β) ^ m ≤ ValuativeSubspaces.size β ((({t⁻¹} : Finset K) * T) ^ m) := by
        rw [← eT, ← sup_pow_eq_pow_sup _ tez_100 transport_cartan_weight]
        exact le_sup_right
      have h_loc_24168 : (β t)⁻¹ * T.sup β ≤ ValuativeSubspaces.size β (({t⁻¹} : Finset K) * T) := by
        rw [← eT]
        exact le_sup_right
      rw [← component_mul_projection_apply]
      refine le_trans ?_ key
      gcongr
    obtain ⟨u, hu, y, hy, rfl⟩ := Finset.mem_mul.mp hx
    rw [Finset.mem_singleton.mp hu]
    have eva_108 : (S ^ (m * n) * H ^ n).Nonempty :=
      (Finset.Nonempty.pow ⟨s, hs⟩).mul (Finset.Nonempty.pow ⟨1, h_loc_9798⟩)
    obtain ⟨z, hz, specialize_integer_variables⟩ := Finset.exists_mem_eq_sup _ eva_108 β
    refine ⟨z, hz, ?_⟩
    rw [← specialize_integer_variables, sup_product_valuation_mul _ transport_cartan_weight, sup_pow_eq_pow_sup _ tez_100 transport_cartan_weight, sup_pow_eq_pow_sup _ tez_100 transport_cartan_weight]
    have hy' : β y ≤ T.sup β ^ (m * n + 1) := by
      rw [← sup_pow_eq_pow_sup _ tez_100 transport_cartan_weight]
      exact Finset.le_sup hy
    rw [map_mul, map_div₀, map_mul, map_pow, map_pow]
    calc β f * β s ^ (m * n) / β t ^ (m * n + 1) * β y
        ≤ β f * β s ^ (m * n) / β t ^ (m * n + 1) * T.sup β ^ (m * n + 1) := by gcongr
      _ = β s ^ (m * n) * (β f * (((β t)⁻¹ * T.sup β) ^ m) ^ n * ((β t)⁻¹ * T.sup β)) := by
          rw [← pow_mul, div_eq_mul_inv, ← inv_pow]
          ring
      _ ≤ β s ^ (m * n) * (((β s)⁻¹ * S.sup β) ^ m * H.sup β) ^ n := by gcongr
      _ = S.sup β ^ (m * n) * H.sup β ^ n := by
          rw [mul_pow, ← pow_mul, mul_pow, ← mul_assoc, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ ha,
            one_pow, one_mul]
  · intro L Ω _ _ _ τ hB i _
    have tez_100 : ∀ b : AbsoluteValueExtensionPoint L τ, b.1 (i 1) = 1 := fun b => by simp
    have transport_cartan_weight : ∀ (b : AbsoluteValueExtensionPoint L τ) x y, b.1 (i (x * y)) = b.1 (i x) * b.1 (i y) := fun b x y => by simp
    have hS' := one_mem_inv_singleton_mul hs hs0
    have hT' := one_mem_inv_singleton_mul ht exc_101
    have logarithmic_error_bound_1 := ((hM K L Ω τ hB i).2 S s hs hs0).2
    have eT := ((hM K L Ω τ hB i).2 T t ht exc_101).2
    have hcmp := h_loc_21451 L Ω τ hB i
    rw [logarithmic_error_bound_1, eT] at hcmp
    have component_mul_projection_apply : ValuativeSubspaces.ht L τ i ((({s⁻¹} : Finset K) * S) ^ m * H) =
        m * ValuativeSubspaces.ht L τ i ({s⁻¹} * S) + ValuativeSubspaces.ht L τ i H := by
      unfold ValuativeSubspaces.ht
      rw [← finite_action_smul_add hA hB _ (log_size_embedding_sum hM hB i hS') (log_size_embedding_sum hM hB i h_loc_9798)]
      congr 1
      funext b
      exact log_size_pow_mul _ (tez_100 b) (transport_cartan_weight b) hS' h_loc_9798 m
    have lie_adjoint_matrix : ValuativeSubspaces.ht L τ i ((({t⁻¹} : Finset K) * T) ^ m) = m * ValuativeSubspaces.ht L τ i ({t⁻¹} * T) := by
      unfold ValuativeSubspaces.ht
      rw [← residue_weight_eq_succ hA hB _ (log_size_embedding_sum hM hB i hT')]
      congr 1
      funext b
      exact log_size_pow _ (tez_100 b) (transport_cartan_weight b) hT' m
    rw [component_mul_projection_apply, lie_adjoint_matrix]
    nlinarith [mul_le_mul_of_nonneg_left hcmp (Nat.cast_nonneg (α := ℝ) m)]

end w_arith.ValuedFieldExtensions_5.RingExpr
