import P.ExistsMapOfAevalEqZeroIff_M03775
import P.ExistsBoundedAnnihilatorOfAeval_M86607
import P.ExistsBoundedIndexSpanningFamily_M25899
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PolynomialMethods.ArithmeticPolynomial_4.LocalScaleSystem]
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.RankedValueSpace.A
open Matrix Finset Polynomial finite_scale_index.L Module NumberField H IntermediateField
variable {D : IsHypersurfacePresentation} {𝔱 : RootCorootAxioms D.n} {x : complex_coordinate_condition D.n ℝ}
theorem exists_integer_weights_preserving_sums (k : ℕ) : PolynomialMethods.Y.determinant_product_equations (PolynomialMethods.Y.WeightedIrreducibilityBounds k) (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 1) PolynomialMethods.Y.WeightedIrreducibilityBounds fun (K : ℕ) => ∀ S : Finset ℂ, S.card ≤ k → ∃ w : ℂ → ℤ, (∀ b, w b ∈ I K) ∧
    ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a + b = c ↔ w a + w b = w c :=
  ⟨8 ^ 4 ^ k, PolynomialMethods.stable_under_bounded_equations.exists_bounded_integer_weights k⟩
theorem exists_extended_auxiliary_bounds (wr : intermediate_field_property_1) (D : IsHypersurfacePresentation) : PolynomialMethods.Y.determinant_product_equations (PolynomialMethods.Y.WeightedIrreducibilityBounds D) (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 2) PolynomialMethods.Y.WeightedIrreducibilityBounds fun c => ∀ 𝔱 x π, root_coordinate_condition_2 D 𝔱 x → IsScaledOrthogonalProjection 𝔱 π → ∃ h E, ExtendedAuxiliaryPolynomialBounds D.L c h E ∧ E 0 = quadratic_form_eq_neg_trace ℂ π := by
  classical
  refine (exists_integer_weights_preserving_sums (D.n + 1)).projective_point_condition_mono fun c hc 𝔱 x π mt ⟨p1, p2, projection_eq_of_bracket_eq_zero⟩ => ?_
  obtain ⟨t, m, l⟩ := (wr D 𝔱 x mt).2
  have norm_bound_operator_action : ∀ a ∈ 𝔱, ∀ b ∈ 𝔱, ad D.L ℚ a *ᵥ b = 0 := fun a u b v => (mt.2 b).1 v a u
  have s := separable_minpoly_ad_of_mul_vec_eq_zero (connectedComponentIn_subset _ _ mt.1.1) (ad_mul_vec_eq_zero_of_mem mt.1.2.2 fun a u => norm_bound_operator_action a u _ m)
  have pc := congrArg (quadratic_form_eq_neg_trace ℂ) (projection_eq_of_bracket_eq_zero _ m)
  have ack_lower_bounds := ad_base_change (L := D.L) ℂ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t)
  have hU := norm_bound_operator_action _ m
  generalize ad D.L ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t) = A at s l pc ack_lower_bounds hU
  have h := (spectral_condition_of_separable_minpoly s).mono (insert_erase_subset 0 _)
  have tendsto_inv_pow_at_top_zero : ∀ b ∈ (polynomial_relation_of_integral A).erase 0, ∃ v ≠ 0, quadratic_form_eq_neg_trace ℂ A *ᵥ v = b • v := fun b u => exists_trace_eigenvector (mem_of_mem_erase u)
  have c1 := pred_card_le_card_erase (s := polynomial_relation_of_integral A) (a := 0)
  have c0 := (card_erase_le (a := 0)).trans (polynomial_relation_card_le (A := A))
  have n0 := notMem_erase 0 (polynomial_relation_of_integral A)
  rw [← card_roots_eq_minpoly_degree s] at l
  generalize (polynomial_relation_of_integral A).erase 0 = T at h tendsto_inv_pow_at_top_zero c1 c0 n0
  obtain ⟨w, optional_relation_witness, hw⟩ := hc (insert 0 T) ((card_insert_le _ _).trans (by omega))
  have z0 := mem_insert_self 0 T
  have wei_121 : w 0 = 0 := by simpa using (hw 0 z0 0 z0 0 z0).1 (add_zero _)
  have wi : ∀ a ∈ insert 0 T, ∀ b ∈ insert 0 T, w a = w b → a = b := fun a u b v e => by
    simpa using (hw a u 0 z0 b v).2 (by rw [wei_121, add_zero, e])
  have le : ∀ b, quadratic_form_eq_neg_trace ℂ A * thi_100 (insert 0 T) A b = b • thi_100 _ A b := fun b => mulVec_injective (funext fun v => by
    rw [← mulVec_mulVec, h.isolate_weight_component, smul_mulVec])
  have R : RationalSymplecticTransport (quadratic_form_eq_neg_trace ℂ A) (insert 0 T) id (thi_100 (insert 0 T) A) := ⟨fun _ _ => id, h.tendsto_of_flat_valuation_transfer, le, fun b => by
    have := ((commute_X (Lagrange.basis (insert 0 T) id b)).map (aeval (quadratic_form_eq_neg_trace ℂ A))).eq
    rw [aeval_X] at this
    exact this.symm.trans (le b)⟩
  let V : M D.n ℚ → ℂ → Submodule ℂ (Fin D.n → ℂ) := fun g b => LinearMap.eqLocus (toLin' (quadratic_form_eq_neg_trace ℂ g)) (b • LinearMap.id)
  have mem_range_iff_mul_vec_eq : ∀ g b v, v ∈ V g b ↔ quadratic_form_eq_neg_trace ℂ g *ᵥ v = b • v := fun _ _ _ => Iff.rfl
  have tt : ∑ b ∈ insert 0 T, finrank ℂ (V A b) = D.n := Nat.cast_injective (R := ℂ) (by
    have := congrArg trace h.tendsto_of_flat_valuation_transfer
    rw [trace_sum, trace_one, Fintype.card_fin] at this
    rw [← this, Nat.cast_sum]
    exact sum_congr rfl fun b m => (LinearMap.IsProj.trace ⟨h.isolate_weight_component b, fun v => projector_mul_eigenvector m⟩).symm.trans (trace_toLin'_eq _))
  have r1 : ∀ b ∈ T, 1 ≤ finrank ℂ (V A b) := fun b m =>
    let ⟨v, v0, e⟩ := tendsto_inv_pow_at_top_zero b m; finrank_pos_iff_exists_ne_zero.2 ⟨⟨v, e⟩, fun z => v0 (congrArg Subtype.val z)⟩
  have s1 := sum_le_sum r1
  have u1 : finrank ℚ 𝔱 ≤ finrank ℂ ↥(V A 0 ⊓ V π 1) := algebraic_of_affine_coordinates fun a m => ⟨(mem_range_iff_mul_vec_eq _ _ _).2 (by
    rw [complexification_mul_vec_rat, hU a m, zero_smul]; exact funext fun _ => map_zero _), (mem_range_iff_mul_vec_eq _ _ _).2 (by rw [complexification_mul_vec_rat, p2 a m, one_smul])⟩
  have mem_subfield_of_algebraic_sequence := Submodule.finrank_mono (inf_le_left (a := V A 0) (b := V π 1))
  have c2 := card_eq_sum_ones T
  rw [sum_insert n0] at tt
  have e0 : thi_100 (insert 0 T) A 0 = quadratic_form_eq_neg_trace ℂ π := by
    have := Submodule.eq_of_le_of_finrank_le (inf_le_left (a := V A 0) (b := V π 1)) (by omega)
    rw [map_mul, map_mul] at pc
    refine Eq.trans (mulVec_injective (funext fun v => ?_)) ((R.commute_local_parameter_pow pc 0).trans (mulVec_injective (funext fun v => ?_)))
    · rw [← mulVec_mulVec, (mem_range_iff_mul_vec_eq _ _ _).1 (this.ge (h.isolate_weight_component 0 v)).2, one_smul]
    · rw [← mulVec_mulVec, projector_mul_eigenvector z0 (by rw [mulVec_mulVec, ← map_mul, show A * π = 0 from mulVec_injective (funext fun z => by
        rw [← mulVec_mulVec, hU _ (p1 z),  zero_mulVec]), map_zero, zero_mulVec, zero_smul])]
  obtain ⟨δ, d1⟩ : ∃ δ, ∀ b ∈ insert 0 T, δ * thi_100 (insert 0 T) A b = (w b : ℂ) • thi_100 (insert 0 T) A b :=
    ⟨∑ b ∈ insert 0 T, (w b : ℂ) • thi_100 _ A b, fun b u => by
      rw [sum_mul, sum_eq_single_of_mem b u fun a _ z => by rw [smul_mul_assoc, R.sum_ex_eq_ite_dvd z, smul_zero], smul_mul_assoc, R.exists_idempotent_of_prime_components]⟩
  have d2 := R.commute_local_parameter_pow (κ := δ) (R.ext fun b u => by rw [mul_assoc, mul_assoc, le, d1 b u, mul_smul_comm, mul_smul_comm, le, d1 b u, smul_comm])
  have d3 : ∀ b ∈ insert 0 T, ∀ v, quadratic_form_eq_neg_trace ℂ A *ᵥ v = b • v → δ *ᵥ v = (w b : ℂ) • v := fun b u v e => by
    rw [← projector_mul_eigenvector u e, mulVec_mulVec, d1 b u, smul_mulVec]
  obtain ⟨y, rfl⟩ := exists_ad_eq_of_derivation D.mem (δ := δ) (h.ext (f := matrix_to_derivation_polynomial D.L ℂ ∘ₗ toLin' δ)
    (f' := (LinearMap.mulLeft ℂ δ - LinearMap.mulRight ℂ δ) ∘ₗ matrix_to_derivation_polynomial D.L ℂ) fun a map_tensor_action_1 u map_partial_sum => mulVec_injective (funext (h.ext
      (f := toLin' (ad D.L ℂ (δ *ᵥ u))) (f' := toLin' (δ * ad D.L ℂ u - ad D.L ℂ u * δ)) fun b combine_algebra_blocks v ev => by
        have e : quadratic_form_eq_neg_trace ℂ A *ᵥ ad D.L ℂ u *ᵥ v = (a + b) • ad D.L ℂ u *ᵥ v := by
          rw [ack_lower_bounds] at map_partial_sum ev ⊢
          rw [exists_section_derivative_matrix, map_partial_sum, ev, ad_smul_of_comm_ring, smul_mulVec, mulVec_smul, add_smul]
        rw [toLin'_apply, toLin'_apply, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, d3 a map_tensor_action_1 u map_partial_sum, d3 b combine_algebra_blocks v ev, ad_smul_of_comm_ring, smul_mulVec,
          mulVec_smul]
        by_cases z : ad D.L ℂ u *ᵥ v = 0
        · simp [z]
        · rw [d3 _ (h.pow_mul_mem_of_span_mul_le e z) _ e, ← (hw a map_tensor_action_1 b combine_algebra_blocks _ (h.pow_mul_mem_of_span_mul_le e z)).1 rfl, Int.cast_add, add_smul, add_sub_cancel_right])))
  have fb : ∀ b ∈ insert 0 T, ∑ a ∈ insert 0 T with w a = w b, thi_100 (insert 0 T) A a = thi_100 _ A b := fun b u =>
    sum_eq_single_of_mem b (mem_filter.2 ⟨u, rfl⟩) fun a v z => absurd (wi a (mem_filter.1 v).1 b u (mem_filter.1 v).2) z
  have pair_eq_code_of_equality := (fb 0 z0).trans e0
  rw [wei_121] at pair_eq_code_of_equality
  refine ⟨y, fun i => ∑ a ∈ insert 0 T with w a = i, thi_100 (insert 0 T) A a, ⟨⟨Int.cast_injective,
    (sum_fiberwise_of_maps_to (fun b _ => optional_relation_witness b) _).trans h.tendsto_of_flat_valuation_transfer, fun i => ?_, fun i => ?_⟩, fun i z => ?_, fun a => ?_⟩, pair_eq_code_of_equality⟩
  · rw [mul_sum, smul_sum]
    exact sum_congr rfl fun a v => (mem_filter.1 v).2 ▸ d1 a (mem_filter.1 v).1
  · rw [sum_mul, smul_sum]
    exact sum_congr rfl fun a v => (mem_filter.1 v).2 ▸ (d2 a).symm.trans (d1 a (mem_filter.1 v).1)
  · by_cases o : ∃ b ∈ insert 0 T, w b = i
    swap
    · rw [filter_false_of_mem fun b u e => o ⟨b, u, e⟩]
      simp
    obtain ⟨b, u, rfl⟩ := o
    have m := (mem_insert.1 u).resolve_left fun e => z (e ▸ wei_121)
    obtain ⟨v, -, k⟩ := finrank_eq_one_iff'.1 ((sum_eq_sum_iff_of_le r1).1 (by omega) b m).symm
    choose r hr using fun a => k ⟨_, h.isolate_weight_component b (Pi.single a 1)⟩
    have : ∀ a a', thi_100 (insert 0 T) A b a a' = r a' * v.1 a := fun a a' => by simpa using (congrFun (congrArg Subtype.val (hr a')) a).symm
    intro a a' b b'
    rw [fb _ u, this, this, this, this]
    ring
  · rw [pair_eq_code_of_equality, show (quadratic_form_eq_neg_trace ℂ π)ᵀ a = algebraMap ℚ ℂ ∘ (π *ᵥ Pi.single a 1) by rw [mulVec_single_one]; rfl, ← ad_base_change, ← map_mul,
      show _ * π = 0 from mulVec_injective (funext fun z => by rw [← mulVec_mulVec, norm_bound_operator_action _ (p1 _) _ (p1 z), zero_mulVec]), map_zero]
end finite_scale_index.RankedValueSpace.A
