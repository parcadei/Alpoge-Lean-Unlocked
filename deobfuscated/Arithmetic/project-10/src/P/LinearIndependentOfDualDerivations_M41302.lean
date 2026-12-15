module
public import P.UniformBoxBounds_M87300

@[expose] public section

noncomputable section
namespace w_arith.V.weighted_order_bound.directional_derivative_nonneg_criterion
theorem finset_sum_derivations_apply_1 {K : Type} [Field K] [CharZero K] {τ : Type} (t : Finset τ) (f : τ → Derivation ℚ K K)
    (x : K) : (∑ k ∈ t, f k) x = ∑ k ∈ t, f k x := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Derivation.add_apply, ih]

theorem linear_independent_of_dual_derivations_1 {K : Type} [Field K] [CharZero K] {s : ℕ} (T : Fin s → K) (D : Fin s → Derivation ℚ K K)
    (dual : ∀ i j, D i (T j) = if i = j then 1 else 0) : LinearIndependent K D := by
  rw [Fintype.linearIndependent_iff]
  intro g hg j
  have h := congrArg (fun E : Derivation ℚ K K => E (T j)) hg
  simp only [finset_sum_derivations_apply_1, Derivation.smul_apply, dual, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Derivation.zero_apply] at h
  exact h

theorem MonicPolynomialSystem.derivation_family_spec (expansion : arithmetic_field_extension_condition) {𝒮 : SmoothHomogeneousPresentation} (X : MonicPolynomialSystem 𝒮) : X.rational_derivation_family_condition X.D := by
  refine ⟨⟨X.vertical, linear_independent_of_dual_derivations_1 X.T X.D X.dual⟩, fun a b => ?_⟩
  have h_loc_16134 : FieldExtensionData.derivation_coordinate_condition X.κ X.D X.T := ⟨fun i x hx => X.vertical i x hx, X.dual⟩
  have h_loc_5765 : ∀ x ∈ X.κ, ⁅X.D a, X.D b⁆ x = 0 := by
    intro x hx
    rw [Derivation.commutator_apply, X.vertical b x hx, X.vertical a x hx, map_zero, map_zero, sub_zero]
  rw [expansion X.K X.κ X.s X.T X.D X.basis h_loc_16134 _ h_loc_5765]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

theorem number_field_intermediate_field_condition_3 : field_descent_condition_4 := by
  intro finite_type_field_condition h_arg_4751 generated expansion 𝒮
  refine ⟨fun y => ?_, fun X => MonicPolynomialSystem.derivation_family_spec expansion X⟩
  obtain ⟨κ, hκ⟩ := h_arg_4751 𝒮.U 𝒮.J (fun _ => ℚ) 𝒮.𝔸 𝒮.tendsto
  obtain ⟨K, complex_function_space, submodule_size_bound, ι, κ', s, T, hmem, hfg, hbasis, hrange⟩ := generated 𝒮.𝔸.L κ y
  obtain ⟨D, h_loc_9241, h_loc_16134⟩ := finite_type_field_condition K κ' s T hbasis
  have h_loc_4613 : ((κ : Set 𝒮.𝔸.L) ∪ (y : Set 𝒮.𝔸.L)) = {x | 𝒮.𝔸.has_negligible_height x} ∪ (y : Set 𝒮.𝔸.L) := by
    ext x
    simp only [Set.mem_union, SetLike.mem_coe, Set.mem_ofPred_eq, hκ]
  refine ⟨{ K := K, field := complex_function_space, charZero := submodule_size_bound, ι := ι, κ := κ'
            mem_iff := fun x => (hmem x).trans (hκ _)
            exists_theta_mem_mul_with_smul_identity := fun z hz => ?_
            fg := hfg, s := s, T := T, basis := hbasis, D := D, vertical := h_loc_9241, dual := h_loc_16134 }, ?_⟩
  · have hz' : z ∈ ι.fieldRange := by
      rw [hrange]
      exact Subfield.subset_closure (Or.inl ((hκ z).2 hz))
    exact RingHom.mem_fieldRange.1 hz'
  · show ι.fieldRange = _
    rw [hrange, h_loc_4613]

end w_arith.V.weighted_order_bound.directional_derivative_nonneg_criterion
