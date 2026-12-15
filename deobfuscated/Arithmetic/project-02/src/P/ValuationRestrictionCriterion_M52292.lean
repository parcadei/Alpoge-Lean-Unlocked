import P.FieldPointFunctor_M11548
import P.EventuallyPlaneIntegralEstimate_M51342
import P.LengthLeThreeMulScale_M51928

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.ValuedSubspaces

open Module IntermediateFieldIndependence_2 IntermediateField discriminant_error_bound valuation_subring_local_section_condition
open scoped NNReal Classical Matrix

theorem valuation_restriction_criterion_1 : intermediate_valuation_independence := by
  intro k transcendence_basis_specialization_step h_loc_18844 h_loc_5826 L Ω F _ _ _ _ _ _ t hB hg ρ r E η ξ hE b S M P w io hP hA
  set X := E.X with hX
  have hC := k.has_100
  have hM : IntegralProjectiveFamily X b.1 M := hP.model
  have hpre := hM.pre
  have hF : WittCoordinateRelations X b.1 M := configuration_map_normalization k hB X b M hM
  have hsub : P ⊆ S.filtration_data_of_injective_cast := hP.sub
  have := hB.char
  have hb2 : b.1 2 = 1 := by
    have h := b.modular_multiplier_eq_one (a := (2 : L)) two_ne_zero
    rwa [map_ofNat] at h
  have house_zero_2 : ∀ y, X.exists_residue_specialization y 0 = 0 := fun y => by simpa using (hC.field_algebra_condition_23 Ω F X y 0 0 0).2
  have := hC.algebraic_field_condition_1 Ω F
  choose! Y Y' h_ne_zero_726 h_loc_9511 h_arg_487 h_mem_868 h_arg_1774 h_arg_3580 using
    fun β (hβ : β ∈ P) => h_loc_18844 L Ω F t hB X b S M hpre β (hsub hβ) _ (hA.width β hβ)
  obtain ⟨D, h_exists_127, hinj, hD⟩ := h_loc_5826 L Ω F t hB hg X b S M hM
  have hx0 : X.x ≠ 0 := fun h => by
    have := X.hD
    rw [h, map_zero] at this
    exact zero_ne_one this
  set induced_specialization := (hC.algebraic_relation Ω F X.x hx0).toFinset with h_le_2334
  have h_loc_12741 : ∀ y j, y ∉ induced_specialization → E.transfer_derivation_bounds y.R j = 0 := by
    intro y j hy
    have h0 : y.valuation_pow_degree_le_of_total_degree_le X.x = 0 := by simpa [induced_specialization] using hy
    have hmem : X.x ∈ y.R := (hC.field_algebra_condition_4 Ω F y X.x).2 (Or.inr h0.ge)
    exact ite_eq_left hmem
  set h_loc_2498 := P.biUnion fun β => ({Y β, Y' β} : Finset (Place_1 Ω F)) with h_loc_15685
  have h_iff_4 : ∀ y, y ∈ h_loc_2498 ↔ ∃ β ∈ P, y = Y β ∨ y = Y' β := by
    intro y
    simp [h_loc_2498]
  have h_ne_75 : ∀ y, y ∉ h_loc_2498 → ∀ β ∈ P, y ≠ Y β ∧ y ≠ Y' β := fun y hy β hβ =>
    ⟨fun e => hy ((h_iff_4 y).2 ⟨β, hβ, Or.inl e⟩), fun e => hy ((h_iff_4 y).2 ⟨β, hβ, Or.inr e⟩)⟩
  have rat_norm_inv_two_le_one : ∀ q ∈ X.R 2 0, ∀ y : Place_1 Ω F, y.finrank_le_sum_local_contributions (-(2 * X.K y)) q := by
    intro q hq y
    have := (hC.algebraic_extension_condition_1 Ω F _ q).1 hq y
    simpa [Frame.R] using this
  have hw0 : ∀ k, w k ≠ 0 := fun k h => by
    have h1 := hA.on.apply k
    simp only [h, inv_zero, zero_smul] at h1
    rw [hA.on.map_zero_1] at h1
    exact zero_ne_one h1
  let ψ : Fin ρ → F →ₗ[Ω] Ω := fun j => ∑ y ∈ induced_specialization, place_linear_form X hC y (E.transfer_derivation_bounds y.R j) -
    ∑ β ∈ P, if j = io β then place_linear_form X hC (Y β) (comparison_scalar X M β) + place_linear_form X hC (Y' β) (comparison_scalar X M β) else 0
  have hψ : ∀ j q, ψ j q = ∑ y ∈ induced_specialization, X.exists_residue_specialization y (E.transfer_derivation_bounds y.R j * q) - ∑ β ∈ P,
      if j = io β then X.exists_residue_specialization (Y β) (comparison_scalar X M β * q) + X.exists_residue_specialization (Y' β) (comparison_scalar X M β * q) else 0 := by
    intro j q
    simp only [ψ, LinearMap.sub_apply, LinearMap.sum_apply]
    congr 1
    refine Finset.sum_congr rfl fun β _ => ?_
    split_ifs <;> simp [residue_pairing_apply]
  have h_loc_16134 : ∀ j k, ∑ y ∈ induced_specialization, X.exists_residue_specialization y (E.transfer_derivation_bounds y.R j * η k) = if j = k then 1 else 0 := by
    intro j k
    rw [← hE.dual j k, finsum_eq_sum_of_support_subset _ (s := induced_specialization) ?_]
    intro y hy
    by_contra h
    exact (Function.mem_support.1 hy) (by rw [h_loc_12741 y j h, zero_mul, house_zero_2])
  have hbound : ∀ j k, b.1 (ψ j (η k)) ≤ b.1 (w k) := by
    intro j k
    rw [hψ, h_loc_16134]
    by_cases hj : ∃ β ∈ P, io β = j
    · obtain ⟨β, hβ, rfl⟩ := hj
      have hsum : (∑ β' ∈ P, if io β = io β' then X.exists_residue_specialization (Y β') (comparison_scalar X M β' * η k) +
          X.exists_residue_specialization (Y' β') (comparison_scalar X M β' * η k) else 0) =
          X.exists_residue_specialization (Y β) (comparison_scalar X M β * η k) + X.exists_residue_specialization (Y' β) (comparison_scalar X M β * η k) := by
        rw [Finset.sum_eq_single_of_mem β hβ]
        · exact ite_eq_left rfl
        · intro β' hβ' eva_108
          exact ite_eq_right fun e => eva_108 (hA.inj hβ' hβ e.symm)
      rw [hsum]
      refine length_le_three_mul_scale X M hC hF hb2 (hsub hβ) (hw0 _) (h_loc_9511 β hβ) (h_arg_487 β hβ) (h_arg_3580 β hβ)
        (fun a ha h => (h_arg_1774 β hβ a ha).1 h) (hw0 k) ?_ ?_
      · by_cases hk : io β = k
        · exact Or.inr ⟨by rw [hk], ite_eq_left hk⟩
        · exact Or.inl (ite_eq_right hk)
      · obtain ⟨a, ha, a', ha', he⟩ := hA.value β hβ k
        refine ⟨a, ha, a', ha', ?_⟩
        rw [← he]
        congr 1
        by_cases hk : io β = k
        · simp [hk]
        · simp [hk, Ne.symm hk]
    · simp only [not_exists, not_and] at hj
      have hsum : (∑ β ∈ P, if j = io β then X.exists_residue_specialization (Y β) (comparison_scalar X M β * η k) +
          X.exists_residue_specialization (Y' β) (comparison_scalar X M β * η k) else 0) = 0 :=
        Finset.sum_eq_zero fun β hβ => ite_eq_right fun e => hj β hβ e.symm
      rw [hsum, sub_zero]
      by_cases hk : j = k
      · subst hk
        rw [ite_eq_left rfl, hA.one j hj]
      · rw [ite_eq_right hk, map_zero]
        exact zero_le
  have h_loc_554 : ∀ j (q : X.R 2 0), b.1 ((ψ j).domRestrict (X.R 2 0) q) ≤ frame_valuation X 2 b.1 q.1 := fun j q => by
    rw [LinearMap.domRestrict_apply]
    exact linear_form_bound_on_span b.1 _ hA.on (ψ j) (hbound j) (by rw [hE.span]; exact q.2)
  choose cs h_le_4627 hcs using fun j => hD ((ψ j).domRestrict (X.R 2 0)) (h_loc_554 j)
  have h_loc_6582 : ∀ y (f g : F), X.exists_residue_specialization y (f - g) = X.exists_residue_specialization y f - X.exists_residue_specialization y g := by
    intro y f g
    have e : f - g = f + algebraMap Ω F (-1) * g := by simp [sub_eq_add_neg]
    rw [e, (hC.field_algebra_condition_23 Ω F X y _ _ 0).1, (hC.field_algebra_condition_23 Ω F X y _ 0 (-1)).2]
    ring
  have hdisj : (P : Set S.monodromy_comparison_condition).PairwiseDisjoint fun β => ({Y β, Y' β} : Finset (Place_1 Ω F)) := by
    intro β hβ β' hβ' eva_108
    refine Finset.disjoint_left.2 fun y hy hy' => ?_
    have ho : M.Over y β := by
      rcases Finset.mem_insert.1 hy with e | e
      · exact e ▸ h_loc_9511 β hβ
      · exact (Finset.mem_singleton.1 e) ▸ h_arg_487 β hβ
    have ho' : M.Over y β' := by
      rcases Finset.mem_insert.1 hy' with e | e
      · exact e ▸ h_loc_9511 β' hβ'
      · exact (Finset.mem_singleton.1 e) ▸ h_arg_487 β' hβ'
    rcases M.prime_extension_unique ho ho' with e | e
    · exact eva_108 e.symm
    · exact hA.edge β hβ (e ▸ hβ')
  have h_mem_2413 : ∀ y ∈ h_loc_2498, M.sp y ∈ S.filtration_data_of_injective_cast := by
    intro y hy
    obtain ⟨β, hβ, e⟩ := (h_iff_4 y).1 hy
    have ho : M.Over y β := by
      rcases e with e | e
      · exact e ▸ h_loc_9511 β hβ
      · exact e ▸ h_arg_487 β hβ
    rcases ho with e | e
    · exact e ▸ hsub hβ
    · exact e ▸ S.adjoint_mem_iff.2 (hsub hβ)
  have h_loc_19443 : Disjoint h_loc_2498 D := Finset.disjoint_left.2 fun y hy h_mem_1263 => h_exists_127 y h_mem_1263 (h_mem_2413 y hy)
  set rel_101 := induced_specialization ∪ h_loc_2498 ∪ D with analytic_condition_12
  have h_mem_807 : ∀ j, ∀ q ∈ X.R 2 0,
      ∑ y ∈ rel_101, X.exists_residue_specialization y ((E.transfer_derivation_bounds y.R j - place_interpolation_coeff X M P io D cs (M.sp y) j) * q) = 0 := by
    intro j q hq
    have hlo_172 := rat_norm_inv_two_le_one q hq
    simp only [sub_mul, h_loc_6582, Finset.sum_sub_distrib]
    have h1 : ∑ y ∈ rel_101, X.exists_residue_specialization y (E.transfer_derivation_bounds y.R j * q) = ∑ y ∈ induced_specialization, X.exists_residue_specialization y (E.transfer_derivation_bounds y.R j * q) := by
      refine (Finset.sum_subset (fun y hy => ?_) fun y _ hy => ?_).symm
      · simp [rel_101, hy]
      · rw [h_loc_12741 y j hy, zero_mul, house_zero_2]
    have h2 : ∑ y ∈ rel_101, X.exists_residue_specialization y (place_interpolation_coeff X M P io D cs (M.sp y) j * q) =
        ∑ y ∈ h_loc_2498 ∪ D, X.exists_residue_specialization y (place_interpolation_coeff X M P io D cs (M.sp y) j * q) := by
      refine (Finset.sum_subset (fun y hy => ?_) fun y _ hy => ?_).symm
      · rcases Finset.mem_union.1 hy with h | h <;> simp [rel_101, h]
      · have h_le_2894 : y ∉ h_loc_2498 := fun h => hy (Finset.mem_union_left _ h)
        have h_mem_1263 : y ∉ D := fun h => hy (Finset.mem_union_right _ h)
        exact hC.polynomial_algebra_condition_6 Ω F X y _ (y.place_order_antitone (le_of_eq (by ring)) (y.place_bound_const_mul hC.intermediate_field_polynomial_condition_holds_6
          (monodromy_interpolation_congr X M hC hF hsub cs h_mem_868 y (h_ne_75 y h_le_2894) h_mem_1263 j) (hlo_172 y)))
    have h3 : ∑ y ∈ D, X.exists_residue_specialization y (place_interpolation_coeff X M P io D cs (M.sp y) j * q) = ψ j q := by
      have := hcs j ⟨q, hq⟩
      rw [LinearMap.domRestrict_apply] at this
      rw [this]
      exact Finset.sum_congr rfl fun y hy => interpolation_of_injective_specialization X M hC hF hsub h_exists_127 hinj cs hy j (hlo_172 y)
    have h4 : ∑ y ∈ h_loc_2498, X.exists_residue_specialization y (place_interpolation_coeff X M P io D cs (M.sp y) j * q) = ∑ β ∈ P,
        if j = io β then X.exists_residue_specialization (Y β) (comparison_scalar X M β * q) + X.exists_residue_specialization (Y' β) (comparison_scalar X M β * q) else 0 := by
      rw [h_loc_15685, Finset.sum_biUnion hdisj]
      refine Finset.sum_congr rfl fun β hβ => ?_
      rw [Finset.sum_pair (h_ne_zero_726 β hβ), monodromy_comparison_of_interpolation X M hC hF hsub hA.adj_100 h_exists_127 cs hβ (h_loc_9511 β hβ) j (hlo_172 _),
        monodromy_comparison_of_interpolation X M hC hF hsub hA.adj_100 h_exists_127 cs hβ (h_arg_487 β hβ) j (hlo_172 _)]
      split_ifs <;> simp
    rw [h1, h2, Finset.sum_union h_loc_19443, h3, h4, hψ]
    ring
  have hR : X.R 1 (-(-X.K)) = X.R 2 0 := by
    simp only [Frame.R, neg_neg, one_smul, two_smul, add_zero]
  have hf : ∀ j, ∃ f : F, ∀ y : Place_1 Ω F, y.finrank_le_sum_local_contributions (X.K y) (f - (E.transfer_derivation_bounds y.R j - place_interpolation_coeff X M P io D cs (M.sp y) j)) := by
    intro j
    obtain ⟨f, combine_arithmetic_bounds, hout⟩ := (hC.dual_intermediate_field_bound Ω F X (-X.K) rel_101
      (fun y => E.transfer_derivation_bounds y.R j - place_interpolation_coeff X M P io D cs (M.sp y) j)).2 fun q hq => h_mem_807 j q (hR ▸ hq)
    refine ⟨f, fun y => ?_⟩
    by_cases hy : y ∈ rel_101
    · simpa using combine_arithmetic_bounds y hy
    · have hyx : y ∉ induced_specialization := fun h => hy (by simp [rel_101, h])
      have h_le_2894 : y ∉ h_loc_2498 := fun h => hy (by simp [rel_101, h])
      have h_mem_1263 : y ∉ D := fun h => hy (by simp [rel_101, h])
      rw [h_loc_12741 y j hyx, zero_sub, sub_neg_eq_add]
      exact hC.to_add_valuation_1 Ω F y _ _ _ (by simpa using hout y hy)
        (monodromy_interpolation_congr X M hC hF hsub cs h_mem_868 y (h_ne_75 y h_le_2894) h_mem_1263 j)
  choose f hf using hf
  refine ⟨f, fun β j => f j + place_interpolation_coeff X M P io D cs β j, ⟨?_, ?_, ?_⟩⟩
  ·
    intro β y hy j
    have hg0 := hF.exists_transcendence_basis_of_valuations β
    have hinv : y.finrank_le_sum_local_contributions (-(X.K y)) (M.gen X β)⁻¹ := by
      rw [y.filtration_iff_le_valuation (inv_ne_zero hg0), y.valuation_exponent_inv_3 hC.intermediate_field_polynomial_condition_holds_6 hg0, hF.exists_finite_bihomogeneous_relations β y hy]
    have hsplit : (E.transfer_derivation_bounds y.R j - (f j + place_interpolation_coeff X M P io D cs β j)) / M.gen X β =
        -(f j - (E.transfer_derivation_bounds y.R j - place_interpolation_coeff X M P io D cs (M.sp y) j)) * (M.gen X β)⁻¹ +
          (place_interpolation_coeff X M P io D cs (M.sp y) j - place_interpolation_coeff X M P io D cs β j) / M.gen X β := by
      field_simp
      ring
    rw [hsplit]
    refine hC.to_add_valuation_1 Ω F y _ _ _ ?_ ?_
    · have := y.place_bound_const_mul hC.intermediate_field_polynomial_condition_holds_6 (y.local_bound_neg hC.intermediate_field_polynomial_condition_holds_6 (hf j y)) hinv
      simpa using this
    · rcases M.prime_extension_unique hy (M.over_specialization y) with e | e
      · rw [e, sub_self, zero_div]
        exact y.local_contribution_bound_zero _
      · rw [e, marked_fiber_comparison X M hsub hA.adj_100 h_exists_127 cs hF.node β j, add_sub_cancel_left]
        split_ifs with h
        · have h_loc_13390 : β ∈ S.filtration_data_of_injective_cast := h.1.elim (fun h => hsub h) fun h => S.adjoint_mem_iff.1 (hsub h)
          obtain ⟨-, hx, hy', -⟩ := hF.node β h_loc_13390
          have hxy := mul_ne_zero hx hy'
          have e2 : M.gen X β / (M.par β * M.par (S.adj_100 β)) / M.gen X β = (M.par β * M.par (S.adj_100 β))⁻¹ := by
            field_simp
          rw [e2, y.filtration_iff_le_valuation (inv_ne_zero hxy), y.valuation_exponent_inv_3 hC.intermediate_field_polynomial_condition_holds_6 hxy, hC.intermediate_field_polynomial_condition_holds_6 Ω F y _ _ hx hy',
            hF.clear β h_loc_13390 y hy, hF.clear _ (S.adjoint_mem_iff.2 h_loc_13390) y (M.over_transform_iff.2 hy)]
          simp
        · rw [zero_div]
          exact y.local_contribution_bound_zero _
  ·
    intro β j
    rw [add_sub_cancel_left]
    unfold place_interpolation_coeff
    rw [add_div]
    refine (M.v β.1).map_add_le ?_ ?_
    · split_ifs with h
      · have h_loc_13390 : β ∈ S.filtration_data_of_injective_cast := h.1.elim (fun h => hsub h) fun h => S.adjoint_mem_iff.1 (hsub h)
        obtain ⟨-, hx, -, hxy⟩ := hF.node β h_loc_13390
        have e2 : comparison_scalar X M β / M.gen X β = (M.par β * (M.par β - M.par (S.adj_100 β)))⁻¹ := by
          unfold comparison_scalar
          have := hF.exists_transcendence_basis_of_valuations β
          field_simp
        rw [e2, map_inv₀, map_mul, hF.valuation_parameter_eq_one β,
          Valuation.map_sub_eq_of_lt_left _ (by rw [hF.valuation_parameter_eq_one β]; exact hF.marked_fiber_parameter_lt_one β h_loc_13390), hF.valuation_parameter_eq_one β]
        simp
      · rw [zero_div, map_zero]
        exact zero_le
    · rw [place_interpolant, Finset.sum_div]
      refine (M.v β.1).map_sum_le fun y hy => ?_
      obtain ⟨-, commuting_matrix_polynomial_relation⟩ := Finset.mem_filter.1 hy
      have h_loc_8341 : M.Over y β := by
        rw [← commuting_matrix_polynomial_relation]
        exact M.over_specialization y
      have hlt : M.v β.1 (algebraMap Ω F (y.val (M.par β))) < M.v β.1 (M.par β) := by
        rw [hF.ext, hF.valuation_parameter_eq_one β]
        exact hF.mid β y h_loc_8341
      have hz : M.v β.1 (M.par β - algebraMap Ω F (y.val (M.par β))) = 1 := by
        rw [Valuation.map_sub_eq_of_lt_left _ hlt, hF.valuation_parameter_eq_one β]
      have h_loc_8439 : M.par β - algebraMap Ω F (y.val (M.par β)) ≠ 0 := fun h => by
        rw [h, map_zero] at hz
        exact zero_ne_one hz
      have e2 : algebraMap Ω F (cs j y) * (M.gen X β / (M.par β - algebraMap Ω F (y.val (M.par β)))) /
          M.gen X β = algebraMap Ω F (cs j y) * (M.par β - algebraMap Ω F (y.val (M.par β)))⁻¹ := by
        have := hF.exists_transcendence_basis_of_valuations β
        field_simp
      rw [e2, map_mul, map_inv₀, hz, inv_one, mul_one, hF.ext]
      exact h_le_4627 j y
  ·
    intro β j
    rw [marked_fiber_comparison X M hsub hA.adj_100 h_exists_127 cs hF.node β j]
    ring

end w_arith.ValuedFieldExtensions_5.ValuedSubspaces
