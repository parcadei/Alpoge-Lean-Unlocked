import P.ExistsRationalShiftDiagonal_M83051

namespace w_arith.IntermediateFieldIndependence_2

open scoped Classical

variable {k F : Type} [Field k] [Field F] [Algebra k F]

private noncomputable def placewise_scalar_map (x : F) : (Place_1 k F → F) →ₗ[k] (Place_1 k F → F) where
  toFun α := fun P => x * α P
  map_add' α β := by funext P; simp [mul_add]
  map_smul' c α := by funext P; simp

private theorem placewise_mul_apply (x : F) (α : Place_1 k F → F) :
    placewise_scalar_map x α = fun P => x * α P := rfl

private theorem scale_mem_place_function_submodule [IsCurveFunctionField k F] (hM : intermediate_field_polynomial_condition_52) (int_109 : finite_place_support) (x : F)
    {α : Place_1 k F → F} (hα : α ∈ place_function_submodule k F) : placewise_scalar_map x α ∈ place_function_submodule k F := by
  by_cases hx : x = 0
  · have h0 : placewise_scalar_map x α = 0 := by funext P; simp [placewise_mul_apply, hx]
    rw [h0]
    exact Submodule.zero_mem _
  have hle : place_function_submodule k F ≤ (place_function_submodule k F).comap (placewise_scalar_map x) := by
    unfold place_function_submodule
    refine Submodule.span_le.mpr fun β hβ => ?_
    refine Submodule.subset_span ?_
    show {P : Place_1 k F | ¬ P.finrank_le_sum_local_contributions 0 (x * β P)}.Finite
    have hβ' : {P : Place_1 k F | ¬ P.finrank_le_sum_local_contributions 0 (β P)}.Finite := hβ
    refine ((int_109 k F x hx).union hβ').subset fun P hP => ?_
    by_contra h
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
    apply hP
    have hx0 : P.finrank_le_sum_local_contributions 0 x := Or.inr (by omega)
    simpa using P.place_bound_const_mul hM hx0 h.2
  exact hle hα

private theorem mul_mem_divisor_section_add [IsCurveFunctionField k F] (hM : intermediate_field_polynomial_condition_52) {x : F} {D E : CartierDivisor k F}
    (hx : ∀ P : Place_1 k F, P.finrank_le_sum_local_contributions (-(D P)) x) {α : Place_1 k F → F} (hα : α ∈ divisor_section_space E) :
    placewise_scalar_map x α ∈ divisor_section_space (D + E) := by
  have hle : divisor_section_space E ≤ (divisor_section_space (D + E)).comap (placewise_scalar_map x) := by
    unfold divisor_section_space
    refine Submodule.span_le.mpr fun β hβ => ?_
    refine Submodule.subset_span ?_
    intro P
    have hβ' : P.finrank_le_sum_local_contributions (-(E P)) (β P) := hβ P
    refine P.place_order_antitone ?_ (P.place_bound_const_mul hM (hx P) hβ')
    simp only [Finsupp.coe_add, Pi.add_apply]
    omega
  exact hle hα

private theorem mul_mem_diagonal (x : F) {α : Place_1 k F → F} (hα : α ∈ exists_rational_shift_diagonal k F) :
    placewise_scalar_map x α ∈ exists_rational_shift_diagonal k F := by
  simp only [exists_rational_shift_diagonal, LinearMap.mem_range] at hα ⊢
  obtain ⟨f, rfl⟩ := hα
  exact ⟨x * f, by funext P; simp [placewise_mul_apply]⟩

private theorem mul_mem_section_sup_diagonal [IsCurveFunctionField k F] (hM : intermediate_field_polynomial_condition_52) {x : F} {D E : CartierDivisor k F}
    (hx : ∀ P : Place_1 k F, P.finrank_le_sum_local_contributions (-(D P)) x) {α : Place_1 k F → F} (hα : α ∈ divisor_section_space E ⊔ exists_rational_shift_diagonal k F) :
    placewise_scalar_map x α ∈ divisor_section_space (D + E) ⊔ exists_rational_shift_diagonal k F := by
  have hle : divisor_section_space E ⊔ exists_rational_shift_diagonal k F ≤ (divisor_section_space (D + E) ⊔ exists_rational_shift_diagonal k F).comap (placewise_scalar_map x) :=
    sup_le (fun β hβ => Submodule.mem_sup_left (mul_mem_divisor_section_add hM hx hβ))
      (fun β hβ => Submodule.mem_sup_right (mul_mem_diagonal x hβ))
  exact hle hα

private noncomputable def conjugate_dual_list_criterion [IsCurveFunctionField k F] (hI : intermediate_field_polynomial_property) (hM : intermediate_field_polynomial_condition_52)
    (lam : (Place_1 k F → F) →ₗ[k] k) (E B : CartierDivisor k F)
    (homogeneous_pred : ∀ α ∈ divisor_section_space E ⊔ exists_rational_shift_diagonal k F, lam α = 0) :
    galois_double_theta_translate k (E + B) →ₗ[k] Module.Dual k (divisor_section_space_1 k (-B)) where
  toFun x := Submodule.liftQ _ (lam ∘ₗ placewise_scalar_map (x : F) ∘ₗ (place_function_submodule k F).subtype) (by
    intro β hβ
    rw [LinearMap.mem_ker]
    have h := mul_mem_section_sup_diagonal hM ((hI k F (E + B) x).mp x.2) (Submodule.mem_comap.mp hβ)
    rw [add_neg_cancel_right] at h
    exact homogeneous_pred _ h)
  map_add' x y := by
    refine LinearMap.ext fun q => ?_
    obtain ⟨β, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    simp only [Submodule.liftQ_apply, LinearMap.add_apply, LinearMap.comp_apply,
      Submodule.coe_subtype, Submodule.coe_add, placewise_mul_apply]
    rw [← map_add]
    congr 1
    funext P
    simp [add_mul]
  map_smul' c x := by
    refine LinearMap.ext fun q => ?_
    obtain ⟨β, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    simp only [Submodule.liftQ_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      Submodule.coe_subtype, SetLike.val_smul, placewise_mul_apply, RingHom.id_apply]
    rw [← map_smul]
    congr 1
    funext P
    simp

private theorem conjugate_dual_list_of_place_function [IsCurveFunctionField k F] (hI : intermediate_field_polynomial_property) (hM : intermediate_field_polynomial_condition_52)
    (lam : (Place_1 k F → F) →ₗ[k] k) (E B : CartierDivisor k F)
    (homogeneous_pred : ∀ α ∈ divisor_section_space E ⊔ exists_rational_shift_diagonal k F, lam α = 0) (x : galois_double_theta_translate k (E + B)) (β : place_function_submodule k F) :
    conjugate_dual_list_criterion hI hM lam E B homogeneous_pred x (Submodule.Quotient.mk β) = lam (placewise_scalar_map (x : F) β) := rfl

private theorem functional_surjective_of_nonzero [IsCurveFunctionField k F] (hI : intermediate_field_polynomial_property) (hM : intermediate_field_polynomial_condition_52) (int_109 : finite_place_support)
    (lam : (Place_1 k F → F) →ₗ[k] k) (E B : CartierDivisor k F)
    (homogeneous_pred : ∀ α ∈ divisor_section_space E ⊔ exists_rational_shift_diagonal k F, lam α = 0) (eva_108 : ∃ α ∈ place_function_submodule k F, lam α ≠ 0) :
    Function.Injective (conjugate_dual_list_criterion hI hM lam E B homogeneous_pred) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro x hx
  by_contra h0
  have hx0 : (x : F) ≠ 0 := fun h => h0 (Subtype.ext h)
  obtain ⟨α, hα, h_arg_4683⟩ := eva_108
  apply h_arg_4683
  have hβ : placewise_scalar_map (x : F)⁻¹ α ∈ place_function_submodule k F := scale_mem_place_function_submodule hM int_109 _ hα
  have h := LinearMap.congr_fun (LinearMap.mem_ker.mp hx) (Submodule.Quotient.mk ⟨_, hβ⟩)
  rw [conjugate_dual_list_of_place_function, LinearMap.zero_apply] at h
  simpa [placewise_mul_apply, mul_inv_cancel_left₀ hx0] using h

private theorem negative_divisor_space_eq_bot_of_degree_pos [IsCurveFunctionField k F] (hI : intermediate_field_polynomial_property) (int_109 : finite_place_support) (hD : principal_divisor_degree_eq_zero)
    {B : CartierDivisor k F} (hB : 0 < B.finrank_adjoin_le_card_of_galois_labels) : galois_double_theta_translate k (-B) = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro f hf
  by_contra h0
  rw [hI k F] at hf
  have hle : ∀ P : Place_1 k F, B P ≤ hol_100 k f P := by
    intro P
    rw [holomorphic_order_eq_valuation_exponent int_109 h0]
    have h := (P.filtration_iff_le_valuation h0).mp (hf P)
    simp only [Finsupp.coe_neg, Pi.neg_apply, neg_neg] at h
    exact h
  have hnn : 0 ≤ (hol_100 k f - B).finrank_adjoin_le_card_of_galois_labels := by
    unfold CartierDivisor.finrank_adjoin_le_card_of_galois_labels
    rw [Finsupp.sum]
    exact Finset.sum_nonneg fun P _ => by
      simp only [Finsupp.coe_sub, Pi.sub_apply]
      linarith [hle P]
  rw [CartierDivisor.total_degree_aeval_le_of_affine_1, hD k F f h0] at hnn
  omega

theorem divisor_section_valuation_property : valuation_specialization_condition_13 := by
  intro h_loc_4634 _ _ hI hD int_109 hM _ _ _ k F _ _ _ _ lam mu E E' homogeneous_pred h_loc_24055 eva_108
  by_cases h_le_3245 : ∀ α ∈ place_function_submodule k F, mu α = 0
  · refine ⟨0, fun α hα => ?_⟩
    have h0 : (fun P : Place_1 k F => (0 : F) * α P) = 0 := by funext P; simp
    rw [h_le_3245 α hα, h0, map_zero]
  push Not at h_le_3245
  have hP : Nonempty (Place_1 k F) := by
    by_contra h
    rw [not_nonempty_iff] at h
    obtain ⟨α, _, hα0⟩ := eva_108
    apply hα0
    have h0 : α = 0 := funext fun P => (IsEmpty.false P).elim
    rw [h0, map_zero]
  obtain ⟨γ, hγ⟩ := h_loc_4634 k F
  set n : ℕ := (3 * γ - E.finrank_adjoin_le_card_of_galois_labels - E'.finrank_adjoin_le_card_of_galois_labels).toNat + 1 with hn
  have hn' : 3 * γ - E.finrank_adjoin_le_card_of_galois_labels - E'.finrank_adjoin_le_card_of_galois_labels ≤ ((3 * γ - E.finrank_adjoin_le_card_of_galois_labels - E'.finrank_adjoin_le_card_of_galois_labels).toNat : ℤ) := Int.self_le_toNat _
  set B : CartierDivisor k F := Finsupp.single (Classical.arbitrary (Place_1 k F)) (n : ℤ) with h_arg_4920
  have h_loc_8252 : B.finrank_adjoin_le_card_of_galois_labels = n := by
    unfold CartierDivisor.finrank_adjoin_le_card_of_galois_labels
    rw [h_arg_4920, Finsupp.sum_single_index rfl]
  have h_loc_5225 : galois_double_theta_translate k (-B) = ⊥ := negative_divisor_space_eq_bot_of_degree_pos hI int_109 hD (by rw [h_loc_8252]; omega)
  have : FiniteDimensional k (divisor_section_space_1 k (-B)) := (hγ (-B)).1
  have hd : (Module.finrank k (Module.Dual k (divisor_section_space_1 k (-B))) : ℤ) = n + γ - 1 := by
    rw [Subspace.dual_finrank_eq]
    have h := (hγ (-B)).2
    rw [h_loc_5225, finrank_bot, CartierDivisor.neg_label_value, h_loc_8252] at h
    unfold divisor_degree at h
    push_cast at h
    omega
  have h1 : E.finrank_adjoin_le_card_of_galois_labels + n + 1 - γ ≤ (Module.finrank k (galois_double_theta_translate k (E + B)) : ℤ) := by
    have h := (hγ (E + B)).2
    rw [CartierDivisor.support_partial_degree_add, h_loc_8252] at h
    have : (0 : ℤ) ≤ divisor_degree k (E + B) := Int.natCast_nonneg _
    omega
  have h2 : E'.finrank_adjoin_le_card_of_galois_labels + n + 1 - γ ≤ (Module.finrank k (galois_double_theta_translate k (E' + B)) : ℤ) := by
    have h := (hγ (E' + B)).2
    rw [CartierDivisor.support_partial_degree_add, h_loc_8252] at h
    have : (0 : ℤ) ≤ divisor_degree k (E' + B) := Int.natCast_nonneg _
    omega
  have hi1 := functional_surjective_of_nonzero hI hM int_109 lam E B homogeneous_pred eva_108
  have norm_inv_two_mul_i_le_one := functional_surjective_of_nonzero hI hM int_109 mu E' B h_loc_24055 h_le_3245
  set s := LinearMap.range (conjugate_dual_list_criterion hI hM lam E B homogeneous_pred)
  set t := LinearMap.range (conjugate_dual_list_criterion hI hM mu E' B h_loc_24055)
  have hs : Module.finrank k s = Module.finrank k (galois_double_theta_translate k (E + B)) :=
    LinearMap.finrank_range_of_inj hi1
  have ht : Module.finrank k t = Module.finrank k (galois_double_theta_translate k (E' + B)) :=
    LinearMap.finrank_range_of_inj norm_inv_two_mul_i_le_one
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq s t
  have hsup : Module.finrank k ↥(s ⊔ t) ≤ Module.finrank k (Module.Dual k (divisor_section_space_1 k (-B))) :=
    Submodule.finrank_le _
  have hinf : s ⊓ t ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at hsum
    have hsum' : (Module.finrank k ↥(s ⊔ t) : ℤ) =
        Module.finrank k (galois_double_theta_translate k (E + B)) + Module.finrank k (galois_double_theta_translate k (E' + B)) := by
      rw [← hs, ← ht]
      exact_mod_cast hsum
    have hlo_125 : (Module.finrank k ↥(s ⊔ t) : ℤ) ≤ Module.finrank k (Module.Dual k (divisor_section_space_1 k (-B))) :=
      by exact_mod_cast hsup
    omega
  obtain ⟨v, wed_100, height_cons_one_le_sum⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hinf
  obtain ⟨⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩⟩ := Submodule.mem_inf.mp wed_100
  have h_loc_14280 : (x₂ : F) ≠ 0 := by
    intro h
    have : x₂ = 0 := Subtype.ext h
    rw [this, map_zero] at hx₂
    exact height_cons_one_le_sum hx₂.symm
  refine ⟨x₁ / x₂, fun α hα => ?_⟩
  have hβ : placewise_scalar_map (x₂ : F)⁻¹ α ∈ place_function_submodule k F := scale_mem_place_function_submodule hM int_109 _ hα
  have h := LinearMap.congr_fun (hx₁.trans hx₂.symm) (Submodule.Quotient.mk ⟨_, hβ⟩)
  rw [conjugate_dual_list_of_place_function, conjugate_dual_list_of_place_function] at h
  have e1 : placewise_scalar_map (x₂ : F) (placewise_scalar_map (x₂ : F)⁻¹ α) = α := by
    funext P
    simp [placewise_mul_apply, mul_inv_cancel_left₀ h_loc_14280]
  have e2 : placewise_scalar_map (x₁ : F) (placewise_scalar_map (x₂ : F)⁻¹ α) = fun P => (x₁ : F) / x₂ * α P := by
    funext P
    simp only [placewise_mul_apply]
    rw [div_eq_mul_inv, mul_assoc]
  rw [e1, e2] at h
  exact h.symm

end w_arith.IntermediateFieldIndependence_2
