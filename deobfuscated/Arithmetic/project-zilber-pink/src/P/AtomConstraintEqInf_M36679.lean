module
public import P.CoefficientBoundNonneg_M69702

@[expose] public section

noncomputable section
namespace Ari_102.Pri_101.PolynomialElimination_2
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {m : ℕ} {N : ℝ} (c : subgroup_set_condition)

section
omit [CharP K p]
variable {ι : Type} {dep : ι → ℕ} {ω : ι → ℝ} {γ γ' : ℝ} {Q : Pol_101 K dep}

private theorem mem_weight_filtration_of_lt (h : Q ∈ weight_filtration_1 p dep K ω γ) (hγ : γ < γ') : Q ∈ weight_filtration p dep K ω γ' :=
  mem_weighted_submodule_iff_support.2 fun a ha => (mem_iff_support_weight_le.1 h a ha).trans_lt hγ
private theorem weight_filtration_mono_19 (h : Q ∈ weight_filtration p dep K ω γ) (hγ : γ ≤ γ') : Q ∈ weight_filtration p dep K ω γ' :=
  mem_weighted_submodule_iff_support.2 fun a ha => (mem_weighted_submodule_iff_support.1 h a ha).trans_le hγ
end

omit [CharP K p] in
private theorem atom_constraint_eq_inf (z : Pri_101.WittCoordinateLift ℤ) (T : Finset (Fin 7)) (θ : ℝ) :
    homogeneous_dehomogenization_bound p _ K N ((BoundedLatticePairs.atom (SevenIndexConstraint.t z T θ)).eval (constraint_submodule_2 p K m N)) =
      weight_filtration_submodule _ K (integer_witt_lift p K z) (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero T) (θ * N) ⊓ uniform_projective_property p _ K N := polynomial_submodule_eq_inf _

omit [CharP K p] in
private theorem uniform_projective_property_inf (ω : Fin 7 → NNReal) (γ : ℝ) :
    homogeneous_dehomogenization_bound p _ K N ((BoundedLatticePairs.atom (SevenIndexConstraint.c ω γ)).eval (constraint_submodule_2 p K m N)) =
      weight_filtration p _ K (fun l => (ω l : ℝ)) (γ * N) ⊓ uniform_projective_property p _ K N := polynomial_submodule_eq_inf _

private theorem eval_sup_and_inf {α L : Type} [Lattice L] (f : α → L) (x y : BoundedLatticePairs α) :
    (x ⊔ y).eval f = x.eval f ⊔ y.eval f ∧ (x ⊓ y).eval f = x.eval f ⊓ y.eval f := ⟨rfl, rfl⟩

theorem mem_weight_filtration_inf_projective {γ : ℝ} :
    homogeneous_dehomogenization_bound p _ K N ((subgroup_set_condition.o γ).eval (constraint_submodule_2 p K m N)) = weighted_polynomial_space p _ K (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {6}) (γ * N) ⊓ uniform_projective_property p _ K N := by
  rw [subgroup_set_condition.o, atom_constraint_eq_inf, integer_witt_lift_zero, zero_lift_eq_weighted_space]

theorem filtration_le_eval_coefficient (v : Fin 3) (e : ℕ) :
    component_weight_submodule p K m v e (5 * c.θ * N) ⊓ uniform_projective_property p _ K N ≤ homogeneous_dehomogenization_bound p _ K N ((c.a v e).eval (constraint_submodule_2 p K m N)) := by
  rintro Q ⟨h1, h2⟩
  simp only [component_weight_submodule, SetLike.mem_coe, Submodule.mem_iInf] at h1
  rw [subgroup_set_condition.a, fold_constraint_mem_iff]
  refine ⟨by rw [atom_constraint_eq_inf]; exact ⟨h1 0, h2⟩, fun x hx => ?_⟩
  obtain ⟨z, -, rfl⟩ := List.mem_map.1 hx
  rw [atom_constraint_eq_inf]; exact ⟨h1 z, h2⟩

theorem filtration_le_eval_denominator (v : Fin 3) :
    weighted_component_submodule p K m v (3 * (c.θ * N)) ⊓ uniform_projective_property p _ K N ≤ homogeneous_dehomogenization_bound p _ K N ((c.d v).eval (constraint_submodule_2 p K m N)) := by
  rintro Q ⟨h1, h2⟩
  simp only [weighted_component_submodule, SetLike.mem_coe, Submodule.mem_iInf] at h1
  rw [subgroup_set_condition.d, fold_constraint_mem_iff]
  refine ⟨by rw [atom_constraint_eq_inf, mul_assoc]; exact ⟨h1 0, h2⟩, fun x hx => ?_⟩
  obtain ⟨z, -, rfl⟩ := List.mem_map.1 hx
  rw [atom_constraint_eq_inf, mul_assoc]; exact ⟨h1 z, h2⟩

theorem filtration_parameter_bound {l T s ρ : ℝ} (hθ : 0 ≤ c.θ * N) (ha : c.residue_mass ≤ 1) (hb : c.theta_sign_exponent ≤ 1)
    (hT : 0 ≤ T * (l + s))
    (hg : ∀ e : ℕ, 1 ≤ e → e ≤ c.r₀ ^ 2 →
      (c.g e + 4 * c.θ) * N + 5 * c.θ * N + (e + m + 1) * (5 * c.θ * N) + 1 ≤
      T * ((e - 1) * l - s * e))
    (hγ : (c.residue_mass + c.theta_sign_exponent) * (T * (l + s)) + 4 * (c.θ * N) < c.γ₁ * N)
    (hN : ((c.r₀ ^ 2 : ℕ) + 1) * (2 * (T * (l + s))) + ρ < N)
    {P : Pol_101 K (exponent_vector 2 (m + 1))} (hP : P ∈ joint_weight_filtration p K m (c.r₀ ^ 2) l T s) {R : Pol_101 K (seven_component_weight (m + 1))}
    (h1 : R ∈ weight_filtration_1 p _ K 1 ρ) (h2 : R ∈ weight_filtration p _ K (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {4, 5, 6}) (c.θ * N))
    (h3 : R ∈ weight_filtration_1 p _ K (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {0, 1}) (4 * (c.θ * N))) :
    exists_map_of_aeval_eq_zero_iff p K m P * R ∈ homogeneous_dehomogenization_bound p _ K N (c.k₁.eval (constraint_submodule_2 p K m N)) := by
  have hP1 := (mem_joint_weight_filtration_iff.1 hP).1
  have hr : 0 ≤ ((c.r₀ ^ 2 : ℕ) : ℝ) * (T * (l + s)) := mul_nonneg (Nat.cast_nonneg _) hT
  have h_loc_22810 : exists_map_of_aeval_eq_zero_iff p K m P * R ∈ uniform_projective_property p _ K N := mem_weight_filtration_of_lt (mul_mem_weight_filtration_add_2 (initial_term_mem_weight_filtration (ω := 1)
    (by convert adjoint_filtration_le_weight_filtration hP using 2; ext i; fin_cases i <;> rfl)) h1) (by nlinarith)
  have hW : exists_map_of_aeval_eq_zero_iff p K m P ∈ weight_filtration_1 p _ K (fun l => (c.w₁ l : ℝ)) ((c.residue_mass + c.theta_sign_exponent) * (T * (l + s))) := by
    refine initial_term_mem_weight_filtration (mem_iff_support_weight_le.2 fun a ha => ?_)
    have h0 := mem_iff_support_weight_le.1 (hP1 0) a ha; have h_loc_21736 := mem_iff_support_weight_le.1 (hP1 1) a ha
    rw [adjoin_finrank_product_bound]
    simp only [subgroup_set_condition.w₁, Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith [NNReal.coe_nonneg c.residue_mass, NNReal.coe_nonneg c.theta_sign_exponent]
  have h_loc_13004 : R ∈ weight_filtration_1 p _ K (fun l => (c.w₁ l : ℝ)) (4 * (c.θ * N)) := mem_iff_support_weight_le.2 fun a ha =>
    (adjoint_bound_mono (fun l => by fin_cases l <;> simp [subgroup_set_condition.w₁, coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero] <;> assumption_mod_cast) a).trans
      (mem_iff_support_weight_le.1 h3 a ha)
  rw [subgroup_set_condition.k₁, fold_constraint_mem_iff, (eval_sup_and_inf _ _ _).1, dehomogenization_inf]
  refine ⟨⟨?_, ?_⟩, fun x hx => ?_⟩
  · rw [subgroup_set_condition.h, uniform_projective_property_inf, real_weight_eq_coefficient]; exact Submodule.mem_inf.2 ⟨by
      simpa only [zero_add] using (mul_mem_weight_filtration_of_mixed_mem (initial_term_mem_weight_filtration (ω := coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {4, 5, 6})
      (γ := 0) (mem_iff_support_weight_le.2 fun a _ => by rw [adjoin_finrank_product_bound]; simp [coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero])) h2), h_loc_22810⟩
  · rw [uniform_projective_property_inf]; exact ⟨mem_weight_filtration_of_lt (mul_mem_weight_filtration_add_2 hW h_loc_13004) hγ, h_loc_22810⟩
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
  rw [Finset.mem_toList, subgroup_set_condition.types, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hq
  obtain ⟨⟨-, he1, intertwine_transformed_operator⟩, -⟩ := hq
  have he : (q.2 : ℝ) ≤ ((c.r₀ ^ 2 : ℕ) : ℝ) := by exact_mod_cast intertwine_transformed_operator
  rw [(eval_sup_and_inf _ _ _).2, dehomogenization_sup]
  exact SetLike.le_def.1 (sup_le_sup (filtration_le_eval_coefficient c q.1 q.2) mem_weight_filtration_inf_projective.ge) (weight_filtration_estimate he1
    ((mem_joint_weight_filtration_iff.1 hP).2 q.1 q.2 he1 intertwine_transformed_operator) (adjoint_filtration_le_weight_filtration hP) h1 (by linarith) (hg q.2 he1 intertwine_transformed_operator)
    (by nlinarith [mul_le_mul_of_nonneg_right he (by linarith : (0 : ℝ) ≤ 2 * (T * (l + s)))]))

theorem perturbed_filtration_estimate {l T s : ℝ} {h : MvPolynomial (Fin 2) K} {δ G G' : ℕ}
    (h0 : h ≠ 0) (hh : h.IsHomogeneous δ)
    (hδ : δ ≤ G') (hG : δ + G ≤ 2 * G') (hc : disjoint_average_norm_dist_bounds p _ K h ∈ perturbed_joint_filtration p K m (c.r₀ ^ 2) l T s δ)
    (hθ : 0 ≤ c.θ * N) (ha : c.residue_mass ≤ 3 / 5) (hb : c.theta_sign_exponent ≤ 3 / 5) (hT : 0 ≤ T * (l + s))
    (hg : ∀ e : ℕ, 1 ≤ e → e ≤ c.r₀ ^ 2 →
      (c.g e + 4 * c.θ) * N + 5 * c.θ * N + (e + m + 1) * (5 * c.θ * N) + 1 ≤
      T * ((e - 1) * l - s * e))
    (hγ : (c.residue_mass + c.theta_sign_exponent) * (T * (l + s)) + 4 * (c.θ * N) < c.γ₁ * N)
    (hN : ((c.r₀ ^ 2 : ℕ) + 1) * (2 * (T * (l + s))) + (2 * G' + c.θ * N) < N)
    (hg₂ : (c.g₂ + 2 * c.θ) * N + 3 * (c.θ * N) < G) (h_loc_22239 : 3 / 5 * (2 * G') + c.θ * N ≤ c.γ₂ * N)
    {Q : Pol_101 K (seven_component_weight (m + 1))} (hQ : Q ∈ weight_filtration p _ K 1 (c.θ * N)) :
    assemble_coefficient_data p K m G' * Q ∈ homogeneous_dehomogenization_bound p _ K N (c.k₂.eval (constraint_submodule_2 p K m N)) := by
  have hr : 0 ≤ ((c.r₀ ^ 2 : ℕ) : ℝ) * (T * (l + s)) := mul_nonneg (Nat.cast_nonneg _) hT
  have ha' : (c.residue_mass : ℝ) ≤ 3 / 5 := by exact_mod_cast ha
  have hb' : (c.theta_sign_exponent : ℝ) ≤ 3 / 5 := by exact_mod_cast hb
  have hQ' : ∀ ω : Fin 7 → ℝ, (∀ l, ω l ≤ 1) → Q ∈ weight_filtration p _ K ω (c.θ * N) := fun ω hω =>
    mem_weighted_submodule_iff_support.2 fun a ha => (adjoint_bound_mono hω a).trans_lt (mem_weighted_submodule_iff_support.1 hQ a ha)
  have h_loc_22810 : assemble_coefficient_data p K m G' * Q ∈ uniform_projective_property p _ K N :=
    weight_filtration_mono_19 (mul_mem_weight_filtration_of_mixed_mem (assembled_coefficients_mem_filtration (ω := 1) (τ := 1) G' le_rfl le_rfl) hQ) (by nlinarith)
  rw [subgroup_set_condition.k₂, fold_constraint_mem_iff, (eval_sup_and_inf _ _ _).1, dehomogenization_inf]
  refine ⟨⟨?_, ?_⟩, fun x hx => ?_⟩
  · rw [subgroup_set_condition.h, uniform_projective_property_inf, real_weight_eq_coefficient]; exact Submodule.mem_inf.2 ⟨by
      simpa only [zero_mul, zero_add] using (mul_mem_weight_filtration_of_mixed_mem (assembled_coefficients_mem_filtration
      (ω := coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {4, 5, 6}) (τ := 0) G' (by simp [coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero]) (by simp [coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero]))
      (hQ' _ fun l => by simp only [coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero]; split_ifs <;> norm_num)), h_loc_22810⟩
  · rw [uniform_projective_property_inf]; refine ⟨weight_filtration_mono_19 (mul_mem_weight_filtration_of_mixed_mem (assembled_coefficients_mem_filtration (τ := 3 / 5) G' (by simpa [subgroup_set_condition.w₂] using ha')
      (by simpa [subgroup_set_condition.w₂] using hb')) (hQ' _ fun l => ?_)) h_loc_22239, h_loc_22810⟩
    fin_cases l <;> simp [subgroup_set_condition.w₂] <;> linarith
  obtain ⟨v, wed_100, rfl⟩ := List.mem_map.1 hx
  have height_cons_one_le_sum : v ≠ 0 := by rintro rfl; simp at wed_100
  rw [(eval_sup_and_inf _ _ _).2, (eval_sup_and_inf _ _ _).2, dehomogenization_sup, dehomogenization_sup]
  exact SetLike.le_def.1 (sup_le_sup (sup_le_sup le_rfl (filtration_le_eval_denominator c v)) mem_weight_filtration_inf_projective.ge)
    (polynomial_subspace_estimate_1 (μ := 2 * (T * (l + s))) (g := (c.g₂ + 2 * c.θ) * N) height_cons_one_le_sum h0 hh hδ hG hθ
      (by linarith) adjoint_filtration_le_weight_filtration hc (fun P hP R h1 h2 h3 => filtration_parameter_bound c hθ
        (by exact_mod_cast ha'.trans (by norm_num)) (by exact_mod_cast hb'.trans (by norm_num))
        hT hg hγ hN hP h1 h2 h3) hg₂ (by nlinarith) hQ)

omit [CharP K p] in
theorem finrank_le_of_mul_mem {b : Submodule K (height_parameter_space p (seven_component_weight (m + 1)) K N)} {F : Pol_101 K (seven_component_weight (m + 1))}
    {y : WittCoordinateLift p (Fin 7) K} {θ : ℝ}
    (hF : ev K _ y F ≠ 0) (hb : ∀ Q ∈ weight_filtration p _ K 1 θ, F * Q ∈ homogeneous_dehomogenization_bound p _ K N b) :
    (Module.finrank K (weight_filtration p (seven_component_weight (m + 1)) K 1 θ) : ℝ) ≤
      subspace_distance_3 (exists_bounded_integral_polynomial p _ K N (weight_filtration_submodule _ K y (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero Finset.univ) θ)) b := by
  have hF0 : F ≠ 0 := fun h => hF (by rw [h, map_zero])
  have hinj : Function.Injective (LinearMap.mulLeft K F) := fun x y h => mul_left_cancel₀ hF0 h
  simp only [subspace_distance_3]
  rw [le_sub_iff_add_le, (Submodule.equivMapOfInjective _ hinj (weight_filtration p _ K 1 θ)).finrank_eq]
  norm_cast
  refine finrank_add_le_finrank_sup (fun _ ⟨Q, hQ, e⟩ => e ▸ hb Q hQ) (Submodule.disjoint_def.2 ?_)
  rintro _ ⟨Q, hQ, rfl⟩ h
  rw [polynomial_submodule_eq_inf] at h
  have e1 : coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero (Finset.univ : Finset (Fin 7)) = 1 := funext fun l => by simp [coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero]
  have h2 := mem_weight_filtration_of_mul_1 hF (by rw [← e1]; exact h.1)
  have h4 : trdeg_of_independent_coordinate_polynomials _ K y Q = 0 :=
    MvPolynomial.support_eq_empty.1 (Finset.eq_empty_of_forall_notMem fun a ha => lt_asymm
      (mem_weighted_submodule_iff_support.1 (weight_filtration_preserved (fun _ => zero_le_one) y hQ) a ha)
      (mem_weight_submodule_iff.1 (id h2 : _ ∈ weighted_polynomial_space p _ K 1 θ) a ha))
  have h5 := congrArg (trdeg_of_independent_coordinate_polynomials _ K (-y)) h4
  rw [← period_uniformization_add, neg_add_cancel, period_action_zero, AlgHom.id_apply, map_zero] at h5
  simp [h5]

end Ari_102.Pri_101.PolynomialElimination_2
