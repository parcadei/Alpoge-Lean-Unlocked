module

public import P.BoundedProjectiveMap_M62262

@[expose] public section

noncomputable section

namespace Corollaries_1

open MvPolynomial ridout_form_condition

namespace ProjectiveLineMap

variable {F : Type} [Field F] {d : ℕ} (f : ProjectiveLineMap F d) (β : F)

private def bivariate_polynomial_2 : MvPolynomial (Fin 2) F :=
  f.form 1 * pderiv 0 (f.form 0) - f.form 0 * pderiv 0 (f.form 1)

private theorem critical_form_homogeneous : f.bivariate_polynomial_2.IsHomogeneous (d + (d - 1)) :=
  ((f.homogeneous 1).mul (f.homogeneous 0).pderiv).sub
    ((f.homogeneous 0).mul (f.homogeneous 1).pderiv)

private theorem aeval_auxiliary_succ (i : ℕ) (x : Fin 2 → AlgebraicClosure F) :
    aeval x (f.binary_auxiliary_polynomial_1 β (i + 1)) = aeval (f.algebraic_pair_transform x) (f.binary_auxiliary_polynomial_1 β i) := by
  rw [auxiliary_polynomial_add_iterates, iterate_forms_one, aeval_bind₁]
  rfl

private theorem binary_transform_derivative_identity (i : ℕ) (x : Fin 2 → AlgebraicClosure F)
    (hT : aeval (f.algebraic_pair_transform x) (f.binary_auxiliary_polynomial_1 β i) = 0) :
    f.algebraic_pair_transform x 1 * aeval x (pderiv 0 (f.binary_auxiliary_polynomial_1 β (i + 1))) =
        aeval (f.algebraic_pair_transform x) (pderiv 0 (f.binary_auxiliary_polynomial_1 β i)) * aeval x f.bivariate_polynomial_2 ∧
      f.algebraic_pair_transform x 0 * aeval x (pderiv 0 (f.binary_auxiliary_polynomial_1 β (i + 1))) =
        -(aeval (f.algebraic_pair_transform x) (pderiv 1 (f.binary_auxiliary_polynomial_1 β i)) * aeval x f.bivariate_polynomial_2) := by
  have h := aeval_pderiv_bind_at_zero (Ψ := f.form) (f.binary_auxiliary_is_homogeneous β i)
    (x := x) (y := f.algebraic_pair_transform x) (fun j => rfl) hT
  have hW : f.algebraic_pair_transform x 1 * aeval x (pderiv 0 (f.form 0)) -
      f.algebraic_pair_transform x 0 * aeval x (pderiv 0 (f.form 1)) = aeval x f.bivariate_polynomial_2 := by
    simp [bivariate_polynomial_2, algebraic_pair_transform]
  rw [auxiliary_polynomial_add_iterates, iterate_forms_one]
  rwa [hW] at h

private theorem critical_form_eval_ne_zero {i : ℕ} {a : AlgebraicClosure F}
    (h : f.algebraic_element_condition β (i + 1) a) : aeval ![a, 1] f.bivariate_polynomial_2 ≠ 0 := by
  intro hV
  have hx : (![a, 1] : Fin 2 → AlgebraicClosure F) ≠ 0 := fun h => by simpa using congrFun h 1
  have hy : f.algebraic_pair_transform ![a, 1] ≠ 0 := by simpa using iterate_algebraic_pair_transform_ne_zero f 1 hx
  have hT : aeval (f.algebraic_pair_transform ![a, 1]) (f.binary_auxiliary_polynomial_1 β i) = 0 := by
    rw [← aeval_auxiliary_succ]; exact h.1.1
  obtain ⟨h1, h0⟩ := f.binary_transform_derivative_identity β i _ hT
  rw [hV, mul_zero] at h1
  rw [hV, mul_zero, neg_zero] at h0
  apply hy
  funext e
  fin_cases e
  · exact (mul_eq_zero.mp h0).resolve_right h.2
  · exact (mul_eq_zero.mp h1).resolve_right h.2

private def specialize_coefficients_1 (a : AlgebraicClosure F) : Polynomial (AlgebraicClosure F) :=
  (exists_nonzero_integer_specialization (f.form 0)).map (algebraMap F _) -
    Polynomial.C a * (exists_nonzero_integer_specialization (f.form 1)).map (algebraMap F _)

private theorem eval_pair_determinant_polynomial (a δ : AlgebraicClosure F) :
    (f.specialize_coefficients_1 a).eval δ = aeval ![δ, 1] (f.form 0) - a * aeval ![δ, 1] (f.form 1) := by
  simp [specialize_coefficients_1, Polynomial.eval_map_algebraMap, aeval_reindexed_coordinate]

private theorem eval_specialized_derivative (a δ : AlgebraicClosure F) :
    (Polynomial.derivative (f.specialize_coefficients_1 a)).eval δ =
      aeval ![δ, 1] (pderiv 0 (f.form 0)) - a * aeval ![δ, 1] (pderiv 0 (f.form 1)) := by
  simp [specialize_coefficients_1, Polynomial.derivative_map, specialization_commutes_with_partial_derivative, Polynomial.eval_map_algebraMap,
    aeval_reindexed_coordinate]

private theorem transform_affine_preimage {a δ : AlgebraicClosure F}
    (hδ : (f.specialize_coefficients_1 a).IsRoot δ) :
    aeval ![δ, 1] (f.form 1) ≠ 0 ∧
      f.algebraic_pair_transform ![δ, 1] = aeval ![δ, 1] (f.form 1) • ![a, 1] := by
  have h0 : aeval ![δ, 1] (f.form 0) = a * aeval ![δ, 1] (f.form 1) := by
    have := hδ.eq_zero
    rw [eval_pair_determinant_polynomial, sub_eq_zero] at this
    exact this
  refine ⟨fun hc => ?_, ?_⟩
  · have := f.polynomial_system_1 ![δ, 1] fun e => by fin_cases e <;> simp_all
    simpa using congrFun this 1
  · funext e
    fin_cases e <;> simp [algebraic_pair_transform, h0, mul_comm]

private theorem specialization_eq_of_common_root {a a' δ : AlgebraicClosure F}
    (h : (f.specialize_coefficients_1 a).IsRoot δ) (h' : (f.specialize_coefficients_1 a').IsRoot δ) : a = a' := by
  obtain ⟨hc, hy⟩ := f.transform_affine_preimage h
  obtain ⟨-, hy'⟩ := f.transform_affine_preimage h'
  have := congrFun (hy.symm.trans hy') 0
  simp only [Pi.smul_apply, smul_eq_mul] at this
  simpa [hc] using this

private theorem admissible_of_specialized_root {i : ℕ} {a δ : AlgebraicClosure F}
    (ha : f.algebraic_element_condition β i a)
    (hβ : (f.specialize_coefficients_1 a).eval (algebraMap F _ β) ≠ 0)
    (automorphy_function_size : ∀ δ, f.algebraic_iterate_condition β (i + 1) δ → aeval ![δ, 1] f.bivariate_polynomial_2 ≠ 0)
    (hδ : (f.specialize_coefficients_1 a).IsRoot δ) : f.algebraic_element_condition β (i + 1) δ := by
  obtain ⟨hc, hy⟩ := f.transform_affine_preimage hδ
  have eval_weighted_homogeneous_smul_1 : ∀ s, aeval ![δ, 1] (f.binary_auxiliary_polynomial_1 β (s + 1)) =
      aeval ![δ, 1] (f.form 1) ^ d ^ s * aeval ![a, 1] (f.binary_auxiliary_polynomial_1 β s) := fun s => by
    rw [aeval_auxiliary_succ, hy, aeval_smul_of_is_homogeneous (f.binary_auxiliary_is_homogeneous β s)]
  have h_loc_15793 : f.algebraic_iterate_condition β (i + 1) δ := by
    refine ⟨by rw [eval_weighted_homogeneous_smul_1, ha.1.1, mul_zero], fun s hs => ?_⟩
    rcases s with _ | s
    · intro h0
      apply hβ
      have : δ = algebraMap F _ β := by simpa [binary_auxiliary_polynomial_1, iterate_forms, sub_eq_zero] using h0
      rw [← this]
      exact hδ
    · rw [eval_weighted_homogeneous_smul_1]
      exact mul_ne_zero (pow_ne_zero _ hc) (ha.1.2 s (by omega))
  refine ⟨h_loc_15793, fun h0 => ?_⟩
  have hT : aeval (f.algebraic_pair_transform ![δ, 1]) (f.binary_auxiliary_polynomial_1 β i) = 0 := by
    rw [← aeval_auxiliary_succ]
    exact h_loc_15793.1
  have h1 := (f.binary_transform_derivative_identity β i _ hT).1
  rw [h0, mul_zero, hy,
    aeval_smul_of_is_homogeneous ((f.binary_auxiliary_is_homogeneous β i).pderiv)] at h1
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hc) ha.2) (automorphy_function_size δ h_loc_15793) h1.symm

private theorem coeff_specialized_form (a : AlgebraicClosure F) :
    (f.specialize_coefficients_1 a).coeff d = aeval ![1, 0] (f.form 0) - a * aeval ![1, 0] (f.form 1) := by
  have h : ∀ G : MvPolynomial (Fin 2) F,
      aeval ![1, 0] G = algebraMap F (AlgebraicClosure F) (eval ![1, 0] G) := fun G => by
    rw [show (![1, 0] : Fin 2 → AlgebraicClosure F) = algebraMap F _ ∘ ![1, 0] by
      funext e; fin_cases e <;> simp, MvPolynomial.aeval_algebraMap_apply]
    rfl
  simp [specialize_coefficients_1, coeff_specialization_eq_eval (f.homogeneous _), h]

private theorem specialized_roots_nodup_card {a : AlgebraicClosure F}
    (htop : (f.specialize_coefficients_1 a).coeff d ≠ 0)
    (h_loc_14836 : ∀ δ, (f.specialize_coefficients_1 a).IsRoot δ →
      (Polynomial.derivative (f.specialize_coefficients_1 a)).eval δ ≠ 0) :
    (f.specialize_coefficients_1 a).roots.Nodup ∧ (f.specialize_coefficients_1 a).roots.card = d := by
  classical
  have hle : (f.specialize_coefficients_1 a).natDegree ≤ d := by
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · rw [Polynomial.natDegree_map]
      exact nat_degree_specialization_le_of_homogeneous (f.homogeneous 0)
    · refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
      rw [Polynomial.natDegree_map]
      exact nat_degree_specialization_le_of_homogeneous (f.homogeneous 1)
  have eva_108 : f.specialize_coefficients_1 a ≠ 0 := fun h => htop (by simp [h])
  have hnd : (f.specialize_coefficients_1 a).roots.Nodup := by
    refine Multiset.nodup_iff_count_le_one.2 fun δ => ?_
    rw [Polynomial.count_roots]
    by_contra h
    have := (Polynomial.one_lt_rootMultiplicity_iff_isRoot (t := δ) eva_108).1 (by omega)
    exact h_loc_14836 δ this.1 this.2
  rw [IsAlgClosed.card_roots_eq_natDegree]
  exact ⟨hnd, Polynomial.natDegree_eq_of_le_of_coeff_ne_zero hle htop⟩

private theorem critical_form_eval_at_root {a δ : AlgebraicClosure F}
    (hδ : (f.specialize_coefficients_1 a).IsRoot δ) :
    aeval ![δ, 1] f.bivariate_polynomial_2 =
      aeval ![δ, 1] (f.form 1) * (Polynomial.derivative (f.specialize_coefficients_1 a)).eval δ := by
  have h0 : aeval ![δ, 1] (f.form 0) = a * aeval ![δ, 1] (f.form 1) := by
    have := hδ.eq_zero
    rwa [eval_pair_determinant_polynomial, sub_eq_zero] at this
  rw [eval_specialized_derivative]
  simp only [bivariate_polynomial_2, map_sub, map_mul, h0]
  ring

private theorem specialization_root_condition (hd : 2 ≤ d) {i : ℕ} {s : Finset (AlgebraicClosure F)}
    (hs : ∀ a ∈ s, f.algebraic_element_condition β i a)
    (hβ : ∀ a ∈ s, (f.specialize_coefficients_1 a).eval (algebraMap F _ β) ≠ 0)
    (htop : ∀ a ∈ s, (f.specialize_coefficients_1 a).coeff d ≠ 0)
    (automorphy_function_size : ∀ δ, f.algebraic_iterate_condition β (i + 1) δ → aeval ![δ, 1] f.bivariate_polynomial_2 ≠ 0) :
    ∃ s' : Finset (AlgebraicClosure F), 2 * s.card ≤ s'.card ∧
      ∀ δ ∈ s', f.algebraic_element_condition β (i + 1) δ := by
  classical
  have scaled_root_bound : ∀ a ∈ s, ∀ δ, (f.specialize_coefficients_1 a).IsRoot δ → f.algebraic_element_condition β (i + 1) δ :=
    fun a ha δ hδ => f.admissible_of_specialized_root β (hs a ha) (hβ a ha) automorphy_function_size hδ
  have hcard : ∀ a ∈ s, (f.specialize_coefficients_1 a).roots.toFinset.card = d := fun a ha => by
    obtain ⟨hnd, hc⟩ := f.specialized_roots_nodup_card (htop a ha) fun δ hδ h0 =>
      automorphy_function_size δ (scaled_root_bound a ha δ hδ).1 (by rw [f.critical_form_eval_at_root hδ, h0, mul_zero])
    rw [Multiset.toFinset_card_of_nodup hnd, hc]
  refine ⟨s.biUnion fun a => (f.specialize_coefficients_1 a).roots.toFinset, ?_, ?_⟩
  · rw [Finset.card_biUnion, Finset.sum_congr rfl hcard, Finset.sum_const, smul_eq_mul, mul_comm]
    · exact Nat.mul_le_mul_left _ hd
    · intro a _ a' _ eva_108
      refine Finset.disjoint_left.2 fun δ h h' => eva_108 ?_
      rw [Multiset.mem_toFinset, Polynomial.mem_roots'] at h h'
      exact f.specialization_eq_of_common_root h.2 h'.2
  · intro δ hδ
    obtain ⟨a, ha, h⟩ := Finset.mem_biUnion.1 hδ
    rw [Multiset.mem_toFinset, Polynomial.mem_roots'] at h
    exact scaled_root_bound a ha δ h.2

private theorem admissible_ratio_of_auxiliary_ne_zero {i : ℕ} {x : Fin 2 → AlgebraicClosure F} (hx1 : x 1 ≠ 0)
    (h : f.conjugate_pair_condition β i x) (h_loc_15793 : ∀ s < i, aeval x (f.binary_auxiliary_polynomial_1 β s) ≠ 0) :
    f.algebraic_element_condition β i (x 0 / x 1) := by
  have hx : x = x 1 • ![x 0 / x 1, 1] := by
    funext e
    fin_cases e
    · simp
      field_simp
    · simp
  have hG := f.binary_auxiliary_is_homogeneous β i
  obtain ⟨h0, k, hk⟩ := h
  rw [hx, aeval_smul_of_is_homogeneous hG] at h0
  rw [hx, aeval_smul_of_is_homogeneous hG.pderiv] at hk
  have h_loc_23187 := (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ hx1)
  refine ⟨⟨h_loc_23187, fun s hs hz => h_loc_15793 s hs ?_⟩, fun has_matrix_derivative_at_ratio => ?_⟩
  · rw [hx, aeval_smul_of_is_homogeneous (f.binary_auxiliary_is_homogeneous β s), hz, mul_zero]
  · have he := euler_identity_for_homogeneous_polynomial hG ![x 0 / x 1, 1]
    rw [h_loc_23187, mul_zero, has_matrix_derivative_at_ratio, mul_zero, zero_add] at he
    have lie_bracket_eq_zero_of_ne : aeval ![x 0 / x 1, 1] (pderiv 1 (f.binary_auxiliary_polynomial_1 β i)) = 0 := by simpa using he
    fin_cases k
    · exact hk (by simp [has_matrix_derivative_at_ratio])
    · exact hk (by simp [lie_bracket_eq_zero_of_ne])

private theorem auxiliary_zero_comparison {i j : ℕ} {x y : Fin 2 → AlgebraicClosure F}
    (hx : x ≠ 0) (hy : y ≠ 0) (hx1 : x 1 = 0) (hy1 : y 1 = 0)
    (hxi : aeval x (f.binary_auxiliary_polynomial_1 β i) = 0) (hxs : ∀ s < i, aeval x (f.binary_auxiliary_polynomial_1 β s) ≠ 0)
    (h_loc_23498 : aeval y (f.binary_auxiliary_polynomial_1 β j) = 0) (uniform_points_of_torsion_orbit_sum : ∀ s < j, aeval y (f.binary_auxiliary_polynomial_1 β s) ≠ 0) :
    i = j := by
  have hx0 : x 0 ≠ 0 := fun h0 => hx (by funext e; fin_cases e <;> simp [h0, hx1])
  have hy0 : y 0 ≠ 0 := fun h0 => hy (by funext e; fin_cases e <;> simp [h0, hy1])
  have hyx : y = (y 0 / x 0) • x := by
    funext e
    fin_cases e
    · simp
      field_simp
    · simp [hx1, hy1]
  have key : ∀ s, aeval y (f.binary_auxiliary_polynomial_1 β s) = 0 ↔ aeval x (f.binary_auxiliary_polynomial_1 β s) = 0 := fun s => by
    rw [hyx, aeval_smul_of_is_homogeneous (f.binary_auxiliary_is_homogeneous β s), mul_eq_zero,
      or_iff_right (pow_ne_zero _ (div_ne_zero hy0 hx0))]
  by_contra h
  rcases Nat.lt_or_gt_of_ne h with h | h
  · exact uniform_points_of_torsion_orbit_sum i h ((key i).2 hxi)
  · exact hxs j h ((key j).1 h_loc_23498)

private theorem eq_div_of_linear_relation {v : Fin 2 → AlgebraicClosure F} (wed_100 : v ≠ 0)
    {a : AlgebraicClosure F} (h : v 0 - a * v 1 = 0) : a = v 0 / v 1 := by
  have hv1 : v 1 ≠ 0 := fun h1 => wed_100 (by
    funext e
    fin_cases e
    · simpa [h1] using h
    · simpa using h1)
  field_simp
  linear_combination -h

end ProjectiveLineMap

namespace NumberFieldPolynomials_4

open ProjectiveLineMap

theorem binary_polynomial_number_field_condition : number_field_integral_condition_5 := by
  classical
  intro h_arg_1367 F _ _ d f β hd h_loc_6740
  choose x hx0 hxs hxf using h_arg_1367 F d f β hd h_loc_6740
  have hinf : ∀ i j, x i 1 = 0 → x j 1 = 0 → i = j := fun i j hi hj =>
    f.auxiliary_zero_comparison β (hx0 i) (hx0 j) hi hj (hxs i).1 (hxf i) (hxs j).1 (hxf j)
  have h_mem_822 : ∀ i, x i 1 ≠ 0 → f.algebraic_element_condition β i (x i 0 / x i 1) := fun i hi =>
    f.admissible_ratio_of_auxiliary_ne_zero β hi (hxs i) (hxf i)
  have hV : exists_nonzero_integer_specialization f.bivariate_polynomial_2 ≠ 0 := by
    obtain ⟨j, hj⟩ : ∃ j, x (j + 1) 1 ≠ 0 := by
      by_contra! h
      exact absurd (hinf 1 2 (h 0) (h 1)) (by norm_num)
    intro h
    exact f.critical_form_eval_ne_zero β (h_mem_822 _ hj) (by rw [← aeval_reindexed_coordinate, h, map_zero])
  have eva_108 : ∀ v : Fin 2 → AlgebraicClosure F, v ≠ 0 → f.algebraic_pair_transform v ≠ 0 := fun v wed_100 => by
    simpa using iterate_algebraic_pair_transform_ne_zero f 1 wed_100
  set E : Finset (AlgebraicClosure F) :=
    {f.algebraic_pair_transform ![algebraMap F _ β, 1] 0 / f.algebraic_pair_transform ![algebraMap F _ β, 1] 1,
      f.algebraic_pair_transform ![1, 0] 0 / f.algebraic_pair_transform ![1, 0] 1} ∪
      ((exists_nonzero_integer_specialization f.bivariate_polynomial_2).map (algebraMap F (AlgebraicClosure F))).roots.toFinset with h_loc_18443
  clear_value E
  have h_le_1352 : E.card ≤ 2 * d + 1 := by
    rw [h_loc_18443]
    have exists_weighted_homogeneous_monic_relation := nat_degree_specialization_le_of_homogeneous f.critical_form_homogeneous
    refine (Finset.card_union_le _ _).trans ?_
    have := (Multiset.toFinset_card_le _).trans
      ((Polynomial.card_roots' _).trans (Polynomial.natDegree_map_le (f := algebraMap F
        (AlgebraicClosure F)) (p := exists_nonzero_integer_specialization f.bivariate_polynomial_2)))
    have := Finset.card_le_two (a := f.algebraic_pair_transform ![algebraMap F _ β, 1] 0 /
      f.algebraic_pair_transform ![algebraMap F _ β, 1] 1) (b := f.algebraic_pair_transform ![1, 0] 0 / f.algebraic_pair_transform ![1, 0] 1)
    omega
  have hlo_168 : ∀ a, a ∉ E →
      (f.specialize_coefficients_1 a).eval (algebraMap F _ β) ≠ 0 ∧ (f.specialize_coefficients_1 a).coeff d ≠ 0 := by
    intro a h_mem_2379
    constructor
    · intro h0
      rw [eval_pair_determinant_polynomial] at h0
      have := eq_div_of_linear_relation (eva_108 _ fun h => by simpa using congrFun h 1) h0
      exact h_mem_2379 (h_loc_18443 ▸ Finset.mem_union_left _ (Finset.mem_insert.2 (Or.inl this)))
    · intro h0
      rw [coeff_specialized_form] at h0
      have := eq_div_of_linear_relation (eva_108 _ fun h => by simpa using congrFun h 0) h0
      exact h_mem_2379 (h_loc_18443 ▸ Finset.mem_union_left _
        (Finset.mem_insert_of_mem (Finset.mem_singleton.2 this)))
  have h_loc_2869 : ∀ δ, aeval ![δ, 1] f.bivariate_polynomial_2 = 0 → δ ∈ E := fun δ h0 =>
    h_loc_18443 ▸ Finset.mem_union_right _ (Multiset.mem_toFinset.2 (Polynomial.mem_roots'.2
      ⟨Polynomial.map_ne_zero hV, by
        rw [Polynomial.IsRoot.def, Polynomial.eval_map_algebraMap, aeval_reindexed_coordinate]; exact h0⟩))
  have exists_square_parameter_configuration : ∀ j, (∀ e ∈ E, ¬ f.algebraic_iterate_condition β j e) → (∀ e ∈ E, ¬ f.algebraic_iterate_condition β (j + 1) e) →
      ∀ s : Finset (AlgebraicClosure F), (∀ a ∈ s, f.algebraic_element_condition β j a) →
        ∃ s' : Finset (AlgebraicClosure F), 2 * s.card ≤ s'.card ∧
          ∀ δ ∈ s', f.algebraic_element_condition β (j + 1) δ := fun j hj hj1 s hs =>
    f.specialization_root_condition β hd hs
      (fun a ha => (hlo_168 a fun h => hj a h (hs a ha).1).1)
      (fun a ha => (hlo_168 a fun h => hj a h (hs a ha).1).2)
      (fun δ hδ h0 => hj1 δ (h_loc_2869 δ h0) hδ)
  set reduction_of_canonical_height_hypotheses := (Finset.range (8 * d + 12)).filter
    fun j => x j 1 = 0 ∨ ∃ e ∈ E, f.algebraic_iterate_condition β j e with h_loc_9509
  clear_value reduction_of_canonical_height_hypotheses
  have h_le_4929 : reduction_of_canonical_height_hypotheses.card ≤ 2 * d + 2 := by
    have hsub : reduction_of_canonical_height_hypotheses ⊆ (Finset.range (8 * d + 12)).filter (fun j => x j 1 = 0) ∪
        E.biUnion fun e => (Finset.range (8 * d + 12)).filter fun j => f.algebraic_iterate_condition β j e := by
      intro j hj
      obtain ⟨h_loc_17545, h | ⟨e, he, h⟩⟩ := Finset.mem_filter.1 (h_loc_9509 ▸ hj)
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨h_loc_17545, h⟩)
      · exact Finset.mem_union_right _
          (Finset.mem_biUnion.2 ⟨e, he, Finset.mem_filter.2 ⟨h_loc_17545, h⟩⟩)
    have h1 : ((Finset.range (8 * d + 12)).filter fun j => x j 1 = 0).card ≤ 1 :=
      Finset.card_le_one.2 fun i hi j hj =>
        hinf i j (Finset.mem_filter.1 hi).2 (Finset.mem_filter.1 hj).2
    have h2 : (E.biUnion fun e =>
        (Finset.range (8 * d + 12)).filter fun j => f.algebraic_iterate_condition β j e).card ≤ E.card :=
      by
      refine Finset.card_biUnion_le.trans ?_
      have hle : ∀ e ∈ E,
          ((Finset.range (8 * d + 12)).filter fun j => f.algebraic_iterate_condition β j e).card ≤ 1 := by
        intro e _
        rw [Finset.card_le_one]
        intro i hi j hj
        exact f.root_index_unique β (Finset.mem_filter.1 hi).2 (Finset.mem_filter.1 hj).2
      calc _ ≤ ∑ _e ∈ E, 1 := Finset.sum_le_sum hle
        _ = E.card := by rw [Finset.sum_const, smul_eq_mul, mul_one]
    have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    omega
  obtain ⟨m, hm, h_loc_3813⟩ : ∃ m < 2 * d + 3, ∀ j, 4 * m ≤ j → j < 4 * m + 4 → j ∉ reduction_of_canonical_height_hypotheses := by
    by_contra! h
    choose j hj1 hj2 h_loc_6251 using h
    have hsub : Finset.range (2 * d + 3) ⊆ reduction_of_canonical_height_hypotheses.image (· / 4) := fun m hm' => by
      rw [Finset.mem_range] at hm'
      exact Finset.mem_image.2 ⟨j m hm', h_loc_6251 m hm', by have := hj1 m hm'; have := hj2 m hm'; omega⟩
    have := (Finset.card_le_card hsub).trans Finset.card_image_le
    rw [Finset.card_range] at this
    omega
  have h_loc_2816 : ∀ j, 4 * m ≤ j → j < 4 * m + 4 →
      x j 1 ≠ 0 ∧ ∀ e ∈ E, ¬ f.algebraic_iterate_condition β j e := fun j hj1 hj2 => by
    have h_loc_17545 : j ∈ Finset.range (8 * d + 12) := Finset.mem_range.2 (by omega)
    exact ⟨fun h => h_loc_3813 j hj1 hj2 (h_loc_9509 ▸ Finset.mem_filter.2 ⟨h_loc_17545, Or.inl h⟩),
      fun e he h => h_loc_3813 j hj1 hj2 (h_loc_9509 ▸ Finset.mem_filter.2 ⟨h_loc_17545, Or.inr ⟨e, he, h⟩⟩)⟩
  set i := 4 * m with hi
  obtain ⟨hx1, symmetric_shear_conjugation⟩ := h_loc_2816 i le_rfl (by omega)
  have g1 := (h_loc_2816 (i + 1) (by omega) (by omega)).2
  have g2 := (h_loc_2816 (i + 1 + 1) (by omega) (by omega)).2
  have lift_compatibility_of_intertwining := (h_loc_2816 (i + 1 + 1 + 1) (by omega) (by omega)).2
  obtain ⟨s₁, c₁, h₁⟩ := exists_square_parameter_configuration i symmetric_shear_conjugation g1 {x i 0 / x i 1} (by simpa using h_mem_822 i hx1)
  obtain ⟨s₂, c₂, h₂⟩ := exists_square_parameter_configuration (i + 1) g1 g2 s₁ h₁
  obtain ⟨s₃, c₃, h₃⟩ := exists_square_parameter_configuration (i + 1 + 1) g2 lift_compatibility_of_intertwining s₂ h₂
  rw [Finset.card_singleton] at c₁
  exact ⟨i + 1 + 1 + 1, by omega, s₃, by omega, h₃⟩

end NumberFieldPolynomials_4

end Corollaries_1
