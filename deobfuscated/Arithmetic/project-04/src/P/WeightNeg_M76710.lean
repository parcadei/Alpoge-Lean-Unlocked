import P.AuxiliaryPolynomialBoundsPow_M34782

open Ari_102 Ari_102.Fin_101 Ari_102.int_102 w_arith.PrimeSumEstimates.MonoidPolynomials
open Ari_102.Pri_101.prime_power_bound_condition (preserves_product_and_polynomial MonodromySubspaceConditions exists_field_extension_of_integral)
open Ari_102.Pri_101.PolynomialElimination_2 (Mat_100 RelationTerm Pol_101 weighted_span_value coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero)

noncomputable section
namespace w_arith.PrimeSumEstimates

section GradedCoefficientSystem
variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] {dep : ι → ℕ}
  (Z : PolynomialMonodromyData p dep) (h : ℕ)
variable [Fintype ι]

omit [DecidableEq ι] [Fintype ι] in
private theorem weight_neg {V : Type} [AddCommGroup V] (wt : RelationTerm dep → V) (a : Mat_100 dep) :
    Finsupp.weight (fun β => -wt β) a = -Finsupp.weight wt a := by
  simp [Finsupp.weight_apply, Finsupp.sum]

private theorem weighted_relation_sum_neg {V : Type} [AddCommGroup V] (wt : RelationTerm dep → V)
    (S : Finset (RelationTerm dep)) (t : RelationTerm dep → ℕ) :
    weighted_relation_sum (fun β => -wt β) S t = -weighted_relation_sum wt S t := by
  simp [weighted_relation_sum]

omit [Fact p.Prime] [Fintype ι] in
private theorem prime_family_weight_eq_lex (a : Mat_100 dep) (l : ι) :
    Finsupp.weight (prime_family_weight p) a l = weighted_span_value p (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {l}) a := by
  simp [Finsupp.weight_apply, Finsupp.sum, prime_family_weight, weighted_span_value, Finset.sum_apply]

omit [Fact p.Prime] in
private theorem prime_weight_sum_apply (t : RelationTerm dep → ℕ) (l : ι) :
    weighted_relation_sum (prime_family_weight p) ∅ t l = ∑ β ∈ exists_field_extension_of_integral dep {l}, relation_multiplicity_div_pow p t β := by
  simp only [weighted_relation_sum, Finset.compl_empty, Finset.sum_apply, Pi.smul_apply, prime_family_weight, exists_field_extension_of_integral,
    Finset.sum_filter, relation_multiplicity_div_pow, coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero]
  refine Finset.sum_congr rfl fun β _ => ?_
  split_ifs <;> simp [div_eq_mul_inv]

omit [Fintype ι] in
private theorem weight_eq_of_mem_support {β : RelationTerm dep} {s : Mat_100 dep} (hs : s ∈ (Z.r β).support) :
    Finsupp.weight (prime_family_weight p) s = prime_family_weight p β := by
  funext l
  rw [prime_family_weight_eq_lex]
  have hb := (Z.support_condition_1 β s hs).2
  simp only [weighted_span_value, Finsupp.weight_apply, Finsupp.sum, Pi.one_apply] at hb ⊢
  rw [prime_family_weight, div_eq_mul_one_div, ← hb, Finset.mul_sum]
  refine Finset.sum_congr rfl fun γ hγ => ?_
  rw [((Z.support_condition_1 β s hs).1 γ hγ).1, nsmul_eq_mul, nsmul_eq_mul]
  ring

omit [Fact p.Prime] [Fintype ι] in
private theorem prime_family_weight_nonneg_1 (β : RelationTerm dep) : 0 ≤ prime_family_weight p β := fun l =>
  div_nonneg (by unfold coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero; split_ifs <;> norm_num) (by positivity)

omit [Fact p.Prime] [Fintype ι] in
private theorem prime_family_weight_nonneg (a : Mat_100 dep) : 0 ≤ Finsupp.weight (prime_family_weight p) a :=
  Finset.sum_nonneg fun β _ => nsmul_nonneg (prime_family_weight_nonneg_1 β) _

omit [Fact p.Prime] in
private theorem weighted_relation_sum_nonneg (S : Finset (RelationTerm dep)) (t : RelationTerm dep → ℕ) :
    0 ≤ weighted_relation_sum (prime_family_weight p) S t :=
  Finset.sum_nonneg fun β _ => nsmul_nonneg (prime_family_weight_nonneg_1 β) _

omit [Fact p.Prime] [Fintype ι] in
private theorem singleton_weight_le_one_weight (a : Mat_100 dep) (l : ι) : weighted_span_value p (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {l}) a ≤ weighted_span_value p 1 a := by
  simp only [weighted_span_value, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul]
  refine Finset.sum_le_sum fun β _ => ?_
  gcongr
  unfold coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero; split_ifs <;> simp

private theorem singleton_weight_eq_sum (a : Mat_100 dep) (t : RelationTerm dep → ℕ)
    (eva_108 : (graded_matrix_coefficient Z h).coeff a * Z.G.π t ≠ 0) (l : ι) :
    weighted_span_value p (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {l}) a = ∑ β ∈ exists_field_extension_of_integral dep {l}, relation_multiplicity_div_pow p t β := by
  obtain ⟨t', ht'⟩ : ∃ t', Z.G.π t' * (graded_matrix_coefficient Z h).coeff a * Z.G.π t ≠ 0 := by
    by_contra szp_100
    exact eva_108 (mul_proj_eq_zero_of_blocks_zero Z.G fun t' => not_not.1 fun h' => szp_100 ⟨t', h'⟩)
  have h₁ := weighted_sum_zero Z h (prime_family_weight p)
    (fun β s hs => (weight_eq_of_mem_support Z hs).ge) a t t' ht'
  have h₂ := weighted_sum_zero Z h (fun β => -prime_family_weight p β)
    (fun β s hs => by rw [weight_neg, weight_eq_of_mem_support Z hs]) a t t' ht'
  rw [weighted_relation_sum_eq_zero, add_zero, add_zero] at h₁ h₂
  rw [weighted_relation_sum_neg, weight_neg, neg_le_neg_iff] at h₂
  rw [← prime_family_weight_eq_lex, ← prime_weight_sum_apply]
  exact congrFun (le_antisymm h₂ h₁) l

private theorem graded_coeff_mul_var (β : RelationTerm dep) (a : Mat_100 dep) (ha : weighted_span_value p 1 a ≤ h) :
    (graded_matrix_coefficient Z h).coeff a * Z.ϱ (MvPolynomial.X β) =
      if a β = 0 then 0 else (graded_matrix_coefficient Z h).coeff (a - Finsupp.single β 1) := by
  classical
  obtain ⟨l₁, l₂, hL⟩ := List.append_of_mem (mem_relation_term_list β)
  have hnd : (l₁ ++ β :: l₂).Nodup := hL ▸ auxiliary_polynomial_bounds_nodup
  have h_le_702 : (l₁ ++ β :: l₂).Pairwise fun a b => a.1.2 ≤ b.1.2 := hL ▸ relation_term_list_pairwise_ordered
  have h_loc_135 := (List.perm_middle.nodup_iff).1 hnd
  rw [List.nodup_cons, List.mem_append, not_or] at h_loc_135
  have hdisj := List.disjoint_of_nodup_append h_loc_135.2
  have hl₂ : l₂.Nodup := h_loc_135.2.sublist (List.sublist_append_right l₁ l₂)
  rw [List.pairwise_append, List.pairwise_cons] at h_le_702
  have h_le_3453 : ∀ j ∈ l₁, j.1.2 ≤ β.1.2 := fun j hj => h_le_702.2.2 j hj β (by simp)
  set T := relation_term_weight_3 p h β
  set F := relation_term_value_1 Z h
  have hcomm : Commute (is_term_list_prod Z F l₁) (endomorphism_algebra_map Z (Z.ϱ (MvPolynomial.X β))) :=
    commute_term_list_prod Z _ _ l₁ fun j hj =>
      relation_term_commutes Z h (fun e => h_loc_135.1.1 (e ▸ hj)) (h_le_3453 j hj)
  have h_loc_3471 : graded_matrix_coefficient Z h * endomorphism_algebra_map Z (Z.ϱ (MvPolynomial.X β)) =
      zero_padded_block_variable Z β * graded_matrix_coefficient Z h - is_term_list_prod Z F l₂ *
        ((zero_padded_block_variable Z β - endomorphism_algebra_map Z (lift_residue_coordinates_3 Z β)) ^ (T + 1) *
          (endomorphism_algebra_map Z (slice Z β T) * is_term_list_prod Z F l₁)) := by
    have height_bound_prod : graded_matrix_coefficient Z h = is_term_list_prod Z F l₂ * F β * is_term_list_prod Z F l₁ := by
      rw [graded_matrix_coefficient, hL, term_product_append]; rfl
    rw [height_bound_prod, mul_assoc, hcomm.eq, ← mul_assoc, mul_assoc (is_term_list_prod Z F l₂), slice_weight_identity,
      mul_sub, sub_mul, ← mul_assoc (is_term_list_prod Z F l₂) (zero_padded_block_variable Z β),
      ← (coordinate_polynomial_commutes Z β _).eq]
    simp only [mul_assoc]
    rfl
  have hE : (is_term_list_prod Z F l₂ * ((zero_padded_block_variable Z β - endomorphism_algebra_map Z (lift_residue_coordinates_3 Z β)) ^ (T + 1) *
      (endomorphism_algebra_map Z (slice Z β T) * is_term_list_prod Z F l₁))).coeff a = 0 := by
    refine eq_zero_of_all_blocks_zero Z.G fun t t' => not_not.1 fun eva_108 => ?_
    set S' := insert β l₁.toFinset
    have h_le_3981 : ∀ γ ∈ l₁.toFinset, γ.1.2 ≤ β.1.2 := fun γ hγ => h_le_3453 γ (by simpa using hγ)
    have hd := fun s hs => support_avoids_insert Z h_le_3981 (β := β) (s := s) hs
    have hA := (coordinate_satisfies_weight_condition Z (prime_family_weight p) β S').fg_adjoin_and_is_transcendence_basis
      (algebra_map_preserves_relation_action Z (prime_family_weight p) hd fun s hs => (weight_eq_of_mem_support Z hs).ge)
    have hG := relation_action_zero_weight (G := Z.G) (prime_family_weight_nonneg (p := p))
      (weighted_relation_sum_nonneg (p := p) S') (endomorphism_algebra_map Z (slice Z β T) * is_term_list_prod Z F l₁)
    have hL₂ := relation_terms_nodup_induction Z (prime_family_weight p) F
      (fun γ _ hγ hS => weighted_sum_insert_relation Z h _ (fun s hs => (weight_eq_of_mem_support Z hs).ge)
        hγ hS) l₂ S' hl₂
      (fun γ hγ hmem => by
        rcases Finset.mem_insert.1 hmem with rfl | hmem
        exacts [h_loc_135.1.2 hγ, hdisj (by simpa using hmem) hγ])
      h_le_702.2.1.2 (fun γ hγ b hb => by
        rcases Finset.mem_insert.1 hγ with rfl | hγ
        exacts [h_le_702.2.1.1 b hb, h_le_702.2.2 γ (by simpa using hγ) b (by simp [hb])])
    have key := (hL₂.mul ((hA.pow (T + 1)).mul hG)) a t t' eva_108
    have hU : S' ∪ l₂.toFinset = Finset.univ := by
      ext γ
      have := mem_relation_term_list γ
      rw [hL] at this
      simp only [List.mem_append, List.mem_cons] at this
      simp only [S', Finset.mem_union, Finset.mem_insert, List.mem_toFinset, Finset.mem_univ,
        iff_true]
      tauto
    rw [hU, weighted_relation_sum_eq_zero] at key
    simp only [zero_add, add_zero] at key
    have hl := key β.1.1
    rw [Pi.smul_apply, prime_family_weight_eq_lex, prime_family_weight] at hl
    have hk : (0 : ℝ) < (p : ℝ) ^ β.1.2 :=
      pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) _
    have com_102 : ((T + 1) • (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {β.1.1} β.1.1 / (p : ℝ) ^ β.1.2) : ℝ) =
        h + 1 / (p : ℝ) ^ β.1.2 := by
      simp only [T, relation_term_weight_3, coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero, Finset.mem_singleton, ite_true, nsmul_eq_mul]
      push_cast
      field_simp
    rw [com_102] at hl
    have := (singleton_weight_le_one_weight a β.1.1).trans ha
    have : (0 : ℝ) < 1 / (p : ℝ) ^ β.1.2 := by positivity
    linarith
  have hc := congrArg (fun F => AddMonoidAlgebra.coeff F a) h_loc_3471
  simp only [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, hE, sub_zero] at hc
  rw [endomorphism_map_eq_single_zero, AddMonoidAlgebra.coeff_mul_single_zero] at hc
  rw [hc, zero_padded_block_variable]
  split_ifs with h_loc_16313
  · exact AddMonoidAlgebra.coeff_single_mul_of_forall_add_ne _ _ fun d hd => by
      have := congrArg (fun f => f β) hd
      simp [h_loc_16313] at this
  · have hle : Finsupp.single β 1 ≤ a :=
      Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 h_loc_16313)
    rw [AddMonoidAlgebra.coeff_single_mul_eq_mul_coeff (a - Finsupp.single β 1), one_mul]
    intro m' _
    rw [eq_tsub_iff_add_eq_of_le hle, add_comm]

omit [Fintype ι] in
private theorem support_weight_ge_two {β : RelationTerm dep} {s : Mat_100 dep} (hs : s ∈ (Z.r β).support) :
    (1 : ℝ) + 1 ≤ Finsupp.weight (fun _ : RelationTerm dep => (1 : ℝ)) s := by
  have hp : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hk : (0 : ℝ) < (p : ℝ) ^ β.1.2 := pow_pos (by linarith) _
  have hle : weighted_span_value p 1 s ≤
      Finsupp.weight (fun _ : RelationTerm dep => (1 : ℝ)) s / (p : ℝ) ^ (β.1.2 + 1) := by
    simp only [weighted_span_value, Finsupp.weight_apply, Finsupp.sum, Finset.sum_div, Pi.one_apply,
      nsmul_eq_mul, mul_one]
    refine Finset.sum_le_sum fun γ hγ => ?_
    rw [mul_one_div]
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
      (pow_le_pow_right₀ (by linarith) (order_measure_strict_decrease Z hs hγ))
  rw [(Z.support_condition_1 β s hs).2, pow_succ, div_le_div_iff₀ hk (by positivity)] at hle
  nlinarith [mul_le_mul_of_nonneg_right hp hk.le]

private theorem weighted_relation_sum_one (t : RelationTerm dep → ℕ) :
    weighted_relation_sum (fun _ : RelationTerm dep => (1 : ℝ)) ∅ t = ∑ β, (t β : ℝ) := by
  simp [weighted_relation_sum]

private theorem graded_remainder_action :
    relation_action_condition Z.G (fun _ : RelationTerm dep => (1 : ℝ)) (weighted_relation_sum (fun _ => (1 : ℝ)) ∅)
      (weighted_relation_sum (fun _ => (1 : ℝ)) Finset.univ)
      (graded_matrix_coefficient Z h - is_term_list_prod Z (index_of_relation_term Z h) (auxiliary_polynomial_bounds_pow dep)) 1 := by
  have h₁ : ∀ β, ∀ s ∈ (Z.r β).support,
      (1 : ℝ) ≤ Finsupp.weight (fun _ : RelationTerm dep => (1 : ℝ)) s :=
    fun β s hs => le_trans (by norm_num) (support_weight_ge_two Z hs)
  have := relation_action_induction Z (fun _ => (1 : ℝ)) (relation_term_value_1 Z h) (index_of_relation_term Z h)
    (fun β _ hβ hS => weighted_sum_insert_relation Z h _ (h₁ β) hβ hS)
    (fun β _ hβ _ => relation_action_insert Z h _ β hβ)
    (fun β _ hβ hS => relation_action_insert_ordered Z h _ zero_le_one
      (fun s hs => support_weight_ge_two Z hs) hβ hS)
    (auxiliary_polynomial_bounds_pow dep) ∅ auxiliary_polynomial_bounds_nodup (by simp) relation_term_list_pairwise_ordered (by simp)
  rwa [Finset.empty_union, relation_term_list_to_finset] at this

omit [DecidableEq ι] in
private theorem relation_combination_eq_finsupp (u : RelationTerm dep → ℕ) :
    relation_term_combination (auxiliary_polynomial_bounds_pow dep) u = Finsupp.equivFunOnFinite.symm u := by
  classical
  rw [relation_term_combination, ← List.sum_toFinset _ auxiliary_polynomial_bounds_nodup, relation_term_list_to_finset,
    Finsupp.equivFunOnFinite_symm_eq_sum]

private theorem auxiliary_weight_difference {a u : RelationTerm dep → ℕ} (hu : ∀ β, u β ≤ relation_term_weight_3 p h β)
    (hau : ∑ β, a β ≤ ∑ β, u β) :
    (graded_matrix_coefficient Z h).coeff (Finsupp.equivFunOnFinite.symm a) * Z.G.π u =
      if a = u then relation_endomorphism Z (auxiliary_polynomial_bounds_pow dep) (fun β => relation_term_weight_3 p h β - u β) * Z.G.π u
      else 0 := by
  classical
  have hD : (graded_matrix_coefficient Z h - is_term_list_prod Z (index_of_relation_term Z h) (auxiliary_polynomial_bounds_pow dep)).coeff
      (Finsupp.equivFunOnFinite.symm a) * Z.G.π u = 0 := by
    refine mul_proj_eq_zero_of_blocks_zero Z.G fun t' => not_not.1 fun eva_108 => ?_
    have key := graded_remainder_action Z h _ u t' eva_108
    rw [weighted_relation_sum_eq_zero, add_zero, Finsupp.weight_eq_sum, weighted_relation_sum_one] at key
    simp only [Finsupp.coe_equivFunOnFinite_symm, nsmul_eq_mul, mul_one] at key
    have : (∑ β, (a β : ℝ)) ≤ ∑ β, (u β : ℝ) := by exact_mod_cast hau
    linarith
  rw [← add_sub_cancel (is_term_list_prod Z (index_of_relation_term Z h) (auxiliary_polynomial_bounds_pow dep)) (graded_matrix_coefficient Z h),
    AddMonoidAlgebra.coeff_add, Finsupp.add_apply, add_mul, hD, add_zero,
    ← AddMonoidAlgebra.coeff_mul_single_zero, ← endomorphism_map_eq_single_zero,
    relation_combination_commutes Z h u _ auxiliary_polynomial_bounds_nodup, ite_eq_left (fun β _ => hu β),
    endomorphism_map_eq_single_zero, AddMonoidAlgebra.single_mul_single, add_zero, AddMonoidAlgebra.coeff_single,
    Finsupp.single_apply, relation_combination_eq_finsupp]
  by_cases hua : a = u
  · subst hua; simp
  · rw [ite_eq_right (fun e => hua (Finsupp.equivFunOnFinite.symm.injective e).symm),
      ite_eq_right hua]

private theorem log_scale_ceiling_sq :
    Z.kernel h = Sub.transform_submodule_2 (relation_endomorphism Z (auxiliary_polynomial_bounds_pow dep) (relation_term_weight_3 p h)) ⊥ := by
  rw [relation_endomorphism_perm Z relation_terms_perm_univ]; rfl

private theorem graded_witt_action_kernel : Z.G.GradedWittAction (Z.kernel h) := by
  obtain ⟨δ, hδ⟩ := exists_compatible_scale Z (auxiliary_polynomial_bounds_pow dep) (relation_term_weight_3 p h)
  rw [log_scale_ceiling_sq]
  exact Z.G.graded_witt_action_of_intertwining (φ := fun i => i + δ) hδ

omit [DecidableEq ι] [Fintype ι] in
private theorem exponent_le_of_weight_le {t : RelationTerm dep → ℕ} (ht : ∀ β, relation_multiplicity_div_pow p t β ≤ h) (β : RelationTerm dep) :
    t β ≤ relation_term_weight_3 p h β := by
  have hk : (0 : ℝ) < (p : ℝ) ^ β.1.2 := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) _
  have := ht β
  rw [relation_multiplicity_div_pow, div_le_iff₀ hk] at this
  rw [relation_term_weight_3]
  exact_mod_cast (by linarith : (t β : ℝ) ≤ (p : ℝ) ^ β.1.2 * h)

private theorem finite_coefficient_sum_bound (F : Finset (RelationTerm dep → ℕ)) :
    (∀ t ∈ F, ∀ β, t β ≤ relation_term_weight_3 p h β) → ∀ S : Z.N.Sub Unit, S ≤ Z.G.fg_adjoin_and_is_transcendence_basis ↑F →
    (∀ t ∈ F, S.transform_submodule ((graded_matrix_coefficient Z h).coeff (Finsupp.equivFunOnFinite.symm t)) = ⊥) →
    eta_100 S ≤ ∑ t ∈ F, eta_100 (Z.kernel h ⊓ Z.G.fg_adjoin_and_is_transcendence_basis {t}) := by
  classical
  refine Finset.induction_on_min_value (fun t => ∑ β, t β) F ?_ ?_
  · intro _ S hS _
    rw [Finset.coe_empty, Z.G.generated_empty_eq_bot, le_bot_iff] at hS
    rw [hS, bottom_weight_eq_zero, Finset.sum_empty]
  intro a s ha stable_subspace_of_commuting_span ih height_bound_scaled_monomial S hS h_loc_5765
  set x := (graded_matrix_coefficient Z h).coeff (Finsupp.equivFunOnFinite.symm a)
  have h_mem_1598 : Z.G.thi_100 ↑(insert a s) = Z.G.π a + Z.G.thi_100 ↑s := by
    rw [Finset.coe_insert, Set.insert_eq, Z.G.frame_matrix_disjoint_union (by simpa using ha), Z.G.frame_matrix_singleton]
  have hxs : x * Z.G.thi_100 ↑s = 0 := by
    rw [frame_projection_eq_sum, Finset.mul_sum]
    refine Finset.sum_eq_zero fun u hu => ?_
    rw [auxiliary_weight_difference Z h (height_bound_scaled_monomial u (Finset.mem_insert_of_mem hu)) (stable_subspace_of_commuting_span u hu),
      ite_eq_right fun (e : a = u) => ha (e ▸ hu)]
  have hxa : x * Z.G.π a =
      relation_endomorphism Z (auxiliary_polynomial_bounds_pow dep) (fun β => relation_term_weight_3 p h β - a β) * Z.G.π a := by
    rw [auxiliary_weight_difference Z h (height_bound_scaled_monomial a (Finset.mem_insert_self a s)) le_rfl, ite_eq_left rfl]
  have hsplit : relation_endomorphism Z (auxiliary_polynomial_bounds_pow dep) (relation_term_weight_3 p h) = relation_endomorphism Z (auxiliary_polynomial_bounds_pow dep) a *
      relation_endomorphism Z (auxiliary_polynomial_bounds_pow dep) (fun β => relation_term_weight_3 p h β - a β) := by
    rw [← relation_endomorphism_add]
    congr 1
    funext β
    simp [Nat.add_sub_cancel' (height_bound_scaled_monomial a (Finset.mem_insert_self a s) β)]
  have pri_108 : relation_endomorphism Z (auxiliary_polynomial_bounds_pow dep) (relation_term_weight_3 p h) * Z.G.π a =
      relation_endomorphism Z (auxiliary_polynomial_bounds_pow dep) a * (x * Z.G.thi_100 ↑(insert a s)) := by
    rw [h_mem_1598, mul_add, hxs, add_zero, hxa, hsplit, mul_assoc]
  have hfix : ∀ y ∈ S.1, ∀ i, (Z.G.thi_100 ↑(insert a s)).1 (y i) = y i :=
    fun y hy => (mem_fg_adjoin_iff_frame_fixes_coordinates Z.G).1 (hS hy)
  have house_zero_2 : ∀ y ∈ S.1, ∀ i, x.1 (y i) = 0 := fun y hy i => by
    have hmem : (fun i => x.1 (y i)) ∈ (S.transform_submodule x).1 := ⟨y, hy, rfl⟩
    rw [h_loc_5765 a (Finset.mem_insert_self a s), mem_bot_iff_eq_zero] at hmem
    exact congrFun hmem i
  rw [Finset.sum_insert ha, submodule_measure_eq_image_add_kernel (Z.G.π a) S]
  refine add_le_add (subspace_measure_strict_mono.monotone (le_inf ?_ ?_))
    (ih (fun t ht => height_bound_scaled_monomial t (Finset.mem_insert_of_mem ht)) _ ?_ ?_)
  · rintro _ ⟨y, hy, rfl⟩
    rw [log_scale_ceiling_sq, Sub.mem_transform_iff, mem_bot_iff_eq_zero]
    funext i
    change (relation_endomorphism Z (auxiliary_polynomial_bounds_pow dep) (relation_term_weight_3 p h)).1 ((Z.G.π a).1 (y i)) = 0
    rw [← endomorphism_mul_apply_1, pri_108, endomorphism_mul_apply_1, endomorphism_mul_apply_1, hfix y hy i, house_zero_2 y hy i, map_zero]
  · rw [MonodromySubspaceConditions.fg_adjoin_and_is_transcendence_basis, Z.G.frame_matrix_singleton]
    exact (Sub.transform_submodule_galois_connection _).monotone_l le_top
  · rintro y ⟨hyS, hyk⟩
    rw [mem_fg_adjoin_iff_frame_fixes_coordinates]
    intro i
    have h₁ := hfix y hyS i
    have h₂ : (Z.G.π a).1 (y i) = 0 := congrFun (mem_bot_iff_eq_zero.1 (Sub.mem_transform_iff.1 hyk)) i
    rw [h_mem_1598] at h₁
    change (Z.G.π a).1 (y i) + (Z.G.thi_100 ↑s).1 (y i) = y i at h₁
    rwa [h₂, zero_add] at h₁
  · intro t ht
    exact le_bot_iff.1 (((Sub.transform_submodule_galois_connection _).monotone_l inf_le_left).trans
      (h_loc_5765 t (Finset.mem_insert_of_mem ht)).le)

private theorem coefficient_family_bound (H : Set (RelationTerm dep → ℕ)) (S : Z.N.Sub Unit)
    (hH : ∀ t ∈ H, ∀ β, relation_multiplicity_div_pow p t β ≤ h) (hS : S ≤ Z.G.fg_adjoin_and_is_transcendence_basis H)
    (h_loc_5765 : ∀ t ∈ H, S.transform_submodule ((graded_matrix_coefficient Z h).coeff (Finsupp.equivFunOnFinite.symm t)) = ⊥) :
    eta_100 S ≤ eta_100 (Z.G.fg_adjoin_and_is_transcendence_basis H ⊓ Z.kernel h) := by
  classical
  set F := (Fintype.piFinset fun β => Finset.range (relation_term_weight_3 p h β + 1)).filter (· ∈ H)
  have hF : (↑F : Set (RelationTerm dep → ℕ)) = H := by
    ext t
    simp only [F, Finset.coe_filter, Fintype.mem_piFinset, Finset.mem_range, Set.mem_ofPred_eq]
    exact ⟨fun h' => h'.2, fun ht => ⟨fun β => Nat.lt_succ_of_le (exponent_le_of_weight_le h (hH t ht) β), ht⟩⟩
  have height_bound_scaled_monomial : ∀ t ∈ F, ∀ β, t β ≤ relation_term_weight_3 p h β := fun t ht β =>
    Nat.lt_succ_iff.1 (Finset.mem_range.1 (Fintype.mem_piFinset.1 (Finset.mem_filter.1 ht).1 β))
  rw [← hF] at hS h_loc_5765 ⊢
  have hU : (⋃ t ∈ F, ({t} : Set (RelationTerm dep → ℕ))) = ↑F := by ext; simp
  calc eta_100 S ≤ ∑ t ∈ F, eta_100 (Z.kernel h ⊓ Z.G.fg_adjoin_and_is_transcendence_basis {t}) := finite_coefficient_sum_bound Z h F height_bound_scaled_monomial S hS h_loc_5765
    _ = eta_100 (Z.kernel h ⊓ Z.G.fg_adjoin_and_is_transcendence_basis ↑F) := by
      rw [← hU, (graded_witt_action_kernel Z h).intersection_multiplier_eq_sum F (fun t => {t})
        (fun a _ b _ hab => Set.disjoint_singleton.2 hab)]
    _ = eta_100 (Z.G.fg_adjoin_and_is_transcendence_basis ↑F ⊓ Z.kernel h) := by rw [inf_comm]
end GradedCoefficientSystem

theorem prime_residue_bound_11 : polynomial_measure_comparison := fun _ _ _ _ _ _ Z h =>
  ⟨{ π := (graded_matrix_coefficient Z h).coeff
     degree := singleton_weight_eq_sum Z h
     linear := graded_coeff_mul_var Z h
     short := coefficient_family_bound Z h }⟩

end w_arith.PrimeSumEstimates
