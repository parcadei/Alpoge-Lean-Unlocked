import P.LieWordBoundOfInjectiveSumElim_M54676
import P.ValuationEqExpNegOrder_M32220

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2

open scoped NNReal Classical

section Dense
variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω}

theorem AbsoluteValueExtensionPoint.exists_continuous_integral_sandwich (hB : TrivialPolynomialReduction L t) (b : AbsoluteValueExtensionPoint L t) {s s' : ℝ≥0} (h : s < s') :
    ∃ c : Ω, c ≠ 0 ∧ s < b.1 c ∧ b.1 c < s' := by
  obtain ⟨c0, hc0, hlt⟩ := b.exists_prime_lt_one_of_log_sum
  have hr0 : b.1 c0 ≠ 0 := (Valuation.ne_zero_iff _).mpr hc0
  have hlr : 0 < eta_100 (b.1 c0) := (ratio_multiplier_pos_iff hr0).mpr hlt
  have hs' : 0 < s' := lt_of_le_of_lt zero_le h
  have hs1 : 0 < max s (s' / 2) := lt_of_lt_of_le (half_pos hs') (le_max_right _ _)
  have h_ne_zero_630 : max s (s' / 2) < s' := max_lt h (half_lt_self hs')
  have hlg : eta_100 s' < eta_100 (max s (s' / 2)) :=
    not_le.mp fun hh => absurd ((multiplier_le_iff hs1.ne' hs'.ne').mp hh) (not_le.mpr h_ne_zero_630)
  obtain ⟨q, tangent_size_one_of_height_axioms, rat_norm_inv_two_le_one⟩ := exists_rat_btwn (div_lt_div_of_pos_right hlg hlr)
  rw [div_lt_iff₀ hlr] at tangent_size_one_of_height_axioms
  rw [lt_div_iff₀ hlr] at rat_norm_inv_two_le_one
  obtain ⟨ξ, hξ⟩ := hB.local_implicit_function_estimate (c0 ^ q.num) q.den_pos
  have h_ne_zero_246 : ξ ≠ 0 := by
    rintro rfl
    rw [zero_pow q.den_pos.ne'] at hξ
    exact zpow_ne_zero _ hc0 hξ.symm
  have height_cons_one_le_sum : b.1 ξ ≠ 0 := (Valuation.ne_zero_iff _).mpr h_ne_zero_246
  have key : eta_100 (b.1 ξ) = q * eta_100 (b.1 c0) := by
    have e := congrArg (fun y => eta_100 (b.1 y)) hξ
    simp only [map_pow, map_zpow₀, matrix_bounds_of_pow, multiplier_pow] at e
    have hd : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
    rw [Rat.cast_def, div_mul_eq_mul_div, eq_div_iff hd.ne']
    linarith
  refine ⟨ξ, h_ne_zero_246, ?_, ?_⟩
  · refine lt_of_le_of_lt (le_max_left s (s' / 2)) ?_
    by_contra hh
    push_neg at hh
    have := (multiplier_le_iff hs1.ne' height_cons_one_le_sum).mpr hh
    linarith
  · by_contra hh
    push_neg at hh
    have := (multiplier_le_iff height_cons_one_le_sum hs'.ne').mpr hh
    linarith

end Dense

theorem exists_involution_transversal {α : Type} (f : α → α) (s : Finset α) (hs : ∀ a ∈ s, f a ∈ s) (hf : ∀ a ∈ s, f (f a) = a)
    (eva_108 : ∀ a ∈ s, f a ≠ a) (p : α → Prop) (hp : ∀ a ∈ s, p a ∨ p (f a)) :
    ∃ t ⊆ s, (∀ a ∈ s, a ∈ t ↔ f a ∉ t) ∧ (∀ a ∈ t, p a) ∧ 2 * t.card = s.card := by
  letI : LinearOrder α := IsWellOrder.linearOrder WellOrderingRel
  have key : ∀ a ∈ s, a ∈ s.filter (fun a => p a ∧ (p (f a) → a < f a)) ↔
      f a ∉ s.filter (fun a => p a ∧ (p (f a) → a < f a)) := by
    intro a ha
    have period_pairing_add_left_1 := hs a ha
    have h1 : a ≠ f a := (eva_108 a ha).symm
    have exi_200 := lt_trichotomy a (f a)
    have iterate_diff_tendsto_in_measure : a < f a → ¬ f a < a := fun h2 => lt_asymm h2
    have hpa := hp a ha
    simp only [Finset.mem_filter, hf a ha, ha, period_pairing_add_left_1, true_and]
    tauto
  refine ⟨s.filter (fun a => p a ∧ (p (f a) → a < f a)), Finset.filter_subset _ _, key,
    fun a ha => (Finset.mem_filter.mp ha).2.1, ?_⟩
  set t := s.filter (fun a => p a ∧ (p (f a) → a < f a)) with ht
  have polynomial_criterion_of_level_bounds : t ⊆ s := Finset.filter_subset _ _
  have module_condition_of_valuation_and_aut : s \ t = t.image f := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_image]
    constructor
    · rintro ⟨hx, hxt⟩
      refine ⟨f x, ?_, hf x hx⟩
      by_contra h
      exact hxt ((key x hx).mpr h)
    · rintro ⟨a, hat, rfl⟩
      exact ⟨hs a (polynomial_criterion_of_level_bounds hat), (key a (polynomial_criterion_of_level_bounds hat)).mp hat⟩
  have hinj : Set.InjOn f t := fun a ha a' ha' h => by
    rw [← hf a (polynomial_criterion_of_level_bounds ha), ← hf a' (polynomial_criterion_of_level_bounds ha'), h]
  have hc := Finset.card_sdiff_add_card_eq_card polynomial_criterion_of_level_bounds
  rw [module_condition_of_valuation_and_aut, Finset.card_image_of_injOn hinj] at hc
  omega

namespace IntegralValuationPresentation
variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] {b : Valuation Ω ℝ≥0} {w : Valuation F ℝ≥0} {z : F}

theorem valuation_eq_one_of_presentation (h : IntegralValuationPresentation b w z) : w z = 1 := by
  have := (h 0).2
  simp only [map_zero, sub_zero] at this
  rw [this]
  exact max_eq_left zero_le

theorem weight_algebra_map_1 (h : IntegralValuationPresentation b w z) (c : Ω) : w (algebraMap Ω F c) = b c := (h c).1

theorem valuation_smul_1 (h : IntegralValuationPresentation b w z) (c : Ω) (f : F) : w (c • f) = b c * w f := by
  rw [Algebra.smul_def, map_mul, h.weight_algebra_map_1]

theorem local_factor_congruence (h : IntegralValuationPresentation b w z) : z ≠ 0 := by
  intro hz
  have := h.valuation_eq_one_of_presentation
  rw [hz, map_zero] at this
  exact zero_ne_one this

theorem exi_104 (h : IntegralValuationPresentation b w z) : IntegralValuationPresentation b w z⁻¹ := by
  intro c
  refine ⟨(h c).1, ?_⟩
  have hz := h.local_factor_congruence
  by_cases hc : c = 0
  · subst hc
    simp only [map_zero, sub_zero, map_inv₀, h.valuation_eq_one_of_presentation, inv_one]
    exact (max_eq_left zero_le).symm
  · have hc' : algebraMap Ω F c ≠ 0 := (map_ne_zero _).mpr hc
    have hbc : b c ≠ 0 := (Valuation.ne_zero_iff _).mpr hc
    have e : z⁻¹ - algebraMap Ω F c = -(algebraMap Ω F c) * (z - algebraMap Ω F c⁻¹) * z⁻¹ := by
      rw [map_inv₀]
      field_simp
      ring
    rw [e, map_mul, map_mul, Valuation.map_neg, map_inv₀ w z, h.valuation_eq_one_of_presentation, inv_one, mul_one, (h c).1, (h c⁻¹).2,
      mul_max_of_nonneg _ _ zero_le, mul_one, map_inv₀, mul_inv_cancel₀ hbc, max_comm]

theorem map_smul_of_threshold_family (h : IntegralValuationPresentation b w z) {e : Ω} (he : b e = 1) : IntegralValuationPresentation b w (e • z) := by
  have he0 : e ≠ 0 := by
    rintro rfl
    rw [map_zero] at he
    exact zero_ne_one he
  intro c
  refine ⟨(h c).1, ?_⟩
  have hm : e * (c / e) = c := by field_simp
  have eq : e • z - algebraMap Ω F c = e • (z - algebraMap Ω F (c / e)) := by
    rw [smul_sub, Algebra.smul_def e (algebraMap Ω F (c / e)), ← map_mul, hm]
  rw [eq, h.valuation_smul_1, he, one_mul, (h _).2, map_div₀, he, div_one]

theorem limit_model_of_dist_div_tendsto_zero (h : IntegralValuationPresentation b w z) {z' : F} (hz : w (z' - z) < 1) : IntegralValuationPresentation b w z' := by
  intro c
  refine ⟨(h c).1, ?_⟩
  have e : z' - algebraMap Ω F c = (z - algebraMap Ω F c) + (z' - z) := by ring
  rw [e, Valuation.map_add_eq_of_lt_left, (h c).2]
  rw [(h c).2]
  exact lt_of_lt_of_le hz (le_max_left _ _)

theorem valuation_sub_eq_max {x : F} {c : Ω} (hc : c ≠ 0) (h : IntegralValuationPresentation b w (x / algebraMap Ω F c)) (ξ : Ω) :
    w (x - algebraMap Ω F ξ) = max (b c) (b ξ) := by
  have hc' : algebraMap Ω F c ≠ 0 := (map_ne_zero _).mpr hc
  have hbc : b c ≠ 0 := (Valuation.ne_zero_iff _).mpr hc
  have e : x - algebraMap Ω F ξ =
      algebraMap Ω F c * (x / algebraMap Ω F c - algebraMap Ω F (ξ / c)) := by
    rw [map_div₀]
    field_simp
  rw [e, map_mul, (h c).1, (h _).2, mul_max_of_nonneg _ _ zero_le, mul_one, map_div₀]
  congr 1
  field_simp

end IntegralValuationPresentation

namespace FiniteFieldFamily
variable {L : Type} [Field L] (S : FiniteFieldFamily L)

theorem value_sum_eq_sup_of_inj_on : ∑ i, S.val i = S.filtration_data_of_injective_cast.card := by
  unfold FiniteFieldFamily.val
  exact (Finset.card_eq_sum_card_fiberwise fun β _ => Finset.mem_univ β.1).symm

theorem sum_marked_fiber_reindex {N : Type} [AddCommMonoid N] (g : S.monodromy_comparison_condition → N) :
    ∑ β ∈ S.filtration_data_of_injective_cast, g (S.adj_100 β) = ∑ β ∈ S.filtration_data_of_injective_cast, g β :=
  Finset.sum_nbij' S.adj_100 S.adj_100 (fun _ h => S.adjoint_mem_iff.mpr h) (fun _ h => S.adjoint_mem_iff.mpr h)
    (fun β _ => S.pointwise_refl_eq_1 β) (fun β _ => S.pointwise_refl_eq_1 β) (fun _ _ => rfl)

theorem sum_degrees_eq_sum_sigma (E : ∀ i, CartierDivisor L (S.K i)) (T : Finset S.monodromy_comparison_condition)
    (hT : ∀ i P, E i P ≠ 0 → (⟨i, P⟩ : S.monodromy_comparison_condition) ∈ T) :
    ∑ i, (E i).finrank_adjoin_le_card_of_galois_labels = ∑ β ∈ T, E β.1 β.2 := by
  have h1 : ∀ i, (E i).finrank_adjoin_le_card_of_galois_labels = ∑ P ∈ T.preimage (Sigma.mk i) sigma_mk_injective.injOn, E i P := by
    intro i
    unfold CartierDivisor.finrank_adjoin_le_card_of_galois_labels
    refine Finsupp.sum_of_support_subset _ ?_ _ fun _ _ => rfl
    intro P hP
    rw [Finset.mem_preimage]
    exact hT i P (Finsupp.mem_support_iff.mp hP)
  have hT' : T = Finset.univ.sigma fun i => T.preimage (Sigma.mk i) sigma_mk_injective.injOn := by
    ext ⟨i, P⟩
    simp
  rw [hT', Finset.sum_sigma]
  exact Finset.sum_congr rfl fun i _ => h1 i

end FiniteFieldFamily

namespace AnalyticLocalSection
variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]
variable {S : FiniteFieldFamily L} (M : AnalyticLocalSection Ω F S)

def exi_113 (β : S.monodromy_comparison_condition) (D : CartierDivisor Ω F) : ℤ := D.sum fun x k => if M.sp x = β then k else 0

theorem specialized_divisor_zero_off_support {β : S.monodromy_comparison_condition} {D : CartierDivisor Ω F} (h : ∀ x ∈ D.support, M.sp x ≠ β) : M.exi_113 β D = 0 :=
  Finset.sum_eq_zero fun x hx => if_neg (h x hx)

theorem degree_eq_sum_fibers (D : CartierDivisor Ω F) (T : Finset S.monodromy_comparison_condition) (hT : ∀ x ∈ D.support, M.sp x ∈ T) :
    D.finrank_adjoin_le_card_of_galois_labels = ∑ β ∈ T, M.exi_113 β D := by
  unfold exi_113 CartierDivisor.finrank_adjoin_le_card_of_galois_labels Finsupp.sum
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Finset.sum_ite_eq, if_pos (hT x hx)]

theorem divisor_fiber_sum_decomposition (D : CartierDivisor Ω F) (β : S.monodromy_comparison_condition) :
    ∑ᶠ (x) (_ : M.Over x β), D x = M.exi_113 β D + if β ∈ S.filtration_data_of_injective_cast then M.exi_113 (S.adj_100 β) D else 0 := by
  have e : (fun x => ∑ᶠ (_ : M.Over x β), D x) = fun x => if M.Over x β then D x else 0 :=
    funext fun x => finsum_eq_if
  have hsub : (Function.support fun x => if M.Over x β then D x else 0) ⊆ ↑D.support := by
    intro x hx
    rw [Function.mem_support] at hx
    split_ifs at hx with h
    · exact Finsupp.mem_support_iff.mpr hx
    · exact absurd rfl hx
  rw [e, finsum_eq_sum_of_support_subset _ hsub]
  unfold exi_113 Finsupp.sum
  split_ifs with hn
  · rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    have eva_108 : S.adj_100 β ≠ β := S.mem_moved_set_iff_1.mp hn
    unfold Over
    by_cases h1 : M.sp x = β
    · simp [h1, Ne.symm eva_108]
    · by_cases h2 : M.sp x = S.adj_100 β <;> simp [h1, h2, eva_108]
  · have ho : S.adj_100 β = β := S.not_mem_iff_fixed.mp hn
    rw [add_zero]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases h1 : M.sp x = β <;> simp [Over, h1, ho]

theorem push_eq_fiber_sum (E : CartierDivisor Ω F) (i : S.ι) (P : Place_1 L (S.K i)) : M.push E i P = M.exi_113 ⟨i, P⟩ E := by
  have hfin : (Function.support fun P : Place_1 L (S.K i) =>
      E.sum fun x k => if M.sp x = ⟨i, P⟩ then k else 0).Finite := by
    apply Set.Finite.subset (Set.Finite.preimage sigma_mk_injective.injOn (E.support.image M.sp).finite_toSet)
    intro P hP
    rw [Function.mem_support] at hP
    obtain ⟨x, hx, hxe⟩ : ∃ x ∈ E.support, M.sp x = ⟨i, P⟩ := by
      by_contra hno
      push_neg at hno
      exact hP (Finset.sum_eq_zero fun x hx => if_neg (hno x hx))
    simp only [Set.mem_preimage, Finset.coe_image, Set.mem_image, Finset.mem_coe]
    exact ⟨x, hx, hxe⟩
  unfold push
  rw [CartierDivisor.divisor_of_function_apply _ hfin P]
  rfl

theorem eventual_estimate_of_galois_measure (i : S.ι) : M.push 0 i = 0 := by
  ext P
  rw [M.push_eq_fiber_sum]
  simp [exi_113]

theorem sum_push_degree (E : CartierDivisor Ω F) : ∑ i, (M.push E i).finrank_adjoin_le_card_of_galois_labels = E.finrank_adjoin_le_card_of_galois_labels := by
  rw [S.sum_degrees_eq_sum_sigma (M.push E) (E.support.image M.sp) ?_,
    M.degree_eq_sum_fibers E _ fun x hx => Finset.mem_image_of_mem _ hx]
  · exact Finset.sum_congr rfl fun β _ => M.push_eq_fiber_sum E β.1 β.2
  · intro i P hP
    rw [M.push_eq_fiber_sum] at hP
    by_contra hno
    exact hP (M.specialized_divisor_zero_off_support fun x hx h => hno (h ▸ Finset.mem_image_of_mem _ hx))

variable [IsCurveFunctionField Ω F]

theorem local_order_one (hC : Bou_101) (β : S.monodromy_comparison_condition) : M.lie_102 β 1 = 0 := by
  have := M.constant_valuation_exponent_zero hC β (one_ne_zero (α := Ω))
  rwa [map_one] at this

theorem local_order_prod (hC : Bou_101) (β : S.monodromy_comparison_condition) {ι : Type} (s : Finset ι) (g : ι → F)
    (hg : ∀ i ∈ s, g i ≠ 0) : M.lie_102 β (∏ i ∈ s, g i) = ∑ i ∈ s, M.lie_102 β (g i) := by
  induction s using Finset.induction_on with
  | empty => simpa using M.local_order_one hC β
  | insert j s hj ih =>
    have hg' : ∀ i ∈ s, g i ≠ 0 := fun i hi => hg i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert hj, Finset.sum_insert hj, M.fractional_count_mul hC β (hg j (Finset.mem_insert_self _ _))
      (Finset.prod_ne_zero_iff.mpr hg'), ih hg']

theorem divisor_of_prod_eq_sum (hC : Bou_101) (β : S.monodromy_comparison_condition) {α N : Type} [Zero N] (f : α →₀ N) (g : α → N → F)
    (hg : ∀ a ∈ f.support, g a (f a) ≠ 0) : M.lie_102 β (f.prod g) = f.sum fun a m => M.lie_102 β (g a m) :=
  M.local_order_prod hC β _ _ hg

end AnalyticLocalSection

theorem x_loc_7.valuation_eq_one_of_sub_one_lt_one_3 {K : Type} [Field K] (v : Valuation K ℝ≥0) {a : K} (h : v (a - 1) < 1) :
    v a = 1 := by
  have e : a = 1 + (a - 1) := by ring
  rw [e, Valuation.map_add_eq_of_lt_left v (by rwa [map_one]), map_one]

theorem x_loc_7.valuation_inv_sub_one_lt_one {K : Type} [Field K] (v : Valuation K ℝ≥0) {a : K} (h : v (a - 1) < 1) :
    v (a⁻¹ - 1) < 1 := by
  have h1 := x_loc_7.valuation_eq_one_of_sub_one_lt_one_3 v h
  have ha : a ≠ 0 := by
    rintro rfl
    rw [map_zero] at h1
    exact zero_ne_one h1
  have e : a⁻¹ - 1 = -(a - 1) * a⁻¹ := by
    field_simp
    ring
  rw [e, map_mul, Valuation.map_neg, map_inv₀, h1, inv_one, mul_one]
  exact h

theorem x_loc_7.valuation_mul_sub_one_lt_one_2 {K : Type} [Field K] (v : Valuation K ℝ≥0) {a a' : K} (h : v (a - 1) < 1)
    (h' : v (a' - 1) < 1) : v (a * a' - 1) < 1 := by
  have e : a * a' - 1 = (a - 1) * a' + (a' - 1) := by ring
  rw [e]
  refine Valuation.map_add_lt v ?_ h'
  rw [map_mul, x_loc_7.valuation_eq_one_of_sub_one_lt_one_3 v h', mul_one]
  exact h

section h_arg_5498
variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F] (P : Place_1 k F)

theorem Place_1.order_eq_zero_of_congr_one (hC : Bou_101) {a : F} (h : P.finrank_le_sum_local_contributions 1 (a - 1)) : P.valuation_pow_degree_le_of_total_degree_le a = 0 := by
  by_cases harnack_imaginary_part : a - 1 = 0
  · rw [sub_eq_zero.mp harnack_imaginary_part]
    exact P.neighborhood_condition_prod hC.intermediate_field_polynomial_condition_holds_6
  · have h1 : 1 ≤ P.valuation_pow_degree_le_of_total_degree_le (a - 1) := (P.filtration_iff_le_valuation harnack_imaginary_part).mp h
    have e : a = 1 + (a - 1) := by ring
    rw [e, P.order_add_of_order_lt_1 hC one_ne_zero (by rw [P.neighborhood_condition_prod hC.intermediate_field_polynomial_condition_holds_6]; omega), P.neighborhood_condition_prod hC.intermediate_field_polynomial_condition_holds_6]

theorem Place_1.ne_zero_of_congruent_one (hC : Bou_101) {a : F} (h : P.finrank_le_sum_local_contributions 1 (a - 1)) : a ≠ 0 := by
  rintro rfl
  rcases h with h | h
  · simp at h
  · rw [zero_sub, P.valuation_neg hC.intermediate_field_polynomial_condition_holds_6, P.neighborhood_condition_prod hC.intermediate_field_polynomial_condition_holds_6] at h
    omega

theorem Place_1.inv_sub_one_mem_of_sub_one_mem (hC : Bou_101) {a : F} (h : P.finrank_le_sum_local_contributions 1 (a - 1)) : P.finrank_le_sum_local_contributions 1 (a⁻¹ - 1) := by
  have h0 := P.order_eq_zero_of_congr_one hC h
  have ha := P.ne_zero_of_congruent_one hC h
  have e : a⁻¹ - 1 = -(a - 1) * a⁻¹ := by
    field_simp
    ring
  rw [e]
  simpa using P.place_bound_const_mul hC.intermediate_field_polynomial_condition_holds_6 (P.local_bound_neg hC.intermediate_field_polynomial_condition_holds_6 h) (P.inverse_local_contribution hC ha h0)

theorem Place_1.mul_congruent_one (hC : Bou_101) {a a' : F} (h : P.finrank_le_sum_local_contributions 1 (a - 1)) (h' : P.finrank_le_sum_local_contributions 1 (a' - 1)) :
    P.finrank_le_sum_local_contributions 1 (a * a' - 1) := by
  have h0 : P.finrank_le_sum_local_contributions 0 a' := Or.inr (P.order_eq_zero_of_congr_one hC h').symm.le
  have e : a * a' - 1 = (a - 1) * a' + (a' - 1) := by ring
  rw [e]
  exact hC.to_add_valuation_1 k F P 1 _ _ (by simpa using P.place_bound_const_mul hC.intermediate_field_polynomial_condition_holds_6 h h0) h'

end h_arg_5498

namespace AnalyticLocalSection
variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [IsCurveFunctionField Ω F]
variable {S : FiniteFieldFamily L} {M : AnalyticLocalSection Ω F S} {b : Valuation Ω ℝ≥0} {β : S.monodromy_comparison_condition} {u u' : F}

theorem One.local_factor_congruence (h : M.One b β u) : u ≠ 0 := by
  intro hu
  have := (h.2 β (Set.mem_insert _ _)).1
  rw [hu, map_zero] at this
  exact zero_ne_one this

theorem One.valuation_eq_one_of_one (h : M.One b β u) : M.v (S.adj_100 β).1 u = 1 :=
  (h.2 (S.adj_100 β) (Set.mem_insert_of_mem _ rfl)).1

theorem One.local_section_valuation_estimate (h : M.One b β u) : u ∈ M.Pol_101 β :=
  ⟨fun x hx => Or.inr (h.1 x hx).1.symm.le, (h.2 β (Set.mem_insert _ _)).1.le, h.valuation_eq_one_of_one.le⟩

theorem One.inv_mem_atlas_of_one (hC : Bou_101) (h : M.One b β u) : u⁻¹ ∈ M.Pol_101 β := by
  have hu := h.local_factor_congruence
  refine ⟨fun x hx => Or.inr ?_, ?_, ?_⟩
  · rw [x.valuation_exponent_inv_3 hC.intermediate_field_polynomial_condition_holds_6 hu, (h.1 x hx).1, neg_zero]
  · rw [map_inv₀, (h.2 β (Set.mem_insert _ _)).1, inv_one]
  · rw [map_inv₀, h.valuation_eq_one_of_one, inv_one]

theorem one_satisfies_local_condition (hC : Bou_101) (hV : CompatibleValuationReductions b M.toResidueValuationFamily) (β : S.monodromy_comparison_condition) : M.One b β 1 := by
  refine ⟨fun x _ => ⟨x.neighborhood_condition_prod hC.intermediate_field_polynomial_condition_holds_6, ?_⟩, fun β' _ => ⟨map_one _, ?_⟩⟩
  · rw [x.val_100 hC, sub_self, map_zero]
    exact zero_lt_one
  · rw [hV.pow_succ_le_sup, sub_self]
    exact Or.inl rfl

theorem One.exi_104 (hC : Bou_101) (hV : CompatibleValuationReductions b M.toResidueValuationFamily) (h : M.One b β u) : M.One b β u⁻¹ := by
  have hu := h.local_factor_congruence
  refine ⟨fun x hx => ?_, fun β' hβ' => ?_⟩
  · obtain ⟨h0, h1⟩ := h.1 x hx
    refine ⟨by rw [x.valuation_exponent_inv_3 hC.intermediate_field_polynomial_condition_holds_6 hu, h0, neg_zero], ?_⟩
    rw [x.map_inv_of_mem hC hu h0]
    exact x_loc_7.valuation_inv_sub_one_lt_one b h1
  · obtain ⟨h0, h1⟩ := h.2 β' hβ'
    refine ⟨by rw [map_inv₀, h0, inv_one], ?_⟩
    rw [hV.red_inv_of_valuation_one h0]
    exact β'.2.inv_sub_one_mem_of_sub_one_mem hC h1

theorem One.mul (hC : Bou_101) (hV : CompatibleValuationReductions b M.toResidueValuationFamily) (h : M.One b β u) (h' : M.One b β u') :
    M.One b β (u * u') := by
  have hu := h.local_factor_congruence
  have hu' := h'.local_factor_congruence
  refine ⟨fun x hx => ?_, fun β' hβ' => ?_⟩
  · obtain ⟨h0, h1⟩ := h.1 x hx
    obtain ⟨h_loc_23187, h_loc_21736⟩ := h'.1 x hx
    refine ⟨by rw [hC.intermediate_field_polynomial_condition_holds_6 Ω F x u u' hu hu', h0, h_loc_23187, add_zero], ?_⟩
    rw [x.residue_congr_mul hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hC.field_algebra_condition hC.field_extension_condition_31 (Or.inr h0.symm.le) (Or.inr h_loc_23187.symm.le)]
    exact x_loc_7.valuation_mul_sub_one_lt_one_2 b h1 h_loc_21736
  · obtain ⟨h0, h1⟩ := h.2 β' hβ'
    obtain ⟨h_loc_23187, h_loc_21736⟩ := h'.2 β' hβ'
    refine ⟨by rw [map_mul, h0, h_loc_23187, mul_one], ?_⟩
    rw [hV.reduce_prime_pow_mul β'.1 u u' h0.le h_loc_23187.le]
    exact β'.2.mul_congruent_one hC h1 h_loc_21736

theorem one_adjoint_iff : M.One b (S.adj_100 β) u ↔ M.One b β u := by
  unfold One
  simp only [M.over_transform_iff, S.pointwise_refl_eq_1]
  constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨h1, fun β' hβ' => h2 β' ?_⟩ <;>
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hβ' ⊢ <;> tauto

theorem One.valuation_eq_one_of_atlas_bounds (hC : Bou_101) (h : M.One b β u) (w : Valuation F ℝ≥0)
    (hw : ∀ a ∈ M.Pol_101 β, w a ≤ 1) : w u = 1 := by
  have h1 := hw u h.local_section_valuation_estimate
  have h2 := hw _ (h.inv_mem_atlas_of_one hC)
  refine le_antisymm h1 ?_
  calc (1 : ℝ≥0) = w (u * u⁻¹) := by rw [mul_inv_cancel₀ h.local_factor_congruence, map_one]
    _ = w u * w u⁻¹ := map_mul _ _ _
    _ ≤ w u * 1 := by gcongr
    _ = w u := mul_one _

end AnalyticLocalSection

section zilber_pink_height_condition_1
variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [IsCurveFunctionField Ω F]
variable {S : FiniteFieldFamily L} {X : Frame Ω F}

theorem IntegralProjectiveFamily.reduction_val_transport {b : Valuation Ω ℝ≥0} {M : AnalyticLocalSection Ω F S} (h : IntegralProjectiveFamily X b M)
    (hb : ∀ c : L, c ≠ 0 → b (algebraMap L Ω c) = 1) {β : S.monodromy_comparison_condition} {a : F} (ha : a ∈ M.Pol_101 β) :
    β.2.val (M.red β.1 a) = (S.adj_100 β).2.val (M.red (S.adj_100 β).1 a) := by
  obtain ⟨x, hx⟩ := h.exists_strip_exp_power β
  have h1 := (h.value β a ha).2 x hx
  have h2 := (h.value (S.adj_100 β) a (by rw [M.atlas_invariant_under_adjoint]; exact ha)).2 x (M.over_transform_iff.mpr hx)
  by_contra eva_108
  have hb1 := hb _ (sub_ne_zero.mpr eva_108)
  have e : algebraMap L Ω (β.2.val (M.red β.1 a) - (S.adj_100 β).2.val (M.red (S.adj_100 β).1 a)) =
      (x.val a - algebraMap L Ω ((S.adj_100 β).2.val (M.red (S.adj_100 β).1 a))) +
        -(x.val a - algebraMap L Ω (β.2.val (M.red β.1 a))) := by
    rw [map_sub]
    ring
  rw [e] at hb1
  have hlt := Valuation.map_add_lt b h2 (by rw [Valuation.map_neg]; exact h1)
  rw [hb1] at hlt
  exact lt_irrefl _ hlt

theorem IntegralProjectiveFamily.exists_smul_valuation_eq_one_1 {b : Valuation Ω ℝ≥0} {M : AnalyticLocalSection Ω F S} (h : IntegralProjectiveFamily X b M) (i : S.ι)
    {a : F} (ha : a ≠ 0) : ∃ c : Ω, c ≠ 0 ∧ M.v i (c • a) = 1 := by
  obtain ⟨c, hc⟩ := h.group i a
  have hva : M.v i a ≠ 0 := (Valuation.ne_zero_iff _).mpr ha
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [map_zero] at hc
    exact hva hc
  refine ⟨c⁻¹, inv_ne_zero hc0, ?_⟩
  rw [h.toCompatibleValuationReductions.valuation_smul, hc, map_inv₀, inv_mul_cancel₀ ((Valuation.ne_zero_iff _).mpr hc0)]

theorem IntegralProjectiveFamily.exists_smul_sup_eq_one {b : Valuation Ω ℝ≥0} {M : AnalyticLocalSection Ω F S} (h : IntegralProjectiveFamily X b M)
    {a : F} (ha : a ≠ 0) (s : S.ι → F) (hs : ∃ j, s j ≠ 0) :
    ∃ c : Ω, c ≠ 0 ∧ Finset.univ.sup (fun i => M.v i (c • a * s i)) = 1 := by
  obtain ⟨j, hj⟩ := hs
  haveI := S.pos
  obtain ⟨i0, -, mul_vec_mem_kernel⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun i => M.v i (a * s i)
  have hj' : M.v j (a * s j) ≠ 0 := (Valuation.ne_zero_iff _).mpr (mul_ne_zero ha hj)
  have hpos : M.v i0 (a * s i0) ≠ 0 := by
    intro h0
    apply hj'
    refine le_antisymm ?_ zero_le
    have hle := Finset.le_sup (f := fun i => M.v i (a * s i)) (Finset.mem_univ j)
    rw [mul_vec_mem_kernel] at hle
    exact hle.trans h0.le
  obtain ⟨c, hc⟩ := h.group i0 (a * s i0)
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [map_zero] at hc
    exact hpos hc
  refine ⟨c⁻¹, inv_ne_zero hc0, ?_⟩
  have e : (fun i => M.v i (c⁻¹ • a * s i)) = fun i => b c⁻¹ * M.v i (a * s i) := by
    funext i
    rw [smul_mul_assoc, h.toCompatibleValuationReductions.valuation_smul]
  rw [e, ← NNReal.mul_finset_sup, mul_vec_mem_kernel]
  beta_reduce
  rw [hc, map_inv₀, inv_mul_cancel₀ ((Valuation.ne_zero_iff _).mpr hc0)]

theorem IntegralProjectiveFamily.valuation_of_unit_rescalings {t : Ω} (hC : Bou_101) (hR : ValuationActionHypotheses L t) {b : AbsoluteValueExtensionPoint L t} {M : AnalyticLocalSection Ω F S}
    (h : IntegralProjectiveFamily X b.1 M) (i : S.ι) (P : Place_1 L (S.K i)) {a : F} {c c' : Ω}
    (hc : M.v i (c • a) = 1) (hc' : M.v i (c' • a) = 1) :
    P.valuation_pow_degree_le_of_total_degree_le (M.red i (c • a)) = P.valuation_pow_degree_le_of_total_degree_le (M.red i (c' • a)) := by
  have hV := h.toCompatibleValuationReductions
  have hf : M.v i (c • a) ≤ 1 := hc.le
  have shifted_commutator_sandwich_eq_zero := hc
  have mul_106 := hc'
  rw [hV.valuation_smul] at shifted_commutator_sandwich_eq_zero mul_106
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [map_zero, zero_mul] at shifted_commutator_sandwich_eq_zero
    exact zero_ne_one shifted_commutator_sandwich_eq_zero
  have hbc : b.1 c ≠ 0 := (Valuation.ne_zero_iff _).mpr hc0
  have hva : M.v i a ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at shifted_commutator_sandwich_eq_zero
    exact zero_ne_one shifted_commutator_sandwich_eq_zero
  have h_ne_zero_1195 : b.1 c = b.1 c' := mul_right_cancel₀ hva (shifted_commutator_sandwich_eq_zero.trans mul_106.symm)
  have hbe : b.1 (c' / c) = 1 := by rw [map_div₀, ← h_ne_zero_1195, div_self hbc]
  obtain ⟨e0, he0⟩ := hR.residue b (c' / c) hbe.le
  have h_ne_zero_1015 : e0 ≠ 0 := by
    rintro rfl
    rw [map_zero, sub_zero, hbe] at he0
    exact lt_irrefl _ he0
  have eval2_smul_of_is_homogeneous : c' • a = (c' / c) • (c • a) := by rw [smul_smul, div_mul_cancel₀ c' hc0]
  rw [eval2_smul_of_is_homogeneous, Algebra.smul_def (c' / c), hV.reduce_prime_pow_mul i _ _ (by rw [hV.ext, hbe]) hf,
    hV.reduction_eq_of_close (b.valuation_algebra_map_le_one e0) he0, P.valuation_mul_constant hC.intermediate_field_polynomial_condition_holds_6 hC.field_algebra_condition h_ne_zero_1015]

end zilber_pink_height_condition_1

end w_arith.IntermediateFieldIndependence_2
