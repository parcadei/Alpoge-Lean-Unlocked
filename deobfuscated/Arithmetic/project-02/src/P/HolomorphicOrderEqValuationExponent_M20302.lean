import P.EquivariantRadialContraction_M86133

namespace w_arith.ValuedFieldExtensions_5.IntegralZeroSetBounds.FinsuppSpan_1

open w_arith.IntermediateFieldIndependence_2
open scoped Classical

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]

theorem holomorphic_order_eq_valuation_exponent (L : Bou_101) {a : F} (ha : a ≠ 0) (R : Place_1 k F) : hol_100 k a R = R.valuation_pow_degree_le_of_total_degree_le a := by
  unfold hol_100 CartierDivisor.witt_vector_of_family
  split_ifs with h
  · rfl
  · exact absurd (L.algebraic_relation k F a ha) h

theorem order_neg_iff_not_mem_place_ring (L : Bou_101) (R : Place_1 k F) {a : F} (ha : a ≠ 0) :
    R.valuation_pow_degree_le_of_total_degree_le a < 0 ↔ a ∉ R.R := by
  rw [L.field_algebra_condition_4 k F R a, Place_1.finrank_le_sum_local_contributions]
  constructor
  · rintro h (h' | h')
    · exact ha h'
    · omega
  · intro h
    by_contra h'
    exact h (Or.inr (by omega))

omit [IsCurveFunctionField k F] in
theorem two_pole_orders_le_degree (D : CartierDivisor k F) {R R' : Place_1 k F} (h : R ≠ R') :
    max 0 (-D R) + max 0 (-D R') ≤ D.divisor_degree_1 := by
  unfold CartierDivisor.divisor_degree_1
  rw [Finsupp.sum_of_support_subset D (Finset.subset_union_left (s₂ := {R, R'}))
    (fun _ n => max 0 (-n)) (fun _ _ => by simp)]
  rw [← Finset.sum_pair (f := fun x => max 0 (-D x)) h]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right
    (fun _ _ _ => le_max_left _ _)

omit [IsCurveFunctionField k F] in
theorem pole_order_le_degree (D : CartierDivisor k F) (R : Place_1 k F) : max 0 (-D R) ≤ D.divisor_degree_1 := by
  unfold CartierDivisor.divisor_degree_1
  rw [Finsupp.sum_of_support_subset D (Finset.subset_union_left (s₂ := {R}))
    (fun _ n => max 0 (-n)) (fun _ _ => by simp)]
  rw [← Finset.sum_singleton (fun x => max 0 (-D x)) R]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right
    (fun _ _ _ => le_max_left _ _)

theorem exists_negative_order (L : Bou_101) {a : F} (ha : a ≠ 0) (h : 0 < (hol_100 k a).divisor_degree_1) :
    ∃ R : Place_1 k F, R.valuation_pow_degree_le_of_total_degree_le a < 0 := by
  by_contra eva_108
  push Not at eva_108
  apply h.ne'
  unfold CartierDivisor.divisor_degree_1 Finsupp.sum
  refine Finset.sum_eq_zero fun R _ => ?_
  dsimp only
  rw [holomorphic_order_eq_valuation_exponent L ha]
  have := eva_108 R
  omega

theorem exists_function_with_unique_pole (L : Bou_101) (P : Place_1 k F) (N : ℕ) (hN : 2 * (prime_matrix_condition_of_siegel_geometry k F : ℤ) ≤ N) :
    ∃ f : F, f ≠ 0 ∧ P.valuation_pow_degree_le_of_total_degree_le f = -N ∧ ∀ R, R ≠ P → R.finrank_le_sum_local_contributions 0 f := by
  have exists_weighted_homogeneous_monic_relation : CartierDivisor.finrank_adjoin_le_card_of_galois_labels (Finsupp.single P (N : ℤ)) = N := by simp [CartierDivisor.finrank_adjoin_le_card_of_galois_labels]
  have h1 := L.finsupp_condition k F (Finsupp.single P (N : ℤ)) P (by rw [exists_weighted_homogeneous_monic_relation]; exact hN)
  have hnle : ¬ galois_double_theta_translate k (Finsupp.single P (N : ℤ)) ≤
      galois_double_theta_translate k (Finsupp.single P (N : ℤ) - Finsupp.single P 1) := by
    intro hle
    have := L.field_algebra_condition_18 k F (Finsupp.single P (N : ℤ) - Finsupp.single P 1)
    have := Submodule.finrank_mono hle
    omega
  obtain ⟨f, hfE, h_loc_20822⟩ := SetLike.not_le_iff_exists.mp hnle
  rw [L.algebraic_extension_condition_1] at hfE h_loc_20822
  push Not at h_loc_20822
  obtain ⟨R, hR⟩ := h_loc_20822
  by_cases h_inj_100 : R = P
  · subst h_inj_100
    have h2 := hfE R
    simp only [Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_eq_same] at hR h2
    simp only [Place_1.finrank_le_sum_local_contributions, not_or] at hR h2
    have h4 := h2.resolve_left hR.1
    refine ⟨f, hR.1, by omega, fun R' hR' => ?_⟩
    have h3 := hfE R'
    simpa [Finsupp.single_apply, Ne.symm hR'] using h3
  · exfalso
    apply hR
    have h3 := hfE R
    simpa [Finsupp.single_apply, Ne.symm h_inj_100] using h3

theorem divisor_degree_eq (L : Bou_101) {f : F} (hf : f ≠ 0) (P : Place_1 k F) (N : ℕ)
    (hP : P.valuation_pow_degree_le_of_total_degree_le f = -N) (hR : ∀ R, R ≠ P → R.finrank_le_sum_local_contributions 0 f) : (hol_100 k f).divisor_degree_1 = N := by
  unfold CartierDivisor.divisor_degree_1 Finsupp.sum
  rw [Finset.sum_eq_single P]
  · dsimp only
    rw [holomorphic_order_eq_valuation_exponent L hf, hP]
    omega
  · intro R _ h_inj_100
    dsimp only
    rw [holomorphic_order_eq_valuation_exponent L hf]
    rcases hR R h_inj_100 with h | h
    · exact absurd h hf
    · omega
  · intro hP'
    rw [Finsupp.notMem_support_iff.mp hP']
    simp

end w_arith.ValuedFieldExtensions_5.IntegralZeroSetBounds.FinsuppSpan_1

namespace w_arith.ValuedFieldExtensions_5.IntegralZeroSetBounds

open w_arith.IntermediateFieldIndependence_2 w_arith.ValuedFieldExtensions_5 Filter FinsuppSpan_1

theorem sharp_mordell_of_sharp_mordell_condition : intermediate_field_polynomial_relation := by
  intro L hC hD I U k₀ F₀ k F _ _ _ _ _ _ _ _ φ Φ hL P
  have : ∀ i, Nonempty (Place_1 k (F i)) := fun i => by
    have := L.algebraic_field_condition_1 k (F i)
    infer_instance
  set N : ℕ := max 1 (2 * prime_matrix_condition_of_siegel_geometry k₀ F₀)
  have hN1 : 1 ≤ N := le_max_left _ _
  have hN2 : 2 * prime_matrix_condition_of_siegel_geometry k₀ F₀ ≤ N := le_max_right _ _
  obtain ⟨f, eq_zero_of_rat_mul_integral, hfP, hfR⟩ := exists_function_with_unique_pole L P N (by exact_mod_cast hN2)
  have hnc : ∀ c, f ≠ algebraMap k₀ F₀ c := by
    intro c hc
    by_cases h0 : c = 0
    · exact eq_zero_of_rat_mul_integral (by rw [hc, h0, map_zero])
    · have := L.field_algebra_condition k₀ F₀ P c h0
      rw [← hc, hfP] at this
      omega
  have h_loc_25222 := (L.divisor_degree_1 k₀ F₀ f hnc).2
  rw [divisor_degree_eq L eq_zero_of_rat_mul_integral P N hfP hfR] at h_loc_25222
  have h_loc_16095 : ∀ᶠ i in U, Φ i f ≠ 0 ∧ (hol_100 k (Φ i f)).divisor_degree_1 = N := by
    filter_upwards [hD I U k₀ F₀ k F φ Φ hL f hnc] with i hi
    refine ⟨fun h => hi.1 0 (by rw [h, map_zero]), ?_⟩
    rw [(L.divisor_degree_1 k (F i) (Φ i f) hi.1).2, hi.2, h_loc_25222]
  have h_loc_16311 : f ∉ P.R := (order_neg_iff_not_mem_place_ring L P eq_zero_of_rat_mul_integral).mp (by rw [hfP]; omega)
  have key : ∀ Q : ∀ i, Place_1 k (F i), (∀ᶠ i in U, (Q i).valuation_pow_degree_le_of_total_degree_le (Φ i f) < 0) →
      tends_to_order U Φ Q P ∧ ∀ᶠ i in U, 0 < (Q i).valuation_pow_degree_le_of_total_degree_le (Φ i P.exists_bounded_homogeneous_reduction) ∧
        (Q i).valuation_pow_degree_le_of_total_degree_le (Φ i f) = -(N : ℤ) * (Q i).valuation_pow_degree_le_of_total_degree_le (Φ i P.exists_bounded_homogeneous_reduction) := by
    intro Q hQ
    have hnot : ∀ᶠ i in U, Φ i f ∉ (Q i).R := by
      filter_upwards [hQ, h_loc_16095] with i h1 h2
      exact (order_neg_iff_not_mem_place_ring L (Q i) h2.1).mp h1
    have hT : tends_to_order U Φ Q P := by
      rcases (hC I U k₀ F₀ k F φ Φ hL Q).1 with hme_109 | ⟨P', hP'⟩
      · obtain ⟨i, h1, h2⟩ := ((hme_109 f).and hnot).exists
        exact absurd h1 h2
      · have h_loc_18133 : P' = P := by
          by_contra eva_108
          have hm : f ∈ P'.R := (L.field_algebra_condition_4 k₀ F₀ P' f).mpr (hfR P' eva_108)
          obtain ⟨i, h1, h2⟩ := (((hP' f).mp hm).and hnot).exists
          exact absurd h1 h2
        exact h_loc_18133 ▸ hP'
    refine ⟨hT, ?_⟩
    filter_upwards [(hC I U k₀ F₀ k F φ Φ hL Q).2 P hT f] with i hi
    exact ⟨hi.1, by rw [hi.2.1, hfP]⟩
  have szp_100 : ∀ᶠ i in U, ∀ R : Place_1 k (F i), R.valuation_pow_degree_le_of_total_degree_le (Φ i f) < 0 →
      0 < R.valuation_pow_degree_le_of_total_degree_le (Φ i P.exists_bounded_homogeneous_reduction) ∧ R.valuation_pow_degree_le_of_total_degree_le (Φ i f) = -(N : ℤ) * R.valuation_pow_degree_le_of_total_degree_le (Φ i P.exists_bounded_homogeneous_reduction) := by
    refine eventually_forall_of_forall_eventually_1 U (fun i (R : Place_1 k (F i)) => R.valuation_pow_degree_le_of_total_degree_le (Φ i f) < 0 →
      0 < R.valuation_pow_degree_le_of_total_degree_le (Φ i P.exists_bounded_homogeneous_reduction) ∧ R.valuation_pow_degree_le_of_total_degree_le (Φ i f) = -(N : ℤ) * R.valuation_pow_degree_le_of_total_degree_le (Φ i P.exists_bounded_homogeneous_reduction)) fun Q' => ?_
    by_cases h : ∀ᶠ i in U, (Q' i).valuation_pow_degree_le_of_total_degree_le (Φ i f) < 0
    · filter_upwards [(key Q' h).2] with i hi _
      exact hi
    · filter_upwards [Ultrafilter.eventually_not.mpr h] with i hi hneg
      exact absurd hneg hi
  let Q : ∀ i, Place_1 k (F i) := fun i => Classical.epsilon fun R : Place_1 k (F i) => R.valuation_pow_degree_le_of_total_degree_le (Φ i f) < 0
  have hQ : ∀ᶠ i in U, (Q i).valuation_pow_degree_le_of_total_degree_le (Φ i f) < 0 := by
    filter_upwards [h_loc_16095] with i hi
    exact Classical.epsilon_spec (exists_negative_order L hi.1 (by rw [hi.2]; omega))
  have hfin : ∀ᶠ i in U, (Q i).valuation_pow_degree_le_of_total_degree_le (Φ i P.exists_bounded_homogeneous_reduction) = 1 ∧
      ∀ R : Place_1 k (F i), R.valuation_pow_degree_le_of_total_degree_le (Φ i f) < 0 → R = Q i := by
    filter_upwards [hQ, szp_100, h_loc_16095] with i hq ha hp
    obtain ⟨e1, he1⟩ := ha (Q i) hq
    have hle := pole_order_le_degree (hol_100 k (Φ i f)) (Q i)
    rw [holomorphic_order_eq_valuation_exponent L hp.1, hp.2, he1] at hle
    have hle' := (le_max_right _ _).trans hle
    refine ⟨by nlinarith, fun R hR => ?_⟩
    by_contra eva_108
    obtain ⟨e2, intertwine_transformed_operator⟩ := ha R hR
    have h2 := two_pole_orders_le_degree (hol_100 k (Φ i f)) eva_108
    rw [holomorphic_order_eq_valuation_exponent L hp.1, holomorphic_order_eq_valuation_exponent L hp.1, hp.2, he1, intertwine_transformed_operator] at h2
    have h3 := (add_le_add (le_max_right _ _) (le_max_right _ _)).trans h2
    nlinarith
  refine ⟨Q, (key Q hQ).1, hfin.mono fun i hi => hi.1, fun Q' hT' => ?_⟩
  have hnot : ∀ᶠ i in U, Φ i f ∉ (Q' i).R :=
    Ultrafilter.eventually_not.mpr fun h => h_loc_16311 ((hT' f).mpr h)
  filter_upwards [hnot, hfin, h_loc_16095] with i h1 h2 h3
  exact h2.2 _ ((order_neg_iff_not_mem_place_ring L (Q' i) h3.1).mpr h1)

end w_arith.ValuedFieldExtensions_5.IntegralZeroSetBounds
