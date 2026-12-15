module
public import P.FiniteFamilyCondition_M17961

@[expose] public section

universe u

namespace w_arith.AbelianHeights_1.curve_open_pair_data

open GradedFreeComplex

theorem twist_bound_of_pointwise_lt (hacyc : finite_family_condition_4.{u}) (hdiff : alternating_face_sum_coefficient_laws.{u})
    {ι B : Type u} [Fintype ι] [LinearOrder ι] [Nonempty ι] [CommRing B]
    (C : GradedFreeComplex ι B) (q : ℕ) (m : ℤ)
    (hlo_166 : ∀ l, C.twist q l < m + Fintype.card ι) :
    C.integer_degree_condition q (Fintype.card ι) m := by
  intro c e hc hhom _ _
  have house_zero_2 : alternating_face_sum c = 0 := by
    funext J
    by_contra blo_104
    have := ((hdiff ι B _ _ (C.polynomial_bound_of_radial_contraction q m) c).1 hc).card_eq J (by simpa using blo_104)
    have := J.card_le_univ
    omega
  obtain ⟨b, hb, h_loc_13085, hbc⟩ := hacyc ι B _ (Fintype.card ι) (C.polynomial_bound_of_radial_contraction q m) c hc hhom house_zero_2
    (fun _ l => by simp only [polynomial_bound_of_radial_contraction]; linarith [hlo_166 l])
  refine ⟨b, 0, hb, h_loc_13085, ⟨fun J h => absurd rfl h, fun J l a ha => by simp at ha⟩,
    fun J l a ha => by simp at ha, ?_⟩
  funext J
  simp [hbc, graded_boundary]

theorem finite_ring_condition_of_difference_bounds (exists_square_parameter_configuration : projective_relation_condition.{u}) (hacyc : finite_family_condition_4.{u})
    (hdiff : alternating_face_sum_coefficient_laws.{u}) : projective_noetherian_condition.{u} := by
  intro ι B _ _ _ _ C n m d₀ hn hex hlo_166
  have key : ∀ s k, k + s = Fintype.card ι - n → C.integer_degree_condition k (n + k) m := by
    intro s
    induction s with
    | zero =>
      intro k hk
      have hk' : n + k = Fintype.card ι := by omega
      rw [hk']
      subst hk
      exact twist_bound_of_pointwise_lt hacyc hdiff C _ m (by simpa using hlo_166)
    | succ s ih =>
      intro k hk
      have h1 := ih (k + 1) (by omega)
      exact exists_square_parameter_configuration ι B C k (n + k) m d₀ (by omega) (fun h => hex k (by omega))
        (by simpa [Nat.add_assoc] using h1)
  simpa using key (Fintype.card ι - n) 0 (by omega)

theorem eventually_twist_lt {ι B : Type u} [Fintype ι] [CommRing B] (C : GradedFreeComplex ι B) :
    ∃ n₀ : ℤ, ∀ m, n₀ ≤ m → ∀ q ≤ Fintype.card ι, ∀ l, C.twist q l < m + Fintype.card ι := by
  refine ⟨(∑ q ∈ Finset.range (Fintype.card ι + 1), ∑ l, |C.twist q l|) + 1 - Fintype.card ι,
    fun m hm q hq l => ?_⟩
  have h1 : |C.twist q l| ≤ ∑ l', |C.twist q l'| :=
    Finset.single_le_sum (f := fun l' => |C.twist q l'|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ l)
  have h2 : ∑ l', |C.twist q l'| ≤
      ∑ q' ∈ Finset.range (Fintype.card ι + 1), ∑ l', |C.twist q' l'| :=
    Finset.single_le_sum (f := fun q' => ∑ l', |C.twist q' l'|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_range.2 (by omega))
  linarith [le_abs_self (C.twist q l)]

theorem finite_ring_condition_of_joint_bound (h : projective_noetherian_condition.{u}) : projective_polynomial_hypothesis.{u} := by
  intro ι B _ _ _ _ C d₀ hex
  obtain ⟨n₀, hn₀⟩ := eventually_twist_lt C
  exact ⟨n₀, fun m hm n hn => h ι B C n m d₀ hn (fun j hj => hex j (by omega))
    (hn₀ m hm _ (Nat.sub_le _ _))⟩

theorem finite_ring_estimate_of_joint_bound (h : projective_noetherian_condition.{u}) : eventual_base_change_cochain_criterion.{u} := by
  intro ι B _ _ _ _ C
  obtain ⟨n₀, hn₀⟩ := eventually_twist_lt C
  exact ⟨n₀, fun B' _ φ d₀ hex m hm n hn => h ι B' (C.stable_under_base_changed_endomorphism φ) n m d₀ hn
    (fun j hj => hex j (by omega)) (hn₀ m hm _ (Nat.sub_le _ _))⟩

end w_arith.AbelianHeights_1.curve_open_pair_data
