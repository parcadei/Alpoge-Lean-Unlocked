import Mathlib
import P.NumberFieldCoordinateConditions_M83901
import P.DerivationVanishesOnGenerated_M89722

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace EllipticFunctionArithmetic.I

open scoped MatrixGroups

namespace MatrixAction_1

theorem rational_triple_induction (P : (Fin 3 → ℚ) → Prop) (log_height_add_le_of_finrank_le : ∀ p q, P p → P q → P (p + q))
    (aeval_smul_of_homogeneous_2 : ∀ (t : ℚ) p, P p → P (t • p)) (h0 : P ![1, 0, 0]) (h1 : P ![0, 1, 0])
    (h2 : P ![0, 0, 1]) : ∀ p, P p := by
  intro p
  have e : p = p 0 • ![1, 0, 0] + p 1 • ![0, 1, 0] + p 2 • ![0, 0, 1] := by
    ext j; fin_cases j <;> simp
  rw [e]
  exact log_height_add_le_of_finrank_le _ _ (log_height_add_le_of_finrank_le _ _ (aeval_smul_of_homogeneous_2 _ _ h0) (aeval_smul_of_homogeneous_2 _ _ h1)) (aeval_smul_of_homogeneous_2 _ _ h2)

theorem bracket_zero_right (p : Fin 3 → ℚ) : exists_integral_commutator_expansion p 0 = 0 := by
  ext j; fin_cases j <;> simp [exists_integral_commutator_expansion]

theorem bracket_zero_left (p : Fin 3 → ℚ) : exists_integral_commutator_expansion 0 p = 0 := by
  ext j; fin_cases j <;> simp [exists_integral_commutator_expansion]

theorem commutator_first_second_basis : exists_integral_commutator_expansion ![1, 0, 0] ![0, 1, 0] = ![1, 0, 0] := by
  ext j; fin_cases j <;> simp [exists_integral_commutator_expansion]

theorem half_commutator_basis_eq_middle : (1 / 2 : ℚ) • exists_integral_commutator_expansion ![1, 0, 0] ![0, 0, 1] = ![0, 1, 0] := by
  ext j; fin_cases j <;> simp [exists_integral_commutator_expansion]

theorem neg_bracket_basis : (-1 : ℚ) • exists_integral_commutator_expansion ![0, 0, 1] ![0, 1, 0] = ![0, 0, 1] := by
  ext j; fin_cases j <;> simp [exists_integral_commutator_expansion]

theorem third_first_basis_product : (-1 / 2 : ℚ) • exists_integral_commutator_expansion ![0, 0, 1] ![1, 0, 0] = ![0, 1, 0] := by
  ext j; fin_cases j <;> simp [exists_integral_commutator_expansion]

theorem forall_of_nonzero_triple (P : (Fin 3 → ℚ) → Prop) (log_height_add_le_of_finrank_le : ∀ p q, P p → P q → P (p + q))
    (aeval_smul_of_homogeneous_2 : ∀ (t : ℚ) p, P p → P (t • p)) (h_loc_19016 : ∀ r p, P p → P (exists_integral_commutator_expansion r p)) (p : Fin 3 → ℚ)
    (hp : P p) (eva_108 : p ≠ 0) : ∀ q, P q := by
  have he0 : P ![1, 0, 0] := by
    by_cases h2 : p 2 = 0
    · by_cases h1 : p 1 = 0
      · have h0 : p 0 ≠ 0 := by
          intro h0; apply eva_108; ext j; fin_cases j <;> simp [h0, h1, h2]
        have e : ((p 0)⁻¹ : ℚ) • p = ![1, 0, 0] := by
          ext j; fin_cases j <;> simp [h0, h1, h2]
        rw [← e]; exact aeval_smul_of_homogeneous_2 _ _ hp
      · have e : ((p 1)⁻¹ : ℚ) • exists_integral_commutator_expansion ![1, 0, 0] p = ![1, 0, 0] := by
          ext j; fin_cases j <;> simp [exists_integral_commutator_expansion, h1, h2]
        rw [← e]; exact aeval_smul_of_homogeneous_2 _ _ (h_loc_19016 _ _ hp)
    · have e : ((2 * p 2)⁻¹ : ℚ) • exists_integral_commutator_expansion ![1, 0, 0] (exists_integral_commutator_expansion ![1, 0, 0] p) = ![1, 0, 0] := by
        ext j; fin_cases j <;> simp [exists_integral_commutator_expansion]; field_simp
      rw [← e]; exact aeval_smul_of_homogeneous_2 _ _ (h_loc_19016 _ _ (h_loc_19016 _ _ hp))
  have he1 : P ![0, 1, 0] := by
    rw [← third_first_basis_product]; exact aeval_smul_of_homogeneous_2 _ _ (h_loc_19016 _ _ he0)
  have intertwine_transformed_operator : P ![0, 0, 1] := by
    rw [← neg_bracket_basis]; exact aeval_smul_of_homogeneous_2 _ _ (h_loc_19016 _ _ he1)
  exact rational_triple_induction P log_height_add_le_of_finrank_le aeval_smul_of_homogeneous_2 he0 he1 intertwine_transformed_operator

theorem finite_submodule_criterion_2 : invariant_rational_triple_submodule_eq_top := by
  intro J blo_104 eva_108
  obtain ⟨p, hp, hp0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot eva_108
  rw [eq_top_iff]
  intro q _
  exact forall_of_nonzero_triple (· ∈ J) (fun _ _ => J.add_mem) (fun t _ h => J.smul_mem t h) blo_104 p hp hp0 q

end MatrixAction_1

theorem finite_submodule_condition_1 : invariant_rational_triple_submodule_eq_top := MatrixAction_1.finite_submodule_criterion_2

end EllipticFunctionArithmetic.I

namespace EllipticFunctionArithmetic.I

open scoped MatrixGroups

namespace MatrixAction_1

theorem total_degree_pderiv_lt_1 {σ : Type} (b : σ) (Q : MvPolynomial σ ℂ) (h : MvPolynomial.pderiv b Q ≠ 0) :
    (MvPolynomial.pderiv b Q).totalDegree < Q.totalDegree := by
  classical
  have hsup : ∀ m ∈ (MvPolynomial.pderiv b Q).support,
      (m.sum fun _ e => e) + 1 ≤ Q.totalDegree := by
    intro m hm
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hm
    have hm' : m + Finsupp.single b 1 ∈ Q.support := by
      rw [MvPolynomial.mem_support_iff]
      intro h0
      apply hm
      rw [h0, zero_mul]
    have := MvPolynomial.le_totalDegree hm'
    rwa [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
      Finsupp.sum_single_index rfl] at this
  obtain ⟨m, hm⟩ := MvPolynomial.ne_zero_iff.mp h
  have h1 : 1 ≤ Q.totalDegree :=
    le_trans (Nat.le_add_left 1 _) (hsup m (MvPolynomial.mem_support_iff.mpr hm))
  have h2 : (MvPolynomial.pderiv b Q).totalDegree ≤ Q.totalDegree - 1 := by
    unfold MvPolynomial.totalDegree
    apply Finset.sup_le
    intro m' hm'
    have := hsup m' hm'
    unfold MvPolynomial.totalDegree at this
    omega
  omega

theorem eq_const_of_pderiv_eq_zero {σ : Type} (Q : MvPolynomial σ ℂ)
    (h : ∀ b, MvPolynomial.pderiv b Q = 0) : Q = MvPolynomial.C (Q.coeff 0) := by
  classical
  ext m
  rw [MvPolynomial.coeff_C]
  split_ifs with hm
  · rw [← hm]
  · obtain ⟨b, hb⟩ : ∃ b, m b ≠ 0 := by
      by_contra hh
      apply hm
      ext x
      by_contra hx
      exact hh ⟨x, fun h0 => hx (by rw [h0]; rfl)⟩
    have hle : Finsupp.single b 1 ≤ m := by
      intro x
      by_cases hx : x = b
      · subst hx; simp only [Finsupp.single_eq_same]; omega
      · simp [Ne.symm hx]
    have e := MvPolynomial.coeff_pderiv (i := b) Q (m - Finsupp.single b 1)
    rw [h b, MvPolynomial.coeff_zero, tsub_add_cancel_of_le hle] at e
    exact (mul_eq_zero.mp e.symm).resolve_right (Nat.cast_add_one_ne_zero _)

theorem eq_zero_of_pderiv_closed {σ : Type} (I : Set (MvPolynomial σ ℂ))
    (hd : ∀ Q ∈ I, ∀ b, MvPolynomial.pderiv b Q ∈ I)
    (hc : ∀ c : ℂ, MvPolynomial.C c ∈ I → c = 0) : ∀ Q ∈ I, Q = 0 := by
  intro Q
  induction exists_weighted_homogeneous_monic_relation : Q.totalDegree using Nat.strong_induction_on generalizing Q with
  | _ d ih =>
    intro hQ
    have hp : ∀ b, MvPolynomial.pderiv b Q = 0 := by
      intro b
      by_contra eva_108
      exact eva_108 (ih _ (exists_weighted_homogeneous_monic_relation ▸ total_degree_pderiv_lt_1 b Q eva_108) _ rfl (hd Q hQ b))
    have e := eq_const_of_pderiv_eq_zero Q hp
    have hQ' : MvPolynomial.C (Q.coeff 0) ∈ I := e ▸ hQ
    rw [e, hc _ hQ', map_zero]

theorem finite_bound_of_finset_estimate (h_le_2024 : rational_coordinate_triples_closed_under_combine) : independence_of_separating_triples := by
  intro n X hsurj hN
  classical
  obtain ⟨h0, log_height_add_le_of_finrank_le, aeval_smul_of_homogeneous_2, h_arg_14620⟩ := h_le_2024 n X.α0 X.S0
  have reduce_to_relatively_closed_field : ∀ a b : X.S0, a ≠ b → ∀ p, ∃ ξ ∈ rational_coordinate_triples X.α0 X.S0, ξ a = 0 ∧ ξ b = p := by
    intro a b hab
    obtain ⟨h_loc_24935, h_ne_zero_246, h_arg_4283, h_arg_5068⟩ := hN a.1 a.2 b.1 b.2 (fun h => hab (Subtype.ext h))
    have h_loc_21292 : h_loc_24935 a = 0 := h_arg_4283
    have h_ne_zero_696 : h_loc_24935 b ≠ 0 := h_arg_5068
    refine forall_of_nonzero_triple (fun q => ∃ ξ ∈ rational_coordinate_triples X.α0 X.S0, ξ a = 0 ∧ ξ b = q) ?_ ?_ ?_ (h_loc_24935 b)
      ⟨h_loc_24935, h_ne_zero_246, h_loc_21292, rfl⟩ h_ne_zero_696
    · rintro p q ⟨ξ, hξ, ha, hb⟩ ⟨coordinate_values, h_loc_11991, ha', hb'⟩
      exact ⟨ξ + coordinate_values, log_height_add_le_of_finrank_le _ hξ _ h_loc_11991, by simp [ha, ha'], by simp [hb, hb']⟩
    · rintro t p ⟨ξ, hξ, ha, hb⟩
      exact ⟨t • ξ, aeval_smul_of_homogeneous_2 t _ hξ, by simp [ha], by simp [hb]⟩
    · rintro r p ⟨ξ, hξ, ha, hb⟩
      obtain ⟨η, hη, h_loc_9397⟩ := hsurj b.1 b.2 r
      have h_loc_5168 : η b = r := h_loc_9397
      refine ⟨combine_triples η ξ, h_arg_14620 _ hη _ hξ, ?_, ?_⟩
      · simp only [combine_triples, ha, bracket_zero_right]
      · simp only [combine_triples, hb, h_loc_5168]
  have weighted_and_affine_bounds : ∀ (A : Finset X.S0) (b : X.S0), b ∉ A → ∀ p, ∃ ξ ∈ rational_coordinate_triples X.α0 X.S0,
      ξ b = p ∧ ∀ a ∈ A, ξ a = 0 := by
    intro A
    induction A using Finset.induction_on with
    | empty =>
      intro b _ p
      obtain ⟨ξ, hξ, h⟩ := hsurj b.1 b.2 p
      exact ⟨ξ, hξ, h, by simp⟩
    | @insert a A h_le_6884 ih =>
      intro b hb
      have hba : b ≠ a := fun h => hb (h ▸ Finset.mem_insert_self _ _)
      have h_loc_5200 : b ∉ A := fun h => hb (Finset.mem_insert_of_mem h)
      have key : ∀ r s, ∃ ξ ∈ rational_coordinate_triples X.α0 X.S0, ξ b = exists_integral_commutator_expansion r s ∧ ∀ x ∈ insert a A, ξ x = 0 := by
        intro r s
        obtain ⟨η, hη, h_loc_9397, h_loc_9023⟩ := ih b h_loc_5200 r
        obtain ⟨ζ, hζ, h_lt_688, h_mem_1387⟩ := reduce_to_relatively_closed_field a b (Ne.symm hba) s
        refine ⟨combine_triples η ζ, h_arg_14620 _ hη _ hζ, by simp only [combine_triples, h_loc_9397, h_mem_1387], ?_⟩
        intro x hx
        rcases Finset.mem_insert.mp hx with hx | hx
        · subst hx; simp only [combine_triples, h_lt_688, bracket_zero_right]
        · simp only [combine_triples, h_loc_9023 x hx, bracket_zero_left]
      refine rational_triple_induction (fun q => ∃ ξ ∈ rational_coordinate_triples X.α0 X.S0, ξ b = q ∧ ∀ x ∈ insert a A, ξ x = 0)
        ?_ ?_ ?_ ?_ ?_
      · rintro p q ⟨ξ, hξ, hb1, hb2⟩ ⟨coordinate_values, h_loc_11991, h_loc_12395, hb2'⟩
        exact ⟨ξ + coordinate_values, log_height_add_le_of_finrank_le _ hξ _ h_loc_11991, by simp [hb1, h_loc_12395],
          fun x hx => by simp [hb2 x hx, hb2' x hx]⟩
      · rintro t p ⟨ξ, hξ, hb1, hb2⟩
        exact ⟨t • ξ, aeval_smul_of_homogeneous_2 t _ hξ, by simp [hb1], fun x hx => by simp [hb2 x hx]⟩
      · obtain ⟨ξ, hξ, hb1, hb2⟩ := key ![1, 0, 0] ![0, 1, 0]
        exact ⟨ξ, hξ, hb1.trans commutator_first_second_basis, hb2⟩
      · obtain ⟨ξ, hξ, hb1, hb2⟩ := key ![1, 0, 0] ![0, 0, 1]
        exact ⟨(1 / 2 : ℚ) • ξ, aeval_smul_of_homogeneous_2 _ _ hξ, by rw [Pi.smul_apply, hb1, half_commutator_basis_eq_middle],
          fun x hx => by rw [Pi.smul_apply, hb2 x hx, smul_zero]⟩
      · obtain ⟨ξ, hξ, hb1, hb2⟩ := key ![0, 0, 1] ![0, 1, 0]
        exact ⟨(-1 : ℚ) • ξ, aeval_smul_of_homogeneous_2 _ _ hξ, by rw [Pi.smul_apply, hb1, neg_bracket_basis],
          fun x hx => by rw [Pi.smul_apply, hb2 x hx, smul_zero]⟩
  have has_deriv_at_radial_eval : ∀ b : X.S0, ∃ ξ ∈ rational_coordinate_triples X.α0 X.S0, aev_100 ξ = MvPolynomial.pderiv b := by
    intro b
    obtain ⟨ξ, hξ, hb, hz⟩ := weighted_and_affine_bounds (Finset.univ.erase b) b (by simp) ![1, 0, 0]
    refine ⟨ξ, hξ, ?_⟩
    apply MvPolynomial.derivation_ext
    intro x
    rw [aev_100, MvPolynomial.mkDerivation_X]
    by_cases hx : x = b
    · subst hx
      rw [hb, MvPolynomial.pderiv_X_self]
      simp [ternary_rational_polynomial]
    · rw [hz x (by simp [hx]), MvPolynomial.pderiv_X_of_ne hx]
      simp [ternary_rational_polynomial]
  have hd : ∀ Q ∈ differential_polynomial_set X.α0 X.S0, ∀ b, MvPolynomial.pderiv b Q ∈ differential_polynomial_set X.α0 X.S0 := by
    intro Q hQ b
    obtain ⟨ξ, hξ, he⟩ := has_deriv_at_radial_eval b
    rw [← he]
    exact hξ Q hQ
  have hc : ∀ c : ℂ, MvPolynomial.C c ∈ differential_polynomial_set X.α0 X.S0 → c = 0 := by
    intro c hc
    have := hc Complex.I (by show (0 : ℝ) < Complex.I.im; simp)
    simpa using this
  intro Q hQ
  exact eq_zero_of_pderiv_closed _ hd hc Q hQ

theorem finite_condition_of_finset_estimate (h_le_2024 : rational_coordinate_triples_closed_under_combine) : differential_specialization_condition_1 := by
  intro n X hsurj i hi k hk _ exists_det_difference_representation
  classical
  obtain ⟨_, log_height_add_le_of_finrank_le, aeval_smul_of_homogeneous_2, h_arg_14620⟩ := h_le_2024 n X.α0 X.S0
  have hsub : ∀ ξ ∈ rational_coordinate_triples X.α0 X.S0, ∀ coordinate_values ∈ rational_coordinate_triples X.α0 X.S0, ξ - coordinate_values ∈ rational_coordinate_triples X.α0 X.S0 := by
    intro ξ hξ coordinate_values h_loc_11991
    have := log_height_add_le_of_finrank_le ξ hξ _ (aeval_smul_of_homogeneous_2 (-1) coordinate_values h_loc_11991)
    rwa [neg_one_smul, ← sub_eq_add_neg] at this
  choose F hFg hFi using fun p => hsurj i hi p
  have key : ∀ ξ ∈ rational_coordinate_triples X.α0 X.S0, F (ξ ⟨i, hi⟩) ⟨k, hk⟩ = ξ ⟨k, hk⟩ := by
    intro ξ hξ
    have hd := hsub _ (hFg (ξ ⟨i, hi⟩)) ξ hξ
    have := exists_det_difference_representation _ hd (by rw [Pi.sub_apply, hFi, sub_self])
    rwa [Pi.sub_apply, sub_eq_zero] at this
  let L : (Fin 3 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ) :=
    { toFun := fun p => F p ⟨k, hk⟩
      map_add' := fun p q => by
        have := key _ (log_height_add_le_of_finrank_le _ (hFg p) _ (hFg q))
        simp only [Pi.add_apply, hFi] at this
        exact this
      map_smul' := fun t p => by
        have := key _ (aeval_smul_of_homogeneous_2 t _ (hFg p))
        simp only [Pi.smul_apply, hFi] at this
        exact this }
  have hL : ∀ p, L p = F p ⟨k, hk⟩ := fun _ => rfl
  have h_surj_31 : Function.Surjective L := by
    intro q
    obtain ⟨ξ, hξ, h_loc_21414⟩ := hsurj k hk q
    exact ⟨ξ ⟨i, hi⟩, by rw [hL, key ξ hξ, h_loc_21414]⟩
  have h_inj_47 : Function.Injective L := LinearMap.injective_iff_surjective.mpr h_surj_31
  have hbij : Function.Bijective L := ⟨h_inj_47, h_surj_31⟩
  refine ⟨LinearEquiv.ofBijective L hbij, fun p r => ?_, fun ξ hξ => ?_⟩
  · simp only [LinearEquiv.ofBijective_apply, hL]
    have := key _ (h_arg_14620 _ (hFg p) _ (hFg r))
    simp only [combine_triples, hFi] at this
    exact this
  · simp only [LinearEquiv.ofBijective_apply, hL]
    exact (key ξ hξ).symm

end MatrixAction_1

theorem finite_polynomial_index_property : independence_of_separating_triples := MatrixAction_1.finite_bound_of_finset_estimate elliptic_finite_set_criterion

theorem finite_polynomial_family_property_2 : differential_specialization_condition_1 := MatrixAction_1.finite_condition_of_finset_estimate elliptic_finite_set_criterion

end EllipticFunctionArithmetic.I
