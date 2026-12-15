import P.RationalUltrascale_M62789

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.Loc

open Module IntermediateFieldIndependence_2 Val
open scoped NNReal Classical

namespace minor_valuation_condition

theorem order_gen_pow (T : GrowthDualityHypotheses) {L : Type} [Field L] (S : FiniteFieldFamily L) (n : ℤ) (β : S.monodromy_comparison_condition) :
    S.gen β ^ n ≠ 0 ∧ β.2.valuation_pow_degree_le_of_total_degree_le (S.gen β ^ n) = (n • (S.X β.1).K + n • S.component_divisor β.1) β.2 := by
  obtain ⟨-, -, hg, -⟩ := T.loc.skel L S
  refine ⟨zpow_ne_zero n (hg β).1, ?_⟩
  rw [β.2.valuation_exponent_zpow_1 T.exists_map_of_projective_relations.has_100.intermediate_field_polynomial_condition_holds_6 (hg β).1 n, (hg β).2, Finsupp.add_apply, Finsupp.smul_apply,
    Finsupp.smul_apply, smul_eq_mul, smul_eq_mul]
  ring

theorem exists_auxiliary_of_orbit_approximation (T : GrowthDualityHypotheses) {L : Type} [Field L] (S : FiniteFieldFamily L) (n : ℤ) (i : S.ι)
    (Z : Finset (Place_1 L (S.K i))) (c : Place_1 L (S.K i) → L)
    (h : 2 * (prime_matrix_condition_of_siegel_geometry L (S.K i) : ℤ) - 2 + Z.card < n * S.d i) :
    ∃ q ∈ (S.X i).R n (n • S.component_divisor i + (0 : ∀ j, CartierDivisor L (S.K j)) i),
      ∀ P ∈ Z, P.val (q * S.gen ⟨i, P⟩ ^ n) = c P := by
  have exists_weighted_homogeneous_monic_relation : (n • (S.X i).K + n • S.component_divisor i).finrank_adjoin_le_card_of_galois_labels = n * S.d i := by
    rw [CartierDivisor.support_partial_degree_add, CartierDivisor.integral_relation_over_fraction_field, CartierDivisor.integral_relation_over_fraction_field, FiniteFieldFamily.d, CartierDivisor.support_partial_degree_add]
    ring
  obtain ⟨q, hq, wed_100⟩ := T.exists_map_of_projective_relations.form.eval L (S.K i) (n • (S.X i).K + n • S.component_divisor i) Z
    (fun P => S.gen ⟨i, P⟩ ^ n) c (fun P _ => order_gen_pow T S n ⟨i, P⟩) (by rw [exists_weighted_homogeneous_monic_relation]; exact h)
  refine ⟨q, ?_, wed_100⟩
  simpa only [Frame.R, Pi.zero_apply, add_zero] using hq

theorem card_one_point_triple {L : Type} [Field L] (S : FiniteFieldFamily L) (i : S.ι) :
    (S.filtration_data_of_injective_cast.preimage (Sigma.mk i) sigma_mk_injective.injOn).card = S.val i := by
  rw [Finset.card_preimage]
  unfold FiniteFieldFamily.val
  congr 1
  apply Finset.filter_congr
  rintro ⟨j, Q⟩ -
  constructor
  · rintro ⟨P, hP⟩
    exact (congrArg Sigma.fst hP).symm
  · rintro rfl
    exact ⟨Q, rfl⟩

end minor_valuation_condition

open minor_valuation_condition in
theorem minor_valuation_condition_holds : minor_valuation_condition := by
  intro T L _ S E n l hB hE h_le_8549 hn
  obtain ⟨hd, -, -, h_arg_5568, h_loc_5964, hmem, -⟩ := T.loc.skel L S
  have h_loc_1323 : ∀ β ∈ E, β ∈ S.filtration_data_of_injective_cast ∧ 0 < S.d β.1 := fun β hβ => by
    have := hE hβ
    simp only [FiniteFieldFamily.level_seven_fiber_relations, Finset.mem_filter] at this
    exact this
  have h_loc_19016 : ∀ i, S.d i = 0 → ∃ q ∈ (S.X i).R n (n • S.component_divisor i + (0 : ∀ j, CartierDivisor L (S.K j)) i),
      ∀ P ∈ (E.image S.adj_100).preimage (Sigma.mk i) sigma_mk_injective.injOn,
        P.val (q * S.gen ⟨i, P⟩ ^ n) = (-1) ^ n * l (S.adj_100 ⟨i, P⟩) := by
    intro i hi
    apply exists_auxiliary_of_orbit_approximation T S n i
    have hg := (hB.1 i).2 hi
    have hcard : ((E.image S.adj_100).preimage (Sigma.mk i) sigma_mk_injective.injOn).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro P hP P' hP'
      rw [Finset.mem_preimage, Finset.mem_image] at hP hP'
      obtain ⟨β, h_loc_3863, hβ⟩ := hP
      obtain ⟨β', h_arg_6309, hβ'⟩ := hP'
      have h_loc_13390 := (h_loc_1323 β h_loc_3863).1
      have h_loc_9545 := (h_loc_1323 β' h_arg_6309).1
      obtain ⟨polynomial_span_condition_holds, -⟩ := (h_loc_5964 hB β h_loc_13390).2 (hE h_loc_3863)
      obtain ⟨-, -, -, hiff⟩ := h_arg_5568 β h_loc_13390 polynomial_span_condition_holds
      have hc := (hiff (S.adj_100 β') (S.adjoint_mem_iff.mpr h_loc_9545)).mp (by rw [hβ', hβ])
      rcases hc with h | h
      · rw [hβ', hβ] at h
        exact (sigma_mk_injective h).symm
      · exfalso
        exact h_le_8549 β h_loc_3863 (S.adjoint_relation_injective_1 h ▸ h_arg_6309)
    rw [hi, mul_zero, hg]
    push_cast
    omega
  choose yb hyb h_loc_21974 using h_loc_19016
  let y₁ : ∀ i, S.K i := fun i => if h : S.d i = 0 then yb i h else 0
  have hy₁ : ∀ i (h : S.d i = 0), y₁ i = yb i h := fun i h => by simp [y₁, h]
  have hst : ∀ i, 0 < S.d i → ∃ q ∈ (S.X i).R n (n • S.component_divisor i + (0 : ∀ j, CartierDivisor L (S.K j)) i),
      ∀ P ∈ S.filtration_data_of_injective_cast.preimage (Sigma.mk i) sigma_mk_injective.injOn,
        P.val (q * S.gen ⟨i, P⟩ ^ n) =
          (-1) ^ n * (S.adj_100 ⟨i, P⟩).2.val (y₁ (S.adj_100 ⟨i, P⟩).1 * S.gen (S.adj_100 ⟨i, P⟩) ^ n) := by
    intro i hi
    apply exists_auxiliary_of_orbit_approximation T S n i
    rw [card_one_point_triple]
    have := hd i
    nlinarith
  choose distinguished_filtration uniform_points_of_torsion_orbit_sum h_arg_1960 using hst
  let y : ∀ i, S.K i := fun i => if h : S.d i = 0 then y₁ i else distinguished_filtration i (lt_of_le_of_ne (hB.1 i).1 (Ne.symm h))
  have hy0 : ∀ i, S.d i = 0 → y i = y₁ i := fun i h => by simp [y, h]
  have hy1 : ∀ i (h : 0 < S.d i), y i = distinguished_filtration i h := fun i h => by simp [y, h.ne']
  have h_lt_1337 : ∀ β ∈ S.filtration_data_of_injective_cast, 0 < S.d β.1 → S.d (S.adj_100 β).1 = 0 := fun β hβ h => by
    have := (hB.2 (S.adj_100 β) (S.adjoint_mem_iff.mpr hβ)).mpr (by rw [S.pointwise_refl_eq_1]; exact h)
    exact this
  have h_loc_2871 : ∀ a : L, (-1 : L) ^ n * ((-1) ^ n * a) = a := fun a => by
    rw [← mul_assoc, ← mul_zpow, neg_one_mul, neg_neg, one_zpow, one_mul]
  refine ⟨y, (hmem n 0 y (fun _ _ => by simp)).mpr ⟨fun i => ?_, fun β hβ => ?_⟩, fun β hβ => ?_⟩
  · by_cases h : S.d i = 0
    · rw [hy0 i h, hy₁ i h]
      exact hyb i h
    · rw [hy1 i (lt_of_le_of_ne (hB.1 i).1 (Ne.symm h))]
      exact uniform_points_of_torsion_orbit_sum i _
  · obtain ⟨i, P⟩ := β
    rcases (hB.1 i).1.eq_or_lt with h | h
    ·
      have hj := (hB.2 ⟨i, P⟩ hβ).mp h.symm
      have hon := S.adjoint_mem_iff.mpr hβ
      generalize hγ : S.adj_100 ⟨i, P⟩ = γ at hj hon ⊢
      obtain ⟨j, Q⟩ := γ
      have hγ' : S.adj_100 ⟨j, Q⟩ = ⟨i, P⟩ := by rw [← hγ, S.pointwise_refl_eq_1]
      have wed_100 := h_arg_1960 j hj Q (Finset.mem_preimage.mpr hon)
      rw [hγ'] at wed_100
      show P.val (y i * S.gen ⟨i, P⟩ ^ n) = (-1) ^ n * Q.val (y j * S.gen ⟨j, Q⟩ ^ n)
      rw [hy0 i h.symm, hy1 j hj, wed_100, h_loc_2871]
    ·
      have wed_100 := h_arg_1960 i h P (Finset.mem_preimage.mpr hβ)
      rw [hy1 i h, hy0 _ (h_lt_1337 _ hβ h)]
      exact wed_100
  · obtain ⟨h_loc_13390, h_loc_17078⟩ := h_loc_1323 β hβ
    obtain ⟨i, P⟩ := β
    have hj := h_lt_1337 _ h_loc_13390 h_loc_17078
    have wed_100 := h_arg_1960 i h_loc_17078 P (Finset.mem_preimage.mpr h_loc_13390)
    show P.val (y i * S.gen ⟨i, P⟩ ^ n) = l ⟨i, P⟩
    rw [hy1 i h_loc_17078, wed_100]
    generalize hγ : S.adj_100 ⟨i, P⟩ = γ at hj ⊢
    obtain ⟨j, Q⟩ := γ
    have hγ' : S.adj_100 ⟨j, Q⟩ = ⟨i, P⟩ := by rw [← hγ, S.pointwise_refl_eq_1]
    have hb := h_loc_21974 j hj Q (Finset.mem_preimage.mpr (Finset.mem_image.mpr ⟨⟨i, P⟩, hβ, hγ⟩))
    rw [hγ'] at hb
    show (-1) ^ n * Q.val (y₁ j * S.gen ⟨j, Q⟩ ^ n) = l ⟨i, P⟩
    rw [hy₁ j hj, hb, h_loc_2871]

end w_arith.ValuedFieldExtensions_5.Loc
