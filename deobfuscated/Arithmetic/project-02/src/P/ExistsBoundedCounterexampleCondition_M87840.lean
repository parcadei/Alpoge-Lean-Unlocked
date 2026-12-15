import P.AffineRatioCoverBounds_M31453

noncomputable section
namespace w_arith.UniformTestBounds.FiniteValuations_1
open has_bounded_polynomial_representation.V
open scoped Classical

theorem exists_local_analytic_test {α : Type} {s : Set α} (hs : s.Finite) (g : α → ℤ) :
    ∑ᶠ V ∈ s, g V = ∑ V ∈ hs.toFinset, g V :=
  finsum_mem_eq_finite_toFinset_sum g hs

theorem exists_fiber_card_ge_two {α β : Type} (N : Finset α) (φ : α → β)
    (h2 : ∀ b ∈ N, ∃ b' ∈ N, b' ≠ b ∧ φ b' = φ b) {y : β} (hy : y ∈ N.image φ) :
    2 ≤ (N.filter fun a => φ a = y).card := by
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hy
  obtain ⟨b', hb', ne, e⟩ := h2 b hb
  have : ({b, b'} : Finset α) ⊆ N.filter (fun a => φ a = φ b) := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact Finset.mem_filter.2 ⟨hb, rfl⟩
    · exact Finset.mem_filter.2 ⟨hb', e⟩
  have := Finset.card_le_card this
  rwa [Finset.card_pair ne.symm] at this

theorem twice_card_image_le_of_repeated_fibers {α β : Type} (N : Finset α) (φ : α → β)
    (h2 : ∀ b ∈ N, ∃ b' ∈ N, b' ≠ b ∧ φ b' = φ b) :
    2 * (N.image φ).card ≤ N.card := by
  rw [Finset.card_eq_sum_card_image φ N, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_le_sum fun y hy => exists_fiber_card_ge_two N φ h2 hy

theorem card_bound_of_distinct_fiber_witnesses {α β : Type} (N : Finset α) (φ : α → β)
    (h2 : ∀ b ∈ N, ∃ b' ∈ N, b' ≠ b ∧ φ b' = φ b) {evr_100 blm_100 def_100 : α} (m1 : evr_100 ∈ N) (dot_product_singleton_words : blm_100 ∈ N)
    (ad_cube_apply_eq_ad_apply : def_100 ∈ N) (h_loc_20936 : evr_100 ≠ blm_100) (h_arg_11579 : def_100 ≠ evr_100) (n32 : def_100 ≠ blm_100)
    (e2 : φ evr_100 = φ blm_100) (spe_100 : φ evr_100 = φ def_100) : 2 * (N.image φ).card + 1 ≤ N.card := by
  have key : ∑ _y ∈ N.image φ, 2 < ∑ y ∈ N.image φ, (N.filter fun a => φ a = y).card := by
    refine Finset.sum_lt_sum (fun y hy => exists_fiber_card_ge_two N φ h2 hy) ⟨φ evr_100, Finset.mem_image_of_mem φ m1, ?_⟩
    have : ({evr_100, blm_100, def_100} : Finset α) ⊆ N.filter (fun a => φ a = φ evr_100) := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact Finset.mem_filter.2 ⟨m1, rfl⟩
      · exact Finset.mem_filter.2 ⟨dot_product_singleton_words, e2.symm⟩
      · exact Finset.mem_filter.2 ⟨ad_cube_apply_eq_ad_apply, spe_100.symm⟩
    have := Finset.card_le_card this
    rw [Finset.card_eq_three.2 ⟨evr_100, blm_100, def_100, h_loc_20936, h_arg_11579.symm, n32.symm, rfl⟩] at this
    omega
  rw [Finset.sum_const, smul_eq_mul] at key
  rw [Finset.card_eq_sum_card_image φ N]
  omega

variable {K L : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field L] [Algebra K L] [Mie_100 K L]
  {W : ValuationSubring K} {f : L} (h : DedekindTestBounds) (hW : ∀ q : ℚ, (q : K) ∈ W) {m : ℕ}
  {Q : Fin m → PadicComplexValuation K L} (ν : TranscendentalPlaceData W f Q)

include h hW ν in
theorem triv : ∃ c : ResidueDerivationData_1 W f, c.D = 0 ∧ ∀ V, c.E V = 0 := by
  obtain ⟨c, -⟩ := (h.sections K L W hW f ν.tr).2.1
  obtain ⟨c', -, hD, hE⟩ := (h.sections K L W hW f ν.tr).2.2 c c (-1)
  exact ⟨c', by rw [hD]; simp, fun V => by rw [hE]; simp⟩

include h hW ν in
theorem exi_106 (c : ResidueDerivationData_1 W f) : ∃ c' : ResidueDerivationData_1 W f, c'.D = -c.D ∧ ∀ V, c'.E V = -c.E V := by
  obtain ⟨c', -, hD, hE⟩ := (h.sections K L W hW f ν.tr).2.2 c c (-2)
  exact ⟨c', by rw [hD]; abel, fun V => by rw [hE]; abel⟩

include h hW ν in
theorem admissible_polynomial_family_estimate (N' : Finset (PolynomialIdentityWitness L W)) (hN' : ∀ b ∈ N', b.1 ∈ exists_bounded_irreducible_cover W f) :
    ∑ᶠ V ∈ exists_bounded_irreducible_cover W f, (V.g - 1) + N'.card ≤ ((prime_matrix_condition_of_siegel_geometry K L : ℤ) - 1) + (N'.image fun b => b.exists_column_choice_for_det_product f).card := by
  obtain ⟨c, hD, hE⟩ := triv h hW ν
  have := h.transcendental_place_condition K L W hW f ν.tr c N' hN'
  simp only [hD, hE, map_zero, zero_add, finsum_zero] at this
  linarith

include h hW ν in
theorem exists_arithmetic_estimate_threshold : 2 * ∑ᶠ V ∈ exists_bounded_irreducible_cover W f, (V.g - 1) + ν.N.card = 2 * (prime_matrix_condition_of_siegel_geometry K L : ℤ) - 2 ∧
    ν.N.card = 2 * (ν.N.image fun b => b.exists_column_choice_for_det_product f).card := by
  have hfin := (h.closure K L W hW f ν.tr).1
  have h1 := admissible_polynomial_family_estimate h hW ν ν.N ν.on
  have h2 := twice_card_image_le_of_repeated_fibers ν.N (fun b => b.exists_column_choice_for_det_product f) ν.pair
  have h3 := ν.count
  have e : ∑ᶠ V ∈ exists_bounded_irreducible_cover W f, (2 * V.g - 2) = 2 * ∑ᶠ V ∈ exists_bounded_irreducible_cover W f, (V.g - 1) := by
    rw [exists_local_analytic_test hfin, exists_local_analytic_test hfin, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [e] at h3
  constructor <;> omega

include h hW ν in
theorem mem_exceptional_of_equal_label {b b' : PolynomialIdentityWitness L W} (hb : b.1 ∈ exists_bounded_irreducible_cover W f) (hb' : b'.1 ∈ exists_bounded_irreducible_cover W f) (hl : b.exists_column_choice_for_det_product f = b'.exists_column_choice_for_det_product f)
    (eva_108 : b ≠ b') : b ∈ ν.N := by
  have hc := exists_arithmetic_estimate_threshold h hW ν
  by_contra h_le_3292
  by_cases h_loc_22279 : b' ∈ ν.N
  · have := admissible_polynomial_family_estimate h hW ν (insert b ν.N) (by
      intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact hb
      · exact ν.on x hx)
    rw [Finset.card_insert_of_notMem h_le_3292, Finset.image_insert,
      Finset.insert_eq_of_mem (Finset.mem_image.2 ⟨b', h_loc_22279, hl.symm⟩)] at this
    push_cast at this
    omega
  · have := admissible_polynomial_family_estimate h hW ν (insert b (insert b' ν.N)) (by
      intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact hb
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact hb'
      · exact ν.on x hx)
    have c1 : (insert b (insert b' ν.N)).card = ν.N.card + 2 := by
      rw [Finset.card_insert_of_notMem (by simp [eva_108, h_le_3292]), Finset.card_insert_of_notMem h_loc_22279]
    have c2 : ((insert b (insert b' ν.N)).image fun b => b.exists_column_choice_for_det_product f).card ≤
        (ν.N.image fun b => b.exists_column_choice_for_det_product f).card + 1 := by
      rw [Finset.image_insert, Finset.image_insert, hl, Finset.insert_idem]
      exact Finset.card_insert_le _ _
    rw [c1] at this
    push_cast at this
    omega

end FiniteValuations_1

theorem exists_theta_compatible_abelian_variety (h : DedekindTestBounds) : BlockNormalForm := by
  unfold BlockNormalForm transcendental_place_principle_1 valuation_subring_predicate_condition_1 field_extension_predicate_condition
  intro K L _ _ _ _ _ _ W hW f m Q ν
  have hc := FiniteValuations_1.exists_arithmetic_estimate_threshold h hW ν
  have hfin := (h.closure K L W hW f ν.tr).1
  refine ⟨?_, fun b b' hb hb' hl eva_108 => ?_, fun c => ?_, ?_⟩
  · have e : ∑ᶠ V ∈ exists_bounded_irreducible_cover W f, (2 * V.g - 2) = 2 * ∑ᶠ V ∈ exists_bounded_irreducible_cover W f, (V.g - 1) := by
      rw [FiniteValuations_1.exists_local_analytic_test hfin, FiniteValuations_1.exists_local_analytic_test hfin, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [e]
    omega
  · have h_le_3292 := FiniteValuations_1.mem_exceptional_of_equal_label h hW ν hb hb' hl eva_108
    refine ⟨h_le_3292, fun b'' h_loc_13971 h_loc_822 => ?_⟩
    by_contra hcon
    rw [not_or] at hcon
    have h_loc_22279 := FiniteValuations_1.mem_exceptional_of_equal_label h hW ν hb' hb hl.symm (Ne.symm eva_108)
    have h_loc_8358 := FiniteValuations_1.mem_exceptional_of_equal_label h hW ν h_loc_13971 hb h_loc_822.symm hcon.1
    have := FiniteValuations_1.card_bound_of_distinct_fiber_witnesses ν.N (fun b => b.exists_column_choice_for_det_product f) ν.pair h_le_3292 h_loc_22279 h_loc_8358 eva_108 hcon.1 hcon.2 hl h_loc_822
    omega
  · obtain ⟨c', hD', hle_121⟩ := FiniteValuations_1.exi_106 h hW ν c
    have g1 := h.transcendental_place_condition K L W hW f ν.tr c ν.N ν.on
    have g2 := h.transcendental_place_condition K L W hW f ν.tr c' ν.N ν.on
    simp only [hD', hle_121, map_neg] at g2
    simp only [FiniteValuations_1.exists_local_analytic_test hfin] at g1 g2 hc ⊢
    rw [Finset.sum_neg_distrib] at g2
    omega
  · have hloc : ∀ U, UniformSectionFrameBounds W U → exists_column_choice_for_det_product W f⁻¹ U = exists_column_choice_for_det_product W f U := fun U hU =>
      (h.integral_valuation_test K L W hW f ν.tr U hU).2.1
    have hcs : exists_bounded_irreducible_cover W f⁻¹ = exists_bounded_irreducible_cover W f := (h.closure K L W hW f ν.tr).2.2.1
    have hbl : ∀ b : PolynomialIdentityWitness L W, b.exists_column_choice_for_det_product f⁻¹ = b.exists_column_choice_for_det_product f := fun b => hloc _ ((h.basic K L W hW).2.2.2.1 b).1
    refine ⟨⟨ν.N, ν.sum_abs_log_finite_places_le, fun c => ν.tr (IsAlgebraic.inv_iff.1 c), ?_, ?_, ?_, ν.off, ν.inj, ?_, ?_⟩,
      rfl, rfl⟩
    · intro b hb
      rw [hcs]
      exact ν.on b hb
    · intro j
      rw [hcs]
      exact ν.coordinate_mem j
    · intro b hb
      obtain ⟨b', h1, h2, h3⟩ := ν.pair b hb
      exact ⟨b', h1, h2, by rw [hbl, hbl, h3]⟩
    · intro j
      rw [hbl, hloc _ ((h.basic K L W hW).2.2.2.2 (Q j)).1]
      exact ν.centre j
    · rw [hcs]
      exact ν.count

end w_arith.UniformTestBounds
