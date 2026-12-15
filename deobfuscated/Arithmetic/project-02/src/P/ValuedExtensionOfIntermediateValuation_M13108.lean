import P.ExistsCommonNumberField_M87238

namespace w_arith.UniformTestBounds
open has_bounded_polynomial_representation.V IsLocalRing ValuationModule

theorem valued_extension_of_intermediate_valuation (h : IntermediateValuationHypotheses) : valued_extension_condition_2 := by
  classical
  intro K L _ _ _ _ _ _ W hW f m Q ν exi_138 exists_bezout_on_zero_locus
  obtain ⟨V₀, h₀, wt⟩ : ∃ V₀ ∈ exists_bounded_irreducible_cover W f, 2 * V₀.g - 2 + ν.exi_118 V₀ ≤ 0 := by
    by_contra! c
    exact exists_bezout_on_zero_locus c
  have two := (h.exact K L W hW f m Q ν).2.1
  have fin := (h.closure K L W hW f ν.tr).1
  have lie_102 := ν.count
  set A := ν.N.filter fun b => b.1 = V₀ with hA
  set M := Finset.univ.filter fun j => (ν.sum_abs_log_finite_places_le j).1 = V₀ with hM
  have image_mem_of_dual_frames : ∀ b, b ∈ A ↔ b ∈ ν.N ∧ b.1 = V₀ := fun b => Finset.mem_filter
  have mM : ∀ j, j ∈ M ↔ (ν.sum_abs_log_finite_places_le j).1 = V₀ := fun j => by simp [hM]
  replace wt : 2 * V₀.g - 2 + (A.card + M.card) ≤ 0 := by convert wt; simp [TranscendentalPlaceData.exi_118, TranscendentalPlaceData.filtration_data_of_injective_cast, hA, hM]
  obtain ⟨b, b', hb, mb', l, h_ne_zero_16⟩ : ∃ b b' : PolynomialIdentityWitness L W, b.1 = V₀ ∧ b'.1 ∈ exists_bounded_irreducible_cover W f ∧ b.exists_column_choice_for_det_product f = b'.exists_column_choice_for_det_product f ∧
      b'.1 ≠ V₀ := by
    by_contra! c
    have e := h.connected K L W hW f ν.tr {V₀} (by simpa using h₀) ⟨_, rfl⟩ c
    have eA : A = ν.N := Finset.filter_true_of_mem fun b a => e.ge (ν.on b a)
    have leibniz_defect_le_1 : M = Finset.univ := Finset.filter_true_of_mem fun j _ => e.ge (ν.coordinate_mem j)
    rw [← e, finsum_mem_singleton] at lie_102
    rw [eA, leibniz_defect_le_1, Finset.card_univ, Fintype.card_fin] at wt
    omega
  have ne : b ≠ b' := fun e => h_ne_zero_16 (e ▸ hb)
  obtain ⟨bN, only⟩ := two b b' (hb ▸ h₀) mb' l ne
  have bN' := (two b' b mb' (hb ▸ h₀) l.symm ne.symm).1
  have extend_rational_matrix_algebra := (image_mem_of_dual_frames b).2 ⟨bN, hb⟩
  have pos := Finset.card_pos.2 ⟨b, extend_rational_matrix_algebra⟩
  have g₀ : V₀.g = 0 := by
    have : 0 ≤ V₀.g := Int.natCast_nonneg _
    omega
  have self : ∀ c ∈ ν.N, ∀ c' ∈ ν.N, c.1 = V₀ → c'.1 = V₀ → c.exists_column_choice_for_det_product f = c'.exists_column_choice_for_det_product f → c = c' := fun c a c' a' p p' q => by
    by_contra n
    have key : ∀ d ∈ ν.N, d.1 = V₀ → b.exists_column_choice_for_det_product f = d.exists_column_choice_for_det_product f → d = b := fun d x y z =>
      (only d (ν.on d x) z).resolve_right fun e => h_ne_zero_16 (e ▸ y)
    have : 2 < A.card := Finset.two_lt_card.2 ⟨b, extend_rational_matrix_algebra, c, (image_mem_of_dual_frames _).2 ⟨a, p⟩, c', (image_mem_of_dual_frames _).2 ⟨a', p'⟩,
      fun e => n (e.symm.trans (key c' a' p' (by rw [e]; exact q)).symm),
      fun e => n ((key c a p (by rw [e]; exact q.symm)).trans e), n⟩
    omega
  obtain ⟨x, tr, complex_of_rooted_direction_system, keep, exists_common_valuation_denominator, one⟩ := uni_108 h hW ν h₀ mb' h_ne_zero_16 g₀ self
  have homogeneous_relation_matrix : ∀ V, V ∈ exists_bounded_irreducible_cover W x ↔ V ∈ exists_bounded_irreducible_cover W f ∧ V ≠ V₀ := fun V => by rw [complex_of_rooted_direction_system]; rfl
  have sum : ∑ᶠ V ∈ exists_bounded_irreducible_cover W f, (2 * V.g - 2) = -2 + ∑ᶠ V ∈ exists_bounded_irreducible_cover W x, (2 * V.g - 2) := by
    rw [complex_of_rooted_direction_system]
    conv_lhs => rw [← Set.insert_eq_of_mem h₀, ← Set.insert_sdiff_singleton]
    rw [finsum_mem_insert _ (by simp) (fin.subset Set.sdiff_subset), g₀]; rfl
  refine ⟨x, ?_, complex_of_rooted_direction_system ▸ Set.ncard_sdiff_singleton_lt_of_mem h₀ fin⟩
  by_cases one' : A.card ≤ 1
  · have eval_det_mul_det_mem : ∀ c ∈ ν.N, c.1 = V₀ → c = b := fun c a p => Finset.card_le_one.1 one' _ ((image_mem_of_dual_frames _).2 ⟨a, p⟩) _ extend_rational_matrix_algebra
    have matrix_sequence_hom := Finset.card_le_one.1 (show M.card ≤ 1 by omega)
    have index_mem : ∀ c, c ∈ ν.N \ {b, b'} ↔ c ∈ ν.N ∧ ¬ (c = b ∨ c = b') := fun c => by simp
    refine ⟨⟨ν.N \ {b, b'}, fun j => if (ν.sum_abs_log_finite_places_le j).1 = V₀ then b' else ν.sum_abs_log_finite_places_le j, tr, fun c a => ?_, fun j => ?_,
      fun c a => ?_, fun j a => ?_, fun i j e => ?_, fun j => ?_, ?_⟩⟩
    · obtain ⟨a, a'⟩ := (index_mem c).1 a
      exact (homogeneous_relation_matrix _).2 ⟨ν.on c a, fun p => a' (.inl (eval_det_mul_det_mem c a p))⟩
    · split_ifs with p
      · exact (homogeneous_relation_matrix _).2 ⟨mb', h_ne_zero_16⟩
      · exact (homogeneous_relation_matrix _).2 ⟨ν.coordinate_mem j, p⟩
    · obtain ⟨a, a'⟩ := (index_mem c).1 a
      obtain ⟨c', p, q, r⟩ := ν.pair c a
      refine ⟨c', (index_mem _).2 ⟨p, fun o => a' (only c (ν.on c a) ?_)⟩, q, keep _ _ r⟩
      rcases o with rfl | rfl
      exacts [r, l.trans r]
    · obtain ⟨a, a'⟩ := (index_mem _).1 a
      split_ifs at a a' with p
      exacts [a' (.inr rfl), ν.off j a]
    · dsimp only at e
      split_ifs at e with p q q
      exacts [matrix_sequence_hom _ ((mM _).2 p) _ ((mM _).2 q), (ν.off j (e ▸ bN')).elim, (ν.off i (e ▸ bN')).elim, ν.inj e]
    · split_ifs with p
      exacts [(keep _ _ l.symm).trans ((one _ _ hb p).trans (exists_common_valuation_denominator j)), exists_common_valuation_denominator j]
    · have := Finset.le_card_sdiff {b, b'} ν.N
      have := Finset.card_pair ne
      omega
  · have index_mem : ∀ c, c ∈ ν.N \ A ↔ c ∈ ν.N ∧ c.1 ≠ V₀ := fun c => by simp +contextual [image_mem_of_dual_frames]
    have leibniz_defect_le_1 : M = ∅ := Finset.card_eq_zero.1 (by omega)
    refine ⟨⟨ν.N \ A, ν.sum_abs_log_finite_places_le, tr, fun c a => (homogeneous_relation_matrix _).2 ⟨ν.on c ((index_mem c).1 a).1, ((index_mem c).1 a).2⟩,
      fun j => (homogeneous_relation_matrix _).2 ⟨ν.coordinate_mem j, fun p => by simpa [leibniz_defect_le_1] using (mM j).2 p⟩, fun c a => ?_,
      fun j a => ν.off j ((index_mem _).1 a).1, ν.inj, exists_common_valuation_denominator, ?_⟩⟩
    · obtain ⟨c', p, q, r⟩ := ν.pair c ((index_mem c).1 a).1
      by_cases o : c'.1 = V₀
      · obtain ⟨d, dA, nd⟩ := Finset.exists_mem_ne (not_le.1 one') c'
        obtain ⟨integral_exponent_matrix, d₀⟩ := (image_mem_of_dual_frames d).1 dA
        obtain ⟨d', p', q', r'⟩ := ν.pair d integral_exponent_matrix
        exact ⟨d', (index_mem _).2 ⟨p', fun s => q' (self _ p' _ integral_exponent_matrix s d₀ r')⟩,
          fun e => nd (self _ integral_exponent_matrix _ p d₀ o (r'.symm.trans (e ▸ r.symm))),
          (keep _ _ r').trans ((one _ _ d₀ o).trans (keep _ _ r))⟩
      · exact ⟨c', (index_mem _).2 ⟨p, o⟩, q, keep _ _ r⟩
    · have := Finset.le_card_sdiff A ν.N
      omega

end w_arith.UniformTestBounds
