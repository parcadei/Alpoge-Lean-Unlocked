import P.FiberCountRigidity_M46873
import P.TranslatedFrameEstimateOfSeparation_M95150

namespace w_arith.UniformTestBounds
open has_bounded_polynomial_representation.V IsLocalRing IntermediateField Module
open scoped Classical

namespace LocalIntegralBounds
variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K} {x : L}

noncomputable def triv (W : ValuationSubring K) (f : L) : ResidueDerivationData_1 W f where
  t _ := 1
  D := 0
  E _ := 0
  unit _ _ := map_one _
  tangent_finrank_eq_trdeg_of_adjoin_eq_top Q := by simp [PadicComplexValuation.valuation_pow_degree_le_of_total_degree_le]
  closed b _ := by simp [PadicComplexValuation.valuation_pow_degree_le_of_total_degree_le, ValuationExtensionWithFrame.pow_succ_le_sup]

variable [IsAlgClosed K] [Mie_100 K L] [CharZero K] (h : ValuedJoinHypotheses) (hq : ∀ q : ℚ, (q : K) ∈ W)
include h hq

theorem exists_local_uniform_crt (hx : Transcendental K x) (T : Finset K) (hT : 1 < T.card) :
    ∃ (f : L) (S : Finset (PolynomialIdentityWitness L W)), Transcendental K f ∧
      (∀ b, b ∈ S ↔ b.1 ∈ exists_bounded_irreducible_cover W f ∧ ¬ Flat x T b.ring.toSubring) ∧
      (∀ b : PolynomialIdentityWitness L W, b.1 ∈ exists_bounded_irreducible_cover W f → Flat x T b.ring.toSubring → Flat x T (b.exists_column_choice_for_det_product f)) ∧
      (finrank K⟮x⟯ L : ℤ) * (T.card - 1) ≤ ∑ᶠ V ∈ exists_bounded_irreducible_cover W f, (2 * V.g - 2) + S.card := by
  obtain ⟨C, a, c1, c2, curve_point_vanishing_of_fiber_hypotheses, integer_ring_criterion_of_saturation, curve_point_bound_of_auxiliary_bounds⟩ := exists_nearest_predecessor_tree (fun c c' : K => W.valuation (c - c')) T (Finset.card_pos.1 (by omega))
  let z : K → L := fun c => polynomial_expression_bound_map_of_monomials x (a c) (c - a c)
  have ne : ∀ c ∈ C, c - a c ≠ 0 := fun c hc => sub_ne_zero.2 (curve_point_vanishing_of_fiber_hypotheses c hc).2.symm
  have tendsto_padic_of_pow_dvd_sub : ∀ c ∈ C, Transcendental K (z c) := fun c hc => transcendental_linear_fraction hx (ne c hc)
  obtain ⟨f, hf, derivation_coordinate_eq_sum, deriv_eq_sub_base_value⟩ := h.join K L W hq (C.image z) (.image (Finset.card_pos.1 (by omega)) _)
    (Finset.forall_mem_image.2 tendsto_padic_of_pow_dvd_sub)
  have j : ∀ V, V ∈ exists_bounded_irreducible_cover W f ↔ ∃ c ∈ C, TranslatedFrame K V.V (z c) := fun V => by
    rw [derivation_coordinate_eq_sum]; simp [exists_bounded_irreducible_cover]
  have fin := (h.closure K L W hq f hf).1
  choose S hS using exists_exceptional_nonflat_set h hq hx T
  refine ⟨f, fin.toFinset.sigma S, hf, fun b => ?_, fun b hb => ?_, ?_⟩
  · rw [Finset.mem_sigma, fin.mem_toFinset, hS]
  · obtain ⟨c, hc, m⟩ := (j _).1 hb
    exact flat_of_transformed_witness h hq hf b (curve_point_vanishing_of_fiber_hypotheses c hc).1 m (deriv_eq_sub_base_value _ ((h.basic K L W hq).2.2.2.1 b).1 _ (Finset.mem_image_of_mem z hc))
  have e1 : ∀ c ∈ C, (finrank K⟮x⟯ L : ℤ) = ∑ V ∈ fin.toFinset with TranslatedFrame K V.V (z c),
      (finrank (ResidueField W)⟮V.dist_le_of_rare_residue_error (z c)⟯ V.extended_coordinate_values : ℤ) := fun c hc => by
    have s : exists_bounded_irreducible_cover W (z c) = ↑(fin.toFinset.filter fun V => TranslatedFrame K V.V (z c)) := Set.ext fun V => by
      rw [Finset.mem_coe, Finset.mem_filter, fin.mem_toFinset, j]
      exact ⟨fun m => ⟨⟨c, hc, m⟩, m⟩, fun m => m.2⟩
    rw [← adjoin_linear_fraction_eq (a := a c) (ne c hc), ← (h.frame K L W hq _ (tendsto_padic_of_pow_dvd_sub c hc)).1, s, finsum_mem_coe_finset,
      Nat.cast_sum]
  rw [finsum_mem_eq_finite_toFinset_sum _ fin, Finset.card_sigma, Nat.cast_sum, ← Finset.sum_add_distrib, ← c2,
    Nat.cast_add_one, add_sub_cancel_right, mul_comm, ← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_congr rfl e1]
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun V hV => ?_
  rw [← Finset.sum_filter]
  obtain ⟨c, hc⟩ := (j V).1 (fin.mem_toFinset.1 hV)
  have sub := Finset.filter_subset (fun c => TranslatedFrame K V.V (z c)) C
  obtain ⟨c₀, d1, d2, d3⟩ := curve_point_bound_of_auxiliary_bounds _ sub ⟨c, Finset.mem_filter.2 hc⟩
  exact translated_frame_estimate_of_separation h hq V a _ (fun c hc => ⟨c1 (sub hc), (curve_point_vanishing_of_fiber_hypotheses c (sub hc)).1⟩) (fun c hc => (Finset.mem_filter.1 hc).2)
    (fun c hc c' hc' => integer_ring_criterion_of_saturation c (sub hc) c' (sub hc')) d1 d2 d3 (S V) fun P => (hS V P).2

end LocalIntegralBounds
open LocalIntegralBounds

theorem intermediate_valuation_of_valued_join (h : ValuedJoinHypotheses) : intermediate_field_valuation_condition_39 := by
  intro K L _ _ _ _ _ _ W hq m Q hQ
  obtain ⟨x, hx, -⟩ := Mie_100.ex (k := K) (F := L)
  obtain ⟨T₀, H⟩ := h.sum_place_terms_sub_one_le K L x hx
  let T : Finset K := {0, 1} ∪ T₀ ∪ Finset.univ.image fun j => (Q j).ev x
  have hT : 1 < T.card := Finset.one_lt_card.2 ⟨0, by simp [T], 1, by simp [T], zero_ne_one⟩
  obtain ⟨A, hA⟩ := exists_eventual_measure_bound hx T
  have RationalGradedStabilizer : ∀ j, Q j ∈ A := fun j => (hA _).2 (.inr (by simp [T]))
  obtain ⟨f, S, hf, s1, s2, mul_vec_eq_zero_of_det_ne_zero⟩ := exists_local_uniform_crt h hq hx T hT
  rw [(H T A hA).2 fun t ht => by simp [T, ht]] at mul_vec_eq_zero_of_det_ne_zero
  have determinant_product_equations_of_pos := h.transcendental_place_condition K L W hq f hf (triv W f) S fun b hb => ((s1 b).1 hb).1
  have fin := (h.closure K L W hq f hf).1
  have e : ∑ᶠ V ∈ exists_bounded_irreducible_cover W f, (2 * V.g - 2) = 2 * ∑ᶠ V ∈ exists_bounded_irreducible_cover W f, (V.g - 1) := by
    simp only [finsum_mem_eq_finite_toFinset_sum _ fin, Finset.mul_sum, mul_sub, mul_one]
  simp only [triv, map_zero, finsum_zero, zero_add] at determinant_product_equations_of_pos
  have up : ∀ U, UniformSectionFrameBounds W U → ¬ Flat x T U.toSubring → ∀ b : PolynomialIdentityWitness L W, b.1 ∈ exists_bounded_irreducible_cover W f → b.exists_column_choice_for_det_product f = exists_column_choice_for_det_product W f U →
      b ∈ S := fun U hU n b evr_100 blm_100 =>
    (s1 b).2 ⟨evr_100, fun c => n (Flat.mono (h.integral_valuation_test K L W hq f hf U hU).2.2.1 (blm_100 ▸ s2 b evr_100 c))⟩
  obtain ⟨-, -, -, vector_submodule_of_matrix, differential_field_condition_11⟩ := h.basic K L W hq
  have a1 : ∀ P ∈ A, ∃ b ∈ S, b.exists_column_choice_for_det_product f = exists_column_choice_for_det_product W f (exists_etale_factorization_1 W P) := fun P hP => by
    obtain ⟨b, evr_100, blm_100⟩ := (h.uniform_test_bound K L W hq f hf _ (differential_field_condition_11 P).1 ((differential_field_condition_11 P).2 f).1).1
    exact ⟨b, up _ (differential_field_condition_11 P).1 (not_flat_of_exceptional_valuation h hq (Finset.card_pos.1 (by omega)) P ((hA P).1 hP)) b evr_100 blm_100, blm_100⟩
  obtain ⟨inj, N, n1, power_growth_estimate_of_le_pow, polynomial_bound_by_sixth_power, eight_mul_sq_le_add_three_cube⟩ := fiber_count_rigidity S A (fun b => b.exists_column_choice_for_det_product f) (fun P => exists_column_choice_for_det_product W f (exists_etale_factorization_1 W P)) a1 (fun b hb => by
    have n := ((s1 b).1 hb).2
    exact by_contra fun c => n (transformed_witness_equality_criterion h hq hx hf b
      (fun b' evr_100 blm_100 => by_contra fun d => c (.inl ⟨b', up _ (vector_submodule_of_matrix b).1 n b' evr_100 blm_100, d, blm_100⟩))
      fun P p1 p2 => c (.inr ⟨P, (hA P).2 p2, p1⟩))) (by omega)
  choose μ m1 dot_product_singleton_words using fun j => a1 _ (RationalGradedStabilizer j)
  exact ⟨f, ⟨⟨N, μ, hf, fun b hb => ((s1 b).1 (n1 hb)).1, fun j => ((s1 _).1 (m1 j)).1, polynomial_bound_by_sixth_power,
    fun j c => eight_mul_sq_le_add_three_cube _ c _ (RationalGradedStabilizer j) (dot_product_singleton_words j).symm,
    fun j j' c => hQ (inj (RationalGradedStabilizer j) (RationalGradedStabilizer j') ((dot_product_singleton_words j).symm.trans (c ▸ dot_product_singleton_words j'))), dot_product_singleton_words, by omega⟩⟩⟩

end w_arith.UniformTestBounds
