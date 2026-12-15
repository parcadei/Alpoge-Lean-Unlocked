module
public import P.Value_M01369
public import P.NestedAevalEqMapEval_M13499
public import P.WeightedPhaseMem_M37002
public import P.PolynomialRelationOfIndependentSubfami_M33752
public import P.ProductComparisonOfNeZero_M27789

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module AbcStatement_1 Polynomial IntermediateField has_bounded_polynomial_representation.V IntermediateFieldArithmetic
open scoped Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1

variable {s : WeightedBasisData} {d : ℕ} {Ω : Type}

private theorem WeightedLatticeBasis.weighted_basis_change_bound {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {n : ℕ}
    {E : Submodule F K} {Λ : Submodule (𝓞 F) K} {N : InfinitePlace F → K → ℝ} {Q Q' : ℝ} {f : Fin n → K}
    {lam : Fin n → ℝ} (h : WeightedLatticeBasis E Λ N Q f lam) (hQ : Q ≤ Q') (hN : ∀ v x, 0 ≤ N v x) :
    WeightedLatticeBasis E Λ N Q' f lam where
  linearIndependent := h.linearIndependent
  span_eq := h.span_eq
  mem := h.mem
  index := by
    obtain ⟨N₀, h0, hle, hs⟩ := h.index
    exact ⟨N₀, h0, hle.trans hQ, hs⟩
  norm_le := h.norm_le
  coeff_le_valuation_sum v c a := (h.coeff_le_valuation_sum v c a).trans (mul_le_mul_of_nonneg_right hQ (hN v _))

theorem WeightedTranslationFamily.exists_local_height_family (hT : FramePoleHypotheses) (V : WeightedTranslationFamily s d Ω) :
    ∃ W : LocalHeightFamily hT s d Ω, W.toWeightedTranslationFamily = V := by
  classical
  have hg := s.σ.two_le
  have hcov : ∀ o, ∃ G G', (V.X o).labelled_polynomial_condition (V.e o) (V.eq_zero_of_grid_vanishing (s.σ.base 0)) G ∧
      (V.X o).labelled_polynomial_condition (V.e o) (V.eq_zero_of_grid_vanishing (s.σ.base 1)) G' ∧
      (V.X o).field_coordinate_relations (V.e o) (V.eq_zero_of_grid_vanishing (s.σ.base 0)) (V.eq_zero_of_grid_vanishing (s.σ.base 1)) G G' := fun o =>
    ⟨_, _, (V.C o).smooth_coordinates_of_affine_open _, (V.C o).smooth_coordinates_of_affine_open _, (V.C o).covers⟩
  have hdisc : ∀ o, (1 : ℝ) ≤ ((discr (V.X o).F).natAbs : ℝ) := fun o => by
    exact_mod_cast Int.natAbs_pos.2 (discr_ne_zero (V.X o).F)
  have exh_100 : ∀ o, Real.log ((discr (V.X o).F).natAbs : ℝ) ≤ 1 * max 1 (V.J o) := fun o => by
    have h1 := (V.X o).number_field_log_bound_le_size
    have h2 := V.size_le o
    simp only [w_arith.translated_modular_norm.number_field_log_bound] at h1
    rw [Nat.cast_natAbs, one_mul]
    push_cast
    linarith [le_max_right 1 (V.J o)]
  have key : ∀ k : ValuationUnitChart s.σ.g, ∃ (c : ℕ) (f : ∀ o, Fin (two_mul_sub_one_mul_pred s.σ.g k.1) → (V.X o).K)
      (lam : Ω → Fin (two_mul_sub_one_mul_pred s.σ.g k.1) → ℝ) (C : ℝ),
        (∀ a, BoundedNormalizedSections V.X V.J V.e (V.eq_zero_of_grid_vanishing s.σ.subfield_degree_condition_holds_1) k.1 fun o => f o a) ∧ ∀ o,
        WeightedLatticeBasis ((V.X o).exists_etale_factorization_1 k.1) (((V.C o).presentation_relation hT).dis_101 ((V.X o).exists_etale_factorization_1 k.1) k.1)
          (((V.C o).presentation_relation hT).norm s.unimodular_tuple_pair_height_weight k.1) (c * ((discr (V.X o).F).natAbs : ℝ) ^ c) (f o) (lam o) ∧
        ∀ a, 0 < lam o a ∧ |Real.log (lam o a)| ≤ C * V.J o := by
    intro k
    have hk := Finset.mem_Icc.1 k.2
    obtain ⟨b, hb, hbo⟩ := exists_bounded_section_basis hg V.bounded_section_generators hcov (k := k.1) (by omega)
    obtain ⟨c, hc⟩ := LocalFrameFamily.exists_uniform_local_frame_exponent (two_mul_sub_one_mul_pred s.σ.g k.1) d
    have h_le_3980 : s.σ.eight_times_genus_sub_one * s.β.d * (k.1 * s.j_invariant_height_bound) ≤ s.unimodular_tuple_pair_height_weight := by
      have hk' : k.1 ≤ 8 * s.σ.eight_times_genus_sub_one + 2 := by
        unfold ValuativeRankOneBounds.eight_times_genus_sub_one
        omega
      have hF : 0 < Fintype.card (dimension_indexed_polynomial_indices s.σ.g) := Fintype.card_pos
      unfold WeightedBasisData.unimodular_tuple_pair_height_weight WeightedBasisData.scaled_genus_degree_succ
      calc s.σ.eight_times_genus_sub_one * s.β.d * (k.1 * s.j_invariant_height_bound)
          ≤ (s.σ.eight_times_genus_sub_one * s.β.d + 1) * ((8 * s.σ.eight_times_genus_sub_one + 2) * s.j_invariant_height_bound) :=
            Nat.mul_le_mul (Nat.le_succ _) (Nat.mul_le_mul_right _ hk')
        _ ≤ Fintype.card (dimension_indexed_polynomial_indices s.σ.g) * (s.σ.eight_times_genus_sub_one * s.β.d + 1) *
            ((8 * s.σ.eight_times_genus_sub_one + 2) * s.j_invariant_height_bound) := by
          rw [mul_assoc]
          exact Nat.le_mul_of_pos_left _ hF
    obtain ⟨f, lam, P, -, C, -, h⟩ := hc s.polynomial_family_index_1 _ _ s.unimodular_tuple_pair_height_weight k.1 Ω (fun o => (V.X o).F)
      (fun o => (V.X o).K) V.J (fun o => (V.C o).presentation_relation hT) (fun o => (V.X o).exists_etale_factorization_1 k.1) (fun o a => b a o) 1 h_le_3980
      (fun o => (V.X o).finrank_eq) exh_100 (fun o => (V.C o).genus_height_bound_3 hT k.1) (fun o => (hbo o).1)
      (fun o => (hbo o).2) fun c₀ γ _ i => V.frame_product_polynomial_bound hT c₀ hb γ i
    refine ⟨c, f, lam, C, fun a => ⟨fun o => ?_, ?_⟩, fun o => ⟨(h o).1, fun a => ?_⟩⟩
    · rw [← (h o).1.span_eq]
      exact Submodule.subset_span ⟨a, rfl⟩
    · convert sum_mem fun i (_ : i ∈ Finset.univ) => pair_generated_subring.smul_mem_of_projector_data (P a i) (hb i).bounded using 1
      funext o
      rw [(h o).2.1 a, Finset.sum_div]
      simp [Finset.sum_apply, smul_div_assoc]
    · obtain ⟨h1, h2⟩ := (h o).2.2 a
      exact ⟨h1, by rwa [max_eq_right (V.one_le_log_norm_discr_sum o)] at h2⟩
  choose c f lam C noe_100 hlo_102 using key
  refine ⟨{ toWeightedTranslationFamily := V
            f := fun o i => f i.1 o i.2
            lam := fun o i => lam i.1 o i.2
            local_log_height := ∑ k, c k
            eventually_transfer_to_alg_closed_fields := ∑ k, |C k|
            reduced := fun o k => ?_
            bounded := fun i => noe_100 i.1 i.2
            eventually_lambda_pos := fun o i => ((hlo_102 i.1 o).2 i.2).1
            log_lambda_le := fun o i => ?_ }, rfl⟩
  · have hle : c k ≤ ∑ k, c k := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
    refine (hlo_102 k o).1.weighted_basis_change_bound ?_ fun v x => LocalFrameFamily.place_norm_nonneg x
    exact mul_le_mul (by exact_mod_cast hle) (pow_le_pow_right₀ (hdisc o) hle) (by positivity) (by positivity)
  · have hC : C i.1 ≤ ∑ k, |C k| :=
      (le_abs_self _).trans (Finset.single_le_sum (fun k _ => abs_nonneg (C k)) (Finset.mem_univ i.1))
    exact ((hlo_102 i.1 o).2 i.2).2.trans (mul_le_mul_of_nonneg_right hC (zero_le_one.trans (V.one_le_log_norm_discr_sum o)))

end w_arith.scalar_extension_condition_1
