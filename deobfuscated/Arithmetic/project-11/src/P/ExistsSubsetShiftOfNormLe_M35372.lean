import P.GeometricSumBound_M27105
import P.HeightAddNaturalLe_M80029

noncomputable section

namespace ExplicitBounds_1.Curves_1

open NumberField Polynomial Module Ari_102 w_arith w_arith.D

section
variable {F : Type} [Field F] [NumberField F]

private theorem card_infinite_places_le : Fintype.card (InfinitePlace F) ≤ finrank ℚ F := by
  rw [← Embeddings.card F ℂ]
  exact Fintype.card_le_of_surjective InfinitePlace.mk fun w => ⟨w.embedding, w.mk_embedding⟩

private theorem card_small_translates_le_one (w : InfinitePlace F) (u : F) (s : Finset ℕ) :
    (s.filter fun j : ℕ => w (u + j) < 1 / 2).card ≤ 1 := by
  refine Finset.card_le_one.2 fun j₁ h₁ j₂ h₂ => ?_
  rw [Finset.mem_filter, ← w.norm_embedding_eq] at h₁ h₂
  have h : |(j₁ : ℝ) - j₂| < 1 := by
    have e : (((j₁ : ℝ) - j₂ : ℝ) : ℂ) = w.embedding (u + j₁) - w.embedding (u + j₂) := by
      simp
    rw [← Real.norm_eq_abs, ← Complex.norm_real, e]
    exact (norm_sub_le _ _).trans_lt (by linarith [h₁.2, h₂.2])
  rcases abs_sub_lt_iff.1 h with ⟨h1, h2⟩
  have evr_100 : j₁ < j₂ + 1 := by exact_mod_cast (by linarith : (j₁ : ℝ) < j₂ + 1)
  have blm_100 : j₂ < j₁ + 1 := by exact_mod_cast (by linarith : (j₂ : ℝ) < j₁ + 1)
  omega

theorem exists_subset_shift_of_norm_le (u : F) (q : F[X]) (hq : q ≠ 0) :
    ∃ j : ℕ, j ≤ finrank ℚ F + q.natDegree ∧ q.eval (-(j : F)) ≠ 0 ∧
      ∀ w : InfinitePlace F, 1 / 2 ≤ w (u + j) := by
  classical
  set S := Finset.range (finrank ℚ F + q.natDegree + 1)
  set B₁ := Finset.univ.biUnion fun w : InfinitePlace F => S.filter fun j : ℕ => w (u + j) < 1 / 2
  set B₂ := S.filter fun j : ℕ => q.eval (-(j : F)) = 0
  have h₁ : B₁.card ≤ finrank ℚ F :=
    (Finset.card_biUnion_le_card_mul _ _ 1 fun w _ => card_small_translates_le_one w u S).trans <| by
      simpa using card_infinite_places_le (F := F)
  have h₂ : B₂.card ≤ q.natDegree := by
    refine le_trans ?_ ((Multiset.toFinset_card_le q.roots).trans (card_roots' q))
    refine Finset.card_le_card_of_injOn (fun j : ℕ => -(j : F)) (fun j hj => ?_) fun _ _ _ _ h => ?_
    · simpa [B₂, mem_roots hq] using (Finset.mem_filter.1 hj).2
    · simpa using h
  obtain ⟨j, h_mem_2158, h_le_4432⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := B₁ ∪ B₂) (t := S) <| by
    rw [Finset.card_range]
    exact (Finset.card_union_le _ _).trans_lt (by omega)
  rw [Finset.mem_union, not_or] at h_le_4432
  refine ⟨j, Nat.lt_succ_iff.1 (Finset.mem_range.1 h_mem_2158),
    fun h0 => h_le_4432.2 (Finset.mem_filter.2 ⟨h_mem_2158, h0⟩), fun w => not_lt.1 fun hlt => ?_⟩
  exact h_le_4432.1 (Finset.mem_biUnion.2 ⟨w, Finset.mem_univ _, Finset.mem_filter.2 ⟨h_mem_2158, hlt⟩⟩)

theorem log_house_bound_of_integral_extension {a N d : ℕ} (hd : finrank ℚ F = d)
    {rational_matrix_algebra_extension_condition : (MvPolynomial (Fin 2) (𝓞 F))[X]} (hG : WeightedHomogeneousMonic a N rational_matrix_algebra_extension_condition) {L : ℝ} (hL : 0 ≤ L)
    (h_loc_23519 : ∀ i e, Real.log (max 1 (house (((rational_matrix_algebra_extension_condition.coeff i).coeff e : 𝓞 F) : F))) ≤ L)
    (hDL : ∀ i e, Real.log (max 1 (house ((((derivative rational_matrix_algebra_extension_condition).coeff i).coeff e : 𝓞 F) : F))) ≤ L)
    (hei_103 : MvPolynomial.eval ![0, 1] (exists_residue_specialization (map_integral_polynomial rational_matrix_algebra_extension_condition) (derivative (map_integral_polynomial rational_matrix_algebra_extension_condition))) ≠ 0)
    {t : F} (hz : MvPolynomial.eval ![1, t] (exists_residue_specialization (map_integral_polynomial rational_matrix_algebra_extension_condition) (derivative (map_integral_polynomial rational_matrix_algebra_extension_condition))) =
      0)
    (hw : ∀ w : InfinitePlace F, w t ≤ 2) : AbcStatement_1.ht t ≤ auxiliary_degree_bound_2 a N d * (1 + L) +
      Real.log 2 := by
  have is_unit_of_matrix_base_change : MvPolynomial.map (algebraMap (𝓞 F) F) (bivariate_eliminant rational_matrix_algebra_extension_condition (derivative rational_matrix_algebra_extension_condition)) =
      exists_residue_specialization (map_integral_polynomial rational_matrix_algebra_extension_condition) (derivative (map_integral_polynomial rational_matrix_algebra_extension_condition)) := by
    rw [derivative_map]
    exact ExplicitBounds_1.map_norm_adjoin_root_1 (MvPolynomial.map (algebraMap (𝓞 F) F)) hG.monic (derivative rational_matrix_algebra_extension_condition)
  have h_loc_577 := resultant_derivative_homogeneous (singular_etale_chart_of_integral_map hG)
  have hh : (bivariate_eliminant rational_matrix_algebra_extension_condition (derivative rational_matrix_algebra_extension_condition)).IsHomogeneous (N * (a * (N - 1))) :=
    homogeneous_of_map_homogeneous RingOfIntegers.coe_injective (by rw [is_unit_of_matrix_base_change]; exact h_loc_577)
  set P := MvPolynomial.aeval (![1, X] : Fin 2 → (𝓞 F)[X]) (bivariate_eliminant rational_matrix_algebra_extension_condition (derivative rational_matrix_algebra_extension_condition))
  have h_loc_11712 : Polynomial.aeval t P = 0 := by rw [aeval_bivariate_specialization, is_unit_of_matrix_base_change]; exact hz
  have htop : P.coeff (N * (a * (N - 1))) ≠ 0 := by
    intro h0
    apply hei_103
    rw [eval_zero_one_eq_top_coeff h_loc_577, ← is_unit_of_matrix_base_change, ← map_atlas_endomorphism, coeff_map]
    exact (congrArg (algebraMap (𝓞 F) F) h0).trans (map_zero _)
  have hc0 : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 fun h => htop (by rw [h, coeff_zero])
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 (isIntegral_leadingCoeff_smul P t h_loc_11712)
  rw [Algebra.smul_def] at hy
  have hlc : translated_modular_norm.lie_hom_of_commutator P.leadingCoeff ≤ auxiliary_degree_bound_2 a N d * (1 + L) := by
    obtain h | ⟨e, he⟩ := homogeneous_specialization_coeff hh P.natDegree
    · exact absurd h hc0
    · unfold translated_modular_norm.lie_hom_of_commutator
      rw [leadingCoeff, show P.coeff P.natDegree = _ from he]
      exact number_field_monic_polynomial_bound a N d F hd rational_matrix_algebra_extension_condition (derivative rational_matrix_algebra_extension_condition) L hL hG
        ((natDegree_derivative_le _).trans (by rw [hG.natDegree_eq]; omega))
        (fun i => (derivative_coeff_homogeneous hG i).totalDegree_le.trans
          ((Nat.sub_le _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _)))) h_loc_23519 hDL e
  linarith [height_bound_of_integral_multiple hc0 hy hw]

end

end ExplicitBounds_1.Curves_1
