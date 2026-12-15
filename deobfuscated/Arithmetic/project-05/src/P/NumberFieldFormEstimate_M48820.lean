import P.ExplicitInequalities_M68327
import P.FgAdjoinAndIsTranscendenceBasis_M19469

noncomputable section
namespace w_arith.witt_homogeneous_certificate
open NumberFieldPolynomials_2 AbcStatement_1 NumberField Height MvPolynomial Module V V.ValuationIntegralityCriterion V.ValuationIntegralityCriterion.Fra_100

theorem number_field_form_estimate : degree_error_bound_of_admissible := by
  intro 𝒟 err h_le_6571 S lead M ε hε
  classical
  obtain ⟨G₀, hG₀⟩ := h_le_6571 M.P
    {k : S.Frame // (∀ i, exists_embedding_tensor_retraction M k i ≠ 0) ∧ M.P.der_117 (exists_embedding_tensor_retraction M k) ≠ 0} (fun k => exists_embedding_tensor_retraction M k.1)
    (fun k => k.2.1) (fun k => k.2.2) ε hε
  refine ⟨G₀ ∪ Finset.univ.image (fun l => (M.X l)⁻¹) ∪
    Finset.univ.image (fun p : Fin M.P.n × (S.σ ⊕ S.ν) => M.P.aev_100 p.1 (M.X p.2)) ∪
    Finset.univ.image (fun p : S.Frame × Fin M.P.n => (exists_embedding_tensor_retraction M p.1 p.2)⁻¹), fun d hd => ?_⟩
  obtain ⟨C, hC⟩ := hG₀ d hd
  refine ⟨C, ?_⟩
  intro F _ _ h_loc_10630 x v z hx _ hG hq hX a b ha hb
  have h_loc_5661 : ∀ l, has_value_at z (M.X l) (x l) := hX
  have hinv : ∀ l, (M.X l)⁻¹ ∈ z.A := fun l => hG _ (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ l)))))
  have h_mem_1793 : ∀ j l, M.P.aev_100 j (M.X l) ∈ z.A := fun j l => hG _ (Finset.mem_union_left _
    (Finset.mem_union_right _ (Finset.mem_image_of_mem
      (fun p : Fin M.P.n × (S.σ ⊕ S.ν) => M.P.aev_100 p.1 (M.X p.2)) (Finset.mem_univ (j, l)))))
  have hUinv : ∀ k i, (exists_embedding_tensor_retraction M k i)⁻¹ ∈ z.A := fun k i => hG _ (Finset.mem_union_right _
    (Finset.mem_image_of_mem (fun p : S.Frame × Fin M.P.n => (exists_embedding_tensor_retraction M p.1 p.2)⁻¹) (Finset.mem_univ (k, i))))
  have has_deriv_at_radial_eval : ∀ j l, has_value_at z (M.P.aev_100 j (M.X l)) (v (M.free j).1 l) := by
    intro j
    have hw : (fun l => z.φ ⟨_, h_mem_1793 j l⟩) = v (M.free j).1 := by
      refine tangent_vector_unique S hx _ _ (fun t => ?_) (fun i => ?_)
      · have e := M.dual j t
        by_cases h : (M.free j).1 = t
        · rw [if_pos h] at e
          have e' : (⟨_, h_mem_1793 j (.inl t)⟩ : z.A) = 1 := Subtype.ext e
          simp only [e', map_one, if_pos h]
        · rw [if_neg h] at e
          have e' : (⟨_, h_mem_1793 j (.inl t)⟩ : z.A) = 0 := Subtype.ext e
          simp only [e', map_zero, if_neg h]
      · have wed_100 := has_value_at.pol_100 Finset.univ fun l =>
          (has_value_at.aeval h_loc_5661 (pderiv l (S.ρ i))).mul (has_value_at.weight_parity_of_finite_steps (z := z) ⟨_, h_mem_1793 j l⟩)
        rw [← derivation_mv_polynomial_aeval, M.zero i, map_zero] at wed_100
        rw [← wed_100.integral_frame_root_estimate]
        exact Finset.sum_congr rfl fun l _ => mul_comm _ _
    exact fun l => ⟨h_mem_1793 j l, congrFun hw l⟩
  have hU : ∀ k i, has_value_at z (exists_embedding_tensor_retraction M k i) (S.triple_frame_value lead x k (M.free i)) := by
    intro k i
    simp only [exists_embedding_tensor_retraction, System.triple_frame_value, div_eq_mul_inv]
    exact ((h_loc_5661 _).mul ((h_loc_5661 _).exi_104 (hinv _))).add (has_value_at.natCast _)
  have blo_104 : ∀ k, has_value_at z (M.P.der_117 (exists_embedding_tensor_retraction M k)) (S.evaluate_indexed_coordinates lead x v k) := by
    intro k
    have h := has_value_at.det (z := z) (M := Matrix.of fun i j => M.P.aev_100 j (exists_embedding_tensor_retraction M k i) / exists_embedding_tensor_retraction M k i)
      fun i j => derivation_inverse_quotient_value (M.P.aev_100 j) (k.2.2 (M.free i) : ℕ) (h_loc_5661 _) (h_loc_5661 _) (hinv _) (has_deriv_at_radial_eval j _)
        (has_deriv_at_radial_eval j _) (hUinv k i)
    refine h.has_value_at_congr ?_
    rw [System.evaluate_indexed_coordinates, ← Matrix.det_submatrix_equiv_self M.free, ← Matrix.det_transpose]
    rfl
  have h_ne_zero_1097 : ∀ k, (S.evaluate_indexed_coordinates lead x v k ≠ 0 ∧ ∀ t, S.triple_frame_value lead x k t ≠ 0) →
      (∀ i, exists_embedding_tensor_retraction M k i ≠ 0) ∧ M.P.der_117 (exists_embedding_tensor_retraction M k) ≠ 0 := by
    rintro k ⟨hj, hu⟩
    refine ⟨fun i h0 => hu (M.free i) ?_, fun h0 => hj ?_⟩
    · have h := hU k i
      rw [h0] at h
      exact h.integral_frame_root_estimate
    · have h := blo_104 k
      rw [h0] at h
      exact h.integral_frame_root_estimate
  have key := hC F h_loc_10630 z (fun g hg => hG g (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_left _ hg)))) hq (fun w => ⟨a w, h_ne_zero_1097 _ (ha w)⟩) (fun w => ⟨b w, h_ne_zero_1097 _ (hb w)⟩)
  refine le_trans (le_of_eq ?_) key
  unfold adelic_height
  refine congrArg₂ HAdd.hAdd ?_ ?_
  · exact Finset.sum_congr rfl fun w _ => by dsimp only; rw [(blo_104 (a w)).transfer_of_surjective_reindexing]
  · refine finsum_congr fun w => ?_
    dsimp only
    have hiff : (∃ t, w (S.triple_frame_value lead x (b w) t) ≠ 1) ↔ ∃ i, w (z.val (exists_embedding_tensor_retraction M (b w) i)) ≠ 1 := by
      have wed_100 : ∀ i, z.val (exists_embedding_tensor_retraction M (b w) i) = S.triple_frame_value lead x (b w) (M.free i) := fun i => (hU (b w) i).transfer_of_surjective_reindexing
      simp only [wed_100]
      exact ⟨fun ⟨t, h⟩ => ⟨M.free.symm t, by simpa using h⟩, fun ⟨i, h⟩ => ⟨_, h⟩⟩
    rw [(blo_104 (b w)).transfer_of_surjective_reindexing]
    by_cases h : ∃ t, w (S.triple_frame_value lead x (b w) t) ≠ 1
    · rw [if_pos h, if_pos (hiff.1 h)]
    · rw [if_neg h, if_neg (mt hiff.2 h)]

end w_arith.witt_homogeneous_certificate
