module
public import P.MulMonoMemSpan_M43297

@[expose] public section

noncomputable section
namespace w_arith.number_field_absolute_value_condition_33
open MvPolynomial w_arith.V.EffectiveForm_1 w_arith.number_field_absolute_value_condition_33.Order

theorem integral_field_extension_bound : lift_integrality_of_modulus_approximation := by
  intro hTR G G' hL hS hK E g z D O hz hD hD0 hO hint
  classical
  have hG : Num_100 G := hL.1
  have h_mem_1466 := hS.1.1
  have hR := hS.1.2.1
  have hg : 0 < g := by
    rcases Nat.eq_zero_or_pos g with rfl | h
    · obtain ⟨a, -, h1⟩ := (mem_iff_exists_rat_adjoin_sum hO).mp O.one_mem
      simp at h1
    · exact h
  have h_loc_8439 := hz.2.2 ⟨0, hg⟩
  have h_loc_24887 : ∀ i, Alg_102 (G g) E.y (E.y i) := (h_mem_1466 E g _ _ h_loc_8439 h_loc_8439).2.2.2.2.1
  have hle : ∀ i k, i ≤ k → G^[i] g ≤ G^[k] g := fun i k hik => hG.iterate_le_size_add_mul hik le_rfl
  obtain ⟨j, hjs, blo_104⟩ := integral_model_of_common_modulus E hTR hG hS hK hz hD hD0 hO hint
  have has_matrix_derivative_at_ratio : aeval E.y D ≠ 0 := by
    intro h
    apply hD0
    have h' : aeval E.y (map (algebraMap ℤ ℚ) D) = 0 := by
      rw [aeval_map_algebraMap (R := ℤ) (A := ℚ)]; exact h
    have h0 := (algebraicIndependent_iff.mp E.indep) _ h'
    exact map_injective _ (algebraMap ℤ ℚ).injective_int (by rw [h0, map_zero])
  have h_loc_23334 : aeval E.y D ∈ O := by simpa using hint 1 (one_mem _) isIntegral_one
  have hds : Alg_102 (G^[13] g) E.y (aeval E.y D) :=
    alg_111 (alg_of_size_normalized_eval hR E h_loc_24887 (effective_form_bound_mono hD (hle 0 1 (by norm_num)))) (hle 2 13 (by norm_num))
  obtain ⟨w, hws, h_loc_22753⟩ := span_coordinate_bound E hG hS hK (s := G^[13] g) hO has_matrix_derivative_at_ratio
    (J := {x | x ∈ O ∧ ∃ n : ℕ, ∃ y ∈ O, x ^ n = aeval E.y D * y}) blo_104 ⟨h_loc_23334, 1, 1, O.one_mem, by simp⟩
    (fun x hx => hx.1) (hg.trans_le (hle 0 13 (by norm_num))) (hz.1.trans (hle 0 13 (by norm_num)))
    (hle 0 13 (by norm_num)) (hle 9 13 (by norm_num))
    (fun k => alg_111 (hz.2.2 k) (hle 0 13 (by norm_num))) hjs hds
  have hn : G (G^[3] (G^[13] g)) ≤ G' g := hL.le (i := 17) (le_of_eq rfl) (by norm_num)
  have h0 : Alg_102 (G' g) E.y (0 : E.K) := by
    have h := (h_mem_1466 E g _ _ h_loc_8439 h_loc_8439).2.2.2.2.2 0 (by simp)
    simpa using alg_111 h (hL.le (i := 1) le_rfl (by norm_num))
  refine ⟨fun r => if h : (r : ℕ) < G (G^[3] (G^[13] g)) then w ⟨r, h⟩ else 0, ⟨?_, by simp, ?_⟩, ?_⟩
  · exact hz.1.trans (hL.le (i := 0) le_rfl (by norm_num))
  · intro r
    dsimp only
    split_ifs with h
    · exact alg_111 (hws _) (hL.le (i := 23) (le_of_eq rfl) (by norm_num))
    · exact h0
  · rw [← h_loc_22753]
    congr 1
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨r, rfl⟩
      dsimp only
      split_ifs with h
      · exact Submodule.subset_span ⟨_, rfl⟩
      · exact zero_mem _
    · rw [Submodule.span_le]
      rintro _ ⟨r, rfl⟩
      refine Submodule.subset_span ⟨⟨r, r.2.trans_le hn⟩, ?_⟩
      dsimp only
      split_ifs with h
      · rfl
      · exact absurd r.2 h

end w_arith.number_field_absolute_value_condition_33
