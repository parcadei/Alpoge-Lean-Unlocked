import P.ExistsIterateCloseToConstant_M09754
import P.ExistsComplexHomOfKerEq_M11832
import P.ExistsIntegerOfRationalSize_M58497

noncomputable section

namespace w_arith.SearchHeights_1.mv_polynomial_restriction

open MvPolynomial V.SchemeSetting_1 local_valuation_condition_2 subfield_continuity_condition

theorem _root_.w_arith.SearchHeights_1.mv_polynomial_restriction_holds : mv_polynomial_restriction := by
  intro hC E T hE
  classical
  let J : Ideal (MvPolynomial ℕ ℚ) := Ideal.span
    ((fun c : Sea_100 => map (algebraMap ℤ ℚ) (Sea_100.val (X : ℕ → MvPolynomial ℕ ℤ) c)) '' {c | c ∈ E})
  let ρ : MvPolynomial (Fin T.length) ℚ →ₐ[ℚ] MvPolynomial ℕ ℚ := rename fun l => 2 * T.get l
  let M : Submonoid (MvPolynomial ℕ ℚ) := (nonZeroDivisors (MvPolynomial (Fin T.length) ℚ)).map ρ
  by_cases hd : Disjoint (J : Set (MvPolynomial ℕ ℚ)) M
  · exfalso
    obtain ⟨P, hP, hJP, h_loc_14038⟩ := Ideal.exists_le_prime_disjoint J M hd
    obtain ⟨z, hz⟩ := chart_matrix_kernel_eq P
    have h_loc_6512 : exists_iterate_close_to_constant (fun i => z (2 * i)) (fun i => z (2 * i + 1)) = z := by
      funext i
      simp only [exists_iterate_close_to_constant]
      split_ifs with h <;> congr 1 <;> omega
    refine hE (fun i => z (2 * i)) ⟨fun i => z (2 * i + 1), fun c hc => ?_⟩ ?_
    · rw [h_loc_6512, transfer_of_surjective_reindexing hC, ← aeval_map_algebraMap (A := ℚ), hz]
      exact hJP (Ideal.subset_span ⟨c, hc, rfl⟩)
    · rw [DifferentialCoordinateSystem, algebraicIndependent_iff]
      intro g hg
      have hρ : ρ g ∈ P := (hz _).1 (by rw [aeval_rename]; exact hg)
      by_contra hg0
      exact Set.disjoint_left.1 h_loc_14038 hρ
        (Submonoid.mem_map.2 ⟨g, mem_nonZeroDivisors_of_ne_zero hg0, rfl⟩)
  · rw [Set.not_disjoint_iff] at hd
    obtain ⟨a, blo_104, ha⟩ := hd
    obtain ⟨g, hg0, rfl⟩ := Submonoid.mem_map.1 ha
    obtain ⟨d, has_matrix_derivative_at_ratio, g', hg'⟩ := exists_integer_of_rational_size g
    obtain ⟨D, hD, -⟩ := (hC [] []).2.2.2.2.2.2 (rename Fin.val g')
    refine ⟨D, ?_, ?_⟩
    · have h_loc_24996 : (exists_independent_subfamily_span_eq (List.range T.length) (X : ℕ → MvPolynomial ℕ ℤ) ∘
          (Fin.val : Fin T.length → ℕ)) = X ∘ (Fin.val : Fin T.length → ℕ) := by
        funext l
        simp [exists_independent_subfamily_span_eq, l.2]
      rw [transfer_of_surjective_reindexing hC, hD, aeval_rename, h_loc_24996, ← aeval_rename, aeval_X_left_apply]
      intro h
      have h₀ : g' = 0 := rename_injective _ Fin.val_injective (h.trans (map_zero _).symm)
      rw [h₀, map_zero] at hg'
      rcases mul_eq_zero.1 hg'.symm with h | h
      · exact has_matrix_derivative_at_ratio (by exact_mod_cast C_eq_zero.1 h)
      · exact nonZeroDivisors.ne_zero hg0 h
    · rintro x ⟨y, hy⟩
      have hJ₀ : J ≤ RingHom.ker (aeval (exists_iterate_close_to_constant x y) : MvPolynomial ℕ ℚ →ₐ[ℚ] ℂ).toRingHom := by
        rw [Ideal.span_le]
        rintro _ ⟨c, hc, rfl⟩
        simp only [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          aeval_map_algebraMap]
        rw [← transfer_of_surjective_reindexing hC]
        exact hy c hc
      have h₁ : aeval (exists_iterate_close_to_constant x y) (ρ g) = 0 := hJ₀ blo_104
      have h_loc_24996 : (exists_iterate_close_to_constant x y ∘ fun l : Fin T.length => 2 * T.get l) = fun l => x (T.get l) := by
        funext l
        simp [exists_iterate_close_to_constant]
      rw [aeval_rename, h_loc_24996] at h₁
      have h_loc_21537 : (exists_independent_subfamily_span_eq T x ∘ Fin.val : Fin T.length → ℂ) = fun l => x (T.get l) := by
        funext l
        simp [exists_independent_subfamily_span_eq]
      rw [transfer_of_surjective_reindexing hC, hD, aeval_rename, h_loc_21537, ← aeval_map_algebraMap (A := ℚ), hg', map_mul, h₁,
        mul_zero]

end w_arith.SearchHeights_1.mv_polynomial_restriction
