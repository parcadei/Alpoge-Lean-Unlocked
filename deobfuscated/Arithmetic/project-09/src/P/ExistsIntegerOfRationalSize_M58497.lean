import P.TransferOfSurjectiveReindexing_M42082

noncomputable section

namespace w_arith.SearchHeights_1.subfield_continuity_condition

open MvPolynomial V.SchemeSetting_1 local_valuation_condition_2

theorem countable_mv_polynomial {ι : Type} [Countable ι] : Countable (MvPolynomial ι ℚ) :=
  Cardinal.mk_le_aleph0_iff.1 (MvPolynomial.cardinalMk_le_max.trans
    (max_le (max_le Cardinal.mk_le_aleph0 Cardinal.mk_le_aleph0) le_rfl))

theorem exists_integer_of_rational_size {σ : Type} (g : MvPolynomial σ ℚ) :
    ∃ d : ℤ, d ≠ 0 ∧ ∃ g' : MvPolynomial σ ℤ, map (algebraMap ℤ ℚ) g' = C (d : ℚ) * g := by
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors ℤ)
    (S := ℚ) g.coeffs
  refine ⟨b, nonZeroDivisors.coe_ne_zero b, ?_⟩
  have : C ((b : ℤ) : ℚ) * g ∈ Set.range (map (σ := σ) (algebraMap ℤ ℚ)) := by
    rw [mem_range_map_iff_coeffs_subset]
    intro c hc
    obtain ⟨m, -, rfl⟩ := mem_coeffs_iff.1 hc
    rw [coeff_C_mul]
    by_cases h0 : g.coeff m = 0
    · rw [h0, mul_zero]
      exact ⟨0, map_zero _⟩
    · obtain ⟨y, hy⟩ := hb _ (coeff_mem_coeffs m h0)
      exact ⟨y, by rw [hy, Algebra.smul_def]; rfl⟩
  obtain ⟨g', hg'⟩ := this
  exact ⟨g', hg'⟩

theorem aeval_eq_zero_of_relation_1 {N : ℕ} {η x : ℕ → ℂ} (hB : rooted_direction_relation N η x) (g : MvPolynomial (Fin N) ℚ)
    (hg : aeval (fun i : Fin N => η i) g = 0) : aeval (fun i : Fin N => x i) g = 0 := by
  obtain ⟨d, hd, g', hg'⟩ := exists_integer_of_rational_size g
  have e : ∀ v : Fin N → ℂ, aeval v g' = d * aeval v g := by
    intro v
    rw [← aeval_map_algebraMap (A := ℚ), hg', map_mul, aeval_C]
    simp
  have := hB g' (by rw [e, hg, mul_zero])
  rw [e] at this
  exact (mul_eq_zero.1 this).resolve_left (by exact_mod_cast hd)

theorem algebraic_over_list_adjoin (hC : bombieri_lang_height_bound_2) (T : List ℕ) (η : ℕ → ℂ) (q : Sea_100) (a : ℂ)
    (h : is_search_approximation q a (exists_independent_subfamily_span_eq T η)) :
    IsAlgebraic (Algebra.adjoin ℚ (Set.range fun l : Fin T.length => η (T.get l))) a := by
  set R₀ := Algebra.adjoin ℚ (Set.range fun l : Fin T.length => η (T.get l))
  have hmem : ∀ l, exists_independent_subfamily_span_eq T η l ∈ R₀ := by
    intro l
    by_cases hl : l < T.length
    · have hp : exists_independent_subfamily_span_eq T η l = η (T.get ⟨l, hl⟩) := by simp [exists_independent_subfamily_span_eq, hl]
      rw [hp]
      exact Algebra.subset_adjoin ⟨_, rfl⟩
    · have hp : exists_independent_subfamily_span_eq T η l = 0 := by simp [exists_independent_subfamily_span_eq, hl]
      rw [hp]
      exact R₀.zero_mem
  let v : ℕ → R₀ := fun l => ⟨exists_independent_subfamily_span_eq T η l, hmem l⟩
  have hk : ∀ p : MvPolynomial ℕ ℤ, (Polynomial.aeval a).toRingHom
      (aeval (bound_of_adjoint_spectral_condition Polynomial.X fun l => Polynomial.C (v l)) p) = aeval (bound_of_adjoint_spectral_condition a (exists_independent_subfamily_span_eq T η)) p := by
    intro p
    have hf : (⇑(Polynomial.aeval a).toRingHom ∘ fun l => Polynomial.C (v l)) = exists_independent_subfamily_span_eq T η := by
      funext l
      simp [v]
    rw [map_aeval_1, compose_sequence_extension, hf]
    simp
  refine ⟨aeval (bound_of_adjoint_spectral_condition Polynomial.X fun l => Polynomial.C (v l)) (Sea_100.val (X : ℕ → MvPolynomial ℕ ℤ) q), fun hP => ?_, ?_⟩
  · have := congrArg (fun r => (Polynomial.aeval a).toRingHom (Polynomial.derivative r)) hP
    simp only [derivative_aeval_substitution, hk, map_zero] at this
    apply h.2
    rw [transfer_of_surjective_reindexing hC, derivation_val_eq_aeval_pderiv hC]
    exact this
  · exact (hk _).trans ((transfer_of_surjective_reindexing hC _ q).symm.trans h.1)

theorem finite_search_approximations (hC : bombieri_lang_height_bound_2) (q : Sea_100) (u : ℕ → ℂ) :
    {a | is_search_approximation q a u}.Finite := by
  let P : Polynomial ℂ := aeval (bound_of_adjoint_spectral_condition Polynomial.X fun l => Polynomial.C (u l)) (Sea_100.val (X : ℕ → MvPolynomial ℕ ℤ) q)
  have wed_100 : ∀ a, q.val (bound_of_adjoint_spectral_condition a u) = P.eval a := fun a => by rw [transfer_of_surjective_reindexing hC, eval_aeval_substitution]
  have hd : ∀ a, (q.derivation_complexity_bound 0).val (bound_of_adjoint_spectral_condition a u) = (Polynomial.derivative P).eval a := fun a => by
    rw [transfer_of_surjective_reindexing hC, derivation_val_eq_aeval_pderiv hC, derivative_aeval_substitution, eval_aeval_substitution]
  by_cases hP : P = 0
  · refine Set.finite_empty.subset fun a ha => ?_
    apply ha.2
    rw [hd, hP]
    simp
  · exact (Polynomial.finite_setOfPred_isRoot hP).subset fun a ha => by
      simpa [Polynomial.IsRoot, wed_100] using ha.1

end w_arith.SearchHeights_1.subfield_continuity_condition
