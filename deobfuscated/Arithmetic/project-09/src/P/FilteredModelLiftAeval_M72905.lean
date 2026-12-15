import P.ExistsComplexHomOfKerEq_M11832
import P.ExistsIntegerOfRationalSize_M58497

noncomputable section

namespace w_arith.SearchHeights_1.subfield_continuity_condition

open MvPolynomial V.SchemeSetting_1 local_valuation_condition_2

theorem filtered_model_lift_aeval (hC : bombieri_lang_height_bound_2) {N : ℕ} {T : List ℕ} {Q : List Sea_100}
    (h_le_5949 : ∀ i ∈ T, i < N) {η x : ℕ → ℂ} (hx : DifferentialCoordinateSystem T x) (hR : OrderedRootData N T Q η)
    (hB : rooted_direction_relation N η x) (g : MvPolynomial (Fin N) ℚ) (hg : aeval (fun i : Fin N => x i) g = 0) :
    aeval (fun i : Fin N => η i) g = 0 := by
  by_contra hw
  set R₀ := Algebra.adjoin ℚ (Set.range fun l : Fin T.length => η (T.get l))
  have halg : ∀ i < N, IsAlgebraic R₀ (η i) := by
    intro i hi
    by_cases h_mem_2404 : i ∈ T
    · have h₁ : η i = η (T.get ⟨T.idxOf i, List.idxOf_lt_length_iff.2 h_mem_2404⟩) := by
        rw [List.idxOf_get]
      have h₂ : η i ∈ R₀ := h₁ ▸ Algebra.subset_adjoin ⟨_, rfl⟩
      exact isAlgebraic_algebraMap (R := R₀) (A := ℂ) ⟨η i, h₂⟩
    · exact algebraic_over_list_adjoin hC T η _ _ ((hR i hi).resolve_left h_mem_2404)
  have hS : ∀ g : MvPolynomial (Fin N) ℚ,
      aeval (fun i : Fin N => η i) g ∈ Subalgebra.algebraicClosure R₀ ℂ := by
    intro g
    induction g using MvPolynomial.induction_on with
    | C r =>
      rw [aeval_C, IsScalarTower.algebraMap_apply ℚ R₀ ℂ]
      exact Subalgebra.algebraMap_mem _ _
    | add p q hp hq => simpa using add_mem hp hq
    | mul_X p j hp =>
      simpa using mul_mem hp ((Subalgebra.mem_algebraicClosure R₀ ℂ).2 (halg j j.2))
  obtain ⟨q, tan_101, hq⟩ := ((Subalgebra.mem_algebraicClosure R₀ ℂ).1 (hS g)).exists_nonzero_coeff_and_aeval_eq_zero
    (mem_nonZeroDivisors_of_ne_zero hw)
  have hsurj : ∀ c : R₀, ∃ h : MvPolynomial (Fin T.length) ℚ,
      aeval (fun l => η (T.get l)) h = c := by
    intro c
    have h₂ : (c : ℂ) ∈ (aeval fun l : Fin T.length => η (T.get l) :
        MvPolynomial (Fin T.length) ℚ →ₐ[ℚ] ℂ).range := by
      rw [← Algebra.adjoin_range_eq_range_aeval]
      exact c.2
    obtain ⟨h, hh⟩ := h₂
    exact ⟨h, hh⟩
  choose G hG using hsurj
  let ι : Fin T.length → Fin N := fun l => ⟨T.get l, h_le_5949 _ (List.get_mem _ _)⟩
  let H : MvPolynomial (Fin N) ℚ :=
    ∑ j ∈ Finset.range (q.natDegree + 1), rename ι (G (q.coeff j)) * g ^ j
  have hG' : ∀ c, aeval ((fun i : Fin N => η i) ∘ ι) (G c) = c := hG
  have hH : aeval (fun i : Fin N => η i) H = 0 := by
    rw [Polynomial.aeval_eq_sum_range] at hq
    simp only [H, map_sum, map_mul, map_pow, aeval_rename, hG']
    simpa [Algebra.smul_def] using hq
  have hx₀ := aeval_eq_zero_of_relation_1 hB H hH
  simp only [H, map_sum, map_mul, map_pow, aeval_rename, hg] at hx₀
  simp only [Finset.sum_range_succ', pow_succ, mul_zero, Finset.sum_const_zero, zero_add, pow_zero,
    mul_one] at hx₀
  have hG₀ : G (q.coeff 0) = 0 := (algebraicIndependent_iff.1 hx) _ hx₀
  apply tan_101
  have := hG (q.coeff 0)
  rw [hG₀, map_zero] at this
  exact Subtype.ext this.symm

theorem _root_.w_arith.SearchHeights_1.subfield_continuity_holds : subfield_continuity_condition := by
  intro hC N T Q h_le_5949
  classical
  refine ⟨?_, fun η x hx hR hB => ?_⟩
  · by_cases hex : ∃ h_loc_230, DifferentialCoordinateSystem T h_loc_230 ∧ OrderedRootData N T Q h_loc_230
    swap
    · exact ⟨∅, fun η hη hr => (hex ⟨η, hη, hr⟩).elim⟩
    obtain ⟨h_loc_230, parameter_pos_1, -⟩ := hex
    let t₀ : Fin T.length → ℂ := fun l => h_loc_230 (T.get l)
    let u₀ : ℕ → ℂ := fun l => if h : l < T.length then t₀ ⟨l, h⟩ else 0
    let S : Fin N → Set ℂ := fun i => Set.range t₀ ∪ {a | is_search_approximation (Q.getD i []) a u₀}
    have hS : ∀ i, (S i).Finite := fun i => (Set.finite_range t₀).union (finite_search_approximations hC _ _)
    let e : (Fin N → ℂ) → ℕ → ℂ := fun v i => if h : i < N then v ⟨i, h⟩ else 0
    have int_109 := (Set.Finite.pi (t := S) hS).image e
    refine ⟨int_109.toFinset, fun η hη hr => ?_⟩
    have := countable_mv_polynomial (ι := Fin T.length)
    obtain ⟨σ, hσ⟩ := exists_complex_hom_of_ker_eq
      (aeval fun l : Fin T.length => η (T.get l) : MvPolynomial _ ℚ →ₐ[ℚ] ℂ).toRingHom
      (aeval t₀ : MvPolynomial _ ℚ →ₐ[ℚ] ℂ).toRingHom (by
        ext g
        simp only [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        constructor <;> intro h
        · rw [(injective_iff_map_eq_zero _).1 hη g h, map_zero]
        · rw [(injective_iff_map_eq_zero _).1 parameter_pos_1 g h, map_zero])
    have h_loc_23734 : ∀ l, σ (η (T.get l)) = t₀ l := fun l => by simpa using hσ (X l)
    have h_mem_2091 : ⇑σ ∘ exists_independent_subfamily_span_eq T η = u₀ := by
      rw [comp_select_coordinates _ (map_zero σ)]
      funext l
      by_cases h : l < T.length
      · simp [exists_independent_subfamily_span_eq, u₀, h, ← h_loc_23734 ⟨l, h⟩]
      · simp [exists_independent_subfamily_span_eq, u₀, h]
    have he : ∀ i : Fin N, e (fun i => σ (η i)) i = σ (η i) := fun i => by simp [e]
    have hrel : ∀ f : MvPolynomial (Fin N) ℤ,
        aeval (fun i : Fin N => e (fun i => σ (η i)) i) f = σ (aeval (fun i : Fin N => η i) f) := by
      intro f
      have h_loc_24996 : (fun i : Fin N => e (fun i => σ (η i)) i) = ⇑σ ∘ fun i : Fin N => η i := funext he
      rw [h_loc_24996, map_aeval_1]
    refine ⟨e fun i => σ (η i), int_109.mem_toFinset.2 ⟨fun i => σ (η i), fun i _ => ?_, rfl⟩,
      fun f hf => ?_, fun f hf => ?_⟩
    · by_cases h_mem_2404 : (i : ℕ) ∈ T
      · refine Or.inl ⟨⟨T.idxOf (i : ℕ), List.idxOf_lt_length_iff.2 h_mem_2404⟩, ?_⟩
        rw [← h_loc_23734, List.idxOf_get]
      · refine Or.inr ?_
        obtain ⟨h₁, h₂⟩ := (hr i i.2).resolve_left h_mem_2404
        have key : ∀ p : Sea_100, p.val (bound_of_adjoint_spectral_condition (σ (η i)) u₀) = σ (p.val (bound_of_adjoint_spectral_condition (η i) (exists_independent_subfamily_span_eq T η))) := by
          intro p
          rw [transfer_of_surjective_reindexing hC (bound_of_adjoint_spectral_condition (σ (η i)) u₀), transfer_of_surjective_reindexing hC (bound_of_adjoint_spectral_condition (η i) (exists_independent_subfamily_span_eq T η)),
            map_aeval_1, compose_sequence_extension, h_mem_2091]
        exact ⟨by rw [key, h₁, map_zero], by rw [key]; exact (map_ne_zero σ).2 h₂⟩
    · rw [hrel, hf, map_zero]
    · rw [hrel] at hf
      exact (map_eq_zero_iff σ σ.injective).1 hf
  · have exists_det_difference_representation : RingHom.ker (aeval (fun i : Fin N => η i) : MvPolynomial (Fin N) ℚ →ₐ[ℚ] ℂ).toRingHom =
        RingHom.ker (aeval fun i : Fin N => x i : MvPolynomial (Fin N) ℚ →ₐ[ℚ] ℂ).toRingHom := by
      ext g
      simp only [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      exact ⟨aeval_eq_zero_of_relation_1 hB g, filtered_model_lift_aeval hC h_le_5949 hx hR hB g⟩
    have := countable_mv_polynomial (ι := Fin N)
    obtain ⟨σ, hσ⟩ := exists_complex_hom_of_ker_eq _ _ exists_det_difference_representation
    exact ⟨σ, fun i hi => by simpa using hσ (X ⟨i, hi⟩)⟩

end w_arith.SearchHeights_1.subfield_continuity_condition
