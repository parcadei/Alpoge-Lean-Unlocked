import P.TransferOfSurjectiveReindexing_M42082

noncomputable section

namespace w_arith.SearchHeights_1.local_valuation_condition_2

open MvPolynomial V.SchemeSetting_1

theorem local_implicit_function_estimate {n : ℕ} (p : MvPolynomial ℕ ℤ) (w : ℕ → ℂ) (a : ℂ)
    (u : ℕ → MvPowerSeries (Fin n) ℂ)
    (hu : ∀ l, u l - MvPowerSeries.C (w l) ∈ Ideal.span (Set.range MvPowerSeries.X))
    (h₀ : aeval (bound_of_adjoint_spectral_condition a w) p = 0) (h₁ : aeval (bound_of_adjoint_spectral_condition a w) (pderiv 0 p) ≠ 0) :
    ∃ b : MvPowerSeries (Fin n) ℂ, aeval (bound_of_adjoint_spectral_condition b u) p = 0 ∧ MvPowerSeries.constantCoeff b = a := by
  set I : Ideal (MvPowerSeries (Fin n) ℂ) := Ideal.span (Set.range MvPowerSeries.X)
  have hI : ∀ c ∈ I, MvPowerSeries.constantCoeff c = 0 := by
    intro c hc
    refine (Ideal.span_le (I := RingHom.ker MvPowerSeries.constantCoeff)).2 ?_ hc
    rintro _ ⟨l, rfl⟩
    simp
  have hw : ∀ l, MvPowerSeries.constantCoeff (u l) = w l := by
    intro l
    have := hI _ (hu l)
    rwa [map_sub, MvPowerSeries.constantCoeff_C, sub_eq_zero] at this
  have hc : (⇑MvPowerSeries.constantCoeff ∘ bound_of_adjoint_spectral_condition (MvPowerSeries.C a) u) = bound_of_adjoint_spectral_condition a w := by
    funext l
    cases l with
    | zero => simp
    | succ l => exact hw l
  have hm : (⇑(Ideal.Quotient.mk I) ∘ bound_of_adjoint_spectral_condition (MvPowerSeries.C a) u) =
      ⇑((Ideal.Quotient.mk I).comp MvPowerSeries.C) ∘ bound_of_adjoint_spectral_condition a w := by
    funext l
    cases l with
    | zero => rfl
    | succ l => exact Ideal.Quotient.eq.2 (hu l)
  have h₁' : (aeval (bound_of_adjoint_spectral_condition Polynomial.X fun l => Polynomial.C (u l)) p).eval (MvPowerSeries.C a) ∈
      I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, eval_aeval_substitution, map_aeval_1, hm,
      ← map_aeval_1 ((Ideal.Quotient.mk I).comp MvPowerSeries.C), h₀, map_zero]
  have h₂' : IsUnit (Ideal.Quotient.mk I ((Polynomial.derivative
      (aeval (bound_of_adjoint_spectral_condition Polynomial.X fun l => Polynomial.C (u l)) p)).eval (MvPowerSeries.C a))) := by
    refine IsUnit.map _ ?_
    rw [derivative_aeval_substitution, eval_aeval_substitution, MvPowerSeries.isUnit_iff_constantCoeff,
      map_aeval_1, hc]
    exact isUnit_iff_ne_zero.2 h₁
  obtain ⟨b, hb, hb'⟩ := exists_root_of_simple_root_mod I _ _ h₁' h₂'
  refine ⟨b, ?_, ?_⟩
  · rw [← eval_aeval_substitution]
    exact hb
  · have := hI _ hb'
    rwa [map_sub, MvPowerSeries.constantCoeff_C, sub_eq_zero] at this

theorem _root_.w_arith.SearchHeights_1.local_valuation_condition_holds_1 : local_valuation_condition_2 := by
  intro hC N T Q x hT h_le_5949 hR
  classical
  have : IsDomain (MvPowerSeries (Fin T.length) ℂ) := NoZeroDivisors.to_isDomain _
  let t : Fin T.length → MvPowerSeries (Fin T.length) ℂ :=
    fun l => MvPowerSeries.C (x (T.get l)) + MvPowerSeries.X l
  let u : ℕ → MvPowerSeries (Fin T.length) ℂ := fun l => if h : l < T.length then t ⟨l, h⟩ else 0
  have hu : ∀ l, u l - MvPowerSeries.C (exists_independent_subfamily_span_eq T x l) ∈ Ideal.span (Set.range MvPowerSeries.X) := by
    intro l
    by_cases h : l < T.length
    · have hp : exists_independent_subfamily_span_eq T x l = x (T.get ⟨l, h⟩) := by simp [exists_independent_subfamily_span_eq, h]
      simp only [u, h, ↓reduceDIte, hp, t, add_sub_cancel_left]
      exact Ideal.subset_span ⟨_, rfl⟩
    · have hp : exists_independent_subfamily_span_eq T x l = 0 := by simp [exists_independent_subfamily_span_eq, h]
      simp [u, h, hp]
  have hcu : (⇑MvPowerSeries.constantCoeff ∘ u) = exists_independent_subfamily_span_eq T x := by
    funext l
    by_cases h : l < T.length
    · simp [u, h, t, exists_independent_subfamily_span_eq]
    · simp [u, h, exists_independent_subfamily_span_eq]
  have scaled_root_bound : ∀ i, i < N → i ∉ T → ∃ b : MvPowerSeries (Fin T.length) ℂ,
      aeval (bound_of_adjoint_spectral_condition b u) (Sea_100.val (X : ℕ → MvPolynomial ℕ ℤ) (Q.getD i [])) = 0 ∧ MvPowerSeries.constantCoeff b = x i := by
    intro i hi h_mem_2404
    obtain ⟨h₀, h₁⟩ := (hR i hi).resolve_left h_mem_2404
    rw [transfer_of_surjective_reindexing hC] at h₀
    rw [transfer_of_surjective_reindexing hC, derivation_val_eq_aeval_pderiv hC] at h₁
    exact local_implicit_function_estimate _ _ _ u hu h₀ h₁
  choose! φ hφ hφ' using scaled_root_bound
  let Φ : ℕ → MvPowerSeries (Fin T.length) ℂ := fun i =>
    if h : i ∈ T then t ⟨T.idxOf i, List.idxOf_lt_length_iff.2 h⟩ else φ i
  have h_le_4792 : ∀ l : Fin T.length, Φ (T.get l) = t l := by
    intro l
    simp only [Φ, List.get_mem, ↓reduceDIte]
    exact congrArg t (Fin.ext (List.get_idxOf hT l))
  have h_mem_2091 : exists_independent_subfamily_span_eq T Φ = u := by
    funext l
    by_cases h : l < T.length
    · rw [show u l = t ⟨l, h⟩ by simp [u, h], ← h_le_4792]
      simp [exists_independent_subfamily_span_eq, h]
    · simp [exists_independent_subfamily_span_eq, u, h]
  have hconst : ∀ i < N, MvPowerSeries.constantCoeff (Φ i) = x i := by
    intro i hi
    by_cases h_mem_2404 : i ∈ T
    · simp only [Φ, h_mem_2404, ↓reduceDIte, t, map_add, MvPowerSeries.constantCoeff_C,
        MvPowerSeries.constantCoeff_X, add_zero]
      exact congrArg x (List.idxOf_get _)
    · simp only [Φ, h_mem_2404, ↓reduceDIte]
      exact hφ' i hi h_mem_2404
  have := RingHom.ker_isPrime
    (aeval Φ : MvPolynomial ℕ ℚ →ₐ[ℚ] MvPowerSeries (Fin T.length) ℂ).toRingHom
  obtain ⟨z, hz⟩ := chart_matrix_kernel_eq (RingHom.ker
    (aeval Φ : MvPolynomial ℕ ℚ →ₐ[ℚ] MvPowerSeries (Fin T.length) ℂ).toRingHom)
  have hz' : ∀ f : MvPolynomial ℕ ℤ, aeval z f = 0 ↔ aeval Φ f = 0 := by
    intro f
    rw [← MvPolynomial.aeval_map_algebraMap (A := ℚ) z f, hz, RingHom.mem_ker,
      AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, MvPolynomial.aeval_map_algebraMap]
  refine ⟨z, ?_, ?_, ?_⟩
  ·
    rw [DifferentialCoordinateSystem, algebraicIndependent_iff]
    intro g hg
    have h : aeval Φ (rename T.get g) = 0 := by
      have := (hz (rename T.get g)).1 (by rw [aeval_rename]; exact hg)
      simpa using this
    rw [aeval_rename] at h
    have hΦ : Φ ∘ T.get = t := funext h_le_4792
    rw [hΦ] at h
    exact (algebraicIndependent_iff.1 (algebraic_independent_const_add_var fun l => x (T.get l))) g h
  ·
    intro i hi
    by_cases h_mem_2404 : i ∈ T
    · exact Or.inl h_mem_2404
    have h_inj_59 : Φ i = φ i := by simp [Φ, h_mem_2404]
    refine Or.inr ⟨?_, ?_⟩
    · rw [transfer_of_surjective_reindexing hC, eval_indexed_polynomial, hz', ← eval_indexed_polynomial, h_mem_2091, h_inj_59]
      exact hφ i hi h_mem_2404
    · rw [transfer_of_surjective_reindexing hC, eval_indexed_polynomial, Ne, hz', ← eval_indexed_polynomial, h_mem_2091, derivation_val_eq_aeval_pderiv hC]
      intro h0
      have := congrArg MvPowerSeries.constantCoeff h0
      rw [map_aeval_1, map_zero, compose_sequence_extension, hconst i hi, hcu] at this
      have h₂ := ((hR i hi).resolve_left h_mem_2404).2
      rw [transfer_of_surjective_reindexing hC, derivation_val_eq_aeval_pderiv hC] at h₂
      exact h₂ this
  ·
    intro f hf
    have h : aeval Φ (rename (Fin.val : Fin N → ℕ) f) = 0 := by
      rw [← hz', aeval_rename]
      exact hf
    have := congrArg MvPowerSeries.constantCoeff h
    rw [map_aeval_1, map_zero, aeval_rename] at this
    have h_loc_24996 : ((⇑MvPowerSeries.constantCoeff ∘ Φ) ∘ Fin.val) = fun i : Fin N => x i :=
      funext fun i => hconst i i.2
    rwa [h_loc_24996] at this

end w_arith.SearchHeights_1.local_valuation_condition_2
