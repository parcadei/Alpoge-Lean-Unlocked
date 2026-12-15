module
public import P.NonarchimedeanPlaceBound_M37235
public import P.ExistsIntermediateFieldOfAnnihilators_M08889
public import P.DegreeCostLeIterate_M49532
public import P.ExistsUnivariateEvaluationRepresentati_M79717
public import P.CoeffSumMonomials_M64100
public import P.NormRootLeOfEvalCoeffBounds_M60295

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1.nonarchimedean_valuation_growth_condition
open NumberField Module Polynomial w_arith.V.EffectiveForm_1

theorem bounded_degree_ramification_estimate {g : ℕ} {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] (V : Finset E)
    (hV : bounded_exceptional_finset g V) :
    ∃ _ : NumberField (IntermediateField.adjoin F (V : Set E)),
      finrank F (IntermediateField.adjoin F (V : Set E)) ≤ (g + 1) ^ g ∧
      ∃ c : ℕ, c ≤ ((g + 1) ^ g) ^ 2 * g ∧
        Real.log |(discr (IntermediateField.adjoin F (V : Set E)) : ℝ)| ≤
          ((finrank ℚ (IntermediateField.adjoin F (V : Set E)) *
            iterated_degree_bound (finrank ℚ (IntermediateField.adjoin F (V : Set E))) c g : ℕ) : ℝ) +
          finrank F (IntermediateField.adjoin F (V : Set E)) * Real.log |(discr F : ℝ)| := by
  classical
  set K := IntermediateField.adjoin F (V : Set E) with hK
  have exists_mvpolynomial_of_bivariate : ∀ t ∈ V, ∃ p : ℤ[X], p ≠ 0 ∧ p.natDegree ≤ g ∧ (∀ i, |p.coeff i| ≤ 2 ^ g) ∧
      aeval t p = 0 := by
    intro t ht
    obtain ⟨H, h_ne_zero_173, h_loc_24104, h_loc_9833⟩ := hV.2 t ht
    obtain ⟨p, hp0, hpd, hpc, hpe⟩ := exists_univariate_evaluation_representation h_ne_zero_173 h_loc_24104
    exact ⟨p, hp0, hpd, hpc, by rw [← hpe E t]; exact h_loc_9833⟩
  have hint : ∀ t ∈ V, IsIntegral F t := fun t ht => by
    obtain ⟨p, hp0, -, -, hpz⟩ := exists_mvpolynomial_of_bivariate t ht
    exact IsAlgebraic.isIntegral ⟨p.map (algebraMap ℤ F),
      (Polynomial.map_ne_zero_iff (algebraMap ℤ F).injective_int).2 hp0, by rw [aeval_map_algebraMap]; exact hpz⟩
  have : FiniteDimensional F K := IntermediateField.finiteDimensional_adjoin fun t ht => hint t ht
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  have : FiniteDimensional ℚ K := Module.Finite.trans F K
  have h_loc_24137 : NumberField K := ⟨⟩
  set k := V.card with hk
  let e : Fin k ≃ V := V.equivFin.symm
  choose p hp0 hpd hpc hpz using fun i : Fin k => exists_mvpolynomial_of_bivariate (e i) (e i).2
  have h_loc_17082 : ∀ i, ∃ q : Polynomial F, q ≠ 0 ∧ q.natDegree ≤ g ∧ aeval (e i : E) q = 0 := fun i =>
    ⟨(p i).map (algebraMap ℤ F), (Polynomial.map_ne_zero_iff (algebraMap ℤ F).injective_int).2 (hp0 i),
      natDegree_map_le.trans (hpd i), by rw [aeval_map_algebraMap]; exact hpz i⟩
  obtain ⟨F', hF', h_arg_12633, h_lt_600⟩ :=
    growth_duality_local_valuation_bound.exists_intermediate_field_of_annihilators (F := F) (E := E) (fun i => (e i : E)) (fun _ => g) h_loc_17082
  have : FiniteDimensional F F' := Module.Finite.of_restrictScalars_finite ℚ F F'
  have hle : K ≤ F' := IntermediateField.adjoin_le_iff.2 fun t ht => by
    simpa using h_arg_12633 (e.symm ⟨t, ht⟩)
  have hm : finrank F K ≤ (g + 1) ^ g := by
    refine (IntermediateField.finrank_le_of_le_right hle).trans (h_lt_600.trans ?_)
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact (Nat.pow_le_pow_left (Nat.le_succ g) k).trans (Nat.pow_le_pow_right (Nat.succ_pos g) hV.1)
  refine ⟨h_loc_24137, hm, ?_⟩
  let conjugate_field_at : Fin k → K := fun i => ⟨e i, IntermediateField.subset_adjoin F _ (Finset.mem_coe.2 (e i).2)⟩
  have h_loc_21857 : ∀ i, aeval (conjugate_field_at i) (p i) = 0 := fun i => by
    have h := aeval_algHom_apply (K.val.restrictScalars ℤ) (conjugate_field_at i) (p i)
    rw [AlgHom.coe_restrictScalars', show K.val (conjugate_field_at i) = e i from rfl, hpz i] at h
    simpa using h.symm
  let u : Fin k → K := fun i => ((p i).leadingCoeff : K) * conjugate_field_at i
  have hui : ∀ i, IsIntegral ℤ (u i) := fun i => by
    have h := isIntegral_leadingCoeff_smul (p i) (conjugate_field_at i) (h_loc_21857 i)
    rwa [zsmul_eq_mul] at h
  have hu : ∀ (A : Type) [Field A] [Algebra F A] (φ ψ : K →ₐ[F] A),
      (∀ i, φ (u i) = ψ (u i)) → φ = ψ := by
    intro A _ _ φ ψ h
    have : CharZero A := charZero_of_injective_algebraMap (algebraMap F A).injective
    refine IntermediateField.adjoin_algHom_ext F fun t ht => ?_
    set i := e.symm ⟨t, Finset.mem_coe.1 ht⟩
    have hti : conjugate_field_at i = ⟨t, IntermediateField.subset_adjoin F _ ht⟩ := Subtype.ext (by simp [conjugate_field_at, i])
    have h1 := h i
    simp only [u, map_mul, map_intCast] at h1
    have hA : (((p i).leadingCoeff : ℤ) : A) ≠ 0 := Int.cast_ne_zero.2 (leadingCoeff_ne_zero.2 (hp0 i))
    rw [← hti]
    exact mul_left_cancel₀ hA h1
  obtain ⟨c, hc, hprim⟩ := exists_bounded_nat_for_power_sum_adjoin u hu
  refine ⟨c, hc.trans (Nat.mul_le_mul (Nat.pow_le_pow_left hm 2) hV.1), ?_⟩
  set x : K := ∑ i : Fin k, (c : K) ^ (i : ℕ) * u i with hx
  have h_loc_19787 : IsIntegral ℤ (c : K) := by
    simpa using isIntegral_algebraMap (R := ℤ) (A := K) (x := (c : ℤ))
  have h_loc_7920 : IsIntegral ℤ x := IsIntegral.sum _ fun i _ => (h_loc_19787.pow _).mul (hui i)
  set recursive_degree_bound_1 : ℕ := (g + 1) * (c + 1) ^ g * 2 ^ (g + 1) with h_le_952
  have hB1 : (1 : ℝ) ≤ recursive_degree_bound_1 := by
    have : 1 ≤ recursive_degree_bound_1 := Nat.one_le_iff_ne_zero.2 (by positivity)
    exact_mod_cast this
  have hB : ∀ σ : K →ₐ[ℚ] ℂ, ‖σ x‖ ≤ recursive_degree_bound_1 := by
    intro σ
    have h_loc_20974 : ∀ i, ‖σ (u i)‖ ≤ 2 * 2 ^ g := fun i => by
      have hz : aeval (σ (conjugate_field_at i)) (p i) = 0 := by
        have h := (aeval_algHom_apply (σ.restrictScalars ℤ) (conjugate_field_at i) (p i)).symm
        rw [AlgHom.coe_restrictScalars', h_loc_21857 i, map_zero] at h
        exact h.symm
      have h := leading_coeff_mul_root_norm_bound_1 (hp0 i) (C := 2 ^ g) (fun j => by exact_mod_cast hpc i j) hz
      simpa [u, map_mul, map_intCast] using h
    have h_loc_5629 : ∀ i : Fin k, ‖(c : ℂ) ^ (i : ℕ) * σ (u i)‖ ≤ (c + 1 : ℝ) ^ g * (2 * 2 ^ g) := by
      intro i
      rw [norm_mul, norm_pow, Complex.norm_natCast]
      have h1 : (c : ℝ) ^ (i : ℕ) ≤ (c + 1 : ℝ) ^ g :=
        (pow_le_pow_left₀ (Nat.cast_nonneg c) (by linarith) _).trans
          (pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg c : (0 : ℝ) ≤ c)])
            (by have := i.2; have := hV.1; omega))
      exact mul_le_mul h1 (h_loc_20974 i) (norm_nonneg _) (by positivity)
    calc ‖σ x‖ = ‖∑ i : Fin k, (c : ℂ) ^ (i : ℕ) * σ (u i)‖ := by
          simp [x, map_sum, map_mul, map_pow, map_natCast]
      _ ≤ ∑ i : Fin k, ‖(c : ℂ) ^ (i : ℕ) * σ (u i)‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin k, (c + 1 : ℝ) ^ g * (2 * 2 ^ g) := Finset.sum_le_sum fun i _ => h_loc_5629 i
      _ = k * ((c + 1 : ℝ) ^ g * (2 * 2 ^ g)) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
      _ ≤ (g + 1) * ((c + 1 : ℝ) ^ g * (2 * 2 ^ g)) := by
          gcongr
          have : (k : ℝ) ≤ g := by exact_mod_cast hV.1
          linarith
      _ = recursive_degree_bound_1 := by rw [h_le_952]; push_cast; ring
  have hdisc := abs_discr_le_of_embedding_bound_1 (F := F) (⟨x, h_loc_7920⟩ : 𝓞 K) hprim hB1 hB
  set N := finrank ℚ K
  have hDF : (1 : ℝ) ≤ (discr F).natAbs := by exact_mod_cast Int.natAbs_pos.2 (discr_ne_zero F)
  have h_loc_18421 : (0 : ℝ) < (discr K).natAbs := by exact_mod_cast Int.natAbs_pos.2 (discr_ne_zero K)
  have h_le_1119 : 0 < N := Module.finrank_pos
  have com_102 : ((iterated_degree_bound N c g : ℕ) : ℝ) = (N : ℝ) ^ 2 * 2 ^ N * (recursive_degree_bound_1 : ℝ) ^ N := by
    simp only [iterated_degree_bound, h_le_952]; push_cast; ring
  have hM1 : (1 : ℝ) ≤ (N : ℝ) ^ 2 * 2 ^ N * (recursive_degree_bound_1 : ℝ) ^ N := by
    have : 1 ≤ iterated_degree_bound N c g := Nat.one_le_iff_ne_zero.2
      (mul_ne_zero (mul_ne_zero (pow_ne_zero _ h_le_1119.ne') (by positivity)) (pow_ne_zero _ (by positivity)))
    rw [← com_102]; exact_mod_cast this
  have h_loc_20986 : |(discr K : ℝ)| = ((discr K).natAbs : ℝ) := by rw [Nat.cast_natAbs, Int.cast_abs]
  have h_loc_2376 : |(discr F : ℝ)| = ((discr F).natAbs : ℝ) := by rw [Nat.cast_natAbs, Int.cast_abs]
  have h_loc_12726 : Real.log ((discr K).natAbs : ℝ) ≤
      N * Real.log ((N : ℝ) ^ 2 * 2 ^ N * (recursive_degree_bound_1 : ℝ) ^ N) + finrank F K * Real.log ((discr F).natAbs : ℝ) := by
    calc Real.log ((discr K).natAbs : ℝ)
        ≤ Real.log (((N : ℝ) ^ 2 * 2 ^ N * (recursive_degree_bound_1 : ℝ) ^ N) ^ N * ((discr F).natAbs : ℝ) ^ finrank F K) :=
          Real.log_le_log h_loc_18421 hdisc
      _ = _ := by rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  have h_le_2254 : Real.log ((N : ℝ) ^ 2 * 2 ^ N * (recursive_degree_bound_1 : ℝ) ^ N) ≤ (N : ℝ) ^ 2 * 2 ^ N * (recursive_degree_bound_1 : ℝ) ^ N :=
    (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  rw [h_loc_20986, h_loc_2376]
  push_cast
  rw [com_102]
  have lie_103 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  nlinarith

end Corollaries_1.LogCotangent_1.nonarchimedean_valuation_growth_condition
