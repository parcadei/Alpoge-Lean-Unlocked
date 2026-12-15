import P.RationalUltrascale_M23990
import P.PrimeSpecializationOfUniformizer_M43668
import P.IsMeromorphicUnitAtCusp_M10354

noncomputable section
namespace w_arith.SmoothCurve_1.SublatticeShiftAndTailConditions
open witt_homogeneous_certificate SmoothCurve_1.CyclicInvariantDivisor NumberField Module Height

theorem reflected_polynomial_derivation_bound {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] (v : AbsoluteValue F ℝ) (m M N : ℕ)
    (τ s : K) (hW : ∀ W : ValuationSubring K, (∀ a, algebraMap F K a ∈ W ↔ v a ≤ 1) →
      ∃ z : K × K, bounded_pair_condition_1 F τ M z ∧ (N : K) * (s * (z.1 / z.2) ^ m) ∈ W) :
    local_differential_bound_1 (((N : K) * s) • exists_joint_modular_model F m (KaehlerDifferential.D F K τ)) v := by
  intro W wed_100
  obtain ⟨⟨u, d⟩, ⟨hD, hd, -⟩, hf⟩ := hW W wed_100
  simp only at hD hd
  refine ⟨(N : K) * (s * (u / d) ^ m), hf, u, ?_⟩
  by_cases hu : u = 0
  · subst hu
    have h0 : KaehlerDifferential.D F K τ = 0 := by
      rw [map_zero, eq_comm, smul_eq_zero] at hD
      exact hD.resolve_left hd
    rcases m with _ | m
    · simp [h0]
    · simp [h0, LocalGermData.modular_model_succ_zero]
  · rw [hD, smul_smul, LocalGermData.tensor_power_smul, smul_smul, mul_assoc (N : K), mul_assoc s,
      ← mul_pow, show u / d * (u⁻¹ * d) = 1 by field_simp, one_pow, mul_one]

theorem finite_support_and_log_sum {E : Type} [Field E] [NumberField E] (N : ℕ) (hN : 0 < N) (α : FinitePlace E → E)
    (hα : ∀ v, α v ≠ 0) (hfin : (Set.range α).Finite) : {v : FinitePlace E | v ((N : E) * α v) ≠ 1}.Finite ∧
      ∑ᶠ v : FinitePlace E, Real.log (v ((N : E) * α v)) =
        -(finrank ℚ E * Real.log N) + ∑ᶠ v : FinitePlace E, Real.log (v (α v)) := by
  have lie_103 : (N : E) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hS : (⋃ a ∈ Set.range α, Function.mulSupport (fun v : FinitePlace E => v a)).Finite :=
    hfin.biUnion fun a ⟨w, hw⟩ => hw ▸ FinitePlace.hasFiniteMulSupport (hα w)
  have h_le_7064 : (Function.mulSupport (fun v : FinitePlace E => v (N : E))).Finite :=
    FinitePlace.hasFiniteMulSupport lie_103
  have hsub : ∀ v : FinitePlace E, v (α v) ≠ 1 →
      v ∈ ⋃ a ∈ Set.range α, Function.mulSupport (fun v : FinitePlace E => v a) :=
    fun v wed_100 => Set.mem_biUnion ⟨v, rfl⟩ wed_100
  constructor
  · refine (h_le_7064.union hS).subset fun v wed_100 => ?_
    by_contra H
    rw [Set.mem_union, not_or] at H
    apply wed_100
    have h1 : v (N : E) = 1 := by simpa [Function.mem_mulSupport] using H.1
    have h2 : v (α v) = 1 := by
      by_contra H2
      exact H.2 (hsub v H2)
    simp only [map_mul, h1, h2, mul_one]
  · rw [← sum_finite_place_log_nat N hN, ← finsum_add_distrib]
    · congr 1
      ext v
      rw [map_mul, Real.log_mul ((map_ne_zero v).mpr lie_103) ((map_ne_zero v).mpr (hα v))]
    · exact h_le_7064.subset fun v wed_100 h1 => wed_100 (by beta_reduce at h1 ⊢; rw [h1, Real.log_one])
    · exact hS.subset fun v wed_100 => hsub v fun h1 => wed_100 (by beta_reduce; rw [h1, Real.log_one])

theorem derivation_bound_of_regular : WittHomogeneityHypotheses → log_derivative_valuation_condition := by
  intro G m k M N hm
  have gauge := G.witt_valuation_condition_1
  refine ⟨(k + 2) * Real.log ((N : ℕ) : ℝ), ?_⟩
  intro E _ _ C x T n n' a b h ha hb h_loc_13265 hcan
  obtain ⟨τ, l, Y, Z, hτ, hl, hY, h_mem_1290, int_109, hZc, h_loc_15316⟩ := h_loc_13265
  choose y h_loc_7960 h_loc_23498 h_arg_4370 using fun v : InfinitePlace E =>
    h_loc_15316 (fun N' => {e : E | ‖v.embedding e‖ ≤ ((N' : ℕ) : ℝ)}) ((gauge E).2.1 v.embedding)
  choose y' h_mem_917 h_arg_4000 h_arg_7310 using fun v : FinitePlace E =>
    h_loc_15316 (fun N' => {e : E | v (((N' : ℕ) : E) * e) ≤ 1}) ((gauge E).2.2 v)
  have hfin : (Set.range fun v : FinitePlace E => (y' v).2).Finite :=
    (hY.image Prod.snd).subset (Set.range_subset_iff.2 fun v => ⟨y' v, h_mem_917 v, rfl⟩)
  have lie_103 : ((N : ℕ) : E) ≠ 0 := Nat.cast_ne_zero.mpr N.pos.ne'
  obtain ⟨f1, f2⟩ := finite_support_and_log_sum N N.pos (fun v => (y' v).2) (fun v => (h_mem_1290 _ (h_mem_917 v)).2.2) hfin
  have aev_102 := hcan τ (fun v => (y v).1) (fun v => (y v).2) (fun v => algebraMap E _ ((N : ℕ) : E) * (y' v).1)
    (fun v => ((N : ℕ) : E) * (y' v).2) hτ
    (fun v => ⟨h_mem_1290 _ (h_loc_7960 v), fun σ hσ => ⟨Z, int_109, hZc, fun χ =>
      h_arg_4370 v (fun N' => {e | ‖χ.1 e‖ ≤ ((N' : ℕ) : ℝ)}) ((gauge C.field).2.1 χ.1) fun M' e he => by
        have lie_bracket_eq_zero_of_ne : ‖v.embedding e‖ ≤ ((M' : ℕ) : ℝ) := he
        show ‖χ.1 (algebraMap E C.field e)‖ ≤ ((M' : ℕ) : ℝ)
        rw [← RingHom.comp_apply, χ.2, ← InfinitePlace.apply, hσ, ← InfinitePlace.norm_embedding_eq]
        exact lie_bracket_eq_zero_of_ne⟩⟩)
    (fun v => ⟨weighted_frame_polynomials_smul G.witt_field_condition (h_mem_1290 _ (h_mem_917 v)) lie_103, by
      rw [map_natCast]
      exact reflected_polynomial_derivation_bound v.1 m M N τ (y' v).1 fun W hW => by
        obtain ⟨z, hz, hfz⟩ := h_arg_7310 v (fun M' => {e | ((M' : ℕ) : C.field) * e ∈ W})
          ((gauge C.field).1 W) fun M' e he => by
            have := (hW (((M' : ℕ) : E) * e)).2 he
            show ((M' : ℕ) : C.field) * algebraMap E C.field e ∈ W
            simpa only [map_mul, map_natCast] using this
        exact ⟨z, hZc z hz, hfz⟩⟩) f1
  have hcmp := G.witt_matrix_data E n n' m k N a b l (fun v => (y v).2) (fun v => (y' v).2) hm N.pos ha hb hl hfin
    (fun v => ⟨(h_mem_1290 _ (h_loc_7960 v)).2.2, by
      obtain ⟨j, hj⟩ := h_loc_23498 v
      exact ⟨j, fun i => by
        obtain ⟨g, hg, e⟩ := hj i
        exact ⟨g, by rw [← InfinitePlace.norm_embedding_eq]; exact hg, e⟩⟩⟩)
    fun v => ⟨(h_mem_1290 _ (h_mem_917 v)).2.2, h_arg_4000 v⟩
  rw [f2] at aev_102
  have s1 := mul_le_mul_of_nonneg_left aev_102 (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
  linarith

end w_arith.SmoothCurve_1.SublatticeShiftAndTailConditions
