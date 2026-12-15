import P.ReductionAndAtlasHypotheses_M18148
import P.ScaledDetEqOfMemSpan_M15953
import P.CommonZeroIffOfSpanEq_M55107
import P.LinearIndependenceMatrixCondition_M31788
set_option autoImplicit false

noncomputable section
open MvPolynomial Topology SmoothHypersurfaces_1 MeasureTheory Matrix
open Filter hiding map
open scoped InnerProductSpace
namespace ProjectiveVarieties_1
open ValuativeAnalysis

theorem discriminant_error_of_analytic_conditions : ReductionAndAtlasHypotheses → chart_number_field_extension_condition → extend_family_off_zero_locus → evaluation_chart_frequent_nonvanishing → separated_basis_arithmetic_scheme_condition → valuation_extension_hypothesis_25 → discriminant_error_bound := by
  intro _ matrix_transform_bound_mono_1 sl dp co partial_derivative_relations E _ _ p m A τ δ₀ δ y hb hr hδ σ J J' _ _ u u' θ ϑ ν G G' P B c S norm_sq_mul_pow_le_sum_of_squares
  classical
  have gp := SmoothHypersurfaces_1.centralizes_rational_vector.linear_independence_matrix_condition
  have sh : ∀ U Φ, evaluation_chart_condition τ U Φ → Isc_100 U (fun w => eval_eq_zero_of_aeval_eq_zero_of_indep (Φ w : A →+* ℂ) G) (fun w => eval_eq_zero_of_aeval_eq_zero_of_indep (Φ w : A →+* ℂ) G')
      (fun w => P.eval_eq_zero_of_aeval_eq_zero_of_indep (Φ w : A →+* ℂ)) ∧ ∀ w ∈ U, ∀ (j : ℕ) (v : Fin j → Fin p → ℂ),
      valuation_le_aeval_pow ϑ (fun w => eval_eq_zero_of_aeval_eq_zero_of_indep (Φ w : A →+* ℂ) G') (fun w => P.eval_eq_zero_of_aeval_eq_zero_of_indep (Φ w : A →+* ℂ)) w v = coordinate_condition_iterate ϑ δ G' P (Φ w) v := fun U Φ h =>
    (analytic_family_specialization_1 co S h.1 h.2.1).imp_right fun e w m j v => e δ w j v v fun i x =>
      (sl ℂ E p _ A τ δ₀ δ y hb hr hδ U Φ h).1 w m x (v i)
  have ex : ∃ j, ∀ (φ : A →ₐ[ℂ] ℂ) (v : Fin (j + 1) → Fin p → ℂ), coordinate_condition_iterate ϑ δ G' P φ v = 0 := ⟨σ.r * σ.n, fun φ v => by
    obtain ⟨B', c', vector_submodule_of_matrix, h⟩ := matrix_transform_bound_mono_1 ℂ E p _ A τ δ₀ δ y hb hr hδ
    have maximal_valuation_difference : 1 ≤ 1 + ‖fun i => φ (y i)‖ := le_add_of_nonneg_right (norm_nonneg _)
    obtain ⟨Φ, h1, h2, -⟩ := h φ _ maximal_valuation_difference fun i => (norm_le_pi_norm (fun i => φ (y i)) i).trans (le_add_of_nonneg_left zero_le_one)
    have m := Metric.mem_ball_self (x := fun i => φ (τ i)) (ε := (B' * (1 + ‖fun i => φ (y i)‖) ^ c')⁻¹) (by positivity)
    have e := (sh _ Φ h1).2 _ m _ v
    rw [h2] at e
    exact e.symm.trans (S.iter.nil p _ _ _ _ (sh _ Φ h1).1 _ m v)⟩
  obtain ⟨j, last, nz⟩ : ∃ j, (∀ (φ : A →ₐ[ℂ] ℂ) (v : Fin (j + 1) → Fin p → ℂ), coordinate_condition_iterate ϑ δ G' P φ v = 0) ∧
      ¬ ∀ (φ : A →ₐ[ℂ] ℂ) (v : Fin j → Fin p → ℂ), coordinate_condition_iterate ϑ δ G' P φ v = 0 := by
    refine ⟨Nat.find ex, Nat.find_spec ex, ?_⟩
    have h2 := fun r => Nat.find_min ex (m := r)
    generalize Nat.find ex = r at h2
    rcases r with _ | r
    · obtain ⟨φ, -⟩ := (dp ℂ E p _ A τ δ₀ δ y hb hr hδ 1 one_ne_zero).1
      exact fun h => ValuativeAnalysis.eval_ne_zero_iff_eventually co S δ φ (h φ _)
    · exact h2 r r.lt_succ_self
  obtain ⟨x, hx⟩ : ∃ x : (A →ₐ[ℂ] ℂ) → (Fin j → Fin p) → analytic_parameter_space_3, ∀ φ I, x φ I = coordinate_condition_iterate ϑ δ G' P φ fun i => Pi.single (I i) 1 :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨ρ, I₀, family_projection_1, ⟨φ₀, l₀⟩, sp⟩ := finrank_add_one_of_cyclic_ker x (by
    by_contra! h
    refine nz fun φ v => ?_
    rw [← scaled_det_eq_coordinate_iterate, ValuativeAnalysis.exists_dual_tangent_expansion]
    exact Finset.sum_eq_zero fun I _ => by rw [scaled_det_eq_coordinate_iterate, ← hx, h, smul_zero])
  obtain ⟨W, hW⟩ : ∃ W : (A →ₐ[ℂ] ℂ) → ℝ, ∀ φ, W φ = vector_family_size fun a => x φ (I₀ a) := ⟨_, fun _ => rfl⟩
  have aeval_tower_eq_eval_map : ∀ φ I, ∃ c : Fin ρ → ℂ, 0 < W φ → ∑ a, c a • x φ (I₀ a) = x φ I := fun φ I => by
    by_cases h : 0 < W φ
    · exact (sp φ ((gp _ _ _).1.1 (hW φ ▸ h)) I).imp fun _ h _ => h
    · exact ⟨0, fun h' => (h h').elim⟩
  choose C hC using aeval_tower_eq_eval_map
  have eventually_zero_of_wronskian_eq_zero : ∀ φ, 0 ≤ W φ := fun φ => hW φ ▸ (gp _ _ _).2.1
  have key := fun K : Fin ρ × Fin j → Fin p => partial_derivative_relations E p _ A τ δ₀ δ y hb hr hδ W
    (fun φ => (Matrix.of fun a => C φ fun i => K (a, i)).det) (2 * (B ^ (j + 1)) ^ (2 * ρ)) (c * (j + 1) * (2 * ρ))
    ⟨φ₀, hW φ₀ ▸ (gp _ _ _).1.2 l₀⟩ (fun φ R maximal_valuation_difference hR => ⟨eventually_zero_of_wronskian_eq_zero φ, by
      have b : ∀ I : Fin ρ → Fin j → Fin p, vector_family_size (fun a => x φ (I a)) ≤ (B ^ (j + 1)) ^ (2 * ρ) * R ^ (c * (j + 1) * (2 * ρ)) :=
        fun I => (gp _ _ _).2.2.1.trans ((Finset.prod_le_prod₀ (fun a _ => sq_nonneg _) fun a _ => pow_le_pow_left₀
          (norm_nonneg _) ((congrArg norm (hx φ (I a))).trans_le (norm_sq_mul_pow_le_sum_of_squares φ R j (I a) maximal_valuation_difference hR)) 2).trans_eq (by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
            ring))
      have exi_122 := b I₀
      rw [← hW] at exi_122
      rcases (eventually_zero_of_wronskian_eq_zero φ).eq_or_lt with z | z
      · rw [← z] at exi_122 ⊢
        rw [mul_zero, mul_assoc]
        positivity
      · have evr_100 := b fun a i => K (a, i)
        have e := (gp _ _ fun a => x φ (I₀ a)).2.2.2.1 (Matrix.of fun a => C φ fun i => K (a, i))
        simp only [of_apply, hC φ _ z, ← hW] at e
        rw [add_mul, ← e]
        linarith⟩) (fun U Φ hs w m => by
      obtain ⟨commuting_span_involution_bound, e⟩ := sh U Φ hs
      obtain ⟨n, T, matrix_reduction_of_auxiliary_bounds, inj, integral_of_derivation_valuation_bounds⟩ := S.iter.integral_of_derivation_valuation_bounds p _ _ _ _ commuting_span_involution_bound w m
      choose η h_loc_2224 eη using fun I : Fin j → Fin p => integral_of_derivation_valuation_bounds j fun i => Pi.single (I i) 1
      have e1 : ∀ᶠ w' in 𝓝 w, ∀ I, x (Φ w') I = T w' (η I w') := by
        filter_upwards [eventually_all.2 eη, hs.1.mem_nhds m] with w' a b I
        rw [hx, ← e w' b, a]
      have e2 : ∀ᶠ w' in 𝓝 w, vector_family_size (fun a => T w' (η (I₀ a) w')) = W (Φ w') := e1.mono fun w' a => by
        simp only [hW, a]
      have c1 : ContinuousAt (fun w' => W (Φ w')) w := (symplectic_similitude_restriction matrix_reduction_of_auxiliary_bounds fun a => (h_loc_2224 (I₀ a)).continuousAt).congr e2
      refine ⟨c1, fun z => (exists_eval_growth_lipschitz matrix_reduction_of_auxiliary_bounds gp inj (fun a => h_loc_2224 (I₀ a)) (e2.self_of_nhds.trans z)).imp fun C h =>
        (h.and e2).mono fun w' a => a.2.ge.trans a.1, fun z => ⟨?_, fun t => ?_⟩⟩
      · refine analytic_comp_along_curve matrix_reduction_of_auxiliary_bounds gp inj (fun a => h_loc_2224 (I₀ a)) (z.trans_eq e2.self_of_nhds.symm) (fun a => h_loc_2224 fun i => K (a, i)) ?_
        filter_upwards [e1, c1.eventually_const_lt z] with w' a b i
        simp only [← a]
        exact hC _ _ b
      · obtain ⟨g, D, a1, a2, a3⟩ := S.iter.last p _ _ _ _ commuting_span_involution_bound w m j ρ (fun a i => Pi.single (I₀ a i) 1)
          (fun a v₀ => (e w m _ _).trans (last _ _)) (by simpa only [e w m, ← hx, ← hW] using z) t
        have spe_100 : ∀ᶠ s : ℂ in 𝓝 0, w + s • t ∈ U :=
          (by fun_prop : ContinuousAt (fun s : ℂ => w + s • t) 0).eventually_mem (hs.1.mem_nhds (by simpa using m))
        refine ⟨g, D, a1, a2.trans ?_, (a3.and spe_100).mono fun s a => a.1.trans_eq ?_⟩
        · simp only [e _ spe_100.self_of_nhds, ← hx, ← hW]
        · simp only [e _ a.2, ← hx, ← hW])
  choose f g symmetric_shear_conjugation hg using key
  have lie_generators_eq_smul : ∀ K, ∃ f' : A, (K = Function.uncurry I₀ → f' = ∏ K, g K) ∧ ∀ φ : A →ₐ[ℂ] ℂ, φ (∏ K, g K) ≠ 0 →
      0 < W φ ∧ φ f' = φ (∏ K, g K) * (Matrix.of fun a => C φ fun i => K (a, i)).det := fun K => by
    have n : ∀ φ : A →ₐ[ℂ] ℂ, φ (∏ K, g K) ≠ 0 → φ (g K) ≠ 0 := fun φ h =>
      Finset.prod_ne_zero_iff.1 (map_prod φ g _ ▸ h) K (Finset.mem_univ K)
    by_cases h : K = Function.uncurry I₀
    · refine ⟨_, fun _ => rfl, fun φ h0 => ⟨(hg K φ (n φ h0)).1, ?_⟩⟩
      have z := (hg K φ (n φ h0)).1
      have e : (Matrix.of fun a => C φ fun i => K (a, i)) = 1 := Matrix.ext fun a => by
        refine (Fintype.linearIndependent_iffₛ.1 ((gp _ _ _).1.1 (hW φ ▸ z))) _ _ ((hC φ _ z).trans ?_)
        simp [h, one_apply]
      rw [e, det_one, mul_one]
    · refine ⟨f K * ∏ K' ∈ Finset.univ.erase K, g K', fun h' => (h h').elim, fun φ h0 => ⟨(hg K φ (n φ h0)).1, ?_⟩⟩
      have z := n φ h0
      rw [(hg K φ z).2, ← Finset.mul_prod_erase _ g (Finset.mem_univ K), map_mul, map_mul]
      field_simp
  choose f' h1 h2 using lie_generators_eq_smul
  refine ⟨j, ρ, fun φ => W φ / ‖φ (∏ K, g K)‖ ^ 2, f', ∏ K, g K, ⟨family_projection_1, Finset.prod_ne_zero_iff.2 fun K _ => symmetric_shear_conjugation K, _, h1 _ rfl⟩,
    last, fun φ h0 => ?_⟩
  have z := (h2 (Function.uncurry I₀) φ h0).1
  have n : ‖φ (∏ K, g K)‖ ≠ 0 := norm_ne_zero_iff.2 h0
  refine ⟨by positivity, fun v => Eq.trans ?_ (exists_uniform_period_bound gp (scaled_det_eq_of_mem_span ϑ δ G' P φ j) (fun a => x φ (I₀ a)) (C φ)
    (fun I => (hC φ I z).trans (hx φ I)) v).symm⟩
  simp only [sum_bilinear_columns_mul_transpose, (h2 _ φ h0).2, mul_assoc, ← Finset.mul_sum, norm_mul, ← hW]
  field_simp

end ProjectiveVarieties_1
