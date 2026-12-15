import Mathlib
import P.AnalyticBoundOfHeight_M15837
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace is_admissible_matrix.holds_for_admissible_forms
open Matrix Complex Filter Topology Metric SiegelGeometry SiegelGeometry.holds_for_admissible_forms
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem analytic_continuation_3 : analytic_continuation_condition_22 := by
  intro exists_square_decomposition_of_quartic lie_compatible_arithmetic_action analytic_map_condition_holds h_arg_9854 h_arg_10100 h_arg_5111 h_arg_4394 exists_glued_residue_data good combine_algebra_blocks _ germ tan least atlas fin local_test_mul_left h_arg_3486 h_arg_183 regular_function_field_self matrix_condition_of_eq_one local_analytic_condition_holds h_arg_3407 derivation_aeval_eq_sum_mul_aeval_pderiv g
  classical
  obtain ⟨M₀, first_period_eq, h_loc_9611⟩ := atlas g
  obtain ⟨M₁, hM1, h_le_6124⟩ := good g
  refine ⟨M₀ * M₁, Nat.mul_pos first_period_eq hM1, fun M hM hd r => ?_⟩
  obtain ⟨c, 𝒯, hG⟩ := h_le_6124 M hM ((dvd_mul_left _ _).trans hd)
  have hB := combine_algebra_blocks g r M c 𝒯 hG
  choose L _ _ 𝒞 hfin hcov using h_loc_9611 M hM ((dvd_mul_right _ _).trans hd) r
  suffices key : ∀ c₀ (X : HomogeneousConePresentation g r M (L c₀) c₀), ∃ 𝒥 : AnalyticCoordinateData g r M, 𝒥.holds_for_admissible_forms ∧ 𝒥.Ω = sym '' X.U.Ω by
    choose 𝒥 h1 h2 using key
    refine ⟨⋃ c₀, 𝒥 c₀ '' 𝒞 c₀, Set.finite_iUnion fun c₀ => (hfin c₀).image _, ?_, fun T hT => ?_⟩
    · rintro _ ⟨_, ⟨c₀, rfl⟩, X, -, rfl⟩
      exact h1 _ _
    · obtain ⟨k, hk⟩ := (hB.off T hT).2 none
      obtain ⟨X, hX, wed_100⟩ := hcov (none, k) (scalar_tower_polynomial_comparison T) (by show sym _ ∈ theta_coordinate_value_pow_four_transform g r; rwa [sym_of_symmetric hT.1])
        (by rwa [sym_of_symmetric hT.1])
      exact ⟨_, Set.mem_iUnion.2 ⟨_, X, hX, rfl⟩, h2 _ _ ▸ ⟨_, wed_100, sym_of_symmetric hT.1⟩⟩
  intro c₀ X
  have hW : ∀ u ∈ X.U.Ω, u ∈ X.C.W := fun u hu => X.full.all.1 ▸ hu
  obtain ⟨𝒢, h𝒢⟩ := (isNoetherianRing_iff_ideal_fg _).1 inferInstance X.P
  choose R hR hlo_118 using X.C.exists_polynomial_relation_of_etale
  choose β hβ using X.full.scalar_tower_polynomial_comparison
  obtain ⟨k₀, val_151, valuation_condition_of_analytic_hypotheses, prime_measure_eq_4⟩ := exists_countable_subfield_containing
    ((⋃ P ∈ 𝒢, Set.range fun m => P.coeff m) ∪ Set.range fun x : Fin X.n × ℕ × _ => ((R x.1).coeff x.2.1).coeff x.2.2)
    ((𝒢.countable_toSet.biUnion fun _ _ => Set.countable_range _).union (Set.countable_range _))
  have ho : ∀ P ∈ 𝒢, Over k₀ P := fun P hP m => prime_measure_eq_4 (Or.inl (Set.mem_biUnion hP ⟨m, rfl⟩))
  let e := Fintype.equivFin (Fin X.n ⊕ (coordinate_linear_map_2 (g + r) × coordinate_linear_map_2 (g + r)) ⊕ Unit)
  let Φ : invariant_forms_submodule (g + r) → Fin X.n ⊕ (coordinate_linear_map_2 (g + r) × coordinate_linear_map_2 (g + r)) ⊕ Unit → ℂ := fun v =>
    Sum.elim (X.U.x v) (Sum.elim (fun q => X.C.extended_automorphy_subgroup v q.1 q.2) fun _ => (X.C.extended_automorphy_subgroup v).det⁻¹)
  have hΦ : ∀ v ∈ X.U.Ω, ∀ q, AnalyticAt ℂ (fun u => Φ u q) v := by
    rintro v wed_100 (j | q | _)
    exacts [analyticAt_pi_iff.1 (X.U.ana_103 v wed_100) j, X.C.analytic_domain _ _ v wed_100,
      (analytic_at_det fun i j => X.C.analytic_domain i j v wed_100).inv (X.C.ne _ (hW v wed_100)).2]
  let 𝒥 : AnalyticCoordinateData g r M := ⟨_, c₀, sym '' X.U.Ω, fun T => Φ (scalar_tower_polynomial_comparison T) ∘ e.symm, k₀, ⟨val_151, valuation_condition_of_analytic_hypotheses⟩, by
    rintro _ ⟨v, wed_100, rfl⟩
    have hc : AnalyticAt ℂ (fun T : Fin (g + r) → Fin (g + r) → ℂ => scalar_tower_polynomial_comparison (of T)) (sym v) :=
      analyticAt_pi_iff.2 fun p => ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) p.1.2).comp
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => Fin (g + r) → ℂ) p.1.1)).analyticAt _
    refine ⟨X.mu.mem v wed_100, (X.rat v wed_100).1, ?_, fun T => Φ (scalar_tower_polynomial_comparison (of T)) ∘ e.symm, analyticAt_pi_iff.2 fun q =>
      AnalyticAt.comp_of_eq (g := fun u => Φ u (e.symm q)) (hΦ v wed_100 _) hc (comparison_sym v), Eventually.of_forall fun _ => rfl⟩
    have h1 : ∀ᶠ T : WittCoordinateLift (g + r) in 𝓝 (sym v), scalar_tower_polynomial_comparison T ∈ X.U.Ω :=
      hc.continuousAt.eventually (X.U.isOpen.mem_nhds (by show scalar_tower_polynomial_comparison (sym v) ∈ _; rwa [comparison_sym]))
    exact eventually_nhdsWithin_iff.2 (h1.mono fun T h hT => ⟨_, h, sym_of_symmetric hT.1⟩)⟩
  refine ⟨𝒥, fun z ξ D K hK hk hz hrel hind => ?_, rfl⟩
  let ν : Fin X.n ⊕ (coordinate_linear_map_2 (g + r) × coordinate_linear_map_2 (g + r)) ⊕ Unit → double_block_equiv (g + r) ⊕ is_admissible_complex_matrix g r M ⊕ Fin 𝒥.n := fun q => .inr (.inr (e q))
  have hη : ∀ v q, 𝒥.η (sym v) (ν q) = Φ v q := fun v q => by
    show Φ (scalar_tower_polynomial_comparison (sym v)) (e.symm (e q)) = _
    rw [comparison_sym, e.symm_apply_apply]
  have hdir : ∀ v ∈ X.U.Ω, ∀ Δ q, differentiable_on_fderiv_apply 𝒥.η (sym v) Δ (ν q) = fderiv ℂ (fun u => Φ u q) v (scalar_tower_polynomial_comparison Δ) := fun v wed_100 Δ q => by
    rw [← deriv_sym_line (hΦ v wed_100 q).differentiableAt]
    show deriv (fun t : ℂ => Φ (scalar_tower_polynomial_comparison (sym v + t • Δ)) (e.symm (e q))) 0 = _
    rw [e.symm_apply_apply]
  have rel : ∀ P₁ P₂ : MvPolynomial (_ ⊕ _) ℤ, (∀ v ∈ X.U.Ω, ∀ Δ,
      MvPolynomial.aeval (Sum.elim (𝒥.η (sym v)) (differentiable_on_fderiv_apply 𝒥.η (sym v) Δ)) P₁ =
        MvPolynomial.aeval (Sum.elim (𝒥.η (sym v)) (differentiable_on_fderiv_apply 𝒥.η (sym v) Δ)) P₂) → ∀ j,
      MvPolynomial.aeval (Sum.elim ξ fun k => D j (ξ k)) P₁ = MvPolynomial.aeval (Sum.elim ξ fun k => D j (ξ k)) P₂ :=
    fun P₁ P₂ h j => by
      have := hrel (MvPolynomial.map (algebraMap ℤ ℂ) (P₁ - P₂))
        (fun m => by rw [MvPolynomial.coeff_map]; exact intCast_mem _ _) (by
          rintro _ ⟨v, wed_100, rfl⟩ Δ -
          rw [MvPolynomial.eval_map, ← MvPolynomial.aeval_def, map_sub, h v wed_100 Δ, sub_self]) j
      rwa [MvPolynomial.eval_map, ← MvPolynomial.aeval_def, map_sub, sub_eq_zero] at this
  obtain ⟨v, wed_100, hxv⟩ : (fun j => ξ (ν (.inl j))) ∈ X.U.x '' X.U.Ω := by
    rw [← X.analytic_coordinates_of_injective_deriv.2, ← h𝒢, MvPolynomial.zeroLocus_span]
    intro P hP
    have := hrel (MvPolynomial.rename (fun j => Sum.inl (ν (.inl j))) P) (over_rename_of_injective (ho P hP) fun i j h => by
      simpa [ν] using h) (by
        rintro _ ⟨u, hu, rfl⟩ Δ -
        rw [MvPolynomial.eval_rename]
        have h1 : X.U.x u ∈ MvPolynomial.zeroLocus ℂ X.P := X.analytic_coordinates_of_injective_deriv.2 ▸ ⟨u, hu, rfl⟩
        have h2 := h1 P (h𝒢 ▸ Ideal.subset_span hP)
        rw [show X.U.x u = fun j => 𝒥.η (sym u) (ν (.inl j)) from funext fun j => (hη u (.inl j)).symm] at h2
        exact h2) ⟨0, hz⟩
    rw [MvPolynomial.eval_rename] at this
    exact this
  have hx : ∀ j, ξ (ν (.inl j)) = X.U.x v j := fun j => (congrFun hxv j).symm
  have r2 : ∀ k, ξ (.inr (.inl k)) = X.U.x v (X.ι k) := fun k => by
    have := rel (MvPolynomial.X (.inl (.inr (.inl k)))) (MvPolynomial.X (.inl (ν (.inl (X.ι k))))) (fun u hu Δ => by
      simp only [MvPolynomial.aeval_X, Sum.elim_inl, hη]
      exact ((X.rat u hu).2 k).symm) ⟨0, hz⟩
    simpa only [MvPolynomial.aeval_X, Sum.elim_inl, hx] using this
  let y : upper_half_plane_relation (g + r) ℂ := of fun i j => ξ (ν (.inr (.inl (i, j))))
  have add_le_mul_add_div : y.det ≠ 0 := by
    have hd : ∀ F : _ ⊕ _ → ℂ, MvPolynomial.aeval F (of fun i j => (MvPolynomial.X (.inl (ν (.inr (.inl (i, j))))) :
        MvPolynomial (_ ⊕ (double_block_equiv (g + r) ⊕ is_admissible_complex_matrix g r M ⊕ Fin 𝒥.n)) ℤ)).det =
        (of fun i j => F (.inl (ν (.inr (.inl (i, j)))))).det := fun F => by
      rw [AlgHom.map_det]
      congr 1
      ext i j
      simp
    have := rel ((of fun i j => MvPolynomial.X (.inl (ν (.inr (.inl (i, j)))))).det *
      MvPolynomial.X (.inl (ν (.inr (.inr ()))))) 1 (fun u hu Δ => by
        simp only [map_mul, map_one, hd, MvPolynomial.aeval_X, Sum.elim_inl, hη]
        exact mul_inv_cancel₀ (X.C.ne _ (hW u hu)).2) ⟨0, hz⟩
    simp only [map_mul, map_one, hd, Sum.elim_inl] at this
    exact left_ne_zero_of_mul_eq_one this
  have mul_pow_add_sq_le : y.toBlocks₁₂ = sym (fun p => ξ (.inl p.1)) * y.toBlocks₂₂ := by
    ext i j
    have := rel (MvPolynomial.X (.inl (ν (.inr (.inl (.inl i, .inr j))))))
      (∑ k, MvPolynomial.X (.inl (.inl (exists_common_coordinate_indexing i k).1)) * MvPolynomial.X (.inl (ν (.inr (.inl (.inr k, .inr j))))))
      (fun u hu Δ => by
        simp only [map_sum, map_mul, MvPolynomial.aeval_X, Sum.elim_inl, hη]
        refine (congrFun (congrFun (X.C.flag u hu) i) j).trans
          (Matrix.mul_apply.trans (Finset.sum_congr rfl fun k _ => ?_))
        rw [sym_apply_2, ← congrFun (comparison_sym u) (exists_common_coordinate_indexing i k)]
        rfl) ⟨0, hz⟩
    simp only [map_sum, map_mul, MvPolynomial.aeval_X, Sum.elim_inl] at this
    simp only [Matrix.mul_apply, sym_apply_2]
    exact this
  have polynomial_comparison : ∀ j, y.map (D j) = y * ∑ k, D j (X.U.x v (X.C.f k)) • X.C.B k v := fun j => by
    ext a b
    have := rel (MvPolynomial.X (.inr (ν (.inr (.inl (a, b))))))
      (∑ l, MvPolynomial.X (.inl (ν (.inr (.inl (a, l))))) *
        ∑ k, MvPolynomial.X (.inr (ν (.inl (X.C.f k)))) * MvPolynomial.X (.inl (ν (.inl (β k l b)))))
      (fun u hu Δ => by
        simp only [map_sum, map_mul, MvPolynomial.aeval_X, Sum.elim_inl, Sum.elim_inr, hη, hdir u hu]
        have h1 := congrFun (congrFun (X.C.conn u (hW u hu) (scalar_tower_polynomial_comparison Δ)) a) b
        simp only [X.full.all.2, Pi.one_apply, inv_one, one_smul, Matrix.mul_apply, Matrix.sum_apply,
          Matrix.smul_apply, smul_eq_mul, hβ _ _ _ u hu] at h1
        exact h1) j
    simp only [map_sum, map_mul, MvPolynomial.aeval_X, Sum.elim_inl, Sum.elim_inr, hx] at this
    simp only [Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, hβ _ _ _ v wed_100]
    exact this
  obtain ⟨K', hK', nonvanishing_on_closed_ball_of_frequently, -⟩ := exists_glued_residue_data.2 z D
  obtain rfl : K' = K := Subfield.ext fun t => (hK' t).trans (hK t).symm
  simp only [r2] at hind ⊢
  exact ⟨_, ⟨v, wed_100, rfl⟩, funext fun k => ((X.rat v wed_100).2 k).symm,
    analytic_bound_of_height exists_square_decomposition_of_quartic lie_compatible_arithmetic_action analytic_map_condition_holds h_arg_9854 h_arg_10100 h_arg_5111 h_arg_4394 germ tan least fin local_test_mul_left h_arg_3486 h_arg_183 regular_function_field_self matrix_condition_of_eq_one local_analytic_condition_holds h_arg_3407 derivation_aeval_eq_sum_mul_aeval_pderiv X
      (fun γ hγ => ((hB.mem γ).1 hγ).1) nonvanishing_on_closed_ball_of_frequently 𝒢.finite_toSet (fun P hP m => hk (ho P hP m)) h𝒢
      (fun j => ⟨R j, hR j, fun n m => hk (prime_measure_eq_4 (Or.inr ⟨(j, n, m), rfl⟩)), fun u hu => hlo_118 j u (hW u hu)⟩) D hK
      (fun p => ξ (.inl p)) wed_100 add_le_mul_add_div mul_pow_add_sq_le polynomial_comparison hind⟩

end is_admissible_matrix.holds_for_admissible_forms
