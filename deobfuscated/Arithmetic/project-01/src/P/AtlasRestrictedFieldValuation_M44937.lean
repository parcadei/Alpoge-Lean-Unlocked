import P.IntegralValuationPresentation_M93984
import P.ExistsValuationComparisonFamily_M79693

set_option autoImplicit false
noncomputable section
open MvPolynomial Topology SmoothHypersurfaces_1 MeasureTheory
open Filter hiding map
namespace ProjectiveVarieties_1.B

theorem atlas_restricted_field_valuation : ArithmeticAtlasHypotheses → paired_model_coordinate_compatibility := by
  intro o k E L J _ _ _ _ _ _ _ _ _ n r m p κ τ δ y A₀ η D ω hb hr hg N d N' d' q e' q' l S G x x₂ G' P P₂ z _ hp hp₂
  have exists_computable_phase_bound := o.frobenius_lift_approximation
  have h_loc_890 := o.intermediate_field_of_compatibility
  clear hp₂
  have : CharZero k := (algebraMap k ℂ).charZero
  obtain ⟨T, ThetaTransformationLaw, hT⟩ := o.finite_field_of_ideal_conditions _ _ _ _ _ E _ G' hp.pro_100
  refine ⟨T, ThetaTransformationLaw, fun A τ₁ y₁ G₁ group_eq P₁ P₃ fg root_coroot_compatibility_3 hτ hy _ hG' hP _ => ?_⟩
  have inj : Function.Injective (A.val : A →+* E) := Subtype.val_injective
  have cont_diff_at_smul_fderiv_apply := (hT A _ group_eq inj (fun t ht => ⟨⟨t, root_coroot_compatibility_3 ht⟩, rfl⟩) hG').2.1
  subst hP hG'
  let j : A →ₐ[k] L := (IsScalarTower.toAlgHom k E L).comp A.val
  have period_pairing_sequence (f : is_polynomial_map N' A) : eval₂ (algebraMap E L) z (map (A.val : A →+* E) f) = eval₂ (j : A →+* L) z f := eval₂_map _ _ _ _
  have weighted_polynomial_submodule_of_lattice_pairs : A₀ ≤ A := hr.gen ▸ Algebra.adjoin_le (Set.range_subset_iff.2 fun i => hy i ▸ (y₁ i).2)
  have h_loc_4320 : IsTranscendenceBasis k (Sum.elim (fun i => algebraMap E L (τ i)) η) := by
    convert (isTranscendenceBasis_equiv (Equiv.sumComm _ _)).2 (hb.basis.sumElim_comp hg.basis) using 1
    ext (i | i) <;> rfl
  have one' (β : Fin q) (t : Fin (m + 1)) : ∃ c : NNReal, ∀ (U : Set (Fin p → ℂ)) (Φ : (Fin p → ℂ) → A →ₐ[k] ℂ) (V : ℕ → Set ((Fin p → ℂ) × (Fin r × Fin n → ℂ)))
      (w : ℕ → (Fin p → ℂ) × (Fin r × Fin n → ℂ) → Fin N' → ℂ), evaluation_chart_condition τ₁ U Φ →
      (∀ i, MeasurableSet (V i) ∧ ∀ s ∈ V i, s.1 ∈ U ∧ AnalyticAt ℂ (w i) s ∧ eval₂ (Φ s.1 : A →+* ℂ) (w i s) (P₁.h β) ≠ 0 ∧
        (∀ᶠ s' in 𝓝 s, power_series_evaluation_condition (gen group_eq) (Φ s'.1 : A →+* ℂ) (w i s')) ∧ ∀ i', ∀ s' ∈ V i', ∀ u : ℂ, s'.1 = s.1 → w i' s' = u • w i s → i' = i ∧ s' = s) →
      ∑' i, ∫⁻ s in V i, ‖P₁.gram_form_eq_quadratic_of_sum (Φ s.1 : A →+* ℂ) β (w i s) (fun a => fderiv ℂ (w i) s (0, Pi.single a 1)) * Φ s.1 (tendsto_of_flat_valuation_transfer y₁ t ^ κ)‖ₑ ^ 2 ≤ c := by
    by_cases hz : P₁.h β = 0
    · refine ⟨0, fun U Φ V w _ hV => ?_⟩
      have : ∀ i, V i = ∅ := fun i => Set.eq_empty_of_forall_notMem fun s hs => ((hV i).2 s hs).2.2.1 (by rw [hz, eval₂_zero])
      simp [this]
    obtain ⟨h1, h2, h3⟩ := hp.hom β
    obtain ⟨v1, -, v3⟩ := hp.val β fun u => hz (map_injective _ inj (u.trans (map_zero _).symm))
    have e0 : 0 < e' := hp.pos
    let ψ : Fin r × Fin n → is_polynomial_map N' A := fun v => P₁.ψ β v.1 (S β v.1 v.2)
    have hh : (P₁.h β).IsHomogeneous e' := .of_map inj h1
    have hgm : ∀ s, (AnalyticExtension_3.exists_congruent_lift_of_small_coordinates e' (P₁.u β) ψ s).IsHomogeneous e' := by
      rintro (s | _ | s)
      · have := (isHomogeneous_X A s.1).mul (isHomogeneous_X_pow (R := A) s.2 (e' - 1))
        rwa [Nat.add_sub_cancel' e0] at this
      · exact .of_map inj h2
      · exact .of_map inj ((h3 s.1).2 _)
    have h0 : eval₂ (j : A →+* L) z (P₁.h β) ≠ 0 := period_pairing_sequence _ ▸ v1
    let ρ₀ : MvPolynomial _ A →ₐ[k] L := aevalTower j fun s => eval₂ (j : A →+* L) z (AnalyticExtension_3.exists_congruent_lift_of_small_coordinates e' (P₁.u β) ψ s) / eval₂ (j : A →+* L) z (P₁.h β)
    have eval_comp_const (c : A) : ρ₀ (C c) = j c := aevalTower_C _ _ _
    have representation_comp_vars (s) : ρ₀ (X s) = eval₂ (j : A →+* L) z (AnalyticExtension_3.exists_congruent_lift_of_small_coordinates e' (P₁.u β) ψ s) / eval₂ (j : A →+* L) z (P₁.h β) := aevalTower_X _ _ _
    have sj := ρ₀.rangeRestrict_surjective
    have fr : IsFractionRing ρ₀.range L := by
      refine AnalyticExtension_3.exists_valuation_extension_adjoin _ (fun u => ?_) _ ?_ hp.top
      · have := hr.exists_valuation_extension_adjoin
        obtain ⟨a', b', -, rfl⟩ := IsFractionRing.div_surjective A₀ u
        exact ⟨_, ⟨_, eval_comp_const ⟨a', weighted_polynomial_submodule_of_lattice_pairs a'.2⟩⟩, _, ⟨_, eval_comp_const ⟨b', weighted_polynomial_submodule_of_lattice_pairs b'.2⟩⟩, map_div₀ _ _ _⟩
      · rintro _ ⟨i, i', rfl⟩
        refine ⟨_, ⟨_, representation_comp_vars (.inl (i, i'))⟩, _, ⟨_, representation_comp_vars (.inl (i', i'))⟩, ?_⟩
        simp only [AnalyticExtension_3.exists_congruent_lift_of_small_coordinates, Sum.elim_inl, eval₂_mul, eval₂_pow, eval₂_X]
        by_cases z0 : z i' = 0
        · simp [z0]
        · field_simp
    have h_loc_9357 : ρ₀.range.FG := by
      have f1 : Algebra.FiniteType k A := (Subalgebra.fg_iff_finiteType _).1 fg
      have f2 : Algebra.FiniteType k (MvPolynomial (Fin N' × Fin N' ⊕ Option (Fin r × Fin n)) A) := f1.trans inferInstance
      exact (Subalgebra.fg_iff_finiteType _).2 (.of_surjective _ sj)
    let ζ : Fin p ⊕ Fin r × Fin n → ρ₀.range := fun s => ρ₀.rangeRestrict (Sum.elim (fun i => C (τ₁ i)) (fun v => X (.inr (some v))) s)
    have map_zeta_ratio_inv_action (i) : (ζ (.inl i) : L) = algebraMap E L (τ i) := (eval_comp_const _).trans (congrArg _ (hτ i))
    have determinant_product_equations_of_fintype (v) : (ζ (.inr v) : L) = (P₁.eval_eq_zero_of_aeval_eq_zero_of_indep (A.val : A →+* E)).field_range_le_of_ratios_generate (algebraMap E L) β z v.1 (S β v.1 v.2) := (representation_comp_vars _).trans (congrArg₂ _ (period_pairing_sequence _).symm (period_pairing_sequence _).symm)
    have dt : ρ₀ (X (.inr none)) * (Matrix.of fun s s' => D s (ζ s')).det = ω := by
      rw [AnalyticExtension_3.eval_sum_elim_eq_algebra_map_mul _ fun s i => (congrArg (D s) (map_zeta_ratio_inv_action i)).trans (hg.dual s (.inl i)), ← v3]
      exact congrArg₂ _ ((representation_comp_vars _).trans (congrArg₂ _ (period_pairing_sequence _).symm (period_pairing_sequence _).symm)) (congrArg _ (Matrix.ext fun s s' => congrArg (D _) (determinant_product_equations_of_fintype s')))
    have d0 := right_ne_zero_of_mul (dt ▸ hg.ne)
    obtain ⟨D', d1, d2⟩ := AnalyticExtension_3.valuation_comparison_of_linear_forms D (fun s => ζ s) d0
    have matrix_mul_vec_eq_twice_component : j (tendsto_of_flat_valuation_transfer y₁ t) = algebraMap E L (tendsto_of_flat_valuation_transfer y t) := by
      refine Fin.cases ((map_one j).trans (map_one _).symm) (fun i => ?_) t
      exact congrArg (algebraMap E L) (hy i)
    obtain ⟨c, hc⟩ := h_loc_890 k L _ ρ₀.range ζ D' (ρ₀.rangeRestrict (X (.inr none) * C (tendsto_of_flat_valuation_transfer y₁ t ^ κ))) h_loc_9357 (AnalyticExtension_3.exists_integer_basis_of_coeff_bound (o.smooth_hypersurface_condition_1 k L).1 D _ _ h_loc_4320 hg.dual d0) d1 fun O hO => by
      obtain ⟨u, u1, mem_subfield_of_algebraic_sequence⟩ := hg.reg t O hO
      refine ⟨u, u1, ?_⟩
      rw [← d2, ← dt, mul_right_comm, map_mul, map_mul O.valuation (Matrix.det _)] at mem_subfield_of_algebraic_sequence
      refine le_of_eq_of_le (congrArg _ ?_) (le_of_mul_le_mul_right mem_subfield_of_algebraic_sequence (zero_lt_iff.2 ((map_ne_zero _).2 d0)))
      change ρ₀ _ = _
      rw [map_mul, eval_comp_const, map_pow, matrix_mul_vec_eq_twice_component]
    refine ⟨c, AnalyticExtension_3.exists_quartic_duplication_matrix (e := e') (P₁.h β) (P₁.u β) ψ τ₁ _ (power_series_evaluation_condition (gen group_eq)) (fun _ _ g => g.1) _ sj (fun φ w g wei_121 Q entry_condition => ?_) c hc⟩
    obtain ⟨s, f, f1, f2⟩ := AnalyticExtension_3.exists_homogeneous_substitution hh hgm Q
    have map_ring_bifiltration_exp_mul_exp : eval₂ (j : A →+* L) z f = 0 := (f2 L _ z h0).symm.trans (mul_eq_zero_of_left (congrArg Subtype.val entry_condition) _)
    have lie_bracket_matrix_intertwine := exists_computable_phase_bound _ _ A E _ _ group_eq f inj cont_diff_at_smul_fderiv_apply ((hp.tangent_finrank_eq_trdeg_of_adjoin_eq_top.2 _ _ (f1.map _)).2 ((period_pairing_sequence f).trans map_ring_bifiltration_exp_mul_exp)) ℂ φ w g
    exact (mul_eq_zero.1 ((f2 ℂ φ w wei_121).trans lie_bracket_matrix_intertwine)).resolve_right (pow_ne_zero _ wei_121)
  choose c hc using one'
  obtain ⟨B, hB⟩ := AnalyticExtension_3.flat_bound_of_surjective_tests (X := (Fin p → ℂ) × (Fin r × Fin n → ℂ)) κ c
  refine ⟨B, fun U Φ V w β hU hV => le_of_eq_of_le ?_ (hB V β (fun b i s => P₁.gram_form_eq_quadratic_of_sum (Φ s.1 : A →+* ℂ) b (w i s) fun a => fderiv ℂ (w i) s (0, Pi.single a 1))
    (fun t s => Φ s.1 (tendsto_of_flat_valuation_transfer y₁ t)) (fun i t => ?_) fun b t => ?_)⟩
  · simp only [tendsto_of_flat_valuation_transfer, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, map_one, norm_one, one_pow]
  · refine (ContinuousOn.aemeasurable (fun s hs => ContinuousAt.continuousWithinAt ?_) (hV i).1).enorm.pow_const 2
    obtain ⟨a1, a2, a3, -⟩ := (hV i).2 s hs
    have analytic_at_of_det_ne_zero (c : A) : AnalyticAt ℂ (fun u : (Fin p → ℂ) × (Fin r × Fin n → ℂ) => (Φ u.1 : A →+* ℂ) c) s :=
      AnalyticAt.comp (g := fun u => Φ u c) (hU.2.1 c _ a1) analyticAt_fst
    exact (AnalyticExtension_3.analytic_at_polynomial_substitution analytic_at_of_det_ne_zero a2 _ _ _ a3 _).mul ((analytic_at_of_det_ne_zero _).continuousAt.pow κ)
  · simp only [← map_pow]
    refine hc b t U Φ (fun i => {s ∈ V i | β i = b}) w hU fun i => ⟨(hV i).1.inter (.const _), fun s hs => ?_⟩
    obtain ⟨a1, a2, a3, le_one_sub_inv_mul, iterate_two_pow_le_ack⟩ := (hV i).2 s hs.1
    exact ⟨a1, a2, hs.2 ▸ a3, le_one_sub_inv_mul, fun i' s' h' => iterate_two_pow_le_ack i' s' h'.1⟩

end ProjectiveVarieties_1.B
