import P.BoundedLatticePairsOfMem_M20449

set_option autoImplicit false
noncomputable section
open MvPolynomial Filter Topology
open SmoothHypersurfaces_1 SmoothHypersurfaces_1.centralizes_rational_vector
namespace ProjectiveVarieties_1.centralizes_rational_vector
namespace AnalyticRegularity_1
variable {n N k d : ℕ} {X : Type} [TopologicalSpace X] {D : Set X} {τ : X → E k}

theorem continuous_at_eval_of_continuous_coeff {U : Set (E k)} {F : E k → GeneratedDegreeBound N} (h : generated_degree_family_condition U F) (g : ∀ t ∈ U, (F t).IsHomogeneous d) {p : X → E N}
    (hp : ContinuousOn p D) (hτ : ContinuousOn τ D) (m : ∀ q ∈ D, τ q ∈ U) : ContinuousOn (fun q => eval (p q) (F (τ q))) D := by
  have f := Finsupp.finite_of_degree_le (σ := Fin N) d
  have c : ContinuousOn (fun q => ∑ α ∈ f.toFinset, (F (τ q)).coeff α * ∏ i, p q i ^ α i) D :=
    continuousOn_finset_sum _ fun α _ => ((h α).continuousOn.comp hτ m).mul
      (continuousOn_finset_prod _ fun i _ => ((continuous_apply i).comp_continuousOn hp).pow (α i))
  refine c.congr fun q hq => (eval_eq' _ _).trans (Finset.sum_subset (fun α a => f.mem_toFinset.2 (le_of_eq (by_contra fun e =>
    mem_support_iff.1 a ((g _ (m q hq)).coeff_eq_zero e)))) fun α _ e => ?_)
  rw [notMem_support_iff.1 e, zero_mul]

theorem continuous_on_augmented_eval {P : E n × E k → E N} {φ : X → E n} (hφ : ContinuousOn φ D) (hτ : ContinuousOn τ D) (a : ∀ q ∈ D, AnalyticAt ℂ P (φ q, τ q)) (i : Fin (n + 1)) :
    ContinuousOn (fun q => (Fin.cons (P (φ q, τ q)) (exists_polynomial_eval_sum_det (fun y => P (y, τ q)) (φ q)) : Fin (n + 1) → E N) i) D := by
  refine i.cases (fun q m => (a q m).continuousAt.comp_continuousWithinAt (f := fun q => (φ q, τ q)) (hφ.prodMk hτ q m)) fun j => ?_
  have c : ContinuousOn (fun q => fderiv ℂ P (φ q, τ q) (Pi.single j 1, 0)) D := fun q m =>
    ((a q m).fderiv.continuousAt.comp_continuousWithinAt (f := fun q => (φ q, τ q)) (hφ.prodMk hτ q m)).clm_apply continuousWithinAt_const
  refine c.congr fun q m => ?_
  have : HasFDerivAt (fun y => P (y, τ q)) _ (φ q) := (a q m).differentiableAt.hasFDerivAt.comp (φ q) (hasFDerivAt_prodMk_left (𝕜 := ℂ) (φ q) (τ q))
  exact DFunLike.congr_fun this.fderiv (Pi.single j 1)
end AnalyticRegularity_1

theorem continuous_polynomial_comparison : AnalyticLatticeHypotheses → coordinate_model_condition → local_family_trivialization_exists → linear_family_condition_of_trivialization → chart_map_compatibility_transfer → eventually_chart_map_compatible → realization_condition_1 → chart_polynomial_condition_2 := by
  intro _ valuation_bound_polynomial_eval bifiltration_and_deriv_compatibility_of_over local_congruence_of_intertwining partial_derivative_relations weighted_product_pos_and_bound scaled_det_eq_of_mem_span n N k d a b J _ U G Z ε pro_100 pj exi_122 Γ hΓ s hs
  subst exi_122
  obtain ⟨e, γ, ho, coeff_add_2⟩ := pro_100.canonical
  have : ∀ t, ∃ Γ' : (Z t).M → ℂ, t ∈ U → chart_polynomial_condition_1 a (Z t) Γ' ∧ chart_transform_compatibility a e (G t) (γ t) (ε t) Γ' := fun t => by
    by_cases h : t ∈ U
    · exact (valuation_bound_polynomial_eval n N d a e J _ _ _ _ (hΓ s hs).1 (pj t h) (coeff_add_2 t h)).imp fun _ x _ => x
    · exact ⟨0, fun x => (h x).elim⟩
  choose Γ' h' using this
  obtain ⟨O, subgroup_image_eq_orbit, h_loc_24446, exists_injective_matrix_extension, Φ, cusp_norm_bounds, mv⟩ := bifiltration_and_deriv_compatibility_of_over n N k d a 0 J U G Z ε pro_100 pj s hs
  obtain ⟨μ, mt, valuation_det_le_of_span⟩ := local_congruence_of_intertwining n N k d a 0 J U G Z ε pro_100 pj s O Φ h_loc_24446 subgroup_image_eq_orbit exists_injective_matrix_extension mv
  have galois_valuation_estimate := weighted_product_pos_and_bound n a (E k) O Z ⟨s, subgroup_image_eq_orbit⟩ Φ Γ' cusp_norm_bounds (fun t h => (h' t (exists_injective_matrix_extension h)).1) fun x => by
    obtain ⟨D, c₀, c, φ, P, m, xs, witt_polynomial_substitution⟩ := mv x s subgroup_image_eq_orbit
    have q := fun (t : O) y (h : (y, t.1) ∈ D) => (h' t (exists_injective_matrix_extension t.2)).2 (c t) _ _ (m.integral_of_derivation_valuation_bounds t) (m.eq t y h).2.1
    obtain ⟨l, S, ne⟩ := (q ⟨s, subgroup_image_eq_orbit⟩ _ witt_polynomial_substitution).1
    rw [(m.eq ⟨s, subgroup_image_eq_orbit⟩ _ witt_polynomial_substitution).1] at ne
    have cd := AnalyticRegularity_1.continuous_on_augmented_eval m.smooth.continuousOn continuousOn_snd fun r h => (m.eq ⟨r.2, (m.sub h).2⟩ r.1 h).2.2.2.1
    have ce := AnalyticRegularity_1.continuous_at_eval_of_continuous_coeff (ho l S) (fun t h => (coeff_add_2 t h).1 l S) (p := fun r => P (φ r, r.2)) (cd 0) continuousOn_snd fun r h => exists_injective_matrix_extension (m.sub h).2
    refine ⟨_, c₀, c, φ, fun r => P (φ r, r.2) l ^ e * (∏ t, (Matrix.of fun i j =>
        (Fin.cons (P (φ r, r.2)) (exists_polynomial_eval_sum_det (fun y => P (y, r.2)) (φ r)) : Fin (n + 1) → E N) i (S t j)).det) / eval (P (φ r, r.2)) (γ r.2 l S),
      ce.isOpen_inter_preimage m.isOpen (isOpen_compl_singleton (x := 0)), Set.inter_subset_left.trans m.sub, m.differential_at_center, m.integral_of_derivation_valuation_bounds, m.smooth.mono Set.inter_subset_left,
      ((ContinuousOn.mul (((continuous_apply l).comp_continuousOn (cd 0)).pow e) (continuousOn_finset_prod _ fun t _ => ?_)).mono Set.inter_subset_left).div
        (ce.mono Set.inter_subset_left) fun r h => h.2, xs, ⟨witt_polynomial_substitution, ne⟩, fun t y h => ⟨(m.eq t y h.1).2.1.1, (m.eq t y h.1).1, ?_⟩⟩
    · exact (Continuous.matrix_det continuous_id).comp_continuousOn (continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => (continuous_apply (S t j)).comp_continuousOn (cd i))
    · have := (q t y h.1).2 l S
      rw [(m.eq t y h.1).1] at this
      exact eq_div_of_mul_eq h.2 this
  obtain ⟨O', le, o', s'⟩ := eventually_nhds_iff.1 (galois_valuation_estimate.and (h_loc_24446.mem_nhds subgroup_image_eq_orbit))
  have h_subset_138 : O' ⊆ O := fun t h => (le t h).2
  exact ⟨O', s', h_subset_138.trans exists_injective_matrix_extension, _, μ, (scaled_det_eq_of_mem_span n _ (E k) O Z Φ μ mt).1 O' h_subset_138 o', fun t h => valuation_det_le_of_span t (h_subset_138 h), fun t =>
    (partial_derivative_relations n a _ _ _ _ _ (hΓ s hs) (hΓ t (exists_injective_matrix_extension (h_subset_138 t.2)))).2 _ _ (h' s hs).1 (h' t (exists_injective_matrix_extension (h_subset_138 t.2))).1 ((le t t.2).1 _)⟩

end ProjectiveVarieties_1.centralizes_rational_vector
