import P.InseparableResidueComparison_M45289
import P.ExistsExponentialCountingParameters_M54145
import P.ExistsQuarticDuplicationMatrix_M43889
import P.IsIntegralOfPrimeLocalTests_M99478

set_option autoImplicit false
namespace ProjectiveVarieties_1.E
open MvPolynomial NumberField SmoothHypersurfaces_1 SmoothHypersurfaces_1.EffectiveForm_1

theorem h_arg_11658.dim {N n d a b : ℕ} {K : Type} [Field K] {I : Ideal (MvPolynomial (Fin N) K)} (h : IntegralProjectiveFamily n d a b I) : n + 1 ≤ N := by
  obtain ⟨P, pp, hP, lin⟩ := h.integral K (RingHom.id K)
  obtain ⟨e, γ, -, c⟩ := h.canonical
  let ψ : MvPolynomial (Fin N) K →+* P.ResidueField := algebraMap _ _
  have ker : ∀ f, ψ f = 0 ↔ f ∈ P := fun f => Ideal.algebraMap_residueField_eq_zero
  obtain ⟨w, -, li, -⟩ := c P.ResidueField (ψ.comp C) (fun i => ψ (X i))
    (fun z => pp.ne_top ((Ideal.eq_top_iff_one _).2 ((hP 1).2 fun l => (X_ne_zero l (lin _ ((ker _).1 (congrFun z l)) (isHomogeneous_X K l))).elim))) fun f m => by
      have := Ideal.mem_map_of_mem (map (RingHom.id K)) m
      rw [map_id] at this
      rw [← map_mvPolynomial_eq_eval₂]
      exact (ker f).2 ((hP f).2 fun l => ⟨0, by rwa [pow_zero, one_mul]⟩)
  simpa using li.fintype_card_le_finrank

theorem height_one_of_monotone_discriminant : ReductionAndAtlasHypotheses → EffectiveHeightTransferHypotheses → dedekind_uniformity_condition_3 → ∀ ok, (∀ b r, Monotone (ok b r)) → uniform_parameter_condition ok → uniform_ternary_predicate_condition ok := by
  intro o option_elim_comp_1 ⟨cg, group_preserves_bilinear_form, h₁⟩ ok local_congruence_of_intertwining ⟨cm, km, h₂⟩
  have B := o.toRadicalModuleHypotheses
  have admissible_polynomial_family_estimate := o.finite_field_condition_2
  have ad := fun {f g : ℕ → ℕ} (h : Computable f) (h' : Computable g) => ((option_elim_comp_1.primitive_recursive f g).2 h h').1
  obtain ⟨τ, h_arg_3102, hτ⟩ : ∃ τ : ℕ → ℕ, Computable τ ∧ ∀ σ, τ σ = (σ + 1) ^ σ + (σ + σ) :=
    ⟨_, ad ((option_elim_comp_1.primitive_recursive _ _).2 Computable.succ Computable.id).2.2.1 (ad Computable.id Computable.id), fun _ => rfl⟩
  refine ⟨fun σ => cm (τ σ) + cm (τ σ) + (cg (τ σ) + cg (τ σ)) + 4, ad (ad (ad (km.comp h_arg_3102) (km.comp h_arg_3102)) (ad (group_preserves_bilinear_form.comp h_arg_3102) (group_preserves_bilinear_form.comp h_arg_3102))) (.const 4),
    fun σ N n d a b K _ _ S I hσ a0 k h ln transfer_invariant_valuation_predicate => ?_⟩
  obtain ⟨P0, D1, eta_100⟩ := ArithmeticPolynomials_9.isi_100 S
  have h_loc_19327 := add_nonneg (add_nonneg zero_le_one (Real.log_nonneg (Nat.one_le_cast.2 P0))) (Real.log_nonneg D1)
  rw [SmoothHypersurfaces_1.EffectiveCase_1.cond_1, ← eta_100]
  rcases o.integral_ideal_condition_8 N n d a b K I a0 h ln with z | ⟨s, hs, F, symmetric_shear_conjugation, rfl⟩
  · refine ⟨1, {g | g ∈ I ∧ g.IsHomogeneous d}, by rw [(B.move N K I 1).1]; exact h.cut, fun f hf => ⟨hf.2, fun α => ?_⟩⟩
    obtain rfl : f = 0 := z.le hf.1
    exact Height.logHeight₁_zero.trans_le (mul_nonneg (by positivity) h_loc_19327)
  have s1 : _ ≤ (σ + 1) ^ σ := (complex_submonoid.elliptic_relation_descent N d).trans ((Nat.pow_le_pow_left (show d + 1 ≤ σ + 1 by omega) N).trans (Nat.pow_le_pow_right σ.succ_pos (show N ≤ σ by omega)))
  have s2 := h_arg_11658.dim h
  have mul_vec_eq_zero_of_det_ne_zero := hτ σ
  have le : s + N + n + d + a + b ≤ τ σ := by omega
  obtain ⟨u, g, t, t0, ht, fl⟩ := h₁ _ s N n d a b K F le a0 symmetric_shear_conjugation S h transfer_invariant_valuation_predicate
  obtain ⟨g1, e1⟩ := ((admissible_polynomial_family_estimate s N n d a b K F).1 symmetric_shear_conjugation).1 g
  obtain ⟨g2, e2⟩ := ((admissible_polynomial_family_estimate s N n d a b K _).1 g1).2.1 u
  obtain ⟨g', hg⟩ := h₂ _ s N n d a b K _ le a0 g2 (local_congruence_of_intertwining _ _ (show σ ≤ τ σ by omega) k) _ (mul_pos t0 P0) fl
  obtain ⟨lift_compatibility_of_intertwining, spe_100⟩ := ((admissible_polynomial_family_estimate s N n d a b K _).1 g2).1 g'
  rw [e2, e1, (B.move N K _ g).2.2.1] at spe_100
  obtain ⟨e, -, he⟩ := (B.exists_ratio_generators s N d).1
  refine ⟨g * g', Set.range (exists_ratio_generators d (matrix_action_on_polynomial g'.val (C (u : K) * matrix_action_on_polynomial g.val F))), fun f => by rw [← spe_100]; exact Iff.rfl, ?_⟩
  rintro _ ⟨β, rfl⟩
  refine ⟨lift_compatibility_of_intertwining.nice.1.1 β, fun α => ?_⟩
  have r1 : 1 ≤ Module.finrank ℚ K := Module.finrank_pos
  obtain ⟨H, H1, nb, H2⟩ := computation_eq_1.exists_exponential_counting_parameters option_elim_comp_1.log_exp_condition (cm (τ σ)) r1 D1 t0 one_pos P0 ht (Nat.cast_one.trans_le (D1.trans (option_elim_comp_1.log_exp_condition _ 0 _ 0 0 _ 0 r1 D1).1))
  rw [mul_one] at nb
  have := ((o.logarithmic_height_condition_8 K _).2.1 _ H1 ⟨(hg (e β α)).1, fun ι => ((hg (e β α)).2 ι).trans nb⟩).trans H2
  rwa [← he] at this
end ProjectiveVarieties_1.E
