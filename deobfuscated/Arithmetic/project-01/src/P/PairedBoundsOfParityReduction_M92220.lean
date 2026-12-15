import P.DifferentialValuationEstimate_M36587
import P.ExistsFiniteTranscendenceBasis_M54753
import P.ExistsNonzeroCoeffExpansion_M84149
import P.DerivationFrameBaseChange_M07212
set_option autoImplicit false

noncomputable section
namespace UniformPoints_1.IntegralFieldExtensions_3
open GT UniformBounds_1.IntegralFieldExtensions_3
open IntermediateField (adjoin adjoin_le_iff)
open Set (range range_subset_iff)
open MvPolynomial (aeval eval)

theorem paired_bounds_of_parity_reduction (exists_homogeneous_of_bounded_polynomial : UniformBounds_1.dehomogenization_coeff_spec_1) (exists_map_of_projective_relations : SmoothHypersurfaces_1.EffectiveForm_1.primrec_computable_arithmetic_closure) (rel : UniformPoints_1.siegel_family_number_field_valuation_condition) (uniform_points_of_measure_bound : UniformPoints_1.number_field_polynomial_bound_16) (exists_uniform_witnesses : UniformPoints_1.differential_valuation_polynomial_condition) : SmoothHypersurfaces_1.EffectiveForm_1.val_166 fun σ C => σ ≤ C ∧ UniformBounds_1.uniform_hypersurface_condition fun k _ =>
    ∀ (L W : Type) [Field L] [Field W] [Algebra k L] [Algebra k W], ∀ N ≤ σ, ∀ (X : Set (Fin N → k)) (ξ : Fin N → L), UniformBounds_1.GeneralPosition_1.CutOutInWeight_1 σ X →
      (∀ P, aeval ξ P = 0 ↔ ∀ x ∈ X, eval x P = 0) → adjoin k (range ξ) = ⊤ → IterateUpperBound σ k W → Nonempty (W →ₐ[k] L) →
      ∃ w : Fin C → W, adjoin k (range w) = ⊤ ∧ ∀ j : W →ₐ[k] L, ∃ (a : Fin C → MvPolynomial (Fin N) k) (b : MvPolynomial (Fin N) k),
        (∀ i, (a i).totalDegree ≤ C) ∧ b.totalDegree ≤ C ∧ ∀ i, j (w i) = aeval ξ (a i) / aeval ξ b := by
  obtain ⟨r, cr, hr⟩ := rel
  obtain ⟨u, eventually_one_le_weighted_norm_sq, hu⟩ := uniform_points_of_measure_bound
  have ci : Computable fun σ : ℕ => σ := Computable.id
  have cn : ∀ c : ℕ, Computable fun _ : ℕ => c := fun c => Computable.const c
  obtain ⟨ω, h_loc_23326, hω⟩ : ∃ ω : ℕ → ℕ, Computable ω ∧ ∀ σ, (σ + 2) * (σ + 1) ^ 2 ≤ ω σ :=
    ⟨_, ((exists_map_of_projective_relations _ _).2 ((exists_map_of_projective_relations _ _).2 ci (cn 2)).1 ((exists_map_of_projective_relations _ _).2 ((exists_map_of_projective_relations _ _).2 ci (cn 1)).1 (cn 2)).2.2.1).2.1, fun _ => le_rfl⟩
  obtain ⟨c, cc, hc⟩ : ∃ c : ℕ → ℕ, Computable c ∧ ∀ σ, c σ = u (σ + ω σ + r σ) :=
    ⟨_, eventually_one_le_weighted_norm_sq.comp ((exists_map_of_projective_relations _ _).2 ((exists_map_of_projective_relations _ _).2 ci h_loc_23326).1 cr).1, fun _ => rfl⟩
  obtain ⟨C, tot_100, hC⟩ : ∃ C : ℕ → ℕ, Computable C ∧ ∀ σ, σ ≤ C σ ∧ c σ ≤ C σ ∧ (c σ + 1) ^ σ ≤ C σ :=
    ⟨_, ((exists_map_of_projective_relations _ _).2 ((exists_map_of_projective_relations _ _).2 ci cc).1 ((exists_map_of_projective_relations _ _).2 ((exists_map_of_projective_relations _ _).2 cc (cn 1)).1 ci).2.2.1).1, fun _ =>
      ⟨(Nat.le_add_right _ _).trans (Nat.le_add_right _ _), (Nat.le_add_left _ _).trans (Nat.le_add_right _ _), Nat.le_add_left _ _⟩⟩
  refine ⟨C, tot_100, fun σ => ⟨(hC σ).1, ?_⟩⟩
  rintro k _ _ _ L W _ _ _ _ N hN X ξ cut gp sum_vanishes_iff_on_uniqueness_sets ⟨n, z, D, m, g, tb, mollify_support_and_fderiv, m0, h_arg_7422, symmetric_shear_conjugation, r1, r2⟩ ⟨j₀⟩
  have hu' := hu (σ + ω σ + r σ) N (by omega) (ω σ) (by omega)
  rw [← hc] at hu'
  obtain ⟨a, a1, a2⟩ : ∃ a : Fin σ → MvPolynomial (Fin N) k, (∀ i, (a i).totalDegree ≤ σ) ∧ ∀ i, ∃ l, a l = MvPolynomial.X i :=
    ⟨fun i => if h : i.1 < N then MvPolynomial.X ⟨i, h⟩ else 0, fun i => by
      beta_reduce
      split_ifs
      · rw [MvPolynomial.totalDegree_X]; exact i.pos
      · simp, fun i => ⟨⟨i, i.2.trans_le hN⟩, dite_eq_left i.2⟩⟩
  have partial_derivative_relations := hr σ k N hN X L ξ a 1 cut gp a1 (by simp)
  have sl : UniformBounds_1.map_aeval_eq_zero_of_ker_le k ξ ≤ Submodule.span k (range fun i => aeval ξ (a i) / aeval ξ (1 : MvPolynomial (Fin N) k)) :=
    Submodule.span_mono (range_subset_iff.2 fun i => by
      obtain ⟨l, hl⟩ := a2 i
      exact ⟨l, by simp [hl]⟩)
  have key : ∀ j : W →ₐ[k] L, (n ≤ N ∧ UniformBounds_1.extension_valuation_condition k W) ∧ ∃ d ≠ (0 : L), ∀ g ∈ UniformBounds_1.ThetaAdditionLaw D (ω σ),
      ∃ P : MvPolynomial (Fin N) k, P.totalDegree ≤ c σ ∧ aeval ξ P = d * j g := fun j => by
    letI : Algebra W L := j.toRingHom.toAlgebra
    haveI : IsScalarTower k W L := IsScalarTower.of_algebraMap_eq fun c => (j.commutes c).symm
    obtain ⟨nN, ι, _, _, y, E, φ, exists_valuation_comparison_family, exists_subst_hom_preserving_constant, base_change_morphism, h⟩ := pull exists_homogeneous_of_bounded_polynomial (fun O o => UniformBounds_1.IntermediateFieldBases_1.comap_dvr_or_range_integral O o _) ξ sum_vanishes_iff_on_uniqueness_sets tb mollify_support_and_fderiv
    have cd : Fintype.card ι ≤ N := by
      choose f hf using fun s => exists_subst_hom_preserving_constant (Set.mem_range_self s)
      have := Fintype.card_le_of_injective f fun a b h => exists_valuation_comparison_family.tb.1.injective (by rw [← hf, ← hf, h])
      rwa [Fintype.card_fin] at this
    obtain ⟨d, d0, hd⟩ := hu' k L exists_valuation_comparison_family.fg ι y E exists_valuation_comparison_family ξ exists_subst_hom_preserving_constant sum_vanishes_iff_on_uniqueness_sets fun θ hθ => opt exists_valuation_comparison_family.tb θ fun s e nonarchimedean_sum_le_one_mul => by
      have ce := Fintype.card_congr e
      rw [Fintype.card_fin, Fintype.card_option] at ce
      obtain ⟨A, exi_122, evr_100, blm_100⟩ := partial_derivative_relations s (by rw [Fintype.card_fin]; omega) _ (fun i => sl (by
        show Option.elim (e i) θ y ∈ _
        rcases e i with _ | s
        · exact hθ
        · exact Submodule.subset_span (exists_subst_hom_preserving_constant ⟨s, rfl⟩))) nonarchimedean_sum_le_one_mul
      exact ⟨A, exi_122, evr_100.trans (Nat.le_add_left _ _), blm_100⟩
    refine ⟨⟨nN, extension_valuation_of_algebraic_closure (K := L) tb (UniformBounds_1.IntermediateFieldBases_1.exists_local_power_lower_bound (extension_valuation_intermediate_field _ exists_valuation_comparison_family.fg))⟩, d * φ ^ ω σ, mul_ne_zero d0 (pow_ne_zero _ base_change_morphism), fun g hg => ?_⟩
    obtain ⟨P, p, q⟩ := uniform_points_of_polynomial_relations ξ _ _ (hd _ (h _ g (derivation_frame_base_change (UniformBounds_1.mem_valuation_submodule_iff.1 hg))))
    exact ⟨P, p, q.trans (mul_assoc _ _ _).symm⟩
  obtain ⟨⟨nN, fg⟩, d₀, d0, h0⟩ := key j₀
  have exists_valuation_comparison_family : UniformBounds_1.OrthogonalTripotentDecomposition z D := ⟨fg, tb, fun a b => congrFun (congrFun mollify_support_and_fderiv a) b⟩
  have gen := exists_uniform_witnesses k W fg (Fin n) z D exists_valuation_comparison_family exists_iterate_stable_prime_subset m m0 ⟨Fin n, inferInstance, _, z, D, exists_valuation_comparison_family, g, symmetric_shear_conjugation, paired_representation_bounds_of_regular r1 r2⟩ (ω σ) (by
    rw [Fintype.card_fin]
    exact (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) 2)).trans (hω σ))
  obtain ⟨f1, f2⟩ := finite_generation_of_bounded_representatives _ j₀ d0 h0
  obtain ⟨s, g₀, hs, hg, exists_ring_maps_with_nilpotent_images⟩ := exists_ratio_generators (UniformBounds_1.ThetaAdditionLaw D (ω σ)) (f2.trans ((Nat.pow_le_pow_right (Nat.succ_pos _) hN).trans (hC σ).2.2)) gen
  refine ⟨_, exists_ring_maps_with_nilpotent_images, fun j => ?_⟩
  obtain ⟨-, d, d1, h⟩ := key j
  choose P p1 p2 using h
  refine ⟨fun i => P _ (hs i), P _ hg, fun i => (p1 _ _).trans (hC σ).2.1, (p1 _ _).trans (hC σ).2.1, fun i => ?_⟩
  beta_reduce
  rw [p2, p2, mul_div_mul_left _ _ d1, map_div₀]

theorem finite_condition_of_uniform_witnesses (exists_homogeneous_of_bounded_polynomial : UniformBounds_1.dehomogenization_coeff_spec_1) (exists_map_of_projective_relations : SmoothHypersurfaces_1.EffectiveForm_1.primrec_computable_arithmetic_closure) (rel : UniformPoints_1.siegel_family_number_field_valuation_condition) (uniform_points_of_measure_bound : UniformPoints_1.number_field_polynomial_bound_16) (exists_uniform_witnesses : UniformPoints_1.differential_valuation_polynomial_condition) : UniformPoints_1.dominance_of_cut_out_and_row_conditions := by
  obtain ⟨C, tot_100, h⟩ := paired_bounds_of_parity_reduction exists_homogeneous_of_bounded_polynomial exists_map_of_projective_relations rel uniform_points_of_measure_bound exists_uniform_witnesses
  refine ⟨C, tot_100, fun σ => ?_⟩
  rintro k _ _ _ N hN X cut ⟨L, _, _, ξ, W, gp, le, ne, lv⟩
  obtain ⟨K, coordinate_values, sum_vanishes_iff_on_uniqueness_sets, ev⟩ := exists_field_model_of_ne_bot (k := k) ξ
  have le' : W ≤ K := le.trans (adjoin_le_iff.2 (range_subset_iff.2 fun i => by
    rw [← MvPolynomial.aeval_X (R := k) ξ i, ← ev]
    exact Subtype.property _))
  have quadratic_slice_mem_orbit_cover : ∀ P, aeval coordinate_values P = 0 ↔ ∀ x ∈ X, eval x P = 0 := fun P => by
    rw [← gp, ← ev]
    exact Subtype.ext_iff
  obtain ⟨w, exists_ring_maps_with_nilpotent_images, hw⟩ := (h σ).2 k K W N hN X coordinate_values cut quadratic_slice_mem_orbit_cover sum_vanishes_iff_on_uniqueness_sets lv ⟨IntermediateField.inclusion le'⟩
  obtain ⟨a, b, a1, evr_100, e⟩ := hw (IntermediateField.inclusion le')
  obtain ⟨n, z, D, m, g, tb, mollify_support_and_fderiv, m0, h_arg_7422, r⟩ := lv
  refine ⟨L, _, _, ξ, a, b, W, gp, a1, evr_100, ?_, ne, n, z, D, m, g, tb, mollify_support_and_fderiv, m0, h_arg_7422.trans (h σ).1, r⟩
  have q := congrArg IntermediateField.lift exists_ring_maps_with_nilpotent_images
  rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp] at q
  refine q.symm.trans (congrArg (fun x => adjoin k (range x)) (funext fun i => ?_))
  rw [← ev, ← ev]
  exact congrArg Subtype.val (e i)
end UniformPoints_1.IntegralFieldExtensions_3
