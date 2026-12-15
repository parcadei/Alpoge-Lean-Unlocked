import P.RankedValueSpaceOfPolynomialRelations_M57742
import P.AdjugateEntryMem_M64233

set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.galois_equivariant_correspondence_growth
open Matrix Complex SiegelGeometry NumberField
variable {g r : ℕ}

lemma coordinate_estimate_eq {κ : Type} {x y : κ → ℂ} (h : HomogeneousEliminationData x y) : definable_coordinate_bounds y = definable_coordinate_bounds x := by
  obtain ⟨s, s0, rfl⟩ := h
  ext k; simp [definable_coordinate_bounds, mul_div_mul_left _ _ s0]
lemma homogeneous_of_coordinate_eq {κ : Type} {x y : κ → ℂ} (hx : x ≠ 0) (h : definable_coordinate_bounds y = definable_coordinate_bounds x) : HomogeneousEliminationData x y := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hx
  have hj : x j ≠ 0 := hj
  have yj : y j ≠ 0 := fun c => by simpa [definable_coordinate_bounds, c, hj] using congrFun h (j, j)
  refine ⟨y j / x j, div_ne_zero yj hj, funext fun i => ?_⟩
  have : y i / y j = x i / x j := congrFun h (i, j)
  rw [div_eq_iff yj] at this
  rw [Pi.smul_apply, smul_eq_mul, this]; ring
lemma coordinate_estimates_map {A κ : Type} {X : Set A} {θ : A → κ → ℂ} {σ : ℂ ≃+* ℂ} {p p' : A} (h : F.FilteredMatrixExpansion X θ σ p p') :
    definable_coordinate_bounds (θ p') = fun i => σ (definable_coordinate_bounds (θ p) i) := by
  rw [coordinate_estimate_eq h.2.2]; ext i; simp [definable_coordinate_bounds]
lemma filtered_matrix_expansion_transfer {M : ℕ} {𝔲 : Sub r} (D : dist_le_of_observable_family_close g r M 𝔲) {σ : ℂ ≃+* ℂ} {T T' : WittCoordinateLift (g + r)}
    (h : F.FilteredMatrixExpansion (theta_coordinate_value_pow_four_transform g r) (is_admissible_matrix.co M) σ T T') : F.FilteredMatrixExpansion (theta_coordinate_value_pow_four_transform g r) D.θ σ T T' := by
  obtain ⟨h1, h2, s, s0, e⟩ := h
  obtain ⟨j, -⟩ := Function.ne_iff.1 (D.eval_ne_zero_iff_eventually h1)
  refine ⟨h1, h2, s ^ (D.α j).degree, pow_ne_zero _ s0, funext fun i => ?_⟩
  rw [(D.hom j i).1]
  simp only [dist_le_of_observable_family_close.θ, compare_compatible_matrix_images, e, Finsupp.prod, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, map_prod, map_pow, Finsupp.degree_apply]
lemma double_pair_locus_pow_four {M : ℕ} (h : 0 < M) : ex (1 / (2 * M ^ 2)) = galois_equivariant_correspondence_growth.dou_100 M ^ (4 : ℤ) := by
  have : (M : ℂ) ≠ 0 := by exact_mod_cast h.ne'
  rw [galois_equivariant_correspondence_growth.dou_100, ← SiegelGeometry.ArithmeticMatrixTheory.quadratic_exp_invariant_int_shift]; congr 1; push_cast; field_simp; norm_num

def centralizer_commute_image (S : WittCoordinateLift r) (o : analytic_index_space r) : ℂ := (fun j => (exi_110 o j : ℂ)) ⬝ᵥ S *ᵥ fun j => (exi_110 o j : ℂ)
lemma rational_image_eq_mod_principal (S : IteratedIdealBounds r ℚ) (m : InvolutionPreservingRepresentation r) : centralizer_commute_image (S.map (Rat.cast : ℚ → ℂ)) (some m) = map_mod_principal S m := by
  simp only [centralizer_commute_image, map_mod_principal, exi_110, Option.elim, dotProduct, mulVec, map_apply]; push_cast; rfl
lemma centralizer_image_add (S S' : WittCoordinateLift r) (o : analytic_index_space r) : centralizer_commute_image (S + S') o = centralizer_commute_image S o + centralizer_commute_image S' o := by simp [centralizer_commute_image, add_mulVec]
lemma centralizer_coordinate_smul (c : ℂ) (S : WittCoordinateLift r) (o : analytic_index_space r) : centralizer_commute_image (c • S) o = c * centralizer_commute_image S o := by simp [centralizer_commute_image, smul_mulVec]
lemma centralizer_image_none (S : WittCoordinateLift r) : centralizer_commute_image S none = 0 := by simp [centralizer_commute_image, exi_110, dotProduct]
lemma co_add_idempotent_glue (l : ComplexMatrixIdentities) (evr_100 : vector_submodule_of_matrix) (M : ℕ) {𝔲 : Sub r} (hu : OrthogonalMatrixSplitting 𝔲) {T : WittCoordinateLift (g + r)} (hT : T ∈ theta_coordinate_value_pow_four_transform g r) {S : WittCoordinateLift r}
    (hS : S ∈ extend_matrix_subspace ℂ 𝔲) (k : is_admissible_complex_matrix g r M) : is_admissible_matrix.co M (T + idempotent_glue_mul g S) k = is_admissible_matrix.co M T k * ex (centralizer_commute_image S k.1 / 2) := by
  have auxiliary_polynomial_substitution_1 : S.IsSymm := by
    induction hS using Submodule.span_induction with
    | mem x hx => obtain ⟨A, hA, rfl⟩ := hx; exact (hu A hA).map _
    | zero => exact isSymm_zero
    | add x y _ _ a b => exact a.add b
    | smul c x _ a => exact a.smul c
  obtain ⟨-, s, -, e⟩ := (l.continuous_group_condition g r).1 T hT
  obtain ⟨m, e1, e2, spe_100, -⟩ := (l.continuous_group_condition g r).2.1 (local_component_lifting T) hT.2 (elliptic_quotient_parameter T) _ (s.add auxiliary_polynomial_substitution_1)
  rw [e S, (((evr_100 g r).1 _ m).2.2.2 M k).1, (((evr_100 g r).1 _ hT).2.2.2 M k).1, e1, e2, spe_100, mul_assoc, ← SiegelGeometry.ArithmeticMatrixTheory.determinant_product_equations_add]
  congr 2
  rw [← add_div]; exact congrArg (· / 2) (centralizer_image_add _ _ _)
lemma rational_matrix_cast_injective {S : IteratedIdealBounds r ℚ} (h : S.IsSymm) (z : ∀ m, map_mod_principal S m = 0) : S = 0 := by
  have d : ∀ i, S i i = 0 := fun i => by
    have := z ⟨(i, i), le_rfl⟩
    simpa [map_mod_principal, dotProduct, mulVec] using this
  have o : ∀ i j, i < j → S i j = 0 := fun i j weighted_polynomial_degree => by
    have := z ⟨(i, j), weighted_polynomial_degree.le⟩
    have e : (fun k => if k = i ∨ k = j then (1 : ℚ) else 0) = Pi.single i 1 + Pi.single j 1 := by
      ext k
      by_cases a : k = i
      · subst a; simp [Pi.single_apply, weighted_polynomial_degree.ne]
      · by_cases b : k = j
        · subst b; simp [Pi.single_apply, a]
        · simp [Pi.single_apply, a, b]
    simp only [map_mod_principal, e, mulVec_add, add_dotProduct, dotProduct_add, single_dotProduct, mulVec_single_one, col_apply, d,
      Pi.add_apply, h.apply i j] at this
    linarith
  ext i j
  rcases lt_trichotomy i j with c | rfl | c
  exacts [o i j c, d i, (h.apply j i).trans (o j i c)]
lemma exists_bijective_reduction {𝔲 : Sub r} (hu : OrthogonalMatrixSplitting 𝔲) : ∃ s : Finset (InvolutionPreservingRepresentation r), Function.Bijective fun (S : 𝔲) (m : s) => map_mod_principal S.1 m.1 := by
  classical
  let f : InvolutionPreservingRepresentation r → Module.Dual ℚ 𝔲 := fun m =>
    { toFun := fun S => map_mod_principal S.1 m
      map_add' := fun a b => by simp [map_mod_principal, add_mulVec]
      map_smul' := fun c a => by simp [map_mod_principal, smul_mulVec] }
  obtain ⟨κ, a, definable_formula_forall_of_reindex, sp, li⟩ := exists_linearIndependent' ℚ f
  have : Fintype κ := Fintype.ofInjective a definable_formula_forall_of_reindex
  let s := Finset.univ.image a
  let Φ : 𝔲 →ₗ[ℚ] s → ℚ := LinearMap.pi fun m => f m.1
  have inj : Function.Injective Φ := (injective_iff_map_eq_zero Φ).2 fun S h => Subtype.ext (rational_matrix_cast_injective (hu _ S.2) fun m => by
    have : Submodule.span ℚ (Set.range (f ∘ a)) ≤ LinearMap.ker (Module.Dual.eval ℚ 𝔲 S) := Submodule.span_le.2 (by
      rintro _ ⟨i, rfl⟩; exact congrFun h ⟨a i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)
    rw [sp] at this
    exact this (Submodule.subset_span (Set.mem_range_self m)))
  refine ⟨s, inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := Φ)
    (le_antisymm (LinearMap.finrank_le_finrank_of_injective inj) ?_)).1 inj⟩
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, Finset.card_image_of_injective _ definable_formula_forall_of_reindex, ← Subspace.dual_finrank_eq]
  exact li.fintype_card_le_finrank

theorem valuation_growth_sequence_bound (G : ValuationGrowthHypotheses) (l : ComplexMatrixIdentities) (b : ComplexMatrixHypotheses) {M : ℕ} {c : ℝ} {𝒯 : Finset (Finset (FiniteRelationWitnesses g M))} (hg : Num_100 g M c 𝒯)
    {𝔲 : Sub r} (D : dist_le_of_observable_family_close g r M 𝔲) : ∃ n : ℕ, ∀ p ∈ theta_coordinate_value_pow_four_transform g r, ∃ T ∈ is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses (bounded_doubled_coordinates g 𝔲) p, NormalizedWeightCoordinates M 𝔲 T ∧
      ∀ (k : Equ_100) [NumberField k], galois_equivariant_correspondence_growth.dou_100 M ∈ k → (∀ i, definable_coordinate_bounds (D.θ T) i ∈ k) →
        (∀ i, IsAlgebraic ℚ (definable_coordinate_bounds (is_admissible_matrix.co M T) i)) ∧ (RationalAndLocalMatrixData k (definable_coordinate_bounds (is_admissible_matrix.co M T))).ncard ≤ n := by
  classical
  have hu : OrthogonalMatrixSplitting 𝔲 := D.symm
  have combine_algebra_blocks := b.adm_100 g r M c 𝒯 hg
  obtain ⟨s, hs⟩ := exists_bijective_reduction hu
  choose e he using fun m : s => hs.2 (Pi.single m 1)
  have exp : ∀ S ∈ extend_matrix_subspace ℂ 𝔲, ∀ m', centralizer_commute_image S (some m') = ∑ m : s, centralizer_commute_image S (some m.1) * map_mod_principal (e m).1 m' := fun S hS m' => by
    induction hS using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨A, hA, rfl⟩ := hx
      have lin : ∀ m', map_mod_principal (∑ m : s, map_mod_principal A m.1 • e m).1 m' = ∑ m : s, map_mod_principal A m.1 * map_mod_principal (e m).1 m' := fun m' => by
        simp [map_mod_principal, sum_mulVec, dotProduct_sum, smul_mulVec]
      have : (⟨A, hA⟩ : 𝔲) = ∑ m : s, map_mod_principal A m.1 • e m := hs.1 (funext fun m => by
        simp only [lin, show ∀ a : s, map_mod_principal (e a).1 m.1 = (Pi.single a 1 : s → ℚ) m from fun a => congrFun (he a) m]
        simp [Pi.single_apply])
      simp only [rational_image_eq_mod_principal]
      rw [← this] at lin
      exact_mod_cast lin m'
    | zero => simp [centralizer_commute_image]
    | add x y _ _ a b => simp only [centralizer_image_add, add_mul, Finset.sum_add_distrib, ← a, ← b]
    | smul c x _ a => simp only [centralizer_coordinate_smul, mul_assoc, ← Finset.mul_sum, ← a]
  let q : ℕ := ∏ x : s × InvolutionPreservingRepresentation r, (map_mod_principal (e x.1).1 x.2).den
  have q0 : 0 < q := Finset.prod_pos fun _ _ => Rat.den_pos _
  let Ω := Fintype.piFinset fun _ : analytic_index_space r => Polynomial.nthRootsFinset q (1 : ℂ)
  refine ⟨Ω.card, fun p hp => ?_⟩
  choose cc hc using (combine_algebra_blocks.off p hp).2
  let t : s → ℂ := fun m => Complex.log (is_admissible_matrix.co M p (none, cc none) / is_admissible_matrix.co M p (some m.1, cc (some m.1))) / (Real.pi * I)
  let S : WittCoordinateLift r := ∑ m : s, t m • (e m).1.map (Rat.cast : ℚ → ℂ)
  have hS : S ∈ extend_matrix_subspace ℂ 𝔲 := Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, (e m).2, rfl⟩)
  have W : ∀ T ∈ theta_coordinate_value_pow_four_transform g r, is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses (bounded_doubled_coordinates g 𝔲) T = _ := fun T h => (((l.module_condition_1 g r).2.2 T h).2.2.2.2.2 𝔲 hu).2.2.2
  have affine_combination_mem_target : p + idempotent_glue_mul g S ∈ is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses (bounded_doubled_coordinates g 𝔲) p := W p hp ▸ ⟨S, hS, rfl⟩
  have x0 : ex (0 / 2) = 1 := by simp [ex]
  have orthogonal_projection_compatibility : (Real.pi : ℂ) * I ≠ 0 := mul_ne_zero (by exact_mod_cast Real.pi_ne_zero) I_ne_zero
  have n0 : is_admissible_matrix.co M (p + idempotent_glue_mul g S) (none, cc none) ≠ 0 := by
    rw [co_add_idempotent_glue l b.hB1 M hu hp hS, centralizer_image_none, x0, mul_one]; exact hc none
  have n1 : ∀ m ∈ s, is_admissible_matrix.co M (p + idempotent_glue_mul g S) (some m, cc (some m)) = is_admissible_matrix.co M (p + idempotent_glue_mul g S) (none, cc none) := fun m hm => by
    have : centralizer_commute_image S (some m) = t ⟨m, hm⟩ := by
      have : centralizer_commute_image S (some m) = ∑ a : s, t a * centralizer_commute_image ((e a).1.map (Rat.cast : ℚ → ℂ)) (some m) := by
        simp [S, centralizer_commute_image, sum_mulVec, dotProduct_sum, smul_mulVec]
      simp only [this, rational_image_eq_mod_principal, show ∀ a : s, map_mod_principal (e a).1 m = (Pi.single a 1 : s → ℚ) ⟨m, hm⟩ from fun a => congrFun (he a) ⟨m, hm⟩]
      simp [Pi.single_apply, apply_ite]
    rw [co_add_idempotent_glue l b.hB1 M hu hp hS, co_add_idempotent_glue l b.hB1 M hu hp hS, centralizer_image_none, x0, mul_one, this, ex,
      show 2 * Real.pi * I * (t ⟨m, hm⟩ / 2) = t ⟨m, hm⟩ * (Real.pi * I) by ring, div_mul_cancel₀ _ orthogonal_projection_compatibility,
      Complex.exp_log (div_ne_zero (hc _) (hc _)), mul_div_cancel₀ _ (hc _)]
  refine ⟨_, affine_combination_mem_target, ⟨s, cc, hs, n0, n1⟩, fun k _ hz hk => ?_⟩
  have hT := affine_combination_mem_target.1
  generalize p + idempotent_glue_mul g S = T at n0 n1 hk hT ⊢
  have sub : RationalAndLocalMatrixData k (definable_coordinate_bounds (is_admissible_matrix.co M T)) ⊆ (fun ω : analytic_index_space r → ℂ => definable_coordinate_bounds fun i : is_admissible_complex_matrix g r M => is_admissible_matrix.co M T i * ω i.1) '' Ω := by
    rintro _ ⟨σ, hσ, rfl⟩
    obtain ⟨T', -, -, exists_alg_equiv_of_fixed_values⟩ := b.analytic_polynomial_condition_13 g r M hg.field_tower_polynomial_criterion.1 hg.exists_independent_descent σ (hσ _ (by rw [SiegelGeometry.dou_100, double_pair_locus_pow_four hg.field_tower_polynomial_criterion.1]; exact zpow_mem hz _)) T hT
    obtain ⟨γ, hγ, T₁, h1, e1⟩ := (D.sep T hT T' exists_alg_equiv_of_fixed_values.2.1).1 (homogeneous_of_coordinate_eq (D.eval_ne_zero_iff_eventually hT)
      ((coordinate_estimates_map (filtered_matrix_expansion_transfer D exists_alg_equiv_of_fixed_values)).trans (funext fun i => hσ _ (hk i))))
    have e2 := coordinate_estimates_map exists_alg_equiv_of_fixed_values
    rw [e1, coordinate_estimate_eq (((combine_algebra_blocks.mem γ).1 hγ).2 T₁ h1.1)] at e2
    obtain ⟨S', hS', rfl⟩ := W T hT ▸ h1
    rw [funext (co_add_idempotent_glue l b.hB1 M hu hT hS')] at e2
    refine ⟨fun o => ex (centralizer_commute_image S' o / 2), Finset.mem_coe.2 (Fintype.mem_piFinset.2 fun o => ?_), e2⟩
    rw [Polynomial.mem_nthRootsFinset q0]
    rcases o with _ | m'
    · rw [centralizer_image_none, x0, one_pow]
    have : ∀ m : s, ∃ z : ℤ, q * (centralizer_commute_image S' (some m.1) * map_mod_principal (e m).1 m') = 2 * z := fun m => by
      have h := congrFun e2 ((some m.1, cc (some m.1)), (none, cc none))
      simp only [definable_coordinate_bounds, n1 _ m.2, centralizer_image_none, x0, mul_one, div_self n0, map_one, mul_div_cancel_left₀ _ n0] at h
      obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h
      obtain ⟨w, hw⟩ : (map_mod_principal (e m).1 m').den ∣ q := Finset.dvd_prod_of_mem (fun x : s × InvolutionPreservingRepresentation r => (map_mod_principal (e x.1).1 x.2).den)
        (Finset.mem_univ (m, m'))
      have a : centralizer_commute_image S' (some m.1) = 2 * n := mul_left_cancel₀ orthogonal_projection_compatibility (by linear_combination hn)
      have d : ((map_mod_principal (e m).1 m' : ℚ) : ℂ) * (map_mod_principal (e m).1 m').den = (map_mod_principal (e m).1 m').num := by
        exact_mod_cast Rat.mul_den_eq_num (map_mod_principal (e m).1 m')
      exact ⟨n * w * (map_mod_principal (e m).1 m').num, by rw [a, hw]; push_cast; linear_combination 2 * n * w * d⟩
    choose z hz using this
    rw [ex, ← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
    refine ⟨∑ m, z m, ?_⟩
    have : q * centralizer_commute_image S' (some m') = 2 * ∑ m, (z m : ℂ) := by
      rw [exp S' hS', Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ => hz m
    push_cast
    linear_combination Real.pi * I * this
  have fin := (Ω.finite_toSet.image _).subset sub
  refine ⟨fun i => ?_, (Set.ncard_le_ncard sub (Ω.finite_toSet.image _)).trans
    ((Set.ncard_image_le Ω.finite_toSet).trans_eq (Set.ncard_coe_finset _))⟩
  have : IsAlgebraic k (definable_coordinate_bounds (is_admissible_matrix.co M T) i) := (G.f.siegel_algebra_condition_1 k.toSubfield (SiegelGeometry.ArithmeticMatrixTheory.countable_algebraic_subfield _ fun a h => SiegelGeometry.ArithmeticMatrixTheory.is_algebraic_of_mem_1 k h)).2.1 _
    ((fin.image fun x => x i).countable.mono (by rintro _ ⟨σ, h, rfl⟩; exact ⟨_, ⟨σ, h, rfl⟩, rfl⟩))
  exact this.restrictScalars ℚ
end is_admissible_matrix.galois_equivariant_correspondence_growth
