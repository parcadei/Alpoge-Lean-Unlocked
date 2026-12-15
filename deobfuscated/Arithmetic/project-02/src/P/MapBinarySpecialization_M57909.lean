import P.Bounded_M98742
import P.EventuallyPlaneIntegralEstimate_M51342

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.ValuedSubspaces.bombieri_lang_height_hypothesis

open Module IntermediateFieldIndependence_2 IntermediateField
open scoped NNReal Classical Matrix

section Map

variable {F K : Type} [Field F] [Field K] [Algebra F K]

theorem map_mem_span_range_3 {W W' : Type} [AddCommGroup W] [Module F W] [AddCommGroup W'] [Module K W']
    (V : ValuationSubring K) [Module (V.comap (algebraMap F K)) W]
    [IsScalarTower (V.comap (algebraMap F K)) F W] [Module V W'] [IsScalarTower V K W'] (M : W →+ W')
    (hM : ∀ (c : F) y, M (c • y) = algebraMap F K c • M y) {S : Set W} {y : W}
    (hy : y ∈ Submodule.span (V.comap (algebraMap F K)) S) : M y ∈ Submodule.span V (M '' S) := by
  induction hy using Submodule.span_induction with
  | mem z hz => exact Submodule.subset_span ⟨z, hz, rfl⟩
  | zero => simp
  | add a c _ _ ha hc => rw [map_add]; exact add_mem ha hc
  | smul c z _ hz =>
    have hc : algebraMap F K c ∈ V := c.2
    have h1 : c • z = (c : F) • z := (algebraMap_smul F c z).symm
    have h2 : algebraMap F K c • M z = (⟨algebraMap F K c, hc⟩ : V) • M z :=
      algebraMap_smul K (⟨algebraMap F K c, hc⟩ : V) (M z)
    rw [h1, hM, h2]
    exact Submodule.smul_mem _ _ hz

theorem valuation_subring_scalar_tower_compatibility {W W' : Type} [AddCommGroup W] [Module F W] [AddCommGroup W'] [Module K W']
    (V : ValuationSubring K) [Module (V.comap (algebraMap F K)) W]
    [IsScalarTower (V.comap (algebraMap F K)) F W] [Module V W'] [IsScalarTower V K W'] (M : W →+ W')
    (hM : ∀ (c : F) y, M (c • y) = algebraMap F K c • M y) {S T : Set W}
    (h : Submodule.span (V.comap (algebraMap F K)) S = Submodule.span (V.comap (algebraMap F K)) T) :
    Submodule.span V (M '' S) = Submodule.span V (M '' T) := by
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨s, hs, rfl⟩
    exact map_mem_span_range_3 V M hM (h ▸ Submodule.subset_span hs)
  · rintro _ ⟨s, hs, rfl⟩
    exact map_mem_span_range_3 V M hM (h.symm ▸ Submodule.subset_span hs)

variable (F K) in
def map_germ_expressions (ρ : ℕ) : GermExpressionBound F ρ →+ GermExpressionBound K ρ where
  toFun g := (fun j => algebraMap F K (g.1 j), algebraMap F K g.2)
  map_zero' := Prod.ext (funext fun j => by simp) (by simp)
  map_add' g g' := Prod.ext (funext fun j => by simp) (by simp)

theorem valuation_map_smul {ρ : ℕ} (c : F) (g : GermExpressionBound F ρ) : map_germ_expressions F K ρ (c • g) = algebraMap F K c • map_germ_expressions F K ρ g :=
  Prod.ext (funext fun j => by simp [map_germ_expressions, Algebra.smul_def]) (by simp [map_germ_expressions, Algebra.smul_def])

variable (F K) in
def pair_add_hom : F × F →+ K × K :=
  AddMonoidHom.prodMap (algebraMap F K).toAddMonoidHom (algebraMap F K).toAddMonoidHom

theorem base_change_smul (c : F) (g : F × F) : pair_add_hom F K (c • g) = algebraMap F K c • pair_add_hom F K g :=
  Prod.ext (by simp [pair_add_hom, Algebra.smul_def]) (by simp [pair_add_hom, Algebra.smul_def])

end Map

section ArithmeticLevelConditions

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F]

theorem valuation_eq_sup_of_rank_one_bounds {ρ : ℕ} {P Q : Set (Fin ρ → Ω)} {G : Finset (GermExpressionBound F ρ)} {V : ValuationSubring F} {u x σ : F}
    (h : ValuativeRankOneBounds P Q G V u x σ) : V.valuation σ = G.sup fun g => V.valuation g.2 := by
  obtain ⟨p, -, -, w, hs⟩ := h
  let π := LinearMap.snd V (Fin ρ → F) F
  have h1 : ∀ g ∈ G, V.valuation g.2 ≤ V.valuation σ := by
    intro g hg
    have hg' : g ∈ Submodule.span V (G : Set (GermExpressionBound F ρ)) := Submodule.subset_span hg
    rw [hs] at hg'
    have h2 : π g ∈ (Submodule.span V ((fun e => u • up F e) '' P ∪ {(u / x) • up F p, (w, σ)})).map π :=
      Submodule.mem_map_of_mem hg'
    rw [Submodule.map_span] at h2
    have h3 : Submodule.span V (π '' ((fun e => u • up F e) '' P ∪ {(u / x) • up F p, (w, σ)})) ≤
        Submodule.span V ((({σ} : Finset F)) : Set F) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨z, hz, rfl⟩
      rcases hz with ⟨e, -, rfl⟩ | hz
      · simp [π, up]
      · rcases hz with rfl | rfl
        · simp [π, up]
        · exact Submodule.subset_span (by simp [π])
    have h4 := (mem_lattice_iff_valuation_le V {σ} g.2).1 (h3 h2)
    simpa using h4
  have h5 : (w, σ) ∈ Submodule.span V (G : Set (GermExpressionBound F ρ)) := by
    rw [hs]; exact Submodule.subset_span (Or.inr (by simp))
  have abv_100 : π (w, σ) ∈ (Submodule.span V (G : Set (GermExpressionBound F ρ))).map π := Submodule.mem_map_of_mem h5
  rw [Submodule.map_span] at abv_100
  have h7 : π '' (G : Set (GermExpressionBound F ρ)) = ((G.image Prod.snd : Finset F) : Set F) := by
    simp [π, Finset.coe_image]
  rw [h7] at abv_100
  have h_loc_9582 := (mem_lattice_iff_valuation_le V (G.image Prod.snd) σ).1 abv_100
  rw [Finset.sup_image] at h_loc_9582
  exact le_antisymm h_loc_9582 (Finset.sup_le h1)

end ArithmeticLevelConditions

end w_arith.ValuedFieldExtensions_5.ValuedSubspaces.bombieri_lang_height_hypothesis

namespace w_arith.ValuedFieldExtensions_5.ValuedSubspaces.bombieri_lang_height_hypothesis

open Module IntermediateFieldIndependence_2 IntermediateField
open scoped NNReal Classical Matrix

section Gen

variable {Ω F K : Type} [Field Ω] [Field F] [Field K] [Algebra F K]

theorem comap_valuation_sup_transfer (hG : finite_fiber_dedekind_condition) [IsAlgClosed K] (V : ValuationSubring K) {ι : Type} (s : Finset ι) (g : ι → F)
    (hg : (fun i : s => g i.1) ≠ 0) {u : F}
    (hu : (V.comap (algebraMap F K)).valuation u = s.sup fun i => (V.comap (algebraMap F K)).valuation (g i)) :
    GeneralPosition_1 (exists_multiple_of_eigenvalue_mem (algebraMap F K ∘ fun i : s => g i.1)) V (algebraMap F K u) := by
  have eva_108 : (algebraMap F K ∘ fun i : s => g i.1) ≠ 0 := by
    intro h; apply hg; funext i; simpa using congrFun h i
  rw [(hG K V).2.2.2 _ _ _ eva_108]
  obtain ⟨a, -, h1, h2⟩ := exists_common_valuation_max V (algebraMap F K) s g
  rw [(comap_valuation_eq_iff_image_valuation_eq V (algebraMap F K) u a).1 (hu.trans h1), ← h2, Finset.univ_eq_attach]
  exact (Finset.sup_attach s _).symm

theorem exceptional_set_iff_valuation_eq_max (hG : finite_fiber_dedekind_condition) [IsAlgClosed K] [Algebra Ω K] (V : ValuationSubring K) (t : Ω) (c : K) :
    GeneralPosition_1 (exi_113 K t) V c ↔ V.valuation c = max 1 (V.valuation (algebraMap Ω K t)) := by
  rw [exi_113, (hG K V).2.2.2 _ _ _ (by intro h; simpa using congrFun h 0)]
  simp [Fin.univ_succ]

variable [Algebra Ω F] [Algebra Ω K] [IsScalarTower Ω F K]

theorem base_change_smul_up {ρ : ℕ} (c : F) (e : Fin ρ → Ω) :
    map_germ_expressions F K ρ (c • up F e) = algebraMap F K c • up K e := by
  rw [valuation_map_smul]
  congr 1
  exact Prod.ext (funext fun j => by simp [map_germ_expressions, up, IsScalarTower.algebraMap_apply Ω F K]) (by simp [map_germ_expressions, up])

theorem map_binary_specialization {ρ : ℕ} (κ : Fin ρ → Ω) (g : GermExpressionBound F ρ) : lie_representation_of_adjoint_generation κ (map_germ_expressions F K ρ g) = pair_add_hom F K (lie_representation_of_adjoint_generation κ g) :=
  Prod.ext (by simp [lie_representation_of_adjoint_generation, map_germ_expressions, pair_add_hom, Algebra.smul_def, map_sum, IsScalarTower.algebraMap_apply Ω F K]) rfl

theorem coordinate_derivative_base_change_smul {a a' : F → F} {A A' : K → K}
    (h : ∀ φ, A (algebraMap F K φ) = algebraMap F K (a φ) ∧ A' (algebraMap F K φ) = algebraMap F K (a' φ))
    (s φ : F) : pair_add_hom F K (s • det_linear_evaluations_eq_det_mul_det a a' φ) = algebraMap F K s • det_linear_evaluations_eq_det_mul_det A A' (algebraMap F K φ) :=
  Prod.ext (by simp [pair_add_hom, det_linear_evaluations_eq_det_mul_det, (h φ).1, Algebra.smul_def]) (by simp [pair_add_hom, det_linear_evaluations_eq_det_mul_det, (h φ).2, Algebra.smul_def])

end Gen

end w_arith.ValuedFieldExtensions_5.ValuedSubspaces.bombieri_lang_height_hypothesis

namespace w_arith.ValuedFieldExtensions_5.ValuedSubspaces

open Module IntermediateFieldIndependence_2 IntermediateField discriminant_error_bound bombieri_lang_height_hypothesis
open scoped NNReal Classical Matrix

theorem intermediate_field_condition_holds_9 : intermediate_field_condition_12 := by
  intro k transcendence_basis_specialization_step hG h_arg_3740 h_loc_24806 L Ω F _ _ _ _ _ _ t hB hg ρ r E η ξ hE K _ _ _ _ hx B hBI A A' n d ν hA hF valuation_test_element hball
  have : IsAlgClosed K := hx.closed
  obtain ⟨b₀⟩ := k.exists_weighted_extension hB
  have h_loc_5708 : SmallRangeSequence E n d := (hF b₀).adm
  obtain ⟨⟨hlo_200, -⟩, hH⟩ := h_arg_3740 L Ω F t hB hg ρ r E η ξ hE
  obtain ⟨⟨hs0, -⟩, ⟨hg0, -⟩, -⟩ := hH n d h_loc_5708
  have hcomap : ∀ (b : AbsoluteValueExtensionPoint L t) (V : ValuationSubring K), PolynomialTraceRealization b.1 V → PolynomialTraceRealization b.1 (V.comap (algebraMap F K)) :=
    fun b V hV a ha => by
      rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]; exact hV a ha
  have key : ∀ (b : AbsoluteValueExtensionPoint L t) (V : ValuationSubring K), PolynomialTraceRealization b.1 V → ∃ u x σ : F, u ≠ 0 ∧ x ≠ 0 ∧ σ ≠ 0 ∧
      GeneralPosition_1 (continuous_dbar_norm_sq_sum K d) V (algebraMap F K u) ∧
      GeneralPosition_1 (extension_set_of_finset t K E) V (algebraMap F K σ / (algebraMap F K u * algebraMap F K x)) ∧
      GeneralPosition_1 (-le_iterate_succ_of_le_cube t K E d) V (algebraMap F K x) ∧ algebraMap F K x ∈ V ∧
      ValuativeRankOneBounds {v | ν b v ≤ 1} (eval_sum_smul_basis d) (((integral_and_residue_independent d).image (map_germ_expressions F K ρ) : Finset (GermExpressionBound K ρ)) : Set (GermExpressionBound K ρ)) V
        (algebraMap F K u) (algebraMap F K x) (algebraMap F K σ) ∧
      (V.comap (algebraMap F K)).valuation σ = exists_combined_theta_data d (V.comap (algebraMap F K)) ∧
      (V.comap (algebraMap F K)).valuation u = exists_injective_matrix_extension d (V.comap (algebraMap F K)) ∧
      (V.comap (algebraMap F K)).valuation σ ^ 3 * exists_ring_maps_with_nilpotent_images t E (V.comap (algebraMap F K)) =
        (V.comap (algebraMap F K)).valuation (x * u) ^ 3 * E.l.sup (V.comap (algebraMap F K)).valuation := by
    intro b V hV
    obtain ⟨u, x, σ, hu, hx0, hσ, finite_family_of_valuation_bound, hxV, h_loc_20222, heq⟩ := (hF b).exists_integral_tuple_of_valuation_bound _ (hcomap b V hV)
    obtain ⟨-, hgen, ten_101, -⟩ := hG K V
    have hlast := valuation_eq_sup_of_rank_one_bounds h_loc_20222
    rw [integral_and_residue_independent, Finset.sup_image] at hlast
    have fueter_polya_count : GeneralPosition_1 (continuous_dbar_norm_sq_sum K d) V (algebraMap F K u) := comap_valuation_sup_transfer hG V d (fun i => i.s) hs0 finite_family_of_valuation_bound
    have image_mem_span : GeneralPosition_1 (exists_multiple_of_eigenvalue_mem (algebraMap F K ∘ fun i : d => i.1.g.2)) V (algebraMap F K σ) :=
      comap_valuation_sup_transfer hG V d (fun i => i.g.2) hg0 hlast
    obtain ⟨a, -, harnack_imaginary_part, -⟩ := exists_common_valuation_max V (algebraMap F K) E.l fun q => q
    have admissible_polynomial_family_estimate : GeneralPosition_1 (exists_multiple_of_eigenvalue_mem (algebraMap F K ∘ fun q : E.l => q.1)) V (algebraMap F K a) :=
      comap_valuation_sup_transfer hG V E.l (fun q => q) hlo_200 harnack_imaginary_part.symm
    have h_loc_16547 : algebraMap Ω F t ∈ V.comap (algebraMap F K) ↔ algebraMap Ω K t ∈ V := by
      rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]
    let τ : F := if algebraMap Ω F t ∈ V.comap (algebraMap F K) then 1 else algebraMap Ω F t
    have h_le_4907 : τ ≠ 0 := by
      simp only [τ]
      split_ifs with h
      · exact one_ne_zero
      · exact fun h0 => h (h0 ▸ (V.comap (algebraMap F K)).zero_mem)
    have hτ' : (V.comap (algebraMap F K)).valuation τ =
        max 1 ((V.comap (algebraMap F K)).valuation (algebraMap Ω F t)) := by
      simp only [τ]
      split_ifs with h
      · rw [map_one, max_eq_left (((V.comap (algebraMap F K)).valuation_le_one_iff _).2 h)]
      · exact (max_eq_right (le_of_lt (not_le.1 (mt ((V.comap (algebraMap F K)).valuation_le_one_iff _).1 h)))).symm
    have hτ : V.valuation (algebraMap F K τ) = max 1 (V.valuation (algebraMap Ω K t)) := by
      simp only [τ]
      split_ifs with h
      · rw [map_one, map_one, max_eq_left ((V.valuation_le_one_iff _).2 (h_loc_16547.1 h))]
      · rw [← IsScalarTower.algebraMap_apply]
        exact (max_eq_right (le_of_lt (not_le.1 (mt (V.valuation_le_one_iff _).1 (mt h_loc_16547.2 h))))).symm
    have coordinate_valuation_data : GeneralPosition_1 (exi_113 K t) V (algebraMap F K τ) := (exceptional_set_iff_valuation_eq_max hG V t _).2 hτ
    have hlo_166 : exists_ring_maps_with_nilpotent_images t E (V.comap (algebraMap F K)) = (V.comap (algebraMap F K)).valuation τ ^ E.k := by
      rw [hτ']; rfl
    have heq' : (V.comap (algebraMap F K)).valuation (σ ^ 3 * τ ^ E.k) =
        (V.comap (algebraMap F K)).valuation ((x * u) ^ 3 * a) := by
      rw [map_mul, map_mul, map_pow, map_pow, map_pow, ← hlo_166, ← harnack_imaginary_part]
      exact heq
    have h_loc_12812 := (comap_valuation_eq_iff_image_valuation_eq V (algebraMap F K) _ _).1 heq'
    simp only [map_mul, map_pow] at h_loc_12812
    have hfu : algebraMap F K u ≠ 0 := (map_ne_zero _).2 hu
    have hfx : algebraMap F K x ≠ 0 := (map_ne_zero _).2 hx0
    have hfσ : algebraMap F K σ ≠ 0 := (map_ne_zero _).2 hσ
    have hfτ : algebraMap F K τ ≠ 0 := (map_ne_zero _).2 h_le_4907
    have g1 : GeneralPosition_1 (exists_multiple_of_eigenvalue_mem (algebraMap F K ∘ fun q : E.l => q.1) - (E.k : ℚ) • exi_113 K t) V
        (algebraMap F K a / algebraMap F K τ ^ E.k) := ((hgen _ _ admissible_polynomial_family_estimate).2.2.2 _ _ ((ten_101 _ _ E.k).1 coordinate_valuation_data)).2
    have g2 : GeneralPosition_1 (exists_multiple_of_eigenvalue_mem (algebraMap F K ∘ fun q : E.l => q.1) - (E.k : ℚ) • exi_113 K t) V
        ((algebraMap F K σ / (algebraMap F K u * algebraMap F K x)) ^ 3) := by
      refine ((hgen _ _ g1).2.2.1 _).2 ?_
      rw [map_pow, map_div₀, map_div₀, map_mul, map_pow, div_pow,
        div_eq_div_iff (pow_ne_zero _ (mul_ne_zero ((map_ne_zero _).2 hfu) ((map_ne_zero _).2 hfx)))
          (pow_ne_zero _ ((map_ne_zero _).2 hfτ)), h_loc_12812, mul_pow, mul_pow]
      ac_rfl
    have lift_compatibility_of_intertwining : GeneralPosition_1 (((3 : ℕ) : ℚ) • extension_set_of_finset t K E) V ((algebraMap F K σ / (algebraMap F K u * algebraMap F K x)) ^ 3) := by
      rw [extension_set_of_finset, smul_smul]
      norm_num
      exact g2
    have growth_coordinate_locus := (ten_101 _ _ 3).2 (by norm_num) lift_compatibility_of_intertwining
    have level_subgroup_of_matrix_and_polynomial := ((hgen _ _ fueter_polya_count).2.2.2 _ _ growth_coordinate_locus).1
    have polynomial_bound_of_joint_filtration : GeneralPosition_1 (le_iterate_succ_of_le_cube t K E d) V _ := ((hgen _ _ level_subgroup_of_matrix_and_polynomial).2.2.2 _ _ image_mem_span).2
    have determinant_bounds_of_local_subgroups := (hgen _ _ polynomial_bound_of_joint_filtration).2.1
    have hθ : algebraMap F K u * (algebraMap F K σ / (algebraMap F K u * algebraMap F K x)) / algebraMap F K σ =
        (algebraMap F K x)⁻¹ := by
      field_simp
    rw [hθ, inv_inv] at determinant_bounds_of_local_subgroups
    refine ⟨u, x, σ, hu, hx0, hσ, fueter_polya_count, growth_coordinate_locus, determinant_bounds_of_local_subgroups, hxV, ?_, hlast.trans rfl, finite_family_of_valuation_bound, heq⟩
    obtain ⟨p, hp, hp₀, w, hs⟩ := h_loc_20222
    have h_loc_15980 : exists_ball_differentiable_scaled_chart b.1 d = {v | ν b v ≤ 1} := Set.ext fun v => (hball b v).symm
    refine ⟨p, h_loc_15980 ▸ hp, hp₀, fun j => algebraMap F K (w j), ?_⟩
    have h := valuation_subring_scalar_tower_compatibility V (map_germ_expressions F K ρ) valuation_map_smul hs
    rw [Finset.coe_image, h, Set.image_union, Set.image_image, Set.image_insert_eq, Set.image_singleton, h_loc_15980]
    simp only [base_change_smul_up, map_div₀]
    rfl
  refine ⟨⟨1, one_ne_zero, fun V hV u' hu' => ?_⟩, (integral_and_residue_independent d).image (map_germ_expressions F K ρ), ⟨valuation_test_element, ?_, ?_, ?_⟩⟩
  ·
    obtain ⟨b, hb⟩ := (transcendence_basis_specialization_step.under L Ω t hB K V).1.1 hV
    obtain ⟨u, x, σ, -, -, -, -, -, pol_113, hxV, -⟩ := key b V hb
    obtain ⟨-, hgen, -, -⟩ := hG K V
    have continuous_polynomial_of_lie_reduction := (hgen _ _ pol_113).2.1
    rw [neg_neg] at continuous_polynomial_of_lie_reduction
    have wed_100 := ((hgen _ _ continuous_polynomial_of_lie_reduction).2.2.1 u').1 hu'
    rw [← V.valuation_le_one_iff, map_div₀, map_one, wed_100, map_inv₀, one_div, inv_inv]
    exact (V.valuation_le_one_iff _).2 hxV
  · intro b V hV
    obtain ⟨u, x, σ, hu, hx0, -, fueter_polya_count, growth_coordinate_locus, pol_113, hxV, h_loc_20222, -⟩ := key b V hV
    refine ⟨_, _, _, fueter_polya_count, growth_coordinate_locus, pol_113, hxV, ?_⟩
    have hfu : algebraMap F K u ≠ 0 := (map_ne_zero _).2 hu
    have hfx : algebraMap F K x ≠ 0 := (map_ne_zero _).2 hx0
    have hθ : algebraMap F K u * (algebraMap F K σ / (algebraMap F K u * algebraMap F K x)) * algebraMap F K x =
        algebraMap F K σ := by
      field_simp
    rw [hθ]
    exact h_loc_20222
  · refine uniform_extension_mono (h_loc_24806 L Ω F t hB hg ρ r E η ξ hE n d h_loc_5708) fun b hb V hV => ?_
    obtain ⟨h_le_3305, h_loc_7078, hpe⟩ := hb.2.2.2.2 _ (hcomap b V hV)
    obtain ⟨u, x, σ, -, -, -, -, -, pol_113, -, -, hsg, finite_family_of_valuation_bound, heq⟩ := key b V hV
    have h_ne_zero_1158 : exists_ring_maps_with_nilpotent_images t E (V.comap (algebraMap F K)) ≠ 0 :=
      pow_ne_zero _ (ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left _ _)))
    have int_109 : exists_combined_theta_data d (V.comap (algebraMap F K)) ^ 3 * exists_ring_maps_with_nilpotent_images t E (V.comap (algebraMap F K)) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ h_loc_7078) h_ne_zero_1158
    rw [hsg, map_mul, mul_pow, finite_family_of_valuation_bound, mul_assoc, ← hpe] at heq
    have h3 : (V.comap (algebraMap F K)).valuation (x ^ 3) = (V.comap (algebraMap F K)).valuation 1 := by
      rw [map_pow, map_one]
      exact mul_right_cancel₀ int_109 (heq.symm.trans (one_mul _).symm)
    have h_loc_18297 := (comap_valuation_eq_iff_image_valuation_eq V (algebraMap F K) _ _).1 h3
    rw [map_pow, map_one, map_pow] at h_loc_18297
    obtain ⟨-, hgen, ten_101, -⟩ := hG K V
    have continuous_polynomial_of_lie_reduction := (hgen _ _ pol_113).2.1
    rw [neg_neg] at continuous_polynomial_of_lie_reduction
    have matrix_bound_of_auxiliary_estimates : GeneralPosition_1 (((3 : ℕ) : ℚ) • le_iterate_succ_of_le_cube t K E d) V (1 ^ 3) := by
      refine ((hgen _ _ ((ten_101 _ _ 3).1 continuous_polynomial_of_lie_reduction)).2.2.1 _).2 ?_
      rw [one_pow, map_one, map_pow, map_inv₀, inv_pow, h_loc_18297, map_one, inv_one]
    exact (ten_101 _ _ 3).2 (by norm_num) matrix_bound_of_auxiliary_estimates
  · refine ⟨(d.image ValuedLinearData.φ).image (algebraMap F K), fun V hV u' hu' g hg => ?_⟩
    obtain ⟨b, hb⟩ := (transcendence_basis_specialization_step.under L Ω t hB K V).1.1 hV
    obtain ⟨u, x, σ, -, -, -, fueter_polya_count, -, -, -, -, -, finite_family_of_valuation_bound, -⟩ := key b V hb
    obtain ⟨-, hgen, -, -⟩ := hG K V
    have hu0 := (hgen _ _ hu').1
    have wed_100 := ((hgen _ _ fueter_polya_count).2.2.1 u').1 hu'
    obtain ⟨symmetric_shear_conjugation, hg0, rfl⟩ := Finset.mem_image.1 hg
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hg0
    have exh_100 := (hF b).log _ (hcomap b V hb) i hi
    have hm := map_mem_span_range_3 V (pair_add_hom F K) base_change_smul exh_100
    rw [map_binary_specialization]
    refine Submodule.span_le.2 ?_ hm
    rintro _ ⟨ω, ⟨i', hi', i'', hi'', rfl⟩, rfl⟩
    rw [coordinate_derivative_base_change_smul hA]
    have hle : V.valuation (algebraMap F K i'.s) ≤ V.valuation u' := by
      rw [wed_100]
      refine (valuation_comap_le_iff_map_le V (algebraMap F K) _ _).1 ?_
      rw [finite_family_of_valuation_bound]
      exact Finset.le_sup (f := fun i => (V.comap (algebraMap F K)).valuation i.s) hi'
    have hmem : algebraMap F K i'.s / u' ∈ V := (valuation_aeval_le_pow V hu0).1 hle
    have he : algebraMap F K i'.s • det_linear_evaluations_eq_det_mul_det A A' (algebraMap F K i''.φ) =
        (algebraMap F K i'.s / u') • (u' • det_linear_evaluations_eq_det_mul_det A A' (algebraMap F K i''.φ)) := by
      rw [smul_smul, div_mul_cancel₀ _ hu0]
    rw [he]
    exact smul_mem_integral_differential_span hmem (Submodule.subset_span ⟨_, Finset.mem_coe.2
      (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hi'')), rfl⟩)

end w_arith.ValuedFieldExtensions_5.ValuedSubspaces
