module
public import P.RationalEvalOfProjectiveValuation_M45519
public import P.AevalOptionEqEval_M97547
public import P.HomogeneousAevalEqZeroIff_M21006
public import P.ProjectiveChartTransition_M43467
public import P.PointDerivationCoordinateAdd_M91400
public import P.PointGrowthBound_M90016
public import P.SpecializationComparison_M44924
public import P.Jump_M35996

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1
open w_arith.V.EffectiveForm_1 has_normalized_valuation

theorem has_normalized_valuation_holds : has_normalized_valuation := by
  intro _ G G' blo_104 hT h_loc_9608 h_loc_4848 torsion_points S g θ hS Ω _ _ _ _ _ _ P o ξ T hP hbasis
  classical
  have hG : Num_100 G := blo_104.1
  have h_le_8207 : Lift G G' := blo_104.lift
  obtain ⟨_, hlo_122, -⟩ := id hS
  have hr : S.r + 1 ≤ g := hlo_122.2.2.2.1
  have h_le_6218 : S.ω.g ≤ g := hlo_122.2.2.2.2.2.1
  have height_linear_forms_le : ∀ {x i : ℕ}, x ≤ G^[i] g → i ≤ 99 → x ≤ G' g := fun hx hi => h_le_8207.le hx hi
  obtain ⟨C, ⟨Γ⟩⟩ := h_loc_9608 S g θ hS Ω P o ξ T hP hbasis
  have : IsScalarTower S.k C Ω := IsScalarTower.of_algebraMap_eq fun c => by
    rw [IsScalarTower.algebraMap_apply S.k S.E Ω, IsScalarTower.algebraMap_apply S.k S.E C,
      ← IsScalarTower.algebraMap_apply S.E C Ω]
  obtain ⟨Q, η, H, δ, o', b, T', hη, hQ, h_loc_22427, -, hδ, hH, h_mem_412, h_mem_15⟩ :=
    h_loc_4848 S (G g) θ (hS.mono (hG.weight_lt_of_boundary_bound g).le) Ω C P o ξ Γ
  subst hδ
  set f := IsScalarTower.toAlgHom S.k C Ω
  have hQf : (S.G.map S.homogeneous f Q).BaseChangeCompatibility fun l => f (η l) := S.G.base_change_compatibility_map S.homogeneous f hQ
  have h_mem_1452 : S.ω.projective_chart_condition_1 o fun l => f (η l) :=
    ⟨hη.1, show f (η o) = 1 by rw [hη.2.1, map_one], fun i => by
      rw [← MvPolynomial.comp_aeval_apply, hη.2.2 i, map_zero]⟩
  have h_loc_17807 : ∀ l, Alg_102 (G^[3] g) (fun t : T => ξ t) (f (η l)) := fun l =>
    point_growth_bound hG hT hbasis Γ (h_loc_22427 l)
  obtain ⟨a, w, hw, hfix, log_height_le_of_size_bound⟩ := growth_duality_for_homogeneous_points hG hT hS hP hbasis Γ
  have h_loc_193 : ∀ l, Alg_102 (G^[40] (G^[3] g)) w (f (η l)) := fun l =>
    log_height_le_of_size_bound _ (η l) (hG.le_iterate_of_growth 3 g) (h_loc_17807 l)
  obtain ⟨n, form_nonneg_of_mem, hnle, h_le_2403⟩ := exists_monic_polynomial_and_interpolator P hw hfix hQf h_loc_193 hH
  have hM : G^[40] (G^[3] g) ≤ G^[43] g := hG.iterate_le_iterate_add_1 40 le_rfl
  have hn : n ≤ G' g := by
    refine height_linear_forms_le (i := 45) (hnle.trans (hG.factorial_mul_exp_pow_le (hG.pow_le_span_bounded_monomials hM ?_))) (by norm_num)
    exact hr.trans (hG.le_iterate_of_growth 43 g)
  have h2g : 2 * g ≤ G^[1] g := by simpa [two_mul] using hG.lev_100 (i := 0) le_rfl le_rfl
  have h_le_1022 : 2 * G (G g) ≤ G^[3] g := by
    simpa [two_mul] using hG.lev_100 (i := 2) (x := G (G g)) (y := G (G g)) le_rfl le_rfl
  obtain ⟨V₁, hV₁, hτ₁⟩ := torsion_point_coordinate_bound torsion_points (hP.mono (by omega : g ≤ 2 * g)) (by omega : 2 * (S.r + 1) ≤ 2 * g)
  have h_le_5658 : g ≤ G (G g) := (hG.weight_lt_of_boundary_bound g).le.trans (hG.weight_lt_of_boundary_bound (G g)).le
  obtain ⟨V₂, hV₂, hτ₂⟩ := torsion_point_coordinate_bound torsion_points (h_mem_15.mono (by omega : G (G g) ≤ 2 * G (G g)))
    (by omega : 2 * (S.r + 1) ≤ 2 * G (G g))
  set V₃ : Finset S.E := Finset.univ.image fun ib : Fin Γ.p × Fin S.ω.g => Γ.lam ib.1 ib.2
  have hp : Γ.p ≤ G g := by have := Γ.card; omega
  have hV₃ : bounded_exceptional_finset (G^[2] g) V₃ := by
    refine ⟨Finset.card_image_le.trans ?_, fun t ht => ?_⟩
    · rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
      exact hG.mat_101 (i := 1) hp (h_le_6218.trans (hG.le_iterate_of_growth 1 g))
    · obtain ⟨⟨i, c⟩, -, rfl⟩ := Finset.mem_image.1 ht
      exact (Γ.exceptional_parameter i c).1.mono (hG.le_iterate_of_growth 1 (G g))
  have hV : bounded_exceptional_finset (G' g) (V₁ ∪ V₂ ∪ V₃) := by
    refine ((hV₁.homogeneous_ideal_linear_specialization hV₂).homogeneous_ideal_linear_specialization hV₃).mono (height_linear_forms_le (i := 7) ?_ (by norm_num))
    have e1 : G (2 * g) ≤ G^[5] g := hG.up (hG.apply_le_iterate_succ h2g) (by norm_num)
    have e2 : G (2 * G (G g)) ≤ G^[5] g := hG.up (hG.apply_le_iterate_succ h_le_1022) (by norm_num)
    have spe_100 : G^[2] g ≤ G^[5] g := hG.iterate_le_size_add_mul (by norm_num) le_rfl
    have h_loc_20796 := hG.lev_100 e1 e2
    have h_loc_9462 := hG.lev_100 (hG.up h_loc_20796 (le_refl 6)) (hG.up spe_100 (by norm_num : 5 ≤ 6))
    exact h_loc_9462
  have h_loc_18204 : ∀ D : Derivation S.E Ω Ω, (∀ i, ∑ c, Γ.lam i c • S.point_derivation_coordinate D P c = 0) → ∀ l, D (f (η l)) = 0 := by
    intro D hD l
    have hu := (Γ.kernel D).2 hD
    have halg := (Γ.closure (f (η l))).1 ⟨η l, rfl⟩
    exact IntegralExtensions_2.derivation_eq_zero_of_is_algebraic_over_adjoin (D.restrictScalars ℚ)
      (S := Set.range fun i => algebraMap C Ω (Γ.u i)) (by rintro _ ⟨i, rfl⟩; exact hu i) halg
  have h_loc_23466 : ∀ τ : S.E ≃ₐ[S.k] S.E, (∀ t ∈ V₁ ∪ V₂ ∪ V₃, τ t = t) → ∀ x,
      (x ∈ S.binary_witt_polynomials P ↔ S.arithmeticAction_1 τ x ∈ S.binary_witt_polynomials P) ∧ (x ∈ H ↔ S.arithmeticAction_1 τ x ∈ H) := by
    intro τ hτ x
    refine ⟨hτ₁ τ (fun t ht => hτ t (by simp [ht])) x, ?_⟩
    have h2 := hτ₂ τ (fun t ht => hτ t (by simp [ht])) x
    rwa [hH] at h2
  exact ⟨
    { H := H
      Q := S.G.map S.homogeneous f Q
      η := fun l => f (η l)
      p := Γ.p
      lam := Γ.lam
      n := n
      V := V₁ ∪ V₂ ∪ V₃
      sized := hP.mono (height_linear_forms_le (i := 0) le_rfl (by norm_num))
      basis := hbasis
      is_unit_of_invertible_change := ⟨h_mem_1452, hQf, fun l => (h_loc_17807 l).mono (height_linear_forms_le le_rfl (by norm_num))⟩
      polynomial_component_1 := hH
      alg_of_size_sub := ⟨o', b, T', h_mem_15.mono (height_linear_forms_le (i := 2) le_rfl (by norm_num))⟩
      le := h_mem_412
      exists_pow_eq_point := add_subgroup_condition_of_stabilizer _ hH
      index := ⟨form_nonneg_of_mem, hn, h_le_2403⟩
      constants := ⟨hV, hp.trans (height_linear_forms_le (i := 1) le_rfl (by norm_num)), fun i c =>
        Finset.mem_union_right _ (Finset.mem_image.2 ⟨(i, c), Finset.mem_univ _, rfl⟩)⟩
      frame := Γ.constant
      scalar_mul_matrix_eq_zero := h_loc_18204
      polynomial_condition_of_descent := h_loc_23466 }⟩

end Corollaries_1.LogCotangent_1
