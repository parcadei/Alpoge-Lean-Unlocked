import P.ExistsCommonNumberField_M16605

namespace AbelianSetting_1.SemiAbelianExtension

open CategoryTheory AlgebraicGeometry MonObj MvPolynomial Corollaries_1.LogCotangent_1

noncomputable section

namespace arithmetic_geometry_condition_2

variable {K : Ground_1} {r : ℕ} {κ : Type} {ρ : κ → MvPolynomial (Fin (r + 1)) K} {G : SemiAbelianExtension K}
  {T : PolynomialGroupFunctor ρ}
  {ψ : ∀ (R : Type) [CommRing R] [Algebra K R], T.WittCoordinateLift R ≃+ Additive (Over.mk (specMap_1 (algebraMap K R)) ⟶ G.X)}
  (hψ : ring_relation_condition T ψ) {j : Fin (r + 1)} (hj : T.AnalyticGroupCoordinatesAtOne j)

def constants_1 : K →+* Γ(G.X.left, coordinate_open hψ j) :=
  (Spec.preimage ((is_affine_open_coordinate_open hj hψ).fromSpec ≫ G.X.hom)).hom

theorem spec_sections_comp_over :
    (is_affine_open_coordinate_open hj hψ).fromSpec ≫ G.X.hom = specMap_1 (constants_1 hψ hj) :=
  (Spec.map_preimage _).symm

theorem affine_point_eval_constants {R : Type} [CommRing R] (e : K →+* R) (P : Spec (.of R) ⟶ G.X.left)
    (hP : P ≫ G.X.hom = specMap_1 e) (h : ⊤ ≤ P ⁻¹ᵁ coordinate_open hψ j) : (affine_point_eval h).comp (constants_1 hψ hj) = e := by
  rw [← affine_eval_recovers_point (is_affine_open_coordinate_open hj hψ) h, Category.assoc, spec_sections_comp_over] at hP
  simp only [specMap_1, ← Spec.map_comp, ← CommRingCat.ofHom_comp] at hP
  exact congrArg CommRingCat.Hom.hom (Spec.map_injective hP)

theorem exists_separable_polynomial_relation : ∃ x : Fin (r + 1) → Γ(G.X.left, coordinate_open hψ j),
    letI := (constants_1 hψ hj).toAlgebra
    T.EtaleSolution (filtered_witt_construction (ψ := ψ) (is_affine_open_coordinate_open hj hψ).fromSpec (spec_sections_comp_over hψ hj)) j x := by
  letI := (constants_1 hψ hj).toAlgebra
  refine (coordinate_open_iff_etale_solution hψ _ j).1 ?_
  rw [filtered_witt_construction_compatibility, (is_affine_open_coordinate_open hj hψ).fromSpec_preimage_self]

def tangent_minor_cross_identity : Fin (r + 1) → Γ(G.X.left, coordinate_open hψ j) := (exists_separable_polynomial_relation hψ hj).choose

theorem tangent_minor_self_eq_one : tangent_minor_cross_identity hψ hj j = 1 :=
  letI := (constants_1 hψ hj).toAlgebra
  (T.etale_solution_reindex_iff (exists_separable_polynomial_relation hψ hj).choose_spec).1

theorem etale_solution_of_tangent_minors {R : Type} [CommRing R] [Algebra K R] (P : T.WittCoordinateLift R)
    (h : ⊤ ≤ (ψ R P).toMul.left ⁻¹ᵁ coordinate_open hψ j) :
    T.EtaleSolution P j fun i => value_1 (ψ R P).toMul.left _ (tangent_minor_cross_identity hψ hj i) := by
  letI := (constants_1 hψ hj).toAlgebra
  have e₁ := affine_eval_recovers_point (is_affine_open_coordinate_open hj hψ) h
  have hc := affine_point_eval_constants hψ hj (algebraMap K R) _ (Over.w (ψ R P).toMul) h
  let eK : Γ(G.X.left, coordinate_open hψ j) →ₐ[K] R := { affine_point_eval h with commutes' := fun a => congrArg (· a) hc }
  have ht : T.map eK (filtered_witt_construction (ψ := ψ) _ (spec_sections_comp_over hψ hj)) = P :=
    witt_lift_ext_left (ψ := ψ) (by rw [hψ, filtered_witt_construction_compatibility]; exact e₁)
  have := T.etale_solution_map_iff eK (exists_separable_polynomial_relation hψ hj).choose_spec
  rw [ht] at this
  convert this using 2 with i
  exact value_eq_affine_point_eval h _

theorem blowup_coordinate_quotient_mk {R : Type} [CommRing R] [Algebra K R] (x : Fin (r + 1) → R) (h₁ : x j = 1)
    (h : ∀ i, aeval x (ρ i) = 0) (q : MvPolynomial (Fin (r + 1)) K) :
    blowup_chart_coordinate_1 x h₁ h (Ideal.Quotient.mk _ q) = aeval x q :=
  Ideal.Quotient.lift_mk _ _ _

theorem exists_polynomial_eval_representation (s : Γ(G.X.left, coordinate_open hψ j)) :
    ∃ p : MvPolynomial (Fin (r + 1)) K, s = p.eval₂ (constants_1 hψ hj) (tangent_minor_cross_identity hψ hj) := by
  letI := (constants_1 hψ hj).toAlgebra
  have hU := is_affine_open_coordinate_open hj hψ
  have hat := (exists_separable_polynomial_relation hψ hj).choose_spec
  have e₁ := etale_reindex_comp_localization hj hψ hat
  rw [filtered_witt_construction_compatibility] at e₁
  have e₂ := affine_eval_recovers_point hU (top_le_preimage_coordinate_open_1 hj hψ)
  rw [← e₂, ← Category.assoc] at e₁
  have e₃ := (cancel_mono hU.fromSpec).1 (e₁.symm.trans (Category.id_comp _).symm)
  simp only [specMap_1, ← Spec.map_comp] at e₃
  rw [← Spec.map_id] at e₃
  have e₄ := congrArg CommRingCat.Hom.hom (Spec.map_injective e₃)
  obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (affine_point_eval (top_le_preimage_coordinate_open_1 hj hψ) s)
  refine ⟨p, ?_⟩
  refine (RingHom.congr_fun e₄ s).symm.trans ?_
  simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply]
  rw [← hp, AlgHom.coe_toRingHom, blowup_coordinate_quotient_mk]
  rfl

theorem eval_coordinate_section_1 (s : Γ(G.X.left, coordinate_open hψ j)) :
    ∃ p : MvPolynomial (Fin (r + 1)) K, ∀ (R : Type) [CommRing R] (e : K →+* R) (P : Spec (.of R) ⟶ G.X.left),
      P ≫ G.X.hom = specMap_1 e → ∀ h : ⊤ ≤ P ⁻¹ᵁ coordinate_open hψ j,
        value_1 P _ s = p.eval₂ e fun i => value_1 P _ (tangent_minor_cross_identity hψ hj i) := by
  obtain ⟨p, rfl⟩ := exists_polynomial_eval_representation hψ hj s
  refine ⟨p, fun R _ e P hP h => ?_⟩
  rw [value_eq_affine_point_eval h, eval₂_comp_left, affine_point_eval_constants hψ hj e P hP h]
  congr 1
  funext i
  exact (value_eq_affine_point_eval h _).symm

include hj in
theorem coordinate_open_iff_is_unit {i : Fin (r + 1)} (hi : T.AnalyticGroupCoordinatesAtOne i) {R : Type} [CommRing R] [Algebra K R]
    (P : T.WittCoordinateLift R) (h : ⊤ ≤ (ψ R P).toMul.left ⁻¹ᵁ coordinate_open hψ j) :
    ⊤ ≤ (ψ R P).toMul.left ⁻¹ᵁ coordinate_open hψ i ↔ IsUnit (value_1 (ψ R P).toMul.left _ (tangent_minor_cross_identity hψ hj i)) := by
  have wed_100 := etale_solution_of_tangent_minors hψ hj P h
  rw [coordinate_open_iff_etale_solution]
  constructor
  · rintro ⟨y, hy⟩
    have e := congrFun (T.integral_scheme_condition_1 wed_100 hy) j
    rw [(T.etale_solution_reindex_iff wed_100).1, Pi.smul_apply, smul_eq_mul] at e
    exact IsUnit.of_mul_eq_one _ e.symm
  · rintro ⟨u, hu⟩
    refine ⟨_, T.smul hi wed_100 (u := ↑u⁻¹) ?_⟩
    rw [← hu, Units.inv_mul]

end arithmetic_geometry_condition_2

end

end AbelianSetting_1.SemiAbelianExtension
