import P.TangentMinorCrossIdentity_M55987
import P.AevalSmulOfIsHomogeneous_M34263

namespace AbelianSetting_1.SemiAbelianExtension

open CategoryTheory AlgebraicGeometry MonObj MvPolynomial Corollaries_1.LogCotangent_1

noncomputable section

namespace arithmetic_geometry_condition_2

theorem mem_open_iff_residue_preimage_top {X : Scheme} (x : X) (U : X.Opens) : x ∈ U ↔ ⊤ ≤ X.fromSpecResidueField x ⁻¹ᵁ U := by
  constructor
  · intro h s _
    change (X.fromSpecResidueField x) s ∈ U
    rwa [Scheme.fromSpecResidueField_apply]
  · intro h
    obtain ⟨s⟩ : Nonempty (Spec (X.residueField x)) := inferInstanceAs (Nonempty (PrimeSpectrum _))
    have hs := h (show s ∈ (⊤ : (Spec (X.residueField x)).Opens) from trivial)
    change (X.fromSpecResidueField x) s ∈ U at hs
    rwa [Scheme.fromSpecResidueField_apply] at hs

variable {K : Ground_1} {r : ℕ} {κ : Type} {ρ : κ → MvPolynomial (Fin (r + 1)) K} {G : SemiAbelianExtension K}
  {T : PolynomialGroupFunctor ρ}
  {ψ : ∀ (R : Type) [CommRing R] [Algebra K R], T.WittCoordinateLift R ≃+ Additive (Over.mk (specMap_1 (algebraMap K R)) ⟶ G.X)}
  (hψ : ring_relation_condition T ψ)

omit hψ in
theorem exists_spec_map_of_point (x : G.X.left) : ∃ (L : Type) (_ : Field L) (_ : Algebra K L)
    (f : Spec (.of L) ⟶ G.X.left), f ≫ G.X.hom = specMap_1 (algebraMap K L) ∧
      ∀ U : G.X.left.Opens, x ∈ U ↔ ⊤ ≤ f ⁻¹ᵁ U :=
  ⟨G.X.left.residueField x, inferInstance,
    RingHom.toAlgebra (Spec.preimage (G.X.left.fromSpecResidueField x ≫ G.X.hom)).hom,
    G.X.left.fromSpecResidueField x, (Spec.map_preimage _).symm, mem_open_iff_residue_preimage_top x⟩

theorem smooth_coordinate_opens_cover : ⨆ j : {j // T.AnalyticGroupCoordinatesAtOne j}, coordinate_open hψ j.1 = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  obtain ⟨L, _, _, f, hK, hmem⟩ := exists_spec_map_of_point (G := G) x
  have hP := filtered_witt_construction_compatibility (ψ := ψ) f hK
  obtain ⟨j, y, hy⟩ := T.cover (filtered_witt_construction (ψ := ψ) f hK)
  have h := (coordinate_open_iff_etale_solution hψ _ j).2 ⟨y, hy⟩
  rw [hP] at h
  exact TopologicalSpace.Opens.mem_iSup.2 ⟨⟨j, T.smooth_coordinates_of_affine_open hy⟩, (hmem _).2 h⟩

variable {j : Fin (r + 1)} (hj : T.AnalyticGroupCoordinatesAtOne j)

theorem coordinate_open_inf_eq_basic_open {i : Fin (r + 1)} (hi : T.AnalyticGroupCoordinatesAtOne i) :
    coordinate_open hψ j ⊓ coordinate_open hψ i = G.X.left.basicOpen (tangent_minor_cross_identity hψ hj i) := by
  ext x
  obtain ⟨L, _, _, f, hK, hmem⟩ := exists_spec_map_of_point (G := G) x
  have hP := filtered_witt_construction_compatibility (ψ := ψ) f hK
  rw [SetLike.mem_coe, SetLike.mem_coe, TopologicalSpace.Opens.mem_inf, hmem, hmem, hmem, ← hP]
  constructor
  · rintro ⟨hxj, hxi⟩
    exact (preimage_basic_open_top_iff_unit hxj _).2 ((coordinate_open_iff_is_unit hψ hj hi _ hxj).1 hxi)
  · intro hx
    have hxj : ⊤ ≤ _ ⁻¹ᵁ coordinate_open hψ j := 
      hx.trans (Scheme.Hom.preimage_mono _ (G.X.left.basicOpen_le (tangent_minor_cross_identity hψ hj i)))
    exact ⟨hxj, (coordinate_open_iff_is_unit hψ hj hi _ hxj).2 ((preimage_basic_open_top_iff_unit hxj _).1 hx)⟩

theorem tangent_minor_value_eq {i : Fin (r + 1)} (hi : T.AnalyticGroupCoordinatesAtOne i) {R : Type} [CommRing R]
    (P : Spec (.of R) ⟶ G.X.left) (h_i : ⊤ ≤ P ⁻¹ᵁ coordinate_open hψ i) (h_arg_11137 : ⊤ ≤ P ⁻¹ᵁ coordinate_open hψ j)
    (l : Fin (r + 1)) : value_1 P _ (tangent_minor_cross_identity hψ hj l) = value_1 P _ (tangent_minor_cross_identity hψ hj i) * value_1 P _ (tangent_minor_cross_identity hψ hi l) := by
  letI : Algebra K R := (Spec.preimage (P ≫ G.X.hom)).hom.toAlgebra
  have hK : P ≫ G.X.hom = specMap_1 (algebraMap K R) := (Spec.map_preimage _).symm
  have hP := filtered_witt_construction_compatibility (ψ := ψ) P hK
  have h_loc_16234 := etale_solution_of_tangent_minors hψ hj (filtered_witt_construction (ψ := ψ) P hK) (by rw [hP]; exact h_arg_11137)
  have h_loc_25031 := etale_solution_of_tangent_minors hψ hi (filtered_witt_construction (ψ := ψ) P hK) (by rw [hP]; exact h_i)
  rw [hP] at h_loc_16234 h_loc_25031
  exact congrFun (T.integral_scheme_condition_1 h_loc_16234 h_loc_25031) l

omit hj in
def exists_curve_derivation_bound : G.AffineRatioCover (r + 1) where
  AnalyticGroupCoordinatesAtOne := T.AnalyticGroupCoordinatesAtOne
  domain j := coordinate_open hψ j.1
  ratio j := tangent_minor_cross_identity hψ j.2
  affine j := is_affine_open_coordinate_open j.2 hψ
  cover := smooth_coordinate_opens_cover hψ
  tangent_minor_self_eq_one j := tangent_minor_self_eq_one hψ j.2
  inf_eq i j := coordinate_open_inf_eq_basic_open hψ j.2 i.2
  ratio_mul _ _ P i j l hi hj := tangent_minor_value_eq hψ j.2 i.2 P hi hj l
  generate j s := by
    obtain ⟨p, hp⟩ := eval_coordinate_section_1 hψ j.2 s
    exact ⟨p, fun R _ e P h => hp R e P.left (Over.w P) h⟩

omit hj in
theorem base_change_iff_point_condition (P : T.WittCoordinateLift Algebraic_1) (y : Fin (r + 1) → Algebraic_1) :
    T.BaseChangeCompatibility P y ↔ (exists_curve_derivation_bound hψ).affine_ratio_cover_point_coordinates (ψ Algebraic_1 P).toMul y := by
  constructor
  · rintro ⟨j, hy, hat⟩
    have hj := T.smooth_coordinates_of_affine_open hat
    have h := (coordinate_open_iff_etale_solution hψ P j).2 ⟨_, hat⟩
    refine ⟨⟨j, hj⟩, h, hy, fun i => ?_⟩
    have e := congrFun (T.integral_scheme_condition_1 hat (etale_solution_of_tangent_minors hψ hj P h)) i
    simp only [Pi.smul_apply, smul_eq_mul] at e
    rw [inv_mul_cancel₀ hy, _root_.one_mul] at e
    change y i = y j * value_1 _ _ (tangent_minor_cross_identity hψ hj i)
    rw [← e, ← _root_.mul_assoc, mul_inv_cancel₀ hy, _root_.one_mul]
  · rintro ⟨⟨j, hj⟩, h, hy, wed_100⟩
    refine ⟨j, hy, ?_⟩
    convert etale_solution_of_tangent_minors hψ hj P h using 1
    funext i
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [wed_100 i, ← _root_.mul_assoc, inv_mul_cancel₀ hy, _root_.one_mul]
    rfl

end arithmetic_geometry_condition_2

open arithmetic_geometry_condition_2 in
theorem arithmetic_geometry_condition_holds_1 : arithmetic_geometry_condition_2 := by
  intro K G r κ ρ T ψ hψ
  exact ⟨⟨exists_curve_derivation_bound hψ, fun _ => Iff.rfl, base_change_iff_point_condition hψ⟩, range_subset_iff_aeval_zero hψ⟩

end

end AbelianSetting_1.SemiAbelianExtension
