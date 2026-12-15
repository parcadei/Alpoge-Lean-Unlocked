import Mathlib
import R.ExistsGeometricBoundOfGenerators_M86160
import R.ChartConditionIffExistsCoordinates_M86516
import R.EtaleCoordinateChart_M97060
import R.SmoothChartLift_M09307
import R.CoordinateIdealSpanRestriction_M33473
import R.MemSupportComapOfMemSupport_M17658
import R.GeometricFieldCondition_M75363

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemeGeometry_7

def block_indices (c d : ℕ) : Finset (Fin (c + d)) :=
  (Finset.univ : Finset (Fin c)).image (Fin.castAdd d)

theorem left_indices_eq_image (c d : ℕ) :
    block_indices c d = (Finset.univ : Finset (Fin c)).image (Fin.castAdd d) := rfl

theorem card_initial_block (c d : ℕ) : (block_indices c d).card = c := by
  have hinj : Function.Injective (Fin.castAdd d : Fin c → Fin (c + d)) := by
    intro a b hab
    have wed_100 : ((Fin.castAdd d a : Fin (c + d)) : ℕ) = ((Fin.castAdd d b : Fin (c + d)) : ℕ) :=
      congrArg (fun z : Fin (c + d) => (z : ℕ)) hab
    exact Fin.ext wed_100
  rw [left_indices_eq_image, Finset.card_image_of_injective _ hinj, Finset.card_univ,
    Fintype.card_fin]

private theorem mem_inclusion_image {X' : Scheme.{u}} (U : X'.Opens)
    (V : U.toScheme.Opens) (y : X') (hy : y ∈ U) (h : (⟨y, hy⟩ : ↥U) ∈ V) :
    y ∈ U.ι ''ᵁ V := by
  exact ⟨⟨y, hy⟩, h, rfl⟩

private theorem range_comp_inclusions {X' : Scheme.{u}} (U : X'.Opens) (V : U.toScheme.Opens) :
    Set.range ((V.ι ≫ U.ι).base) = (↑(U.ι ''ᵁ V) : Set ↥X') := by
  ext z
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨_, w.2, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨⟨a, ha⟩, rfl⟩

private def coordinate_space_chart (k : Type u) [Field k] (c : ℕ) :
    EtaleCoordinateChart (structure_morphism k c) (⊤ : (coordinate_space k c).Opens) c where
  map := (⊤ : (coordinate_space k c).Opens).ι
  scheme_relation := rfl
  scheme_compatibility_2 := inferInstance

private theorem standard_chart_map (k : Type u) [Field k] (c : ℕ) :
    (coordinate_space_chart k c).map = (⊤ : (coordinate_space k c).Opens).ι := rfl

private theorem standard_chart_full_stratum (k : Type u) [Field k] (c : ℕ) :
    restrict_ideal_sheaf (coordinate_ideal_sheaf k c (Finset.univ : Finset (Fin c)))
      (⊤ : (coordinate_space k c).Opens) = (coordinate_space_chart k c).coordinate_stratum_ideal_1 Finset.univ := by
  rw [restrict_ideal_sheaf_eq_comap_1, EtaleCoordinateChart.coordinate_ideal_eq_comap, standard_chart_map]

theorem restrict_restrict_coordinate_ideal {X' : Scheme.{u}} {k : Type u} [Field k]
    (p : X' ⟶ Spec (CommRingCat.of k)) (U : X'.Opens) (V : U.toScheme.Opens) (n : ℕ)
    (ch : EtaleCoordinateChart (U.ι ≫ p) V n) (D : X'.IdealSheafData) (S : Finset (Fin n))
    (h : restrict_ideal_sheaf (restrict_ideal_sheaf D U) V = ch.coordinate_stratum_ideal_1 S) :
    ∃ ch' : EtaleCoordinateChart p (U.ι ''ᵁ V) n, restrict_ideal_sheaf D (U.ι ''ᵁ V) = ch'.coordinate_stratum_ideal_1 S := by
  have hr : Set.range ((U.ι ''ᵁ V).ι).base = Set.range ((V.ι ≫ U.ι).base) := by
    rw [Scheme.Opens.range_ι, ← range_comp_inclusions]
  let φ : (U.ι ''ᵁ V).toScheme ≅ V.toScheme :=
    AlgebraicGeometry.IsOpenImmersion.isoOfRangeEq ((U.ι ''ᵁ V).ι) (V.ι ≫ U.ι) hr
  have hfac : φ.hom ≫ (V.ι ≫ U.ι) = (U.ι ''ᵁ V).ι :=
    AlgebraicGeometry.IsOpenImmersion.isoOfRangeEq_hom_fac _ _ hr
  have hcs : (φ.hom ≫ ch.map) ≫ structure_morphism k n = (U.ι ''ᵁ V).ι ≫ p := by
    calc (φ.hom ≫ ch.map) ≫ structure_morphism k n
        = φ.hom ≫ (ch.map ≫ structure_morphism k n) := Category.assoc _ _ _
      _ = φ.hom ≫ (V.ι ≫ (U.ι ≫ p)) := by rw [ch.scheme_relation]
      _ = (φ.hom ≫ (V.ι ≫ U.ι)) ≫ p := by simp only [Category.assoc]
      _ = (U.ι ''ᵁ V).ι ≫ p := by rw [hfac]
  have : AlgebraicGeometry.Etale ch.map := ch.scheme_compatibility_2
  have hlo_102 : (D.comap U.ι).comap V.ι = (coordinate_ideal_sheaf k n S).comap ch.map := by
    rw [← restrict_ideal_sheaf_eq_comap_1, ← restrict_ideal_sheaf_eq_comap_1, h, EtaleCoordinateChart.coordinate_ideal_eq_comap]
  refine ⟨⟨φ.hom ≫ ch.map, hcs, inferInstance⟩, ?_⟩
  rw [restrict_ideal_sheaf_eq_comap_1, EtaleCoordinateChart.coordinate_ideal_eq_comap]
  calc D.comap (U.ι ''ᵁ V).ι
      = ((D.comap U.ι).comap V.ι).comap φ.hom := by
        rw [← hfac, Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_comp]
    _ = ((coordinate_ideal_sheaf k n S).comap ch.map).comap φ.hom := by rw [hlo_102]
    _ = (coordinate_ideal_sheaf k n S).comap (φ.hom ≫ ch.map) := by
        rw [Scheme.IdealSheafData.comap_comp]

theorem coordinate_chart_of_factorization
    {X X' : Scheme.{u}} {k : Type u} [Field k] (p : X' ⟶ Spec (CommRingCat.of k))
    (τ : X ⟶ X') (c : ℕ) (U : X'.Opens) (q : U.toScheme ⟶ coordinate_space k c)
    [AlgebraicGeometry.Smooth q] (hq : q ≫ structure_morphism k c = U.ι ≫ p)
    (exists_det_difference_representation : restrict_ideal_sheaf τ.ker U =
      (coordinate_ideal_sheaf k c (Finset.univ : Finset (Fin c))).comap q)
    (x : X) (hx : τ.base x ∈ U) :
    ∃ (V : U.toScheme.Opens) (_ : IsAffineOpen V) (_ : (⟨τ.base x, hx⟩ : ↥U) ∈ V) (d : ℕ)
      (ch : EtaleCoordinateChart (U.ι ≫ p) V (c + d)),
      restrict_ideal_sheaf (restrict_ideal_sheaf τ.ker U) V = ch.coordinate_stratum_ideal_1 (block_indices c d) := by
  have : AlgebraicGeometry.Smooth (structure_morphism k c) := geometric_field_condition ..
  obtain ⟨V, hVU, d, ch, h_loc_11180, hyV, h_loc_18213⟩ :=
    exists_etale_chart_extension_1 (structure_morphism k c) q (coordinate_space_chart k c)
      (⟨τ.base x, hx⟩ : ↥U) (by trivial)
  have h_loc_24407 : (coordinate_ideal_sheaf k c (Finset.univ : Finset (Fin c))).ideal
      ⟨⊤, isAffineOpen_top (coordinate_space k c)⟩
      = Ideal.span ((coordinate_space_chart k c).exists_geometric_bound_of_generators ''
          ((Finset.univ : Finset (Fin c)) : Set (Fin c))) :=
    EtaleCoordinateChart.ideal_eq_span_coordinates (coordinate_space_chart k c) (isAffineOpen_top (coordinate_space k c))
      (coordinate_ideal_sheaf k c (Finset.univ : Finset (Fin c))) Finset.univ
      (standard_chart_full_stratum k c)
  have h_loc_15923 : (restrict_ideal_sheaf τ.ker U).ideal ⟨V, h_loc_11180⟩
      = Ideal.span (ch.exists_geometric_bound_of_generators ''
          ((block_indices c d : Finset (Fin (c + d))) : Set (Fin (c + d)))) := by
    rw [exists_det_difference_representation,
      Scheme.IdealSheafData.comap_ideal_affine
        (coordinate_ideal_sheaf k c (Finset.univ : Finset (Fin c))) q
        ⟨⊤, isAffineOpen_top (coordinate_space k c)⟩ ⟨V, h_loc_11180⟩ hVU,
      h_loc_24407, Ideal.map_span]
    congr 1
    rw [Set.image_image, left_indices_eq_image, Finset.coe_image, Set.image_image]
    exact Set.image_congr (fun j _ => (h_loc_18213 j).symm)
  have hcs : ch.map ≫ structure_morphism k (c + d) = V.ι ≫ (U.ι ≫ p) := by
    rw [ch.scheme_relation, hq]
  refine ⟨V, h_loc_11180, hyV, d, ⟨ch.map, hcs, ch.scheme_compatibility_2⟩, ?_⟩
  exact coordinate_ideal_span_restriction h_loc_11180 _ _ (block_indices c d) h_loc_15923

theorem exists_local_coordinate_map {X X' : Scheme.{u}} {k : Type u} [Field k]
    (p : X' ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] (τ : X ⟶ X') (c : ℕ)
    (h : ∀ x : X, ∃ (U : X'.Opens) (_ : τ.base x ∈ U) (q : U.toScheme ⟶ coordinate_space k c),
      AlgebraicGeometry.Smooth q ∧ q ≫ structure_morphism k c = U.ι ≫ p ∧
        restrict_ideal_sheaf τ.ker U =
          (coordinate_ideal_sheaf k c (Finset.univ : Finset (Fin c))).comap q) :
    relative_morphism_condition p τ c := by
  intro x
  obtain ⟨U, hxU, q, h_arg_9740, hqc, exists_det_difference_representation⟩ := h x
  have := h_arg_9740
  obtain ⟨V, h_loc_11180, hxV, d, ch, hch⟩ :=
    coordinate_chart_of_factorization p τ c U q hqc exists_det_difference_representation x hxU
  obtain ⟨ch', h_loc_9530⟩ :=
    restrict_restrict_coordinate_ideal p U V (c + d) ch τ.ker (block_indices c d) hch
  exact ⟨U.ι ''ᵁ V, mem_inclusion_image U V (τ.base x) hxU hxV, c + d, ch',
    block_indices c d, card_initial_block c d, h_loc_9530⟩

end SchemeGeometry_7

end
