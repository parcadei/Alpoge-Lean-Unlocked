import Mathlib
import R.LiftUnique_M92452
import R.OpenLePreimageTop_M26590
import R.NotMemSupportOfRestrictTop_M90830
import R.MemOrderAtLeastLocus_M29553
import R.IdealOrderAtSmoothComap_M55916
import R.ExistsAffineOpenNeighborhood_M95754
import R.SmoothPullbackDifferentialIdeal_M29073
import R.ExistsAffineOpenNeighborhood_M21671
import R.MapComapClosedImmersion_M18840
import R.OrderLocusSubsetSupport_M99909
import R.MatrixMeasureMulLe_M80962

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace SchemeGeometry_7

structure LocalIdealComparisonData (k : Type u) [Field k] {P : Scheme.{u}}
    (p : P ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (A : P.IdealSheafData) (μ : ℕ) (N : List P.IdealSheafData)
    (H₁ H₂ : P.IdealSheafData) (pt : P) where
  W : Scheme.{u}
  f₁ : W ⟶ P
  f₂ : W ⟶ P
  w : W
  [is_affine_open_1 : IsAffine W]
  [h_arg_8640 : Etale f₁]
  [h_arg_4834 : Etale f₂]
  [h_arg_11380 : LocallyOfFiniteType (f₁ ≫ p)]
  left_map_point : f₁.base w = pt
  right_map_point : f₂.base w = pt
  comap_eq_1 : A.comap f₁ = A.comap f₂
  hypersurface_comap_eq : H₁.comap f₁ = H₂.comap f₂
  family_comap_eq : ∀ J ∈ N, J.comap f₁ = J.comap f₂
  comp_p : f₁ ≫ p = f₂ ≫ p
  subscheme_comp_eq :
    (@ideal_sheaf_transform k _ _ W (f₁ ≫ p) h_arg_11380 (A.comap f₁) μ).subschemeι ≫ f₁ =
      (@ideal_sheaf_transform k _ _ W (f₁ ≫ p) h_arg_11380 (A.comap f₁) μ).subschemeι ≫ f₂

private theorem ideal_eq_of_map_eq_1 {R S : Type*} [CommRing R] [CommRing S]
    (σ : R →+* S) (τ : S →+* R) (h_loc_21455 : τ.comp σ = RingHom.id R)
    {A B : Ideal R} (is_unit_of_matrix_base_change : Ideal.map σ A = Ideal.map σ B) : A = B := by
  have h2 := congrArg (Ideal.map τ) is_unit_of_matrix_base_change
  rwa [Ideal.map_map, Ideal.map_map, h_loc_21455, Ideal.map_id, Ideal.map_id] at h2

theorem ideal_sheaf_ext_of_cover_1 {X : Scheme.{u}} {ι : Type u} (Y : ι → Scheme.{u})
    (f : ∀ i, Y i ⟶ X) [∀ i, IsOpenImmersion (f i)]
    (hcov : (⋃ i, Set.range ⇑(f i).base) = Set.univ)
    (I J : X.IdealSheafData) (h : ∀ i, I.comap (f i) = J.comap (f i)) : I = J := by
  have key : ∀ x : X, ideal_sheaf_stalk I x = ideal_sheaf_stalk J x := by
    intro x
    have hx : x ∈ (⋃ i, Set.range ⇑(f i).base) := by
      rw [hcov]
      exact Set.mem_univ x
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    obtain ⟨y, hy⟩ := Set.mem_range.mp hi
    subst hy
    have hiso : IsIso ((f i).stalkMap y) := inferInstance
    have hinv : (inv ((f i).stalkMap y)).hom.comp ((f i).stalkMap y).hom
        = RingHom.id (X.presheaf.stalk ((f i).base y)) := by
      rw [← CommRingCat.hom_comp, IsIso.hom_inv_id, CommRingCat.hom_id]
    have is_unit_of_matrix_base_change : Ideal.map ((f i).stalkMap y).hom (ideal_sheaf_stalk I ((f i).base y))
        = Ideal.map ((f i).stalkMap y).hom (ideal_sheaf_stalk J ((f i).base y)) := by
      rw [← stalk_comap_eq_map (f i) I y, ← stalk_comap_eq_map (f i) J y, h i]
    exact ideal_eq_of_map_eq_1 _ _ hinv is_unit_of_matrix_base_change
  refine le_antisymm ?_ ?_
  · exact (ideal_sheaf_le_iff_stalk_le I J).mpr fun x => le_of_eq (key x)
  · exact (ideal_sheaf_le_iff_stalk_le J I).mpr fun x => le_of_eq (key x).symm

private theorem comap_eq_ker_pullback_fst {X Y : Scheme.{u}} (f : X ⟶ Y) (I : Y.IdealSheafData) :
    I.comap f = Scheme.Hom.ker (Limits.pullback.fst f I.subschemeι) := rfl

open CategoryTheory.Limits in
private theorem union_range_sigma_inclusions {ι : Type u} (X : ι → Scheme.{u}) :
    (⋃ i, Set.range ⇑(Sigma.ι X i).base) = Set.univ := by
  refine Set.eq_univ_of_forall fun x => ?_
  obtain ⟨⟨i, y⟩, hx⟩ := (sigmaMk X).surjective x
  have hx' : (Sigma.ι X i).base y = x := by simpa using hx
  exact Set.mem_iUnion.mpr ⟨i, ⟨y, hx'⟩⟩

private theorem iterate_ideal_sheaf_congr (k : Type u) [CommRing k] [IsNoetherianRing k]
    {X : Scheme.{u}} (p q : X ⟶ Spec (CommRingCat.of k))
    [LocallyOfFiniteType p] [LocallyOfFiniteType q] (hpq : p = q) (r : ℕ)
    (I J : X.IdealSheafData) (hIJ : I = J) :
    iterate_ideal_sheaf_1 k p r I = iterate_ideal_sheaf_1 k q r J := by
  subst hpq
  subst hIJ
  rfl

private theorem hom_ext_of_open_cover {X : Scheme.{u}} {ι : Type u} (U : ι → X.Opens)
    (hcov : ∀ x : ↥X, ∃ i, x ∈ U i) {Q : Scheme.{u}} (a b : X ⟶ Q)
    (hab : ∀ i, (U i).ι ≫ a = (U i).ι ≫ b) : a = b := by
  have hc : ∀ x : ↥X, ∃ i, ∃ y : ↥((U i).toScheme), ((U i).ι).base y = x := by
    intro x
    obtain ⟨i, hi⟩ := hcov x
    exact ⟨i, ⟨x, hi⟩, rfl⟩
  exact Scheme.Cover.hom_ext
    (Scheme.Cover.mkOfCovers ι (fun i => (U i).toScheme) (fun i => (U i).ι) hc) a b
    (fun i => hab i)

open CategoryTheory.Limits in
private theorem hom_ext_on_coproduct_subscheme {ι : Type u} (CompatibleLieCongruences : ι → Scheme.{u})
    {Q : Scheme.{u}} (M : (∐ CompatibleLieCongruences).IdealSheafData) (a b : (∐ CompatibleLieCongruences) ⟶ Q)
    (h : ∀ i, (M.comap (Sigma.ι CompatibleLieCongruences i)).subschemeι ≫ Sigma.ι CompatibleLieCongruences i ≫ a
            = (M.comap (Sigma.ι CompatibleLieCongruences i)).subschemeι ≫ Sigma.ι CompatibleLieCongruences i ≫ b) :
    M.subschemeι ≫ a = M.subschemeι ≫ b := by
  refine hom_ext_of_open_cover
    (fun i => M.subschemeι ⁻¹ᵁ (Sigma.ι CompatibleLieCongruences i).opensRange) ?_ _ _ ?_
  · intro x
    have hx : M.subschemeι.base x ∈ (⋃ i, Set.range ⇑(Sigma.ι CompatibleLieCongruences i).base) := by
      rw [union_range_sigma_inclusions]
      trivial
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    exact ⟨i, hi⟩
  · intro i
    have hrange : Set.range ⇑((M.subschemeι ⁻¹ᵁ (Sigma.ι CompatibleLieCongruences i).opensRange).ι
          ≫ M.subschemeι).base ⊆ Set.range ⇑(Sigma.ι CompatibleLieCongruences i).base := by
      rintro y ⟨z, rfl⟩
      exact z.2
    obtain ⟨α, hα⟩ : ∃ α : (M.subschemeι ⁻¹ᵁ (Sigma.ι CompatibleLieCongruences i).opensRange).toScheme ⟶ CompatibleLieCongruences i,
        α ≫ Sigma.ι CompatibleLieCongruences i
          = (M.subschemeι ⁻¹ᵁ (Sigma.ι CompatibleLieCongruences i).opensRange).ι ≫ M.subschemeι :=
      ⟨IsOpenImmersion.lift _ _ hrange, IsOpenImmersion.lift_fac _ _ hrange⟩
    obtain ⟨β, hβ⟩ : ∃ β : (M.subschemeι ⁻¹ᵁ (Sigma.ι CompatibleLieCongruences i).opensRange).toScheme
          ⟶ pullback (Sigma.ι CompatibleLieCongruences i) M.subschemeι,
        β ≫ pullback.fst (Sigma.ι CompatibleLieCongruences i) M.subschemeι = α :=
      ⟨pullback.lift α ((M.subschemeι ⁻¹ᵁ (Sigma.ι CompatibleLieCongruences i).opensRange).ι) hα,
        pullback.lift_fst _ _ _⟩
    have exists_det_difference_representation : Scheme.Hom.ker ((M.comap (Sigma.ι CompatibleLieCongruences i)).subschemeι)
        ≤ Scheme.Hom.ker (pullback.fst (Sigma.ι CompatibleLieCongruences i) M.subschemeι) := by
      rw [Scheme.IdealSheafData.ker_subschemeι]
      exact le_of_eq (comap_eq_ker_pullback_fst (Sigma.ι CompatibleLieCongruences i) M)
    obtain ⟨u, hu⟩ : ∃ u : pullback (Sigma.ι CompatibleLieCongruences i) M.subschemeι
          ⟶ (M.comap (Sigma.ι CompatibleLieCongruences i)).subscheme,
        u ≫ (M.comap (Sigma.ι CompatibleLieCongruences i)).subschemeι
          = pullback.fst (Sigma.ι CompatibleLieCongruences i) M.subschemeι :=
      ⟨IsClosedImmersion.lift _ _ exists_det_difference_representation, IsClosedImmersion.lift_fac _ _ exists_det_difference_representation⟩
    have h_loc_6772 : (M.subschemeι ⁻¹ᵁ (Sigma.ι CompatibleLieCongruences i).opensRange).ι ≫ M.subschemeι
        = (β ≫ u) ≫ ((M.comap (Sigma.ι CompatibleLieCongruences i)).subschemeι ≫ Sigma.ι CompatibleLieCongruences i) := by
      simp only [Category.assoc]
      rw [← Category.assoc u, hu, ← Category.assoc, hβ, hα]
    have e1 : ((M.subschemeι ⁻¹ᵁ (Sigma.ι CompatibleLieCongruences i).opensRange).ι ≫ M.subschemeι) ≫ a
        = ((M.subschemeι ⁻¹ᵁ (Sigma.ι CompatibleLieCongruences i).opensRange).ι ≫ M.subschemeι) ≫ b := by
      rw [h_loc_6772]
      simp only [Category.assoc]
      rw [h i]
    simpa only [Category.assoc] using e1

open CategoryTheory.Limits in
private theorem marked_ideal_hypersurface_comparison {k : Type u} [Field k] [CharZero k]
    {P : Scheme.{u}}
    (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (A : P.IdealSheafData) (μ : ℕ) (N : List P.IdealSheafData) (H₁ H₂ : P.IdealSheafData)
    {ι : Type u} [Finite ι] (homogeneous_system_of_integral_extension : ι → ↥P)
    (c : ∀ i, LocalIdealComparisonData k p A μ N H₁ H₂ (homogeneous_system_of_integral_extension i))
    (hcov : order_at_least_locus A μ ⊆ ⋃ i, (Set.range ⇑(c i).f₁.base ∩ Set.range ⇑(c i).f₂.base)) :
    ∃ (V : Scheme.{u}) (g₁ : V ⟶ P) (g₂ : V ⟶ P) (_ : Etale g₁) (_ : Etale g₂)
      (_ : QuasiCompact (g₁ ≫ p)) (h_finite_134 : LocallyOfFiniteType (g₁ ≫ p)),
      g₁ ≫ p = g₂ ≫ p ∧
      order_at_least_locus A μ ⊆ Set.range ⇑g₁.base ∧
      order_at_least_locus A μ ⊆ Set.range ⇑g₂.base ∧
      A.comap g₁ = A.comap g₂ ∧
      H₁.comap g₁ = H₂.comap g₂ ∧
      N.map (fun J => J.comap g₁) = N.map (fun J => J.comap g₂) ∧
      (@ideal_sheaf_transform k _ _ V (g₁ ≫ p) h_finite_134 (A.comap g₁) μ).subschemeι ≫ g₁ =
        (@ideal_sheaf_transform k _ _ V (g₁ ≫ p) h_finite_134 (A.comap g₁) μ).subschemeι ≫ g₂ := by
  classical
  have h_loc_20194 : ∀ i, IsAffine (c i).W := fun i => (c i).is_affine_open_1
  have h_loc_10842 : ∀ i, Etale (c i).f₁ := fun i => (c i).h_arg_8640
  have h_loc_3437 : ∀ i, Etale (c i).f₂ := fun i => (c i).h_arg_4834
  have h_finite_51 : ∀ i, LocallyOfFiniteType ((c i).f₁ ≫ p) := fun i => (c i).h_arg_11380
  have h_loc_16264 : ∀ i, IsOpenImmersion (Sigma.ι (fun j => (c j).W) i) := fun i => inferInstance
  have h_loc_11180 : IsAffine (∐ fun i => (c i).W) := inferInstance
  have he₁ : Etale (Sigma.desc fun i => (c i).f₁) :=
    etale_sigma_desc (fun i => (c i).f₁) fun i => (c i).h_arg_8640
  have he₂ : Etale (Sigma.desc fun i => (c i).f₂) :=
    etale_sigma_desc (fun i => (c i).f₂) fun i => (c i).h_arg_4834
  have h_finite_134 : LocallyOfFiniteType ((Sigma.desc fun i => (c i).f₁) ≫ p) := inferInstance
  have h_loc_12633 : CompactSpace ↥(∐ fun i => (c i).W) := inferInstance
  have hss : Subsingleton ↥(Spec (CommRingCat.of k)) := inferInstance
  have hqc : QuasiCompact ((Sigma.desc fun i => (c i).f₁) ≫ p) := by
    apply AlgebraicGeometry.quasi_compact_of_subsingleton_target
  refine ⟨∐ (fun i => (c i).W), Sigma.desc (fun i => (c i).f₁), Sigma.desc (fun i => (c i).f₂),
    he₁, he₂, hqc, h_finite_134, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine Sigma.hom_ext _ _ fun i => ?_
    simp only [← Category.assoc, Sigma.ι_desc]
    exact (c i).comp_p
  · intro y hy
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov hy)
    obtain ⟨w, hw⟩ := hi.1
    refine ⟨(Sigma.ι (fun j => (c j).W) i).base w, ?_⟩
    show (Sigma.ι (fun j => (c j).W) i ≫ Sigma.desc fun j => (c j).f₁).base w = y
    rw [Sigma.ι_desc]
    exact hw
  · intro y hy
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov hy)
    obtain ⟨w, hw⟩ := hi.2
    refine ⟨(Sigma.ι (fun j => (c j).W) i).base w, ?_⟩
    show (Sigma.ι (fun j => (c j).W) i ≫ Sigma.desc fun j => (c j).f₂).base w = y
    rw [Sigma.ι_desc]
    exact hw
  · refine ideal_sheaf_ext_of_cover_1 (fun i => (c i).W)
      (fun i => Sigma.ι (fun j => (c j).W) i) (union_range_sigma_inclusions _) _ _ fun i => ?_
    rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
      Sigma.ι_desc, Sigma.ι_desc]
    exact (c i).comap_eq_1
  · refine ideal_sheaf_ext_of_cover_1 (fun i => (c i).W)
      (fun i => Sigma.ι (fun j => (c j).W) i) (union_range_sigma_inclusions _) _ _ fun i => ?_
    rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
      Sigma.ι_desc, Sigma.ι_desc]
    exact (c i).hypersurface_comap_eq
  · refine List.map_congr_left fun J blo_104 => ?_
    refine ideal_sheaf_ext_of_cover_1 (fun i => (c i).W)
      (fun i => Sigma.ι (fun j => (c j).W) i) (union_range_sigma_inclusions _) _ _ fun i => ?_
    rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
      Sigma.ι_desc, Sigma.ι_desc]
    exact (c i).family_comap_eq J blo_104
  · have h_loc_10337 : ∀ i, (@ideal_sheaf_transform k _ _ (∐ fun j => (c j).W)
          ((Sigma.desc fun j => (c j).f₁) ≫ p) h_finite_134
          (A.comap (Sigma.desc fun j => (c j).f₁)) μ).comap (Sigma.ι (fun j => (c j).W) i)
        = @ideal_sheaf_transform k _ _ (c i).W ((c i).f₁ ≫ p) (h_finite_51 i) (A.comap (c i).f₁) μ := by
      intro i
      rw [ideal_transform_eq_iterate, ideal_transform_eq_iterate,
        ← smooth_pullback_differential_ideal k ((Sigma.desc fun j => (c j).f₁) ≫ p)
          (Sigma.ι (fun j => (c j).W) i) (μ - 1) (A.comap (Sigma.desc fun j => (c j).f₁))]
      refine iterate_ideal_sheaf_congr k _ _ ?_ (μ - 1) _ _ ?_
      · rw [← Category.assoc, Sigma.ι_desc]
      · rw [← Scheme.IdealSheafData.comap_comp, Sigma.ι_desc]
    refine hom_ext_on_coproduct_subscheme _ _ _ _ fun i => ?_
    rw [h_loc_10337 i, Sigma.ι_desc, Sigma.ι_desc]
    exact (c i).subscheme_comp_eq

theorem boundary_order_comparison (k : Type u) [Field k] [CharZero k]
    {P : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [LocallyOfFiniteType p] [QuasiCompact p] (A : P.IdealSheafData) (μ : ℕ)
    (N : List P.IdealSheafData) (H₁ H₂ : P.IdealSheafData)
    (hloc : ∀ pt ∈ order_at_least_locus A μ, Nonempty (LocalIdealComparisonData k p A μ N H₁ H₂ pt)) :
    ∃ (V : Scheme.{u}) (g₁ : V ⟶ P) (g₂ : V ⟶ P) (_ : Etale g₁) (_ : Etale g₂)
      (_ : QuasiCompact (g₁ ≫ p)) (h_finite_134 : LocallyOfFiniteType (g₁ ≫ p)),
      g₁ ≫ p = g₂ ≫ p ∧
      order_at_least_locus A μ ⊆ Set.range ⇑g₁.base ∧
      order_at_least_locus A μ ⊆ Set.range ⇑g₂.base ∧
      A.comap g₁ = A.comap g₂ ∧
      H₁.comap g₁ = H₂.comap g₂ ∧
      N.map (fun J => J.comap g₁) = N.map (fun J => J.comap g₂) ∧
      (@ideal_sheaf_transform k _ _ V (g₁ ≫ p) h_finite_134 (A.comap g₁) μ).subschemeι ≫ g₁ =
        (@ideal_sheaf_transform k _ _ V (g₁ ≫ p) h_finite_134 (A.comap g₁) μ).subschemeι ≫ g₂ := by
  classical
  have hsub : Subsingleton ↥(Spec (CommRingCat.of k)) := inferInstance
  have h_loc_8060 : CompactSpace ↥(Spec (CommRingCat.of k)) := inferInstance
  have h_loc_21733 : CompactSpace ↥P := by
    constructor
    have h := (‹QuasiCompact p›).isCompact_preimage Set.univ isOpen_univ isCompact_univ
    rwa [Set.preimage_univ] at h
  have hcomp : IsCompact (order_at_least_locus A μ) := (is_closed_order_at_least_locus k p A μ).isCompact
  have c : ∀ x : ↥(order_at_least_locus A μ), LocalIdealComparisonData k p A μ N H₁ H₂ x.1 :=
    fun x => Classical.choice (hloc x.1 x.2)
  have hopen : ∀ x : ↥(order_at_least_locus A μ),
      IsOpen (Set.range ⇑(c x).f₁.base ∩ Set.range ⇑(c x).f₂.base) := by
    intro x
    have := (c x).h_arg_8640
    have := (c x).h_arg_4834
    exact (c x).f₁.isOpenMap.isOpen_range.inter (c x).f₂.isOpenMap.isOpen_range
  have h_loc_20309 : order_at_least_locus A μ ⊆ ⋃ x : ↥(order_at_least_locus A μ),
      (Set.range ⇑(c x).f₁.base ∩ Set.range ⇑(c x).f₂.base) := by
    intro y hy
    exact Set.mem_iUnion.mpr ⟨⟨y, hy⟩, ⟨⟨(c ⟨y, hy⟩).w, (c ⟨y, hy⟩).left_map_point⟩,
      ⟨(c ⟨y, hy⟩).w, (c ⟨y, hy⟩).right_map_point⟩⟩⟩
  obtain ⟨T, hT⟩ := hcomp.elim_finite_subcover
    (fun x : ↥(order_at_least_locus A μ) => Set.range ⇑(c x).f₁.base ∩ Set.range ⇑(c x).f₂.base)
    hopen h_loc_20309
  refine marked_ideal_hypersurface_comparison p A μ N H₁ H₂
    (fun i : {x : ↥(order_at_least_locus A μ) // x ∈ T} => (i.1 : ↥P)) (fun i => c i.1) ?_
  intro y hy
  obtain ⟨x, hx⟩ := Set.mem_iUnion.mp (hT hy)
  obtain ⟨h_loc_6446, hmem⟩ := Set.mem_iUnion.mp hx
  exact Set.mem_iUnion.mpr ⟨⟨x, h_loc_6446⟩, hmem⟩

end SchemeGeometry_7
