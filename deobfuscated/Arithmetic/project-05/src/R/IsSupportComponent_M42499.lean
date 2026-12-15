import Mathlib
import R.SchemeResolutionProperty_M25534
import R.RestrictCoordinateIdeal_M86799
import R.ExistsGeometricBoundOfGenerators_M86160
import R.ExistsAlgebraicallyClosedLift_M73645
import R.EtaleCoordinateChart_M97060
import R.IdealBoundaryOfSmoothCenter_M97966
import R.NotMemSupportOfRestrictTop_M90830
import R.MemOrderAtLeastLocus_M29553

universe u

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemeGeometry_7

private theorem preirreducible_of_subtype_image {α : Type u} [TopologicalSpace α] {s : Set α}
    {T : Set s} (h : IsPreirreducible (Subtype.val '' T)) : IsPreirreducible T := by
  intro u v hu wed_100 h_loc_23 h_lt_1271
  obtain ⟨u', hu', rfl⟩ := isOpen_induced_iff.mp hu
  obtain ⟨v', hv', rfl⟩ := isOpen_induced_iff.mp wed_100
  obtain ⟨a, h_loc_10277, hau⟩ := h_loc_23
  obtain ⟨b, h_loc_2699, hbv⟩ := h_lt_1271
  obtain ⟨w, ⟨t, htT, rfl⟩, hwu, hwv⟩ :=
    h u' v' hu' hv' ⟨(a : α), ⟨a, h_loc_10277, rfl⟩, hau⟩ ⟨(b : α), ⟨b, h_loc_2699, rfl⟩, hbv⟩
  exact ⟨t, htT, hwu, hwv⟩

private theorem prime_ideal_of_from_spec {X : Scheme.{u}} {V : X.Opens} (hV : IsAffineOpen V)
    (P : PrimeSpectrum Γ(X, V)) :
    ∃ hz : hV.fromSpec.base P ∈ V, hV.primeIdealOf ⟨hV.fromSpec.base P, hz⟩ = P := by
  have hz : hV.fromSpec.base P ∈ V := by
    have h : hV.fromSpec.base P ∈ Set.range hV.fromSpec.base := ⟨P, rfl⟩
    rwa [hV.range_fromSpec] at h
  refine ⟨hz, hV.fromSpec.isOpenEmbedding.injective ?_⟩
  rw [hV.fromSpec_primeIdealOf]

private theorem mem_support_iff_le_prime {X : Scheme.{u}} (I : X.IdealSheafData)
    {V : X.Opens} (hV : IsAffineOpen V) {x : ↥X} (hx : x ∈ V) :
    x ∈ I.support ↔ I.ideal ⟨V, hV⟩ ≤ (hV.primeIdealOf ⟨x, hx⟩).asIdeal := by
  let _ : Algebra ↑Γ(X, V) ↑(X.presheaf.stalk x) :=
    RingHom.toAlgebra (X.presheaf.germ V x hx).hom
  have : IsLocalization.AtPrime ↑(X.presheaf.stalk x) (hV.primeIdealOf ⟨x, hx⟩).asIdeal :=
    hV.isLocalization_stalk ⟨x, hx⟩
  have hcomap : Ideal.comap (X.presheaf.germ V x hx).hom
      (IsLocalRing.maximalIdeal ↑(X.presheaf.stalk x))
      = (hV.primeIdealOf ⟨x, hx⟩).asIdeal := by
    have h := IsLocalization.AtPrime.under_maximalIdeal (R := ↑Γ(X, V))
      (S := ↑(X.presheaf.stalk x)) (I := (hV.primeIdealOf ⟨x, hx⟩).asIdeal)
    exact h
  rw [mem_support_iff_stalk_le_maximal_ideal, stalk_ideal_eq_map_germ I x ⟨V, hV⟩ hx,
    Ideal.map_le_iff_le_comap]
  exact iff_of_eq (congrArg (fun J => I.ideal ⟨V, hV⟩ ≤ J) hcomap)

private theorem vanishing_ideal_le_prime {X : Scheme.{u}} (Z : Closeds ↥X)
    {V : X.Opens} (hV : IsAffineOpen V) {x : ↥X} (hx : x ∈ V) (h_loc_21712 : x ∈ (Z : Set ↥X)) :
    (Scheme.IdealSheafData.vanishingIdeal Z).ideal ⟨V, hV⟩
      ≤ (hV.primeIdealOf ⟨x, hx⟩).asIdeal := by
  have heq : (Scheme.IdealSheafData.vanishingIdeal Z).ideal ⟨V, hV⟩
      = PrimeSpectrum.vanishingIdeal (hV.fromSpec.base ⁻¹' (Z : Set ↥X)) := rfl
  intro f hf
  rw [heq, PrimeSpectrum.mem_vanishingIdeal] at hf
  refine hf (hV.primeIdealOf ⟨x, hx⟩) ?_
  have : hV.fromSpec.base (hV.primeIdealOf ⟨x, hx⟩) = x := hV.fromSpec_primeIdealOf ⟨x, hx⟩
  show hV.fromSpec.base (hV.primeIdealOf ⟨x, hx⟩) ∈ (Z : Set ↥X)
  rw [this]
  exact h_loc_21712

private theorem le_vanishing_ideal_of_subset {X : Scheme.{u}} (I : X.IdealSheafData)
    (Z : Closeds ↥X) (h : (Z : Set ↥X) ⊆ (I.support : Set ↥X)) :
    I ≤ Scheme.IdealSheafData.vanishingIdeal Z := by
  have key : ∀ U : X.affineOpens,
      I.ideal U ≤ (Scheme.IdealSheafData.vanishingIdeal Z).ideal U := by
    intro U f hf
    have heq : (Scheme.IdealSheafData.vanishingIdeal Z).ideal U
        = PrimeSpectrum.vanishingIdeal (U.2.fromSpec.base ⁻¹' (Z : Set ↥X)) := rfl
    rw [heq, PrimeSpectrum.mem_vanishingIdeal]
    intro P hP
    obtain ⟨hz, h_loc_3506⟩ := prime_ideal_of_from_spec U.2 P
    have hzs : U.2.fromSpec.base P ∈ I.support := h hP
    rw [mem_support_iff_le_prime I U.2 hz, h_loc_3506] at hzs
    exact hzs hf
  exact key

structure IsSupportComponent {X : Scheme.{u}} (D : X.IdealSheafData) (C : Set X) : Prop where
  isIrreducible : IsIrreducible C
  maximal : ∀ C' : Set X, IsIrreducible C' → C ⊆ C' → C' ⊆ (D.support : Set X) → C' = C
  subset_support : C ⊆ (D.support : Set X)

namespace IsSupportComponent

variable {X : Scheme.{u}} {D : X.IdealSheafData} {C : Set X}

theorem is_closed_of_scheme_subset (hC : IsSupportComponent D C) : IsClosed C :=
  support_component_closed D hC.isIrreducible hC.subset_support hC.maximal

theorem closure_generic_point_eq_component (hC : IsSupportComponent D C) :
    closure {hC.isIrreducible.genericPoint} = C :=
  hC.isIrreducible.isGenericPoint_genericPoint hC.is_closed_of_scheme_subset

theorem generic_point_mem_open_of_mem (hC : IsSupportComponent D C) :
    hC.isIrreducible.genericPoint ∈ C := by
  have h : hC.isIrreducible.genericPoint ∈ closure {hC.isIrreducible.genericPoint} :=
    subset_closure (Set.mem_singleton _)
  rwa [hC.closure_generic_point_eq_component] at h

theorem generic_point_specializes_to_component_point (hC : IsSupportComponent D C) {x : X} (hx : x ∈ C) :
    hC.isIrreducible.genericPoint ⤳ x := by
  refine specializes_iff_mem_closure.mpr ?_
  rw [hC.closure_generic_point_eq_component]
  exact hx

theorem generic_point_mem_support (hC : IsSupportComponent D C) :
    hC.isIrreducible.genericPoint ∈ (D.support : Set X) :=
  hC.subset_support hC.generic_point_mem_open_of_mem

end IsSupportComponent

theorem exists_support_component {X : Scheme.{u}} (D : X.IdealSheafData) (x : X)
    (hx : x ∈ (D.support : Set X)) :
    ∃ C : Set X, IsSupportComponent D C ∧ x ∈ C := by
  have hchain : ∀ c ⊆ {t : Set X | IsIrreducible t ∧ t ⊆ (D.support : Set X)},
      IsChain (· ⊆ ·) c → c.Nonempty →
      ∃ ub ∈ {t : Set X | IsIrreducible t ∧ t ⊆ (D.support : Set X)}, ∀ s ∈ c, s ⊆ ub := by
    intro c h_mem_621 hch eva_108
    refine ⟨⋃₀ c, ⟨⟨?_, ?_⟩, ?_⟩, fun s hs => Set.subset_sUnion_of_mem hs⟩
    · obtain ⟨t, ht⟩ := eva_108
      obtain ⟨y, hy⟩ := (h_mem_621 ht).1.nonempty
      exact ⟨y, t, ht, hy⟩
    · rintro u v hu wed_100 ⟨y, ⟨q, hq, polynomial_descent_of_dehomogenization⟩, h_loc_99⟩ ⟨z, ⟨r, hr, hzr⟩, bounded_specialize_integer_variables⟩
      rcases hch.total hq hr with h | h
      · obtain ⟨w, hw, h_arg_1215⟩ := (h_mem_621 hr).1.2 u v hu wed_100 ⟨y, h polynomial_descent_of_dehomogenization, h_loc_99⟩ ⟨z, hzr, bounded_specialize_integer_variables⟩
        exact ⟨w, ⟨r, hr, hw⟩, h_arg_1215⟩
      · obtain ⟨w, hw, h_arg_1215⟩ := (h_mem_621 hq).1.2 u v hu wed_100 ⟨y, polynomial_descent_of_dehomogenization, h_loc_99⟩ ⟨z, h hzr, bounded_specialize_integer_variables⟩
        exact ⟨w, ⟨q, hq, hw⟩, h_arg_1215⟩
    · exact Set.sUnion_subset fun t ht => (h_mem_621 ht).2
  obtain ⟨m, hxm, hm⟩ := zorn_subset_nonempty
    {t : Set X | IsIrreducible t ∧ t ⊆ (D.support : Set X)} hchain {x}
    ⟨isIrreducible_singleton, Set.singleton_subset_iff.mpr hx⟩
  exact ⟨m, ⟨hm.1.1, fun C' hC' h_arg_7080 h_arg_6628 =>
    Set.Subset.antisymm (hm.2 ⟨hC', h_arg_6628⟩ h_arg_7080) h_arg_7080, hm.1.2⟩, hxm rfl⟩

theorem finite_support_components {X : Scheme.{u}} [TopologicalSpace.NoetherianSpace ↥X]
    (D : X.IdealSheafData) :
    {C : Set X | IsSupportComponent D C}.Finite := by
  have hfin : (irreducibleComponents ↥((D.support : Set X))).Finite :=
    TopologicalSpace.NoetherianSpace.finite_irreducibleComponents
  have h_loc_2541 : ∀ C ∈ {C : Set X | IsSupportComponent D C},
      (Subtype.val ⁻¹' C : Set ↥((D.support : Set X))) ∈
        irreducibleComponents ↥((D.support : Set X)) := by
    intro C hC
    have h_subset_78 : C ⊆ (D.support : Set X) := hC.subset_support
    have h_loc_7985 :
        (Subtype.val '' (Subtype.val ⁻¹' C : Set ↥((D.support : Set X))) : Set ↥X) = C :=
      Set.image_preimage_eq_of_subset (by rw [Subtype.range_coe]; exact h_subset_78)
    have hirr : IsIrreducible (Subtype.val ⁻¹' C : Set ↥((D.support : Set X))) := by
      obtain ⟨y, hy⟩ := hC.isIrreducible.nonempty
      refine ⟨⟨⟨y, h_subset_78 hy⟩, hy⟩, ?_⟩
      apply preirreducible_of_subtype_image
      rw [h_loc_7985]
      exact hC.isIrreducible.2
    refine ⟨hirr, ?_⟩
    intro T' hT' hle
    have h1 : IsIrreducible (Subtype.val '' T' : Set ↥X) :=
      hT'.image _ continuous_subtype_val.continuousOn
    have h2 : (Subtype.val '' T' : Set ↥X) ⊆ (D.support : Set X) := by
      rintro _ ⟨t, _, rfl⟩
      exact t.2
    have h3 : C ⊆ (Subtype.val '' T' : Set ↥X) := by
      rw [← h_loc_7985]
      exact Set.image_mono hle
    have h4 := hC.maximal _ h1 h3 h2
    intro t ht
    have hmem : (t : ↥X) ∈ C := by rw [← h4]; exact ⟨t, ht, rfl⟩
    exact hmem
  have hsub : (fun C : Set X => (Subtype.val ⁻¹' C : Set ↥((D.support : Set X)))) ''
      {C : Set X | IsSupportComponent D C} ⊆ irreducibleComponents ↥((D.support : Set X)) := by
    rintro _ ⟨C, hC, rfl⟩
    exact h_loc_2541 C hC
  have hinj : Set.InjOn (fun C : Set X => (Subtype.val ⁻¹' C : Set ↥((D.support : Set X))))
      {C : Set X | IsSupportComponent D C} := by
    intro C1 h1 card_common_zeros_le_of_not_dvd h2 heq
    have e1 :
        (Subtype.val '' (Subtype.val ⁻¹' C1 : Set ↥((D.support : Set X))) : Set ↥X) = C1 :=
      Set.image_preimage_eq_of_subset (by rw [Subtype.range_coe]; exact h1.subset_support)
    have e2 :
        (Subtype.val '' (Subtype.val ⁻¹' card_common_zeros_le_of_not_dvd : Set ↥((D.support : Set X))) : Set ↥X) = card_common_zeros_le_of_not_dvd :=
      Set.image_preimage_eq_of_subset (by rw [Subtype.range_coe]; exact h2.subset_support)
    rw [← e1, ← e2]
    exact congrArg (Set.image Subtype.val) heq
  exact Set.Finite.of_finite_image (hfin.subset hsub) hinj

theorem admissible_center_stalk_ne_bot {X : Scheme.{u}} (I : X.IdealSheafData)
    (hI : is_admissible_center I) (x : X) : ideal_sheaf_stalk I x ≠ ⊥ := by
  intro hbot
  rw [admissible_center_iff] at hI
  refine hI (irreducibleComponent x) (irreducibleComponent_mem_irreducibleComponents x) ?_
  have h_irred_5 : IsIrreducible (irreducibleComponent x) := isIrreducible_irreducibleComponent
  have h_mem_910 : IsClosed (irreducibleComponent x) := isClosed_irreducibleComponent
  have hgen : closure {h_irred_5.genericPoint} = irreducibleComponent x :=
    h_irred_5.isGenericPoint_genericPoint h_mem_910
  have hspec : h_irred_5.genericPoint ⤳ x := by
    rw [specializes_iff_mem_closure, hgen]
    exact mem_irreducibleComponent
  obtain ⟨V, hxV⟩ := Scheme.exists_affine_open_mem x
  have h_mem_646 : h_irred_5.genericPoint ∈ (V : X.Opens) := hspec.mem_open (V : X.Opens).isOpen hxV
  have h_loc_22978 : CommRingCat.Hom.hom (X.presheaf.germ (V : X.Opens) h_irred_5.genericPoint h_mem_646)
      = (CommRingCat.Hom.hom (X.presheaf.stalkSpecializes hspec)).comp
        (CommRingCat.Hom.hom (X.presheaf.germ (V : X.Opens) x hxV)) := by
    rw [← CommRingCat.hom_comp, TopCat.Presheaf.germ_stalkSpecializes]
  have h_loc_6892 : ideal_sheaf_stalk I h_irred_5.genericPoint = ⊥ := by
    rw [stalk_ideal_eq_map_germ I h_irred_5.genericPoint V h_mem_646, h_loc_22978, ← Ideal.map_map,
      ← stalk_ideal_eq_map_germ I x V hxV, hbot, Ideal.map_bot]
  have hbt : (⊥ : Ideal ↑(X.presheaf.stalk h_irred_5.genericPoint)) ≠ ⊤ := by
    intro h
    have h1 : (1 : ↑(X.presheaf.stalk h_irred_5.genericPoint)) ∈
        (⊥ : Ideal ↑(X.presheaf.stalk h_irred_5.genericPoint)) := by
      rw [h]; exact Submodule.mem_top
    rw [Ideal.mem_bot] at h1
    exact one_ne_zero h1
  have hmem : h_irred_5.genericPoint ∈ I.support :=
    (mem_support_iff_stalk_ne_top I _).mpr (by rw [h_loc_6892]; exact hbt)
  calc irreducibleComponent x = closure {h_irred_5.genericPoint} := hgen.symm
    _ ⊆ closure ((I.support : Set ↥X)) :=
        closure_mono (Set.singleton_subset_iff.mpr hmem)
    _ = (I.support : Set ↥X) := I.support.isClosed.closure_eq

theorem admissible_center_order_ne_top {X : Scheme.{u}} [IsLocallyNoetherian X]
    (I : X.IdealSheafData) (hI : is_admissible_center I) (x : X) : ideal_order_at I x ≠ ⊤ :=
  order_ne_top_of_stalk_ne_bot I x (admissible_center_stalk_ne_bot I hI x)

private theorem component_support_chart {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} (D : X.IdealSheafData) {C : Set ↥X} (h_subset_110 : IsClosed C)
    (h_subset_78 : C ⊆ (D.support : Set ↥X))
    {W : X.Opens} (hW : IsAffineOpen W) {n : ℕ} (c : EtaleCoordinateChart p W n) (S : Finset (Fin n))
    (hD : restrict_ideal_sheaf D W = c.coordinate_stratum_ideal_1 S)
    (h_le_4505 : ∀ y : ↥X, y ∈ W → y ∈ (D.support : Set ↥X) → y ∈ C) :
    (Scheme.IdealSheafData.vanishingIdeal (⟨C, h_subset_110⟩ : Closeds ↥X)).ideal ⟨W, hW⟩
      = D.ideal ⟨W, hW⟩ := by
  refine le_antisymm ?_ ?_
  · have h_loc_1568 : (D.ideal ⟨W, hW⟩).IsRadical :=
      coordinate_stratum_ideal_sections p hW c D S hD
    have blo_104 : D.ideal ⟨W, hW⟩ = sInf {P : Ideal Γ(X, W) | D.ideal ⟨W, hW⟩ ≤ P ∧ P.IsPrime} := by
      rw [← Ideal.radical_eq_sInf, h_loc_1568.radical]
    rw [blo_104]
    refine le_sInf ?_
    rintro P ⟨hle_118, hPprime⟩
    obtain ⟨hz, h_loc_3506⟩ := prime_ideal_of_from_spec hW ⟨P, hPprime⟩
    have hzs : hW.fromSpec.base (⟨P, hPprime⟩ : PrimeSpectrum Γ(X, W)) ∈ D.support := by
      rw [mem_support_iff_le_prime D hW hz, h_loc_3506]
      exact hle_118
    have hzC : hW.fromSpec.base (⟨P, hPprime⟩ : PrimeSpectrum Γ(X, W)) ∈ C := h_le_4505 _ hz hzs
    have h_le_4222 : (Scheme.IdealSheafData.vanishingIdeal (⟨C, h_subset_110⟩ : Closeds ↥X)).ideal ⟨W, hW⟩
        ≤ (hW.primeIdealOf ⟨_, hz⟩).asIdeal :=
      vanishing_ideal_le_prime (⟨C, h_subset_110⟩ : Closeds ↥X) hW hz hzC
    rw [h_loc_3506] at h_le_4222
    exact h_le_4222
  · exact le_vanishing_ideal_of_subset D (⟨C, h_subset_110⟩ : Closeds ↥X) h_subset_78 ⟨W, hW⟩

namespace IsSupportComponent

variable {X : Scheme.{u}} {D : X.IdealSheafData} {C : Set X}

theorem generic_order_ne_top [IsLocallyNoetherian X] (hC : IsSupportComponent D C)
    (I : X.IdealSheafData) (hI : is_admissible_center I) :
    ideal_order_at I hC.isIrreducible.genericPoint ≠ ⊤ :=
  admissible_center_order_ne_top I hI hC.isIrreducible.genericPoint

variable {k : Type u} [Field k]

theorem ideal_sheaf_local_coordinate_form {C' : Set X} (hC : IsSupportComponent D C) (hC' : IsSupportComponent D C')
    (p : X ⟶ Spec (CommRingCat.of k))
    (hloc : ∀ x : X, ∃ (U : X.Opens) (_ : x ∈ U) (n : ℕ) (c : EtaleCoordinateChart p U n),
      restrict_ideal_sheaf D U = ⊤ ∨ ∃ j : Fin n, restrict_ideal_sheaf D U = c.coordinate_stratum_ideal_1 {j})
    (eva_108 : C ≠ C') : Disjoint C C' := by
  rw [Set.disjoint_left]
  intro y h_loc_14410 h_arg_13353
  apply eva_108
  obtain ⟨V, hV, hyV, h_mem_646, n, c, j, hD, hspec, h_arg_13180, stable_subspace_of_commuting_span⟩ :=
    exists_support_component_1 p D hloc hC.isIrreducible hC.subset_support hC.maximal y h_loc_14410
  have h_loc_12067 : hC'.isIrreducible.genericPoint ⤳ y := hC'.generic_point_specializes_to_component_point h_arg_13353
  have h_mem_1105 : hC'.isIrreducible.genericPoint ∈ V := h_loc_12067.mem_open V.isOpen hyV
  have h_mem_1864 : hC'.isIrreducible.genericPoint ∈ D.support := hC'.generic_point_mem_support
  have h_loc_21585 : ∀ P : Ideal Γ(X, V), P.IsPrime → c.exists_geometric_bound_of_generators j ∈ P →
      P ≤ (hV.primeIdealOf ⟨hC'.isIrreducible.genericPoint, h_mem_1105⟩).asIdeal →
      P = (hV.primeIdealOf ⟨hC'.isIrreducible.genericPoint, h_mem_1105⟩).asIdeal := by
    intro P hP h_loc_18213 hle
    obtain ⟨hz, h_loc_3506⟩ := prime_ideal_of_from_spec hV ⟨P, hP⟩
    have hzs : hV.fromSpec.base (⟨P, hP⟩ : PrimeSpectrum Γ(X, V)) ∈ D.support := by
      rw [mem_support_iff_le_prime D hV hz, h_loc_3506]
      rw [c.ideal_eq_span_coordinates hV D {j} hD, Ideal.span_le]
      rintro f ⟨i, hi, rfl⟩
      have hij : i = j := by simpa using hi
      subst hij
      exact h_loc_18213
    have commuting_matrix_polynomial_relation : (⟨P, hP⟩ : PrimeSpectrum Γ(X, V)) ⤳
        hV.primeIdealOf ⟨hC'.isIrreducible.genericPoint, h_mem_1105⟩ := by
      rw [specializes_iff_mem_closure, PrimeSpectrum.closure_singleton,
        PrimeSpectrum.mem_zeroLocus]
      exact hle
    have h_loc_12949 : hV.fromSpec.base (⟨P, hP⟩ : PrimeSpectrum Γ(X, V)) ⤳
        hC'.isIrreducible.genericPoint := by
      have h_loc_23034 := commuting_matrix_polynomial_relation.map hV.fromSpec.base.hom.continuous
      rwa [hV.fromSpec_primeIdealOf] at h_loc_23034
    have hclo : closure {hV.fromSpec.base (⟨P, hP⟩ : PrimeSpectrum Γ(X, V))} = C' := by
      refine hC'.maximal _ isIrreducible_singleton.closure ?_ ?_
      · have h1 : {hC'.isIrreducible.genericPoint} ⊆
            closure {hV.fromSpec.base (⟨P, hP⟩ : PrimeSpectrum Γ(X, V))} :=
          Set.singleton_subset_iff.mpr (specializes_iff_mem_closure.mp h_loc_12949)
        have h2 := closure_mono h1
        rw [closure_closure] at h2
        rw [← hC'.closure_generic_point_eq_component]
        exact h2
      · have h3 : closure {hV.fromSpec.base (⟨P, hP⟩ : PrimeSpectrum Γ(X, V))}
            ⊆ closure ((D.support : Set ↥X)) :=
          closure_mono (Set.singleton_subset_iff.mpr hzs)
        rwa [D.support.isClosed.closure_eq] at h3
    have h_loc_18852 : hV.fromSpec.base (⟨P, hP⟩ : PrimeSpectrum Γ(X, V)) ∈ C' := by
      rw [← hclo]; exact subset_closure (Set.mem_singleton _)
    have hzeq : hV.fromSpec.base (⟨P, hP⟩ : PrimeSpectrum Γ(X, V))
        = hC'.isIrreducible.genericPoint :=
      (h_loc_12949.antisymm (hC'.generic_point_specializes_to_component_point h_loc_18852)).eq
    have hfin : hV.primeIdealOf ⟨hC'.isIrreducible.genericPoint, h_mem_1105⟩
        = (⟨P, hP⟩ : PrimeSpectrum Γ(X, V)) := by
      rw [← h_loc_3506]
      congr 1
      exact Subtype.ext hzeq.symm
    exact (congrArg PrimeSpectrum.asIdeal hfin).symm
  have e1 := coordinate_support_specialization p hV c j D hD y
    hC.isIrreducible.genericPoint hyV h_mem_646 hspec h_arg_13180 stable_subspace_of_commuting_span
  have e2 := coordinate_support_specialization p hV c j D hD y
    hC'.isIrreducible.genericPoint hyV h_mem_1105 h_loc_12067 h_mem_1864 h_loc_21585
  have hP : hV.primeIdealOf ⟨hC.isIrreducible.genericPoint, h_mem_646⟩
      = hV.primeIdealOf ⟨hC'.isIrreducible.genericPoint, h_mem_1105⟩ :=
    PrimeSpectrum.ext (e1.trans e2.symm)
  have h_mem_1423 : hC.isIrreducible.genericPoint = hC'.isIrreducible.genericPoint := by
    have h := congrArg (fun q => hV.fromSpec.base q) hP
    simpa only [hV.fromSpec_primeIdealOf] using h
  rw [← hC.closure_generic_point_eq_component, ← hC'.closure_generic_point_eq_component, h_mem_1423]

theorem exists_coordinate_divisor_chart [TopologicalSpace.NoetherianSpace ↥X] (hC : IsSupportComponent D C)
    (p : X ⟶ Spec (CommRingCat.of k))
    (hloc : ∀ x : X, ∃ (U : X.Opens) (_ : x ∈ U) (n : ℕ) (c : EtaleCoordinateChart p U n),
      restrict_ideal_sheaf D U = ⊤ ∨ ∃ j : Fin n, restrict_ideal_sheaf D U = c.coordinate_stratum_ideal_1 {j})
    (x : X) (hx : x ∈ C) :
    ∃ (V : X.Opens) (hV : IsAffineOpen V) (_ : x ∈ V) (n : ℕ) (c : EtaleCoordinateChart p V n) (j : Fin n),
      restrict_ideal_sheaf D V = c.coordinate_stratum_ideal_1 {j} ∧
      (∀ y : X, y ∈ V → y ∈ (D.support : Set X) → y ∈ C) ∧
      (Scheme.IdealSheafData.vanishingIdeal
          (⟨C, hC.is_closed_of_scheme_subset⟩ : TopologicalSpace.Closeds ↥X)).ideal ⟨V, hV⟩ = D.ideal ⟨V, hV⟩ ∧
      (∀ W : X.affineOpens, (↑W : X.Opens) ≤ V →
        (Scheme.IdealSheafData.vanishingIdeal
          (⟨C, hC.is_closed_of_scheme_subset⟩ : TopologicalSpace.Closeds ↥X)).ideal W = D.ideal W) ∧
      (∀ y : X, y ∈ V →
        ideal_sheaf_stalk (Scheme.IdealSheafData.vanishingIdeal
          (⟨C, hC.is_closed_of_scheme_subset⟩ : TopologicalSpace.Closeds ↥X)) y = ideal_sheaf_stalk D y) := by
  obtain ⟨U, hxU, n, c₀, hU⟩ := hloc x
  have hxs : x ∈ (D.support : Set X) := hC.subset_support hx
  have h_exists_197 : ∃ j : Fin n, restrict_ideal_sheaf D U = c₀.coordinate_stratum_ideal_1 {j} := by
    rcases hU with h | h
    · exact absurd hxs (not_mem_support_of_restrict_top D U h x hxU)
    · exact h
  obtain ⟨j, h_loc_16229⟩ := h_exists_197
  obtain ⟨B, h_arg_14669, hxB, h_mem_624⟩ :
      ∃ B : Set ↥X, IsClosed B ∧ x ∉ B ∧
        ∀ y : ↥X, y ∈ (D.support : Set X) → y ∉ B → y ∈ C := by
    refine ⟨⋃ C'' ∈ {C'' : Set X | IsSupportComponent D C''} \ {C}, C'', ?_, ?_, ?_⟩
    · refine Set.Finite.isClosed_biUnion
        ((finite_support_components D).subset Set.sdiff_subset) ?_
      intro C'' hC''
      exact hC''.1.is_closed_of_scheme_subset
    · intro hmem
      obtain ⟨C'', h_arg_1736, h_arg_6981⟩ := Set.mem_iUnion₂.mp hmem
      exact Set.disjoint_left.mp
        (hC.ideal_sheaf_local_coordinate_form h_arg_1736.1 p hloc (fun h => h_arg_1736.2 h.symm)) hx h_arg_6981
    · intro y uniform_points_of_torsion_orbit_sum h_mem_824
      obtain ⟨C'', h_arg_14546, h_arg_2958⟩ := exists_support_component D y uniform_points_of_torsion_orbit_sum
      by_cases h : C'' = C
      · exact h ▸ h_arg_2958
      · exact absurd (Set.mem_iUnion₂.mpr ⟨C'', ⟨h_arg_14546, h⟩, h_arg_2958⟩) h_mem_824
  have h_mem_841 : x ∈ (⟨(U : Set ↥X) ∩ Bᶜ, U.isOpen.inter h_arg_14669.isOpen_compl⟩ : X.Opens) :=
    ⟨hxU, hxB⟩
  obtain ⟨V, hxV, h_loc_13353⟩ := Scheme.exists_affine_open_subset h_mem_841
  have hVU : (V : X.Opens) ≤ U := fun y hy => (h_loc_13353 hy).1
  have h_loc_5647 : ∀ y : ↥X, y ∈ (V : X.Opens) → y ∉ B := fun y hy => (h_loc_13353 hy).2
  have h_loc_3782 : restrict_ideal_sheaf D (V : X.Opens) = (c₀.exists_algebraically_closed_lift hVU).coordinate_stratum_ideal_1 {j} :=
    restrict_coordinate_ideal hVU c₀ D {j} h_loc_16229
  have h_subset_27 : ∀ y : X, y ∈ (V : X.Opens) → y ∈ (D.support : Set X) → y ∈ C :=
    fun y hy uniform_points_of_torsion_orbit_sum => h_mem_624 y uniform_points_of_torsion_orbit_sum (h_loc_5647 y hy)
  have key : ∀ W : X.affineOpens, (W : X.Opens) ≤ (V : X.Opens) →
      (Scheme.IdealSheafData.vanishingIdeal
        (⟨C, hC.is_closed_of_scheme_subset⟩ : Closeds ↥X)).ideal W = D.ideal W := by
    intro W hWV
    have h_loc_2549 : restrict_ideal_sheaf D (W : X.Opens)
        = ((c₀.exists_algebraically_closed_lift hVU).exists_algebraically_closed_lift hWV).coordinate_stratum_ideal_1 {j} :=
      restrict_coordinate_ideal hWV (c₀.exists_algebraically_closed_lift hVU) D {j} h_loc_3782
    exact component_support_chart D hC.is_closed_of_scheme_subset hC.subset_support W.2
      ((c₀.exists_algebraically_closed_lift hVU).exists_algebraically_closed_lift hWV) {j} h_loc_2549
      (fun y hy uniform_points_of_torsion_orbit_sum => h_subset_27 y (hWV hy) uniform_points_of_torsion_orbit_sum)
  refine ⟨(V : X.Opens), V.2, hxV, n, c₀.exists_algebraically_closed_lift hVU, j, h_loc_3782, h_subset_27, key V le_rfl, ?_, ?_⟩
  · intro W hWV
    exact key W hWV
  · intro y hy
    rw [stalk_ideal_eq_map_germ
        (Scheme.IdealSheafData.vanishingIdeal (⟨C, hC.is_closed_of_scheme_subset⟩ : Closeds ↥X)) y V hy,
      stalk_ideal_eq_map_germ D y V hy, key V le_rfl]

theorem restrict_eq_top_or_coordinate [TopologicalSpace.NoetherianSpace ↥X]
    (hC : IsSupportComponent D C) (p : X ⟶ Spec (CommRingCat.of k))
    (hloc : ∀ x : X, ∃ (U : X.Opens) (_ : x ∈ U) (n : ℕ) (c : EtaleCoordinateChart p U n),
      restrict_ideal_sheaf D U = ⊤ ∨ ∃ j : Fin n, restrict_ideal_sheaf D U = c.coordinate_stratum_ideal_1 {j})
    (x : X) (hx : x ∈ C) :
    ideal_sheaf_stalk (Scheme.IdealSheafData.vanishingIdeal
      (⟨C, hC.is_closed_of_scheme_subset⟩ : TopologicalSpace.Closeds ↥X)) x = ideal_sheaf_stalk D x := by
  obtain ⟨V, hV, hxV, n, c, j, -, -, -, -, h_loc_4605⟩ := hC.exists_coordinate_divisor_chart p hloc x hx
  exact h_loc_4605 x hxV

end IsSupportComponent

end SchemeGeometry_7
