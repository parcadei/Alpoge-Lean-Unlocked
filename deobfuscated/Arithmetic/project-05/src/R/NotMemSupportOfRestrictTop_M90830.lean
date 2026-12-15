import Mathlib
import R.LocalizedCoordinate_M27008
import R.RestrictCoordinateIdeal_M86799
import R.CoordinateImageEqAlgebraMap_M14291
import R.ExistsGeometricBoundOfGenerators_M86160
import R.ExistsAlgebraicallyClosedLift_M73645
import R.EtaleCoordinateChart_M97060
import R.MemOrderAtLeastLocus_M29553

universe u

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemeGeometry_7

private theorem span_eq_top_of_basic_open_cover_1 {X : Scheme.{u}} {U : X.Opens}
    (hU : IsAffineOpen U) (s : Set Γ(X, U))
    (hcov : ∀ x : X, x ∈ U → ∃ t ∈ s, x ∈ X.basicOpen t) :
    Ideal.span s = ⊤ := by
  have h_loc_9715 : (⨆ f : s, X.basicOpen (f : Γ(X, U))) = U := by
    refine le_antisymm (iSup_le fun f => Scheme.basicOpen_le (X := X) (f : Γ(X, U)))
      (SetLike.le_def.mpr ?_)
    intro x hx
    obtain ⟨t, polynomial_criterion_of_level_bounds, hxt⟩ := hcov x hx
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨t, polynomial_criterion_of_level_bounds⟩, hxt⟩
  exact (IsAffineOpen.iSup_basicOpen_eq_self_iff hU).mp h_loc_9715

private theorem exists_mul_mem_of_localization {R S : Type*} [CommRing R] [CommRing S]
    (g : R →+* S) (M : Submonoid R) (hlocal : @IsLocalization R _ M S _ g.toAlgebra)
    (b : Ideal R) (f : R) (hf : g f ∈ Ideal.map g b) :
    ∃ t ∈ M, t * f ∈ b := by
  let _ : Algebra R S := g.toAlgebra
  have : IsLocalization M S := hlocal
  have hf' : algebraMap R S f ∈ Ideal.map (algebraMap R S) b := hf
  obtain ⟨⟨y, m⟩, he⟩ := (IsLocalization.mem_map_algebraMap_iff (M := M) (S := S)).mp hf'
  rw [← map_mul] at he
  obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists (M := M) (S := S)).mp he
  refine ⟨(c : R) * (m : R), M.mul_mem c.2 m.2, ?_⟩
  have h3 : (c : R) * (m : R) * f = (c : R) * (y : R) := by rw [← hc]; ring
  rw [h3]
  exact b.mul_mem_left _ y.2

private theorem is_unit_map_of_mem_submonoid {R S : Type*} [CommRing R] [CommRing S]
    (g : R →+* S) (M : Submonoid R) (hlocal : @IsLocalization R _ M S _ g.toAlgebra)
    (t : R) (ht : t ∈ M) : IsUnit (g t) := by
  let _ : Algebra R S := g.toAlgebra
  have : IsLocalization M S := hlocal
  have h1 : IsUnit (algebraMap R S t) := IsLocalization.map_units S (⟨t, ht⟩ : M)
  exact h1

private theorem mem_of_span_multipliers_eq_top {R : Type*} [CommRing R] (b : Ideal R)
    (f : R) (h : Ideal.span {t : R | t * f ∈ b} = ⊤) : f ∈ b := by
  have hC : ∀ g ∈ Ideal.span {t : R | t * f ∈ b}, g * f ∈ b := by
    intro g hg
    induction hg using Submodule.span_induction with
    | mem x hx => exact hx
    | zero => simp
    | add x y hx hy ihx ihy => simpa [add_mul] using b.add_mem ihx ihy
    | smul a x hx ih => simpa [smul_eq_mul, mul_assoc] using b.mul_mem_left a ih
  have h1 : (1 : R) ∈ Ideal.span {t : R | t * f ∈ b} := by
    rw [h]; exact Submodule.mem_top
  simpa using hC 1 h1

theorem ideal_sheaf_le_iff_stalk_le {X : Scheme.{u}} (I J : X.IdealSheafData) :
    I ≤ J ↔ ∀ x : X, ideal_sheaf_stalk I x ≤ ideal_sheaf_stalk J x := by
  refine ⟨fun h x => ideal_sheaf_stalk_mono h x, fun h => ?_⟩
  rw [Scheme.IdealSheafData.le_def]
  intro U f hf
  have hU : IsAffineOpen U.1 := U.2
  have hlocal : ∀ (x : X) (hx : x ∈ U.1),
      @IsLocalization ↥Γ(X, U.1) _
        (IsAffineOpen.primeIdealOf hU ⟨x, hx⟩).asIdeal.primeCompl
        ↥(X.presheaf.stalk x) _ ((X.presheaf.germ U.1 x hx).hom.toAlgebra) := by
    intro x hx
    exact IsAffineOpen.isLocalization_stalk hU ⟨x, hx⟩
  have h_loc_14542 : ∀ (x : X) (hx : x ∈ U.1) (t : Γ(X, U.1)),
      IsUnit ((X.presheaf.germ U.1 x hx).hom t) → x ∈ X.basicOpen t := by
    intro x hx t ht
    exact (Scheme.mem_basicOpen X t x hx).mpr ht
  have key : ∀ (x : X) (hx : x ∈ U.1),
      ∃ t : Γ(X, U.1), t * f ∈ J.ideal U ∧ x ∈ X.basicOpen t := by
    intro x hx
    have h_loc_17787 : (X.presheaf.germ U.1 x hx).hom f ∈ ideal_sheaf_stalk I x := by
      rw [stalk_ideal_eq_map_germ I x U hx]
      exact Ideal.mem_map_of_mem _ hf
    have hmem : (X.presheaf.germ U.1 x hx).hom f ∈
        Ideal.map (X.presheaf.germ U.1 x hx).hom (J.ideal U) := by
      have hh := h x h_loc_17787
      rwa [stalk_ideal_eq_map_germ J x U hx] at hh
    obtain ⟨t, h_le_2318, htf⟩ := exists_mul_mem_of_localization (X.presheaf.germ U.1 x hx).hom
      (IsAffineOpen.primeIdealOf hU ⟨x, hx⟩).asIdeal.primeCompl (hlocal x hx) (J.ideal U) f hmem
    exact ⟨t, htf, h_loc_14542 x hx t (is_unit_map_of_mem_submonoid
      (X.presheaf.germ U.1 x hx).hom _ (hlocal x hx) t h_le_2318)⟩
  have hlo_136 : Ideal.span {t : Γ(X, U.1) | t * f ∈ J.ideal U} = ⊤ := by
    refine span_eq_top_of_basic_open_cover_1 hU {t : Γ(X, U.1) | t * f ∈ J.ideal U}
      (fun x hx => ?_)
    obtain ⟨t, htf, hxt⟩ := key x hx
    exact ⟨t, htf, hxt⟩
  exact mem_of_span_multipliers_eq_top (J.ideal U) f hlo_136

theorem not_mem_support_of_restrict_top {X : Scheme.{u}} (Z : X.IdealSheafData)
    (U : X.Opens) (h : restrict_ideal_sheaf Z U = ⊤) (x : X) (hx : x ∈ U) : x ∉ Z.support := by
  intro h_loc_21712
  obtain ⟨y, hy⟩ : x ∈ Set.range (⇑U.ι) := by
    rw [Scheme.Opens.range_ι]
    exact hx
  have h' : Z.comap U.ι = ⊤ := h
  have h2 := Scheme.IdealSheafData.support_comap Z U.ι
  have h3 : (⇑U.ι) y ∈ Z.support := by
    rw [hy]
    exact h_loc_21712
  have h4 : y ∈ (Z.comap U.ι).support := by
    rw [h2]
    exact h3
  rw [h', Scheme.IdealSheafData.support_top] at h4
  exact h4

def ideal_order_along_component {X : Scheme.{u}} (I : X.IdealSheafData) {C : Set X}
    (hC : IsIrreducible C) : ℕ∞ :=
  ideal_order_at I hC.genericPoint

theorem irreducible_order_eq_generic_order {X : Scheme.{u}} (I : X.IdealSheafData) {C : Set X}
    (hC : IsIrreducible C) :
    ideal_order_along_component I hC = ideal_order_at I hC.genericPoint := rfl

theorem support_component_closed {X : Scheme.{u}} (D : X.IdealSheafData)
    {C : Set X} (hC : IsIrreducible C) (h_subset_78 : C ⊆ (D.support : Set X))
    (h_le_3171 : ∀ C' : Set X, IsIrreducible C' → C ⊆ C' → C' ⊆ (D.support : Set X) → C' = C) :
    IsClosed C := by
  have hsupp : IsClosed ((D.support : Set X)) := D.support.2
  have hsub : closure C ⊆ (D.support : Set X) := closure_minimal h_subset_78 hsupp
  have heq : closure C = C := h_le_3171 (closure C) hC.closure subset_closure hsub
  rw [← heq]
  exact isClosed_closure

variable {X : Scheme.{u}} {k : Type u} [Field k] (p : X ⟶ Spec (CommRingCat.of k))

theorem stalk_eq_span_germ {V : X.Opens} (hV : IsAffineOpen V) {n : ℕ}
    (c : EtaleCoordinateChart p V n) (j : Fin n) (D : X.IdealSheafData)
    (hD : restrict_ideal_sheaf D V = c.coordinate_stratum_ideal_1 {j}) (y : X) (hy : y ∈ V) :
    ideal_sheaf_stalk D y =
      Ideal.span ({(X.presheaf.germ V y hy).hom (c.exists_geometric_bound_of_generators j)} : Set (X.presheaf.stalk y)) := by
  have h1 : ideal_sheaf_stalk D y = Ideal.map (X.presheaf.germ V y hy).hom (D.ideal ⟨V, hV⟩) :=
    stalk_ideal_eq_map_germ D y ⟨V, hV⟩ hy
  have h2 : D.ideal ⟨V, hV⟩ = Ideal.span (c.exists_geometric_bound_of_generators '' (({j} : Finset (Fin n)) : Set (Fin n))) :=
    EtaleCoordinateChart.ideal_eq_span_coordinates c hV D {j} hD
  rw [h1, h2, Ideal.map_span]
  simp

theorem coordinate_mem_prime_of_mem_support {V : X.Opens} (hV : IsAffineOpen V) {n : ℕ}
    (c : EtaleCoordinateChart p V n) (j : Fin n) (D : X.IdealSheafData)
    (hD : restrict_ideal_sheaf D V = c.coordinate_stratum_ideal_1 {j}) (y : X) (hy : y ∈ V) (uniform_points_of_torsion_orbit_sum : y ∈ D.support) :
    c.exists_geometric_bound_of_generators j ∈ (hV.primeIdealOf ⟨y, hy⟩).asIdeal := by
  by_contra hcon
  let _ : Algebra (Γ(X, V)) (X.presheaf.stalk y) :=
    (X.presheaf.germ V y hy).hom.toAlgebra
  have : IsLocalization.AtPrime (X.presheaf.stalk y)
      (hV.primeIdealOf ⟨y, hy⟩).asIdeal := hV.isLocalization_stalk ⟨y, hy⟩
  have hunit : IsUnit ((X.presheaf.germ V y hy).hom (c.exists_geometric_bound_of_generators j)) :=
    IsLocalization.map_units (S := X.presheaf.stalk y)
      (M := (hV.primeIdealOf ⟨y, hy⟩).asIdeal.primeCompl) ⟨c.exists_geometric_bound_of_generators j, hcon⟩
  refine (mem_support_iff_stalk_ne_top D y).mp uniform_points_of_torsion_orbit_sum ?_
  rw [stalk_eq_span_germ p hV c j D hD y hy]
  exact Ideal.span_singleton_eq_top.mpr hunit

private theorem is_unit_germ_iff_not_mem_prime {Y : Scheme.{u}} {W : Y.Opens}
    (hW : IsAffineOpen W) (y : Y) (hy : y ∈ W) (f : Γ(Y, W)) :
    IsUnit ((Y.presheaf.germ W y hy).hom f) ↔ f ∉ (hW.primeIdealOf ⟨y, hy⟩).asIdeal := by
  let _ : Algebra (Γ(Y, W)) (Y.presheaf.stalk y) := (Y.presheaf.germ W y hy).hom.toAlgebra
  have : IsLocalization.AtPrime (Y.presheaf.stalk y) (hW.primeIdealOf ⟨y, hy⟩).asIdeal :=
    hW.isLocalization_stalk ⟨y, hy⟩
  constructor
  · intro hu hmem
    exact (IsLocalization.AtPrime.isUnit_to_map_iff (↥(Y.presheaf.stalk y))
      (hW.primeIdealOf ⟨y, hy⟩).asIdeal f).mp hu hmem
  · intro hmem
    exact IsLocalization.map_units (S := Y.presheaf.stalk y)
      (M := (hW.primeIdealOf ⟨y, hy⟩).asIdeal.primeCompl) ⟨f, hmem⟩

private theorem prime_le_of_specializes {Y : Scheme.{u}} {W : Y.Opens}
    (hW : IsAffineOpen W) (a b : Y) (ha : a ∈ W) (hb : b ∈ W) (h : a ⤳ b) :
    (hW.primeIdealOf ⟨a, ha⟩).asIdeal ≤ (hW.primeIdealOf ⟨b, hb⟩).asIdeal := by
  intro f hf
  by_contra hcon
  have hb' : b ∈ Y.basicOpen f :=
    (Scheme.mem_basicOpen Y f b hb).mpr ((is_unit_germ_iff_not_mem_prime hW b hb f).mpr hcon)
  have ha' : a ∈ Y.basicOpen f := h.mem_open (Y.basicOpen f).isOpen hb'
  exact ((is_unit_germ_iff_not_mem_prime hW a ha f).mp
    ((Scheme.mem_basicOpen Y f a ha).mp ha')) hf

private theorem mem_support_of_coordinate_mem_prime {Y : Scheme.{u}} {K : Type u} [Field K]
    {pr : Y ⟶ Spec (CommRingCat.of K)} {W : Y.Opens} (hW : IsAffineOpen W) {n : ℕ}
    (c : EtaleCoordinateChart pr W n) (j : Fin n) (y : Y) (hy : y ∈ W)
    (h_loc_18213 : c.exists_geometric_bound_of_generators j ∈ (hW.primeIdealOf ⟨y, hy⟩).asIdeal) :
    (Ideal.span ({(Y.presheaf.germ W y hy).hom (c.exists_geometric_bound_of_generators j)} :
      Set (Y.presheaf.stalk y))).IsPrime := by
  let h_loc_4465 : Algebra (MvPolynomial (ULift.{u} (Fin n)) K) (Γ(Y, W)) := c.algebra
  have h_loc_8578 : Algebra.Etale (MvPolynomial (ULift.{u} (Fin n)) K) (Γ(Y, W)) :=
    c.chart_algebra_etale hW
  let h_loc_15082 : Algebra (Γ(Y, W)) (Y.presheaf.stalk y) :=
    (Y.presheaf.germ W y hy).hom.toAlgebra
  have h_prime_1 : ((hW.primeIdealOf ⟨y, hy⟩).asIdeal).IsPrime :=
    (hW.primeIdealOf ⟨y, hy⟩).isPrime
  have h_prime_11 : IsLocalization.AtPrime (Y.presheaf.stalk y)
      (hW.primeIdealOf ⟨y, hy⟩).asIdeal := hW.isLocalization_stalk ⟨y, hy⟩
  have h_loc_6273 : coordinate_image_1 K n (Γ(Y, W)) j = c.exists_geometric_bound_of_generators j := by
    rw [coordinate_image_eq_algebra_map]
    exact EtaleCoordinateChart.chart_eval_variable c j
  have h := local_coordinate_maximal K n (Γ(Y, W))
    ((hW.primeIdealOf ⟨y, hy⟩).asIdeal) (Y.presheaf.stalk y) j
    (by rw [h_loc_6273]; exact h_loc_18213)
  rw [h_loc_6273] at h
  exact h

theorem coordinate_support_specialization {V : X.Opens} (hV : IsAffineOpen V) {n : ℕ}
    (c : EtaleCoordinateChart p V n) (j : Fin n) (D : X.IdealSheafData)
    (hD : restrict_ideal_sheaf D V = c.coordinate_stratum_ideal_1 {j}) (x η : X) (hx : x ∈ V) (hη : η ∈ V)
    (hspec : η ⤳ x) (h_loc_22427 : η ∈ D.support)
    (stable_subspace_of_commuting_span : ∀ P : Ideal Γ(X, V), P.IsPrime → c.exists_geometric_bound_of_generators j ∈ P →
      P ≤ (hV.primeIdealOf ⟨η, hη⟩).asIdeal → P = (hV.primeIdealOf ⟨η, hη⟩).asIdeal) :
    (hV.primeIdealOf ⟨η, hη⟩).asIdeal =
      Ideal.comap (X.presheaf.germ V x hx).hom
        (Ideal.span ({(X.presheaf.germ V x hx).hom (c.exists_geometric_bound_of_generators j)} :
          Set (X.presheaf.stalk x))) := by
  have h_mem_208 : c.exists_geometric_bound_of_generators j ∈ (hV.primeIdealOf ⟨η, hη⟩).asIdeal :=
    coordinate_mem_prime_of_mem_support p hV c j D hD η hη h_loc_22427
  have h_le_7927 : (hV.primeIdealOf ⟨η, hη⟩).asIdeal ≤ (hV.primeIdealOf ⟨x, hx⟩).asIdeal :=
    prime_le_of_specializes hV η x hη hx hspec
  have commuting_matrix_polynomial_relation : (Ideal.span ({(X.presheaf.germ V x hx).hom (c.exists_geometric_bound_of_generators j)} :
      Set (X.presheaf.stalk x))).IsPrime :=
    mem_support_of_coordinate_mem_prime hV c j x hx (h_le_7927 h_mem_208)
  have hPprime : (Ideal.comap (X.presheaf.germ V x hx).hom
      (Ideal.span ({(X.presheaf.germ V x hx).hom (c.exists_geometric_bound_of_generators j)} :
        Set (X.presheaf.stalk x)))).IsPrime := inferInstance
  have htP : c.exists_geometric_bound_of_generators j ∈ Ideal.comap (X.presheaf.germ V x hx).hom
      (Ideal.span ({(X.presheaf.germ V x hx).hom (c.exists_geometric_bound_of_generators j)} :
        Set (X.presheaf.stalk x))) := by
    rw [Ideal.mem_comap]
    exact Ideal.mem_span_singleton_self _
  have h_loc_21740 : Ideal.map (X.presheaf.germ V x hx).hom
      (Ideal.span ({c.exists_geometric_bound_of_generators j} : Set Γ(X, V)))
      = Ideal.span ({(X.presheaf.germ V x hx).hom (c.exists_geometric_bound_of_generators j)} :
        Set (X.presheaf.stalk x)) := by
    rw [Ideal.map_span, Set.image_singleton]
  have hloc : @IsLocalization ↥Γ(X, V) _ (hV.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl
      ↥(X.presheaf.stalk x) _ ((X.presheaf.germ V x hx).hom.toAlgebra) :=
    hV.isLocalization_stalk ⟨x, hx⟩
  have hle_118 : Ideal.comap (X.presheaf.germ V x hx).hom
      (Ideal.span ({(X.presheaf.germ V x hx).hom (c.exists_geometric_bound_of_generators j)} :
        Set (X.presheaf.stalk x)))
      ≤ (hV.primeIdealOf ⟨η, hη⟩).asIdeal := by
    intro a ha
    rw [Ideal.mem_comap, ← h_loc_21740] at ha
    obtain ⟨s, hs, hsa⟩ := exists_mul_mem_of_localization (X.presheaf.germ V x hx).hom
      (hV.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl hloc
      (Ideal.span ({c.exists_geometric_bound_of_generators j} : Set Γ(X, V))) a ha
    have hs' : s ∉ (hV.primeIdealOf ⟨x, hx⟩).asIdeal := hs
    have hsq : s ∉ (hV.primeIdealOf ⟨η, hη⟩).asIdeal := fun hcon => hs' (h_le_7927 hcon)
    have hle : Ideal.span ({c.exists_geometric_bound_of_generators j} : Set Γ(X, V)) ≤ (hV.primeIdealOf ⟨η, hη⟩).asIdeal :=
      (Ideal.span_singleton_le_iff_mem _).mpr h_mem_208
    exact ((hV.primeIdealOf ⟨η, hη⟩).isPrime.mem_or_mem (hle hsa)).resolve_left hsq
  exact (stable_subspace_of_commuting_span _ hPprime htP hle_118).symm

theorem support_specialization_on_affine {V : X.Opens} (hV : IsAffineOpen V) {n : ℕ}
    (c : EtaleCoordinateChart p V n) (j : Fin n) (D : X.IdealSheafData)
    (hD : restrict_ideal_sheaf D V = c.coordinate_stratum_ideal_1 {j}) (x η : X) (_hx : x ∈ V) (hη : η ∈ V)
    (h_arg_12281 : η ⤳ x) (h_loc_22427 : η ∈ D.support)
    (stable_subspace_of_commuting_span : ∀ P : Ideal Γ(X, V), P.IsPrime → c.exists_geometric_bound_of_generators j ∈ P →
      P ≤ (hV.primeIdealOf ⟨η, hη⟩).asIdeal → P = (hV.primeIdealOf ⟨η, hη⟩).asIdeal) :
    ideal_sheaf_stalk D η = IsLocalRing.maximalIdeal (X.presheaf.stalk η) := by
  let _ : Algebra (Γ(X, V)) (X.presheaf.stalk η) :=
    (X.presheaf.germ V η hη).hom.toAlgebra
  have : IsLocalization.AtPrime (X.presheaf.stalk η)
      (hV.primeIdealOf ⟨η, hη⟩).asIdeal := hV.isLocalization_stalk ⟨η, hη⟩
  have halg : (algebraMap (Γ(X, V)) (X.presheaf.stalk η)) = (X.presheaf.germ V η hη).hom := rfl
  have commuting_matrix_polynomial_relation : ideal_sheaf_stalk D η =
      Ideal.span ({(X.presheaf.germ V η hη).hom (c.exists_geometric_bound_of_generators j)} : Set (X.presheaf.stalk η)) :=
    stalk_eq_span_germ p hV c j D hD η hη
  have h_loc_4213 : (hV.primeIdealOf ⟨η, hη⟩).asIdeal =
      Ideal.comap (X.presheaf.germ V η hη).hom
        (Ideal.span ({(X.presheaf.germ V η hη).hom (c.exists_geometric_bound_of_generators j)} :
          Set (X.presheaf.stalk η))) :=
    coordinate_support_specialization p hV c j D hD η η hη hη specializes_rfl h_loc_22427 stable_subspace_of_commuting_span
  have eva_108 : ideal_sheaf_stalk D η ≠ ⊤ := (mem_support_iff_stalk_ne_top D η).mp h_loc_22427
  have hsub : Ideal.comap (X.presheaf.germ V η hη).hom
      (IsLocalRing.maximalIdeal (X.presheaf.stalk η)) ≤
      (hV.primeIdealOf ⟨η, hη⟩).asIdeal := by
    intro a ha
    by_contra hcon
    have hunit : IsUnit ((X.presheaf.germ V η hη).hom a) :=
      IsLocalization.map_units (S := X.presheaf.stalk η)
        (M := (hV.primeIdealOf ⟨η, hη⟩).asIdeal.primeCompl) ⟨a, hcon⟩
    rw [Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at ha
    exact ha hunit
  have h1 : Ideal.map (algebraMap (Γ(X, V)) (X.presheaf.stalk η))
      (Ideal.comap (algebraMap (Γ(X, V)) (X.presheaf.stalk η))
        (IsLocalRing.maximalIdeal (X.presheaf.stalk η)))
      = IsLocalRing.maximalIdeal (X.presheaf.stalk η) :=
    IsLocalization.map_under (M := (hV.primeIdealOf ⟨η, hη⟩).asIdeal.primeCompl)
      (S := X.presheaf.stalk η) _
  refine le_antisymm (IsLocalRing.le_maximalIdeal eva_108) ?_
  rw [commuting_matrix_polynomial_relation, ← h1, Ideal.map_le_iff_le_comap, halg]
  exact le_trans hsub (le_of_eq h_loc_4213)

private theorem mem_span_pow_of_mul_mem {A : Type*} [CommRing A] (τ : A)
    (hprime : (Ideal.span ({τ} : Set A)).IsPrime) (hnzd : τ ∈ nonZeroDivisors A) (a : ℕ) :
    ∀ s f : A, s ∉ Ideal.span ({τ} : Set A) →
      s * f ∈ Ideal.span ({τ ^ a} : Set A) → f ∈ Ideal.span ({τ ^ a} : Set A) := by
  induction a with
  | zero =>
      intro s f _ _
      rw [pow_zero, Ideal.span_singleton_one]
      exact Submodule.mem_top
  | succ b ih =>
      intro s f hs finite_place_sum_of_projective_image
      obtain ⟨d, hd⟩ := Ideal.mem_span_singleton.mp finite_place_sum_of_projective_image
      have h_mem_508 : s * f ∈ Ideal.span ({τ} : Set A) := by
        refine Ideal.mem_span_singleton.mpr ⟨τ ^ b * d, ?_⟩
        rw [hd]
        ring
      have hf1 : f ∈ Ideal.span ({τ} : Set A) := (hprime.mem_or_mem h_mem_508).resolve_left hs
      obtain ⟨f', rfl⟩ := Ideal.mem_span_singleton.mp hf1
      have h_loc_16477 : (s * f' - τ ^ b * d) * τ = 0 := by
        have h2 : (s * f' - τ ^ b * d) * τ = s * (τ * f') - τ ^ (b + 1) * d := by ring
        rw [h2, hd, sub_self]
      have hsf' : s * f' = τ ^ b * d :=
        eq_of_sub_eq_zero ((mem_nonZeroDivisors_iff.mp hnzd).2 _ h_loc_16477)
      have hf' : f' ∈ Ideal.span ({τ ^ b} : Set A) :=
        ih s f' hs (Ideal.mem_span_singleton.mpr ⟨d, hsf'⟩)
      obtain ⟨e, he⟩ := Ideal.mem_span_singleton.mp hf'
      refine Ideal.mem_span_singleton.mpr ⟨e, ?_⟩
      rw [he]
      ring

theorem coordinate_order_specialization {V : X.Opens} (hV : IsAffineOpen V) {n : ℕ}
    (c : EtaleCoordinateChart p V n) (j : Fin n) (D : X.IdealSheafData)
    (hD : restrict_ideal_sheaf D V = c.coordinate_stratum_ideal_1 {j}) (x η : X) (hx : x ∈ V) (hη : η ∈ V)
    (hspec : η ⤳ x) (h_loc_22427 : η ∈ D.support)
    (stable_subspace_of_commuting_span : ∀ P : Ideal Γ(X, V), P.IsPrime → c.exists_geometric_bound_of_generators j ∈ P →
      P ≤ (hV.primeIdealOf ⟨η, hη⟩).asIdeal → P = (hV.primeIdealOf ⟨η, hη⟩).asIdeal)
    (I : X.IdealSheafData) (a : ℕ) (ha : (a : ℕ∞) ≤ ideal_order_at I η) :
    ideal_sheaf_stalk I x ≤ ideal_sheaf_stalk D x ^ a := by
  let _ : Algebra (Γ(X, V)) (X.presheaf.stalk x) := (X.presheaf.germ V x hx).hom.toAlgebra
  have : IsLocalization.AtPrime (X.presheaf.stalk x) (hV.primeIdealOf ⟨x, hx⟩).asIdeal :=
    hV.isLocalization_stalk ⟨x, hx⟩
  let _ : Algebra (Γ(X, V)) (X.presheaf.stalk η) := (X.presheaf.germ V η hη).hom.toAlgebra
  have : IsLocalization.AtPrime (X.presheaf.stalk η) (hV.primeIdealOf ⟨η, hη⟩).asIdeal :=
    hV.isLocalization_stalk ⟨η, hη⟩
  have h_loc_18979 : (algebraMap (Γ(X, V)) (X.presheaf.stalk η)) = (X.presheaf.germ V η hη).hom := rfl
  have h_loc_23531 : (hV.primeIdealOf ⟨η, hη⟩).asIdeal =
      Ideal.comap (X.presheaf.germ V x hx).hom
        (Ideal.span ({(X.presheaf.germ V x hx).hom (c.exists_geometric_bound_of_generators j)} : Set (X.presheaf.stalk x))) :=
    coordinate_support_specialization p hV c j D hD x η hx hη hspec h_loc_22427 stable_subspace_of_commuting_span
  have h_le_7927 : ∀ z : Γ(X, V), (X.presheaf.germ V x hx).hom z ∈
      Ideal.span ({(X.presheaf.germ V x hx).hom (c.exists_geometric_bound_of_generators j)} : Set (X.presheaf.stalk x)) →
      z ∈ (hV.primeIdealOf ⟨η, hη⟩).asIdeal := by
    intro z hz
    rw [h_loc_23531]
    exact hz
  have h_loc_3745 : (Ideal.span ({(X.presheaf.germ V x hx).hom (c.exists_geometric_bound_of_generators j)} :
      Set (X.presheaf.stalk x))) ≠ ⊤ := by
    intro hcon
    have h1 : (hV.primeIdealOf ⟨η, hη⟩).asIdeal = ⊤ := by
      rw [h_loc_23531, hcon, Ideal.comap_top]
    exact (hV.primeIdealOf ⟨η, hη⟩).isPrime.ne_top h1
  have hqp : (hV.primeIdealOf ⟨η, hη⟩).asIdeal ≤ (hV.primeIdealOf ⟨x, hx⟩).asIdeal := by
    intro r hr
    by_contra hcon
    have hunit : IsUnit ((X.presheaf.germ V x hx).hom r) :=
      IsLocalization.map_units (S := X.presheaf.stalk x)
        (M := (hV.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl) ⟨r, hcon⟩
    have h_mem_1972 : (X.presheaf.germ V x hx).hom r ∈
        Ideal.span ({(X.presheaf.germ V x hx).hom (c.exists_geometric_bound_of_generators j)} : Set (X.presheaf.stalk x)) := by
      rw [h_loc_23531] at hr
      exact hr
    exact h_loc_3745 (Ideal.eq_top_of_isUnit_mem _ h_mem_1972 hunit)
  have hdisj : Disjoint ((hV.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl : Set (Γ(X, V)))
      ((hV.primeIdealOf ⟨η, hη⟩).asIdeal : Set (Γ(X, V))) := by
    rw [Set.disjoint_left]
    intro r hr hr'
    have hr1 : r ∉ (hV.primeIdealOf ⟨x, hx⟩).asIdeal := hr
    exact hr1 (hqp hr')
  have h_loc_22536 : (hV.primeIdealOf ⟨η, hη⟩).asIdeal =
      Ideal.comap (algebraMap (Γ(X, V)) (X.presheaf.stalk x))
        (Ideal.span ({(X.presheaf.germ V x hx).hom (c.exists_geometric_bound_of_generators j)} : Set (X.presheaf.stalk x))) :=
    h_loc_23531
  have h_loc_237 : Ideal.map (algebraMap (Γ(X, V)) (X.presheaf.stalk x))
      (hV.primeIdealOf ⟨η, hη⟩).asIdeal =
      Ideal.span ({(X.presheaf.germ V x hx).hom (c.exists_geometric_bound_of_generators j)} : Set (X.presheaf.stalk x)) := by
    rw [h_loc_22536]
    exact IsLocalization.map_under (M := (hV.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl)
      (S := X.presheaf.stalk x) _
  have hprime : (Ideal.span ({(X.presheaf.germ V x hx).hom (c.exists_geometric_bound_of_generators j)} :
      Set (X.presheaf.stalk x))).IsPrime := by
    rw [← h_loc_237]
    exact IsLocalization.isPrime_of_isPrime_disjoint
      (hV.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl (X.presheaf.stalk x)
      (hV.primeIdealOf ⟨η, hη⟩).asIdeal (hV.primeIdealOf ⟨η, hη⟩).isPrime hdisj
  have hnzd : (X.presheaf.germ V x hx).hom (c.exists_geometric_bound_of_generators j) ∈
      nonZeroDivisors (X.presheaf.stalk x) :=
    IsLocalization.nonZeroDivisors_le_comap (hV.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl
      (X.presheaf.stalk x) (coordinate_mem_non_zero_divisors hV c j)
  have hne_103 : ideal_sheaf_stalk D x =
      Ideal.span ({(X.presheaf.germ V x hx).hom (c.exists_geometric_bound_of_generators j)} : Set (X.presheaf.stalk x)) :=
    stalk_eq_span_germ p hV c j D hD x hx
  have h_le_6605 : ideal_sheaf_stalk D η =
      Ideal.span ({(X.presheaf.germ V η hη).hom (c.exists_geometric_bound_of_generators j)} : Set (X.presheaf.stalk η)) :=
    stalk_eq_span_germ p hV c j D hD η hη
  have h_loc_3559 : ideal_sheaf_stalk D η = IsLocalRing.maximalIdeal (X.presheaf.stalk η) :=
    support_specialization_on_affine p hV c j D hD x η hx hη hspec h_loc_22427 stable_subspace_of_commuting_span
  have h_le_215 : ideal_sheaf_stalk I η ≤ IsLocalRing.maximalIdeal (X.presheaf.stalk η) ^ a :=
    (stalk_le_maximal_ideal_pow I η a).mp ha
  have h_loc_24348 : IsLocalRing.maximalIdeal (X.presheaf.stalk η) ^ a =
      Ideal.map (algebraMap (Γ(X, V)) (X.presheaf.stalk η))
        (Ideal.span ({c.exists_geometric_bound_of_generators j ^ a} : Set (Γ(X, V)))) := by
    rw [← h_loc_3559, h_le_6605, Ideal.span_singleton_pow, Ideal.map_span, h_loc_18979]
    simp [Set.image_singleton, map_pow]
  rw [hne_103, Ideal.span_singleton_pow, stalk_ideal_eq_map_germ I x ⟨V, hV⟩ hx,
    Ideal.map_le_iff_le_comap]
  intro g hg
  rw [Ideal.mem_comap]
  have h_mem_1242 : (X.presheaf.germ V η hη).hom g ∈ ideal_sheaf_stalk I η :=
    germ_mem_ideal_stalk I η ⟨V, hV⟩ hη hg
  have exists_square_parameter_configuration : (X.presheaf.germ V η hη).hom g ∈
      Ideal.map (algebraMap (Γ(X, V)) (X.presheaf.stalk η))
        (Ideal.span ({c.exists_geometric_bound_of_generators j ^ a} : Set (Γ(X, V)))) := by
    rw [← h_loc_24348]
    exact h_le_215 h_mem_1242
  obtain ⟨w, hw⟩ := (IsLocalization.mem_map_algebraMap_iff
    (M := (hV.primeIdealOf ⟨η, hη⟩).asIdeal.primeCompl) (S := X.presheaf.stalk η)).mp exists_square_parameter_configuration
  have hw' : algebraMap (Γ(X, V)) (X.presheaf.stalk η) (g * (w.2 : Γ(X, V))) =
      algebraMap (Γ(X, V)) (X.presheaf.stalk η) ((w.1 : Γ(X, V))) := by
    rw [map_mul]
    exact hw
  obtain ⟨cc, hcc⟩ := (IsLocalization.eq_iff_exists
    (M := (hV.primeIdealOf ⟨η, hη⟩).asIdeal.primeCompl)
    (S := X.presheaf.stalk η)).mp hw'
  have h_loc_1118 : ((cc : Γ(X, V)) * (w.2 : Γ(X, V))) ∈
      (hV.primeIdealOf ⟨η, hη⟩).asIdeal.primeCompl := Submonoid.mul_mem _ cc.2 w.2.2
  have h_loc_1141 : ((cc : Γ(X, V)) * (w.2 : Γ(X, V))) * g ∈
      Ideal.span ({c.exists_geometric_bound_of_generators j ^ a} : Set (Γ(X, V))) := by
    have heq : ((cc : Γ(X, V)) * (w.2 : Γ(X, V))) * g = (cc : Γ(X, V)) * (w.1 : Γ(X, V)) := by
      rw [← hcc]
      ring
    rw [heq]
    exact Ideal.mul_mem_left _ _ w.1.2
  have h_loc_25197 : (X.presheaf.germ V x hx).hom ((cc : Γ(X, V)) * (w.2 : Γ(X, V))) ∉
      Ideal.span ({(X.presheaf.germ V x hx).hom (c.exists_geometric_bound_of_generators j)} : Set (X.presheaf.stalk x)) := by
    intro hcon
    exact h_loc_1118 (h_le_7927 _ hcon)
  obtain ⟨d, hd⟩ := Ideal.mem_span_singleton.mp h_loc_1141
  have hA : (X.presheaf.germ V x hx).hom ((cc : Γ(X, V)) * (w.2 : Γ(X, V))) *
      (X.presheaf.germ V x hx).hom g ∈
      Ideal.span ({(X.presheaf.germ V x hx).hom (c.exists_geometric_bound_of_generators j) ^ a} : Set (X.presheaf.stalk x)) := by
    refine Ideal.mem_span_singleton.mpr ⟨(X.presheaf.germ V x hx).hom d, ?_⟩
    rw [← map_mul, hd, map_mul, map_pow]
  exact mem_span_pow_of_mul_mem _ hprime hnzd a _ _ h_loc_25197 hA

private theorem specializes_of_prime_ideal_le {Y : Scheme.{u}} {V : Y.Opens}
    (hV : IsAffineOpen V) (a b : Y) (ha : a ∈ V) (hb : b ∈ V)
    (h : (hV.primeIdealOf ⟨a, ha⟩).asIdeal ≤ (hV.primeIdealOf ⟨b, hb⟩).asIdeal) : a ⤳ b := by
  rw [specializes_iff_mem_closure, mem_closure_iff]
  intro W h_loc_17507 h_loc_25122
  have h_mem_1111 : b ∈ (⟨W, h_loc_17507⟩ : Y.Opens) := h_loc_25122
  obtain ⟨f, h_mem_1994, hbf⟩ :=
    hV.exists_basicOpen_le (⟨b, h_mem_1111⟩ : ↥(⟨W, h_loc_17507⟩ : Y.Opens)) hb
  have hfb : f ∉ (hV.primeIdealOf ⟨b, hb⟩).asIdeal :=
    (is_unit_germ_iff_not_mem_prime hV b hb f).mp ((Scheme.mem_basicOpen Y f b hb).mp hbf)
  have period_pairing_add_left_1 : f ∉ (hV.primeIdealOf ⟨a, ha⟩).asIdeal := fun hcon => hfb (h hcon)
  have haf : a ∈ Y.basicOpen f :=
    (Scheme.mem_basicOpen Y f a ha).mpr ((is_unit_germ_iff_not_mem_prime hV a ha f).mpr period_pairing_add_left_1)
  exact ⟨a, SetLike.le_def.mp h_mem_1994 haf, rfl⟩

private theorem exists_point_of_prime_ideal {Y : Scheme.{u}} {V : Y.Opens} (hV : IsAffineOpen V)
    (P : Ideal Γ(Y, V)) (hP : P.IsPrime) :
    ∃ (ξ : Y) (hξ : ξ ∈ V), (hV.primeIdealOf ⟨ξ, hξ⟩).asIdeal = P := by
  have hsub : Set.range hV.fromSpec.base ⊆ (V : Set Y) := hV.range_fromSpec.subset
  have hmem : hV.fromSpec.base (⟨P, hP⟩ : PrimeSpectrum Γ(Y, V)) ∈ V :=
    hsub (Set.mem_range_self _)
  refine ⟨hV.fromSpec.base (⟨P, hP⟩ : PrimeSpectrum Γ(Y, V)), hmem, ?_⟩
  have h1 : hV.fromSpec.base (hV.primeIdealOf
      ⟨hV.fromSpec.base (⟨P, hP⟩ : PrimeSpectrum Γ(Y, V)), hmem⟩) =
      hV.fromSpec.base (⟨P, hP⟩ : PrimeSpectrum Γ(Y, V)) :=
    hV.fromSpec_primeIdealOf ⟨hV.fromSpec.base (⟨P, hP⟩ : PrimeSpectrum Γ(Y, V)), hmem⟩
  exact congrArg PrimeSpectrum.asIdeal (hV.fromSpec.isOpenEmbedding.injective h1)

theorem exists_support_component_1 (D : X.IdealSheafData)
    (hloc : ∀ x : X, ∃ (U : X.Opens) (_ : x ∈ U) (n : ℕ) (c : EtaleCoordinateChart p U n),
      restrict_ideal_sheaf D U = ⊤ ∨ ∃ j : Fin n, restrict_ideal_sheaf D U = c.coordinate_stratum_ideal_1 {j})
    {C : Set X} (hC : IsIrreducible C) (h_subset_78 : C ⊆ (D.support : Set X))
    (h_le_3171 : ∀ C' : Set X, IsIrreducible C' → C ⊆ C' → C' ⊆ (D.support : Set X) → C' = C)
    (x : X) (hx : x ∈ C) :
    ∃ (V : X.Opens) (hV : IsAffineOpen V) (_ : x ∈ V) (hη : hC.genericPoint ∈ V) (n : ℕ)
      (c : EtaleCoordinateChart p V n) (j : Fin n),
      restrict_ideal_sheaf D V = c.coordinate_stratum_ideal_1 {j} ∧ hC.genericPoint ⤳ x ∧
        hC.genericPoint ∈ D.support ∧
        ∀ P : Ideal Γ(X, V), P.IsPrime → c.exists_geometric_bound_of_generators j ∈ P →
          P ≤ (hV.primeIdealOf ⟨hC.genericPoint, hη⟩).asIdeal →
          P = (hV.primeIdealOf ⟨hC.genericPoint, hη⟩).asIdeal := by
  have h_loc_16356 : IsClosed C := support_component_closed D hC h_subset_78 h_le_3171
  have h_loc_12276 : closure ({hC.genericPoint} : Set X) = closure C :=
    (QuasiSober.sober hC.closure isClosed_closure).choose_spec
  have hgen : closure ({hC.genericPoint} : Set X) = C := by
    rw [h_loc_12276]
    exact h_loc_16356.closure_eq
  have h_mem_1449 : hC.genericPoint ∈ C := by
    have h1 : hC.genericPoint ∈ closure ({hC.genericPoint} : Set X) := subset_closure rfl
    rwa [hgen] at h1
  have hspec : hC.genericPoint ⤳ x := by
    have h1 : x ∈ closure ({hC.genericPoint} : Set X) := by
      rw [hgen]
      exact hx
    exact specializes_iff_mem_closure.mpr h1
  obtain ⟨U, hxU, n, c, h_mem_2233⟩ := hloc x
  have h_mem_1123 : x ∈ D.support := h_subset_78 hx
  have eva_108 : ¬ (restrict_ideal_sheaf D U = ⊤) := fun htop =>
    not_mem_support_of_restrict_top D U htop x hxU h_mem_1123
  obtain ⟨j, h_loc_16229⟩ := h_mem_2233.resolve_left eva_108
  obtain ⟨W, hxW, hW⟩ := Scheme.exists_affine_open_neighborhood_1 x
  obtain ⟨f, hfU, hxf⟩ := hW.exists_basicOpen_le (⟨x, hxU⟩ : ↥U) hxW
  have h_loc_11180 : IsAffineOpen (X.basicOpen f) := hW.basicOpen f
  have hVU : X.basicOpen f ≤ U := hfU
  have hxV : x ∈ X.basicOpen f := hxf
  have h_mem_1149 : hC.genericPoint ∈ X.basicOpen f := hspec.mem_open (X.basicOpen f).isOpen hxV
  have h_loc_3782 : restrict_ideal_sheaf D (X.basicOpen f) = (c.exists_algebraically_closed_lift hVU).coordinate_stratum_ideal_1 {j} :=
    restrict_coordinate_ideal hVU c D {j} h_loc_16229
  refine ⟨X.basicOpen f, h_loc_11180, hxV, h_mem_1149, n, c.exists_algebraically_closed_lift hVU, j, h_loc_3782, hspec, h_subset_78 h_mem_1449, ?_⟩
  intro P hP h_loc_18213 hle_118
  obtain ⟨ξ, h_arg_7208, h_loc_5188⟩ := exists_point_of_prime_ideal h_loc_11180 P hP
  have h_mem_35 : ξ ∈ D.support := by
    rw [mem_support_iff_stalk_ne_top,
      stalk_eq_span_germ p h_loc_11180 (c.exists_algebraically_closed_lift hVU) j D h_loc_3782 ξ h_arg_7208]
    intro htop
    have hu := Ideal.span_singleton_eq_top.mp htop
    have hnot :=
      (is_unit_germ_iff_not_mem_prime h_loc_11180 ξ h_arg_7208 ((c.exists_algebraically_closed_lift hVU).exists_geometric_bound_of_generators j)).mp hu
    rw [h_loc_5188] at hnot
    exact hnot h_loc_18213
  have h_loc_13877 : ξ ⤳ hC.genericPoint :=
    specializes_of_prime_ideal_le h_loc_11180 ξ hC.genericPoint h_arg_7208 h_mem_1149
      (by rw [h_loc_5188]; exact hle_118)
  have h_loc_25172 : closure ({ξ} : Set X) ⊆ (D.support : Set X) :=
    closure_minimal (Set.singleton_subset_iff.mpr h_mem_35) D.support.2
  have h_subset_99 : C ⊆ closure ({ξ} : Set X) := by
    have h1 : closure ({hC.genericPoint} : Set X) ⊆ closure ({ξ} : Set X) :=
      closure_minimal (Set.singleton_subset_iff.mpr (specializes_iff_mem_closure.mp h_loc_13877))
        isClosed_closure
    rwa [hgen] at h1
  have h_loc_5482 : closure ({ξ} : Set X) = C :=
    h_le_3171 _ isIrreducible_singleton.closure h_subset_99 h_loc_25172
  have h_mem_934 : ξ ∈ C := by
    have h1 : ξ ∈ closure ({ξ} : Set X) := subset_closure rfl
    rwa [h_loc_5482] at h1
  have h_loc_98 : hC.genericPoint ⤳ ξ := by
    have h1 : ξ ∈ closure ({hC.genericPoint} : Set X) := by
      rw [hgen]
      exact h_mem_934
    exact specializes_iff_mem_closure.mpr h1
  have h_loc_10168 : (h_loc_11180.primeIdealOf ⟨hC.genericPoint, h_mem_1149⟩).asIdeal ≤ P := by
    rw [← h_loc_5188]
    exact prime_le_of_specializes h_loc_11180 hC.genericPoint ξ h_mem_1149 h_arg_7208 h_loc_98
  exact le_antisymm hle_118 h_loc_10168

theorem irreducible_subset_coordinate_support_1 (D : X.IdealSheafData)
    (hloc : ∀ x : X, ∃ (U : X.Opens) (_ : x ∈ U) (n : ℕ) (c : EtaleCoordinateChart p U n),
      restrict_ideal_sheaf D U = ⊤ ∨ ∃ j : Fin n, restrict_ideal_sheaf D U = c.coordinate_stratum_ideal_1 {j})
    {C : Set X} (hC : IsIrreducible C) (h_subset_78 : C ⊆ (D.support : Set X))
    (h_le_3171 : ∀ C' : Set X, IsIrreducible C' → C ⊆ C' → C' ⊆ (D.support : Set X) → C' = C)
    (I : X.IdealSheafData) (a : ℕ) (ha : (a : ℕ∞) ≤ ideal_order_at I hC.genericPoint)
    (x : X) (hx : x ∈ C) :
    ideal_sheaf_stalk I x ≤ ideal_sheaf_stalk D x ^ a := by
  obtain ⟨V, hV, hxV, h_mem_1149, n, c, j, hD, hspec, h_loc_22427, stable_subspace_of_commuting_span⟩ :=
    exists_support_component_1 p D hloc hC h_subset_78 h_le_3171 x hx
  exact coordinate_order_specialization p hV c j D hD x hC.genericPoint hxV h_mem_1149 hspec
    h_loc_22427 stable_subspace_of_commuting_span I a ha

theorem irreducible_subset_coordinate_support (D : X.IdealSheafData)
    (hloc : ∀ x : X, ∃ (U : X.Opens) (_ : x ∈ U) (n : ℕ) (c : EtaleCoordinateChart p U n),
      restrict_ideal_sheaf D U = ⊤ ∨ ∃ j : Fin n, restrict_ideal_sheaf D U = c.coordinate_stratum_ideal_1 {j})
    {C : Set X} (hC : IsIrreducible C) (h_subset_78 : C ⊆ (D.support : Set X))
    (h_le_3171 : ∀ C' : Set X, IsIrreducible C' → C ⊆ C' → C' ⊆ (D.support : Set X) → C' = C) :
    ideal_sheaf_stalk D hC.genericPoint =
      IsLocalRing.maximalIdeal (X.presheaf.stalk hC.genericPoint) := by
  obtain ⟨x, hx⟩ := hC.1
  obtain ⟨V, hV, hxV, h_mem_1149, n, c, j, hD, hspec, h_loc_22427, stable_subspace_of_commuting_span⟩ :=
    exists_support_component_1 p D hloc hC h_subset_78 h_le_3171 x hx
  exact support_specialization_on_affine p hV c j D hD x hC.genericPoint hxV h_mem_1149 hspec
    h_loc_22427 stable_subspace_of_commuting_span

theorem component_order_of_coordinate_stratum (D : X.IdealSheafData)
    (hloc : ∀ x : X, ∃ (U : X.Opens) (_ : x ∈ U) (n : ℕ) (c : EtaleCoordinateChart p U n),
      restrict_ideal_sheaf D U = ⊤ ∨ ∃ j : Fin n, restrict_ideal_sheaf D U = c.coordinate_stratum_ideal_1 {j})
    {C : Set X} (hC : IsIrreducible C) (h_subset_78 : C ⊆ (D.support : Set X))
    (h_le_3171 : ∀ C' : Set X, IsIrreducible C' → C ⊆ C' → C' ⊆ (D.support : Set X) → C' = C)
    (I : X.IdealSheafData) (a : ℕ) (ha : ideal_order_at I hC.genericPoint = (a : ℕ∞)) :
    ¬ ideal_sheaf_stalk I hC.genericPoint ≤ ideal_sheaf_stalk D hC.genericPoint ^ (a + 1) := by
  intro hcon
  rw [irreducible_subset_coordinate_support p D hloc hC h_subset_78 h_le_3171] at hcon
  have h : ((a + 1 : ℕ) : ℕ∞) ≤ ideal_order_at I hC.genericPoint :=
    (stalk_le_maximal_ideal_pow I hC.genericPoint (a + 1)).mpr hcon
  rw [ha] at h
  have h2 : (a : ℕ∞) < ((a + 1 : ℕ) : ℕ∞) := by exact_mod_cast Nat.lt_succ_self a
  exact absurd h (not_le.mpr h2)

end SchemeGeometry_7
