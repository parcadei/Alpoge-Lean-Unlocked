import Mathlib
import R.ReesConstantLocalization_M20593
import R.SchemeResolutionProperty_M25534
import R.BlowupChartCoordinateApply_M68617
import R.RestrictCoordinateIdeal_M86799
import R.ExistsGeometricBoundOfGenerators_M86160
import R.AppTopCompApply_M67315
import R.EtaleCoordinateChart_M97060
import R.NotMemSupportOfRestrictTop_M90830
import R.MemOrderAtLeastLocus_M29553
import R.SupportComapEqPreimage_M12810
import R.StableUnderBaseChangedEndomorphism_M91027
import R.ExistsIndependentLinearProjections_M37445
import R.BoundaryOrderEqOne_M83030
import R.BoundaryIntersectionBounds_M42939
import R.IntegralLieBracketBasis_M20838
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.SchemeOverField_M99152
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry_7

private theorem mem_basic_open_iff_not_mem_prime_1 {X : Scheme.{u}} {V : X.Opens} (hV : IsAffineOpen V)
    {x : ↥X} (hx : x ∈ V) (f : Γ(X, V)) :
    x ∈ X.basicOpen f ↔ f ∉ (hV.primeIdealOf ⟨x, hx⟩).asIdeal := by
  have h1 : hV.fromSpec.base (hV.primeIdealOf ⟨x, hx⟩) = x := hV.fromSpec_primeIdealOf ⟨x, hx⟩
  have h2 : (hV.primeIdealOf ⟨x, hx⟩) ∈ hV.fromSpec ⁻¹ᵁ X.basicOpen f ↔ x ∈ X.basicOpen f := by
    show hV.fromSpec.base (hV.primeIdealOf ⟨x, hx⟩) ∈ X.basicOpen f ↔ _
    rw [h1]
  rw [← h2, hV.fromSpec_preimage_basicOpen]
  exact PrimeSpectrum.mem_basicOpen f _

private theorem mem_support_iff_le_prime_1 {X : Scheme.{u}} (I : X.IdealSheafData) {V : X.Opens}
    (hV : IsAffineOpen V) {x : ↥X} (hx : x ∈ V) :
    x ∈ I.support ↔ I.ideal ⟨V, hV⟩ ≤ (hV.primeIdealOf ⟨x, hx⟩).asIdeal := by
  rw [Scheme.IdealSheafData.mem_support_iff_of_mem (U := ⟨V, hV⟩) hx, Scheme.mem_zeroLocus_iff]
  constructor
  · intro h f hf
    by_contra hfP
    exact h f hf ((mem_basic_open_iff_not_mem_prime_1 hV hx f).mpr hfP)
  · intro h f hf hb
    exact (mem_basic_open_iff_not_mem_prime_1 hV hx f).mp hb (h (SetLike.mem_coe.mp hf))

private theorem mem_of_mul_pow_mem {R : Type u} [CommRing R] (I : Ideal R) (g : R)
    (hnzd : ∀ x : R, g * x ∈ I → x ∈ I) :
    ∀ (n : ℕ) (u : R), u * g ^ n ∈ I → u ∈ I := by
  intro n
  induction n with
  | zero =>
      intro u h
      simpa using h
  | succ n ih =>
      intro u h
      refine ih u (hnzd _ ?_)
      have e : g * (u * g ^ n) = u * g ^ (n + 1) := by ring
      rw [e]
      exact h

private theorem exists_prime_avoiding {R : Type u} [CommRing R] (I : Ideal R) (g : R)
    (hnzd : ∀ x : R, g * x ∈ I → x ∈ I)
    (P : Ideal R) (hP : P.IsPrime) (hIP : I ≤ P) :
    ∃ Q : Ideal R, Q.IsPrime ∧ I ≤ Q ∧ Q ≤ P ∧ g ∉ Q := by
  classical
  have h1P : (1 : R) ∉ P := fun h => hP.ne_top ((Ideal.eq_top_iff_one P).mpr h)
  let M : Submonoid R :=
    { carrier := {x : R | ∃ (u : R) (n : ℕ), u ∉ P ∧ x = u * g ^ n}
      mul_mem' := by
        rintro x y ⟨u, n, hu, rfl⟩ ⟨v, l, wed_100, rfl⟩
        refine ⟨u * v, n + l, ?_, by ring⟩
        intro h
        rcases hP.mem_or_mem h with h' | h'
        · exact hu h'
        · exact wed_100 h'
      one_mem' := ⟨1, 0, h1P, by ring⟩ }
  have hdisj : Disjoint (I : Set R) (M : Set R) := by
    rw [Set.disjoint_left]
    rintro x hxI ⟨u, n, hu, rfl⟩
    exact hu (hIP (mem_of_mul_pow_mem I g hnzd n u hxI))
  obtain ⟨Q, hQ, hIQ, h_le_1633⟩ := Ideal.exists_le_prime_disjoint I M hdisj
  refine ⟨Q, hQ, hIQ, ?_, ?_⟩
  · intro x hx
    by_contra hxP
    exact Set.disjoint_left.mp h_le_1633 hx ⟨x, 0, hxP, by ring⟩
  · intro hg
    exact Set.disjoint_left.mp h_le_1633 hg ⟨1, 1, h1P, by ring⟩

private theorem mem_map_of_mul_mem_map {P A : Type u} [CommRing P] [CommRing A]
    {f : P →+* A} (hf : f.Etale) (I : Ideal P) (w : P)
    (hw : ∀ a b : P ⧸ I,
      (Ideal.Quotient.mk I) w * a = (Ideal.Quotient.mk I) w * b → a = b)
    (x : A) (hx : f w * x ∈ Ideal.map f I) : x ∈ Ideal.map f I := by
  have hg : (Ideal.quotientMap (Ideal.map f I) f Ideal.le_comap_map).Etale :=
    etale_quotient_map hf I
  let _ : Algebra (P ⧸ I) (A ⧸ Ideal.map f I) :=
    (Ideal.quotientMap (Ideal.map f I) f Ideal.le_comap_map).toAlgebra
  have : Algebra.Etale (P ⧸ I) (A ⧸ Ideal.map f I) := hg
  have : Module.Flat (P ⧸ I) (A ⧸ Ideal.map f I) := inferInstance
  have hy : (Ideal.quotientMap (Ideal.map f I) f Ideal.le_comap_map)
        ((Ideal.Quotient.mk I) w) * (Ideal.Quotient.mk (Ideal.map f I)) x = 0 := by
    rw [Ideal.quotientMap_mk, ← map_mul]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hx
  have eval2_smul_of_is_homogeneous : ((Ideal.Quotient.mk I) w) • ((Ideal.Quotient.mk (Ideal.map f I)) x)
      = (0 : A ⧸ Ideal.map f I) := by
    show (Ideal.quotientMap (Ideal.map f I) f Ideal.le_comap_map)
        ((Ideal.Quotient.mk I) w) * (Ideal.Quotient.mk (Ideal.map f I)) x = 0
    exact hy
  have h_loc_2722 : IsSMulRegular (P ⧸ I) ((Ideal.Quotient.mk I) w) := fun a b h => hw a b h
  have hreg : IsSMulRegular (A ⧸ Ideal.map f I) ((Ideal.Quotient.mk I) w) := h_loc_2722.of_flat
  have house_zero_2 : (Ideal.Quotient.mk (Ideal.map f I)) x = 0 := by
    refine hreg ?_
    show ((Ideal.Quotient.mk I) w) • ((Ideal.Quotient.mk (Ideal.map f I)) x)
      = ((Ideal.Quotient.mk I) w) • (0 : A ⧸ Ideal.map f I)
    rw [smul_zero]
    exact eval2_smul_of_is_homogeneous
  exact Ideal.Quotient.eq_zero_iff_mem.mp house_zero_2

private theorem coordinate_ideal_saturated (k : Type u) [Field k] (m : ℕ)
    (S : Finset (Fin m)) {s : Fin m} (hs : s ∉ S) (r : MvPolynomial (ULift.{u} (Fin m)) k)
    (h : MvPolynomial.X (ULift.up.{u} s) * r ∈ coordinate_ideal_of_finset k m S) :
    r ∈ coordinate_ideal_of_finset k m S := by
  classical
  obtain ⟨ψ, h_loc_5758, h_loc_18362⟩ :
      ∃ ψ : MvPolynomial (ULift.{u} (Fin m)) k →+* MvPolynomial (ULift.{u} (Fin m)) k,
        (∀ a : k, ψ (MvPolynomial.C a) = MvPolynomial.C a) ∧
        (∀ j : Fin m, ψ (MvPolynomial.X (ULift.up.{u} j))
          = if j ∈ S then 0 else MvPolynomial.X (ULift.up.{u} j)) := by
    refine ⟨MvPolynomial.eval₂Hom MvPolynomial.C
      (fun i : ULift.{u} (Fin m) =>
        if i.down ∈ S then (0 : MvPolynomial (ULift.{u} (Fin m)) k)
        else MvPolynomial.X i), ?_, ?_⟩
    · intro a
      simp
    · intro j
      simp
  have exists_det_difference_representation : coordinate_ideal_of_finset k m S ≤ RingHom.ker ψ := by
    rw [coordinate_ideal_eq_span, Ideal.span_le]
    rintro _ ⟨j, hj, rfl⟩
    have hz : ψ (MvPolynomial.X (ULift.up.{u} j)) = 0 := by
      rw [h_loc_18362 j]
      exact if_pos (Finset.mem_coe.mp hj)
    exact SetLike.mem_coe.mpr (RingHom.mem_ker.mpr hz)
  have key : (Ideal.Quotient.mk (coordinate_ideal_of_finset k m S)).comp ψ
      = Ideal.Quotient.mk (coordinate_ideal_of_finset k m S) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      rw [RingHom.comp_apply, h_loc_5758]
    · intro i
      obtain ⟨j⟩ := i
      rw [RingHom.comp_apply, h_loc_18362 j]
      by_cases hi : j ∈ S
      · rw [if_pos hi, map_zero]
        exact (Ideal.Quotient.eq_zero_iff_mem.mpr (variable_mem_coordinate_ideal k m S hi)).symm
      · rw [if_neg hi]
  have h0 : ψ (MvPolynomial.X (ULift.up.{u} s) * r) = 0 :=
    RingHom.mem_ker.mp (exists_det_difference_representation h)
  rw [map_mul, h_loc_18362 s, if_neg hs] at h0
  have h_mem_2113 : (MvPolynomial.X (ULift.up.{u} s) : MvPolynomial (ULift.{u} (Fin m)) k) ≠ 0 :=
    MvPolynomial.X_ne_zero _
  have h_loc_4689 : ψ r = 0 := by
    rcases mul_eq_zero.mp h0 with h1 | h1
    · exact absurd h1 h_mem_2113
    · exact h1
  have hfin := DFunLike.congr_fun key r
  rw [RingHom.comp_apply, h_loc_4689, map_zero] at hfin
  exact Ideal.Quotient.eq_zero_iff_mem.mp hfin.symm

private theorem coordinate_ideal_of_not_mem {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {V : X.Opens} (hV : IsAffineOpen V) {m : ℕ}
    (c : EtaleCoordinateChart p V m) (Z D : X.IdealSheafData) (S : Finset (Fin m)) (s : Fin m)
    (hs : s ∉ S) (int_109 : restrict_ideal_sheaf Z V = c.coordinate_stratum_ideal_1 S)
    (hD : restrict_ideal_sheaf D V = c.coordinate_stratum_ideal_1 {s})
    (ξ : ↥X) (h_arg_7208 : ξ ∈ V) (h_mem_920 : ξ ∈ Z.support) (h_arg_3145 : ξ ∈ D.support)
    (stable_subspace_of_commuting_span : ∀ η : ↥X, η ∈ Z.support → ξ ∈ closure ({η} : Set ↥X) → η ∈ D.support) : False := by
  classical
  have h_loc_2342 : Ideal.map c.blowup_chart_map (coordinate_ideal_of_finset k m S) = Z.ideal ⟨V, hV⟩ :=
    c.map_coordinate_ideal_1 hV Z S int_109
  have hID : Ideal.map c.blowup_chart_map (coordinate_ideal_of_finset k m {s}) = D.ideal ⟨V, hV⟩ :=
    c.map_coordinate_ideal_1 hV D {s} hD
  have h_loc_25076 : D.ideal ⟨V, hV⟩ = Ideal.span {c.exists_geometric_bound_of_generators s} := by
    rw [← hID, coordinate_ideal_eq_span, Finset.coe_singleton, Set.image_singleton, Ideal.map_span,
      Set.image_singleton, c.chart_eval_variable]
  have hnzd : ∀ x : Γ(X, V), c.exists_geometric_bound_of_generators s * x ∈ Z.ideal ⟨V, hV⟩ → x ∈ Z.ideal ⟨V, hV⟩ := by
    intro x hx
    rw [← h_loc_2342] at hx ⊢
    refine mem_map_of_mul_mem_map (c.blowup_chart_map_etale hV) (coordinate_ideal_of_finset k m S)
      (MvPolynomial.X (ULift.up.{u} s)) ?_ x ?_
    · intro A B hAB
      obtain ⟨A', rfl⟩ := Ideal.Quotient.mk_surjective A
      obtain ⟨B', rfl⟩ := Ideal.Quotient.mk_surjective B
      rw [← map_mul, ← map_mul, Ideal.Quotient.eq, ← mul_sub] at hAB
      exact Ideal.Quotient.eq.mpr (coordinate_ideal_saturated k m S hs (A' - B') hAB)
    · rw [c.chart_eval_variable]
      exact hx
  have hIP : Z.ideal ⟨V, hV⟩ ≤ (hV.primeIdealOf ⟨ξ, h_arg_7208⟩).asIdeal :=
    (mem_support_iff_le_prime_1 Z hV h_arg_7208).mp h_mem_920
  obtain ⟨Q, hQp, hIQ, hQP, h_loc_7537⟩ :=
    exists_prime_avoiding (Z.ideal ⟨V, hV⟩) (c.exists_geometric_bound_of_generators s) hnzd
      (hV.primeIdealOf ⟨ξ, h_arg_7208⟩).asIdeal (hV.primeIdealOf ⟨ξ, h_arg_7208⟩).isPrime hIP
  obtain ⟨q, h_loc_1783⟩ : ∃ q : PrimeSpectrum Γ(X, V), q.asIdeal = Q := ⟨⟨Q, hQp⟩, rfl⟩
  have hrange : hV.fromSpec.base q ∈ V := by
    have h0 : hV.fromSpec.base q ∈ Set.range ⇑hV.fromSpec.base := ⟨q, rfl⟩
    rw [hV.range_fromSpec] at h0
    exact h0
  have h_loc_23490 : hV.primeIdealOf ⟨hV.fromSpec.base q, hrange⟩ = q := by
    apply hV.fromSpec.isOpenEmbedding.injective
    rw [hV.fromSpec_primeIdealOf]
  have h_mem_30 : hV.fromSpec.base q ∈ Z.support := by
    rw [mem_support_iff_le_prime_1 Z hV hrange, h_loc_23490, h_loc_1783]
    exact hIQ
  have hspec : ξ ∈ closure ({hV.fromSpec.base q} : Set ↥X) := by
    have hle : q.asIdeal ≤ (hV.primeIdealOf ⟨ξ, h_arg_7208⟩).asIdeal := by
      rw [h_loc_1783]
      exact hQP
    have h1 : q ⤳ hV.primeIdealOf ⟨ξ, h_arg_7208⟩ := (PrimeSpectrum.le_iff_specializes _ _).mp hle
    have h2 := h1.map hV.fromSpec.base.hom.continuous
    rw [hV.fromSpec_primeIdealOf] at h2
    exact specializes_iff_mem_closure.mp h2
  have h_loc_7175 := stable_subspace_of_commuting_span _ h_mem_30 hspec
  rw [mem_support_iff_le_prime_1 D hV hrange, h_loc_23490, h_loc_25076, h_loc_1783] at h_loc_7175
  exact h_loc_7537 (h_loc_7175 (Ideal.mem_span_singleton_self _))

private theorem boundary_support_of_subset (T : SchemeOverField.{u}) (hT : T.theta_value_entry_nonvanishing)
    (J : Finset (Fin T.boundary.length)) (C : Set ↥T.scheme)
    (hC : C ∈ exists_independent_linear_projections T.boundary J) (i : Fin T.boundary.length) (hi : i ∉ J)
    (hsub : C ⊆ ((T.boundary.get i).support : Set ↥T.scheme)) : False := by
  classical
  obtain ⟨hirr, h_subset_78, hmax⟩ := hC
  have h_irred_43 : IsIrreducible C := hirr
  have hclosed : IsClosed C :=
    support_component_closed (indexed_ideal_product T.boundary J) h_irred_43 h_subset_78 hmax
  have hgen : closure ({h_irred_43.genericPoint} : Set ↥T.scheme) = C := by
    have h : closure ({h_irred_43.genericPoint} : Set ↥T.scheme) = closure C :=
      h_irred_43.genericPoint_closure_eq
    rw [h, hclosed.closure_eq]
  have h_mem_702 : h_irred_43.genericPoint ∈ C := IsGenericPoint.mem hgen
  have h_mem_2301 : h_irred_43.genericPoint ∈ (indexed_ideal_product T.boundary J).support := h_subset_78 h_mem_702
  have h_mem_913 : h_irred_43.genericPoint ∈ (T.boundary.get i).support := hsub h_mem_702
  obtain ⟨U, h_mem_279, m, c, a, hinj, hnone, hsome⟩ := hT.scheme_compatibility.2 h_irred_43.genericPoint
  obtain ⟨V, hV0, h_loc_9083, hVU⟩ :=
    TopologicalSpace.Opens.isBasis_iff_nbhd.mp T.scheme.isBasis_affineOpens h_mem_279
  have hV : IsAffineOpen V := hV0
  have key : ∀ j : Fin T.boundary.length, h_irred_43.genericPoint ∈ (T.boundary.get j).support →
      ∃ t : Fin m, a (j : ℕ) = some t ∧
        restrict_ideal_sheaf (T.boundary.get j) V = (c.exists_algebraically_closed_lift hVU).coordinate_stratum_ideal_1 {t} := by
    intro j hj
    cases hA : a (j : ℕ) with
    | none =>
        exfalso
        have h1 : restrict_ideal_sheaf (T.boundary[(j : ℕ)]'j.isLt) U = ⊤ := hnone (j : ℕ) j.isLt hA
        have h2 : restrict_ideal_sheaf (T.boundary.get j) U = ⊤ := by
          rw [List.get_eq_getElem]
          exact h1
        exact not_mem_support_of_restrict_top (T.boundary.get j) U h2
          h_irred_43.genericPoint h_mem_279 hj
    | some t =>
        refine ⟨t, rfl, ?_⟩
        have h1 : restrict_ideal_sheaf (T.boundary[(j : ℕ)]'j.isLt) U = c.coordinate_stratum_ideal_1 {t} :=
          hsome (j : ℕ) j.isLt t hA
        have h2 : restrict_ideal_sheaf (T.boundary.get j) U = c.coordinate_stratum_ideal_1 {t} := by
          rw [List.get_eq_getElem]
          exact h1
        exact restrict_coordinate_ideal hVU c (T.boundary.get j) {t} h2
  have h_mem_2363 : ∀ j ∈ J, h_irred_43.genericPoint ∈ (T.boundary.get j).support := by
    intro j hj
    refine Scheme.IdealSheafData.support_antitone ?_ h_mem_2301
    rw [indexed_ideal_product_eq_sup]
    exact le_biSup T.boundary.get hj
  obtain ⟨is_term_sum, hsi, h_loc_20039⟩ := key i h_mem_913
  obtain ⟨S, h_mem_2308⟩ :
      ∃ S : Finset (Fin m), ∀ t : Fin m, t ∈ S ↔ ∃ j ∈ J, a (j : ℕ) = some t :=
    ⟨Finset.univ.filter (fun t : Fin m => ∃ j ∈ J, a (j : ℕ) = some t), by
      intro t
      simp⟩
  have h_loc_20718 : is_term_sum ∉ S := by
    intro hmem
    obtain ⟨j, hj, haj⟩ := (h_mem_2308 is_term_sum).mp hmem
    have com_102 : (i : ℕ) = (j : ℕ) := hinj (i : ℕ) i.isLt (j : ℕ) j.isLt is_term_sum hsi haj
    have hij : i = j := Fin.eq_of_val_eq com_102
    exact hi (by rw [hij]; exact hj)
  have h_loc_6571 : restrict_ideal_sheaf (indexed_ideal_product T.boundary J) V = (c.exists_algebraically_closed_lift hVU).coordinate_stratum_ideal_1 S := by
    have pri_105 : restrict_ideal_sheaf (indexed_ideal_product T.boundary J) V
        = ⨆ j ∈ J, restrict_ideal_sheaf (T.boundary.get j) V := by
      rw [indexed_ideal_product_eq_sup]
      exact IdealSheafPullback_1.restrict_ideal_finset_sup V T.boundary.get J
    have hcb : (c.exists_algebraically_closed_lift hVU).coordinate_stratum_ideal_1 S = ⨆ t ∈ S, (c.exists_algebraically_closed_lift hVU).coordinate_stratum_ideal_1 {t} :=
      IdealSheafPullback_1.coordinate_stratum_eq_sup_singletons T.structure_morphism_to_spec V m (c.exists_algebraically_closed_lift hVU) S
    rw [pri_105, hcb]
    refine le_antisymm (iSup₂_le fun j hj => ?_) (iSup₂_le fun t ht => ?_)
    · obtain ⟨t, hat, hres⟩ := key j (h_mem_2363 j hj)
      rw [hres]
      exact le_biSup (fun t : Fin m => (c.exists_algebraically_closed_lift hVU).coordinate_stratum_ideal_1 {t})
        ((h_mem_2308 t).mpr ⟨j, hj, hat⟩)
    · obtain ⟨j, hj, hat⟩ := (h_mem_2308 t).mp ht
      obtain ⟨t', h_loc_18718, hres⟩ := key j (h_mem_2363 j hj)
      have h_loc_16547 : t = t' := Option.some.inj (hat.symm.trans h_loc_18718)
      rw [h_loc_16547, ← hres]
      exact le_biSup (fun j : Fin T.boundary.length => restrict_ideal_sheaf (T.boundary.get j) V) hj
  refine coordinate_ideal_of_not_mem hV (c.exists_algebraically_closed_lift hVU) (indexed_ideal_product T.boundary J) (T.boundary.get i)
    S is_term_sum h_loc_20718 h_loc_6571 h_loc_20039 h_irred_43.genericPoint h_loc_9083 h_mem_2301 h_mem_913 ?_
  intro η h_mem_30 h_arg_5127
  have h_irred_29 : IsIrreducible (closure ({η} : Set ↥T.scheme)) := isIrreducible_singleton.closure
  have hs1 : C ⊆ closure ({η} : Set ↥T.scheme) := by
    rw [← hgen]
    exact closure_minimal (Set.singleton_subset_iff.mpr h_arg_5127) isClosed_closure
  have det_eq_weight_two_minor : closure ({η} : Set ↥T.scheme)
      ⊆ ((indexed_ideal_product T.boundary J).support : Set ↥T.scheme) :=
    closure_minimal (Set.singleton_subset_iff.mpr h_mem_30)
      (indexed_ideal_product T.boundary J).support.2
  have heq : closure ({η} : Set ↥T.scheme) = C := hmax _ h_irred_29 hs1 det_eq_weight_two_minor
  have h_mem_1449 : η ∈ C := by
    rw [← heq]
    exact subset_closure (Set.mem_singleton η)
  exact hsub h_mem_1449

theorem subset_boundary_support_iff : ∀ (T : SchemeOverField.{u}), T.theta_value_entry_nonvanishing →
    ∀ (J : Finset (Fin T.boundary.length)),
      ∀ C ∈ exists_independent_linear_projections T.boundary J,
        ∀ (i : Fin T.boundary.length),
          C ⊆ ((T.boundary.get i).support : Set ↥T.scheme) ↔ i ∈ J := by
  intro T hT J C hC i
  constructor
  · intro hsub
    by_contra hi
    exact boundary_support_of_subset T hT J C hC i hi hsub
  · intro hi x hx
    have hle : T.boundary.get i ≤ indexed_ideal_product T.boundary J := by
      rw [indexed_ideal_product_eq_sup]
      exact le_biSup T.boundary.get hi
    exact Scheme.IdealSheafData.support_antitone hle (hC.2.1 hx)

end SchemeGeometry_7

end
