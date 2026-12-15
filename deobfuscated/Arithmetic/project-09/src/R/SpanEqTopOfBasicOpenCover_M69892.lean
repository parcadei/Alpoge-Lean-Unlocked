import Mathlib
import R.ExistsGeometricBoundOfGenerators_M86160
import R.ExistsGeometricBoundOfGenerators_M88175
import R.ExistsAlgebraicallyClosedLift_M73645
import R.IdealEqTopOfRestrictEqTop_M66343
import R.OpenLePreimageTop_M26590
import R.FormallyEtalePolynomialExtension_M78972
import R.MemOrderAtLeastLocus_M29553
import R.ExistsAffineOpenNeighborhood_M95754
import R.SmoothPullbackDifferentialIdeal_M29073
import R.MemSupportComapOfMemSupport_M17658
import R.MatrixMeasureMulLe_M80962

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemeGeometry_7

private theorem span_eq_top_of_basic_open_cover_1 {X : Scheme.{u}} {U : X.Opens}
    (hU : IsAffineOpen U) (s : Set Γ(X, U)) (hcov : ∀ x ∈ U, ∃ g ∈ s, x ∈ X.basicOpen g) :
    Ideal.span s = ⊤ := by
  by_contra eva_108
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ eva_108
  have hmp : m.IsPrime := hm.isPrime
  have hx : hU.fromSpec.base (⟨m, hmp⟩ : PrimeSpectrum Γ(X, U)) ∈ U := by
    have hr : hU.fromSpec.base (⟨m, hmp⟩ : PrimeSpectrum Γ(X, U))
        ∈ Set.range hU.fromSpec.base := ⟨_, rfl⟩
    rw [hU.range_fromSpec] at hr
    exact hr
  obtain ⟨g, hgs, hg⟩ := hcov _ hx
  have hmem : (⟨m, hmp⟩ : PrimeSpectrum Γ(X, U)) ∈ hU.fromSpec ⁻¹ᵁ X.basicOpen g := hg
  rw [hU.fromSpec_preimage_basicOpen] at hmem
  have hnot : g ∉ m := hmem
  exact hnot (hle (Ideal.subset_span hgs))

private theorem ideal_eq_of_affine_restriction {X : Scheme.{u}} (I J : X.IdealSheafData)
    (V W : X.affineOpens) (h : (W : X.Opens) ≤ (V : X.Opens)) (hIJ : I.ideal V = J.ideal V) :
    I.ideal W = J.ideal W := by
  have e : (W : X.Opens) ≤ (𝟙 X) ⁻¹ᵁ (V : X.Opens) := by simpa using h
  have h1 := Scheme.IdealSheafData.comap_ideal_affine I (𝟙 X) V W e
  have h2 := Scheme.IdealSheafData.comap_ideal_affine J (𝟙 X) V W e
  rw [Scheme.IdealSheafData.comap_id] at h1 h2
  rw [h1, h2, hIJ]

private theorem ideal_basic_open_eq_map {X : Scheme.{u}} (U : X.affineOpens)
    (g : Γ(X, U.1)) (h_arg_6331 : Ideal Γ(X, U.1)) (s : Γ(X, U.1))
    (hs : (X.presheaf.map (homOfLE (X.basicOpen_le g)).op).hom s ∈
        Ideal.map (X.presheaf.map (homOfLE (X.basicOpen_le g)).op).hom h_arg_6331) :
    ∃ n : ℕ, g ^ n * s ∈ h_arg_6331 := by
  let h_loc_14530 : Algebra Γ(X, U.1) Γ(X, X.basicOpen g) :=
    (X.presheaf.map (homOfLE (X.basicOpen_le g)).op).hom.toAlgebra
  have hloc : IsLocalization.Away g Γ(X, X.basicOpen g) := U.2.isLocalization_basicOpen g
  have hmem : algebraMap Γ(X, U.1) Γ(X, X.basicOpen g) s ∈
      Ideal.map (algebraMap Γ(X, U.1) Γ(X, X.basicOpen g)) h_arg_6331 := hs
  obtain ⟨⟨⟨y, hy⟩, mm⟩, h_loc_5482⟩ :=
    (IsLocalization.mem_map_algebraMap_iff (M := Submonoid.powers g)
      (S := Γ(X, X.basicOpen g))).mp hmem
  have h_loc_10694 : algebraMap Γ(X, U.1) Γ(X, X.basicOpen g) (s * (mm : Γ(X, U.1)))
      = algebraMap Γ(X, U.1) Γ(X, X.basicOpen g) y := by
    rw [map_mul]
    exact h_loc_5482
  obtain ⟨cc, hcc⟩ :=
    (IsLocalization.eq_iff_exists (Submonoid.powers g) Γ(X, X.basicOpen g)).mp h_loc_10694
  obtain ⟨n₁, hn₁⟩ := (Submonoid.mem_powers_iff (cc : Γ(X, U.1)) g).mp cc.2
  obtain ⟨n₂, hn₂⟩ := (Submonoid.mem_powers_iff (mm : Γ(X, U.1)) g).mp mm.2
  refine ⟨n₁ + n₂, ?_⟩
  have hrw : g ^ (n₁ + n₂) * s = (cc : Γ(X, U.1)) * (s * (mm : Γ(X, U.1))) := by
    rw [pow_add, hn₁, hn₂]; ring
  rw [hrw, hcc]
  exact Ideal.mul_mem_left _ _ hy

private theorem ideal_le_of_local_eq {X : Scheme.{u}} (I J : X.IdealSheafData)
    (h : ∀ x : ↥X, ∃ V : X.affineOpens, x ∈ (V : X.Opens) ∧ I.ideal V = J.ideal V)
    (U : X.affineOpens) : I.ideal U ≤ J.ideal U := by
  intro s hs
  have hlo_136 : Ideal.span {g : Γ(X, U.1) | ∃ n : ℕ, g ^ n * s ∈ J.ideal U} = ⊤ := by
    refine span_eq_top_of_basic_open_cover_1 U.2 _ ?_
    intro x hx
    obtain ⟨V, hxV, hIJ⟩ := h x
    obtain ⟨g, hgV, hxg⟩ := U.2.exists_basicOpen_le (⟨x, hxV⟩ : ↥(V : X.Opens)) hx
    have h_loc_3164 : I.ideal (X.affineBasicOpen g) = J.ideal (X.affineBasicOpen g) :=
      ideal_eq_of_affine_restriction I J V (X.affineBasicOpen g) hgV hIJ
    have hres : (X.presheaf.map (homOfLE (X.basicOpen_le g)).op).hom s ∈
        Ideal.map (X.presheaf.map (homOfLE (X.basicOpen_le g)).op).hom (J.ideal U) := by
      rw [J.map_ideal_basicOpen U g, ← h_loc_3164, ← I.map_ideal_basicOpen U g]
      exact Ideal.mem_map_of_mem _ hs
    obtain ⟨n, hn⟩ := ideal_basic_open_eq_map U g (J.ideal U) s hres
    exact ⟨g, ⟨n, hn⟩, hxg⟩
  obtain ⟨K, hK⟩ : ∃ K : Ideal Γ(X, U.1), ∀ a : Γ(X, U.1), a ∈ K ↔ a * s ∈ J.ideal U := by
    refine ⟨Submodule.comap (LinearMap.toSpanSingleton Γ(X, U.1) Γ(X, U.1) s) (J.ideal U),
      fun a => ?_⟩
    simp [Submodule.mem_comap, LinearMap.toSpanSingleton_apply, smul_eq_mul]
  have hsub : Ideal.span {g : Γ(X, U.1) | ∃ n : ℕ, g ^ n * s ∈ J.ideal U} ≤ K.radical := by
    refine Ideal.span_le.mpr ?_
    rintro g ⟨n, hn⟩
    exact Ideal.mem_radical_iff.mpr ⟨n, (hK _).mpr hn⟩
  have htop : K.radical = ⊤ := by
    rw [eq_top_iff, ← hlo_136]
    exact hsub
  have h1 : (1 : Γ(X, U.1)) ∈ K.radical := by
    rw [htop]
    exact Submodule.mem_top
  obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp h1
  have bounded_field_representation_one : (1 : Γ(X, U.1)) ∈ K := by simpa using hn
  simpa using (hK 1).mp bounded_field_representation_one

private theorem ideal_sheaf_ext_of_local_eq {X : Scheme.{u}} (I J : X.IdealSheafData)
    (h : ∀ x : ↥X, ∃ V : X.affineOpens, x ∈ (V : X.Opens) ∧ I.ideal V = J.ideal V) : I = J := by
  have h1 : ∀ U : X.affineOpens, I.ideal U ≤ J.ideal U := fun U =>
    ideal_le_of_local_eq I J h U
  have h2 : ∀ U : X.affineOpens, J.ideal U ≤ I.ideal U := by
    refine fun U => ideal_le_of_local_eq J I (fun x => ?_) U
    obtain ⟨V, hV, hIJ⟩ := h x
    exact ⟨V, hV, hIJ.symm⟩
  exact le_antisymm h1 h2

private theorem base_sections_comp_spec (k L : Type u) [Field k] [Field L]
    {Y : Scheme.{u}} (q : Y ⟶ Spec (CommRingCat.of L))
    (φ : CommRingCat.of k ⟶ CommRingCat.of L) (W : Y.Opens) :
    base_to_sections_map_1 k (q ≫ Spec.map φ) W = (base_to_sections_map_1 L q W).comp φ.hom := by
  have h1 : (q ≫ Spec.map φ).appLE ⊤ W (open_le_preimage_top k (q ≫ Spec.map φ) W)
      = ((Spec.map φ).appTop ≫ q.appTop) ≫
          Y.presheaf.map (homOfLE (open_le_preimage_top L q W)).op := rfl
  have h2 : (Spec.map φ).appTop ≫ q.appLE ⊤ W (open_le_preimage_top L q W)
      = ((Spec.map φ).appTop ≫ q.appTop) ≫
          Y.presheaf.map (homOfLE (open_le_preimage_top L q W)).op :=
    (Category.assoc _ _ _).symm
  have happ : (q ≫ Spec.map φ).appLE ⊤ W (open_le_preimage_top k (q ≫ Spec.map φ) W)
      = (Spec.map φ).appTop ≫ q.appLE ⊤ W (open_le_preimage_top L q W) := h1.trans h2.symm
  have key : (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫
        (q ≫ Spec.map φ).appLE ⊤ W (open_le_preimage_top k (q ≫ Spec.map φ) W)
      = φ ≫ ((Scheme.ΓSpecIso (CommRingCat.of L)).inv ≫
          q.appLE ⊤ W (open_le_preimage_top L q W)) := by
    rw [happ, ← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality φ, Category.assoc]
  ext a
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom key) a

private theorem smooth_base_change_condition {k L : Type u} [Field k] [Field L]
    {X Y : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.Smooth p]
    {q : Y ⟶ Spec (CommRingCat.of L)} [AlgebraicGeometry.Smooth q] {f : Y ⟶ X}
    {φ : CommRingCat.of k ⟶ CommRingCat.of L} (hsq : IsPullback q f (Spec.map φ) p)
    (I : X.IdealSheafData) (y : ↥Y) :
    ∃ V : Y.affineOpens, y ∈ (V : Y.Opens) ∧
      (relative_differential_ideal L q (I.comap f)).ideal V
        = ((relative_differential_ideal k p I).comap f).ideal V := by
  obtain ⟨U, m, hxU, hU, ⟨c⟩⟩ := exists_affine_etale_chart p (f.base y)
  obtain ⟨V, hVU, c', h_loc_11180, hyV, h_loc_18213⟩ :=
    exists_compatible_etale_chart hsq c y hxU
  refine ⟨⟨V, h_loc_11180⟩, hyV, ?_⟩
  have h_mem_1416 : DecidableEq (ULift.{u} (Fin m)) := Classical.decEq _
  let h_loc_14872 : Algebra k L := φ.hom.toAlgebra
  let h_loc_12112 : Algebra k Γ(X, U) := sections_algebra k p U
  let h_loc_17414 : Algebra (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U) := c.algebra
  let h_loc_11929 : Algebra L Γ(Y, V) := sections_algebra L q V
  let h_loc_23958 : Algebra (MvPolynomial (ULift.{u} (Fin m)) L) Γ(Y, V) := c'.algebra
  let h_loc_7149 : Algebra k Γ(Y, V) := ((base_to_sections_map_1 L q V).comp φ.hom).toAlgebra
  have is_term_binary_apply : IsScalarTower k (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U) := c.etale_chart_is_scalar_tower
  have span_pow_le_derivation_filtration : IsScalarTower L (MvPolynomial (ULift.{u} (Fin m)) L) Γ(Y, V) := c'.etale_chart_is_scalar_tower
  have h_loc_6857 : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U) :=
    c.formally_etale_of_affine_chart hU
  have h_loc_21111 : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin m)) L) Γ(Y, V) :=
    c'.formally_etale_of_affine_chart h_loc_11180
  have h_loc_24745 : IsScalarTower k L Γ(Y, V) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have h_loc_10027 : ∀ a : k, (f.appLE U V hVU).hom (algebraMap k Γ(X, U) a)
      = algebraMap k Γ(Y, V) a := by
    intro a
    show (f.appLE U V hVU).hom (base_to_sections_map_1 k p U a)
      = base_to_sections_map_1 L q V (φ.hom a)
    rw [map_base_section k p f U V hVU a, ← hsq.w,
      base_sections_comp_spec k L q φ V]
    rfl
  let ψ : Γ(X, U) →ₐ[k] Γ(Y, V) := AlgHom.mk (f.appLE U V hVU).hom h_loc_10027
  have hψ : ∀ i : ULift.{u} (Fin m),
      ψ (PolynomialGeometry.exists_geometric_bound_of_generators k (ULift.{u} (Fin m)) Γ(X, U) i)
        = PolynomialGeometry.exists_geometric_bound_of_generators L (ULift.{u} (Fin m)) Γ(Y, V) i := by
    rintro ⟨j⟩
    have h1 : PolynomialGeometry.exists_geometric_bound_of_generators k (ULift.{u} (Fin m)) Γ(X, U) (ULift.up j) = c.exists_geometric_bound_of_generators j :=
      c.etale_coordinate_ulift j
    have h2 : PolynomialGeometry.exists_geometric_bound_of_generators L (ULift.{u} (Fin m)) Γ(Y, V) (ULift.up j) = c'.exists_geometric_bound_of_generators j :=
      c'.etale_coordinate_ulift j
    rw [h1, h2]
    show (f.appLE U V hVU).hom (c.exists_geometric_bound_of_generators j) = c'.exists_geometric_bound_of_generators j
    exact (h_loc_18213 j).symm
  have key := PolynomialGeometry_1.formally_etale_polynomial_extension k L (ULift.{u} (Fin m)) Γ(X, U) Γ(Y, V) ψ hψ
      (I.ideal ⟨U, hU⟩)
  have h_loc_19220 : (I.comap f).ideal ⟨V, h_loc_11180⟩
      = Ideal.map (f.appLE U V hVU).hom (I.ideal ⟨U, hU⟩) :=
    Scheme.IdealSheafData.comap_ideal_affine I f ⟨U, hU⟩ ⟨V, h_loc_11180⟩ hVU
  have h_loc_10477 : ((relative_differential_ideal k p I).comap f).ideal ⟨V, h_loc_11180⟩
      = Ideal.map (f.appLE U V hVU).hom ((relative_differential_ideal k p I).ideal ⟨U, hU⟩) :=
    Scheme.IdealSheafData.comap_ideal_affine (relative_differential_ideal k p I) f ⟨U, hU⟩
      ⟨V, h_loc_11180⟩ hVU
  rw [differential_ideal_sections, h_loc_19220, h_loc_10477, differential_ideal_sections]
  exact key.symm

theorem relative_differential_ideal_base_change {k L : Type u} [Field k] [Field L]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (φ : CommRingCat.of k ⟶ CommRingCat.of L) (I : X.IdealSheafData) :
    relative_differential_ideal L (pullback.snd p (Spec.map φ))
        (I.comap (pullback.fst p (Spec.map φ))) =
      (relative_differential_ideal k p I).comap (pullback.fst p (Spec.map φ)) :=
  ideal_sheaf_ext_of_local_eq _ _ fun y =>
    smooth_base_change_condition (is_pullback_field_extension p φ) I y

theorem iterate_ideal_field_extension {k L : Type u} [Field k] [Field L]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (φ : CommRingCat.of k ⟶ CommRingCat.of L) (r : ℕ) (I : X.IdealSheafData) :
    iterate_ideal_sheaf_1 L (pullback.snd p (Spec.map φ)) r
        (I.comap (pullback.fst p (Spec.map φ))) =
      (iterate_ideal_sheaf_1 k p r I).comap (pullback.fst p (Spec.map φ)) := by
  induction r with
  | zero => rfl
  | succ n ih =>
      rw [iterate_differential_ideal_succ, iterate_differential_ideal_succ, ih,
        relative_differential_ideal_base_change p φ (iterate_ideal_sheaf_1 k p n I)]

theorem ideal_transform_field_extension {k L : Type u} [Field k] [Field L]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (φ : CommRingCat.of k ⟶ CommRingCat.of L) (m : ℕ) (I : X.IdealSheafData) :
    ideal_sheaf_transform L (pullback.snd p (Spec.map φ))
        (I.comap (pullback.fst p (Spec.map φ))) m =
      (ideal_sheaf_transform k p I m).comap (pullback.fst p (Spec.map φ)) := by
  rw [ideal_transform_eq_iterate, ideal_transform_eq_iterate, iterate_ideal_field_extension]

theorem ideal_sheaf_field_extension {k L : Type u} [Field k] [Field L] [CharZero k]
    [CharZero L] {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] (φ : CommRingCat.of k ⟶ CommRingCat.of L)
    (I : X.IdealSheafData) (m : ℕ) :
    order_at_least_locus (I.comap (pullback.fst p (Spec.map φ))) m =
      (pullback.fst p (Spec.map φ)).base ⁻¹' order_at_least_locus I m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [order_at_least_zero, order_at_least_zero, Set.preimage_univ]
  · rw [← support_iterate_eq_order_locus L (pullback.snd p (Spec.map φ))
        (I.comap (pullback.fst p (Spec.map φ))) hm,
      ← support_iterate_eq_order_locus k p I hm,
      iterate_ideal_field_extension p φ (m - 1) I]
    ext y
    simp

theorem ideal_order_field_extension {k L : Type u} [Field k] [Field L] [CharZero k]
    [CharZero L] {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] (φ : CommRingCat.of k ⟶ CommRingCat.of L)
    (I : X.IdealSheafData) (y : ↥(pullback p (Spec.map φ))) :
    ideal_order_at (I.comap (pullback.fst p (Spec.map φ))) y =
      ideal_order_at I ((pullback.fst p (Spec.map φ)).base y) := by
  refine ENat.eq_of_forall_natCast_le_iff ?_
  intro n
  have h := ideal_sheaf_field_extension p φ I n
  have hy := Set.ext_iff.mp h y
  simpa [mem_order_at_least_locus, Set.mem_preimage] using hy

end SchemeGeometry_7
