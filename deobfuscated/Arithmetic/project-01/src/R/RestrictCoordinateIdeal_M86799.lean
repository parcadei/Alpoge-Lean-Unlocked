import Mathlib
import R.SchemeResolutionProperty_M25534
import R.ExistsGeometricBoundOfGenerators_M86160
import R.AppTopCompApply_M67315
import R.ExistsAlgebraicallyClosedLift_M73645
import R.EtaleCoordinateChart_M97060
import R.MemSupportComapOfMemSupport_M17658
import R.GeometricFieldCondition_M75363
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace

namespace SchemeGeometry_7

variable {X : Scheme.{u}} {k : Type u} [Field k] {p : X ⟶ Spec (CommRingCat.of k)} {m : ℕ}

theorem smooth_of_open_cover {W Y : Scheme.{u}} (f : W ⟶ Y) {ι : Sort*} (U : ι → W.Opens)
    (hU : iSup U = ⊤) (h : ∀ i, Smooth ((U i).ι ≫ f)) : Smooth f := by
  have ite_102 : HasRingHomProperty (@Smooth.{u})
      (fun {R S : Type u} [CommRing R] [CommRing S] (g : R →+* S) => g.Smooth) := inferInstance
  have hloc : IsZariskiLocalAtSource (@Smooth.{u}) :=
    @HasRingHomProperty.instIsZariskiLocalAtSource _ _ ite_102
  have h_ne_50 : (⨆ i : PLift ι, U i.down) = ⊤ := by
    rw [← hU]
    exact le_antisymm (iSup_le fun i => le_iSup U i.down)
      (iSup_le fun i => le_iSup (fun j : PLift ι => U j.down) (PLift.up i))
  exact (IsZariskiLocalAtSource.iff_of_iSup_eq_top (fun i : PLift ι => U i.down) h_ne_50).mpr
    fun i => h i.down

theorem restrict_coordinate_ideal {U V : X.Opens} (hVU : V ≤ U) (c : EtaleCoordinateChart p U m)
    (Z : X.IdealSheafData) (S : Finset (Fin m)) (h : restrict_ideal_sheaf Z U = c.coordinate_stratum_ideal_1 S) :
    restrict_ideal_sheaf Z V = (c.exists_algebraically_closed_lift hVU).coordinate_stratum_ideal_1 S := by
  have h' : Z.comap U.ι = (coordinate_ideal_sheaf k m S).comap c.map := by
    rw [← restrict_ideal_sheaf_eq_comap_1, h, EtaleCoordinateChart.coordinate_ideal_eq_comap]
  rw [restrict_ideal_sheaf_eq_comap_1, EtaleCoordinateChart.coordinate_ideal_eq_comap, EtaleCoordinateChart.restrict_scalars_map_matrix,
    Scheme.IdealSheafData.comap_comp, ← h', ← Scheme.IdealSheafData.comap_comp,
    Scheme.homOfLE_ι]

theorem restrict_eq_top_of_le {Y : Scheme.{u}} (Z : Y.IdealSheafData) {U V : Y.Opens}
    (hVU : V ≤ U) (h : restrict_ideal_sheaf Z U = ⊤) : restrict_ideal_sheaf Z V = ⊤ := by
  rw [restrict_ideal_eq_comap_of_le Z hVU, h, Scheme.IdealSheafData.comap_top]

theorem smooth_coordinate_center (Z : X.IdealSheafData) {U : X.Opens}
    (hU : IsAffineOpen U) (c : EtaleCoordinateChart p U m) (S : Finset (Fin m))
    (h : restrict_ideal_sheaf Z U = c.coordinate_stratum_ideal_1 S) :
    Smooth ((Z.subschemeι ⁻¹ᵁ U).ι ≫ (Z.subschemeι ≫ p)) := by
  have eval2_smul_of_is_homogeneous : Smooth (structure_morphism k (m - S.card)) := geometric_field_condition ..
  have het : Etale (c.restrict_etale_chart hU Z S h).map :=
    (c.restrict_etale_chart hU Z S h).scheme_compatibility_2
  have h_le_6341 : Smooth (c.restrict_etale_chart hU Z S h).map := inferInstance
  have hc : (c.restrict_etale_chart hU Z S h).map ≫ structure_morphism k (m - S.card)
      = (Z.subschemeι ⁻¹ᵁ U).ι ≫ (Z.subschemeι ≫ p) :=
    (c.restrict_etale_chart hU Z S h).scheme_relation
  rw [← hc]
  infer_instance

theorem smooth_of_local_coordinate_strata (Z : X.IdealSheafData)
    (h : ∀ x : X, x ∈ Z.support →
      ∃ (U : X.Opens) (_ : x ∈ U) (n : ℕ) (c : EtaleCoordinateChart p U n) (S : Finset (Fin n)),
        restrict_ideal_sheaf Z U = c.coordinate_stratum_ideal_1 S) :
    Smooth (Z.subschemeι ≫ p) := by
  classical
  have ite_102 : HasRingHomProperty (@Smooth.{u})
      (fun {R S : Type u} [CommRing R] [CommRing S] (g : R →+* S) => g.Smooth) := inferInstance
  have hloc : IsZariskiLocalAtSource (@Smooth.{u}) :=
    @HasRingHomProperty.instIsZariskiLocalAtSource _ _ ite_102
  have key : ∀ y : ↥Z.subscheme, ∃ W : (Z.subscheme).Opens,
      y ∈ W ∧ Smooth (W.ι ≫ (Z.subschemeι ≫ p)) := by
    intro y
    have hy : Z.subschemeι.base y ∈ Z.support := by
      have hmem : Z.subschemeι.base y ∈ Set.range Z.subschemeι.base := Set.mem_range_self y
      simpa using hmem
    obtain ⟨U, hxU, n, c, S, hS⟩ := h _ hy
    obtain ⟨V, hV, hxV, hVU⟩ :=
      TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens hxU
    have hV' : IsAffineOpen V := hV
    refine ⟨Z.subschemeι ⁻¹ᵁ V, hxV, ?_⟩
    exact smooth_coordinate_center Z hV' (c.exists_algebraically_closed_lift hVU) S
      (restrict_coordinate_ideal hVU c Z S hS)
  choose W h_loc_1835 h_arg_9819 using key
  have hsup : (⨆ y, W y) = ⊤ := by
    rw [eq_top_iff]
    intro y _
    exact Opens.mem_iSup.mpr ⟨y, h_loc_1835 y⟩
  exact (IsZariskiLocalAtSource.iff_of_iSup_eq_top W hsup).mpr h_arg_9819

theorem smooth_of_boundary_resolution (Z : X.IdealSheafData) (E : List X.IdealSheafData)
    (h : boundary_resolution_condition p Z E) : Smooth (Z.subschemeι ≫ p) := by
  unfold boundary_resolution_condition at h
  refine smooth_of_local_coordinate_strata Z ?_
  intro x hx
  obtain ⟨U, hxU, n, c, a, S, -, -, -, hS⟩ := h x hx
  exact ⟨U, hxU, n, c, S, hS⟩

private theorem algebra_map_mem_non_zero_divisors {R A : Type u} [CommRing R]
    [CommRing A] [Algebra R A] [Module.Flat R A] {r : R} (hr : r ∈ nonZeroDivisors R) :
    algebraMap R A r ∈ nonZeroDivisors A := by
  have hreg : IsSMulRegular A r := Module.Flat.isSMulRegular_of_nonZeroDivisors hr
  have key : ∀ x : A, algebraMap R A r * x = 0 → x = 0 := by
    intro x hx
    have eval2_smul_of_is_homogeneous : r • x = r • (0 : A) := by
      rw [smul_zero, Algebra.smul_def]
      exact hx
    exact hreg eval2_smul_of_is_homogeneous
  rw [mem_nonZeroDivisors_iff]
  exact ⟨key, fun x hx => key x (by rw [mul_comm]; exact hx)⟩

theorem coordinate_mem_non_zero_divisors {U : X.Opens} (hU : IsAffineOpen U) (c : EtaleCoordinateChart p U m)
    (j : Fin m) : c.exists_geometric_bound_of_generators j ∈ nonZeroDivisors ↑(X.presheaf.obj (op U)) := by
  let _ : Algebra (MvPolynomial (ULift.{u} (Fin m)) k) ↑(X.presheaf.obj (op U)) := c.algebra
  have : Algebra.Etale (MvPolynomial (ULift.{u} (Fin m)) k) ↑(X.presheaf.obj (op U)) :=
    c.chart_algebra_etale hU
  have : Module.Flat (MvPolynomial (ULift.{u} (Fin m)) k) ↑(X.presheaf.obj (op U)) :=
    inferInstance
  have halg : (algebraMap (MvPolynomial (ULift.{u} (Fin m)) k) ↑(X.presheaf.obj (op U)))
      = c.blowup_chart_map := c.chart_algebra_map_eq
  have h_mem_2113 : (MvPolynomial.X (ULift.up.{u} j) : MvPolynomial (ULift.{u} (Fin m)) k) ≠ 0 :=
    MvPolynomial.X_ne_zero _
  have h_loc_24574 : (MvPolynomial.X (ULift.up.{u} j) : MvPolynomial (ULift.{u} (Fin m)) k)
      ∈ nonZeroDivisors (MvPolynomial (ULift.{u} (Fin m)) k) :=
    mem_nonZeroDivisors_of_ne_zero h_mem_2113
  have key : (algebraMap (MvPolynomial (ULift.{u} (Fin m)) k) ↑(X.presheaf.obj (op U)))
      (MvPolynomial.X (ULift.up.{u} j)) ∈ nonZeroDivisors ↑(X.presheaf.obj (op U)) :=
    algebra_map_mem_non_zero_divisors h_loc_24574
  rw [halg] at key
  rwa [c.chart_eval_variable j] at key

private theorem mem_variable_span_of_mul {σ : Type u} {k : Type u} [Field k]
    {j s : σ} (hjs : j ≠ s) (r : MvPolynomial σ k)
    (hr : MvPolynomial.X s * r ∈ Ideal.span {(MvPolynomial.X j : MvPolynomial σ k)}) :
    r ∈ Ideal.span {(MvPolynomial.X j : MvPolynomial σ k)} := by
  classical
  obtain ⟨ψ, h_loc_5758, h_arg_1307, h_loc_10195⟩ : ∃ ψ : MvPolynomial σ k →+* MvPolynomial σ k,
      (∀ a : k, ψ (MvPolynomial.C a) = MvPolynomial.C a) ∧
        ψ (MvPolynomial.X j) = 0 ∧
        ∀ i : σ, i ≠ j → ψ (MvPolynomial.X i) = MvPolynomial.X i := by
    refine ⟨MvPolynomial.eval₂Hom (MvPolynomial.C : k →+* MvPolynomial σ k)
        (fun i : σ => if i = j then (0 : MvPolynomial σ k) else MvPolynomial.X i), ?_, ?_, ?_⟩
    · intro a
      simp
    · simp
    · intro i hi
      simp [hi]
  have h_loc_2776 : (MvPolynomial.X j : MvPolynomial σ k)
      ∈ Ideal.span {(MvPolynomial.X j : MvPolynomial σ k)} := Ideal.mem_span_singleton_self _
  have key : (Ideal.Quotient.mk (Ideal.span {(MvPolynomial.X j : MvPolynomial σ k)})).comp ψ
      = Ideal.Quotient.mk (Ideal.span {(MvPolynomial.X j : MvPolynomial σ k)}) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      rw [RingHom.comp_apply, h_loc_5758]
    · intro i
      rw [RingHom.comp_apply]
      by_cases h : i = j
      · subst h
        rw [h_arg_1307, map_zero]
        exact (Ideal.Quotient.eq_zero_iff_mem.mpr h_loc_2776).symm
      · rw [h_loc_10195 i h]
  obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.mp hr
  have h0 : ψ (MvPolynomial.X s * r) = 0 := by
    rw [ht, map_mul, h_arg_1307, zero_mul]
  rw [map_mul, h_loc_10195 s (Ne.symm hjs)] at h0
  have hXs : (MvPolynomial.X s : MvPolynomial σ k) ≠ 0 := MvPolynomial.X_ne_zero _
  have h_loc_4689 : ψ r = 0 := by
    rcases mul_eq_zero.mp h0 with h | h
    · exact absurd h hXs
    · exact h
  have h3 := DFunLike.congr_fun key r
  rw [RingHom.comp_apply, h_loc_4689, map_zero] at h3
  exact Ideal.Quotient.eq_zero_iff_mem.mp h3.symm

private theorem var_regular_mod_other {σ : Type u} {k : Type u} [Field k]
    {j s : σ} (hjs : j ≠ s)
    (a b : MvPolynomial σ k ⧸ Ideal.span {(MvPolynomial.X j : MvPolynomial σ k)})
    (h : (Ideal.Quotient.mk (Ideal.span {(MvPolynomial.X j : MvPolynomial σ k)}))
            (MvPolynomial.X s) * a
        = (Ideal.Quotient.mk (Ideal.span {(MvPolynomial.X j : MvPolynomial σ k)}))
            (MvPolynomial.X s) * b) : a = b := by
  obtain ⟨a', rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨b', rfl⟩ := Ideal.Quotient.mk_surjective b
  rw [← map_mul, ← map_mul, Ideal.Quotient.eq, ← mul_sub] at h
  exact Ideal.Quotient.eq.mpr (mem_variable_span_of_mul hjs (a' - b') h)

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
  have hreg : IsSMulRegular (P ⧸ I) ((Ideal.Quotient.mk I) w) := by
    intro a b h
    exact hw a b (by simpa only [smul_eq_mul] using h)
  have h_loc_11740 : IsSMulRegular (A ⧸ Ideal.map f I) ((Ideal.Quotient.mk I) w) := hreg.of_flat
  have hy : (Ideal.Quotient.mk I) w • (Ideal.Quotient.mk (Ideal.map f I)) x
      = (Ideal.Quotient.mk I) w • (0 : A ⧸ Ideal.map f I) := by
    rw [smul_zero]
    show (Ideal.quotientMap (Ideal.map f I) f Ideal.le_comap_map) ((Ideal.Quotient.mk I) w) *
        (Ideal.Quotient.mk (Ideal.map f I)) x = 0
    rw [Ideal.quotientMap_mk, ← map_mul]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hx
  exact Ideal.Quotient.eq_zero_iff_mem.mp (h_loc_11740 hy)

theorem mem_coordinate_span {U : X.Opens} (hU : IsAffineOpen U) (c : EtaleCoordinateChart p U m)
    {j s : Fin m} (hjs : j ≠ s) (x : ↑(X.presheaf.obj (op U)))
    (hx : c.exists_geometric_bound_of_generators s * x ∈ Ideal.span {c.exists_geometric_bound_of_generators j}) : x ∈ Ideal.span {c.exists_geometric_bound_of_generators j} := by
  classical
  have h_loc_21740 : Ideal.map c.blowup_chart_map
      (Ideal.span {(MvPolynomial.X (ULift.up j) : MvPolynomial (ULift.{u} (Fin m)) k)})
      = Ideal.span {c.exists_geometric_bound_of_generators j} := by
    rw [Ideal.map_span, Set.image_singleton, c.chart_eval_variable]
  have h_loc_21321 : (ULift.up j : ULift.{u} (Fin m)) ≠ ULift.up s := by
    intro h
    exact hjs (congrArg ULift.down h)
  have hu : ∀ a b : MvPolynomial (ULift.{u} (Fin m)) k ⧸
        Ideal.span {(MvPolynomial.X (ULift.up j) : MvPolynomial (ULift.{u} (Fin m)) k)},
      (Ideal.Quotient.mk
          (Ideal.span {(MvPolynomial.X (ULift.up j) : MvPolynomial (ULift.{u} (Fin m)) k)}))
          (MvPolynomial.X (ULift.up s)) * a
        = (Ideal.Quotient.mk
          (Ideal.span {(MvPolynomial.X (ULift.up j) : MvPolynomial (ULift.{u} (Fin m)) k)}))
          (MvPolynomial.X (ULift.up s)) * b → a = b :=
    fun a b h => var_regular_mod_other h_loc_21321 a b h
  have hx' : c.blowup_chart_map (MvPolynomial.X (ULift.up s)) * x
      ∈ Ideal.map c.blowup_chart_map
          (Ideal.span {(MvPolynomial.X (ULift.up j) : MvPolynomial (ULift.{u} (Fin m)) k)}) := by
    rw [h_loc_21740, c.chart_eval_variable]
    exact hx
  have hfin := mem_map_of_mul_mem_map (c.blowup_chart_map_etale hU)
      (Ideal.span {(MvPolynomial.X (ULift.up j) : MvPolynomial (ULift.{u} (Fin m)) k)})
      (MvPolynomial.X (ULift.up s)) hu x hx'
  rw [h_loc_21740] at hfin
  exact hfin

private theorem var_pow_dvd_of_dvd_mul {σ : Type u} {k : Type u} [Field k]
    {j s : σ} (hjs : j ≠ s) :
    ∀ (n : ℕ) (r : MvPolynomial σ k),
      (MvPolynomial.X j : MvPolynomial σ k) ^ n ∣ MvPolynomial.X s * r →
        (MvPolynomial.X j : MvPolynomial σ k) ^ n ∣ r := by
  intro n
  induction n with
  | zero =>
    intro r _
    rw [pow_zero]
    exact one_dvd r
  | succ n ih =>
    intro r hr
    have h_mem_2113 : (MvPolynomial.X j : MvPolynomial σ k) ≠ 0 := MvPolynomial.X_ne_zero _
    have h1 : (MvPolynomial.X j : MvPolynomial σ k) ∣ MvPolynomial.X s * r :=
      dvd_trans (dvd_pow_self _ (Nat.succ_ne_zero n)) hr
    have h2 : (MvPolynomial.X j : MvPolynomial σ k) ∣ r :=
      Ideal.mem_span_singleton.mp
        (mem_variable_span_of_mul hjs r (Ideal.mem_span_singleton.mpr h1))
    obtain ⟨r', rfl⟩ := h2
    have h3 : (MvPolynomial.X j : MvPolynomial σ k) * MvPolynomial.X j ^ n ∣
        MvPolynomial.X j * (MvPolynomial.X s * r') := by
      have e1 : (MvPolynomial.X j : MvPolynomial σ k) * (MvPolynomial.X s * r')
          = MvPolynomial.X s * (MvPolynomial.X j * r') := by ring
      have e2 : (MvPolynomial.X j : MvPolynomial σ k) * MvPolynomial.X j ^ n
          = MvPolynomial.X j ^ (n + 1) := by ring
      rw [e1, e2]
      exact hr
    have h4 : (MvPolynomial.X j : MvPolynomial σ k) ^ n ∣ MvPolynomial.X s * r' :=
      (mul_dvd_mul_iff_left h_mem_2113).mp h3
    have h5 := ih r' h4
    have spe_100 : (MvPolynomial.X j : MvPolynomial σ k) ^ (n + 1)
        = MvPolynomial.X j * MvPolynomial.X j ^ n := by ring
    rw [spe_100]
    exact mul_dvd_mul_left _ h5

private theorem var_regular_mod_pow {σ : Type u} {k : Type u} [Field k]
    {j s : σ} (hjs : j ≠ s) (n : ℕ)
    (a b : MvPolynomial σ k ⧸ Ideal.span {(MvPolynomial.X j : MvPolynomial σ k) ^ n})
    (h : (Ideal.Quotient.mk (Ideal.span {(MvPolynomial.X j : MvPolynomial σ k) ^ n}))
            (MvPolynomial.X s) * a
        = (Ideal.Quotient.mk (Ideal.span {(MvPolynomial.X j : MvPolynomial σ k) ^ n}))
            (MvPolynomial.X s) * b) : a = b := by
  obtain ⟨a', rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨b', rfl⟩ := Ideal.Quotient.mk_surjective b
  rw [← map_mul, ← map_mul, Ideal.Quotient.eq, ← mul_sub] at h
  exact Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr
    (var_pow_dvd_of_dvd_mul hjs n (a' - b') (Ideal.mem_span_singleton.mp h)))

theorem coordinate_pow_cancel {U : X.Opens} (hU : IsAffineOpen U) (c : EtaleCoordinateChart p U m)
    {j s : Fin m} (hjs : j ≠ s) (n : ℕ) (x : ↑(X.presheaf.obj (op U)))
    (hx : c.exists_geometric_bound_of_generators s * x ∈ Ideal.span {c.exists_geometric_bound_of_generators j ^ n}) :
    x ∈ Ideal.span {c.exists_geometric_bound_of_generators j ^ n} := by
  classical
  have h_loc_21740 : Ideal.map c.blowup_chart_map
      (Ideal.span {(MvPolynomial.X (ULift.up j) : MvPolynomial (ULift.{u} (Fin m)) k) ^ n})
      = Ideal.span {c.exists_geometric_bound_of_generators j ^ n} := by
    rw [Ideal.map_span, Set.image_singleton, map_pow, c.chart_eval_variable]
  have h_loc_21321 : (ULift.up j : ULift.{u} (Fin m)) ≠ ULift.up s := by
    intro h
    exact hjs (congrArg ULift.down h)
  have hu : ∀ a b : MvPolynomial (ULift.{u} (Fin m)) k ⧸
        Ideal.span {(MvPolynomial.X (ULift.up j) : MvPolynomial (ULift.{u} (Fin m)) k) ^ n},
      (Ideal.Quotient.mk
          (Ideal.span {(MvPolynomial.X (ULift.up j) : MvPolynomial (ULift.{u} (Fin m)) k) ^ n}))
          (MvPolynomial.X (ULift.up s)) * a
        = (Ideal.Quotient.mk
          (Ideal.span {(MvPolynomial.X (ULift.up j) : MvPolynomial (ULift.{u} (Fin m)) k) ^ n}))
          (MvPolynomial.X (ULift.up s)) * b → a = b :=
    fun a b h => var_regular_mod_pow h_loc_21321 n a b h
  have hx' : c.blowup_chart_map (MvPolynomial.X (ULift.up s)) * x
      ∈ Ideal.map c.blowup_chart_map
          (Ideal.span
            {(MvPolynomial.X (ULift.up j) : MvPolynomial (ULift.{u} (Fin m)) k) ^ n}) := by
    rw [h_loc_21740, c.chart_eval_variable]
    exact hx
  have hfin := mem_map_of_mul_mem_map (c.blowup_chart_map_etale hU)
      (Ideal.span {(MvPolynomial.X (ULift.up j) : MvPolynomial (ULift.{u} (Fin m)) k) ^ n})
      (MvPolynomial.X (ULift.up s)) hu x hx'
  rw [h_loc_21740] at hfin
  exact hfin

theorem coordinate_not_mem_span_other {U : X.Opens} (hU : IsAffineOpen U) (c : EtaleCoordinateChart p U m)
    {j s : Fin m} (hjs : j ≠ s) (eva_108 : Ideal.span {c.exists_geometric_bound_of_generators j} ≠ ⊤) :
    c.exists_geometric_bound_of_generators s ∉ Ideal.span {c.exists_geometric_bound_of_generators j} := by
  intro hmem
  have hmul : c.exists_geometric_bound_of_generators s * 1 ∈ Ideal.span {c.exists_geometric_bound_of_generators j} := by
    rw [mul_one]
    exact hmem
  have h1 : (1 : ↑(X.presheaf.obj (op U))) ∈ Ideal.span {c.exists_geometric_bound_of_generators j} :=
    mem_coordinate_span hU c hjs 1 hmul
  exact eva_108 ((Ideal.eq_top_iff_one _).mpr h1)

theorem coordinate_germs_generate_maximal_ideal {U : X.Opens} (hU : IsAffineOpen U)
    (c : EtaleCoordinateChart p U m) {t s : Fin m} (polynomial_criterion_of_level_bounds : t ≠ s) (y : X) (hy : y ∈ U)
    (h : Ideal.span {(X.presheaf.germ U y hy).hom (c.exists_geometric_bound_of_generators t)}
        = IsLocalRing.maximalIdeal (X.presheaf.stalk y)) :
    IsUnit ((X.presheaf.germ U y hy).hom (c.exists_geometric_bound_of_generators s)) := by
  obtain ⟨z, rfl⟩ : ∃ z : ↥U, (z : X) = y := ⟨⟨y, hy⟩, rfl⟩
  by_contra h_loc_6260
  have hlocal := hU.isLocalization_stalk z
  have halg : (algebraMap ↑(X.presheaf.obj (op U)) ↑(X.presheaf.stalk (z : X)))
      = (X.presheaf.germ U (z : X) hy).hom := rfl
  have hmem : (X.presheaf.germ U (z : X) hy).hom (c.exists_geometric_bound_of_generators s)
      ∈ Ideal.span {(X.presheaf.germ U (z : X) hy).hom (c.exists_geometric_bound_of_generators t)} := by
    rw [h, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    exact h_loc_6260
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp hmem
  obtain ⟨⟨b, u⟩, hbu⟩ := IsLocalization.surj
      (M := (hU.primeIdealOf z).asIdeal.primeCompl) a
  have key : (X.presheaf.germ U (z : X) hy).hom
        (c.exists_geometric_bound_of_generators s * (u : ↑(X.presheaf.obj (op U))))
      = (X.presheaf.germ U (z : X) hy).hom (b * c.exists_geometric_bound_of_generators t) := by
    rw [map_mul, map_mul, ← ha, ← halg, ← hbu]
    ring
  have h_loc_6772 : (algebraMap ↑(X.presheaf.obj (op U)) ↑(X.presheaf.stalk (z : X)))
        (c.exists_geometric_bound_of_generators s * (u : ↑(X.presheaf.obj (op U))))
      = (algebraMap ↑(X.presheaf.obj (op U)) ↑(X.presheaf.stalk (z : X))) (b * c.exists_geometric_bound_of_generators t) := by
    rw [halg]
    exact key
  obtain ⟨v, wed_100⟩ := IsLocalization.exists_of_eq
      (M := (hU.primeIdealOf z).asIdeal.primeCompl) h_loc_6772
  have h_mem_378 : c.exists_geometric_bound_of_generators s * ((v : ↑(X.presheaf.obj (op U))) * (u : ↑(X.presheaf.obj (op U))))
      ∈ Ideal.span {c.exists_geometric_bound_of_generators t} := by
    have heq : c.exists_geometric_bound_of_generators s * ((v : ↑(X.presheaf.obj (op U))) * (u : ↑(X.presheaf.obj (op U))))
        = ((v : ↑(X.presheaf.obj (op U))) * b) * c.exists_geometric_bound_of_generators t := by
      calc c.exists_geometric_bound_of_generators s * ((v : ↑(X.presheaf.obj (op U))) * (u : ↑(X.presheaf.obj (op U))))
          = (v : ↑(X.presheaf.obj (op U))) * (c.exists_geometric_bound_of_generators s * (u : ↑(X.presheaf.obj (op U)))) := by
            ring
        _ = (v : ↑(X.presheaf.obj (op U))) * (b * c.exists_geometric_bound_of_generators t) := wed_100
        _ = ((v : ↑(X.presheaf.obj (op U))) * b) * c.exists_geometric_bound_of_generators t := by ring
    rw [heq]
    exact Ideal.mem_span_singleton'.mpr ⟨_, rfl⟩
  have hfin := mem_coordinate_span hU c polynomial_criterion_of_level_bounds
      ((v : ↑(X.presheaf.obj (op U))) * (u : ↑(X.presheaf.obj (op U)))) h_mem_378
  obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.mp hfin
  have hunit : IsUnit ((X.presheaf.germ U (z : X) hy).hom
      ((v : ↑(X.presheaf.obj (op U))) * (u : ↑(X.presheaf.obj (op U))))) := by
    rw [map_mul]
    refine IsUnit.mul ?_ ?_
    · rw [← halg]
      exact IsLocalization.map_units _ v
    · rw [← halg]
      exact IsLocalization.map_units _ u
  have h_loc_13071 : (X.presheaf.germ U (z : X) hy).hom
      ((v : ↑(X.presheaf.obj (op U))) * (u : ↑(X.presheaf.obj (op U))))
      ∈ IsLocalRing.maximalIdeal ↑(X.presheaf.stalk (z : X)) := by
    rw [← h, ← hw, map_mul]
    exact Ideal.mem_span_singleton'.mpr ⟨_, rfl⟩
  exact (IsLocalRing.maximalIdeal.isMaximal ↑(X.presheaf.stalk (z : X))).ne_top
    (Ideal.eq_top_of_isUnit_mem _ h_loc_13071 hunit)

theorem coordinate_non_zero_divisor_mod_other {U : X.Opens} (hU : IsAffineOpen U)
    (c : EtaleCoordinateChart p U m) {j s : Fin m} (hjs : j ≠ s) :
    (Ideal.Quotient.mk (Ideal.span {c.exists_geometric_bound_of_generators j})) (c.exists_geometric_bound_of_generators s) ∈
      nonZeroDivisors (↑(X.presheaf.obj (op U)) ⧸ Ideal.span {c.exists_geometric_bound_of_generators j}) := by
  have key : ∀ x : (↑(X.presheaf.obj (op U)) ⧸ Ideal.span {c.exists_geometric_bound_of_generators j}),
      (Ideal.Quotient.mk (Ideal.span {c.exists_geometric_bound_of_generators j})) (c.exists_geometric_bound_of_generators s) * x = 0 → x = 0 := by
    intro x hx
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    have hx' : c.exists_geometric_bound_of_generators s * y ∈ Ideal.span {c.exists_geometric_bound_of_generators j} := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul]
      exact hx
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (mem_coordinate_span hU c hjs y hx')
  rw [mem_nonZeroDivisors_iff]
  exact ⟨key, fun x hx => key x (by rw [mul_comm]; exact hx)⟩

private theorem open_app_le_top_eq_inv {Y : Scheme.{u}} (V : Y.Opens)
    (hle : (⊤ : V.toScheme.Opens) ≤ V.ι ⁻¹ᵁ V) :
    V.ι.appLE V ⊤ hle = V.topIso.inv := by
  simp
  rfl

private theorem open_app_le_top_bijective {Y : Scheme.{u}} (V : Y.Opens)
    (hle : (⊤ : V.toScheme.Opens) ≤ V.ι ⁻¹ᵁ V) :
    Function.Bijective (CommRingCat.Hom.hom (V.ι.appLE V ⊤ hle)) := by
  rw [open_app_le_top_eq_inv V hle]
  exact V.topIso.commRingCatIsoToRingEquiv.symm.bijective

private theorem ideal_eq_top_of_restrict_eq_top {Y : Scheme.{u}} (D : Y.IdealSheafData)
    {V : Y.Opens} (hV : IsAffineOpen V) (htop : restrict_ideal_sheaf D V = ⊤) :
    D.ideal ⟨V, hV⟩ = ⊤ := by
  have : IsAffine V.toScheme := hV
  have hle : (⊤ : V.toScheme.Opens) ≤ V.ι ⁻¹ᵁ V := V.ι_preimage_self.ge
  have key := Scheme.IdealSheafData.comap_ideal_affine D V.ι ⟨V, hV⟩
      ⟨⊤, isAffineOpen_top V.toScheme⟩ hle
  rw [← restrict_ideal_sheaf_eq_comap_1, htop] at key
  have h0 : ((⊤ : V.toScheme.IdealSheafData).ideal ⟨⊤, isAffineOpen_top V.toScheme⟩) = ⊤ := by
    simp
  rw [h0] at key
  have grading_compatibility_of_conjugation : Ideal.map (CommRingCat.Hom.hom (V.ι.appLE V ⊤ hle)) (D.ideal ⟨V, hV⟩) = ⊤ :=
    key.symm
  have hcomap : Ideal.comap (CommRingCat.Hom.hom (V.ι.appLE V ⊤ hle))
      (Ideal.map (CommRingCat.Hom.hom (V.ι.appLE V ⊤ hle)) (D.ideal ⟨V, hV⟩))
      = D.ideal ⟨V, hV⟩ := by
    apply Ideal.comap_map_of_bijective
    exact open_app_le_top_bijective V hle
  rw [← hcomap, grading_compatibility_of_conjugation, Ideal.comap_top]

theorem ideal_condition_of_local_coordinate (D : X.IdealSheafData)
    (h : ∀ x : X, ∃ (U : X.Opens) (_ : x ∈ U) (n : ℕ) (c : EtaleCoordinateChart p U n),
      restrict_ideal_sheaf D U = ⊤ ∨ ∃ j : Fin n, restrict_ideal_sheaf D U = c.coordinate_stratum_ideal_1 {j}) :
    ideal_sheaf_condition_3 D := by
  intro x
  obtain ⟨U, hxU, n, c, hc⟩ := h x
  obtain ⟨V, hV, hxV, hVU⟩ := AlgebraicGeometry.exists_isAffineOpen_mem_and_subset hxU
  obtain ⟨f, hf, h_loc_2246⟩ :
      ∃ f : ↑(X.presheaf.obj (op V)), f ∈ nonZeroDivisors ↑(X.presheaf.obj (op V)) ∧
        D.ideal ⟨V, hV⟩ = Ideal.span {f} := by
    rcases hc with htop | ⟨j, hj⟩
    · refine ⟨1, one_mem _, ?_⟩
      rw [ideal_eq_top_of_restrict_eq_top D hV (restrict_eq_top_of_le D hVU htop),
        Ideal.span_singleton_one]
    · refine ⟨(c.exists_algebraically_closed_lift hVU).exists_geometric_bound_of_generators j, coordinate_mem_non_zero_divisors hV (c.exists_algebraically_closed_lift hVU) j, ?_⟩
      rw [(c.exists_algebraically_closed_lift hVU).ideal_eq_span_coordinates hV D {j}
        (restrict_coordinate_ideal hVU c D {j} hj), Finset.coe_singleton,
        Set.image_singleton]
  exact ⟨⟨V, hV⟩, f, hxV, hf, h_loc_2246⟩

private theorem not_mem_support_of_restrict_eq_top {Y : Scheme.{u}}
    (I : Y.IdealSheafData) {U : Y.Opens} (h : restrict_ideal_sheaf I U = ⊤) {x : Y} (hxU : x ∈ U) :
    x ∉ I.support := by
  intro hx
  have h1 : (⟨x, hxU⟩ : ↥U) ∈ (I.comap U.ι).support := by
    rw [AlgebraicGeometry.Scheme.IdealSheafData.support_comap]
    exact hx
  rw [← restrict_ideal_sheaf_eq_comap_1, h, AlgebraicGeometry.Scheme.IdealSheafData.support_top] at h1
  have h2 : (⟨x, hxU⟩ : ↥U) ∈ ((⊥ : TopologicalSpace.Closeds ↥U) : Set ↥U) := h1
  simp at h2

theorem field_condition_of_coordinate_stratum (D : X.IdealSheafData)
    (h : ∀ x : X, ∃ (U : X.Opens) (_ : x ∈ U) (n : ℕ) (c : EtaleCoordinateChart p U n),
      restrict_ideal_sheaf D U = ⊤ ∨ ∃ j : Fin n, restrict_ideal_sheaf D U = c.coordinate_stratum_ideal_1 {j}) :
    ideal_sheaf_over_field_condition p D := by
  rw [smooth_condition_iff]
  refine ⟨ideal_condition_of_local_coordinate D h, smooth_of_local_coordinate_strata D ?_⟩
  intro x hx
  obtain ⟨U, hxU, n, c, hc⟩ := h x
  rcases hc with hc | ⟨j, hj⟩
  · exact absurd hx (not_mem_support_of_restrict_eq_top D hc hxU)
  · exact ⟨U, hxU, n, c, {j}, hj⟩

end SchemeGeometry_7
