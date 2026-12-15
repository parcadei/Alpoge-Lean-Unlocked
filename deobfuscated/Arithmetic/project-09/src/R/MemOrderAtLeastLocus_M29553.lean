import Mathlib
import R.LeIdealOrderIff_M13793
import R.ExistsAffineOpenMem_M62299

namespace SchemeGeometry_7

open AlgebraicGeometry TopologicalSpace

universe u

variable {X : Scheme.{u}}

noncomputable def ideal_sheaf_stalk (I : X.IdealSheafData) (x : X) : Ideal (X.presheaf.stalk x) :=
  ⨆ U : {U : X.affineOpens // x ∈ U.1.1},
    Ideal.map (X.presheaf.germ U.1.1 x U.2).hom (I.ideal U.1)

private theorem germ_ideal_eq {X : Scheme.{u}} (I : X.IdealSheafData) (x : X)
    (W W' : X.affineOpens) (h : W = W') (hW : x ∈ W.1) (hW' : x ∈ W'.1) :
    Ideal.map (X.presheaf.germ W.1 x hW).hom (I.ideal W)
      = Ideal.map (X.presheaf.germ W'.1 x hW').hom (I.ideal W') := by
  subst h
  rfl

open CategoryTheory in
private theorem map_germ_ideal_eq_1 {X : Scheme.{u}} (I : X.IdealSheafData) (x : X)
    (U : X.affineOpens) (f : Γ(X, U.1)) (hxU : x ∈ U.1)
    (hxf : x ∈ (X.affineBasicOpen f).1) :
    Ideal.map (X.presheaf.germ U.1 x hxU).hom (I.ideal U)
      = Ideal.map (X.presheaf.germ (X.affineBasicOpen f).1 x hxf).hom
          (I.ideal (X.affineBasicOpen f)) := by
  have hxf' : x ∈ X.basicOpen f := hxf
  have h_loc_18476 : (X.presheaf.germ (X.basicOpen f) x hxf').hom.comp
      (X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom
      = (X.presheaf.germ U.1 x hxU).hom := by
    rw [← CommRingCat.hom_comp, X.presheaf.germ_res]
  have h1 : Ideal.map (X.presheaf.germ (X.basicOpen f) x hxf').hom
      (Ideal.map (X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom (I.ideal U))
      = Ideal.map (X.presheaf.germ U.1 x hxU).hom (I.ideal U) := by
    rw [Ideal.map_map, h_loc_18476]
  rw [← h1]
  exact congrArg (fun J : Ideal Γ(X, X.basicOpen f) =>
    Ideal.map (X.presheaf.germ (X.basicOpen f) x hxf').hom J) (I.map_ideal_basicOpen U f)

private theorem map_germ_ideal_eq {X : Scheme.{u}} (I : X.IdealSheafData) (x : X)
    (V U : X.affineOpens) (hxV : x ∈ V.1) (hxU : x ∈ U.1) :
    Ideal.map (X.presheaf.germ V.1 x hxV).hom (I.ideal V)
      = Ideal.map (X.presheaf.germ U.1 x hxU).hom (I.ideal U) := by
  obtain ⟨f, g, hfg, hxf⟩ :=
    AlgebraicGeometry.exists_basicOpen_le_affine_inter V.2 U.2 x ⟨hxV, hxU⟩
  have hxg : x ∈ X.basicOpen g := by rw [← hfg]; exact hxf
  have hW : X.affineBasicOpen f = X.affineBasicOpen g := Subtype.ext hfg
  rw [map_germ_ideal_eq_1 I x V f hxV hxf,
    map_germ_ideal_eq_1 I x U g hxU hxg]
  exact germ_ideal_eq I x (X.affineBasicOpen f) (X.affineBasicOpen g) hW hxf hxg

theorem stalk_ideal_eq_map_germ (I : X.IdealSheafData) (x : X) (U : X.affineOpens)
    (hx : x ∈ U.1) :
    ideal_sheaf_stalk I x = Ideal.map (X.presheaf.germ U.1 x hx).hom (I.ideal U) := by
  have h : ideal_sheaf_stalk I x = ⨆ V : {V : X.affineOpens // x ∈ V.1.1},
      Ideal.map (X.presheaf.germ V.1.1 x V.2).hom (I.ideal V.1) := rfl
  rw [h]
  refine le_antisymm (iSup_le ?_) ?_
  · rintro ⟨V, hxV⟩
    exact le_of_eq (map_germ_ideal_eq I x V U hxV hx)
  · exact le_iSup (fun V : {V : X.affineOpens // x ∈ V.1.1} =>
      Ideal.map (X.presheaf.germ V.1.1 x V.2).hom (I.ideal V.1)) ⟨U, hx⟩

theorem germ_mem_ideal_stalk (I : X.IdealSheafData) (x : X) (U : X.affineOpens) (hx : x ∈ U.1)
    {s : Γ(X, U.1)} (hs : s ∈ I.ideal U) :
    (X.presheaf.germ U.1 x hx).hom s ∈ ideal_sheaf_stalk I x := by
  have h : Ideal.map (X.presheaf.germ U.1 x hx).hom (I.ideal U) ≤ ideal_sheaf_stalk I x :=
    le_iSup (fun V : {V : X.affineOpens // x ∈ V.1.1} =>
      Ideal.map (X.presheaf.germ V.1.1 x V.2).hom (I.ideal V.1)) ⟨U, hx⟩
  exact SetLike.le_def.mp h (Ideal.mem_map_of_mem _ hs)

theorem ideal_sheaf_stalk_top (x : X) : ideal_sheaf_stalk (⊤ : X.IdealSheafData) x = ⊤ := by
  obtain ⟨U, hxU⟩ := X.exists_affine_open_mem x
  have h1 : (1 : Γ(X, U.1)) ∈ (⊤ : X.IdealSheafData).ideal U := by simp
  have h3 : Ideal.map (X.presheaf.germ U.1 x hxU).hom ((⊤ : X.IdealSheafData).ideal U) ≤
      ideal_sheaf_stalk (⊤ : X.IdealSheafData) x :=
    le_iSup (fun V : {V : X.affineOpens // x ∈ V.1.1} =>
      Ideal.map (X.presheaf.germ V.1.1 x V.2).hom ((⊤ : X.IdealSheafData).ideal V.1)) ⟨U, hxU⟩
  have h2 := Ideal.mem_map_of_mem (X.presheaf.germ U.1 x hxU).hom h1
  rw [map_one] at h2
  exact (Ideal.eq_top_iff_one _).mpr (SetLike.le_def.mp h3 h2)

theorem ideal_sheaf_stalk_bot (x : X) : ideal_sheaf_stalk (⊥ : X.IdealSheafData) x = ⊥ := by
  have h : ∀ U : X.affineOpens, (⊥ : X.IdealSheafData).ideal U = ⊥ := fun U => by simp
  simp only [ideal_sheaf_stalk, h, Ideal.map_bot, iSup_bot]

theorem ideal_sheaf_stalk_mono {I J : X.IdealSheafData} (h : I ≤ J) (x : X) :
    ideal_sheaf_stalk I x ≤ ideal_sheaf_stalk J x := by
  show (⨆ U : {U : X.affineOpens // x ∈ U.1.1},
        Ideal.map (X.presheaf.germ U.1.1 x U.2).hom (I.ideal U.1)) ≤
      ⨆ U : {U : X.affineOpens // x ∈ U.1.1},
        Ideal.map (X.presheaf.germ U.1.1 x U.2).hom (J.ideal U.1)
  exact iSup_mono fun U => Ideal.map_mono (h U.1)

private theorem map_germ_le_stalk {X : Scheme.{u}} (I : X.IdealSheafData) (x : X)
    (U : {U : X.affineOpens // x ∈ U.1.1}) :
    Ideal.map (X.presheaf.germ U.1.1 x U.2).hom (I.ideal U.1) ≤ ideal_sheaf_stalk I x :=
  le_iSup (fun V : {V : X.affineOpens // x ∈ V.1.1} =>
    Ideal.map (X.presheaf.germ V.1.1 x V.2).hom (I.ideal V.1)) U

private theorem stalk_sup_le {X : Scheme.{u}} (I J : X.IdealSheafData) (x : X) :
    ideal_sheaf_stalk (I ⊔ J) x ≤ ideal_sheaf_stalk I x ⊔ ideal_sheaf_stalk J x := by
  show (⨆ U : {U : X.affineOpens // x ∈ U.1.1},
      Ideal.map (X.presheaf.germ U.1.1 x U.2).hom ((I ⊔ J).ideal U.1)) ≤
      ideal_sheaf_stalk I x ⊔ ideal_sheaf_stalk J x
  refine iSup_le fun U => ?_
  have h1 : (I ⊔ J).ideal U.1 = I.ideal U.1 ⊔ J.ideal U.1 := rfl
  rw [h1, Ideal.map_sup]
  exact sup_le (le_sup_of_le_left (map_germ_le_stalk I x U))
    (le_sup_of_le_right (map_germ_le_stalk J x U))

theorem ideal_stalk_sup (I J : X.IdealSheafData) (x : X) :
    ideal_sheaf_stalk (I ⊔ J) x = ideal_sheaf_stalk I x ⊔ ideal_sheaf_stalk J x :=
  le_antisymm (stalk_sup_le I J x)
    (sup_le (ideal_sheaf_stalk_mono le_sup_left x) (ideal_sheaf_stalk_mono le_sup_right x))

theorem ideal_sheaf_stalk_mul (I J : X.IdealSheafData) (x : X) :
    ideal_sheaf_stalk (I * J) x = ideal_sheaf_stalk I x * ideal_sheaf_stalk J x := by
  obtain ⟨U, hxU⟩ := X.exists_affine_open_mem x
  have hmul : (I * J).ideal U = I.ideal U * J.ideal U :=
    congrFun (Scheme.IdealSheafData.ideal_mul ..) U
  rw [stalk_ideal_eq_map_germ (I * J) x U hxU, stalk_ideal_eq_map_germ I x U hxU,
    stalk_ideal_eq_map_germ J x U hxU, hmul, Ideal.map_mul]

private theorem ideal_sheaf_one_eq_top {X : Scheme.{u}} :
    (1 : X.IdealSheafData) = ⊤ := rfl

theorem ideal_stalk_pow (I : X.IdealSheafData) (n : ℕ) (x : X) :
    ideal_sheaf_stalk (I ^ n) x = ideal_sheaf_stalk I x ^ n := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero, ideal_sheaf_one_eq_top, ideal_sheaf_stalk_top, Ideal.one_eq_top]
  | succ n ih =>
    rw [pow_succ, pow_succ, ideal_sheaf_stalk_mul, ih]

private theorem germ_mem_maximal_ideal_iff {X : Scheme.{u}} (x : X) (U : X.Opens) (hxU : x ∈ U)
    (f : Γ(X, U)) :
    (X.presheaf.germ U x hxU).hom f ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk x) ↔
      x ∉ X.basicOpen f := by
  have h := AlgebraicGeometry.Scheme.mem_basicOpen X f x hxU
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  constructor
  · intro hn hx
    exact hn (h.mp hx)
  · intro hn hu
    exact hn (h.mpr hu)

private theorem germ_mem_maximal_ideal {X : Scheme.{u}}
    (I : X.IdealSheafData) (x : X) (U : X.affineOpens) (hxU : x ∈ U.1) :
    x ∈ I.support ↔ ∀ f ∈ I.ideal U,
      (X.presheaf.germ U.1 x hxU).hom f ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk x) := by
  rw [AlgebraicGeometry.Scheme.IdealSheafData.mem_support_iff_of_mem (I := I) (U := U) hxU,
    AlgebraicGeometry.Scheme.mem_zeroLocus_iff]
  constructor
  · intro h f hf
    exact (germ_mem_maximal_ideal_iff x U.1 hxU f).mpr (h f hf)
  · intro h f hf
    exact (germ_mem_maximal_ideal_iff x U.1 hxU f).mp (h f hf)

theorem mem_support_iff_stalk_le_maximal_ideal (I : X.IdealSheafData) (x : X) :
    x ∈ I.support ↔ ideal_sheaf_stalk I x ≤ IsLocalRing.maximalIdeal (X.presheaf.stalk x) := by
  obtain ⟨U, h_mem_1962⟩ := X.exists_affine_open_mem x
  have hxU : x ∈ U.1 := h_mem_1962
  rw [stalk_ideal_eq_map_germ I x U hxU, Ideal.map_le_iff_le_comap,
    germ_mem_maximal_ideal I x U hxU]
  constructor
  · intro h f hf
    exact h f hf
  · intro h f hf
    exact h hf

theorem mem_support_iff_stalk_ne_top (I : X.IdealSheafData) (x : X) :
    x ∈ I.support ↔ ideal_sheaf_stalk I x ≠ ⊤ := by
  rw [mem_support_iff_stalk_le_maximal_ideal]
  refine ⟨fun h htop => ?_, fun h => IsLocalRing.le_maximalIdeal h⟩
  rw [htop, top_le_iff] at h
  exact (IsLocalRing.maximalIdeal.isMaximal _).ne_top h

noncomputable def ideal_order_at (I : X.IdealSheafData) (x : X) : ℕ∞ :=
  ideal_order_1 (ideal_sheaf_stalk I x)

theorem ideal_order_equals_stalk_order (I : X.IdealSheafData) (x : X) :
    ideal_order_at I x = ideal_order_1 (ideal_sheaf_stalk I x) := rfl

theorem stalk_le_maximal_ideal_pow (I : X.IdealSheafData) (x : X) (n : ℕ) :
    (n : ℕ∞) ≤ ideal_order_at I x ↔
      ideal_sheaf_stalk I x ≤ IsLocalRing.maximalIdeal (X.presheaf.stalk x) ^ n :=
  le_ideal_order_iff (ideal_sheaf_stalk I x) n

theorem ideal_order_top_1 (x : X) : ideal_order_at (⊤ : X.IdealSheafData) x = 0 := by
  rw [ideal_order_equals_stalk_order, ideal_sheaf_stalk_top, ideal_order_top]

theorem order_bot_eq_top (x : X) : ideal_order_at (⊥ : X.IdealSheafData) x = ⊤ := by
  rw [ideal_order_equals_stalk_order, ideal_sheaf_stalk_bot, ideal_order_bot]

theorem ideal_order_antitone_2 {I J : X.IdealSheafData} (h : I ≤ J) (x : X) :
    ideal_order_at J x ≤ ideal_order_at I x :=
  ideal_order_antitone (ideal_sheaf_stalk_mono h x)

theorem order_sup_eq_min_1 (I J : X.IdealSheafData) (x : X) :
    ideal_order_at (I ⊔ J) x = min (ideal_order_at I x) (ideal_order_at J x) := by
  rw [ideal_order_equals_stalk_order, ideal_stalk_sup, ideal_order_sup]
  rfl

theorem order_add_le_order_mul (I J : X.IdealSheafData) (x : X) :
    ideal_order_at I x + ideal_order_at J x ≤ ideal_order_at (I * J) x := by
  rw [ideal_order_equals_stalk_order (I * J), ideal_sheaf_stalk_mul]
  exact add_orders_le_order_mul (ideal_sheaf_stalk I x) (ideal_sheaf_stalk J x)

theorem mul_order_le_order_pow (I : X.IdealSheafData) (c : ℕ) (x : X) :
    (c : ℕ∞) * ideal_order_at I x ≤ ideal_order_at (I ^ c) x := by
  rw [ideal_order_equals_stalk_order (I ^ c), ideal_stalk_pow]
  exact mul_order_le_order_pow_1 (ideal_sheaf_stalk I x) c

theorem one_le_ideal_order_iff_mem_support (I : X.IdealSheafData) (x : X) :
    1 ≤ ideal_order_at I x ↔ x ∈ I.support := by
  rw [ideal_order_equals_stalk_order, one_le_order_iff_le_maximal, mem_support_iff_stalk_le_maximal_ideal]

theorem ideal_order_zero_iff_not_mem_support (I : X.IdealSheafData) (x : X) :
    ideal_order_at I x = 0 ↔ x ∉ I.support := by
  rw [ideal_order_equals_stalk_order, ideal_order_zero_iff,
    mem_support_iff_stalk_le_maximal_ideal]

theorem order_ne_top_of_stalk_ne_bot [IsLocallyNoetherian X] (I : X.IdealSheafData)
    (x : X) (h : ideal_sheaf_stalk I x ≠ ⊥) : ideal_order_at I x ≠ ⊤ := by
  obtain ⟨U, hxU⟩ := X.exists_affine_open_mem x
  have h_loc_4638 : x ∈ U.1 := hxU
  have h_loc_7548 : IsNoetherianRing Γ(X, U.1) := IsLocallyNoetherian.component_noetherian U
  let germ_algebra_1 : Algebra Γ(X, U.1) (X.presheaf.stalk x) :=
    (X.presheaf.germ U.1 x h_loc_4638).hom.toAlgebra
  have hloc : IsLocalization (U.2.primeIdealOf ⟨x, h_loc_4638⟩).asIdeal.primeCompl
      (X.presheaf.stalk x) := U.2.isLocalization_stalk ⟨x, h_loc_4638⟩
  have : IsNoetherianRing (X.presheaf.stalk x) :=
    IsLocalization.isNoetherianRing (U.2.primeIdealOf ⟨x, h_loc_4638⟩).asIdeal.primeCompl _ h_loc_7548
  rw [ideal_order_equals_stalk_order]
  exact ideal_order_ne_top_of_ne_bot h

theorem order_eq_top_iff_stalk_bot [IsLocallyNoetherian X] (I : X.IdealSheafData) (x : X) :
    ideal_order_at I x = ⊤ ↔ ideal_sheaf_stalk I x = ⊥ := by
  constructor
  · intro h
    by_contra eva_108
    exact order_ne_top_of_stalk_ne_bot I x eva_108 h
  · intro h
    rw [ideal_order_equals_stalk_order, h, ideal_order_bot]

theorem order_eq_of_stalk_eq {I J : X.IdealSheafData} {x : X}
    (h : ideal_sheaf_stalk I x = ideal_sheaf_stalk J x) : ideal_order_at I x = ideal_order_at J x := by
  rw [ideal_order_equals_stalk_order, ideal_order_equals_stalk_order, h]

theorem order_one_stalk_condition (I : X.IdealSheafData) (x : X) :
    ideal_order_at I x = 1 ↔
      ideal_sheaf_stalk I x ≤ IsLocalRing.maximalIdeal (X.presheaf.stalk x) ∧
        ¬ ideal_sheaf_stalk I x ≤ IsLocalRing.maximalIdeal (X.presheaf.stalk x) ^ 2 := by
  constructor
  · intro h
    constructor
    · have ha : ((1 : ℕ) : ℕ∞) ≤ ideal_order_at I x := by rw [h]; simp
      simpa using (stalk_le_maximal_ideal_pow I x 1).mp ha
    · intro hle
      have h2 := (stalk_le_maximal_ideal_pow I x 2).mpr hle
      rw [h] at h2
      have h3 : (2 : ℕ) ≤ 1 := by exact_mod_cast h2
      omega
  · rintro ⟨ha, hb⟩
    have ha' : ((1 : ℕ) : ℕ∞) ≤ ideal_order_at I x := (stalk_le_maximal_ideal_pow I x 1).mpr (by simpa using ha)
    have hb' : ¬ ((2 : ℕ) : ℕ∞) ≤ ideal_order_at I x := fun hc => hb ((stalk_le_maximal_ideal_pow I x 2).mp hc)
    rcases eq_or_ne (ideal_order_at I x) ⊤ with htop | hfin
    · exact absurd (htop ▸ le_top) hb'
    · obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hfin
      rw [← hn] at ha' hb' ⊢
      have hn1 : 1 ≤ n := by exact_mod_cast ha'
      have hn2 : ¬ (2 ≤ n) := fun hc => hb' (by exact_mod_cast hc)
      have hn3 : n = 1 := by omega
      rw [hn3, Nat.cast_one]

private theorem maximal_ideal_not_le_sq {R : Type*} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] (h : IsLocalRing.maximalIdeal R ≠ ⊥) :
    ¬ IsLocalRing.maximalIdeal R ≤ IsLocalRing.maximalIdeal R ^ 2 := by
  intro hle
  refine h (Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (IsLocalRing.maximalIdeal R)
      (IsLocalRing.maximalIdeal R) (IsNoetherian.noetherian _) ?_ ?_)
  · rw [Ideal.smul_eq_mul, ← pow_two]
    exact hle
  · exact (IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top).ge

theorem order_eq_one_of_maximal [IsLocallyNoetherian X]
    (I : X.IdealSheafData) (x : X)
    (h : ideal_sheaf_stalk I x = IsLocalRing.maximalIdeal (X.presheaf.stalk x))
    (eva_108 : IsLocalRing.maximalIdeal (X.presheaf.stalk x) ≠ ⊥) :
    ideal_order_at I x = 1 := by
  obtain ⟨U, hxU⟩ := X.exists_affine_open_mem x
  have h_loc_4638 : x ∈ U.1 := hxU
  have h_loc_7548 : IsNoetherianRing Γ(X, U.1) := IsLocallyNoetherian.component_noetherian U
  let germ_algebra_1 : Algebra Γ(X, U.1) (X.presheaf.stalk x) :=
    (X.presheaf.germ U.1 x h_loc_4638).hom.toAlgebra
  have hloc : IsLocalization (U.2.primeIdealOf ⟨x, h_loc_4638⟩).asIdeal.primeCompl
      (X.presheaf.stalk x) := U.2.isLocalization_stalk ⟨x, h_loc_4638⟩
  have : IsNoetherianRing (X.presheaf.stalk x) :=
    IsLocalization.isNoetherianRing (U.2.primeIdealOf ⟨x, h_loc_4638⟩).asIdeal.primeCompl _ h_loc_7548
  rw [order_one_stalk_condition]
  refine ⟨h.le, ?_⟩
  rw [h]
  exact maximal_ideal_not_le_sq eva_108

private theorem mem_closed_of_vanishing_ideal_le {R : Type*} [CommRing R]
    (W : Set (PrimeSpectrum R)) (hW : IsClosed W) (q : PrimeSpectrum R)
    (h : PrimeSpectrum.vanishingIdeal W ≤ q.asIdeal) : q ∈ W := by
  have h0 : q ∈ PrimeSpectrum.zeroLocus
      ((PrimeSpectrum.vanishingIdeal W : Ideal R) : Set R) :=
    (PrimeSpectrum.mem_zeroLocus _ _).mpr (fun y hy => h hy)
  rwa [PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure, hW.closure_eq] at h0

private theorem minimal_prime_of_le {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [IsLocalRing S] (p : Ideal R) [p.IsPrime] [IsLocalization p.primeCompl S]
    (J : Ideal R) (blo_104 : J.IsRadical) (h_prime_5 : J ≤ p)
    (stable_subspace_of_commuting_span : ∀ q : Ideal R, q.IsPrime → J ≤ q → q ≤ p → q = p) :
    Ideal.map (algebraMap R S) J = IsLocalRing.maximalIdeal S := by
  have is_unit_of_matrix_base_change : Ideal.map (algebraMap R S) p = IsLocalRing.maximalIdeal S :=
    IsLocalization.AtPrime.map_eq_maximalIdeal ..
  have h_le_2155 : Ideal.comap (algebraMap R S) (IsLocalRing.maximalIdeal S) ≤ p := by
    intro r hr
    by_contra hrp
    rw [Ideal.mem_comap] at hr
    have h_loc_14881 : r ∈ p.primeCompl := hrp
    have hunit : IsUnit (algebraMap R S r) := IsLocalization.map_units S ⟨r, h_loc_14881⟩
    have h_loc_6260 := (IsLocalRing.mem_maximalIdeal _).mp hr
    rw [mem_nonunits_iff] at h_loc_6260
    exact h_loc_6260 hunit
  refine le_antisymm (le_trans (Ideal.map_mono h_prime_5) (le_of_eq is_unit_of_matrix_base_change)) ?_
  have hle : IsLocalRing.maximalIdeal S ≤ (Ideal.map (algebraMap R S) J).radical := by
    rw [Ideal.radical_eq_sInf]
    refine le_sInf ?_
    rintro P ⟨hle_118, hPprime⟩
    have : P.IsPrime := hPprime
    have h_loc_1119 : P ≤ IsLocalRing.maximalIdeal S := IsLocalRing.le_maximalIdeal hPprime.ne_top
    have h1 : Ideal.comap (algebraMap R S) P = p := by
      refine stable_subspace_of_commuting_span _ (Ideal.comap_isPrime (algebraMap R S) P) ?_ ?_
      · rw [← Ideal.map_le_iff_le_comap]
        exact hle_118
      · exact le_trans (Ideal.comap_mono h_loc_1119) h_le_2155
    have heq : IsLocalRing.maximalIdeal S = P := by
      rw [← is_unit_of_matrix_base_change, ← h1]
      exact IsLocalization.map_under p.primeCompl S P
    exact heq.le
  refine hle.trans ?_
  rw [← IsLocalization.map_radical p.primeCompl S J]
  exact Ideal.map_mono blo_104

theorem generic_vanishing_stalk_eq_maximal (Z : TopologicalSpace.Closeds X) (ξ : X)
    (T : Set X) (hT : Maximal (fun s : Set X => IsIrreducible s ∧ s ⊆ (Z : Set X)) T)
    (hξ : IsGenericPoint ξ T) :
    ideal_sheaf_stalk (Scheme.IdealSheafData.vanishingIdeal Z) ξ
      = IsLocalRing.maximalIdeal (X.presheaf.stalk ξ) := by
  obtain ⟨U, h_mem_1962⟩ := X.exists_affine_open_mem ξ
  have hxU : ξ ∈ U.1 := h_mem_1962
  have hU : IsAffineOpen U.1 := U.2
  have h_mem_1063 : IsClosed (Z : Set X) := Z.2
  have hcont : Continuous (⇑(hU.fromSpec)) := (hU.fromSpec).continuous
  have h_mem_1314 : ξ ∈ T := by
    rw [← hξ]
    exact subset_closure (Set.mem_singleton ξ)
  have h_mem_920 : ξ ∈ (Z : Set X) := hT.1.2 h_mem_1314
  have h_loc_8541 : IsClosed ((⇑hU.fromSpec ⁻¹' (Z : Set X)) : Set (PrimeSpectrum Γ(X, U.1))) :=
    h_mem_1063.preimage hcont
  have h_loc_2352 : (Scheme.IdealSheafData.vanishingIdeal Z).ideal U
      = PrimeSpectrum.vanishingIdeal (⇑hU.fromSpec ⁻¹' (Z : Set X)) := rfl
  have hfp : (⇑(hU.fromSpec)) (hU.primeIdealOf ⟨ξ, hxU⟩) = ξ :=
    hU.fromSpec_primeIdealOf ⟨ξ, hxU⟩
  have h_iff_27 : hU.primeIdealOf ⟨ξ, hxU⟩ ∈ (⇑(hU.fromSpec) ⁻¹' (Z : Set X)) := by
    show (⇑(hU.fromSpec)) (hU.primeIdealOf ⟨ξ, hxU⟩) ∈ (Z : Set X)
    rw [hfp]
    exact h_mem_920
  rw [stalk_ideal_eq_map_germ _ ξ U hxU, h_loc_2352]
  let germ_algebra_1 : Algebra Γ(X, U.1) (X.presheaf.stalk ξ) :=
    (X.presheaf.germ U.1 ξ hxU).hom.toAlgebra
  have hloc : IsLocalization (hU.primeIdealOf ⟨ξ, hxU⟩).asIdeal.primeCompl
      (X.presheaf.stalk ξ) := hU.isLocalization_stalk ⟨ξ, hxU⟩
  have halg : (X.presheaf.germ U.1 ξ hxU).hom
      = algebraMap Γ(X, U.1) (X.presheaf.stalk ξ) := rfl
  rw [halg]
  refine minimal_prime_of_le (hU.primeIdealOf ⟨ξ, hxU⟩).asIdeal _
    (PrimeSpectrum.isRadical_vanishingIdeal _) ?_ ?_
  · intro f hf
    exact (PrimeSpectrum.mem_vanishingIdeal _ _).mp hf _ h_iff_27
  · intro q hq h_le_8361 hqp
    have hQW : (⟨q, hq⟩ : PrimeSpectrum Γ(X, U.1)) ∈
        ((⇑hU.fromSpec ⁻¹' (Z : Set X)) : Set (PrimeSpectrum Γ(X, U.1))) :=
      mem_closed_of_vanishing_ideal_le _ h_loc_8541 ⟨q, hq⟩ h_le_8361
    have hQP : (⟨q, hq⟩ : PrimeSpectrum Γ(X, U.1)) ⤳ hU.primeIdealOf ⟨ξ, hxU⟩ := by
      rw [specializes_iff_mem_closure, PrimeSpectrum.closure_singleton,
        PrimeSpectrum.mem_zeroLocus]
      exact fun y hy => hqp hy
    have h_loc_3894 : (⇑(hU.fromSpec)) (⟨q, hq⟩ : PrimeSpectrum Γ(X, U.1)) ⤳ ξ := by
      have h_loc_23034 := hQP.map hcont
      rwa [hfp] at h_loc_23034
    have h_loc_568 : (⇑(hU.fromSpec)) (⟨q, hq⟩ : PrimeSpectrum Γ(X, U.1)) ∈ (Z : Set X) := hQW
    have hirr : IsIrreducible
        (closure {(⇑(hU.fromSpec)) (⟨q, hq⟩ : PrimeSpectrum Γ(X, U.1))}) :=
      isIrreducible_singleton.closure
    have h_loc_16375 : closure {(⇑(hU.fromSpec)) (⟨q, hq⟩ : PrimeSpectrum Γ(X, U.1))} ⊆ (Z : Set X) :=
      h_mem_1063.closure_subset_iff.mpr (Set.singleton_subset_iff.mpr h_loc_568)
    have h_mem_2282 : T ⊆ closure {(⇑(hU.fromSpec)) (⟨q, hq⟩ : PrimeSpectrum Γ(X, U.1))} := by
      rw [← hξ]
      exact closure_minimal
        (Set.singleton_subset_iff.mpr (specializes_iff_mem_closure.mp h_loc_3894)) isClosed_closure
    have hmax := hT.2 ⟨hirr, h_loc_16375⟩ h_mem_2282
    have h_loc_16434 : (⇑(hU.fromSpec)) (⟨q, hq⟩ : PrimeSpectrum Γ(X, U.1)) ∈ T :=
      hmax (subset_closure (Set.mem_singleton _))
    have h_loc_25149 : ξ ⤳ (⇑(hU.fromSpec)) (⟨q, hq⟩ : PrimeSpectrum Γ(X, U.1)) :=
      specializes_iff_mem_closure.mpr (by rw [hξ]; exact h_loc_16434)
    have hind : Topology.IsInducing (⇑(hU.fromSpec)) :=
      (hU.fromSpec).isOpenEmbedding.toIsEmbedding.toIsInducing
    have h3 : (⇑(hU.fromSpec)) (hU.primeIdealOf ⟨ξ, hxU⟩) ⤳
        (⇑(hU.fromSpec)) (⟨q, hq⟩ : PrimeSpectrum Γ(X, U.1)) := by
      rw [hfp]
      exact h_loc_25149
    have hPQ : hU.primeIdealOf ⟨ξ, hxU⟩ ⤳ (⟨q, hq⟩ : PrimeSpectrum Γ(X, U.1)) :=
      hind.specializes_iff.mp h3
    have hpq : (hU.primeIdealOf ⟨ξ, hxU⟩).asIdeal ≤ q := by
      have h2 := specializes_iff_mem_closure.mp hPQ
      rw [PrimeSpectrum.closure_singleton, PrimeSpectrum.mem_zeroLocus] at h2
      exact fun y hy => h2 hy
    exact le_antisymm hqp hpq

theorem smooth_irreducible_locus [IsLocallyNoetherian X] (Z : TopologicalSpace.Closeds X)
    (ξ : X) (T : Set X) (hT : Maximal (fun s : Set X => IsIrreducible s ∧ s ⊆ (Z : Set X)) T)
    (hξ : IsGenericPoint ξ T)
    (eva_108 : IsLocalRing.maximalIdeal (X.presheaf.stalk ξ) ≠ ⊥) :
    ideal_order_at (Scheme.IdealSheafData.vanishingIdeal Z) ξ = 1 :=
  order_eq_one_of_maximal _ ξ
    (generic_vanishing_stalk_eq_maximal Z ξ T hT hξ) eva_108

private theorem maximal_ideal_ne_bot_of_not_field {R : Type*} [CommRing R] [IsLocalRing R]
    (h : ¬ IsField R) : IsLocalRing.maximalIdeal R ≠ ⊥ :=
  fun hb => h (IsLocalRing.isField_iff_maximalIdeal_eq.mpr hb)

theorem order_at_generic_point [IsLocallyNoetherian X]
    (Z : TopologicalSpace.Closeds X) (ξ : X) (T : Set X)
    (hT : Maximal (fun s : Set X => IsIrreducible s ∧ s ⊆ (Z : Set X)) T)
    (hξ : IsGenericPoint ξ T)
    (h_loc_7392 : ¬ IsField (X.presheaf.stalk ξ)) :
    ideal_order_at (Scheme.IdealSheafData.vanishingIdeal Z) ξ = 1 :=
  smooth_irreducible_locus Z ξ T hT hξ (maximal_ideal_ne_bot_of_not_field h_loc_7392)

private theorem map_maximal_ideal_of_section {R S : Type*} [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] (f : R →+* S) (g : S →+* R)
    (hgf : ∀ x, g (f x) = x) (hfg : ∀ x, f (g x) = x) :
    Ideal.map f (IsLocalRing.maximalIdeal R) = IsLocalRing.maximalIdeal S := by
  refine le_antisymm ?_ ?_
  · rw [Ideal.map_le_iff_le_comap]
    intro x hx
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hx
    rw [Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    apply hx
    have h2 := hu.map g
    rwa [hgf] at h2
  · intro z hz
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hz
    have h_ne_zero_105 : g z ∈ IsLocalRing.maximalIdeal R := by
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      intro hu
      apply hz
      have h2 := hu.map f
      rwa [hfg] at h2
    have h3 : f (g z) ∈ Ideal.map f (IsLocalRing.maximalIdeal R) := Ideal.mem_map_of_mem _ h_ne_zero_105
    rwa [hfg] at h3

private theorem order_map_of_section {R S : Type*} [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] (f : R →+* S) (g : S →+* R)
    (hgf : ∀ x, g (f x) = x) (hfg : ∀ x, f (g x) = x) (J : Ideal R) :
    ideal_order_1 (Ideal.map f J) = ideal_order_1 J := by
  have hf := map_maximal_ideal_of_section f g hgf hfg
  have hg := map_maximal_ideal_of_section g f hfg hgf
  have h1 : ideal_order_1 J ≤ ideal_order_1 (Ideal.map f J) :=
    ideal_order_le_map f hf.le J
  have hcomp : g.comp f = RingHom.id R := RingHom.ext hgf
  have h2 : Ideal.map g (Ideal.map f J) = J := by
    rw [Ideal.map_map, hcomp, Ideal.map_id]
  have h3 : ideal_order_1 (Ideal.map f J) ≤ ideal_order_1 (Ideal.map g (Ideal.map f J)) :=
    ideal_order_le_map g hg.le (Ideal.map f J)
  rw [h2] at h3
  exact le_antisymm h3 h1

open CategoryTheory in
private theorem comp_hom_apply_1 {A B C : CommRingCat} (f : A ⟶ B) (g : B ⟶ C)
    (k : A ⟶ C) (hk : f ≫ g = k) (x : A) : g.hom (f.hom x) = k.hom x := by
  rw [← hk, CommRingCat.hom_comp]
  rfl

open CategoryTheory in
theorem ideal_order_open_immersion {Y : Scheme.{u}} (h : Y ⟶ X) [IsOpenImmersion h]
    (I : X.IdealSheafData) (y : Y) :
    ideal_order_at (I.comap h) y = ideal_order_at I (h.base y) := by
  obtain ⟨U, h_arg_7779⟩ := Y.exists_affine_open_mem y
  have hyU : y ∈ U.1 := h_arg_7779
  have h_loc_11180 : IsAffineOpen (h ''ᵁ U.1) := U.2.image_of_isOpenImmersion h
  have hxV : h.base y ∈ (h ''ᵁ U.1) := ⟨y, hyU, rfl⟩
  let h_loc_15218 : Γ(X, h ''ᵁ U.1) ≃+* Γ(Y, U.1) := (h.appIso U.1).commRingCatIsoToRingEquiv
  have local_valuation_transfer_of_variable_family : (I.comap h).ideal U
      = Ideal.map ((h.appIso U.1).hom).hom (I.ideal ⟨h ''ᵁ U.1, h_loc_11180⟩) := by
    rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion I h U]
    exact Ideal.comap_symm h_loc_15218 ..
  have key : (h.appIso U.1).inv ≫
        (h.app (h ''ᵁ U.1) ≫ Y.presheaf.germ (h ⁻¹ᵁ h ''ᵁ U.1) y hxV)
      = Y.presheaf.germ U.1 y hyU := by
    rw [← Category.assoc, Scheme.Hom.appIso_inv_app]
    exact Y.presheaf.germ_res _ y hxV
  have h_mem_2340 : (h.appIso U.1).hom ≫ Y.presheaf.germ U.1 y hyU
      = X.presheaf.germ (h ''ᵁ U.1) (h.base y) hxV ≫ h.stalkMap y := by
    calc (h.appIso U.1).hom ≫ Y.presheaf.germ U.1 y hyU
        = (h.appIso U.1).hom ≫ ((h.appIso U.1).inv ≫
            (h.app (h ''ᵁ U.1) ≫ Y.presheaf.germ (h ⁻¹ᵁ h ''ᵁ U.1) y hxV)) := by rw [key]
      _ = h.app (h ''ᵁ U.1) ≫ Y.presheaf.germ (h ⁻¹ᵁ h ''ᵁ U.1) y hxV := by
          rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp]
      _ = X.presheaf.germ (h ''ᵁ U.1) (h.base y) hxV ≫ h.stalkMap y :=
          (Scheme.Hom.germ_stalkMap h (h ''ᵁ U.1) y hxV).symm
  have hcomp : (Y.presheaf.germ U.1 y hyU).hom.comp ((h.appIso U.1).hom).hom
      = ((h.stalkMap y).hom).comp (X.presheaf.germ (h ''ᵁ U.1) (h.base y) hxV).hom := by
    have h4 := congrArg CommRingCat.Hom.hom h_mem_2340
    rwa [CommRingCat.hom_comp, CommRingCat.hom_comp] at h4
  have h_loc_4798 : ∀ x, ((inv (h.stalkMap y)).hom) ((h.stalkMap y).hom x) = x := fun x => by
    rw [comp_hom_apply_1 _ _ _ (IsIso.hom_inv_id (h.stalkMap y)) x, CommRingCat.hom_id]
    rfl
  have h_loc_6617 : ∀ x, ((h.stalkMap y).hom) ((inv (h.stalkMap y)).hom x) = x := fun x => by
    rw [comp_hom_apply_1 _ _ _ (IsIso.inv_hom_id (h.stalkMap y)) x, CommRingCat.hom_id]
    rfl
  rw [ideal_order_equals_stalk_order, ideal_order_equals_stalk_order,
    stalk_ideal_eq_map_germ (I.comap h) y U hyU,
    stalk_ideal_eq_map_germ I (h.base y) ⟨h ''ᵁ U.1, h_loc_11180⟩ hxV, local_valuation_transfer_of_variable_family, Ideal.map_map, hcomp,
    ← Ideal.map_map]
  exact order_map_of_section (h.stalkMap y).hom (inv (h.stalkMap y)).hom h_loc_4798 h_loc_6617 _

open CategoryTheory in
theorem order_comap_eq {A B : Scheme.{u}} (f : A ⟶ B) [IsIso f] (J : B.IdealSheafData)
    (x : ↥A) : ideal_order_at (J.comap f) x = ideal_order_at J (f.base x) :=
  ideal_order_open_immersion f J x

noncomputable def order_at_least_locus (I : X.IdealSheafData) (m : ℕ) : Set X :=
  {x : X | (m : ℕ∞) ≤ ideal_order_at I x}

theorem mem_order_at_least_locus (I : X.IdealSheafData) (m : ℕ) (x : X) :
    x ∈ order_at_least_locus I m ↔ (m : ℕ∞) ≤ ideal_order_at I x := Iff.rfl

theorem mem_order_locus_iff_stalk_le_pow (I : X.IdealSheafData) (m : ℕ)
    (x : X) :
    x ∈ order_at_least_locus I m ↔
      ideal_sheaf_stalk I x ≤ IsLocalRing.maximalIdeal (X.presheaf.stalk x) ^ m := by
  rw [mem_order_at_least_locus, stalk_le_maximal_ideal_pow]

theorem order_at_least_zero (I : X.IdealSheafData) : order_at_least_locus I 0 = Set.univ := by
  ext x
  simp [mem_order_at_least_locus]

theorem order_one_locus_iff_support (I : X.IdealSheafData) (x : X) :
    x ∈ order_at_least_locus I 1 ↔ x ∈ I.support := by
  rw [mem_order_at_least_locus, Nat.cast_one, one_le_ideal_order_iff_mem_support]

theorem order_locus_one (I : X.IdealSheafData) : order_at_least_locus I 1 = {x : X | x ∈ I.support} := by
  ext x
  exact order_one_locus_iff_support I x

theorem order_locus_top (m : ℕ) (hm : 1 ≤ m) :
    order_at_least_locus (⊤ : X.IdealSheafData) m = ∅ := by
  ext x
  simp only [mem_order_at_least_locus, Set.mem_empty_iff_false, iff_false, not_le, ideal_order_top_1]
  have h : 0 < m := hm
  exact_mod_cast h

theorem order_locus_antitone (I : X.IdealSheafData) {m m' : ℕ} (h : m ≤ m') :
    order_at_least_locus I m' ⊆ order_at_least_locus I m := by
  intro x hx
  rw [mem_order_at_least_locus] at hx ⊢
  refine le_trans ?_ hx
  exact_mod_cast h

theorem order_locus_antitone_1 {I J : X.IdealSheafData} (h : I ≤ J) (m : ℕ) :
    order_at_least_locus J m ⊆ order_at_least_locus I m := by
  intro x hx
  rw [mem_order_at_least_locus] at hx ⊢
  exact le_trans hx (ideal_order_antitone_2 h x)

theorem inter_order_locus_subset_mul (I J : X.IdealSheafData) (m m' : ℕ) :
    order_at_least_locus I m ∩ order_at_least_locus J m' ⊆ order_at_least_locus (I * J) (m + m') := by
  rintro x ⟨hx, hx'⟩
  rw [mem_order_at_least_locus] at hx hx' ⊢
  calc ((m + m' : ℕ) : ℕ∞) = (m : ℕ∞) + (m' : ℕ∞) := by push_cast; ring
    _ ≤ ideal_order_at I x + ideal_order_at J x := add_le_add hx hx'
    _ ≤ ideal_order_at (I * J) x := order_add_le_order_mul I                   J x

theorem order_locus_subset_pow (I : X.IdealSheafData) (c m : ℕ) :
    order_at_least_locus I m ⊆ order_at_least_locus (I ^ c) (c * m) := by
  intro x hx
  rw [mem_order_at_least_locus] at hx ⊢
  calc ((c * m : ℕ) : ℕ∞) = (c : ℕ∞) * (m : ℕ∞) := by push_cast; ring
    _ ≤ (c : ℕ∞) * ideal_order_at I x := by gcongr
    _ ≤ ideal_order_at (I ^ c) x := mul_order_le_order_pow                   I c x

end SchemeGeometry_7
