import Mathlib
import R.OpenLePreimageTop_M26590
import R.MemOrderAtLeastLocus_M29553
import R.ExistsAffineOpenNeighborhood_M95754
import R.SmoothPullbackDifferentialIdeal_M29073
import R.MemSupportComapOfMemSupport_M17658

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace SchemeGeometry_7

private theorem enat_le_or_succ_le (a : ℕ∞) (r : ℕ) :
    a ≤ (r : ℕ∞) ∨ ((r + 1 : ℕ) : ℕ∞) ≤ a := by
  rcases eq_or_ne a ⊤ with rfl | ha
  · exact Or.inr le_top
  · obtain ⟨m, rfl⟩ := ENat.ne_top_iff_exists.1 ha
    rcases Nat.lt_or_ge r m with hm | hm
    · exact Or.inr (by exact_mod_cast hm)
    · exact Or.inl (by exact_mod_cast hm)

private theorem germ_comp_app_le {X Y : Scheme.{u}} (h : Y ⟶ X) (U : X.Opens) (V : Y.Opens)
    (e : V ≤ h ⁻¹ᵁ U) (y : Y) (hy : y ∈ V) :
    (Y.presheaf.germ V y hy).hom.comp (h.appLE U V e).hom
      = (h.stalkMap y).hom.comp (X.presheaf.germ U (h.base y) (e hy)).hom := by
  have key : h.appLE U V e ≫ Y.presheaf.germ V y hy
      = X.presheaf.germ U (h.base y) (e hy) ≫ h.stalkMap y := by
    simp only [Scheme.Hom.appLE, Category.assoc, TopCat.Presheaf.germ_res]
    exact (Scheme.Hom.germ_stalkMap ..).symm
  simpa only [CommRingCat.hom_comp] using congrArg CommRingCat.Hom.hom key

theorem stalk_comap_eq_map {X Y : Scheme.{u}} (h : Y ⟶ X) (I : X.IdealSheafData) (y : Y) :
    ideal_sheaf_stalk (I.comap h) y =
      Ideal.map (h.stalkMap y).hom (ideal_sheaf_stalk I (h.base y)) := by
  obtain ⟨U, hU, hxU, -⟩ :=
    AlgebraicGeometry.exists_isAffineOpen_mem_and_subset
      (show h.base y ∈ (⊤ : X.Opens) from trivial)
  obtain ⟨V, hV, hyV, e⟩ :=
    AlgebraicGeometry.exists_isAffineOpen_mem_and_subset (show y ∈ h ⁻¹ᵁ U from hxU)
  have hcomp : (Y.presheaf.germ V y hyV).hom.comp (h.appLE U V e).hom
      = (h.stalkMap y).hom.comp (X.presheaf.germ U (h.base y) hxU).hom :=
    germ_comp_app_le h U V e y hyV
  rw [stalk_ideal_eq_map_germ (I.comap h) y ⟨V, hV⟩ hyV,
    stalk_ideal_eq_map_germ I (h.base y) ⟨U, hU⟩ hxU,
    Scheme.IdealSheafData.comap_ideal_affine I h ⟨U, hU⟩ ⟨V, hV⟩ e,
    Ideal.map_map, Ideal.map_map]
  exact congrArg (fun φ => Ideal.map φ (I.ideal ⟨U, hU⟩)) hcomp

theorem order_le_comap_order {X Y : Scheme.{u}} (h : Y ⟶ X) (I : X.IdealSheafData) (y : Y) :
    ideal_order_at I (h.base y) ≤ ideal_order_at (I.comap h) y := by
  refine ENat.forall_natCast_le_iff_le.mp fun n hn => ?_
  rw [stalk_le_maximal_ideal_pow] at hn ⊢
  rw [stalk_comap_eq_map]
  have hmono : Ideal.map (h.stalkMap y).hom (ideal_sheaf_stalk I (h.base y))
      ≤ Ideal.map (h.stalkMap y).hom
        (IsLocalRing.maximalIdeal (X.presheaf.stalk (h.base y)) ^ n) := Ideal.map_mono hn
  exact le_trans hmono
    (le_trans (Ideal.map_pow ..).le
      (Ideal.pow_right_mono (IsLocalRing.map_maximalIdeal_le ..) n))

private theorem one_le_order_of_comap {X Y : Scheme.{u}} (h : Y ⟶ X) (J : X.IdealSheafData)
    (y : Y) (hy : (1 : ℕ∞) ≤ ideal_order_at (J.comap h) y) : (1 : ℕ∞) ≤ ideal_order_at J (h.base y) := by
  have h1 : ((1 : ℕ) : ℕ∞) ≤ ideal_order_at (J.comap h) y := by exact_mod_cast hy
  suffices hs : ((1 : ℕ) : ℕ∞) ≤ ideal_order_at J (h.base y) by exact_mod_cast hs
  rw [stalk_le_maximal_ideal_pow] at h1 ⊢
  rw [stalk_comap_eq_map, pow_one] at h1
  rw [pow_one]
  simpa only [IsLocalRing.maximalIdeal_comap] using
    Ideal.le_comap_map.trans (Ideal.comap_mono h1)

theorem ideal_order_at_smooth_comap (k : Type u) [Field k] [CharZero k] {X Y : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (h : Y ⟶ X) [AlgebraicGeometry.Smooth h] (I : X.IdealSheafData) (y : Y) :
    ideal_order_at (I.comap h) y = ideal_order_at I (h.base y) := by
  have : LocallyOfFiniteType p := inferInstance
  have : LocallyOfFiniteType (h ≫ p) := inferInstance
  refine le_antisymm ?_ (order_le_comap_order h I y)
  rcases eq_or_ne (ideal_order_at I (h.base y)) ⊤ with hI | hI
  · rw [hI]; exact le_top
  obtain ⟨r, hr⟩ := ENat.ne_top_iff_exists.1 hI
  rw [← hr]
  rcases enat_le_or_succ_le (ideal_order_at (I.comap h) y) r with hle | hlt
  · exact hle
  exfalso
  have h1 : ((1 : ℕ) : ℕ∞) ≤ ideal_order_at (iterate_ideal_sheaf_1 k (h ≫ p) r (I.comap h)) y :=
    order_bound_after_differentiation k (h ≫ p) (I.comap h) y 1 r (by
      rw [Nat.add_comm]; exact hlt)
  rw [smooth_pullback_differential_ideal k p h r I] at h1
  have h2 : (1 : ℕ∞) ≤ ideal_order_at ((iterate_ideal_sheaf_1 k p r I).comap h) y := by exact_mod_cast h1
  have h3 := one_le_order_of_comap h (iterate_ideal_sheaf_1 k p r I) y h2
  have h4 : ideal_order_at (iterate_ideal_sheaf_1 k p r I) (h.base y) = ((r - r : ℕ) : ℕ∞) :=
    order_iterate_of_finite_order k p I (h.base y) hr.symm (le_refl r)
  rw [h4, Nat.sub_self] at h3
  simp at h3

theorem order_at_least_locus_comap_smooth (k : Type u) [Field k] [CharZero k] {X Y : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (h : Y ⟶ X) [AlgebraicGeometry.Smooth h] (I : X.IdealSheafData) (m : ℕ) :
    order_at_least_locus (I.comap h) m = ⇑h.base ⁻¹' order_at_least_locus I m := by
  ext y
  simp only [Set.mem_preimage, mem_order_at_least_locus, ideal_order_at_smooth_comap k p h I y]

end SchemeGeometry_7
