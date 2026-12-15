import Mathlib
import R.EtaleCoordinateChart_M97060
import R.OpenLePreimageTop_M26590
import R.MemOrderAtLeastLocus_M29553
import R.ExistsAffineOpenNeighborhood_M95754
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.SchemeOverField_M99152
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace SchemeGeometry_7

theorem is_open_zero_stalk_locus {X : Scheme.{u}} [AlgebraicGeometry.IsLocallyNoetherian X]
    (J : X.IdealSheafData) :
    IsOpen {x : ↥X | ideal_sheaf_stalk J x = (⊥ : Ideal (X.presheaf.stalk x))} := by
  rw [isOpen_iff_forall_mem_open]
  intro x hx
  have hx' : ideal_sheaf_stalk J x = (⊥ : Ideal (X.presheaf.stalk x)) := hx
  obtain ⟨U, hxU⟩ : ∃ U : X.affineOpens, x ∈ (U : X.Opens) := by
    have h1 : x ∈ (⨆ i : X.affineOpens, (i : X.Opens)) := by
      rw [AlgebraicGeometry.iSup_affineOpens_eq_top X]
      trivial
    exact TopologicalSpace.Opens.mem_iSup.mp h1
  have : IsNoetherianRing Γ(X, (U : X.Opens)) :=
    AlgebraicGeometry.IsLocallyNoetherian.component_noetherian U
  obtain ⟨s, hs⟩ : (J.ideal U).FG := IsNoetherian.noetherian (J.ideal U)
  have house_zero_2 : ∀ g ∈ s, (X.presheaf.germ (U : X.Opens) x hxU).hom g = 0 := by
    intro g hg
    have h_loc_6318 : g ∈ J.ideal U := by
      rw [← hs]
      exact Submodule.subset_span (Finset.mem_coe.mpr hg)
    have hmem := germ_mem_ideal_stalk J x U hxU h_loc_6318
    rw [hx'] at hmem
    simpa using hmem
  have h_loc_3994 : ∀ g : Γ(X, (U : X.Opens)), ∃ (W : X.Opens) (i : W ⟶ (U : X.Opens)),
      x ∈ W ∧ (g ∈ s → (X.presheaf.map i.op).hom g = 0) := by
    intro g
    by_cases hg : g ∈ s
    · obtain ⟨V, tuple_closure_hom, hxV, hi⟩ :=
        X.toLocallyRingedSpace.toRingedSpace.exists_res_eq_zero_of_germ_eq_zero
          (U : X.Opens) g ⟨x, hxU⟩ (house_zero_2 g hg)
      exact ⟨V, tuple_closure_hom, hxV, fun _ => hi⟩
    · exact ⟨(U : X.Opens), 𝟙 _, hxU, fun h => absurd h hg⟩
  choose W i hxW hres using h_loc_3994
  refine ⟨((U : X.Opens) : Set ↥X) ∩
      ⋂ g ∈ (s : Set Γ(X, (U : X.Opens))), ((W g : X.Opens) : Set ↥X), ?_, ?_, ?_⟩
  · rintro y ⟨hyU, h_loc_1835⟩
    have h_mem_1319 : ∀ g ∈ s, y ∈ W g := fun g hg =>
      Set.mem_iInter₂.mp h_loc_1835 g (Finset.mem_coe.mpr hg)
    have h_loc_3471 : ∀ g ∈ s, (X.presheaf.germ (U : X.Opens) y hyU).hom g = 0 := by
      intro g hg
      have h3 : (X.presheaf.germ (W g) y (h_mem_1319 g hg)).hom
          ((X.presheaf.map (i g).op).hom g) = 0 := by
        rw [hres g hg, map_zero]
      exact (X.presheaf.germ_res_apply (i g) y (h_mem_1319 g hg) g).symm.trans h3
    show ideal_sheaf_stalk J y = ⊥
    rw [stalk_ideal_eq_map_germ J y U hyU, ← le_bot_iff, Ideal.map_le_iff_le_comap, ← hs,
      Submodule.span_le]
    intro g hg
    have hg0 := h_loc_3471 g (Finset.mem_coe.mp hg)
    have hmem : (X.presheaf.germ (U : X.Opens) y hyU).hom g ∈
        (⊥ : Ideal (X.presheaf.stalk y)) := by
      rw [hg0]
      exact Submodule.zero_mem _
    simpa using hmem
  · exact (TopologicalSpace.Opens.isOpen (U : X.Opens)).inter
      (Set.Finite.isOpen_biInter s.finite_toSet
        (fun g _ => TopologicalSpace.Opens.isOpen (W g)))
  · exact ⟨hxU, Set.mem_iInter₂.mpr (fun g _ => hxW g)⟩

private theorem locally_noetherian_of_normalized_gap_basis (T : SchemeOverField.{u}) (hT : T.theta_value_entry_nonvanishing) :
    AlgebraicGeometry.IsLocallyNoetherian T.scheme := by
  have := hT.membership_eq
  have : IsNoetherianRing T.base := inferInstance
  constructor
  intro U
  exact @is_noetherian_of_affine_sections T.base _ _ T.scheme T.structure_morphism_to_spec _ U
    (sections_algebra T.base T.structure_morphism_to_spec U.1)
    (algebra_map_sections_eq T.base T.structure_morphism_to_spec U.1)

private theorem admissible_center_stalk_ne_bot (T : SchemeOverField.{u}) (hT : T.theta_value_entry_nonvanishing)
    (J : T.scheme.IdealSheafData) (blo_104 : is_admissible_center J) (x : ↥T.scheme) :
    ideal_sheaf_stalk J x ≠ ⊥ := by
  have := locally_noetherian_of_normalized_gap_basis T hT
  intro hbot
  obtain ⟨y, h_loc_14410, h_le_870⟩ := Set.not_subset.mp
    (blo_104 (irreducibleComponent x) (irreducibleComponent_mem_irreducibleComponents x))
  have hirr : IsIrreducible (irreducibleComponent x) := isIrreducible_irreducibleComponent
  have nonvanishing_on_closed_ball_of_frequently : IsClosed ((J.support : Set ↥T.scheme)) := J.support.2
  obtain ⟨z, hzC, coordinate_height_bound_one, hz2⟩ :=
    hirr.2 {w : ↥T.scheme | ideal_sheaf_stalk J w = ⊥} ((J.support : Set ↥T.scheme)ᶜ)
      (is_open_zero_stalk_locus J) nonvanishing_on_closed_ball_of_frequently.isOpen_compl
      ⟨x, mem_irreducibleComponent, hbot⟩ ⟨y, h_loc_14410, h_le_870⟩
  have h_loc_1255 : ideal_sheaf_stalk J z = ⊥ := coordinate_height_bound_one
  have h_mem_2266 : ideal_sheaf_stalk J z = ⊤ := by
    by_contra eva_108
    exact hz2 ((mem_support_iff_stalk_ne_top J z).2 eva_108)
  have h1 : (1 : T.scheme.presheaf.stalk z) ∈ (⊥ : Ideal (T.scheme.presheaf.stalk z)) := by
    rw [← h_loc_1255, h_mem_2266]
    exact Submodule.mem_top
  rw [Ideal.mem_bot] at h1
  exact one_ne_zero h1

theorem exists_uniform_order_bound (T : SchemeOverField.{u}) (hT : T.theta_value_entry_nonvanishing)
    (J : T.scheme.IdealSheafData) (blo_104 : is_admissible_center J) :
    ∃ B : ℕ, ∀ x : ↥T.scheme, ideal_order_at J x ≤ (B : ℕ∞) := by
  have := hT.charZero
  have := hT.smooth
  have := hT.membership_eq
  have := locally_noetherian_of_normalized_gap_basis T hT
  have hfin : ∀ x : ↥T.scheme, ideal_order_at J x ≠ ⊤ := fun x =>
    order_ne_top_of_stalk_ne_bot J x
      (admissible_center_stalk_ne_bot T hT J blo_104 x)
  have hclosed : ∀ m : ℕ, IsClosed (order_at_least_locus J m) := fun m =>
    is_closed_order_at_least_locus T.base T.structure_morphism_to_spec J m
  have hspec : IsCompact (Set.univ : Set ↥(Spec (CommRingCat.of T.base))) := by
    simp
  have h_loc_9134 : IsCompact (Set.univ : Set ↥T.scheme) := by
    have h := hT.quasi_compact.isCompact_preimage Set.univ isOpen_univ hspec
    simpa using h
  have hempty : (Set.univ : Set ↥T.scheme) ∩ (⋂ m : ℕ, order_at_least_locus J m) = ∅ := by
    rw [← Set.not_nonempty_iff_eq_empty]
    rintro ⟨x, -, hx⟩
    have hx' := Set.mem_iInter.mp hx
    have h1 : ∀ m : ℕ, (m : ℕ∞) ≤ ideal_order_at J x := fun m => (mem_order_at_least_locus J m x).1 (hx' m)
    obtain ⟨n, hn⟩ : ∃ n : ℕ, ideal_order_at J x = (n : ℕ∞) :=
      ⟨(ideal_order_at J x).toNat, (ENat.natCast_toNat (hfin x)).symm⟩
    have h3 : ((n + 1 : ℕ) : ℕ∞) ≤ ((n : ℕ) : ℕ∞) := by
      rw [← hn]
      exact h1 (n + 1)
    have h4 : n + 1 ≤ n := by exact_mod_cast h3
    omega
  obtain ⟨u, hu⟩ := h_loc_9134.elim_finite_subfamily_closed (fun m : ℕ => order_at_least_locus J m) hclosed
    (Set.disjoint_iff_inter_eq_empty.mpr hempty)
  have h_loc_4652 : ¬ ((Set.univ : Set ↥T.scheme) ∩ ⋂ i ∈ u, order_at_least_locus J i).Nonempty := by
    rw [Set.not_nonempty_iff_eq_empty]
    exact Set.disjoint_iff_inter_eq_empty.mp hu
  refine ⟨u.sup id, fun x => ?_⟩
  have h_loc_12352 : x ∉ order_at_least_locus J (u.sup id) := by
    intro hx
    refine h_loc_4652 ⟨x, Set.mem_univ x, ?_⟩
    simp only [Set.mem_iInter]
    intro i hi
    exact order_locus_antitone J (Finset.le_sup (f := id) hi) hx
  rw [mem_order_at_least_locus] at h_loc_12352
  exact le_of_lt (not_le.mp h_loc_12352)

end SchemeGeometry_7
