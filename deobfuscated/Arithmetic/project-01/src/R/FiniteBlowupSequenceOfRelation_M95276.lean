import Mathlib
import R.IdealSheafImageEqKernel_M61719
import R.TransitionIsBlowup_M98547
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.ResolutionIffForallReduced_M57058
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry_7

private theorem mem_spec_map_iff {A B : CommRingCat.{u}} (ψ : A ⟶ B)
    (q : PrimeSpectrum B) (a : A) :
    a ∈ ((Spec.map ψ) q).asIdeal ↔ (ConcreteCategory.hom ψ) a ∈ q.asIdeal := Iff.rfl

private theorem vanishing_ideal_preimage_spec_map {A B : CommRingCat.{u}} (φ : A ⟶ B) [IsIso φ]
    (W : Set (PrimeSpectrum A)) :
    PrimeSpectrum.vanishingIdeal (⇑(Spec.map φ) ⁻¹' W)
      = Ideal.map (ConcreteCategory.hom φ) (PrimeSpectrum.vanishingIdeal W) := by
  have hinv : ∀ p : PrimeSpectrum (A : Type u),
      ((Spec.map φ) ((Spec.map (inv φ)) p) : PrimeSpectrum (A : Type u)) = p := by
    intro p
    apply PrimeSpectrum.ext
    apply Ideal.ext
    intro a
    constructor
    · intro hmem
      have h1 : (ConcreteCategory.hom (inv φ)) ((ConcreteCategory.hom φ) a) ∈ p.asIdeal :=
        (mem_spec_map_iff (inv φ) p _).mp ((mem_spec_map_iff φ _ a).mp hmem)
      rwa [IsIso.hom_inv_id_apply] at h1
    · intro hmem
      refine (mem_spec_map_iff φ _ a).mpr ?_
      refine (mem_spec_map_iff (inv φ) p _).mpr ?_
      rw [IsIso.hom_inv_id_apply]
      exact hmem
  apply le_antisymm
  · intro a ha
    rw [PrimeSpectrum.mem_vanishingIdeal] at ha
    have hmem : (ConcreteCategory.hom (inv φ)) a ∈ PrimeSpectrum.vanishingIdeal W := by
      rw [PrimeSpectrum.mem_vanishingIdeal]
      intro p hp
      have h1 : (Spec.map φ) ((Spec.map (inv φ)) p) ∈ W :=
        cast (congrArg (fun x : PrimeSpectrum (A : Type u) => x ∈ W) (hinv p)).symm hp
      exact (mem_spec_map_iff (inv φ) p a).mp (ha _ h1)
    have h3 : (ConcreteCategory.hom φ) ((ConcreteCategory.hom (inv φ)) a) = a := by
      rw [IsIso.inv_hom_id_apply]
    have h5 := Ideal.mem_map_of_mem (ConcreteCategory.hom φ) hmem
    rwa [h3] at h5
  · rw [Ideal.map_le_iff_le_comap]
    intro a ha
    rw [PrimeSpectrum.mem_vanishingIdeal] at ha
    rw [Ideal.mem_comap, PrimeSpectrum.mem_vanishingIdeal]
    intro q hq
    exact (mem_spec_map_iff φ q a).mp (ha _ hq)

private theorem vanishing_ideal_preimage_affine {Y Y' : Scheme.{u}} (ψ : Y' ⟶ Y) [IsIso ψ]
    (T : Set Y) (U : Y.affineOpens) (hV : IsAffineOpen (ψ ⁻¹ᵁ (U : Y.Opens))) :
    PrimeSpectrum.vanishingIdeal (⇑hV.fromSpec ⁻¹' (⇑ψ ⁻¹' T))
      = Ideal.map (ConcreteCategory.hom (ψ.app (U : Y.Opens)))
          (PrimeSpectrum.vanishingIdeal (⇑U.2.fromSpec ⁻¹' T)) := by
  have : IsIso (ψ.app (U : Y.Opens)) := inferInstance
  have hU : IsAffineOpen (U : Y.Opens) := U.2
  have happ : ψ.appLE (U : Y.Opens) (ψ ⁻¹ᵁ (U : Y.Opens)) le_rfl = ψ.app (U : Y.Opens) := by
    simp [Scheme.Hom.appLE]
  have hsq : Spec.map (ψ.app (U : Y.Opens)) ≫ hU.fromSpec = hV.fromSpec ≫ ψ := by
    rw [← happ]
    exact AlgebraicGeometry.IsAffineOpen.SpecMap_appLE_fromSpec ψ hU hV le_rfl
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ z, ψ (hV.fromSpec z) = hU.fromSpec ((Spec.map (ψ.app (U : Y.Opens))) z) := by
    intro z
    have h := congrArg
      (fun m : Spec Γ(Y', ψ ⁻¹ᵁ (U : Y.Opens)) ⟶ Y => ⇑m z) hsq
    simpa using h.symm
  refine Eq.trans ?_ (vanishing_ideal_preimage_spec_map (ψ.app (U : Y.Opens)) (⇑hU.fromSpec ⁻¹' T))
  exact congrArg PrimeSpectrum.vanishingIdeal
    (Set.ext fun z => iff_of_eq (congrArg (fun y => y ∈ T) (exists_ad_nilpotent_eigenvector_of_row_pairings z)))

private theorem equiv_mem_maximal_ideal {R S : Type u} [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] (e : R ≃+* S) {a : R}
    (h : a ∈ IsLocalRing.maximalIdeal R) : e a ∈ IsLocalRing.maximalIdeal S := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at h
  intro hu
  exact h (by simpa using hu.map (e.symm : S →+* R))

private theorem local_coordinate_condition_ring_equiv {R S : Type u} [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] (e : R ≃+* S) (n : ℕ) (x : Fin n → R)
    (h : local_coordinate_condition R n x) :
    local_coordinate_condition S n (fun i => e (x i)) := by
  obtain ⟨hlo_136, hdim⟩ := h
  have hle : Ideal.span (Set.range fun i => e (x i)) ≤ IsLocalRing.maximalIdeal S := by
    rw [Ideal.span_le]
    rintro z ⟨i, rfl⟩
    show e (x i) ∈ IsLocalRing.maximalIdeal S
    refine equiv_mem_maximal_ideal e ?_
    rw [← hlo_136]
    exact Ideal.subset_span ⟨i, rfl⟩
  have has_independent_restrictions : IsLocalRing.maximalIdeal S ≤ Ideal.span (Set.range fun i => e (x i)) := by
    intro y hy
    have h1 : Ideal.span (Set.range x)
        ≤ Ideal.comap (e : R →+* S) (Ideal.span (Set.range fun i => e (x i))) := by
      rw [Ideal.span_le]
      rintro z ⟨i, rfl⟩
      simp only [SetLike.mem_coe, Ideal.mem_comap, RingHom.coe_coe]
      exact Ideal.subset_span ⟨i, rfl⟩
    have h2 : e.symm y ∈ IsLocalRing.maximalIdeal R := equiv_mem_maximal_ideal e.symm hy
    have h3 : e.symm y ∈ Ideal.span (Set.range x) := by rw [hlo_136]; exact h2
    have h4 := h1 h3
    rw [Ideal.mem_comap] at h4
    simpa using h4
  exact ⟨le_antisymm hle has_independent_restrictions, hdim.trans (ringKrullDim_eq_of_ringEquiv e)⟩

private theorem local_coordinate_condition_congr {R : Type u} [CommRing R] [IsLocalRing R]
    (n : ℕ) {x y : Fin n → R} (h : ∀ i, x i = y i) (hy : local_coordinate_condition R n y) :
    local_coordinate_condition R n x := by
  have hxy : x = y := funext h
  rw [hxy]
  exact hy

private theorem inverse_square_commutes {W Y Z T : Scheme.{u}} (a : W ≅ Y) (b : Z ≅ T)
    (p : W ⟶ Z) (q : Y ⟶ T) (hw : a.hom ≫ q = p ≫ b.hom) :
    a.inv ≫ p = q ≫ b.inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, hw, Category.assoc, Iso.hom_inv_id, Category.comp_id]

private theorem tower_iso_comp_structure {X : Scheme.{u}} (s : BlowupSequence_1 X) {i j : ℕ}
    (hij : i = j) : (eqToIso (congrArg s.extend_by_product hij)).hom ≫ s.structure_morphism_to_spec j = s.structure_morphism_to_spec i := by
  subst hij
  simp

private theorem tower_comparison_of_stage_iso {X : Scheme.{u}} {B B' : BlowupSequence_1 X}
    (e : ∀ i : ℕ, i ≤ B.length → (B.extend_by_product i ≅ B'.extend_by_product i))
    (h0 : (e 0 (Nat.zero_le _)).hom ≫ B'.isoZero.hom = B.isoZero.hom)
    (exists_square_parameter_configuration : ∀ i : ℕ, ∀ hi : i < B.length,
        (e (i + 1) hi).hom ≫ B'.transition_map i = B.transition_map i ≫ (e i hi.le).hom) :
    ∀ (i : ℕ) (hi : i ≤ B.length), (e i hi).hom ≫ B'.structure_morphism_to_spec i = B.structure_morphism_to_spec i := by
  intro i
  induction i with
  | zero =>
    intro _
    rw [B'.structure_morphism_zero, B.structure_morphism_zero]
    exact h0
  | succ n ih =>
    intro hi
    have hn : n < B.length := hi
    rw [B'.structure_morphism_succ_1, B.structure_morphism_succ_1, ← Category.assoc]
    show ((e (n + 1) hn).hom ≫ B'.transition_map n) ≫ B'.structure_morphism_to_spec n
      = B.transition_map n ≫ B.structure_morphism_to_spec n
    rw [exists_square_parameter_configuration n hn, Category.assoc, ih hn.le]

private theorem mem_support_of_mem_comap_support_1 {Y Z : Scheme.{u}} (g : Y ⟶ Z)
    (I : Z.IdealSheafData) {x : Y} (hx : x ∈ (I.comap g).support) : g x ∈ I.support := by
  have h := Scheme.IdealSheafData.support_comap I g
  rw [h] at hx
  exact hx

private theorem inverse_mem_support_comap {Y Z : Scheme.{u}} (g : Y ≅ Z) (I : Z.IdealSheafData)
    {x : Z} (hx : x ∈ I.support) : g.inv x ∈ (I.comap g.hom).support := by
  have hI : (I.comap g.hom).comap g.inv = I := by
    rw [← Scheme.IdealSheafData.comap_comp, Iso.inv_hom_id, Scheme.IdealSheafData.comap_id]
  have hx' : x ∈ ((I.comap g.hom).comap g.inv).support := by rw [hI]; exact hx
  exact mem_support_of_mem_comap_support_1 g.inv (I.comap g.hom) hx'

private theorem is_iso_restrict_congr {Y Z : Scheme.{u}} {f₁ f₂ : Y ⟶ Z} (hf : f₁ = f₂)
    (U : Z.Opens) (h : IsIso (f₁ ∣_ U)) : IsIso (f₂ ∣_ U) := by
  subst hf
  exact h

private theorem is_open_map_of_iso {Y Z : Scheme.{u}} (g : Y ≅ Z) : IsOpenMap (⇑g.hom) :=
  (Scheme.homeoOfIso g).isOpenMap

private theorem preimage_ideal_condition_comp_inverse {Y Y' X : Scheme.{u}} (g : Y ≅ Y') (p : Y ⟶ X)
    (S : TopologicalSpace.Closeds X) (hS : ideal_sheaf_condition_2 (preimage_ideal_sheaf p S)) :
    ideal_sheaf_condition_2 (preimage_ideal_sheaf (g.inv ≫ p) S) := by
  intro y'
  obtain ⟨hreg, U, hy, n, fs, J, h_arg_13461, h_loc_13933⟩ := hS (g.inv.base y')
  have hsi : IsIso (g.inv.stalkMap y') := inferInstance
  have hV : IsAffineOpen (g.inv ⁻¹ᵁ (U : Y.Opens)) := U.2.preimage_of_isIso g.inv
  have he : ∀ t, (asIso (g.inv.stalkMap y')).commRingCatIsoToRingEquiv t
      = (ConcreteCategory.hom (g.inv.stalkMap y')) t := fun _ => rfl
  have log_height_nat_cast_le_finrank_mul : ∀ s : Γ(Y, (U : Y.Opens)),
      (ConcreteCategory.hom (Y'.presheaf.germ (g.inv ⁻¹ᵁ (U : Y.Opens)) y' hy))
          ((ConcreteCategory.hom (g.inv.app (U : Y.Opens))) s)
        = (asIso (g.inv.stalkMap y')).commRingCatIsoToRingEquiv
            ((ConcreteCategory.hom (Y.presheaf.germ (U : Y.Opens) (g.inv.base y') hy)) s) := by
    intro s
    rw [he]
    simp
  refine ⟨?_, ⟨g.inv ⁻¹ᵁ (U : Y.Opens), hV⟩, hy, n,
    fun i => (ConcreteCategory.hom (g.inv.app (U : Y.Opens))) (fs i), J, ?_, ?_⟩
  · have := hreg
    exact IsRegularLocalRing.of_ringEquiv (asIso (g.inv.stalkMap y')).commRingCatIsoToRingEquiv
  · refine local_coordinate_condition_congr n (fun i => log_height_nat_cast_le_finrank_mul (fs i)) ?_
    exact local_coordinate_condition_ring_equiv
      (asIso (g.inv.stalkMap y')).commRingCatIsoToRingEquiv n
      (fun i => (ConcreteCategory.hom
        (Y.presheaf.germ (U : Y.Opens) (g.inv.base y') hy)) (fs i)) h_arg_13461
  · have h1 : (preimage_ideal_sheaf (g.inv ≫ p) S).ideal ⟨g.inv ⁻¹ᵁ (U : Y.Opens), hV⟩
        = PrimeSpectrum.vanishingIdeal
            (⇑hV.fromSpec ⁻¹' (⇑(g.inv ≫ p) ⁻¹' (S : Set X))) := by
      simp [preimage_ideal_sheaf, Scheme.IdealSheafData.vanishingIdeal_ideal]
    have h2 : (preimage_ideal_sheaf p S).ideal U
        = PrimeSpectrum.vanishingIdeal (⇑U.2.fromSpec ⁻¹' (⇑p ⁻¹' (S : Set X))) := by
      simp [preimage_ideal_sheaf, Scheme.IdealSheafData.vanishingIdeal_ideal]
    have hcomp : (⇑(g.inv ≫ p) ⁻¹' (S : Set X)) = ⇑g.inv ⁻¹' (⇑p ⁻¹' (S : Set X)) := by
      ext z
      simp
    rw [h1, hcomp, vanishing_ideal_preimage_affine g.inv (⇑p ⁻¹' (S : Set X)) U hV, ← h2, h_loc_13933,
      Ideal.map_span]
    simp [map_prod]

theorem BlowupSequence_1.isomorphic_blowup_sequences.symm {X : Scheme.{u}} {B B' : BlowupSequence_1 X}
    (h : B.isomorphic_blowup_sequences B') : B'.isomorphic_blowup_sequences B := by
  obtain ⟨hL, e, h0, exists_square_parameter_configuration, center_eq_comap_1⟩ := h
  have p1 : (e 0 (Nat.zero_le _)).inv ≫ B.isoZero.hom = B'.isoZero.hom := by
    rw [Iso.inv_comp_eq]
    exact h0.symm
  have p2 : ∀ (i : ℕ) (hi : i < B'.length),
      (e (i + 1) (by omega)).inv ≫ B.transition_map i
        = B'.transition_map i ≫ (e i (by omega)).inv := by
    intro i hi
    have hi' : i < B.length := by omega
    exact inverse_square_commutes (e (i + 1) hi') (e i hi'.le) (B.transition_map i)
      (B'.transition_map i) (exists_square_parameter_configuration i hi')
  have projection_eq_of_bracket_eq_zero : ∀ (i : ℕ) (hi : i < B'.length),
      (B.center i).comap (e i (by omega)).inv = B'.center i := by
    intro i hi
    have hi' : i < B.length := by omega
    rw [← center_eq_comap_1 i hi', ← Scheme.IdealSheafData.comap_comp, Iso.inv_hom_id,
      Scheme.IdealSheafData.comap_id]
  exact ⟨hL.symm, fun i hi => (e i (by omega)).symm, p1, p2, projection_eq_of_bracket_eq_zero⟩

theorem BlowupSequence_1.isomorphic_blowup_sequences.trans {X : Scheme.{u}} {B B' B'' : BlowupSequence_1 X}
    (h : B.isomorphic_blowup_sequences B') (h' : B'.isomorphic_blowup_sequences B'') : B.isomorphic_blowup_sequences B'' := by
  obtain ⟨hL, e, h0, exists_square_parameter_configuration, center_eq_comap_1⟩ := h
  obtain ⟨hL', g, symmetric_shear_conjugation, weight_proportional_or_successor, h_arg_10568⟩ := h'
  have p1 : ((e 0 (Nat.zero_le _)).hom ≫ (g 0 (Nat.zero_le _)).hom) ≫ B''.isoZero.hom
      = B.isoZero.hom := by
    rw [Category.assoc, symmetric_shear_conjugation, h0]
  have p2 : ∀ (i : ℕ) (hi : i < B.length),
      ((e (i + 1) hi).hom ≫ (g (i + 1) (by omega)).hom) ≫ B''.transition_map i
        = B.transition_map i ≫ ((e i hi.le).hom ≫ (g i (by omega)).hom) := by
    intro i hi
    have hi' : i < B'.length := by omega
    rw [Category.assoc, weight_proportional_or_successor i hi', ← Category.assoc, exists_square_parameter_configuration i hi, Category.assoc]
  have projection_eq_of_bracket_eq_zero : ∀ (i : ℕ) (hi : i < B.length),
      (B''.center i).comap ((e i hi.le).hom ≫ (g i (by omega)).hom) = B.center i := by
    intro i hi
    have hi' : i < B'.length := by omega
    rw [Scheme.IdealSheafData.comap_comp, h_arg_10568 i hi', center_eq_comap_1 i hi]
  exact ⟨hL.trans hL', fun i hi => (e i hi) ≪≫ (g i (by omega)), p1, p2, projection_eq_of_bracket_eq_zero⟩

theorem BlowupSequence_1.isomorphic_blowup_sequences.exists_terminal_tower_iso {X : Scheme.{u}} {B B' : BlowupSequence_1 X}
    (h : B.isomorphic_blowup_sequences B') :
    ∃ e : B.top ≅ B'.top, e.hom ≫ B'.terminal_tower_map = B.terminal_tower_map := by
  obtain ⟨hL, e, h0, exists_square_parameter_configuration, _⟩ := h
  refine ⟨e B.length le_rfl ≪≫ eqToIso (congrArg B'.extend_by_product hL), ?_⟩
  rw [BlowupSequence_1.terminal_tower_map_eq_structure_morphism, BlowupSequence_1.terminal_tower_map_eq_structure_morphism, Iso.trans_hom,
    Category.assoc, tower_iso_comp_structure B' hL]
  exact tower_comparison_of_stage_iso e h0 exists_square_parameter_configuration B.length le_rfl

theorem admissible_blowup_sequence.finite_blowup_sequence_of_relation (k : Type u) [Field k] (X : Scheme.{u})
    (f : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType f]
    {B B' : BlowupSequence_1 X} (h : B.isomorphic_blowup_sequences B') (hB : admissible_blowup_sequence k X f B) :
    admissible_blowup_sequence k X f B' := by
  obtain ⟨ε, hε⟩ := h.exists_terminal_tower_iso
  obtain ⟨hs, hp, hiso, hd, hc, h_loc_23664⟩ := hB
  have is_unit_of_matrix_base_change : B'.terminal_tower_map = ε.inv ≫ B.terminal_tower_map := by
    rw [← hε, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  have bracket_quadratic_form_le : AlgebraicGeometry.Smooth (B'.terminal_tower_map ≫ f) := by
    have := hs
    rw [is_unit_of_matrix_base_change, Category.assoc]
    infer_instance
  have definable_formula_exists_arrays : AlgebraicGeometry.IsProper B'.terminal_tower_map := by
    have := hp
    rw [is_unit_of_matrix_base_change]
    infer_instance
  have eva_104 : CategoryTheory.IsIso
      (AlgebraicGeometry.morphismRestrict B'.terminal_tower_map f.smoothLocus) := by
    have hres : IsIso (ε.hom ∣_ (B'.terminal_tower_map ⁻¹ᵁ f.smoothLocus)) := inferInstance
    have hA : IsIso (ε.hom ∣_ (B'.terminal_tower_map ⁻¹ᵁ f.smoothLocus) ≫ B'.terminal_tower_map ∣_ f.smoothLocus) := by
      have h0 : IsIso ((ε.hom ≫ B'.terminal_tower_map) ∣_ f.smoothLocus) :=
        is_iso_restrict_congr hε.symm f.smoothLocus hiso
      rw [AlgebraicGeometry.morphismRestrict_comp] at h0
      exact h0
    exact IsIso.of_isIso_comp_left (ε.hom ∣_ (B'.terminal_tower_map ⁻¹ᵁ f.smoothLocus))
      (B'.terminal_tower_map ∣_ f.smoothLocus)
  have definable_exists_finite_coefficient_data : Dense (⇑B'.terminal_tower_map ⁻¹' (f.smoothLocus : Set X)) := by
    have hpre : ⇑B'.terminal_tower_map ⁻¹' (f.smoothLocus : Set X)
        = ⇑ε.inv ⁻¹' (⇑B.terminal_tower_map ⁻¹' (f.smoothLocus : Set X)) := by
      rw [is_unit_of_matrix_base_change]
      ext x
      simp
    rw [hpre]
    exact hd.preimage (is_open_map_of_iso ε.symm)
  have normal_level_polynomial_bound : B'.blowup_over_subset ((nonsmooth_locus f : TopologicalSpace.Closeds X) : Set X) := by
    obtain ⟨hL, h_arg_8833, h0, exists_square_parameter_configuration, center_eq_comap_1⟩ := h
    intro i hi x hx
    have hi' : i < B.length := by omega
    have hy := inverse_mem_support_comap (h_arg_8833 i hi'.le) (B'.center i) hx
    rw [center_eq_comap_1 i hi'] at hy
    have exists_ad_nilpotent_eigenvector_of_row_pairings := hc i hi' _ hy
    have hlo_102 : (h_arg_8833 i hi'.le).hom ≫ B'.structure_morphism_to_spec i = B.structure_morphism_to_spec i :=
      tower_comparison_of_stage_iso h_arg_8833 h0 exists_square_parameter_configuration i hi'.le
    have hinv : (h_arg_8833 i hi'.le).inv ≫ B.structure_morphism_to_spec i = B'.structure_morphism_to_spec i := by
      rw [← hlo_102, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
    have com_102 : B'.structure_morphism_to_spec i x = B.structure_morphism_to_spec i ((h_arg_8833 i hi'.le).inv x) := by
      rw [← hinv]
      simp
    rw [com_102]
    exact exists_ad_nilpotent_eigenvector_of_row_pairings
  have definable_determinant_product_equations : ideal_sheaf_condition_2 (preimage_ideal_sheaf B'.terminal_tower_map (nonsmooth_locus f)) := by
    rw [is_unit_of_matrix_base_change]
    exact preimage_ideal_condition_comp_inverse ε B.terminal_tower_map (nonsmooth_locus f) h_loc_23664
  exact ⟨bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104, definable_exists_finite_coefficient_data, normal_level_polynomial_bound, definable_determinant_product_equations⟩

end SchemeGeometry_7

end
