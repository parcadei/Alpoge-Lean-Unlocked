import Mathlib
import R.ExistsGeometricBoundOfGenerators_M86160
import R.AppTopCompApply_M67315
import R.ExistsGeometricBoundOfGenerators_M88175
import R.ExistsAlgebraicallyClosedLift_M73645
import R.EtaleCoordinateChart_M97060
import R.OpenLePreimageTop_M26590
import R.MapComapClosedImmersion_M18840
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemeGeometry_7

section Perm

variable {X : Scheme.{u}} {k : Type u} [Field k]

private def theta_lattice_coordinate (f : ℕ → ℕ) (i : ℕ) : ℕ := if i = 0 then 0 else f (i - 1) + 1

private def stage_index_2 (i : ℕ) : ℕ := if i = 0 then 1 else if i = 1 then 0 else i

private theorem theta_coordinate_injective {f : ℕ → ℕ} (hf : Function.Injective f) :
    Function.Injective (theta_lattice_coordinate f) := by
  intro i i' hii
  simp only [theta_lattice_coordinate] at hii
  by_cases h1 : i = 0
  · by_cases h2 : i' = 0
    · omega
    · rw [if_pos h1, if_neg h2] at hii
      omega
  · by_cases h2 : i' = 0
    · rw [if_neg h1, if_pos h2] at hii
      omega
    · rw [if_neg h1, if_neg h2] at hii
      have h3 : f (i - 1) = f (i' - 1) := by omega
      have h4 := hf h3
      omega

private theorem index_shift_injective : Function.Injective stage_index_2 := by
  intro i i' hii
  simp only [stage_index_2] at hii
  split_ifs at hii <;> omega

private theorem perm_exists_injective_reindex {α : Type*} {l l' : List α} (hp : l.Perm l') :
    ∃ f : ℕ → ℕ, Function.Injective f ∧ ∀ i : ℕ, l'[i]? = l[f i]? := by
  induction hp with
  | nil => exact ⟨id, Function.injective_id, fun i => by simp⟩
  | cons _b _hq ih =>
      obtain ⟨f, hfinj, h_arg_13665⟩ := ih
      refine ⟨theta_lattice_coordinate f, theta_coordinate_injective hfinj, ?_⟩
      intro i
      simp only [theta_lattice_coordinate]
      by_cases h1 : i = 0
      · subst h1
        simp
      · rw [if_neg h1]
        obtain ⟨j, rfl⟩ : ∃ j : ℕ, i = j + 1 := ⟨i - 1, by omega⟩
        simpa using h_arg_13665 j
  | swap _u _v _t =>
      refine ⟨stage_index_2, index_shift_injective, ?_⟩
      intro i
      simp only [stage_index_2]
      by_cases h1 : i = 0
      · subst h1
        simp
      · by_cases h2 : i = 1
        · subst h2
          simp
        · rw [if_neg h1, if_neg h2]
          obtain ⟨n, rfl⟩ : ∃ n : ℕ, i = n + 2 := ⟨i - 2, by omega⟩
          simp
  | trans h_arg_6980 h_arg_8736 ih₁ ih₂ =>
      obtain ⟨f₁, hf₁, hg₁⟩ := ih₁
      obtain ⟨f₂, hf₂, hg₂⟩ := ih₂
      refine ⟨fun i => f₁ (f₂ i), ?_, ?_⟩
      · intro i i' hii
        exact hf₂ (hf₁ hii)
      · intro i
        rw [hg₂ i]
        exact hg₁ (f₂ i)

theorem local_ideal_condition_perm (p : X ⟶ Spec (CommRingCat.of k))
    {E E' : List X.IdealSheafData} (h : E.Perm E') (x : X)
    (hE : local_ideal_sheaf_condition p E x) : local_ideal_sheaf_condition p E' x := by
  obtain ⟨f, hfinj, h_arg_13665⟩ := perm_exists_injective_reindex h
  obtain ⟨U, hxU, m, c, a, h1, h2, h3⟩ := hE.exists_siegel_combination_matrix
  have hflt : ∀ i, i < E'.length → f i < E.length := by
    intro i hi
    by_contra hcon
    have hnone : E[f i]? = none := List.getElem?_eq_none (by omega)
    have hg := h_arg_13665 i
    rw [hnone, List.getElem?_eq_getElem hi] at hg
    exact Option.some_ne_none _ hg
  have hlo_102 : ∀ (i : ℕ) (hi : i < E'.length), E'[i]'hi = E[f i]'(hflt i hi) := by
    intro i hi
    have hg := h_arg_13665 i
    rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (hflt i hi)] at hg
    exact Option.some.inj hg
  refine boundary_chart_criterion ⟨U, hxU, m, c, fun i => a (f i), ?_, ?_, ?_⟩
  · intro i hi j hj t hti integral_polynomial_relation_holds
    exact hfinj (h1 (f i) (hflt i hi) (f j) (hflt j hj) t hti integral_polynomial_relation_holds)
  · intro i hi ha
    rw [hlo_102 i hi]
    exact h2 (f i) (hflt i hi) ha
  · intro i hi t ht
    rw [hlo_102 i hi]
    exact h3 (f i) (hflt i hi) t ht

theorem ideal_sheaves_over_field_perm (p : X ⟶ Spec (CommRingCat.of k))
    {E E' : List X.IdealSheafData} (h : E.Perm E')
    (hE : ideal_sheaves_over_field p E) : ideal_sheaves_over_field p E' := by
  obtain ⟨eval2_smul_of_is_homogeneous, hpos⟩ := (boundary_condition_iff p E).mp hE
  exact (boundary_condition_iff p E').mpr
    ⟨fun D hD => eval2_smul_of_is_homogeneous D (h.mem_iff.mpr hD), fun x => local_ideal_condition_perm p h x (hpos x)⟩

private theorem perm_exists_bounded_reindex {α : Type*} {l l' : List α} (h_le_562 : l.Perm l') :
    ∃ g : ℕ → ℕ,
      (∀ i, i < l'.length → g i < l.length) ∧
      (∀ i, i < l'.length → l[g i]? = l'[i]?) ∧
      (∀ i i', i < l'.length → i' < l'.length → g i = g i' → i = i') := by
  induction h_le_562 with
  | nil =>
    refine ⟨id, fun i hi => ?_, fun i hi => ?_, fun i i' hi _ _ => ?_⟩
    · exact absurd hi (Nat.not_lt_zero i)
    · exact absurd hi (Nat.not_lt_zero i)
    · exact absurd hi (Nat.not_lt_zero i)
  | cons _x _hp ih =>
    obtain ⟨g, hg1, hg2, hg3⟩ := ih
    obtain ⟨G, hne_106, h_le_3485⟩ : ∃ G : ℕ → ℕ, G 0 = 0 ∧ ∀ j, G (j + 1) = g j + 1 := by
      refine ⟨fun i => if i = 0 then 0 else g (i - 1) + 1, by simp, fun j => ?_⟩
      simp
    refine ⟨G, fun i hi => ?_, fun i hi => ?_, fun i i' hi hi' he => ?_⟩
    · by_cases h0 : i = 0
      · subst h0
        rw [hne_106]
        simp only [List.length_cons]
        omega
      · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
        have h_ne_zero_181 := hg1 j (by simp only [List.length_cons] at hi; omega)
        rw [h_le_3485 j]
        simp only [List.length_cons]
        omega
    · by_cases h0 : i = 0
      · subst h0
        rw [hne_106, List.getElem?_cons_zero, List.getElem?_cons_zero]
      · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
        rw [h_le_3485 j, List.getElem?_cons_succ, List.getElem?_cons_succ]
        exact hg2 j (by simp only [List.length_cons] at hi; omega)
    · by_cases h0 : i = 0
      · by_cases h_loc_23187 : i' = 0
        · rw [h0, h_loc_23187]
        · obtain ⟨j', rfl⟩ : ∃ j', i' = j' + 1 := ⟨i' - 1, by omega⟩
          rw [h0, hne_106, h_le_3485 j'] at he
          omega
      · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
        by_cases h_loc_23187 : i' = 0
        · rw [h_loc_23187, hne_106, h_le_3485 j] at he
          omega
        · obtain ⟨j', rfl⟩ : ∃ j', i' = j' + 1 := ⟨i' - 1, by omega⟩
          rw [h_le_3485 j, h_le_3485 j'] at he
          have h_loc_15441 := hg3 j j' (by simp only [List.length_cons] at hi; omega)
            (by simp only [List.length_cons] at hi'; omega) (by omega)
          omega
  | swap _a _b h_arg_887 =>
    obtain ⟨G, hne_106, continuous_matrix_eq, h_le_3485⟩ :
        ∃ G : ℕ → ℕ, G 0 = 0 + 1 ∧ G (0 + 1) = 0 ∧ ∀ j, G (j + 1 + 1) = j + 1 + 1 := by
      refine ⟨fun i => if i = 0 then 1 else if i = 1 then 0 else i, by simp, by simp,
        fun j => ?_⟩
      simp
    have h_le_5658 : ∀ n, G (G n) = n := by
      intro n
      by_cases h0 : n = 0
      · subst h0
        rw [hne_106, continuous_matrix_eq]
      · by_cases h1 : n = 0 + 1
        · subst h1
          rw [continuous_matrix_eq, hne_106]
        · obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 + 1 := ⟨n - 2, by omega⟩
          rw [h_le_3485 j, h_le_3485 j]
    refine ⟨G, fun i hi => ?_, fun i hi => ?_, fun i i' hi hi' he => ?_⟩
    · by_cases h0 : i = 0
      · subst h0
        rw [hne_106]
        simp only [List.length_cons]
        omega
      · by_cases h1 : i = 0 + 1
        · subst h1
          rw [continuous_matrix_eq]
          simp only [List.length_cons]
          omega
        · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 + 1 := ⟨i - 2, by omega⟩
          simp only [List.length_cons] at hi
          rw [h_le_3485 j]
          simp only [List.length_cons]
          omega
    · by_cases h0 : i = 0
      · subst h0
        rw [hne_106, List.getElem?_cons_succ, List.getElem?_cons_zero,
          List.getElem?_cons_zero]
      · by_cases h1 : i = 0 + 1
        · subst h1
          rw [continuous_matrix_eq, List.getElem?_cons_zero, List.getElem?_cons_succ,
            List.getElem?_cons_zero]
        · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 + 1 := ⟨i - 2, by omega⟩
          rw [h_le_3485 j, List.getElem?_cons_succ, List.getElem?_cons_succ,
            List.getElem?_cons_succ, List.getElem?_cons_succ]
    · rw [← h_le_5658 i, he, h_le_5658 i']
  | trans h_arg_1512 h_arg_6322 ih₁ ih₂ =>
    obtain ⟨g₁, hA1, hA2, complex_derivative_eq⟩ := ih₁
    obtain ⟨g₂, hB1, submodule_independence, finite_module_eq⟩ := ih₂
    refine ⟨fun i => g₁ (g₂ i), fun i hi => ?_, fun i hi => ?_, fun i i' hi hi' he => ?_⟩
    · exact hA1 (g₂ i) (hB1 i hi)
    · exact (hA2 (g₂ i) (hB1 i hi)).trans (submodule_independence i hi)
    · exact finite_module_eq i i' hi hi' (complex_derivative_eq (g₂ i) (g₂ i') (hB1 i hi) (hB1 i' hi') he)

theorem boundary_resolution_condition_perm (p : X ⟶ Spec (CommRingCat.of k)) (Z : X.IdealSheafData)
    {E E' : List X.IdealSheafData} (h : E.Perm E')
    (int_109 : boundary_resolution_condition p Z E) : boundary_resolution_condition p Z E' := by
  obtain ⟨g, hg1, hg2, hg3⟩ := perm_exists_bounded_reindex h
  have heq : ∀ (i : ℕ) (hi : i < E'.length), E[g i]'(hg1 i hi) = E'[i]'hi := by
    intro i hi
    have hh := hg2 i hi
    rw [List.getElem?_eq_getElem (hg1 i hi), List.getElem?_eq_getElem hi] at hh
    exact Option.some.inj hh
  refine exists_etale_chart_on_support ?_
  intro x hx
  obtain ⟨U, hxU, m, c, a, S, h1, h2, h3, h4⟩ := int_109 x hx
  refine ⟨U, hxU, m, c, fun i => a (g i), S, ?_, ?_, ?_, h4⟩
  · intro i hi j hj t hti integral_polynomial_relation_holds
    exact hg3 i j hi hj (h1 (g i) (hg1 i hi) (g j) (hg1 j hj) t hti integral_polynomial_relation_holds)
  · intro i hi hnone
    rw [← heq i hi]
    exact h2 (g i) (hg1 i hi) hnone
  · intro i hi t hti
    rw [← heq i hi]
    exact h3 (g i) (hg1 i hi) t hti

end Perm

section Pushforward

variable {P : Scheme.{u}}

private theorem kernel_ideal_eq_app_kernel {A B : Scheme.{u}} (f : A ⟶ B) [QuasiCompact f]
    (V : B.affineOpens) :
    f.ker.ideal V = RingHom.ker (f.appLE (V : B.Opens) (f ⁻¹ᵁ (V : B.Opens)) le_rfl).hom := by
  simp only [Scheme.Hom.appLE_eq_app]
  simp

private theorem ker_app_le_congr {A B : Scheme.{u}} (f : A ⟶ B) (W : B.Opens)
    {V₁ V₂ : A.Opens} (h : V₁ = V₂) (e₁ : V₁ ≤ f ⁻¹ᵁ W) (e₂ : V₂ ≤ f ⁻¹ᵁ W) :
    RingHom.ker (f.appLE W V₁ e₁).hom = RingHom.ker (f.appLE W V₂ e₂).hom := by
  subst h
  rfl

theorem nested_ideal_eq_comap (H : P.IdealSheafData) (Z : H.subscheme.IdealSheafData)
    {U : P.Opens} (hU : IsAffineOpen U) :
    (Z.subschemeι ≫ H.subschemeι).ker.ideal ⟨U, hU⟩ =
      Ideal.comap (H.subschemeι.appLE U (H.subschemeι ⁻¹ᵁ U) le_rfl).hom
        (Z.ideal ⟨H.subschemeι ⁻¹ᵁ U, affine_preimage_subscheme H hU⟩) := by
  have h_loc_19686 : QuasiCompact Z.subschemeι := inferInstance
  have h_loc_10112 : QuasiCompact (Z.subschemeι ≫ H.subschemeι) := inferInstance
  have hopen : (Z.subschemeι ≫ H.subschemeι) ⁻¹ᵁ U
      = Z.subschemeι ⁻¹ᵁ (H.subschemeι ⁻¹ᵁ U) :=
    Scheme.Hom.comp_preimage ..
  have hle : Z.subschemeι ⁻¹ᵁ (H.subschemeι ⁻¹ᵁ U)
      ≤ (Z.subschemeι ≫ H.subschemeι) ⁻¹ᵁ U := le_of_eq hopen.symm
  have h1 : (Z.subschemeι ≫ H.subschemeι).ker.ideal ⟨U, hU⟩ =
      RingHom.ker ((Z.subschemeι ≫ H.subschemeι).appLE U
        (Z.subschemeι ⁻¹ᵁ (H.subschemeι ⁻¹ᵁ U)) hle).hom :=
    (kernel_ideal_eq_app_kernel (Z.subschemeι ≫ H.subschemeι) ⟨U, hU⟩).trans
      (ker_app_le_congr (Z.subschemeι ≫ H.subschemeι) U hopen le_rfl hle)
  have h2 : Z.ideal ⟨H.subschemeι ⁻¹ᵁ U, affine_preimage_subscheme H hU⟩ =
      RingHom.ker (Z.subschemeι.appLE (H.subschemeι ⁻¹ᵁ U)
        (Z.subschemeι ⁻¹ᵁ (H.subschemeι ⁻¹ᵁ U)) le_rfl).hom :=
    (congrArg (fun I : H.subscheme.IdealSheafData =>
        I.ideal ⟨H.subschemeι ⁻¹ᵁ U, affine_preimage_subscheme H hU⟩)
      (Scheme.IdealSheafData.ker_subschemeι Z)).symm.trans
      (kernel_ideal_eq_app_kernel Z.subschemeι
        ⟨H.subschemeι ⁻¹ᵁ U, affine_preimage_subscheme H hU⟩)
  have hcomp : H.subschemeι.appLE U (H.subschemeι ⁻¹ᵁ U) le_rfl ≫
      Z.subschemeι.appLE (H.subschemeι ⁻¹ᵁ U)
        (Z.subschemeι ⁻¹ᵁ (H.subschemeι ⁻¹ᵁ U)) le_rfl
      = (Z.subschemeι ≫ H.subschemeι).appLE U
        (Z.subschemeι ⁻¹ᵁ (H.subschemeι ⁻¹ᵁ U)) hle := by
    simp only [Scheme.Hom.appLE_comp_appLE]
  rw [h1, h2, ← hcomp, CommRingCat.hom_comp]
  ext x
  simp only [RingHom.mem_ker, Ideal.mem_comap, RingHom.comp_apply]

private theorem comp_app_apply {A B C : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C)
    (U : C.Opens) (x : Γ(C, U)) :
    ((f ≫ g).app U).hom x = (f.app (g ⁻¹ᵁ U)).hom ((g.app U).hom x) := rfl

private theorem subscheme_app_eq_zero {P : Scheme.{u}} (H : P.IdealSheafData)
    (U : P.affineOpens) (x : Γ(P, U.1)) (hx : x ∈ H.ideal U) :
    (H.subschemeι.app U.1).hom x = 0 := by
  have exists_ad_nilpotent_eigenvector_of_row_pairings : (H.subschemeι.app U.1).hom x
      = (H.subschemeObjIso U).inv.hom (Ideal.Quotient.mk (H.ideal U) x) :=
    congrArg (fun g => CommRingCat.Hom.hom g x) (Scheme.IdealSheafData.subschemeι_app H U)
  rw [exists_ad_nilpotent_eigenvector_of_row_pairings, Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]

theorem ideal_le_nested_ker (H : P.IdealSheafData) (Z : H.subscheme.IdealSheafData) :
    H ≤ (Z.subschemeι ≫ H.subschemeι).ker := by
  simp only [Scheme.Hom.ker]
  refine Scheme.IdealSheafData.le_ofIdeals_iff.mpr ?_
  intro U x hx
  simp only [RingHom.mem_ker]
  rw [comp_app_apply Z.subschemeι H.subschemeι U.1 x,
    subscheme_app_eq_zero H U x hx]
  exact map_zero _

variable {k : Type u} [Field k]

theorem coordinate_hyperplane_restriction (p : P ⟶ Spec (CommRingCat.of k)) (H : P.IdealSheafData)
    (Z : H.subscheme.IdealSheafData) {U : P.Opens} (hU : IsAffineOpen U) {n : ℕ}
    (c : EtaleCoordinateChart p U n) (j₀ : Fin n) (S : Finset (Fin n))
    (hH : restrict_ideal_sheaf H U = c.coordinate_stratum_ideal_1 {j₀})
    (int_109 : Z.ideal ⟨H.subschemeι ⁻¹ᵁ U, affine_preimage_subscheme H hU⟩ =
      Ideal.span
        ((fun j : Fin n =>
          (H.subschemeι.appLE U (H.subschemeι ⁻¹ᵁ U) le_rfl).hom (c.exists_geometric_bound_of_generators j)) ''
            (S : Set (Fin n)))) :
    (Z.subschemeι ≫ H.subschemeι).ker.ideal ⟨U, hU⟩ =
      Ideal.span (c.exists_geometric_bound_of_generators '' ((insert j₀ S : Finset (Fin n)) : Set (Fin n))) := by
  classical
  have happ : H.subschemeι.appLE U (H.subschemeι ⁻¹ᵁ U) le_rfl = H.subschemeι.app U := by
    rw [Scheme.Hom.appLE_eq_app]
  have hsurj : Function.Surjective (H.subschemeι.appLE U (H.subschemeι ⁻¹ᵁ U) le_rfl).hom := by
    rw [happ]
    exact Scheme.IdealSheafData.subschemeι_app_surjective H ⟨U, hU⟩
  have hcomap : Ideal.comap (H.subschemeι.appLE U (H.subschemeι ⁻¹ᵁ U) le_rfl).hom ⊥
      = H.ideal ⟨U, hU⟩ := by
    rw [happ, ← RingHom.ker_eq_comap_bot]
    exact Scheme.IdealSheafData.ker_subschemeι_app H ⟨U, hU⟩
  have h_loc_21825 : H.ideal ⟨U, hU⟩ = Ideal.span {c.exists_geometric_bound_of_generators j₀} := by
    rw [c.ideal_eq_span_coordinates hU H {j₀} hH, Finset.coe_singleton, Set.image_singleton]
  have key := nested_ideal_eq_comap H Z hU
  rw [int_109] at key
  have h_loc_2541 : ((fun j : Fin n =>
        (H.subschemeι.appLE U (H.subschemeι ⁻¹ᵁ U) le_rfl).hom (c.exists_geometric_bound_of_generators j)) ''
          (S : Set (Fin n)))
      = (H.subschemeι.appLE U (H.subschemeι ⁻¹ᵁ U) le_rfl).hom ''
          (c.exists_geometric_bound_of_generators '' (S : Set (Fin n))) :=
    (Set.image_image _ _ _).symm
  have is_unit_of_matrix_base_change : Ideal.map (H.subschemeι.appLE U (H.subschemeι ⁻¹ᵁ U) le_rfl).hom
        (Ideal.span (c.exists_geometric_bound_of_generators '' (S : Set (Fin n))))
      = Ideal.span ((H.subschemeι.appLE U (H.subschemeι ⁻¹ᵁ U) le_rfl).hom ''
          (c.exists_geometric_bound_of_generators '' (S : Set (Fin n)))) :=
    Ideal.map_span _ _
  rw [key, h_loc_2541, ← is_unit_of_matrix_base_change, Ideal.comap_map_of_surjective _ hsurj, hcomap, h_loc_21825,
    Finset.coe_insert, Set.image_insert_eq, Ideal.span_insert]
  exact le_antisymm (sup_le le_sup_right le_sup_left) (sup_le le_sup_right le_sup_left)

end Pushforward

section uniform_derivation_property

variable {X : Scheme.{u}} {k : Type u} [Field k]

theorem chart_dimension_unique (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType p] {U : X.Opens} (hU : IsAffineOpen U) (x : X)
    (hx : x ∈ U) {m m' : ℕ} (c : EtaleCoordinateChart p U m) (c' : EtaleCoordinateChart p U m') : m = m' := by
  let h_loc_6061 : Algebra k Γ(X, U) := sections_algebra k p U
  let h_loc_16102 : Algebra (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U) := c.algebra
  let h_loc_524 : Algebra (MvPolynomial (ULift.{u} (Fin m')) k) Γ(X, U) := c'.algebra
  have h_loc_18003 : IsScalarTower k (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U) :=
    c.etale_chart_is_scalar_tower
  have h_loc_19821 : IsScalarTower k (MvPolynomial (ULift.{u} (Fin m')) k) Γ(X, U) :=
    c'.etale_chart_is_scalar_tower
  have h_loc_15593 : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U) :=
    c.formally_etale_of_affine_chart hU
  have h_loc_6828 : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin m')) k) Γ(X, U) :=
    c'.formally_etale_of_affine_chart hU
  have h_loc_4018 : Nontrivial Γ(X, U) :=
    RingHom.domain_nontrivial (X.presheaf.germ U x hx).hom
  have h1 : Module.finrank Γ(X, U) (KaehlerDifferential k Γ(X, U))
      = Fintype.card (ULift.{u} (Fin m)) :=
    Module.finrank_eq_card_basis (PolynomialGeometry.kaehler_differential_basis k (ULift.{u} (Fin m)) Γ(X, U))
  have h2 : Module.finrank Γ(X, U) (KaehlerDifferential k Γ(X, U))
      = Fintype.card (ULift.{u} (Fin m')) :=
    Module.finrank_eq_card_basis (PolynomialGeometry.kaehler_differential_basis k (ULift.{u} (Fin m')) Γ(X, U))
  have h3 : Fintype.card (ULift.{u} (Fin m)) = Fintype.card (ULift.{u} (Fin m')) :=
    h1.symm.trans h2
  simpa using h3

end uniform_derivation_property

section h_arg_3983

variable {P : Scheme.{u}} {k : Type u} [Field k]

theorem restrict_chart_hypersurface (p : P ⟶ Spec (CommRingCat.of k))
    (H : P.IdealSheafData)
    [AlgebraicGeometry.LocallyOfFiniteType (H.subschemeι ≫ p)]
    {U : P.Opens} (hU : IsAffineOpen U) {n : ℕ} (c : EtaleCoordinateChart p U n) (j₁ : Fin n)
    (hH : restrict_ideal_sheaf H U = c.coordinate_stratum_ideal_1 {j₁})
    {V : H.subscheme.Opens} (_hV : IsAffineOpen V) {m' : ℕ}
    (c' : EtaleCoordinateChart (H.subschemeι ≫ p) V m')
    (y : H.subscheme) (hyU : y ∈ H.subschemeι ⁻¹ᵁ U) (hyV : y ∈ V) :
    m' + 1 = n := by
  have h_mem_1144 : y ∈ (H.subschemeι ⁻¹ᵁ U) ⊓ V := ⟨hyU, hyV⟩
  obtain ⟨W, h_loc_281, h_loc_1835, h_le_5096⟩ :=
    TopologicalSpace.Opens.isBasis_iff_nbhd.mp H.subscheme.isBasis_affineOpens h_mem_1144
  have hW : IsAffineOpen W := h_loc_281
  have h_le_3549 : W ≤ H.subschemeι ⁻¹ᵁ U := le_trans h_le_5096 inf_le_left
  have h_loc_10168 : W ≤ V := le_trans h_le_5096 inf_le_right
  have key := chart_dimension_unique (H.subschemeι ≫ p) hW y h_loc_1835
    ((c.restrict_etale_chart hU H {j₁} hH).exists_algebraically_closed_lift h_le_3549) (c'.exists_algebraically_closed_lift h_loc_10168)
  have hcard : ({j₁} : Finset (Fin n)).card = 1 := Finset.card_singleton j₁
  have hlt : (j₁ : ℕ) < n := j₁.isLt
  omega

def subscheme_boundary_condition (p : P ⟶ Spec (CommRingCat.of k)) (H : P.IdealSheafData)
    (N : List P.IdealSheafData) (Z : H.subscheme.IdealSheafData) : Prop :=
  ∀ x ∈ (Z.subschemeι ≫ H.subschemeι).ker.support,
    ∃ (U : P.Opens) (hU : IsAffineOpen U) (_ : x ∈ U) (n : ℕ) (c : EtaleCoordinateChart p U n)
      (j₀ : Fin n) (scaled_pair_sum : ℕ → Option (Fin n)) (S : Finset (Fin n)),
      restrict_ideal_sheaf H U = c.coordinate_stratum_ideal_1 {j₀} ∧
      (∀ i, ∀ hi : i < N.length, scaled_pair_sum i = none → restrict_ideal_sheaf (N[i]'hi) U = ⊤) ∧
      (∀ i, ∀ hi : i < N.length, ∀ j : Fin n, scaled_pair_sum i = some j →
        restrict_ideal_sheaf (N[i]'hi) U = c.coordinate_stratum_ideal_1 {j}) ∧
      (∀ i i' : ℕ, i < N.length → i' < N.length → ∀ j : Fin n,
        scaled_pair_sum i = some j → scaled_pair_sum i' = some j → i = i') ∧
      Z.ideal ⟨H.subschemeι ⁻¹ᵁ U, affine_preimage_subscheme H hU⟩ =
        Ideal.span
          ((fun j : Fin n =>
            (H.subschemeι.appLE U (H.subschemeι ⁻¹ᵁ U) le_rfl).hom (c.exists_geometric_bound_of_generators j)) ''
              (S : Set (Fin n)))

private theorem presheaf_map_comp_assoc {X₁ : Scheme.{u}} {R : CommRingCat.{u}}
    {A B C : (X₁.Opens)ᵒᵖ} (h : R ⟶ X₁.presheaf.obj A) (g₁ : A ⟶ B) (g₂ : B ⟶ C) (g₃ : A ⟶ C) :
    (h ≫ X₁.presheaf.map g₁) ≫ X₁.presheaf.map g₂ = h ≫ X₁.presheaf.map g₃ := by
  rw [Category.assoc, ← Functor.map_comp, X₁.presheaf_map_congr_2 (g₁ ≫ g₂) g₃]

private theorem app_le_eq_comp_restrict {X₁ Y₁ : Scheme.{u}} (f : X₁ ⟶ Y₁) (U : Y₁.Opens)
    {A B : X₁.Opens} (e : A ≤ f ⁻¹ᵁ U) (e' : B ≤ f ⁻¹ᵁ U) (hAB : A ≤ B) :
    f.appLE U A e = f.appLE U B e' ≫ X₁.presheaf.map (homOfLE hAB).op := by
  have h1 : f.appLE U A e = f.app U ≫ X₁.presheaf.map (homOfLE e).op := rfl
  have h2 : f.appLE U B e' = f.app U ≫ X₁.presheaf.map (homOfLE e').op := rfl
  rw [h1, h2]
  exact (presheaf_map_comp_assoc (f.app U) (homOfLE e').op (homOfLE hAB).op (homOfLE e).op).symm

private theorem open_immersion_app_le_top {X₁ : Scheme.{u}} (V : X₁.Opens)
    (e : (⊤ : (V.toScheme).Opens) ≤ V.ι ⁻¹ᵁ V) :
    V.ι.appLE V ⊤ e = V.topIso.inv := by
  simp
  exact X₁.presheaf_map_congr_2 _ _

private theorem open_app_le_top_iso {X₁ Y₁ : Scheme.{u}} (V : X₁.Opens)
    (g : V.toScheme ⟶ Y₁) {W : V.toScheme.Opens} (e1 : W ≤ V.ι ⁻¹ᵁ V)
    (e2 : W ≤ g ⁻¹ᵁ (⊤ : Y₁.Opens)) (x : Γ(Y₁, ⊤)) :
    (V.ι.appLE V W e1).hom (V.topIso.hom.hom (g.appTop.hom x))
      = (g.appLE ⊤ W e2).hom x := by
  have htop : (⊤ : V.toScheme.Opens) ≤ V.ι ⁻¹ᵁ V := by
    intro y _
    exact y.2
  have ha : V.ι.appLE V W e1
      = V.topIso.inv ≫ V.toScheme.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op := by
    rw [app_le_eq_comp_restrict V.ι V e1 htop le_top, open_immersion_app_le_top V htop]
  have hb : g.appLE (⊤ : Y₁.Opens) W e2
      = g.appTop ≫ V.toScheme.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op := by
    have h1 : g.appLE (⊤ : Y₁.Opens) W e2
        = g.appTop ≫ V.toScheme.presheaf.map (homOfLE e2).op := rfl
    rw [h1]
    exact congrArg (fun z => g.appTop ≫ z) (V.toScheme.presheaf_map_congr_2 _ _)
  rw [ha, hb]
  simp only [CommRingCat.hom_comp, RingHom.comp_apply]
  rw [Iso.hom_inv_id_apply]

private theorem ideal_of_top_sections {Y : Scheme.{u}} [IsAffine Y] (J : Ideal Γ(Y, ⊤)) :
    (Scheme.IdealSheafData.ofIdealTop J).ideal ⟨⊤, isAffineOpen_top Y⟩ = J := by
  simp

private theorem coordinate_app_le {X₁ : Scheme.{u}} {K : Type u} [Field K]
    {q : X₁ ⟶ Spec (CommRingCat.of K)} {U : X₁.Opens} {m : ℕ} (c : EtaleCoordinateChart q U m)
    {W : U.toScheme.Opens} (e1 : W ≤ U.ι ⁻¹ᵁ U)
    (e2 : W ≤ c.map ⁻¹ᵁ (⊤ : (coordinate_space K m).Opens)) (j : Fin m) :
    (U.ι.appLE U W e1).hom (c.exists_geometric_bound_of_generators j)
      = (c.map.appLE ⊤ W e2).hom
          (AffineSpace.coord (Spec (CommRingCat.of K)) (ULift.up j : ULift.{u} (Fin m))) := by
  rw [EtaleCoordinateChart.chart_coordinate_eq_pullback]
  exact open_app_le_top_iso U c.map e1 e2 _

private theorem coordinate_ideal_span_restriction {X₁ : Scheme.{u}} {K : Type u}
    [Field K] {q : X₁ ⟶ Spec (CommRingCat.of K)} {U : X₁.Opens} {m : ℕ}
    (c : EtaleCoordinateChart q U m) (hU : IsAffineOpen U) (I : X₁.IdealSheafData) (S : Finset (Fin m))
    (h : I.ideal ⟨U, hU⟩ = Ideal.span (c.exists_geometric_bound_of_generators '' (S : Set (Fin m)))) :
    restrict_ideal_sheaf I U = c.coordinate_stratum_ideal_1 S := by
  have h_loc_3426 : IsAffine (coordinate_space K m) := inferInstance
  have h_loc_18213 : (coordinate_ideal_sheaf K m S).ideal ⟨⊤, isAffineOpen_top (coordinate_space K m)⟩
      = Ideal.span ((fun i : Fin m =>
          AffineSpace.coord (Spec (CommRingCat.of K)) (ULift.up i)) '' (S : Set (Fin m))) := by
    rw [affine_coordinate_span]
    exact ideal_of_top_sections _
  refine Scheme.IdealSheafData.ext (funext ?_)
  intro W
  have htop : (⊤ : U.toScheme.Opens) ≤ U.ι ⁻¹ᵁ U := by
    intro y _
    exact y.2
  have hlo_145 : (W.1 : U.toScheme.Opens) ≤ U.ι ⁻¹ᵁ U := le_trans le_top htop
  have h_exists_196 : (W.1 : U.toScheme.Opens) ≤ c.map ⁻¹ᵁ (⊤ : (coordinate_space K m).Opens) := by
    intro y _
    trivial
  show (I.comap U.ι).ideal W = ((coordinate_ideal_sheaf K m S).comap c.map).ideal W
  rw [I.comap_ideal_affine U.ι ⟨U, hU⟩ W hlo_145,
    (coordinate_ideal_sheaf K m S).comap_ideal_affine c.map
      ⟨⊤, isAffineOpen_top (coordinate_space K m)⟩ W h_exists_196,
    h, h_loc_18213, Ideal.map_span, Ideal.map_span, ← Set.image_comp, ← Set.image_comp]
  refine congrArg Ideal.span (Set.image_congr fun j _ => ?_)
  exact coordinate_app_le c hlo_145 h_exists_196 j

theorem boundary_resolution_of_composite_kernel (p : P ⟶ Spec (CommRingCat.of k))
    (H : P.IdealSheafData) (N : List P.IdealSheafData) (Z : H.subscheme.IdealSheafData)
    (hlo_122 : subscheme_boundary_condition p H N Z) :
    boundary_resolution_condition p (Z.subschemeι ≫ H.subschemeι).ker N := by
  refine exists_etale_chart_on_support ?_
  intro x hx
  obtain ⟨U, hU, hxU, n, c, j₀, scaled_pair_sum, S, h1, h2, h3, h4, h5⟩ := hlo_122 x hx
  refine ⟨U, hxU, n, c, scaled_pair_sum, insert j₀ S, ?_, h2, h3, ?_⟩
  · intro i hi j hj t hti integral_polynomial_relation_holds
    exact h4 i j hi hj t hti integral_polynomial_relation_holds
  · exact coordinate_ideal_span_restriction c hU _ (insert j₀ S)
      (coordinate_hyperplane_restriction p H Z hU c j₀ S h1 h5)

private theorem ideal_ne_top_of_mem_support {Y : Scheme.{u}} (I : Y.IdealSheafData) {V : Y.Opens}
    (hV : IsAffineOpen V) {x : Y} (hxV : x ∈ V) (hx : x ∈ I.support) :
    I.ideal ⟨V, hV⟩ ≠ ⊤ := by
  obtain ⟨y, hy⟩ : ∃ y : I.subscheme, I.subschemeι.base y = x := by
    have hxs : x ∈ (I.support : Set Y) := hx
    have hxr : x ∈ Set.range I.subschemeι.base := by simpa using hxs
    exact hxr
  have hyV : y ∈ I.subschemeι ⁻¹ᵁ V := by
    show I.subschemeι.base y ∈ V
    rw [hy]
    exact hxV
  have hnt : Nontrivial Γ(I.subscheme, I.subschemeι ⁻¹ᵁ V) :=
    RingHom.domain_nontrivial (I.subscheme.presheaf.germ (I.subschemeι ⁻¹ᵁ V) y hyV).hom
  intro htop
  have exists_det_difference_representation : RingHom.ker (I.subschemeι.app V).hom = I.ideal ⟨V, hV⟩ :=
    Scheme.IdealSheafData.ker_subschemeι_app I ⟨V, hV⟩
  have h_mem_1612 : (1 : Γ(Y, V)) ∈ RingHom.ker (I.subschemeι.app V).hom := by
    rw [exists_det_difference_representation, htop]
    exact Submodule.mem_top
  have house_zero_2 : (1 : Γ(I.subscheme, I.subschemeι ⁻¹ᵁ V)) = 0 := by
    have h' := RingHom.mem_ker.mp h_mem_1612
    rwa [map_one] at h'
  exact one_ne_zero house_zero_2

private theorem ideal_eq_top_of_restrict_eq_top {Y : Scheme.{u}} (I : Y.IdealSheafData)
    {V : Y.Opens} (hV : IsAffineOpen V) (h : restrict_ideal_sheaf I V = ⊤) :
    I.ideal ⟨V, hV⟩ = ⊤ := by
  have h_loc_11180 : IsAffine V.toScheme := hV
  have htop : (⊤ : V.toScheme.Opens) ≤ V.ι ⁻¹ᵁ V := by
    intro y _
    exact y.2
  have key := I.comap_ideal_affine V.ι ⟨V, hV⟩ ⟨⊤, isAffineOpen_top V.toScheme⟩ htop
  rw [open_immersion_app_le_top V htop] at key
  have h' : I.comap V.ι = ⊤ := h
  rw [h'] at key
  have h0 : ((⊤ : V.toScheme.IdealSheafData).ideal ⟨⊤, isAffineOpen_top V.toScheme⟩) = ⊤ := by
    simp
  rw [h0] at key
  rw [Ideal.eq_top_iff_one]
  have bounded_field_representation_one : (1 : Γ(V.toScheme, ⊤)) ∈ Ideal.map V.topIso.inv.hom (I.ideal ⟨V, hV⟩) := by
    rw [← key]
    exact Submodule.mem_top
  have hsurj : Function.Surjective V.topIso.inv.hom :=
    V.topIso.symm.commRingCatIsoToRingEquiv.surjective
  have hinj : Function.Injective V.topIso.inv.hom :=
    V.topIso.symm.commRingCatIsoToRingEquiv.injective
  obtain ⟨a, haI, period_pairing_add_left_1⟩ :=
    (Ideal.mem_map_iff_of_surjective _ hsurj).mp bounded_field_representation_one
  have harnack_imaginary_part : a = 1 := hinj (by rw [period_pairing_add_left_1, map_one])
  exact harnack_imaginary_part ▸ haI

private theorem restrict_eq_top_of_le {Y : Scheme.{u}} (I : Y.IdealSheafData) {U V : Y.Opens}
    (hVU : V ≤ U) (h : restrict_ideal_sheaf I U = ⊤) : restrict_ideal_sheaf I V = ⊤ := by
  have e1 : I.comap V.ι = (I.comap U.ι).comap (Y.homOfLE hVU) := by
    rw [← Scheme.IdealSheafData.comap_comp, Scheme.homOfLE_ι]
  have h' : I.comap U.ι = ⊤ := h
  show I.comap V.ι = ⊤
  rw [e1, h']
  simp

private theorem coordinate_stratum_of_restriction {X₁ : Scheme.{u}} {K : Type u} [Field K]
    {q : X₁ ⟶ Spec (CommRingCat.of K)} {U V : X₁.Opens} (hVU : V ≤ U) {m : ℕ}
    (c : EtaleCoordinateChart q U m) (I : X₁.IdealSheafData) (S : Finset (Fin m))
    (h : restrict_ideal_sheaf I U = c.coordinate_stratum_ideal_1 S) :
    restrict_ideal_sheaf I V = (c.exists_algebraically_closed_lift hVU).coordinate_stratum_ideal_1 S := by
  have h' : I.comap U.ι = (coordinate_ideal_sheaf K m S).comap c.map := by
    rw [← restrict_ideal_sheaf_eq_comap_1, h, EtaleCoordinateChart.coordinate_ideal_eq_comap]
  rw [restrict_ideal_sheaf_eq_comap_1, EtaleCoordinateChart.coordinate_ideal_eq_comap, EtaleCoordinateChart.restrict_scalars_map_matrix,
    Scheme.IdealSheafData.comap_comp, ← h', ← Scheme.IdealSheafData.comap_comp,
    Scheme.homOfLE_ι]

private theorem mem_span_var_of_mul_mem {σ : Type u} {K : Type u} [Field K]
    {j s : σ} (hjs : j ≠ s) (r : MvPolynomial σ K)
    (hr : MvPolynomial.X s * r ∈ Ideal.span {(MvPolynomial.X j : MvPolynomial σ K)}) :
    r ∈ Ideal.span {(MvPolynomial.X j : MvPolynomial σ K)} := by
  classical
  obtain ⟨ψ, h_loc_5758, h_arg_1307, h_loc_10195⟩ : ∃ ψ : MvPolynomial σ K →+* MvPolynomial σ K,
      (∀ a : K, ψ (MvPolynomial.C a) = MvPolynomial.C a) ∧
        ψ (MvPolynomial.X j) = 0 ∧
        ∀ i : σ, i ≠ j → ψ (MvPolynomial.X i) = MvPolynomial.X i := by
    refine ⟨MvPolynomial.eval₂Hom (MvPolynomial.C : K →+* MvPolynomial σ K)
        (fun i : σ => if i = j then (0 : MvPolynomial σ K) else MvPolynomial.X i), ?_, ?_, ?_⟩
    · intro a
      simp
    · simp
    · intro i hi
      simp [hi]
  have h_loc_2776 : (MvPolynomial.X j : MvPolynomial σ K)
      ∈ Ideal.span {(MvPolynomial.X j : MvPolynomial σ K)} := Ideal.mem_span_singleton_self _
  have key : (Ideal.Quotient.mk (Ideal.span {(MvPolynomial.X j : MvPolynomial σ K)})).comp ψ
      = Ideal.Quotient.mk (Ideal.span {(MvPolynomial.X j : MvPolynomial σ K)}) := by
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
  have hXs : (MvPolynomial.X s : MvPolynomial σ K) ≠ 0 := MvPolynomial.X_ne_zero _
  have h_loc_4689 : ψ r = 0 := by
    rcases mul_eq_zero.mp h0 with h | h
    · exact absurd h hXs
    · exact h
  have h3 := DFunLike.congr_fun key r
  rw [RingHom.comp_apply, h_loc_4689, map_zero] at h3
  exact Ideal.Quotient.eq_zero_iff_mem.mp h3.symm

private theorem var_mul_cancel_quotient {σ : Type u} {K : Type u} [Field K] {j s : σ} (hjs : j ≠ s)
    (a b : MvPolynomial σ K ⧸ Ideal.span {(MvPolynomial.X j : MvPolynomial σ K)})
    (h : (Ideal.Quotient.mk (Ideal.span {(MvPolynomial.X j : MvPolynomial σ K)}))
            (MvPolynomial.X s) * a
        = (Ideal.Quotient.mk (Ideal.span {(MvPolynomial.X j : MvPolynomial σ K)}))
            (MvPolynomial.X s) * b) : a = b := by
  obtain ⟨a', rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨b', rfl⟩ := Ideal.Quotient.mk_surjective b
  rw [← map_mul, ← map_mul, Ideal.Quotient.eq, ← mul_sub] at h
  exact Ideal.Quotient.eq.mpr (mem_span_var_of_mul_mem hjs (a' - b') h)

private theorem mem_ideal_of_regular_mul {IntegralFieldRealization A : Type u} [CommRing IntegralFieldRealization] [CommRing A]
    {f : IntegralFieldRealization →+* A} (hf : f.Etale) (I : Ideal IntegralFieldRealization) (w : IntegralFieldRealization)
    (hw : ∀ a b : IntegralFieldRealization ⧸ I,
      (Ideal.Quotient.mk I) w * a = (Ideal.Quotient.mk I) w * b → a = b)
    (x : A) (hx : f w * x ∈ Ideal.map f I) : x ∈ Ideal.map f I := by
  have hg : (Ideal.quotientMap (Ideal.map f I) f Ideal.le_comap_map).Etale :=
    etale_quotient_map hf I
  have hy : (Ideal.quotientMap (Ideal.map f I) f Ideal.le_comap_map)
        ((Ideal.Quotient.mk I) w) * (Ideal.Quotient.mk (Ideal.map f I)) x = 0 := by
    rw [Ideal.quotientMap_mk, ← map_mul]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hx
  let h_loc_9453 : Algebra (IntegralFieldRealization ⧸ I) (A ⧸ Ideal.map f I) :=
    (Ideal.quotientMap (Ideal.map f I) f Ideal.le_comap_map).toAlgebra
  have h_loc_8578 : Algebra.Etale (IntegralFieldRealization ⧸ I) (A ⧸ Ideal.map f I) := hg
  have h_loc_6504 : Module.Flat (IntegralFieldRealization ⧸ I) (A ⧸ Ideal.map f I) := inferInstance
  have hreg : IsSMulRegular (IntegralFieldRealization ⧸ I) ((Ideal.Quotient.mk I) w) := fun a b h => hw a b h
  have h_loc_19409 : IsSMulRegular (A ⧸ Ideal.map f I) ((Ideal.Quotient.mk I) w) := hreg.of_flat
  have aeval_smul_of_homogeneous_2 : (Ideal.Quotient.mk I) w • (Ideal.Quotient.mk (Ideal.map f I)) x
      = (Ideal.Quotient.mk I) w • (0 : A ⧸ Ideal.map f I) := by
    rw [smul_zero]
    exact hy
  exact Ideal.Quotient.eq_zero_iff_mem.mp (h_loc_19409 aeval_smul_of_homogeneous_2)

private theorem coordinate_span_eq_top {X₁ : Scheme.{u}} {K : Type u} [Field K]
    {q : X₁ ⟶ Spec (CommRingCat.of K)} {V : X₁.Opens} (hV : IsAffineOpen V) {m : ℕ}
    (c : EtaleCoordinateChart q V m) {j s : Fin m} (hjs : j ≠ s)
    (hmem : c.exists_geometric_bound_of_generators s ∈ Ideal.span {c.exists_geometric_bound_of_generators j}) :
    Ideal.span {c.exists_geometric_bound_of_generators j} = (⊤ : Ideal Γ(X₁, V)) := by
  classical
  have h_loc_21740 : Ideal.map c.blowup_chart_map
      (Ideal.span {(MvPolynomial.X (ULift.up j) : MvPolynomial (ULift.{u} (Fin m)) K)})
      = Ideal.span {c.exists_geometric_bound_of_generators j} := by
    rw [Ideal.map_span, Set.image_singleton, c.chart_eval_variable]
  have h_loc_21321 : (ULift.up j : ULift.{u} (Fin m)) ≠ ULift.up s := by
    intro h
    exact hjs (congrArg ULift.down h)
  have hu : ∀ a b : MvPolynomial (ULift.{u} (Fin m)) K ⧸
        Ideal.span {(MvPolynomial.X (ULift.up j) : MvPolynomial (ULift.{u} (Fin m)) K)},
      (Ideal.Quotient.mk
          (Ideal.span {(MvPolynomial.X (ULift.up j) : MvPolynomial (ULift.{u} (Fin m)) K)}))
          (MvPolynomial.X (ULift.up s)) * a
        = (Ideal.Quotient.mk
          (Ideal.span {(MvPolynomial.X (ULift.up j) : MvPolynomial (ULift.{u} (Fin m)) K)}))
          (MvPolynomial.X (ULift.up s)) * b → a = b :=
    fun a b h => var_mul_cancel_quotient h_loc_21321 a b h
  have hx' : c.blowup_chart_map (MvPolynomial.X (ULift.up s)) * 1
      ∈ Ideal.map c.blowup_chart_map
        (Ideal.span {(MvPolynomial.X (ULift.up j) : MvPolynomial (ULift.{u} (Fin m)) K)}) := by
    rw [h_loc_21740, c.chart_eval_variable, mul_one]
    exact hmem
  have hfin := mem_ideal_of_regular_mul (c.blowup_chart_map_etale hV)
    (Ideal.span {(MvPolynomial.X (ULift.up j) : MvPolynomial (ULift.{u} (Fin m)) K)})
    (MvPolynomial.X (ULift.up s)) hu 1 hx'
  rw [h_loc_21740] at hfin
  exact (Ideal.eq_top_iff_one _).mpr hfin

theorem boundary_resolution_of_restriction [CharZero k] (p : P ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] (H : P.IdealSheafData) (N : List P.IdealSheafData)
    (Z : H.subscheme.IdealSheafData)
    (hN : ideal_sheaves_over_field p (H :: N))
    (h_arg_13124 : boundary_resolution_condition (H.subschemeι ≫ p) Z (N.map fun D => D.comap H.subschemeι))
    (hlo_122 : subscheme_boundary_condition p H N Z) :
    boundary_resolution_condition p (Z.subschemeι ≫ H.subschemeι).ker (H :: N) := by
  classical
  refine exists_etale_chart_on_support ?_
  intro x hx
  obtain ⟨U, hU, hxU, n, c, j₀, scaled_pair_sum, S, h1, h2, h3, h4, h5⟩ := hlo_122 x hx
  obtain ⟨-, h_le_1119⟩ := (boundary_condition_iff p (H :: N)).mp hN
  have h_loc_2385 : ∀ i : ℕ, i < N.length → scaled_pair_sum i ≠ some j₀ := by
    intro i hi h_arg_11747
    obtain ⟨U', h_loc_4638, m', c', a', h_inj_67, h_loc_18803, h_arg_13223⟩ := (h_le_1119 x).exists_siegel_combination_matrix
    obtain ⟨V, h_le_2148, hxV, h_loc_13353⟩ :=
      TopologicalSpace.Opens.isBasis_iff_nbhd.mp P.isBasis_affineOpens
        (show x ∈ U ⊓ U' from ⟨hxU, h_loc_4638⟩)
    have hV : IsAffineOpen V := h_le_2148
    have hVU : V ≤ U := le_trans h_loc_13353 inf_le_left
    have hVU' : V ≤ U' := le_trans h_loc_13353 inf_le_right
    have h_loc_21623 : restrict_ideal_sheaf (N[i]'hi) U = restrict_ideal_sheaf H U := by
      rw [h3 i hi j₀ h_arg_11747, h1]
    have h_loc_3822 : restrict_ideal_sheaf (N[i]'hi) V = restrict_ideal_sheaf H V :=
      restrict_eq_of_le_1 hVU h_loc_21623
    have h_loc_1715 : (Z.subschemeι ≫ H.subschemeι).ker.ideal ⟨V, hV⟩ ≠ ⊤ :=
      ideal_ne_top_of_mem_support _ hV hxV hx
    have h_loc_6127 : H.ideal ⟨V, hV⟩ ≠ ⊤ := by
      intro htop
      have hle := ideal_le_nested_ker H Z ⟨V, hV⟩
      rw [htop] at hle
      exact h_loc_1715 (top_le_iff.mp hle)
    have hlen0 : 0 < (H :: N).length := by simp
    have h_lt_1141 : i + 1 < (H :: N).length := by simpa using hi
    cases pri_108 : a' 0 with
    | none =>
      have h_loc_22136 : restrict_ideal_sheaf H U' = ⊤ := by simpa using h_loc_18803 0 hlen0 pri_108
      exact h_loc_6127 (ideal_eq_top_of_restrict_eq_top H hV
        (restrict_eq_top_of_le H hVU' h_loc_22136))
    | some t₀ =>
      cases h_le_7799 : a' (i + 1) with
      | none =>
        have h_loc_9300 : restrict_ideal_sheaf (N[i]'hi) U' = ⊤ := by
          simpa using h_loc_18803 (i + 1) h_lt_1141 h_le_7799
        have h_ne_50 : restrict_ideal_sheaf (N[i]'hi) V = ⊤ := restrict_eq_top_of_le _ hVU' h_loc_9300
        rw [h_loc_3822] at h_ne_50
        exact h_loc_6127 (ideal_eq_top_of_restrict_eq_top H hV h_ne_50)
      | some t₁ =>
        have eva_108 : t₀ ≠ t₁ := by
          intro h_loc_3433
          have h_loc_19828 := h_inj_67 0 hlen0 (i + 1) h_lt_1141 t₀ pri_108 (by rw [h_le_7799, h_loc_3433])
          exact absurd h_loc_19828 (by omega)
        have h_loc_6478 : restrict_ideal_sheaf H U' = c'.coordinate_stratum_ideal_1 {t₀} := by
          simpa using h_arg_13223 0 hlen0 t₀ pri_108
        have h_loc_8639 : restrict_ideal_sheaf (N[i]'hi) U' = c'.coordinate_stratum_ideal_1 {t₁} := by
          simpa using h_arg_13223 (i + 1) h_lt_1141 t₁ h_le_7799
        have h_loc_3076 : restrict_ideal_sheaf H V = (c'.exists_algebraically_closed_lift hVU').coordinate_stratum_ideal_1 {t₀} :=
          coordinate_stratum_of_restriction hVU' c' H {t₀} h_loc_6478
        have h_loc_4817 : restrict_ideal_sheaf H V = (c'.exists_algebraically_closed_lift hVU').coordinate_stratum_ideal_1 {t₁} := by
          rw [← h_loc_3822]
          exact coordinate_stratum_of_restriction hVU' c' (N[i]'hi) {t₁} h_loc_8639
        have hA : H.ideal ⟨V, hV⟩ = Ideal.span {(c'.exists_algebraically_closed_lift hVU').exists_geometric_bound_of_generators t₀} := by
          simpa using (c'.exists_algebraically_closed_lift hVU').ideal_eq_span_coordinates hV H {t₀} h_loc_3076
        have hB : H.ideal ⟨V, hV⟩ = Ideal.span {(c'.exists_algebraically_closed_lift hVU').exists_geometric_bound_of_generators t₁} := by
          simpa using (c'.exists_algebraically_closed_lift hVU').ideal_eq_span_coordinates hV H {t₁} h_loc_4817
        have hmem : (c'.exists_algebraically_closed_lift hVU').exists_geometric_bound_of_generators t₁
            ∈ Ideal.span {(c'.exists_algebraically_closed_lift hVU').exists_geometric_bound_of_generators t₀} := by
          rw [← hA, hB]
          exact Ideal.mem_span_singleton_self _
        exact h_loc_6127 (hA.trans (coordinate_span_eq_top hV (c'.exists_algebraically_closed_lift hVU') eva_108 hmem))
  obtain ⟨a, ha0, is_unit_of_invertible_change⟩ : ∃ a : ℕ → Option (Fin n), a 0 = some j₀ ∧ ∀ i, a (i + 1) = scaled_pair_sum i :=
    ⟨fun i => if i = 0 then some j₀ else scaled_pair_sum (i - 1), if_pos rfl, fun i => by
      show (if i + 1 = 0 then some j₀ else scaled_pair_sum (i + 1 - 1)) = scaled_pair_sum i
      rw [if_neg (by omega : ¬ (i + 1 = 0)), Nat.add_sub_cancel]⟩
  refine ⟨U, hxU, n, c, a, insert j₀ S, ?_, ?_, ?_, ?_⟩
  · intro i hi j hj t hti integral_polynomial_relation_holds
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j' =>
        have heq : j₀ = t := by
          rw [ha0] at hti
          exact Option.some.inj hti
        rw [is_unit_of_invertible_change j'] at integral_polynomial_relation_holds
        rw [← heq] at integral_polynomial_relation_holds
        exact absurd integral_polynomial_relation_holds (h_loc_2385 j' (by simpa using hj))
    | succ i' =>
      cases j with
      | zero =>
        have heq : j₀ = t := by
          rw [ha0] at integral_polynomial_relation_holds
          exact Option.some.inj integral_polynomial_relation_holds
        rw [is_unit_of_invertible_change i'] at hti
        rw [← heq] at hti
        exact absurd hti (h_loc_2385 i' (by simpa using hi))
      | succ j' =>
        rw [is_unit_of_invertible_change i'] at hti
        rw [is_unit_of_invertible_change j'] at integral_polynomial_relation_holds
        have hij := h4 i' j' (by simpa using hi) (by simpa using hj) t hti integral_polynomial_relation_holds
        omega
  · intro i hi hn
    cases i with
    | zero =>
      rw [ha0] at hn
      exact absurd hn (by simp)
    | succ i' =>
      rw [is_unit_of_invertible_change i'] at hn
      have hi' : i' < N.length := by simpa using hi
      simpa using h2 i' hi' hn
  · intro i hi t ht
    cases i with
    | zero =>
      have heq : j₀ = t := by
        rw [ha0] at ht
        exact Option.some.inj ht
      rw [← heq]
      simpa using h1
    | succ i' =>
      rw [is_unit_of_invertible_change i'] at ht
      have hi' : i' < N.length := by simpa using hi
      simpa using h3 i' hi' t ht
  · exact coordinate_ideal_span_restriction c hU _ (insert j₀ S)
      (coordinate_hyperplane_restriction p H Z hU c j₀ S h1 h5)

end h_arg_3983

end SchemeGeometry_7
