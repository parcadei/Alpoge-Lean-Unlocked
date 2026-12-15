import Mathlib
import P.ExistsIntermediateFieldWithIndepGenera_M07519
set_option autoImplicit false

namespace SiegelGeometry.F

open Set

variable {A G : Type} [Group G] {a : G → A → A} {Γ : Subgroup G} {X : Set A} {𝓕 𝓕' : Set (A → ℂ)}

private def is_invariant_set (a : G → A → A) (Γ : Subgroup G) (X : Set A) : Prop :=
  ∀ τ ∈ X, a 1 τ = τ ∧ ∀ γ ∈ Γ, a γ τ ∈ X ∧ ∀ δ ∈ Γ, a (δ * γ) τ = a δ (a γ τ)

private def invariant_function_family (a : G → A → A) (Γ : Subgroup G) (X : Set A) (𝓕 : Set (A → ℂ)) : Prop :=
  ∀ W, Closed_1 X 𝓕 W → {Y | ∃ γ ∈ Γ, Y = a γ '' W}.Finite ∧ ∀ γ ∈ Γ, Closed_1 X 𝓕 (a γ '' W)

private lemma matrix_action_mem_of_maps_le (h : is_invariant_set a Γ X) {γ : G} (hγ : γ ∈ Γ) {τ : A} (hτ : τ ∈ X) : a γ τ ∈ X :=
  ((h τ hτ).2 γ hγ).1

private lemma inverse_arithmetic_action (h : is_invariant_set a Γ X) {γ : G} (hγ : γ ∈ Γ) {τ : A} (hτ : τ ∈ X) :
    a γ⁻¹ (a γ τ) = τ := by
  have := ((h τ hτ).2 γ hγ).2 γ⁻¹ (inv_mem hγ)
  rw [inv_mul_cancel, (h τ hτ).1] at this
  exact this.symm

private lemma image_subset_of_invariant (h : is_invariant_set a Γ X) {γ : G} (hγ : γ ∈ Γ) {W : Set A}
    (hW : W ⊆ X) :
    a γ '' W ⊆ X := by
  rintro _ ⟨τ, hτ, rfl⟩
  exact matrix_action_mem_of_maps_le h hγ (hW hτ)

private lemma inverse_image_image_of_invariant (h : is_invariant_set a Γ X) {γ : G} (hγ : γ ∈ Γ) {W : Set A} (hW : W ⊆ X) :
    a γ⁻¹ '' (a γ '' W) = W := by
  rw [image_image]
  conv_rhs => rw [← image_id W]
  exact image_congr fun τ hτ => inverse_arithmetic_action h hγ (hW hτ)

private lemma inv_action_image_action_image (h : is_invariant_set a Γ X) {γ : G} (hγ : γ ∈ Γ) {W : Set A} (hW : W ⊆ X) :
    a γ '' (a γ⁻¹ '' W) = W := by
  have := inverse_image_image_of_invariant h (inv_mem hγ) hW
  rwa [inv_inv] at this

private lemma subset_lattice_closure (h : is_invariant_set a Γ X) {W : Set A} (hW : W ⊆ X) : W ⊆ exists_nsmul_mem_lattice_span a Γ W :=
  fun τ hτ => ⟨1, Γ.one_mem, τ, hτ, (h τ (hW hτ)).1.symm⟩

private lemma lattice_span_value_mono {W W' : Set A} (hW : W ⊆ W') : exists_nsmul_mem_lattice_span a Γ W ⊆ exists_nsmul_mem_lattice_span a Γ W' := by
  rintro _ ⟨γ, hγ, τ, hτ, rfl⟩
  exact ⟨γ, hγ, τ, hW hτ, rfl⟩

private lemma orbit_subset_of_invariant (h : is_invariant_set a Γ X) {W : Set A} (hW : W ⊆ X) : exists_nsmul_mem_lattice_span a Γ W ⊆ X := by
  rintro _ ⟨γ, hγ, τ, hτ, rfl⟩
  exact matrix_action_mem_of_maps_le h hγ (hW hτ)

private lemma top_saturation_saturation (h : is_invariant_set a Γ X) {W : Set A} (hW : W ⊆ X) :
    exists_nsmul_mem_lattice_span a Γ (exists_nsmul_mem_lattice_span a Γ W) = exists_nsmul_mem_lattice_span a Γ W := by
  refine subset_antisymm ?_ (subset_lattice_closure h (orbit_subset_of_invariant h hW))
  rintro _ ⟨δ, hδ, _, ⟨γ, hγ, τ, hτ, rfl⟩, rfl⟩
  exact ⟨δ * γ, mul_mem hδ hγ, τ, hτ, (((h τ (hW hτ)).2 γ hγ).2 δ hδ).symm⟩

private lemma orbit_span_image_eq (h : is_invariant_set a Γ X) {γ : G} (hγ : γ ∈ Γ) {W : Set A} (hW : W ⊆ X) :
    exists_nsmul_mem_lattice_span a Γ (a γ '' W) = exists_nsmul_mem_lattice_span a Γ W := by
  apply subset_antisymm
  · rintro _ ⟨δ, hδ, _, ⟨τ, hτ, rfl⟩, rfl⟩
    exact ⟨δ * γ, mul_mem hδ hγ, τ, hτ, (((h τ (hW hτ)).2 γ hγ).2 δ hδ).symm⟩
  · rintro _ ⟨δ, hδ, τ, hτ, rfl⟩
    refine ⟨δ * γ⁻¹, mul_mem hδ (inv_mem hγ), a γ τ, ⟨τ, hτ, rfl⟩, ?_⟩
    rw [((h (a γ τ) (matrix_action_mem_of_maps_le h hγ (hW hτ))).2 γ⁻¹ (inv_mem hγ)).2 δ hδ, inverse_arithmetic_action h hγ (hW hτ)]

private lemma orbit_eq_union_images (W : Set A) : exists_nsmul_mem_lattice_span a Γ W = ⋃₀ {Y | ∃ γ ∈ Γ, Y = a γ '' W} := by
  ext τ
  constructor
  · rintro ⟨γ, hγ, τ', hτ', rfl⟩
    exact ⟨a γ '' W, ⟨γ, hγ, rfl⟩, τ', hτ', rfl⟩
  · rintro ⟨_, ⟨γ, hγ, rfl⟩, τ', hτ', rfl⟩
    exact ⟨γ, hγ, τ', hτ', rfl⟩

private lemma lattice_span_saturation_union (Y Z : Set A) : exists_nsmul_mem_lattice_span a Γ (Y ∪ Z) = exists_nsmul_mem_lattice_span a Γ Y ∪ exists_nsmul_mem_lattice_span a Γ Z := by
  ext τ
  constructor
  · rintro ⟨γ, hγ, τ', hτ' | hτ', rfl⟩
    exacts [Or.inl ⟨γ, hγ, τ', hτ', rfl⟩, Or.inr ⟨γ, hγ, τ', hτ', rfl⟩]
  · rintro (⟨γ, hγ, τ', hτ', rfl⟩ | ⟨γ, hγ, τ', hτ', rfl⟩)
    exacts [⟨γ, hγ, τ', Or.inl hτ', rfl⟩, ⟨γ, hγ, τ', Or.inr hτ', rfl⟩]

private lemma lattice_span_saturation_empty : exists_nsmul_mem_lattice_span a Γ (∅ : Set A) = ∅ := by
  ext τ
  constructor
  · rintro ⟨_, _, _, hτ, _⟩
    exact hτ.elim
  · intro hτ
    exact hτ.elim

private lemma closed_subset_cone {W : Set A} (hW : Closed_1 X 𝓕 W) : W ⊆ X := by
  obtain ⟨T, -, rfl⟩ := hW
  exact fun τ hτ => hτ.1

private lemma exists_closed_cover_member (hempty : Closed_1 X 𝓕 ∅)
    (hunion : ∀ Y Z, Closed_1 X 𝓕 Y → Closed_1 X 𝓕 Z → Closed_1 X 𝓕 (Y ∪ Z)) {W : Set A}
    (hW : matrix_domain_condition X 𝓕 W) {𝒞 : Set (Set A)} (h𝒞 : 𝒞.Finite) (nonvanishing_on_closed_ball_of_frequently : ∀ Y ∈ 𝒞, Closed_1 X 𝓕 Y)
    (hsub : W ⊆ ⋃₀ 𝒞) : ∃ Y ∈ 𝒞, W ⊆ Y := by
  suffices H : (∀ Y ∈ 𝒞, Closed_1 X 𝓕 Y) → Closed_1 X 𝓕 (⋃₀ 𝒞) ∧ (W ⊆ ⋃₀ 𝒞 → ∃ Y ∈ 𝒞, W ⊆ Y) from
    (H nonvanishing_on_closed_ball_of_frequently).2 hsub
  clear nonvanishing_on_closed_ball_of_frequently hsub
  induction 𝒞, h𝒞 using Set.Finite.induction_on with
  | empty =>
    intro _
    refine ⟨by rw [sUnion_empty]; exact hempty, fun hW' => ?_⟩
    obtain ⟨τ, hτ⟩ := hW.2.1
    exact absurd (hW' hτ) (by simp)
  | @insert Y 𝒞 _ _ ih =>
    intro nonvanishing_on_closed_ball_of_frequently
    obtain ⟨h1, h2⟩ := ih fun Z int_109 => nonvanishing_on_closed_ball_of_frequently Z (mem_insert_of_mem _ int_109)
    have hY := nonvanishing_on_closed_ball_of_frequently Y (mem_insert _ _)
    rw [sUnion_insert]
    refine ⟨hunion _ _ hY h1, fun hsub => ?_⟩
    rcases hW.2.2 _ _ hY h1 hsub with hWY | hWY
    · exact ⟨Y, mem_insert _ _, hWY⟩
    · obtain ⟨Z, int_109, matrix_field_condition⟩ := h2 hWY
      exact ⟨Z, mem_insert_of_mem _ int_109, matrix_field_condition⟩

private lemma interpolation_data_mono {W W' : Set A} (hW : W ⊆ W') : exists_convex_interpolation_data X 𝓕 W ⊆ exists_convex_interpolation_data X 𝓕 W' := by
  rintro n ⟨c, hc, hc'⟩
  exact ⟨c, hc, fun i => ⟨(hc' i).1, (hc' i).2.trans hW⟩⟩

private lemma mem_interpolation_of_le {W : Set A} {m n : ℕ} (hmn : m ≤ n) (hn : n ∈ exists_convex_interpolation_data X 𝓕 W) :
    m ∈ exists_convex_interpolation_data X 𝓕 W := by
  obtain ⟨c, hc, hc'⟩ := hn
  exact ⟨c ∘ Fin.castLE (by omega), hc.comp (Fin.strictMono_castLE _), fun i => hc' _⟩

private lemma matrix_domain_condition_image (h : is_invariant_set a Γ X) (hfin : invariant_function_family a Γ X 𝓕) {γ : G}
    (hγ : γ ∈ Γ) {W : Set A} (hW : matrix_domain_condition X 𝓕 W) : matrix_domain_condition X 𝓕 (a γ '' W) := by
  have h_loc_22594 := closed_subset_cone hW.1
  have hγ' : γ⁻¹ ∈ Γ := Γ.inv_mem hγ
  refine ⟨(hfin W hW.1).2 γ hγ, hW.2.1.image _, fun Y Z hY int_109 hsub => ?_⟩
  have h_subset_31 : W ⊆ a γ⁻¹ '' Y ∪ a γ⁻¹ '' Z := by
    intro w hw
    have hw' := inverse_arithmetic_action h hγ (h_loc_22594 hw)
    rcases hsub (mem_image_of_mem _ hw) with hy | hy
    · exact Or.inl ⟨_, hy, hw'⟩
    · exact Or.inr ⟨_, hy, hw'⟩
  rcases hW.2.2 _ _ ((hfin Y hY).2 _ hγ') ((hfin Z int_109).2 _ hγ') h_subset_31 with hWY | matrix_field_condition
  · exact Or.inl ((image_mono hWY).trans (inv_action_image_action_image h hγ (closed_subset_cone hY)).subset)
  · exact Or.inr ((image_mono matrix_field_condition).trans (inv_action_image_action_image h hγ (closed_subset_cone int_109)).subset)

private lemma interpolation_image_subset (h : is_invariant_set a Γ X) (hfin : invariant_function_family a Γ X 𝓕) {γ : G}
    (hγ : γ ∈ Γ) {W : Set A} (hW : W ⊆ X) : exists_convex_interpolation_data X 𝓕 (a γ '' W) ⊆ exists_convex_interpolation_data X 𝓕 W := by
  rintro n ⟨c, hc, h_loc_17032⟩
  have hγ' : γ⁻¹ ∈ Γ := Γ.inv_mem hγ
  have h_subset_83 : ∀ i, c i ⊆ X := fun i => (h_loc_17032 i).2.trans (image_subset_of_invariant h hγ hW)
  refine ⟨fun i => a γ⁻¹ '' c i, fun i j hij => ?_,
    fun i => ⟨matrix_domain_condition_image h hfin hγ' (h_loc_17032 i).1, ?_⟩⟩
  · refine lt_of_le_of_ne (image_mono (hc hij).le) fun heq => (hc hij).ne ?_
    have heq' : a γ⁻¹ '' c i = a γ⁻¹ '' c j := heq
    calc c i = a γ '' (a γ⁻¹ '' c i) := (inv_action_image_action_image h hγ (h_subset_83 i)).symm
      _ = a γ '' (a γ⁻¹ '' c j) := by rw [heq']
      _ = c j := inv_action_image_action_image h hγ (h_subset_83 j)
  · exact (image_mono (h_loc_17032 i).2).trans (inverse_image_image_of_invariant h hγ hW).subset

private lemma closed_orbit_saturation (n1 : exists_symplectic_action_with_shift) (hno : NoetherianHeightHypotheses X 𝓕) (hfin : invariant_function_family a Γ X 𝓕) {W : Set A}
    (hW : Closed_1 X 𝓕 W) : Closed_1 X 𝓕 (exists_nsmul_mem_lattice_span a Γ W) := by
  rw [orbit_eq_union_images]
  refine ((n1 A X 𝓕 hno).2.2.1 _ (hfin W hW).1 ?_).1
  rintro Y ⟨γ, hγ, rfl⟩
  exact (hfin W hW).2 γ hγ

private lemma exists_translate_covering_domain (n1 : exists_symplectic_action_with_shift) (hno : NoetherianHeightHypotheses X 𝓕) (hfin : invariant_function_family a Γ X 𝓕)
    {Z W : Set A} (int_109 : matrix_domain_condition X 𝓕 Z) (hW : Closed_1 X 𝓕 W) (hZW : Z ⊆ exists_nsmul_mem_lattice_span a Γ W) :
    ∃ γ ∈ Γ, Z ⊆ a γ '' W := by
  have nonvanishing_on_closed_ball_of_frequently : ∀ Y ∈ {Y | ∃ γ ∈ Γ, Y = a γ '' W}, Closed_1 X 𝓕 Y := by
    rintro Y ⟨γ, hγ, rfl⟩
    exact (hfin W hW).2 γ hγ
  obtain ⟨Y, ⟨γ, hγ, rfl⟩, hY⟩ :=
    ((n1 A X 𝓕 hno).2.2.1 _ (hfin W hW).1 nonvanishing_on_closed_ball_of_frequently).2 Z int_109 (by rwa [← orbit_eq_union_images])
  exact ⟨γ, hγ, hY⟩

private lemma dimension_orbit_closure (n1 : exists_symplectic_action_with_shift) (hno : NoetherianHeightHypotheses X 𝓕) (h : is_invariant_set a Γ X)
    (hfin : invariant_function_family a Γ X 𝓕) {Z : Set A} (int_109 : matrix_domain_condition X 𝓕 Z) :
    exists_convex_interpolation_data X 𝓕 (exists_nsmul_mem_lattice_span a Γ Z) = exists_convex_interpolation_data X 𝓕 Z := by
  refine Subset.antisymm ?_ (interpolation_data_mono (subset_lattice_closure h (closed_subset_cone int_109.1)))
  rintro n ⟨c, hc, h_loc_5869⟩
  obtain ⟨γ, hγ, hlast⟩ :=
    exists_translate_covering_domain n1 hno hfin (h_loc_5869 (Fin.last n)).1 int_109.1 (h_loc_5869 (Fin.last n)).2
  exact interpolation_image_subset h hfin hγ (closed_subset_cone int_109.1)
    ⟨c, hc, fun i => ⟨(h_loc_5869 i).1, (hc.monotone (Fin.le_last i)).trans hlast⟩⟩

private lemma orbit_saturation_ssubset (n1 : exists_symplectic_action_with_shift) (hno : NoetherianHeightHypotheses X 𝓕) (h : is_invariant_set a Γ X)
    (hfin : invariant_function_family a Γ X 𝓕) {Y Z : Set A} (hY : matrix_domain_condition X 𝓕 Y) (int_109 : matrix_domain_condition X 𝓕 Z)
    (h_loc_1991 : Y ⊂ Z) : exists_nsmul_mem_lattice_span a Γ Y ⊂ exists_nsmul_mem_lattice_span a Γ Z := by
  refine lt_of_le_of_ne (lattice_span_value_mono h_loc_1991.le) fun heq => ?_
  have hlt := ((n1 A X 𝓕 hno).2.2.2.2 Y hY).2 Z int_109 h_loc_1991
  have hc : exists_convex_interpolation_data X 𝓕 Y = exists_convex_interpolation_data X 𝓕 Z := by
    rw [← dimension_orbit_closure n1 hno h hfin hY, ← dimension_orbit_closure n1 hno h hfin int_109, heq]
  have hd : dim X 𝓕 Y = dim X 𝓕 Z := by simp only [dim, hc]
  omega

private lemma orbit_saturation_domain (h_loc_19099 : ∀ W, Closed_1 X 𝓕' W ↔ Closed_1 X 𝓕 W ∧ exists_nsmul_mem_lattice_span a Γ W = W)
    (n1 : exists_symplectic_action_with_shift) (hno : NoetherianHeightHypotheses X 𝓕) (h : is_invariant_set a Γ X) (hfin : invariant_function_family a Γ X 𝓕) {W : Set A}
    (hW : matrix_domain_condition X 𝓕 W) :
    matrix_domain_condition X 𝓕' (exists_nsmul_mem_lattice_span a Γ W) := by
  have h_loc_22594 := closed_subset_cone hW.1
  refine ⟨(h_loc_19099 _).2 ⟨closed_orbit_saturation n1 hno hfin hW.1, top_saturation_saturation h h_loc_22594⟩,
    hW.2.1.mono (subset_lattice_closure h h_loc_22594), ?_⟩
  intro Y Z hY int_109 hsub
  rw [h_loc_19099] at hY int_109
  rcases hW.2.2 Y Z hY.1 int_109.1 ((subset_lattice_closure h h_loc_22594).trans hsub) with hWY | matrix_field_condition
  · left
    rw [← hY.2]
    exact lattice_span_value_mono hWY
  · right
    rw [← int_109.2]
    exact lattice_span_value_mono matrix_field_condition

private lemma exists_ambient_component (h_loc_19099 : ∀ W, Closed_1 X 𝓕' W ↔ Closed_1 X 𝓕 W ∧ exists_nsmul_mem_lattice_span a Γ W = W)
    (n1 : exists_symplectic_action_with_shift) (hno : NoetherianHeightHypotheses X 𝓕) (h : is_invariant_set a Γ X) (hfin : invariant_function_family a Γ X 𝓕) {W' : Set A}
    (hW' : matrix_domain_condition X 𝓕' W') :
    ∃ Y, matrix_domain_condition X 𝓕 Y ∧ exists_nsmul_mem_lattice_span a Γ Y = W' := by
  obtain ⟨nonvanishing_on_closed_ball_of_frequently, hst⟩ := (h_loc_19099 W').1 hW'.1
  have h_loc_17307 : Closed_1 X 𝓕' ∅ := (h_loc_19099 ∅).2 ⟨hno.empty, lattice_span_saturation_empty⟩
  have h_loc_10006 : ∀ Y Z, Closed_1 X 𝓕' Y → Closed_1 X 𝓕' Z → Closed_1 X 𝓕' (Y ∪ Z) := fun Y Z hY int_109 => by
    rw [h_loc_19099] at hY int_109 ⊢
    exact ⟨hno.union _ _ hY.1 int_109.1, by rw [lattice_span_saturation_union, hY.2, int_109.2]⟩
  obtain ⟨h_loc_5600, hcover⟩ := (n1 A X 𝓕 hno).2.1 W' nonvanishing_on_closed_ball_of_frequently
  set exists_bounded_irreducible_cover := {Y | Maximal (fun Y => matrix_domain_condition X 𝓕 Y ∧ Y ⊆ W') Y}
  have h_loc_758 : ∀ Y ∈ exists_bounded_irreducible_cover, matrix_domain_condition X 𝓕 Y ∧ Y ⊆ W' := fun Y hY =>
    Maximal.prop (P := fun Y => matrix_domain_condition X 𝓕 Y ∧ Y ⊆ W') hY
  have hsub : W' ⊆ ⋃₀ (exists_nsmul_mem_lattice_span a Γ '' exists_bounded_irreducible_cover) := by
    intro x hx
    rw [hcover] at hx
    obtain ⟨Y, hY, h_loc_9271⟩ := hx
    exact ⟨exists_nsmul_mem_lattice_span a Γ Y, mem_image_of_mem _ hY, subset_lattice_closure h (closed_subset_cone (h_loc_758 Y hY).1.1) h_loc_9271⟩
  have h_mem_1036 : ∀ Y' ∈ exists_nsmul_mem_lattice_span a Γ '' exists_bounded_irreducible_cover, Closed_1 X 𝓕' Y' := by
    rintro _ ⟨Y, hY, rfl⟩
    exact (h_loc_19099 _).2 ⟨closed_orbit_saturation n1 hno hfin (h_loc_758 Y hY).1.1,
      top_saturation_saturation h (closed_subset_cone (h_loc_758 Y hY).1.1)⟩
  obtain ⟨_, ⟨Y, hY, rfl⟩, h_arg_11519⟩ :=
    exists_closed_cover_member h_loc_17307 h_loc_10006 hW' (h_loc_5600.image _) h_mem_1036 hsub
  refine ⟨Y, (h_loc_758 Y hY).1, Subset.antisymm ?_ h_arg_11519⟩
  calc exists_nsmul_mem_lattice_span a Γ Y ⊆ exists_nsmul_mem_lattice_span a Γ W' := lattice_span_value_mono (h_loc_758 Y hY).2
    _ = W' := hst

private lemma closed_refinement_of_subset (h_loc_19099 : ∀ W, Closed_1 X 𝓕' W ↔ Closed_1 X 𝓕 W ∧ exists_nsmul_mem_lattice_span a Γ W = W)
    (n1 : exists_symplectic_action_with_shift) (hno : NoetherianHeightHypotheses X 𝓕) (h : is_invariant_set a Γ X) (hfin : invariant_function_family a Γ X 𝓕) {W' V : Set A}
    (hW' : matrix_domain_condition X 𝓕' W') (hV : Closed_1 X 𝓕 V)
    (hsub : W' ⊆ exists_nsmul_mem_lattice_span a Γ V) : ∃ W, matrix_domain_condition X 𝓕 W ∧ W ⊆ V ∧ exists_nsmul_mem_lattice_span a Γ W = W' := by
  obtain ⟨Z, int_109, rfl⟩ := exists_ambient_component h_loc_19099 n1 hno h hfin hW'
  have h_loc_11117 := closed_subset_cone int_109.1
  obtain ⟨γ, hγ, h_loc_6571⟩ := exists_translate_covering_domain n1 hno hfin int_109 hV ((subset_lattice_closure h h_loc_11117).trans hsub)
  have hγ' : γ⁻¹ ∈ Γ := Γ.inv_mem hγ
  refine ⟨a γ⁻¹ '' Z, matrix_domain_condition_image h hfin hγ' int_109, ?_, orbit_span_image_eq h hγ' h_loc_11117⟩
  calc a γ⁻¹ '' Z ⊆ a γ⁻¹ '' (a γ '' V) := image_mono h_loc_6571
    _ = V := inverse_image_image_of_invariant h hγ (closed_subset_cone hV)

private lemma invariant_closed_set_comparison (h_loc_19099 : ∀ W, Closed_1 X 𝓕' W ↔ Closed_1 X 𝓕 W ∧ exists_nsmul_mem_lattice_span a Γ W = W)
    (n1 : exists_symplectic_action_with_shift) (hno : NoetherianHeightHypotheses X 𝓕) (h : is_invariant_set a Γ X) (hfin : invariant_function_family a Γ X 𝓕) {W' V' : Set A}
    (hW' : matrix_domain_condition X 𝓕' W')
    (hV' : matrix_domain_condition X 𝓕' V') (hWV : W' ⊂ V') : dim X 𝓕 W' < dim X 𝓕 V' := by
  obtain ⟨Y, hY, rfl⟩ := exists_ambient_component h_loc_19099 n1 hno h hfin hV'
  obtain ⟨W, hW, hWY, rfl⟩ := closed_refinement_of_subset h_loc_19099 n1 hno h hfin hW' hY.1 hWV.subset
  have eva_108 : W ≠ Y := by
    rintro rfl
    exact hWV.ne rfl
  have hlt := ((n1 A X 𝓕 hno).2.2.2.2 W hW).2 Y hY (ssubset_iff_subset_ne.2 ⟨hWY, eva_108⟩)
  unfold dim at hlt ⊢
  rwa [dimension_orbit_closure n1 hno h hfin hW, dimension_orbit_closure n1 hno h hfin hY]

private lemma interpolation_data_congr (h_loc_19099 : ∀ W, Closed_1 X 𝓕' W ↔ Closed_1 X 𝓕 W ∧ exists_nsmul_mem_lattice_span a Γ W = W)
    (n1 : exists_symplectic_action_with_shift) (hno : NoetherianHeightHypotheses X 𝓕) (h : is_invariant_set a Γ X) (hfin : invariant_function_family a Γ X 𝓕) {W : Set A}
    (hW : exists_nsmul_mem_lattice_span a Γ W ⊆ W) :
    exists_convex_interpolation_data X 𝓕' W = exists_convex_interpolation_data X 𝓕 W := by
  apply Subset.antisymm
  · rintro n ⟨c, hc, h_loc_17032⟩
    have hd : StrictMono fun i => dim X 𝓕 (c i) := fun i j hij =>
      invariant_closed_set_comparison h_loc_19099 n1 hno h hfin (h_loc_17032 i).1 (h_loc_17032 j).1 (hc hij)
    have key : ∀ k (hk : k < n + 1), k ≤ dim X 𝓕 (c ⟨k, hk⟩) := by
      intro k
      induction k with
      | zero => exact fun _ => Nat.zero_le _
      | succ k ih =>
        intro hk
        exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (by omega))
          (hd (Fin.mk_lt_mk.2 (Nat.lt_succ_self k))))
    obtain ⟨Y, hY, h_exists_169⟩ := exists_ambient_component h_loc_19099 n1 hno h hfin (h_loc_17032 (Fin.last n)).1
    have hdim : dim X 𝓕 (c (Fin.last n)) = dim X 𝓕 Y := by
      unfold dim
      rw [← h_exists_169, dimension_orbit_closure n1 hno h hfin hY]
    have hYW : Y ⊆ W := (subset_lattice_closure h (closed_subset_cone hY.1)).trans (h_exists_169 ▸ (h_loc_17032 _).2)
    refine mem_interpolation_of_le (key n (Nat.lt_succ_self n)) ?_
    rw [show (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = Fin.last n from rfl, hdim]
    exact interpolation_data_mono hYW ((n1 A X 𝓕 hno).2.2.2.2 Y hY).1.1
  · rintro n ⟨c, hc, h_loc_17032⟩
    exact ⟨fun i => exists_nsmul_mem_lattice_span a Γ (c i),
      fun i j hij => orbit_saturation_ssubset n1 hno h hfin (h_loc_17032 i).1 (h_loc_17032 j).1 (hc hij),
      fun i => ⟨orbit_saturation_domain h_loc_19099 n1 hno h hfin (h_loc_17032 i).1, (lattice_span_value_mono (h_loc_17032 i).2).trans hW⟩⟩

private lemma dim_saturation_eq (h_loc_19099 : ∀ W, Closed_1 X 𝓕' W ↔ Closed_1 X 𝓕 W ∧ exists_nsmul_mem_lattice_span a Γ W = W)
    (n1 : exists_symplectic_action_with_shift) (hno : NoetherianHeightHypotheses X 𝓕) (h : is_invariant_set a Γ X) (hfin : invariant_function_family a Γ X 𝓕) {W : Set A}
    (hW : matrix_domain_condition X 𝓕 W) : dim X 𝓕' (exists_nsmul_mem_lattice_span a Γ W) = dim X 𝓕 W := by
  have h_loc_22594 := closed_subset_cone hW.1
  unfold dim
  rw [interpolation_data_congr h_loc_19099 n1 hno h hfin (top_saturation_saturation h h_loc_22594).subset,
    dimension_orbit_closure n1 hno h hfin hW]

private lemma dim_image_action (h : is_invariant_set a Γ X) (hfin : invariant_function_family a Γ X 𝓕) {γ : G} (hγ : γ ∈ Γ)
    {W : Set A} (hW : W ⊆ X) : dim X 𝓕 (a γ '' W) = dim X 𝓕 W := by
  unfold dim
  congr 1
  refine Subset.antisymm (interpolation_image_subset h hfin hγ hW) ?_
  have := interpolation_image_subset (𝓕 := 𝓕) h hfin (Γ.inv_mem hγ) (image_subset_of_invariant h hγ hW)
  rwa [inverse_image_image_of_invariant h hγ hW] at this

private lemma orbit_image_invariance (h_loc_19099 : ∀ W, Closed_1 X 𝓕' W ↔ Closed_1 X 𝓕 W ∧ exists_nsmul_mem_lattice_span a Γ W = W)
    (n1 : exists_symplectic_action_with_shift) (hno : NoetherianHeightHypotheses X 𝓕) (h : is_invariant_set a Γ X) (hfin : invariant_function_family a Γ X 𝓕)
    {is_subalgebra_orbit_image h_arg_2979 : Set A → Prop}
    (h_loc_14499 : ∀ S, is_subalgebra_orbit_image S → ∀ γ ∈ Γ, is_subalgebra_orbit_image (a γ '' S))
    (h_arg_13796 : ∀ S', h_arg_2979 S' ↔ ∃ S, is_subalgebra_orbit_image S ∧ S' = exists_nsmul_mem_lattice_span a Γ S) (hs : zilber_pink_height_bound_2 X 𝓕 is_subalgebra_orbit_image) {W : Set A}
    (hW : matrix_domain_condition X 𝓕 W) : local_derivation_defect X 𝓕' h_arg_2979 (exists_nsmul_mem_lattice_span a Γ W) = local_derivation_defect X 𝓕 is_subalgebra_orbit_image W := by
  have h_loc_22594 := closed_subset_cone hW.1
  have h_loc_4613 : {n | ∃ S', h_arg_2979 S' ∧ exists_nsmul_mem_lattice_span a Γ W ⊆ S' ∧ dim X 𝓕' S' = n} =
      {n | ∃ S, is_subalgebra_orbit_image S ∧ W ⊆ S ∧ dim X 𝓕 S = n} := by
    ext n
    constructor
    · rintro ⟨S', hS', h_arg_7252, rfl⟩
      obtain ⟨S, hS, rfl⟩ := (h_arg_13796 S').1 hS'
      have h_loc_24510 := hs.1 S hS
      obtain ⟨γ, hγ, h_loc_8291⟩ :=
        exists_translate_covering_domain n1 hno hfin hW h_loc_24510.1 ((subset_lattice_closure h h_loc_22594).trans h_arg_7252)
      exact ⟨a γ '' S, h_loc_14499 S hS γ hγ, h_loc_8291, by
        rw [dim_image_action h hfin hγ (closed_subset_cone h_loc_24510.1), dim_saturation_eq h_loc_19099 n1 hno h hfin h_loc_24510]⟩
    · rintro ⟨S, hS, h_loc_8291, rfl⟩
      exact ⟨exists_nsmul_mem_lattice_span a Γ S, (h_arg_13796 _).2 ⟨S, hS, rfl⟩, lattice_span_value_mono h_loc_8291,
        dim_saturation_eq h_loc_19099 n1 hno h hfin (hs.1 S hS)⟩
  unfold local_derivation_defect
  rw [h_loc_4613, dim_saturation_eq h_loc_19099 n1 hno h hfin hW]

end SiegelGeometry.F

theorem SiegelGeometry.F.zilber_pink_bound_of_symplectic_shift : SiegelGeometry.F.exists_symplectic_action_with_shift → SiegelGeometry.F.zilber_pink_height_bound_8 := by
  intro n1 A G _ a Γ X 𝓕 𝓕' is_subalgebra_orbit_image h_arg_2979 hno h hfin h_loc_19099 h_loc_14499 h_arg_13796 hs
  have h_loc_17307 : Closed_1 X 𝓕' ∅ := (h_loc_19099 ∅).2 ⟨hno.empty, lattice_span_saturation_empty⟩
  have h_loc_10006 : ∀ Y Z, Closed_1 X 𝓕' Y → Closed_1 X 𝓕' Z → Closed_1 X 𝓕' (Y ∪ Z) := fun Y Z hY int_109 => by
    rw [h_loc_19099] at hY int_109 ⊢
    exact ⟨hno.union _ _ hY.1 int_109.1, by rw [lattice_span_saturation_union, hY.2, int_109.2]⟩
  have hX : exists_convex_interpolation_data X 𝓕' X = exists_convex_interpolation_data X 𝓕 X :=
    interpolation_data_congr h_loc_19099 n1 hno h hfin (orbit_subset_of_invariant h subset_rfl)
  refine ⟨⟨h_loc_17307, h_loc_10006, fun 𝒞 eva_108 h𝒞 => hno.wf 𝒞 eva_108 fun Y hY => ((h_loc_19099 Y).1 (h𝒞 Y hY)).1,
    hX ▸ hno.bdd⟩, fun W hW => orbit_saturation_domain h_loc_19099 n1 hno h hfin hW, hX, ?_, ?_⟩
  · refine ⟨fun S' hS' => ?_, fun W' hW' => ?_⟩
    · obtain ⟨S, hS, rfl⟩ := (h_arg_13796 S').1 hS'
      exact orbit_saturation_domain h_loc_19099 n1 hno h hfin (hs.1 S hS)
    · obtain ⟨Y, hY, rfl⟩ := exists_ambient_component h_loc_19099 n1 hno h hfin hW'
      obtain ⟨S, ⟨hS, h_mem_152⟩, h_loc_11777⟩ := hs.2 Y hY
      refine ⟨exists_nsmul_mem_lattice_span a Γ S, ⟨(h_arg_13796 _).2 ⟨S, hS, rfl⟩, lattice_span_value_mono h_mem_152⟩, ?_⟩
      rintro S' ⟨hS', h_arg_6428⟩
      obtain ⟨T, hT, rfl⟩ := (h_arg_13796 S').1 hS'
      have h_le_169 : T ⊆ X := closed_subset_cone (hs.1 T hT).1
      obtain ⟨γ, hγ, h_loc_12477⟩ := exists_translate_covering_domain n1 hno hfin hY (hs.1 T hT).1
        ((subset_lattice_closure h (closed_subset_cone hY.1)).trans h_arg_6428)
      calc exists_nsmul_mem_lattice_span a Γ S ⊆ exists_nsmul_mem_lattice_span a Γ (a γ '' T) := lattice_span_value_mono (h_loc_11777 ⟨h_loc_14499 T hT γ hγ, h_loc_12477⟩)
        _ = exists_nsmul_mem_lattice_span a Γ T := orbit_span_image_eq h hγ h_le_169
  · intro h_loc_20420 V' hV'
    obtain ⟨V, hV, rfl⟩ := exists_ambient_component h_loc_19099 n1 hno h hfin hV'
    refine ((h_loc_20420 V hV).image (exists_nsmul_mem_lattice_span a Γ)).subset ?_
    rintro W' ⟨hW', h_arg_4670, hmax⟩
    obtain ⟨W, hW, hWV, rfl⟩ := closed_refinement_of_subset h_loc_19099 n1 hno h hfin hW' hV.1 h_arg_4670
    refine ⟨W, ⟨hW, hWV, fun U hU hWU hUV => ?_⟩, rfl⟩
    have := hmax (exists_nsmul_mem_lattice_span a Γ U) (orbit_saturation_domain h_loc_19099 n1 hno h hfin hU)
      (orbit_saturation_ssubset n1 hno h hfin hW hU hWU) (lattice_span_value_mono hUV)
    rwa [orbit_image_invariance h_loc_19099 n1 hno h hfin h_loc_14499 h_arg_13796 hs hW,
      orbit_image_invariance h_loc_19099 n1 hno h hfin h_loc_14499 h_arg_13796 hs hU] at this
