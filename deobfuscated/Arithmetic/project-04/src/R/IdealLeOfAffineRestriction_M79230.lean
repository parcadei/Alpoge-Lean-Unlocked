import Mathlib
import R.SchemeResolutionProperty_M25534
import R.RestrictCoordinateIdeal_M86799
import R.ExistsGeometricBoundOfGenerators_M86160
import R.AppTopCompApply_M67315
import R.ExistsGeometricBoundOfGenerators_M88175
import R.ExistsAlgebraicallyClosedLift_M73645
import R.NotMemSupportOfRestrictEqTop_M95398
import R.EtaleCoordinateChart_M97060
import R.MemBasicOpenIffNotMemPrime_M04562
import R.IdealSpanRestrict_M32175
import R.CoordinateIdealSpanRestriction_M33473
import R.OpenLePreimageTop_M26590
import R.NotMemSupportOfRestrictTop_M90830
import R.MemOrderAtLeastLocus_M29553
import R.OrderLocusSubsetSupport_M99909
import R.MatrixMeasureMulLe_M80962
import R.ChartCoordinateConditionIff_M88869
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemeGeometry_7

section Compare

variable {k : Type u} [Field k] [CharZero k] {X : Scheme.{u}}
  {p : X ⟶ Spec (CommRingCat.of k)} [LocallyOfFiniteType p] [AlgebraicGeometry.Smooth p]

private theorem presheaf_map_congr (X : Scheme.{u}) {A B : (X.Opens)ᵒᵖ} (g₁ g₂ : A ⟶ B) :
    X.presheaf.map g₁ = X.presheaf.map g₂ :=
  congrArg X.presheaf.map (Quiver.Hom.unop_inj (Subsingleton.elim _ _))

private theorem top_iso_app_top_hom_of_le_apply {X : Scheme.{u}} {U V : X.Opens} (h : V ≤ U)
    (w : Γ(U.toScheme, ⊤)) :
    V.topIso.hom.hom ((X.homOfLE h).appTop.hom w)
      = (X.presheaf.map (homOfLE h).op).hom (U.topIso.hom.hom w) := by
  have key : (X.homOfLE h).appTop ≫ V.topIso.hom
      = U.topIso.hom ≫ X.presheaf.map (homOfLE h).op := by
    simp
    exact Eq.trans (X.presheaf.map_comp _ _).symm
      (Eq.trans (presheaf_map_congr X _ _) (X.presheaf.map_comp _ _))
  have h2 := congrArg (fun f : Γ(U.toScheme, ⊤) ⟶ Γ(X, V) => CommRingCat.Hom.hom f w) key
  simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h2
  exact h2

private theorem ideal_section_restrict (k : Type u) [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p] (D : X.IdealSheafData)
    {U V : X.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V) (h : V ≤ U)
    {y : Γ(X, U)} (hy : y ∈ D.ideal ⟨U, hU⟩) :
    (X.presheaf.map (homOfLE h).op).hom y ∈ D.ideal ⟨V, hV⟩ := by
  have hcomap : D.ideal ⟨U, hU⟩
      ≤ (D.ideal ⟨V, hV⟩).comap (X.presheaf.map (homOfLE h).op).hom :=
    D.ideal_le_comap_ideal h
  exact hcomap hy

private theorem ideal_le_of_affine_restriction (k : Type u) [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p] (D E : X.IdealSheafData)
    {U V : X.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V) (h : V ≤ U)
    (hDE : D.ideal ⟨U, hU⟩ ≤ E.ideal ⟨U, hU⟩) : D.ideal ⟨V, hV⟩ ≤ E.ideal ⟨V, hV⟩ := by
  let _ : Algebra k Γ(X, U) := sections_algebra k p U
  have : IsNoetherianRing Γ(X, U) :=
    is_noetherian_of_affine_sections k p ⟨U, hU⟩ (algebra_map_sections_eq k p U)
  obtain ⟨s, hs⟩ : (D.ideal ⟨U, hU⟩).FG := IsNoetherian.noetherian _
  have hs' : Ideal.span (↑s : Set Γ(X, U)) = D.ideal ⟨U, hU⟩ := hs
  have hlo_136 : D.ideal ⟨V, hV⟩
      = Ideal.span ((X.presheaf.map (homOfLE h).op).hom '' (↑s : Set Γ(X, U))) :=
    ideal_span_restrict D hU hV h (↑s : Set Γ(X, U)) hs'.symm
  rw [hlo_136, Ideal.span_le]
  rintro _ ⟨y, hy, rfl⟩
  have h_mem_1263 : y ∈ D.ideal ⟨U, hU⟩ := by
    rw [← hs']
    exact Ideal.subset_span hy
  exact ideal_section_restrict k p E hU hV h (hDE h_mem_1263)

private theorem chart_boundary_coordinate_congr {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {V : X.Opens} (hV : IsAffineOpen V) {n : ℕ}
    (c c' : EtaleCoordinateChart p V n) (j : Fin n) (h_loc_18213 : c'.exists_geometric_bound_of_generators j = c.exists_geometric_bound_of_generators j)
    (D : X.IdealSheafData) (hD : restrict_ideal_sheaf D V = c.coordinate_stratum_ideal_1 {j}) :
    restrict_ideal_sheaf D V = c'.coordinate_stratum_ideal_1 {j} := by
  have h1 : D.ideal ⟨V, hV⟩
      = Ideal.span (c.exists_geometric_bound_of_generators '' ((({j} : Finset (Fin n))) : Set (Fin n))) :=
    c.ideal_eq_span_coordinates hV D {j} hD
  refine coordinate_ideal_span_restriction hV c' D {j} ?_
  rw [h1, Finset.coe_singleton, Set.image_singleton, Set.image_singleton, h_loc_18213]

theorem admissible_ideal_comparison (A : X.IdealSheafData) {μ : ℕ}
    (hμ : 1 ≤ μ) (N : List X.IdealSheafData) (H₁ H₂ : X.IdealSheafData)
    (h_loc_17962 : ideal_sheaves_over_field p (H₁ :: N)) (h_loc_13015 : ideal_sheaves_over_field p (H₂ :: N))
    (hadm₁ : ideal_sheaf_order_condition_1 k p A μ H₁)
    (hadm₂ : ideal_sheaf_order_condition_1 k p A μ H₂)
    (x : X) (hx : x ∈ order_at_least_locus A μ) :
    ∃ (V : X.Opens) (_ : IsAffineOpen V) (hxV : x ∈ V) (n : ℕ) (c₁ : EtaleCoordinateChart p V n)
      (c₂ : EtaleCoordinateChart p V n) (γ : ℕ → Option (Fin n)) (j₀ : Fin n),
      restrict_ideal_sheaf H₁ V = c₁.coordinate_stratum_ideal_1 {j₀} ∧
      restrict_ideal_sheaf H₂ V = c₂.coordinate_stratum_ideal_1 {j₀} ∧
      etale_coordinate_condition k p A μ c₁ j₀ ∧
      etale_coordinate_condition k p A μ c₂ j₀ ∧
      (X.presheaf.germ V x hxV).hom (c₁.exists_geometric_bound_of_generators j₀) ∈
        IsLocalRing.maximalIdeal ↑(X.presheaf.stalk x) ∧
      (X.presheaf.germ V x hxV).hom (c₂.exists_geometric_bound_of_generators j₀) ∈
        IsLocalRing.maximalIdeal ↑(X.presheaf.stalk x) ∧
      (∀ j : Fin n, j ≠ j₀ → c₂.exists_geometric_bound_of_generators j = c₁.exists_geometric_bound_of_generators j) ∧
      (∀ i : ℕ, ∀ hi : i < N.length,
        (γ i = none → restrict_ideal_sheaf (N[i]'hi) V = ⊤) ∧
          ∀ j : Fin n, γ i = some j → restrict_ideal_sheaf (N[i]'hi) V = c₁.coordinate_stratum_ideal_1 {j}) ∧
      (∀ i i' : ℕ, i < N.length → i' < N.length → ∀ j : Fin n,
        γ i = some j → γ i' = some j → i = i') ∧
      (∀ i : ℕ, γ i ≠ some j₀) := by
  classical
  have h_mem_515 : x ∈ H₁.support := hadm₁.order_locus_subset_support hμ hx
  have h_mem_1406 : x ∈ H₂.support := hadm₂.order_locus_subset_support hμ hx
  obtain ⟨U₁, hU₁, h_arg_3544, h_arg_4813⟩ := (locally_top_or_coordinate k p A μ H₁).mp hadm₁ x
  obtain ⟨n₁, d₁, i₁, h_arg_9764, h_arg_2190⟩ :
      ∃ (n : ℕ) (c : EtaleCoordinateChart p U₁ n) (j : Fin n),
        restrict_ideal_sheaf H₁ U₁ = c.coordinate_stratum_ideal_1 {j} ∧ etale_coordinate_condition k p A μ c j := by
    rcases h_arg_4813 with ⟨hdisj, -⟩ | hc
    · exact absurd h_arg_3544 (Set.disjoint_left.mp hdisj hx)
    · exact hc
  obtain ⟨U₂, hU₂, h_arg_4441, h_arg_14230⟩ := (locally_top_or_coordinate k p A μ H₂).mp hadm₂ x
  obtain ⟨n₂, d₂, i₂, h_arg_14668, h_arg_12026⟩ :
      ∃ (n : ℕ) (c : EtaleCoordinateChart p U₂ n) (j : Fin n),
        restrict_ideal_sheaf H₂ U₂ = c.coordinate_stratum_ideal_1 {j} ∧ etale_coordinate_condition k p A μ c j := by
    rcases h_arg_14230 with ⟨hdisj, -⟩ | hc
    · exact absurd h_arg_4441 (Set.disjoint_left.mp hdisj hx)
    · exact hc
  have hM₁ : H₁.ideal ⟨U₁, hU₁⟩ ≤ (ideal_sheaf_transform k p A μ).ideal ⟨U₁, hU₁⟩ := by
    have h1 : H₁.ideal ⟨U₁, hU₁⟩
        = Ideal.span (d₁.exists_geometric_bound_of_generators '' ((({i₁} : Finset (Fin n₁))) : Set (Fin n₁))) :=
      d₁.ideal_eq_span_coordinates hU₁ H₁ {i₁} h_arg_9764
    rw [h1, Finset.coe_singleton, Set.image_singleton, Ideal.span_le, Set.singleton_subset_iff]
    exact (chart_coordinate_condition_iff k p A μ hU₁ d₁ i₁).mp h_arg_2190
  have hM₂ : H₂.ideal ⟨U₂, hU₂⟩ ≤ (ideal_sheaf_transform k p A μ).ideal ⟨U₂, hU₂⟩ := by
    have h1 : H₂.ideal ⟨U₂, hU₂⟩
        = Ideal.span (d₂.exists_geometric_bound_of_generators '' ((({i₂} : Finset (Fin n₂))) : Set (Fin n₂))) :=
      d₂.ideal_eq_span_coordinates hU₂ H₂ {i₂} h_arg_14668
    rw [h1, Finset.coe_singleton, Set.image_singleton, Ideal.span_le, Set.singleton_subset_iff]
    exact (chart_coordinate_condition_iff k p A μ hU₂ d₂ i₂).mp h_arg_12026
  have h_loc_10024 := (boundary_condition_iff p (H₁ :: N)).mp h_loc_17962
  have h_loc_100 := (boundary_condition_iff p (H₂ :: N)).mp h_loc_13015
  have h_loc_17398 : ideal_sheaf_condition_3 H₂ :=
    ((smooth_condition_iff p H₂).mp (h_loc_100.1 H₂ (by simp))).1
  obtain ⟨⟨W₂, hW₂⟩, f₂, h_arg_1596, -, h_arg_4501⟩ := h_loc_17398 x
  obtain ⟨W, hxW, m₀, c₀, a, hainj, h_arg_3233, h_arg_2763⟩ := (h_loc_10024.2 x).exists_siegel_combination_matrix
  obtain ⟨V₀, h_arg_13246, h_arg_3436, h_arg_8705⟩ :=
    TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens hxW
  have h_ne_zero_1096 : IsAffineOpen V₀ := h_arg_13246
  have h_loc_15112 : ∀ i : ℕ, ∀ hi : i < (H₁ :: N).length,
      (a i = none → restrict_ideal_sheaf ((H₁ :: N)[i]'hi) V₀ = ⊤) ∧
        ∀ j : Fin m₀, a i = some j →
          restrict_ideal_sheaf ((H₁ :: N)[i]'hi) V₀ = (c₀.exists_algebraically_closed_lift h_arg_8705).coordinate_stratum_ideal_1 {j} := by
    intro i hi
    refine ⟨fun hn => restrict_eq_top_of_le _ h_arg_8705 (h_arg_3233 i hi hn), ?_⟩
    intro j hj
    exact restrict_coordinate_ideal h_arg_8705 c₀ _ {j} (h_arg_2763 i hi j hj)
  have h_inj_13 : ∀ i i' : ℕ, i < (H₁ :: N).length → i' < (H₁ :: N).length →
      ∀ j : Fin m₀, a i = some j → a i' = some j → i = i' := by
    intro i i' hi hi' j h1 h2
    exact hainj i hi i' hi' j h1 h2
  obtain ⟨U', hU', h_loc_4638, n', c', a', h_loc_8324, h_inj_67, h_loc_24570⟩ :=
    local_boundary_description (H₁ :: N) x V₀ h_ne_zero_1096 h_arg_3436 (c₀.exists_algebraically_closed_lift h_arg_8705) a h_loc_15112 h_inj_13
  have h_loc_6654 : 0 < (H₁ :: N).length := by simp
  obtain ⟨j₀, degree_budget⟩ : ∃ t : Fin n', a' 0 = some t := by
    cases h0 : a' 0 with
    | none =>
      exfalso
      have htop := (h_loc_8324 0 h_loc_6654).1 h0
      simp only [List.getElem_cons_zero] at htop
      exact not_mem_support_of_restrict_top H₁ U' htop x h_loc_4638 h_mem_515
    | some t => exact ⟨t, rfl⟩
  have h_loc_23908 : restrict_ideal_sheaf H₁ U' = c'.coordinate_stratum_ideal_1 {j₀} := by
    have h1 := (h_loc_8324 0 h_loc_6654).2 j₀ degree_budget
    simpa only [List.getElem_cons_zero] using h1
  obtain ⟨γ, h_loc_22688, h_arg_10761⟩ :
      ∃ γ : ℕ → Option (Fin n'),
        (∀ i : ℕ, i < N.length → γ i = a' (i + 1)) ∧
        (∀ i : ℕ, ¬ i < N.length → γ i = none) :=
    ⟨fun i => if i < N.length then a' (i + 1) else none, fun i hi => if_pos hi,
      fun i hi => if_neg hi⟩
  have h_inj_97 : coordinate_selection_condition γ N.length := by
    intro i i' hi hi' j hj hj'
    rw [h_loc_22688 i hi] at hj
    rw [h_loc_22688 i' hi'] at hj'
    have h1 : i + 1 < (H₁ :: N).length := by
      simp only [List.length_cons]
      omega
    have h2 : i' + 1 < (H₁ :: N).length := by
      simp only [List.length_cons]
      omega
    have h3 := h_inj_67 (i + 1) (i' + 1) h1 h2 j hj hj'
    omega
  have h_loc_12241 : ∀ i : ℕ, γ i ≠ some j₀ := by
    intro i hcon
    by_cases hi : i < N.length
    · rw [h_loc_22688 i hi] at hcon
      have h1 : i + 1 < (H₁ :: N).length := by
        simp only [List.length_cons]
        omega
      have h3 := h_inj_67 (i + 1) 0 h1 h_loc_6654 j₀ hcon degree_budget
      omega
    · rw [h_arg_10761 i hi] at hcon
      exact Option.some_ne_none j₀ hcon.symm
  have h_loc_2965 : boundary_coordinate_condition c' γ N := by
    intro i hi
    have h_lt_860 : i + 1 < (H₁ :: N).length := by
      simp only [List.length_cons]
      omega
    have h_loc_13102 : (H₁ :: N)[i + 1]'h_lt_860 = N[i]'hi := by simp
    refine ⟨?_, ?_⟩
    · intro hnone
      have ha' : a' (i + 1) = none := by
        rw [← h_loc_22688 i hi]
        exact hnone
      have htop := (h_loc_8324 (i + 1) h_lt_860).1 ha'
      rw [h_loc_13102] at htop
      exact htop
    · intro j hj
      have ha' : a' (i + 1) = some j := by
        rw [← h_loc_22688 i hi]
        exact hj
      have h2 := (h_loc_8324 (i + 1) h_lt_860).2 j ha'
      rw [h_loc_13102] at h2
      exact h2
  have h_loc_6434 : ∀ i : ℕ, ∀ hi : i < N.length, ∀ j : Fin n',
      γ i = some j → x ∈ (N[i]'hi).support := by
    intro i hi j hj
    have h_lt_860 : i + 1 < (H₁ :: N).length := by
      simp only [List.length_cons]
      omega
    have ha' : a' (i + 1) = some j := by
      rw [← h_loc_22688 i hi]
      exact hj
    have h2 := (h_loc_2965 i hi).2 j hj
    have h_loc_13933 : (N[i]'hi).ideal ⟨U', hU'⟩ = Ideal.span {c'.exists_geometric_bound_of_generators j} := by
      have h3 := c'.ideal_eq_span_coordinates hU' (N[i]'hi) {j} h2
      rwa [Finset.coe_singleton, Set.image_singleton] at h3
    refine mem_support_of_ideal_le_prime (N[i]'hi) hU' h_loc_4638 ?_
    rw [h_loc_13933, Ideal.span_le, Set.singleton_subset_iff]
    exact h_loc_24570 (i + 1) h_lt_860 j ha'
  obtain ⟨V, h_le_2148, hxV, h_subset_104⟩ :=
    TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens
      (show x ∈ U' ⊓ U₁ ⊓ U₂ ⊓ W₂ from ⟨⟨⟨h_loc_4638, h_arg_3544⟩, h_arg_4441⟩, h_arg_1596⟩)
  have hV : IsAffineOpen V := h_le_2148
  have hVU' : V ≤ U' := le_trans h_subset_104 (le_trans inf_le_left (le_trans inf_le_left inf_le_left))
  have h_le_929 : V ≤ U₁ := le_trans h_subset_104 (le_trans inf_le_left (le_trans inf_le_left inf_le_right))
  have h_le_1931 : V ≤ U₂ := le_trans h_subset_104 (le_trans inf_le_left inf_le_right)
  have h_le_4509 : V ≤ W₂ := le_trans h_subset_104 inf_le_right
  have h_loc_2168 : restrict_ideal_sheaf H₁ V = (c'.exists_algebraically_closed_lift hVU').coordinate_stratum_ideal_1 {j₀} :=
    restrict_coordinate_ideal hVU' c' H₁ {j₀} h_loc_23908
  have outside_exceptional_primes : boundary_coordinate_condition (c'.exists_algebraically_closed_lift hVU') γ N := by
    intro i hi
    refine ⟨?_, ?_⟩
    · intro hnone
      exact restrict_eq_top_of_le (N[i]'hi) hVU' ((h_loc_2965 i hi).1 hnone)
    · intro j hj
      exact restrict_coordinate_ideal hVU' c' (N[i]'hi) {j} ((h_loc_2965 i hi).2 j hj)
  obtain ⟨g, hg⟩ : ∃ g : Γ(X, V), H₂.ideal ⟨V, hV⟩ = Ideal.span {g} := by
    refine ⟨(X.presheaf.map (homOfLE h_le_4509).op).hom f₂, ?_⟩
    have h2 := ideal_span_restrict H₂ hW₂ hV h_le_4509 ({f₂} : Set Γ(X, W₂)) h_arg_4501
    rwa [Set.image_singleton] at h2
  obtain ⟨differentiable_at_jacobian_det, h_arg_5176, h_arg_5737⟩ :=
    boundary_coordinate_section hV (c'.exists_algebraically_closed_lift hVU') hxV N γ
      H₂ g outside_exceptional_primes h_inj_97 (h_loc_100.2 x) hg h_mem_1406 h_loc_6434
  have h_loc_22574 :
      etale_partial_derivative hV (c'.exists_algebraically_closed_lift hVU') differentiable_at_jacobian_det g ∉ (hV.primeIdealOf ⟨x, hxV⟩).asIdeal := h_arg_5737
  obtain ⟨c'', h_arg_9581, h_arg_7404, hpd⟩ : ∃ c'' : EtaleCoordinateChart p V n',
      c''.exists_geometric_bound_of_generators j₀ = (c'.exists_algebraically_closed_lift hVU').exists_geometric_bound_of_generators j₀ ∧
      (∀ j : Fin n', (∃ i : ℕ, i < N.length ∧ γ i = some j) →
        c''.exists_geometric_bound_of_generators j = (c'.exists_algebraically_closed_lift hVU').exists_geometric_bound_of_generators j) ∧
      etale_partial_derivative hV c'' j₀ g ∉ (hV.primeIdealOf ⟨x, hxV⟩).asIdeal := by
    by_cases h0 : etale_partial_derivative hV (c'.exists_algebraically_closed_lift hVU') j₀ g ∈
        (hV.primeIdealOf ⟨x, hxV⟩).asIdeal
    · have eva_108 : j₀ ≠ differentiable_at_jacobian_det := by
        intro hh
        rw [hh] at h0
        exact h_loc_22574 h0
      obtain ⟨c'', -, h_arg_13846, hderiv, -⟩ :=
        exists_chart_change_coordinate hV (c'.exists_algebraically_closed_lift hVU') j₀ differentiable_at_jacobian_det eva_108 (1 : k)
      refine ⟨c'', h_arg_13846 j₀ eva_108, ?_, ?_⟩
      · rintro j ⟨i, hi, h_loc_4694⟩
        refine h_arg_13846 j ?_
        intro h_loc_2026
        exact h_arg_5176 i hi (by rw [h_loc_4694, h_loc_2026])
      · rw [hderiv g, map_one, one_mul]
        intro hmem
        apply h_loc_22574
        have heq : etale_partial_derivative hV (c'.exists_algebraically_closed_lift hVU') differentiable_at_jacobian_det g
            = etale_partial_derivative hV (c'.exists_algebraically_closed_lift hVU') j₀ g
              - (etale_partial_derivative hV (c'.exists_algebraically_closed_lift hVU') j₀ g
                 - etale_partial_derivative hV (c'.exists_algebraically_closed_lift hVU') differentiable_at_jacobian_det g) := by ring
        rw [heq]
        exact Submodule.sub_mem _ h0 hmem
    · exact ⟨c'.exists_algebraically_closed_lift hVU', rfl, fun j _ => rfl, h0⟩
  have h_loc_4829 : restrict_ideal_sheaf H₁ V = c''.coordinate_stratum_ideal_1 {j₀} :=
    chart_boundary_coordinate_congr hV (c'.exists_algebraically_closed_lift hVU') c'' j₀ h_arg_9581 H₁ h_loc_2168
  have h_loc_21763 : boundary_coordinate_condition c'' γ N := by
    intro i hi
    refine ⟨(outside_exceptional_primes i hi).1, ?_⟩
    intro j hj
    exact chart_boundary_coordinate_congr hV (c'.exists_algebraically_closed_lift hVU') c'' j
      (h_arg_7404 j ⟨i, hi, hj⟩) (N[i]'hi) ((outside_exceptional_primes i hi).2 j hj)
  obtain ⟨V', hV', h_le_4693, h_mem_206, c₂, h_arg_14512, h_arg_1753⟩ :=
    chart_coordinate_replacement hV c'' hxV j₀ g hpd
  have h_loc_14852 : restrict_ideal_sheaf H₁ V' = (c''.exists_algebraically_closed_lift h_le_4693).coordinate_stratum_ideal_1 {j₀} :=
    restrict_coordinate_ideal h_le_4693 c'' H₁ {j₀} h_loc_4829
  have h_loc_5297 : H₁.ideal ⟨V', hV'⟩ = Ideal.span {(c''.exists_algebraically_closed_lift h_le_4693).exists_geometric_bound_of_generators j₀} := by
    have h1 := (c''.exists_algebraically_closed_lift h_le_4693).ideal_eq_span_coordinates hV' H₁ {j₀} h_loc_14852
    rwa [Finset.coe_singleton, Set.image_singleton] at h1
  have h_loc_5933 : H₂.ideal ⟨V', hV'⟩ = Ideal.span {c₂.exists_geometric_bound_of_generators j₀} := by
    have h2 := ideal_span_restrict H₂ hV hV' h_le_4693 ({g} : Set Γ(X, V)) hg
    rw [Set.image_singleton] at h2
    rw [h2, h_arg_14512]
  have h_loc_9811 : restrict_ideal_sheaf H₂ V' = c₂.coordinate_stratum_ideal_1 {j₀} := by
    refine coordinate_ideal_span_restriction hV' c₂ H₂ {j₀} ?_
    rw [h_loc_5933, Finset.coe_singleton, Set.image_singleton]
  have h_loc_5830 : etale_coordinate_condition k p A μ (c''.exists_algebraically_closed_lift h_le_4693) j₀ := by
    rw [chart_coordinate_condition_iff k p A μ hV' (c''.exists_algebraically_closed_lift h_le_4693) j₀]
    have h1 : H₁.ideal ⟨V', hV'⟩ ≤ (ideal_sheaf_transform k p A μ).ideal ⟨V', hV'⟩ :=
      ideal_le_of_affine_restriction k p H₁ (ideal_sheaf_transform k p A μ) hU₁ hV'
        (le_trans h_le_4693 h_le_929) hM₁
    refine h1 ?_
    rw [h_loc_5297]
    exact Ideal.mem_span_singleton_self _
  have h_loc_21306 : etale_coordinate_condition k p A μ c₂ j₀ := by
    rw [chart_coordinate_condition_iff k p A μ hV' c₂ j₀]
    have h1 : H₂.ideal ⟨V', hV'⟩ ≤ (ideal_sheaf_transform k p A μ).ideal ⟨V', hV'⟩ :=
      ideal_le_of_affine_restriction k p H₂ (ideal_sheaf_transform k p A μ) hU₂ hV'
        (le_trans h_le_4693 h_le_1931) hM₂
    refine h1 ?_
    rw [h_loc_5933]
    exact Ideal.mem_span_singleton_self _
  have h_loc_6750 : (X.presheaf.germ V' x h_mem_206).hom ((c''.exists_algebraically_closed_lift h_le_4693).exists_geometric_bound_of_generators j₀)
      ∈ IsLocalRing.maximalIdeal ↑(X.presheaf.stalk x) := by
    have hmem : (c''.exists_algebraically_closed_lift h_le_4693).exists_geometric_bound_of_generators j₀ ∈ H₁.ideal ⟨V', hV'⟩ := by
      rw [h_loc_5297]
      exact Ideal.mem_span_singleton_self _
    have h2 := germ_mem_ideal_stalk H₁ x ⟨V', hV'⟩ h_mem_206 hmem
    exact (mem_support_iff_stalk_le_maximal_ideal H₁ x).mp h_mem_515 h2
  have h_loc_476 : (X.presheaf.germ V' x h_mem_206).hom (c₂.exists_geometric_bound_of_generators j₀)
      ∈ IsLocalRing.maximalIdeal ↑(X.presheaf.stalk x) := by
    have hmem : c₂.exists_geometric_bound_of_generators j₀ ∈ H₂.ideal ⟨V', hV'⟩ := by
      rw [h_loc_5933]
      exact Ideal.mem_span_singleton_self _
    have h2 := germ_mem_ideal_stalk H₂ x ⟨V', hV'⟩ h_mem_206 hmem
    exact (mem_support_iff_stalk_le_maximal_ideal H₂ x).mp h_mem_1406 h2
  have h_loc_4054 : ∀ j : Fin n', j ≠ j₀ → c₂.exists_geometric_bound_of_generators j = (c''.exists_algebraically_closed_lift h_le_4693).exists_geometric_bound_of_generators j := by
    intro j hj
    rw [h_arg_1753 j hj, EtaleCoordinateChart.restricted_chart_coordinate_1 c'' h_le_4693 j]
  have h_loc_18194 : ∀ i : ℕ, ∀ hi : i < N.length,
      (γ i = none → restrict_ideal_sheaf (N[i]'hi) V' = ⊤) ∧
        ∀ j : Fin n', γ i = some j →
          restrict_ideal_sheaf (N[i]'hi) V' = (c''.exists_algebraically_closed_lift h_le_4693).coordinate_stratum_ideal_1 {j} := by
    intro i hi
    refine ⟨fun hn => restrict_eq_top_of_le (N[i]'hi) h_le_4693 ((h_loc_21763 i hi).1 hn), ?_⟩
    intro j hj
    exact restrict_coordinate_ideal h_le_4693 c'' (N[i]'hi) {j} ((h_loc_21763 i hi).2 j hj)
  exact ⟨V', hV', h_mem_206, n', c''.exists_algebraically_closed_lift h_le_4693, c₂, γ, j₀, h_loc_14852, h_loc_9811, h_loc_5830, h_loc_21306,
    h_loc_6750, h_loc_476, h_loc_4054, h_loc_18194, h_inj_97, h_loc_12241⟩

end Compare

end SchemeGeometry_7
