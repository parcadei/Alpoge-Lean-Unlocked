import Mathlib
import R.QuasiCompactIdealInclusion_M43716
import R.IdealSheafPullbackEqComap_M66304
import R.ExistsAlgebraicallyClosedLift_M73645
import R.EtaleCoordinateChart_M97060
import R.MemOrderAtLeastLocus_M29553
import R.SchemeTowerOver_M88987
import R.SchemeTowerIdealConditions_M49967
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry_7

private theorem support_comap_subset_preimage {X X₁ : Scheme.{u}} (π : X₁ ⟶ X)
    (D : X.IdealSheafData) :
    ((D.comap π).support : Set ↥X₁) ⊆ ⇑π ⁻¹' (D.support : Set ↥X) := by
  simp

theorem transform_support_subset_preimage_1 {X X₁ : Scheme.{u}} (π : X₁ ⟶ X)
    (Z D : X.IdealSheafData) :
    ((transform_ideal_sheaf π Z D).support : Set ↥X₁) ⊆ ⇑π ⁻¹' (D.support : Set ↥X) := by
  refine subset_trans ?_ (support_comap_subset_preimage π D)
  intro x hx
  have h1 : ideal_sheaf_stalk (transform_ideal_sheaf π Z D) x ≠ ⊤ :=
    (mem_support_iff_stalk_ne_top (transform_ideal_sheaf π Z D) x).mp hx
  have h2 : ideal_sheaf_stalk (D.comap π) x ≤ ideal_sheaf_stalk (transform_ideal_sheaf π Z D) x :=
    ideal_sheaf_stalk_mono (comap_le_transform_1 π Z D) x
  have h3 : ideal_sheaf_stalk (D.comap π) x ≠ ⊤ := by
    intro htop
    rw [htop, top_le_iff] at h2
    exact h1 h2
  exact (mem_support_iff_stalk_ne_top (D.comap π) x).mpr h3

section Base

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}

@[simp]
theorem EtaleCoordinateChart.restricted_chart_map {U : X.Opens} {n : ℕ} (c : EtaleCoordinateChart p U n)
    {V : X.Opens} (hVU : V ≤ U) :
    (c.exists_algebraically_closed_lift hVU).map = X.homOfLE hVU ≫ c.map :=
  c.restrict_scalars_map_matrix hVU

theorem EtaleCoordinateChart.restrict_coordinate_stratum_ideal {U : X.Opens} {n : ℕ} (c : EtaleCoordinateChart p U n)
    {V : X.Opens} (hVU : V ≤ U) (S : Finset (Fin n)) :
    (c.exists_algebraically_closed_lift hVU).coordinate_stratum_ideal_1 S = (c.coordinate_stratum_ideal_1 S).comap (X.homOfLE hVU) := by
  rw [EtaleCoordinateChart.coordinate_ideal_eq_comap, EtaleCoordinateChart.coordinate_ideal_eq_comap, c.restrict_scalars_map_matrix hVU]
  simp only [Scheme.IdealSheafData.comap_comp]

private theorem h_arg_13629.{v} {α : Type v} (L₂ : List α) :
    ∀ (L₁ : List α) (i : ℕ), (L₁ ++ L₂)[L₁.length + i]? = L₂[i]? := by
  intro L₁
  induction L₁ with
  | nil => intro i; simp
  | cons b L ih =>
      intro i
      have hlen : (b :: L).length + i = (L.length + i) + 1 := by
        simp only [List.length_cons]; omega
      rw [List.cons_append, hlen, List.getElem?_cons_succ]
      exact ih i

private theorem h_arg_8500.{v} {α : Type v} (L₁ L₂ : List α) (i : ℕ)
    (hi : i < L₂.length) (hi' : L₁.length + i < (L₁ ++ L₂).length) :
    (L₁ ++ L₂)[L₁.length + i]'hi' = L₂[i]'hi := by
  have h1 := h_arg_13629 L₂ L₁ i
  rw [List.getElem?_eq_getElem hi', List.getElem?_eq_getElem hi] at h1
  exact Option.some.inj h1

theorem boundary_resolution_condition.boundary_resolution_append_right {Z : X.IdealSheafData} {L₁ L₂ : List X.IdealSheafData}
    (h : boundary_resolution_condition p Z (L₁ ++ L₂)) : boundary_resolution_condition p Z L₂ := by
  refine exists_etale_chart_on_support ?_
  intro x hx
  obtain ⟨U, hxU, m, c, a, S, hinj, hnone, hsome, int_109⟩ := h.exists_siegel_combination_matrix hx
  refine ⟨U, hxU, m, c, fun i => a (L₁.length + i), S, ?_, ?_, ?_, int_109⟩
  · intro i hi j hj t hti integral_polynomial_relation_holds
    have hi' : L₁.length + i < (L₁ ++ L₂).length := by
      rw [List.length_append]; omega
    have hj' : L₁.length + j < (L₁ ++ L₂).length := by
      rw [List.length_append]; omega
    have heq := hinj _ hi' _ hj' t hti integral_polynomial_relation_holds
    omega
  · intro i hi hni
    have hi' : L₁.length + i < (L₁ ++ L₂).length := by
      rw [List.length_append]; omega
    have h2 := hnone _ hi' hni
    rwa [h_arg_8500 L₁ L₂ i hi hi'] at h2
  · intro i hi t hti
    have hi' : L₁.length + i < (L₁ ++ L₂).length := by
      rw [List.length_append]; omega
    have h2 := hsome _ hi' t hti
    rwa [h_arg_8500 L₁ L₂ i hi hi'] at h2

private theorem boundary_resolution_cons_of_disjoint {Z : X.IdealSheafData}
    {M : List X.IdealSheafData} (h : boundary_resolution_condition p Z M) {D : X.IdealSheafData}
    (hD : (D.support : Set ↥X) ∩ (Z.support : Set ↥X) = ∅) :
    boundary_resolution_condition p Z (D :: M) := by
  refine exists_etale_chart_on_support ?_
  intro x hx
  obtain ⟨U, hxU, m, c, a, S, hinj, hnone, hsome, hZU⟩ := h.exists_siegel_combination_matrix hx
  have hxD : x ∉ (D.support : Set ↥X) := by
    intro hxD
    have hmem : x ∈ (D.support : Set ↥X) ∩ (Z.support : Set ↥X) := ⟨hxD, hx⟩
    rw [hD] at hmem
    exact hmem
  obtain ⟨V, hVU, hxV, h_loc_10553⟩ :
      ∃ V : X.Opens, V ≤ U ∧ x ∈ V ∧ ∀ y : ↥X, y ∈ V → y ∉ D.support := by
    refine ⟨⟨(U : Set ↥X) ∩ ((D.support : Set ↥X))ᶜ,
        U.2.inter D.support.2.isOpen_compl⟩, ?_, ⟨hxU, hxD⟩, ?_⟩
    · intro y hy
      exact hy.1
    · intro y hy
      exact hy.2
  refine ⟨V, hxV, m, c.exists_algebraically_closed_lift hVU, fun i => if i = 0 then none else a (i - 1), S,
    ?_, ?_, ?_, ?_⟩
  · intro i hi j hj t hti integral_polynomial_relation_holds
    cases i with
    | zero => simp at hti
    | succ i' =>
      cases j with
      | zero => simp at integral_polynomial_relation_holds
      | succ j' =>
        have hi' : i' < M.length := by
          simp only [List.length_cons] at hi
          omega
        have hj' : j' < M.length := by
          simp only [List.length_cons] at hj
          omega
        have h_le_7388 : a i' = some t := by simpa using hti
        have h_loc_1573 : a j' = some t := by simpa using integral_polynomial_relation_holds
        have heq := hinj i' hi' j' hj' t h_le_7388 h_loc_1573
        omega
  · intro i hi hni
    cases i with
    | zero =>
      refine (restrict_eq_top_iff_disjoint_support _ V).mpr ?_
      intro y hy
      exact h_loc_10553 y hy
    | succ i' =>
      have hi' : i' < M.length := by
        simp only [List.length_cons] at hi
        omega
      have ha : a i' = none := by simpa using hni
      have key : restrict_ideal_sheaf (M[i']'hi') U = ⊤ := hnone i' hi' ha
      show restrict_ideal_sheaf (M[i']'hi') V = ⊤
      rw [restrict_ideal_eq_comap_of_le _ hVU, key]
      simp
  · intro i hi t hti
    cases i with
    | zero => simp at hti
    | succ i' =>
      have hi' : i' < M.length := by
        simp only [List.length_cons] at hi
        omega
      have ha : a i' = some t := by simpa using hti
      have key : restrict_ideal_sheaf (M[i']'hi') U = c.coordinate_stratum_ideal_1 {t} := hsome i' hi' t ha
      show restrict_ideal_sheaf (M[i']'hi') V = (c.exists_algebraically_closed_lift hVU).coordinate_stratum_ideal_1 {t}
      rw [restrict_ideal_eq_comap_of_le _ hVU, key, EtaleCoordinateChart.restrict_coordinate_stratum_ideal]
  · rw [restrict_ideal_eq_comap_of_le _ hVU, hZU, EtaleCoordinateChart.restrict_coordinate_stratum_ideal]

theorem boundary_resolution_condition.boundary_resolution_append_disjoint {Z : X.IdealSheafData} {N : List X.IdealSheafData}
    (h : boundary_resolution_condition p Z N) {L : List X.IdealSheafData}
    (hL : ∀ D ∈ L, (D.support : Set ↥X) ∩ (Z.support : Set ↥X) = ∅) :
    boundary_resolution_condition p Z (L ++ N) := by
  revert hL
  induction L with
  | nil =>
      intro _
      exact h
  | cons D L ih =>
      intro hL
      exact boundary_resolution_cons_of_disjoint
        (ih fun E hE => hL E (List.mem_cons.mpr (Or.inr hE)))
        (hL D (List.mem_cons.mpr (Or.inl rfl)))

end Base

namespace IdealSheafTowerWithProjections

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}

theorem transform_boundary_length (u : IdealSheafTowerWithProjections p I m E) (t : ℕ) (ht : t ≤ u.length) :
    (u.boundary t).length = E.length + t := by
  revert ht
  induction t with
  | zero =>
      intro _
      simp [u.boundary_zero]
  | succ j ih =>
      intro ht
      have hj : j < u.length := ht
      rw [u.local_index_lt j hj, List.length_append, List.length_map, ih (le_of_lt hj)]
      simp only [List.length_cons, List.length_nil]
      omega

theorem lt_boundary_length (u : IdealSheafTowerWithProjections p I m E) {t : ℕ} (ht : t ≤ u.length)
    {i : ℕ} (hi : i < E.length) : i < (u.boundary t).length := by
  rw [u.transform_boundary_length t ht]
  omega

theorem boundary_eq_transform_append_exceptional (u : IdealSheafTowerWithProjections p I m E) {t : ℕ} (ht : t < u.length)
    (n : ℕ) (hn : n ≤ (u.boundary t).length) :
    (u.boundary (t + 1)).drop n =
      ((u.boundary t).drop n).map (transform_ideal_sheaf (u.map t) (u.center t)) ++
        [pullback_ideal_sheaf (u.map t) (u.center t)] := by
  have hlen : n ≤ ((u.boundary t).map (transform_ideal_sheaf (u.map t) (u.center t))).length := by
    rw [List.length_map]
    exact hn
  rw [u.local_index_lt t ht, List.drop_append_of_le_length hlen, ← List.map_drop]

theorem boundary_preimage_subset_union (u : IdealSheafTowerWithProjections p I m E)
    (hN : ∀ i ≤ u.length, IsLocallyNoetherian (u.obj i)) {t : ℕ} (ht : t < u.length) :
    ⇑(u.map t) ⁻¹' (⋃ D ∈ u.boundary t, (D.support : Set ↥(u.obj t))) ⊆
      ⋃ D ∈ u.boundary (t + 1), (D.support : Set ↥(u.obj (t + 1))) := by
  have h_loc_21568 : IsLocallyNoetherian (u.obj (t + 1)) := hN (t + 1) ht
  intro x hx
  obtain ⟨D, hD, h_arg_1477⟩ := Set.mem_iUnion₂.mp (Set.mem_preimage.mp hx)
  have hxD : ⇑(u.map t) x ∈ ((D.support : Set ↥(u.obj t))) := h_arg_1477
  by_cases hc : ⇑(u.map t) x ∈ ((u.center t).support : Set ↥(u.obj t))
  · have hmem : pullback_ideal_sheaf (u.map t) (u.center t) ∈ u.boundary (t + 1) := by
      rw [u.local_index_lt t ht, List.mem_append]
      exact Or.inr (List.mem_singleton_self _)
    have h2 : x ∈ ((pullback_ideal_sheaf (u.map t) (u.center t)).support : Set ↥(u.obj (t + 1))) := by
      rw [ideal_sheaf_pullback_eq_comap]
      have h_loc_5482 : ((((u.center t).comap (u.map t)).support) : Set ↥(u.obj (t + 1)))
          = ⇑(u.map t) ⁻¹' ((u.center t).support : Set ↥(u.obj t)) := by
        simp
      rw [h_loc_5482]
      exact hc
    exact Set.mem_iUnion₂.mpr ⟨_, hmem, h2⟩
  · have hmem : transform_ideal_sheaf (u.map t) (u.center t) D ∈ u.boundary (t + 1) := by
      rw [u.local_index_lt t ht, List.mem_append]
      refine Or.inl ?_
      rw [List.mem_map]
      exact ⟨D, hD, rfl⟩
    have h2 : x ∈ ((transform_ideal_sheaf (u.map t) (u.center t) D).support : Set ↥(u.obj (t + 1))) := by
      rw [support_transform_eq_closure_1 (u.map t) (u.center t) D]
      exact subset_closure (Set.mem_preimage.mpr (Set.mem_sdiff_of_mem hxD hc))
    exact Set.mem_iUnion₂.mpr ⟨_, hmem, h2⟩

private theorem cancel_pullback_ideal_pow {Y Y' : Scheme.{u}} {π : Y' ⟶ Y}
    {Z : Y.IdealSheafData} (h : ideal_morphism_condition π Z) (n : ℕ) {A B : Y'.IdealSheafData}
    (e : pullback_ideal_sheaf π Z ^ n * A = pullback_ideal_sheaf π Z ^ n * B) : A = B := by
  rw [ideal_sheaf_pullback_eq_comap] at e
  exact cancel_ideal_power_left h.1 n e

private theorem ideal_tower_proj_eq (u : IdealSheafTowerWithProjections p I m E) (i : ℕ) :
    u.proj i = u.toSchemeTowerOver.proj i := by
  induction i with
  | zero => rw [u.proj_zero, SchemeTowerOver.proj_zero_1]
  | succ j ih => rw [u.proj_succ j, SchemeTowerOver.proj_succ, ih]

private theorem transform_ideal_list_eq_boundary_1 (u : IdealSheafTowerWithProjections p I m E) :
    ∀ i, i ≤ u.length → u.toSchemeTowerOver.transform_ideal_list_2 E i = u.boundary i := by
  intro i
  induction i with
  | zero =>
      intro _
      rw [SchemeTowerOver.transform_list_zero, u.boundary_zero]
  | succ j ih =>
      intro hj
      have h_lt_447 : j < u.length := hj
      rw [SchemeTowerOver.boundary_succ, ih (le_of_lt h_lt_447), u.local_index_lt j h_lt_447]

private theorem tower_transform_eq_stage_ideal (u : IdealSheafTowerWithProjections p I m E) :
    ∀ i, i ≤ u.length → u.toSchemeTowerOver.ideal_transform_tower I m i = u.ideal i := by
  intro i
  induction i with
  | zero =>
      intro _
      rw [SchemeTowerOver.ideal_transform_tower_zero, u.eq_zero_of_pderiv_closed]
  | succ j ih =>
      intro hj
      have h_lt_447 : j < u.length := hj
      have h_mem_563 : u.toSchemeTowerOver.ideal_transform_tower I m j = u.ideal j := ih (le_of_lt h_lt_447)
      have hex : ∃ B : (u.obj (j + 1)).IdealSheafData,
          pullback_ideal_sheaf (u.map j) (u.center j) ^ m * B =
            (u.toSchemeTowerOver.ideal_transform_tower I m j).comap (u.map j) := by
        refine ⟨u.ideal (j + 1), ?_⟩
        rw [h_mem_563]
        exact u.boundary_index_lt_1 j h_lt_447
      have key := u.toSchemeTowerOver.ideal_transform_comparison I m j hex
      refine cancel_pullback_ideal_pow (u.boundary_lt_eq j h_lt_447) m ?_
      rw [key, h_mem_563]
      exact (u.boundary_index_lt_1 j h_lt_447).symm

theorem ideal_sheaf_tower_spec (u : IdealSheafTowerWithProjections p I m E) : u.toSchemeTowerOver.SchemeTowerIdealConditions p I m E := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi
    refine ⟨u.ideal (i + 1), ?_⟩
    rw [tower_transform_eq_stage_ideal u i (le_of_lt hi)]
    exact u.boundary_index_lt_1 i hi
  · intro i hi
    rw [tower_transform_eq_stage_ideal u i (le_of_lt hi)]
    exact u.invariant_boundary_lt_eq i hi
  · intro i hi
    have h := u.smooth_boundary_strata i hi
    rwa [ideal_tower_proj_eq u i] at h
  · intro i hi
    have h := u.boundary_open_subscheme_property i hi
    rwa [ideal_tower_proj_eq u i, ← transform_ideal_list_eq_boundary_1 u i (le_of_lt hi)] at h

private theorem h_arg_10896.{v, w} {α : Type v} {β : Type w} (f : α → β) (T : List β) :
    ∀ (L : List α) (i : ℕ), i < L.length → (List.map f L ++ T)[i]? = Option.map f (L[i]?) := by
  intro L
  induction L with
  | nil =>
      intro i hi
      simp at hi
  | cons a L ih =>
      intro i hi
      cases i with
      | zero => simp
      | succ j =>
          have hj : j < L.length := by
            simp only [List.length_cons] at hi
            omega
          simp only [List.map_cons, List.cons_append, List.getElem?_cons_succ]
          exact ih j hj

private theorem h_arg_530.{v, w} {α : Type v} {β : Type w} (f : α → β)
    (L : List α) (T : List β) (i : ℕ) (hi : i < L.length)
    (hi' : i < (List.map f L ++ T).length) :
    (List.map f L ++ T)[i]'hi' = f (L[i]'hi) := by
  have h := h_arg_10896 f T L i hi
  rw [List.getElem?_eq_getElem hi', List.getElem?_eq_getElem hi] at h
  simpa using h

theorem order_locus_separation (u : IdealSheafTowerWithProjections p I m E)
    (hdesc : ∀ t < u.length,
      order_at_least_locus (u.ideal (t + 1)) m ⊆ ⇑(u.map t) ⁻¹' order_at_least_locus (u.ideal t) m)
    {i : ℕ} (hi : i < E.length) {r : ℕ} (hr : r ≤ u.length)
    (hsep : order_at_least_locus (u.ideal r) m ∩
        ((((u.boundary r)[i]'(u.lt_boundary_length hr hi)).support :
          Set ↥(u.obj r))) = ∅) :
    ∀ t, r ≤ t → ∀ ht : t ≤ u.length,
      order_at_least_locus (u.ideal t) m ∩
        ((((u.boundary t)[i]'(u.lt_boundary_length ht hi)).support :
          Set ↥(u.obj t))) = ∅ := by
  intro t exists_log_height_bound_of_monic
  induction t, exists_log_height_bound_of_monic using Nat.le_induction with
  | base =>
      intro ht
      exact hsep
  | succ t exists_log_height_bound_of_monic ih =>
      intro ht
      have h_lt_964 : t < u.length := ht
      have ihy := ih (le_of_lt h_lt_964)
      have hxl : i < (u.boundary t).length :=
        u.lt_boundary_length (le_of_lt h_lt_964) hi
      have h_loc_9391 : i < (List.map (transform_ideal_sheaf (u.map t) (u.center t)) (u.boundary t)
          ++ [pullback_ideal_sheaf (u.map t) (u.center t)]).length := by
        rw [List.length_append, List.length_map]
        omega
      have h_loc_3933 : (u.boundary (t + 1))[i]'(u.lt_boundary_length ht hi)
          = transform_ideal_sheaf (u.map t) (u.center t) ((u.boundary t)[i]'hxl) := by
        refine Eq.trans (List.getElem_of_eq (u.local_index_lt t h_lt_964)
          (u.lt_boundary_length ht hi)) ?_
        exact h_arg_530 (transform_ideal_sheaf (u.map t) (u.center t))
          (u.boundary t) [pullback_ideal_sheaf (u.map t) (u.center t)] i hxl h_loc_9391
      refine Set.eq_empty_of_subset_empty ?_
      rintro x ⟨hx1, hx2⟩
      rw [h_loc_3933] at hx2
      have h_loc_3325 : ⇑(u.map t) x ∈ order_at_least_locus (u.ideal t) m :=
        Set.mem_preimage.mp (hdesc t h_lt_964 hx1)
      have h_mem_288 : ⇑(u.map t) x ∈ ((((u.boundary t)[i]'hxl).support : Set ↥(u.obj t))) :=
        Set.mem_preimage.mp
          (transform_support_subset_preimage_1 (u.map t) (u.center t)
            ((u.boundary t)[i]'hxl) hx2)
      have hfalse : (⇑(u.map t) x) ∈ (∅ : Set ↥(u.obj t)) := by
        rw [← ihy]
        exact Set.mem_inter h_loc_3325 h_mem_288
      simp at hfalse

end IdealSheafTowerWithProjections

end SchemeGeometry_7

end
