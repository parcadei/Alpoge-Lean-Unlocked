import Mathlib
import R.RestrictCoordinateIdeal_M86799
import R.ExistsAlgebraicallyClosedLift_M73645
import R.EtaleCoordinateChart_M97060

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry_7

variable {X : Scheme.{u}} {k : Type u} [Field k]

noncomputable def transform_ideal_list (E : List X.IdealSheafData) : List X.IdealSheafData :=
  E.filter (fun D => @decide (D ≠ ⊤) (Classical.propDecidable _))

private theorem transform_ideal_list_nil : transform_ideal_list ([] : List X.IdealSheafData) = [] := rfl

private theorem transform_list_cons_of_ne_top (D : X.IdealSheafData) (T : List X.IdealSheafData)
    (h : D ≠ ⊤) : transform_ideal_list (D :: T) = D :: transform_ideal_list T := by
  simp [transform_ideal_list, h]

private theorem transform_list_top_cons (T : List X.IdealSheafData) :
    transform_ideal_list ((⊤ : X.IdealSheafData) :: T) = transform_ideal_list T := by
  simp [transform_ideal_list]

private theorem mem_of_mem_transform {D : X.IdealSheafData} {E : List X.IdealSheafData}
    (h : D ∈ transform_ideal_list E) : D ∈ E := by
  simp only [transform_ideal_list, List.mem_filter] at h
  exact h.1

private theorem mem_transform_of_ne_top {D : X.IdealSheafData} {E : List X.IdealSheafData}
    (hD : D ∈ E) (h : D ≠ ⊤) : D ∈ transform_ideal_list E := by
  simp only [transform_ideal_list, List.mem_filter]
  exact ⟨hD, by simpa using h⟩

private def prepend_zero (g₀ : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => g₀ i

private def theta_lattice_coordinate (g₀ : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => g₀ i + 1

private theorem exists_boundary_index_matching (n : ℕ) :
    ∀ (E E' : List X.IdealSheafData),
    E.length + E'.length ≤ n → transform_ideal_list E' = transform_ideal_list E →
    ∃ g : ℕ → ℕ,
      (∀ i, i < E'.length → E'[i]? ≠ some ⊤ → g i < E.length ∧ E[g i]? = E'[i]?) ∧
      (∀ i j, i < E'.length → j < E'.length → E'[i]? ≠ some ⊤ → E'[j]? ≠ some ⊤ →
        g i = g j → i = j) := by
  induction n with
  | zero =>
    intro E E' hlen _
    have h0 : E'.length = 0 := by omega
    exact ⟨id, fun i hi _ => absurd hi (by omega), fun i j hi _ _ _ _ => absurd hi (by omega)⟩
  | succ n ih =>
    intro E E' hlen h_mem_1268
    cases E' with
    | nil =>
      exact ⟨id, fun i hi _ => absurd hi (by simp), fun i j hi _ _ _ _ => absurd hi (by simp)⟩
    | cons D T' =>
      by_cases hD : D = ⊤
      · subst hD
        rw [transform_list_top_cons] at h_mem_1268
        have hlen' : E.length + T'.length ≤ n := by
          simp only [List.length_cons] at hlen
          omega
        obtain ⟨g₀, h1, h2⟩ := ih E T' hlen' h_mem_1268
        refine ⟨prepend_zero g₀, ?_, ?_⟩
        · intro i hi eva_108
          cases i with
          | zero => simp at eva_108
          | succ i =>
            simp only [List.getElem?_cons_succ] at eva_108
            simp only [List.length_cons] at hi
            simp only [prepend_zero, List.getElem?_cons_succ]
            exact h1 i (by omega) eva_108
        · intro i j hi hj hni hnj hgij
          cases i with
          | zero => simp at hni
          | succ i =>
            cases j with
            | zero => simp at hnj
            | succ j =>
              have e1 : prepend_zero g₀ (i + 1) = g₀ i := rfl
              have e2 : prepend_zero g₀ (j + 1) = g₀ j := rfl
              have hij : g₀ i = g₀ j := by omega
              simp only [List.getElem?_cons_succ] at hni hnj
              simp only [List.length_cons] at hi hj
              have := h2 i j (by omega) (by omega) hni hnj hij
              omega
      · rw [transform_list_cons_of_ne_top D T' hD] at h_mem_1268
        cases E with
        | nil =>
          rw [transform_ideal_list_nil] at h_mem_1268
          exact absurd h_mem_1268 (List.cons_ne_nil _ _)
        | cons C T =>
          by_cases hC : C = ⊤
          · subst hC
            rw [transform_list_top_cons] at h_mem_1268
            have hlen' : T.length + (D :: T').length ≤ n := by
              simp only [List.length_cons] at hlen ⊢
              omega
            have h_loc_1827 : transform_ideal_list (D :: T') = transform_ideal_list T := by
              rw [transform_list_cons_of_ne_top D T' hD]
              exact h_mem_1268
            obtain ⟨g₀, h1, h2⟩ := ih T (D :: T') hlen' h_loc_1827
            refine ⟨fun i => g₀ i + 1, ?_, ?_⟩
            · intro i hi eva_108
              obtain ⟨ha, hb⟩ := h1 i hi eva_108
              refine ⟨by simp only [List.length_cons]; omega, ?_⟩
              simpa using hb
            · intro i j hi hj hni hnj hgij
              have h_loc_13774 : g₀ i + 1 = g₀ j + 1 := hgij
              exact h2 i j hi hj hni hnj (by omega)
          · rw [transform_list_cons_of_ne_top C T hC] at h_mem_1268
            simp only [List.cons.injEq] at h_mem_1268
            obtain ⟨h_le_1179, h_loc_10516⟩ := h_mem_1268
            have hlen' : T.length + T'.length ≤ n := by
              simp only [List.length_cons] at hlen
              omega
            obtain ⟨g₀, h1, h2⟩ := ih T T' hlen' h_loc_10516
            refine ⟨theta_lattice_coordinate g₀, ?_, ?_⟩
            · intro i hi eva_108
              cases i with
              | zero =>
                simp only [theta_lattice_coordinate]
                refine ⟨by simp, ?_⟩
                simp [h_le_1179]
              | succ i =>
                simp only [List.getElem?_cons_succ] at eva_108
                simp only [List.length_cons] at hi
                obtain ⟨ha, hb⟩ := h1 i (by omega) eva_108
                simp only [theta_lattice_coordinate, List.getElem?_cons_succ]
                exact ⟨by simp only [List.length_cons]; omega, hb⟩
            · intro i j hi hj hni hnj hgij
              cases i with
              | zero =>
                cases j with
                | zero => rfl
                | succ j =>
                  have e1 : theta_lattice_coordinate g₀ 0 = 0 := rfl
                  have e2 : theta_lattice_coordinate g₀ (j + 1) = g₀ j + 1 := rfl
                  omega
              | succ i =>
                cases j with
                | zero =>
                  have e1 : theta_lattice_coordinate g₀ 0 = 0 := rfl
                  have e2 : theta_lattice_coordinate g₀ (i + 1) = g₀ i + 1 := rfl
                  omega
                | succ j =>
                  have e1 : theta_lattice_coordinate g₀ (i + 1) = g₀ i + 1 := rfl
                  have e2 : theta_lattice_coordinate g₀ (j + 1) = g₀ j + 1 := rfl
                  have hij : g₀ i = g₀ j := by omega
                  simp only [List.getElem?_cons_succ] at hni hnj
                  simp only [List.length_cons] at hi hj
                  have := h2 i j (by omega) (by omega) hni hnj hij
                  omega

open Classical in
private def reindex_boundary_coordinates {m : ℕ} (E' : List X.IdealSheafData) (a : ℕ → Option (Fin m))
    (g : ℕ → ℕ) : ℕ → Option (Fin m) :=
  fun i => if E'[i]? = some ⊤ then none else a (g i)

private theorem boundary_entry_none_of_top {m : ℕ} (E' : List X.IdealSheafData)
    (a : ℕ → Option (Fin m)) (g : ℕ → ℕ) (i : ℕ) (h : E'[i]? = some ⊤) :
    reindex_boundary_coordinates E' a g i = none := by
  simp [reindex_boundary_coordinates, h]

private theorem boundary_label_of_ne_top {m : ℕ} (E' : List X.IdealSheafData)
    (a : ℕ → Option (Fin m)) (g : ℕ → ℕ) (i : ℕ) (h : E'[i]? ≠ some ⊤) :
    reindex_boundary_coordinates E' a g i = a (g i) := by
  simp [reindex_boundary_coordinates, h]

private theorem boundary_relation_of_index_matching {p : X ⟶ Spec (CommRingCat.of k)} {U : X.Opens} {m : ℕ}
    (c : EtaleCoordinateChart p U m) (E E' : List X.IdealSheafData) (a : ℕ → Option (Fin m)) (g : ℕ → ℕ)
    (hg1 : ∀ i, i < E'.length → E'[i]? ≠ some ⊤ → g i < E.length ∧ E[g i]? = E'[i]?)
    (hg2 : ∀ i j, i < E'.length → j < E'.length → E'[i]? ≠ some ⊤ → E'[j]? ≠ some ⊤ →
      g i = g j → i = j)
    (hinj : ∀ i < E.length, ∀ j < E.length, ∀ t : Fin m, a i = some t → a j = some t → i = j)
    (hnone : ∀ (i : ℕ) (hi : i < E.length), a i = none → restrict_ideal_sheaf E[i] U = ⊤)
    (hsome : ∀ (i : ℕ) (hi : i < E.length) (t : Fin m), a i = some t →
      restrict_ideal_sheaf E[i] U = c.coordinate_stratum_ideal_1 {t}) :
    (∀ i < E'.length, ∀ j < E'.length, ∀ t : Fin m,
        reindex_boundary_coordinates E' a g i = some t → reindex_boundary_coordinates E' a g j = some t → i = j) ∧
      (∀ (i : ℕ) (hi : i < E'.length), reindex_boundary_coordinates E' a g i = none →
        restrict_ideal_sheaf E'[i] U = ⊤) ∧
      (∀ (i : ℕ) (hi : i < E'.length) (t : Fin m), reindex_boundary_coordinates E' a g i = some t →
        restrict_ideal_sheaf E'[i] U = c.coordinate_stratum_ideal_1 {t}) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i hi j hj t hti integral_polynomial_relation_holds
    have hni : E'[i]? ≠ some ⊤ := by
      intro hc
      rw [boundary_entry_none_of_top E' a g i hc] at hti
      simp at hti
    have hnj : E'[j]? ≠ some ⊤ := by
      intro hc
      rw [boundary_entry_none_of_top E' a g j hc] at integral_polynomial_relation_holds
      simp at integral_polynomial_relation_holds
    rw [boundary_label_of_ne_top E' a g i hni] at hti
    rw [boundary_label_of_ne_top E' a g j hnj] at integral_polynomial_relation_holds
    obtain ⟨hgi, -⟩ := hg1 i hi hni
    obtain ⟨h_ne_zero_181, -⟩ := hg1 j hj hnj
    exact hg2 i j hi hj hni hnj (hinj (g i) hgi (g j) h_ne_zero_181 t hti integral_polynomial_relation_holds)
  · intro i hi hn
    by_cases hc : E'[i]? = some ⊤
    · have he : E'[i] = ⊤ := by
        rw [List.getElem?_eq_getElem hi] at hc
        exact Option.some_inj.mp hc
      rw [he]
      exact Scheme.IdealSheafData.comap_top U.ι
    · rw [boundary_label_of_ne_top E' a g i hc] at hn
      obtain ⟨hgi, hb⟩ := hg1 i hi hc
      have he : E[g i] = E'[i] := by
        rw [List.getElem?_eq_getElem hgi, List.getElem?_eq_getElem hi] at hb
        exact Option.some_inj.mp hb
      rw [← he]
      exact hnone (g i) hgi hn
  · intro i hi t hti
    have hc : E'[i]? ≠ some ⊤ := by
      intro hc
      rw [boundary_entry_none_of_top E' a g i hc] at hti
      simp at hti
    rw [boundary_label_of_ne_top E' a g i hc] at hti
    obtain ⟨hgi, hb⟩ := hg1 i hi hc
    have he : E[g i] = E'[i] := by
      rw [List.getElem?_eq_getElem hgi, List.getElem?_eq_getElem hi] at hb
      exact Option.some_inj.mp hb
    rw [← he]
    exact hsome (g i) hgi t hti

theorem top_ideal_over_smooth_field (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] :
    ideal_sheaf_over_field_condition p (⊤ : X.IdealSheafData) := by
  refine field_condition_of_coordinate_stratum (p := p) ⊤ ?_
  intro x
  obtain ⟨U, m, hxU, hU, ⟨c⟩⟩ := exists_affine_etale_chart p x
  exact ⟨U, hxU, m, c, Or.inl (Scheme.IdealSheafData.comap_top U.ι)⟩

theorem local_ideal_condition_mono (p : X ⟶ Spec (CommRingCat.of k))
    (E E' : List X.IdealSheafData) (h : transform_ideal_list E = transform_ideal_list E') (x : X)
    (hE : local_ideal_sheaf_condition p E x) : local_ideal_sheaf_condition p E' x := by
  obtain ⟨U, hxU, m, c, a, hinj, hnone, hsome⟩ := hE.exists_siegel_combination_matrix
  obtain ⟨g, hg1, hg2⟩ :=
    exists_boundary_index_matching (E.length + E'.length) E E' le_rfl h.symm
  obtain ⟨shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩ := boundary_relation_of_index_matching c E E' a g hg1 hg2 hinj hnone hsome
  exact boundary_chart_criterion ⟨U, hxU, m, c, reindex_boundary_coordinates E' a g, shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩

theorem ideal_sheaves_over_field_of_transform_eq (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] (E E' : List X.IdealSheafData)
    (h : transform_ideal_list E = transform_ideal_list E') (hE : ideal_sheaves_over_field p E) :
    ideal_sheaves_over_field p E' := by
  rw [boundary_condition_iff] at hE ⊢
  obtain ⟨eval2_smul_of_is_homogeneous, hpos⟩ := hE
  refine ⟨?_, fun x => local_ideal_condition_mono p E E' h x (hpos x)⟩
  intro D hD
  by_cases h_loc_9617 : D = ⊤
  · rw [h_loc_9617]
    exact top_ideal_over_smooth_field p
  · have h1 : D ∈ transform_ideal_list E' := mem_transform_of_ne_top hD h_loc_9617
    rw [← h] at h1
    exact eval2_smul_of_is_homogeneous D (mem_of_mem_transform h1)

theorem boundary_resolution_of_transform_eq (p : X ⟶ Spec (CommRingCat.of k))
    (Z : X.IdealSheafData) (E E' : List X.IdealSheafData)
    (h : transform_ideal_list E = transform_ideal_list E') (hE : boundary_resolution_condition p Z E) :
    boundary_resolution_condition p Z E' := by
  obtain ⟨g, hg1, hg2⟩ :=
    exists_boundary_index_matching (E.length + E'.length) E E' le_rfl h.symm
  refine exists_etale_chart_on_support ?_
  intro x hx
  obtain ⟨U, hxU, m, c, a, S, hinj, hnone, hsome, int_109⟩ := hE.exists_siegel_combination_matrix hx
  obtain ⟨shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩ := boundary_relation_of_index_matching c E E' a g hg1 hg2 hinj hnone hsome
  exact ⟨U, hxU, m, c, reindex_boundary_coordinates E' a g, S, shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, int_109⟩

end SchemeGeometry_7
