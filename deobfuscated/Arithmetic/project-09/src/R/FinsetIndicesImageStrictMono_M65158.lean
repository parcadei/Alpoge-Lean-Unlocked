import Mathlib
import R.StableUnderBaseChangedEndomorphism_M91027
import R.ExistsIndependentLinearProjections_M37445
import R.IntegralLieBracketBasis_M20838

namespace SchemeGeometry_7

namespace BlowupSequence

private theorem sort_image_of_strict_mono {α β : Type*} [LinearOrder α] [LinearOrder β]
    [DecidableEq β] (f : α → β) (hf : StrictMono f) (s : Finset α) :
    (s.image f).sort (· ≤ ·) = (s.sort (· ≤ ·)).map f := by
  have hlt' : List.Pairwise (· < ·) ((s.image f).sort (· ≤ ·)) :=
    (Finset.sortedLT_sort (s.image f)).pairwise
  have is_unit_of_matrix_base_change : List.Pairwise (· < ·) ((s.sort (· ≤ ·)).map f) :=
    (Finset.sortedLT_sort s).pairwise.map f (fun _ _ hab => hf hab)
  refine List.Pairwise.eq_of_mem_iff hlt' is_unit_of_matrix_base_change ?_
  intro b
  simp [Finset.mem_sort]

theorem finset_indices_image_strict_mono {n n' : ℕ} [DecidableEq (Fin n')]
    (φ : Fin n → Fin n') (hφ : StrictMono φ) (J : Finset (Fin n)) :
    finset_indices (J.image φ) = (J.sort (· ≤ ·)).map (fun j => ((φ j : Fin n') : ℕ)) := by
  rw [finset_indices_eq_sorted, sort_image_of_strict_mono φ hφ J, List.map_map]
  rfl

theorem lex_map_iff {α β : Type*} [LinearOrder α] [LinearOrder β]
    (f : α → β) (hf : StrictMono f) (l l' : List α) :
    List.Lex (· < ·) (l.map f) (l'.map f) ↔ List.Lex (· < ·) l l' := by
  induction l generalizing l' with
  | nil =>
    cases l' with
    | nil =>
      simp only [List.map_nil]
      exact iff_of_false (by rintro ⟨⟩) (by rintro ⟨⟩)
    | cons b t =>
      simp only [List.map_nil, List.map_cons]
      exact iff_of_true List.Lex.nil List.Lex.nil
  | cons a s ih =>
    cases l' with
    | nil =>
      simp only [List.map_nil, List.map_cons]
      exact iff_of_false (by rintro ⟨⟩) (by rintro ⟨⟩)
    | cons b t =>
      simp only [List.map_cons, List.cons_lex_cons_iff]
      constructor
      · rintro (h | ⟨h, h2⟩)
        · exact Or.inl (hf.lt_iff_lt.mp h)
        · exact Or.inr ⟨hf.injective h, (ih t).mp h2⟩
      · rintro (h | ⟨rfl, h2⟩)
        · exact Or.inl (hf h)
        · exact Or.inr ⟨rfl, (ih t).mpr h2⟩

theorem lex_indices_image_iff {n n' : ℕ} [DecidableEq (Fin n')]
    (φ : Fin n → Fin n') (hφ : StrictMono φ) (J J' : Finset (Fin n)) :
    List.Lex (· < ·) (finset_indices (J.image φ)) (finset_indices (J'.image φ)) ↔
      List.Lex (· < ·) (finset_indices J) (finset_indices J') := by
  have hg : StrictMono (fun j : Fin n => ((φ j : Fin n') : ℕ)) :=
    fun a b h => Fin.val_strictMono (hφ h)
  have h1 := lex_map_iff _ hg (J.sort (· ≤ ·)) (J'.sort (· ≤ ·))
  have h2 := lex_map_iff (Fin.val : Fin n → ℕ) Fin.val_strictMono
    (J.sort (· ≤ ·)) (J'.sort (· ≤ ·))
  rw [finset_indices_image_strict_mono φ hφ J, finset_indices_image_strict_mono φ hφ J',
    finset_indices_eq_sorted, finset_indices_eq_sorted]
  exact h1.trans h2.symm

theorem finset_list_condition_2 : smooth_chart_condition :=
  fun _ _ f hf J J' _ => (lex_indices_image_iff f hf J J').symm

theorem finset_lex_iff_agree_below {α : Type*} [LinearOrder α] [DecidableEq α] (s t : Finset α) :
    (∃ a ∈ s, a ∉ t ∧ ∀ b ∈ t, b ∉ s → a < b) ↔
      (∃ a ∈ s, a ∉ t ∧ ∀ b, b < a → (b ∈ s ↔ b ∈ t)) := by
  constructor
  · rintro ⟨a, is_unit_of_invertible_change, hat, stable_subspace_of_commuting_span⟩
    have h_le_1732 : a ∈ (s \ t) ∪ (t \ s) :=
      Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨is_unit_of_invertible_change, hat⟩)
    have eva_108 : ((s \ t) ∪ (t \ s)).Nonempty := ⟨a, h_le_1732⟩
    have hme_104 : ((s \ t) ∪ (t \ s)).min' eva_108 ∈ (s \ t) ∪ (t \ s) :=
      Finset.min'_mem _ eva_108
    have hlo_102 : ((s \ t) ∪ (t \ s)).min' eva_108 ∈ s ∧ ((s \ t) ∪ (t \ s)).min' eva_108 ∉ t := by
      rcases Finset.mem_union.mp hme_104 with h | h
      · exact ⟨(Finset.mem_sdiff.mp h).1, (Finset.mem_sdiff.mp h).2⟩
      · obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp h
        exact absurd (Finset.min'_le ((s \ t) ∪ (t \ s)) a h_le_1732)
          (not_le.mpr (stable_subspace_of_commuting_span _ h1 h2))
    refine ⟨((s \ t) ∪ (t \ s)).min' eva_108, hlo_102.1, hlo_102.2, ?_⟩
    intro b hb
    have h_loc_15673 : b ∉ (s \ t) ∪ (t \ s) := fun h =>
      absurd (Finset.min'_le ((s \ t) ∪ (t \ s)) b h) (not_le.mpr hb)
    constructor
    · intro h
      by_contra h'
      exact h_loc_15673 (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨h, h'⟩))
    · intro h
      by_contra h'
      exact h_loc_15673 (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨h, h'⟩))
  · rintro ⟨a, is_unit_of_invertible_change, hat, stable_subspace_of_commuting_span⟩
    refine ⟨a, is_unit_of_invertible_change, hat, ?_⟩
    intro b hbt hbs
    rcases lt_trichotomy a b with h | rfl | h
    · exact h
    · exact absurd hbt hat
    · exact absurd ((stable_subspace_of_commuting_span b h).mpr hbt) hbs

def finite_index_value (n : ℕ) (j : Fin n) : ℕ := n - 1 - (j : ℕ)

theorem reverse_index_lt_iff {n : ℕ} (j j' : Fin n) :
    finite_index_value n j < finite_index_value n j' ↔ j' < j := by
  have hj := j.isLt
  have hj' := j'.isLt
  simp only [finite_index_value, Fin.lt_def]
  omega

theorem fin_index_injective_1 {n : ℕ} : Function.Injective (finite_index_value n) := by
  intro a b h
  have ha := a.isLt
  have hb := b.isLt
  have h' : n - 1 - (a : ℕ) = n - 1 - (b : ℕ) := h
  exact Fin.val_injective (by omega)

theorem chart_index_eq_sum_powers {n : ℕ} (J : Finset (Fin n)) :
    _root_.SchemeGeometry_7.chart_index J = ∑ e ∈ J.image (finite_index_value n), 2 ^ e := by
  have hinj : ∀ a ∈ J, ∀ b ∈ J, finite_index_value n a = finite_index_value n b → a = b :=
    fun a _ b _ h => fin_index_injective_1 h
  rw [Finset.sum_image hinj]
  rfl

theorem chart_index_lt_iff {n : ℕ} (J J' : Finset (Fin n)) :
    _root_.SchemeGeometry_7.chart_index J' < _root_.SchemeGeometry_7.chart_index J ↔
      (∃ a ∈ J, a ∉ J' ∧ ∀ b ∈ J', b ∉ J → a < b) := by
  simp only [chart_index_eq_sum_powers]
  rw [(Finset.geomSum_lt_geomSum_iff_toColex_lt_toColex (le_refl 2)).trans
    Finset.Colex.toColex_lt_toColex_iff_exists_forall_lt]
  constructor
  · rintro ⟨e, he, lie_bracket_eq_zero_of_ne, hmax⟩
    obtain ⟨a, haJ, rfl⟩ := Finset.mem_image.mp he
    refine ⟨a, haJ, ?_, ?_⟩
    · intro h_mem_1630
      exact lie_bracket_eq_zero_of_ne (Finset.mem_image_of_mem _ h_mem_1630)
    · intro b hb h_loc_21236
      have hb1 : finite_index_value n b ∈ J'.image (finite_index_value n) := Finset.mem_image_of_mem _ hb
      have hb2 : finite_index_value n b ∉ J.image (finite_index_value n) := by
        intro hmem
        obtain ⟨c, hc, h_loc_5494⟩ := Finset.mem_image.mp hmem
        have hcb : c = b := fin_index_injective_1 h_loc_5494
        rw [hcb] at hc
        exact h_loc_21236 hc
      exact (reverse_index_lt_iff b a).mp (hmax _ hb1 hb2)
  · rintro ⟨a, haJ, h_mem_1630, stable_subspace_of_commuting_span⟩
    refine ⟨finite_index_value n a, Finset.mem_image_of_mem _ haJ, ?_, ?_⟩
    · intro hmem
      obtain ⟨c, hc, h_loc_5494⟩ := Finset.mem_image.mp hmem
      have hca : c = a := fin_index_injective_1 h_loc_5494
      rw [hca] at hc
      exact h_mem_1630 hc
    · rintro f hf h_loc_16311
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hf
      have h_loc_21236 : b ∉ J := by
        intro h_loc_21236
        exact h_loc_16311 (Finset.mem_image_of_mem _ h_loc_21236)
      exact (reverse_index_lt_iff b a).mpr (stable_subspace_of_commuting_span b hb h_loc_21236)

private theorem lex_lt_iff_least_difference {α : Type*} [LinearOrder α] :
    ∀ (L L' : List α), L.length = L'.length → List.Pairwise (· < ·) L →
      List.Pairwise (· < ·) L' →
      (List.Lex (· < ·) L L' ↔ ∃ a ∈ L, a ∉ L' ∧ ∀ b ∈ L', b ∉ L → a < b) := by
  intro L
  induction L with
  | nil =>
    intro L' hlen _ _
    cases L' with
    | nil =>
      constructor
      · intro h
        cases h
      · rintro ⟨a, ha, -⟩
        simp at ha
    | cons b t => simp at hlen
  | cons a s ih =>
    intro L' hlen hs hL'
    cases L' with
    | nil => simp at hlen
    | cons b t =>
      rw [List.pairwise_cons] at hs hL'
      have hlen' : s.length = t.length := by simpa using hlen
      rw [List.cons_lex_cons_iff]
      rcases lt_trichotomy a b with hab | hab | hab
      · constructor
        · intro _
          refine ⟨a, by simp, ?_, ?_⟩
          · intro hmem
            rcases List.mem_cons.mp hmem with h | h
            · rw [h] at hab
              exact absurd hab (lt_irrefl b)
            · exact absurd (hL'.1 a h) (not_lt.mpr hab.le)
          · intro y hy _
            rcases List.mem_cons.mp hy with h | h
            · rw [h]
              exact hab
            · exact lt_trans hab (hL'.1 y h)
        · intro _
          exact Or.inl hab
      · subst hab
        have h_loc_16370 := ih t hlen' hs.2 hL'.2
        constructor
        · rintro (h | ⟨-, h⟩)
          · exact absurd h (lt_irrefl _)
          · obtain ⟨x, hxs, hxt, stable_subspace_of_commuting_span⟩ := h_loc_16370.mp h
            refine ⟨x, List.mem_cons.mpr (Or.inr hxs), ?_, ?_⟩
            · intro hx
              rcases List.mem_cons.mp hx with heq | hx
              · rw [heq] at hxs
                exact absurd (hs.1 _ hxs) (lt_irrefl _)
              · exact hxt hx
            · intro y hy h_loc_7254
              rcases List.mem_cons.mp hy with heq | hy
              · refine absurd ?_ h_loc_7254
                rw [heq]
                simp
              · exact stable_subspace_of_commuting_span y hy (fun uniform_points_of_torsion_orbit_sum => h_loc_7254 (List.mem_cons.mpr (Or.inr uniform_points_of_torsion_orbit_sum)))
        · rintro ⟨x, hx, hxn, stable_subspace_of_commuting_span⟩
          refine Or.inr ⟨rfl, h_loc_16370.mpr ?_⟩
          have hxs : x ∈ s := by
            rcases List.mem_cons.mp hx with h | h
            · refine absurd ?_ hxn
              rw [h]
              simp
            · exact h
          refine ⟨x, hxs, ?_, ?_⟩
          · intro hxt
            exact hxn (List.mem_cons.mpr (Or.inr hxt))
          · intro y hy uniform_points_of_torsion_orbit_sum
            refine stable_subspace_of_commuting_span y (List.mem_cons.mpr (Or.inr hy)) ?_
            intro hy'
            rcases List.mem_cons.mp hy' with h | h
            · rw [h] at hy
              exact absurd (hL'.1 _ hy) (lt_irrefl _)
            · exact uniform_points_of_torsion_orbit_sum h
      · constructor
        · rintro (h | ⟨h, -⟩)
          · exact absurd h (not_lt.mpr hab.le)
          · rw [h] at hab
            exact absurd hab (lt_irrefl b)
        · rintro ⟨x, hx, hxn, stable_subspace_of_commuting_span⟩
          have hbs : b ∉ a :: s := by
            intro hb
            rcases List.mem_cons.mp hb with h | h
            · rw [h] at hab
              exact absurd hab (lt_irrefl a)
            · exact absurd (hs.1 b h) (not_lt.mpr hab.le)
          have hxb : x < b := stable_subspace_of_commuting_span b (by simp) hbs
          have hax : a ≤ x := by
            rcases List.mem_cons.mp hx with h | h
            · exact le_of_eq h.symm
            · exact le_of_lt (hs.1 x h)
          exact absurd hxb (not_lt.mpr (le_trans hab.le hax))

theorem lex_iff_indices_lex {n : ℕ} (J J' : Finset (Fin n)) (hcard : J.card = J'.card) :
    _root_.SchemeGeometry_7.chart_index J' < _root_.SchemeGeometry_7.chart_index J ↔
      List.Lex (· < ·) (finset_indices J) (finset_indices J') := by
  have hlen : (J.sort (· ≤ ·)).length = (J'.sort (· ≤ ·)).length := by
    rw [Finset.length_sort, Finset.length_sort, hcard]
  have h_le_3003 : List.Pairwise (· < ·) (J.sort (· ≤ ·)) := (Finset.sortedLT_sort J).pairwise
  have h_le_7984 : List.Pairwise (· < ·) (J'.sort (· ≤ ·)) := (Finset.sortedLT_sort J').pairwise
  have is_unit_of_matrix_base_change := lex_map_iff (Fin.val : Fin n → ℕ) Fin.val_strictMono
    (J.sort (· ≤ ·)) (J'.sort (· ≤ ·))
  have hA := lex_lt_iff_least_difference (J.sort (· ≤ ·)) (J'.sort (· ≤ ·)) hlen h_le_3003 h_le_7984
  have hfin : (∃ a ∈ J.sort (· ≤ ·), a ∉ J'.sort (· ≤ ·) ∧
      ∀ b ∈ J'.sort (· ≤ ·), b ∉ J.sort (· ≤ ·) → a < b) ↔
      (∃ a ∈ J, a ∉ J' ∧ ∀ b ∈ J', b ∉ J → a < b) := by
    simp only [Finset.mem_sort]
  rw [finset_indices_eq_sorted, finset_indices_eq_sorted]
  exact (chart_index_lt_iff J J').trans (hfin.symm.trans (hA.symm.trans is_unit_of_matrix_base_change.symm))

theorem chart_index_injective {n : ℕ} :
    Function.Injective (fun J : Finset (Fin n) => _root_.SchemeGeometry_7.chart_index J) := by
  intro J J' h
  have blo_104 := chart_index_eq_sum_powers J
  have hJ' := chart_index_eq_sum_powers J'
  have h1 : (∑ e ∈ J.image (finite_index_value n), 2 ^ e) = (∑ e ∈ J'.image (finite_index_value n), 2 ^ e) := by
    rw [← blo_104, ← hJ']
    exact h
  exact Finset.image_injective fin_index_injective_1 (Finset.geomSum_injective (le_refl 2) h1)

end BlowupSequence

end SchemeGeometry_7
