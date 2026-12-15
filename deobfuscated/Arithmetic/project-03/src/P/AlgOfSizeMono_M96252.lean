module
public import P.ProjectiveImageCriterion_M90199
public import P.Jump_M35996
public import P.BombieriLangHeightConjectureHolds_M88644

@[expose] public section

noncomputable section
namespace w_arith.number_field_absolute_value_condition_33
open MvPolynomial w_arith.V.EffectiveForm_1 Fintype
open scoped Nat

private theorem alg_111 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ}
    (h : g ≤ g') (hx : Alg_102 g y x) : Alg_102 g' y x :=
  let ⟨H, hH, hb, hz⟩ := hx
  ⟨H, hH, ((bombieri_lang_height_conjecture_holds_1 _ Empty g g' H 0).1 h hb), hz⟩

theorem intermediate_field_integrality_holds_2 : point_coordinates_of_common_modulus_lift := by
  intro G G' hGG' hS E g ι κ μ _ _ _ w v hw wed_100 hκ
  classical
  obtain ⟨⟨-, -, -, -, har_101, h_arg_14177, -⟩, -⟩ := hS
  have hG : Num_100 G := hGG'.1
  have h_le_7478 : g ≤ G g := (hG.weight_lt_of_boundary_bound g).le
  obtain ⟨b, hbv, hlo_136, hind⟩ := exists_linearIndependent (gen w) (Set.range v)
  have : Finite b := (Set.finite_range v).subset hbv
  let : Fintype b := Fintype.ofFinite b
  choose pre hpre using fun x : b => hbv x.2
  have h_le_7601 : card b ≤ card (κ × μ) :=
    card_le_of_injective pre fun x x' hx => Subtype.ext (by rw [← hpre x, ← hpre x', hx])
  have hz : E.Inv_100 g (Subtype.val : b → E.K) :=
    ⟨wed_100.1, h_le_7601.trans wed_100.2.1, fun x => by rw [← hpre x]; exact wed_100.2.2 _⟩
  have hmem : ∀ p, v p ∈ Submodule.span (gen w) (Set.range (Subtype.val : b → E.K)) := fun p => by
    rw [Subtype.range_coe, hlo_136]
    exact Submodule.subset_span ⟨p, rfl⟩
  choose c hc h_le_1258 using fun p => h_arg_14177 E g ι b w Subtype.val (v p) hw hz (wed_100.2.2 p) (hmem p)
  have hwG : E.Inv_100 (G g) w :=
    ⟨hw.1.trans h_le_7478, hw.2.1.trans h_le_7478, fun l => alg_111 h_le_7478 (hw.2.2 l)⟩
  choose P Q hP hQ h_ne_zero_368 hPQ using fun p t => har_101 E (G g) ι w (c p t) hwG (hc p t).2 (hc p t).1
  let row : μ → b → κ → MvPolynomial ι ℤ := fun s t j =>
    ∏ j' : κ, if j' = j then P (j', s) t else Q (j', s) t
  have height_bihomogeneous_le : ∀ s t j, aeval w (row s t j) = c (j, s) t * ∏ j' : κ, aeval w (Q (j', s) t) := by
    intro s t j
    have hj : ∀ j', aeval w (if j' = j then P (j', s) t else Q (j', s) t) =
        (if j' = j then c (j, s) t else 1) * aeval w (Q (j', s) t) := by
      intro j'
      split_ifs with h
      · subst h
        rw [← hPQ, mul_comm]
      · rw [one_mul]
    simp only [row, map_prod, hj]
    rw [Finset.prod_mul_distrib]
    simp
  have hD : ∀ s t, ∏ j' : κ, aeval w (Q (j', s) t) ≠ 0 := fun s t =>
    Finset.prod_ne_zero_iff.2 fun j' _ => h_ne_zero_368 _ _
  let e := Fintype.equivFin (μ × b)
  refine ⟨card (μ × b), Matrix.of fun i j => row (e.symm i).1 (e.symm i).2 j,
    ⟨?_, fun i j => ?_⟩, ?_⟩
  ·
    have hlo_168 : g + g * g + g ≤ G g := by
      refine le_trans ?_ (hG.2 g)
      calc g + g * g + g ≤ (g + 2) ^ 2 := by nlinarith
        _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have hrows : card μ * card b ≤ g * g := by
      rcases Nat.eq_zero_or_pos (card κ) with h0 | h0
      · have : card b = 0 := by
          have := h_le_7601
          rw [card_prod, h0, zero_mul] at this
          omega
        simp [this]
      · have h1 : card μ ≤ g := le_trans (Nat.le_mul_of_pos_left _ h0) (card_prod κ μ ▸ wed_100.2.1)
        exact Nat.mul_le_mul h1 (h_le_7601.trans wed_100.2.1)
    have : card ι + card (Fin (card (μ × b))) + card κ ≤ g + g * g + g := by
      rw [card_fin, card_prod]
      have := hw.2.1
      omega
    exact hGG'.le (i := 1) (this.trans hlo_168) (by norm_num)
  ·
    have hb : Bounded_1 (card κ * G (G g)) (row (e.symm i).1 (e.symm i).2 j) :=
      ((bombieri_lang_height_conjecture_holds_1 ι κ (G (G g)) 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 _ _ fun j' _ => by
        split_ifs
        exacts [hP _ _, hQ _ _]).2
    refine (bombieri_lang_height_conjecture_holds_1 ι κ _ _ _ 0).1 (hGG'.le (i := 3) ?_ (by norm_num)) hb
    exact hG.mat_101 (i := 2) (hκ.trans (hG.le_iterate_of_growth 2 g)) le_rfl
  ·
    intro a ha
    have hsum : ∀ s t, ∑ j, a j * c (j, s) t ∈ gen w := fun s t =>
      sum_mem fun j _ => mul_mem (ha j) (hc (j, s) t).1
    have hlhs : ∀ s, ∑ j, a j * v (j, s) = ∑ t : b, (∑ j, a j * c (j, s) t) * t := by
      intro s
      simp_rw [h_le_1258, Finset.mul_sum, Finset.sum_mul, mul_assoc]
      exact Finset.sum_comm
    have hA : ∀ s t, ∑ j, aeval w (row s t j) * a j =
        (∏ j' : κ, aeval w (Q (j', s) t)) * ∑ j, a j * c (j, s) t := by
      intro s t
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [height_bihomogeneous_le]; ring
    constructor
    · intro h i
      have house_zero_2 := Fintype.linearIndependent_iff.1 hind (fun t => ⟨_, hsum (e.symm i).1 t⟩) (by
        simp only [IntermediateField.smul_def, smul_eq_mul]
        rw [← hlhs]
        exact h _) (e.symm i).2
      simp only [Matrix.of_apply]
      rw [hA, show ∑ j, a j * c (j, (e.symm i).1) (e.symm i).2 = 0 from
        congrArg Subtype.val house_zero_2, mul_zero]
    · intro h s
      rw [hlhs]
      refine Finset.sum_eq_zero fun t _ => ?_
      have h' := h (e (s, t))
      simp only [Matrix.of_apply, Equiv.symm_apply_apply] at h'
      rw [hA] at h'
      rw [(mul_eq_zero.1 h').resolve_left (hD s t), zero_mul]

end w_arith.number_field_absolute_value_condition_33
