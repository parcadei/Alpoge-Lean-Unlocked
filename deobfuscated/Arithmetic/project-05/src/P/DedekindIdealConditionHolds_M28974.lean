module
public import P.IndexBlockHypothesis_M62425

@[expose] public section

noncomputable section

namespace w_arith.uniform_boundedness_of_preperiodic_points

namespace dedekind_ideal_condition_10

variable {F : Type} [Field F] [CharZero F] (E : IntermediateField ℚ F)

def map_pair_coordinates (x : Fin 2 → E) : Fin 2 → F := fun i => (x i : F)

lemma coordinate_map_ne_zero_1 {x : Fin 2 → E} (hx : x ≠ 0) : map_pair_coordinates E x ≠ 0 := by
  intro h0
  apply hx
  funext i
  have := congrFun h0 i
  simpa [map_pair_coordinates] using this

lemma map_coordinates_smul (a : E) (x : Fin 2 → E) : map_pair_coordinates E (a • x) = (a : F) • map_pair_coordinates E x := by
  funext i
  simp [map_pair_coordinates]

def projective_line_map (Q : Projectivization E (Fin 2 → E)) : Projectivization F (Fin 2 → F) :=
  Projectivization.mk F (map_pair_coordinates E Q.rep) (coordinate_map_ne_zero_1 E Q.rep_nonzero)

lemma projective_map_mk (x : Fin 2 → E) (hx : x ≠ 0) :
    projective_line_map E (Projectivization.mk E x hx) = Projectivization.mk F (map_pair_coordinates E x) (coordinate_map_ne_zero_1 E hx) := by
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep E x hx
  unfold projective_line_map
  rw [Projectivization.mk_eq_mk_iff']
  exact ⟨((a : E) : F), by rw [← ha, Units.smul_def, map_coordinates_smul]⟩

end dedekind_ideal_condition_10

open dedekind_ideal_condition_10 in
theorem dedekind_ideal_condition_holds : dedekind_ideal_condition_10 := by
  intro h_inj_100 h_loc_23907 F _ _ E δ f h c hc hf hE B hB
  have key : ∀ (x : Fin 2 → E) (hx : x ≠ 0), f.projective_iterates_proportional (map_pair_coordinates E x) →
      Projectivization.mk F (map_pair_coordinates E x) (coordinate_map_ne_zero_1 E hx) ∈
        projective_line_map E '' {Q : Projectivization E (Fin 2 → E) | h.projective_iterates_proportional Q.rep} := by
    intro x hx hfx
    refine ⟨Projectivization.mk E x hx, ?_, projective_map_mk E x hx⟩
    obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep E x hx
    show h.projective_iterates_proportional (Projectivization.mk E x hx).rep
    rw [← ha, Units.smul_def, h_loc_23907 _ _ h _ _ a.ne_zero, h_inj_100 F E δ f h c hc hf x]
    exact hfx
  have hsub : {P : Projectivization F (Fin 2 → F) | f.projective_iterates_proportional P.rep} ⊆
      projective_line_map E '' {Q : Projectivization E (Fin 2 → E) | h.projective_iterates_proportional Q.rep} := by
    intro P hP
    have hP' : f.projective_iterates_proportional P.rep := hP
    have hr := P.rep_nonzero
    by_cases h1 : P.rep 1 = 0
    · have h0 : P.rep 0 ≠ 0 := by
        intro h0
        apply hr
        funext i
        fin_cases i <;> simp [h0, h1]
      have wed_100 : P.rep = P.rep 0 • ![(1 : F), 0] := by
        funext i
        fin_cases i <;> simp [h1]
      have hx : (![1, 0] : Fin 2 → E) ≠ 0 := fun h0 => one_ne_zero (congrFun h0 0)
      have hc' : map_pair_coordinates E ![1, 0] = ![(1 : F), 0] := by
        funext i
        fin_cases i <;> simp [map_pair_coordinates]
      have hfx : f.projective_iterates_proportional (map_pair_coordinates E ![1, 0]) := by
        rw [hc', ← h_loc_23907 _ _ f _ _ h0, ← wed_100]
        exact hP'
      convert key _ hx hfx using 1
      rw [← Projectivization.mk_rep P, Projectivization.mk_eq_mk_iff']
      exact ⟨P.rep 0, by rw [hc', ← wed_100]⟩
    · set t := P.rep 0 / P.rep 1 with ht
      have wed_100 : P.rep = P.rep 1 • ![t, 1] := by
        funext i
        fin_cases i <;> simp [ht, mul_div_cancel₀ _ h1]
      have htp : f.projective_iterates_proportional ![t, 1] := by
        rw [← h_loc_23907 _ _ f _ _ h1, ← wed_100]
        exact hP'
      have h_mem_58 := hE t htp
      have hx : (![⟨t, h_mem_58⟩, 1] : Fin 2 → E) ≠ 0 := fun h0 => one_ne_zero (congrFun h0 1)
      have hc' : map_pair_coordinates E ![⟨t, h_mem_58⟩, 1] = ![t, 1] := by
        funext i
        fin_cases i <;> simp [map_pair_coordinates]
      have hfx : f.projective_iterates_proportional (map_pair_coordinates E ![⟨t, h_mem_58⟩, 1]) := by
        rw [hc']
        exact htp
      convert key _ hx hfx using 1
      rw [← Projectivization.mk_rep P, Projectivization.mk_eq_mk_iff']
      exact ⟨P.rep 1, by rw [hc', ← wed_100]⟩
  calc {P : Projectivization F (Fin 2 → F) | f.projective_iterates_proportional P.rep}.encard
      ≤ (projective_line_map E '' {Q : Projectivization E (Fin 2 → E) | h.projective_iterates_proportional Q.rep}).encard :=
        Set.encard_le_encard hsub
    _ ≤ {Q : Projectivization E (Fin 2 → E) | h.projective_iterates_proportional Q.rep}.encard := Set.encard_image_le _ _
    _ ≤ B := hB

end w_arith.uniform_boundedness_of_preperiodic_points
