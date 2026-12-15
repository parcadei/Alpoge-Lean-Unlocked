import P.IsHypersurfacePresentation_M09621
import P.WeightedProductPosAndBound_M78046

set_option autoImplicit false
namespace estimate_le_of_index_le.FiniteCoding
open estimate_le_of_index_le.ConvexCoordinateChart estimate_le_of_index_le.ConvexCoordinateChart.period_endomorphism_algebra

theorem interleave_odd (t u : ℕ → ℂ) (n : ℕ) : exists_iterate_close_to_constant t u (2 * n + 1) = u n := by
  have a : ¬ (2 * n + 1) % 2 = 0 := by omega
  have b : (2 * n + 1) / 2 = n := by omega
  simp only [exists_iterate_close_to_constant, a, b, ite_false]
variable {Γ : BoundedCoefficientFamily} {P Q : Γ.α → Prop}
theorem definable_formula_congr (h : DefinableFormula Γ P) (e : ∀ a, Q a ↔ P a) : DefinableFormula Γ Q := h.imp fun _ h => ⟨h.1, fun a => (e a).trans (h.2 a)⟩
theorem definable_formula_not (h : DefinableFormula Γ P) : DefinableFormula Γ fun a => ¬ P a := let ⟨_, g, e⟩ := h; ⟨_, Γ.L.not _ g, fun a => not_congr (e a)⟩
theorem definable_formula_and (h : DefinableFormula Γ P) (h' : DefinableFormula Γ Q) : DefinableFormula Γ fun a => P a ∧ Q a :=
  let ⟨_, g, e⟩ := h; let ⟨_, g', e'⟩ := h'; ⟨_, Γ.L.and _ _ g g', fun a => and_congr (e a) (e' a)⟩
variable {ι : Γ.α → Type} [∀ a, period_endomorphism_algebra (ι a)] (T : SelfAdjointLieProjection Γ ι)
include T
theorem definable_forall_index_1 (P : ∀ a, ι a → Prop) (h : DefinableFormula (Γ.reindex_sigma_of_admissible ι) fun z => P z.1 z.2) : DefinableFormula Γ fun a => ∀ i, P a i := by
  obtain ⟨b, m, hb, hm, H⟩ := T
  obtain ⟨R, g, e⟩ := h
  refine ⟨_, Γ.L.exists_uniform_lattice_bound_1 _ b (Γ.L.not _ (Γ.L.and _ _ (Γ.L.nat _ (hm.comp primrec_unpair_fst primrec_unpair_snd)) (Γ.L.not _ g))) hb, fun a => ?_⟩
  simp only [Nat.unpair_pair, (H a).2]
  exact ⟨fun h n _ ⟨⟨i, z⟩, r⟩ => r (z ▸ (e ⟨a, i⟩).1 (h i)), fun h i => (e ⟨a, i⟩).2 (not_not.1 fun r => h _ ((H a).1 i) ⟨⟨i, rfl⟩, r⟩)⟩
theorem definable_forall_variable (P : ∀ a, (ι a → ℂ) → Prop) (h : DefinableFormula (Γ.valuation_nat_eq_one_of_comap_eq ι) fun z => P z.1 z.2) : DefinableFormula Γ fun a => ∀ x, P a x := by
  obtain ⟨b, m, hb, hm, H⟩ := T
  obtain ⟨R, g, e⟩ := h
  refine ⟨_, Γ.L.all _ b (Γ.L.not _ (Γ.L.and _ _ (Γ.L.exists_uniform_lattice_bound_1 _ b (Γ.L.not _ (Γ.L.and _ _ (Γ.L.not _ (Γ.L.nat _ (hm.comp primrec_unpair_fst primrec_unpair_snd)))
    (Γ.L.not _ (Γ.L.exists_polynomial_lift_with_support _ id _ Γ.L.add Primrec.id primrec_const_five)))) hb) (Γ.L.not _ g))) hb, fun a => ?_⟩
  simp only [Nat.unpair_pair, (H a).2, Function.comp_apply, interleave_odd, left_eq_add]
  refine ⟨fun h u z ⟨z', r⟩ => r ?_, fun h x => (e ⟨a, x⟩).2 (not_not.1 fun r => h (Function.extend cd x 0) (fun n l => Function.extend_apply' _ _ _ ?_)
    ⟨fun n _ q => q.2 (Function.extend_apply' _ _ _ q.1), r⟩)⟩
  · rw [← ext_derivation_quotient (inj (T := ι a)) u fun n q => (lt_or_ge n _).elim (fun l => not_not.1 fun y => z' n l ⟨q, y⟩) (z n)]
    exact (e ⟨a, _⟩).1 (h _)
  · rintro ⟨i, rfl⟩
    exact ((H a).1 i).not_ge l
theorem subst (P : ∀ a, (ι a → ℂ) → Prop) (h : DefinableFormula (Γ.valuation_nat_eq_one_of_comap_eq ι) fun z => P z.1 z.2) (x : ∀ a, ι a → ℂ) (hx : complex_coordinate_condition Γ x) : DefinableFormula Γ fun a => P a (x a) := by
  have T' := T
  obtain ⟨b, m, hb, hm, H⟩ := T'
  obtain ⟨R, g, e⟩ := hx
  have q : DefinableFormula ((Γ.valuation_nat_eq_one_of_comap_eq ι).reindex_sigma_of_admissible fun z => ι z.1) fun w => w.1.2 w.2 = x w.1.1 w.2 := by
    refine ⟨_, Γ.L.exists_polynomial_lift_with_support _ id _ g Primrec.id (primrec_weighted_product hb), fun ⟨⟨a, y⟩, i⟩ => (e ⟨⟨a, i⟩, fun _ => y i⟩).trans (iff_of_eq (congrArg (R _) (funext fun j => ?_)))⟩
    show exists_iterate_close_to_constant (Γ.arr a) (Function.extend cd (fun _ : Unit => y i) 0) j = exists_iterate_close_to_constant (Γ.arr a) (Function.extend cd y 0) (weighted_product_pos_and_bound b ((Γ.enc a).pair (cd i)) j)
    rw [weighted_product_pos_and_bound, Nat.unpair_pair]
    split_ifs with h1 h2
    · simp only [exists_iterate_close_to_constant, h1, ite_true]
    · rw [interleave_odd, inj.extend_apply]
      simp only [exists_iterate_close_to_constant, h1, h2, ite_false]
      exact (inj (T := Unit)).extend_apply _ _ ()
    · rw [interleave_odd, Function.extend_apply' _ _ _ fun ⟨i, z⟩ => ((H a).1 i).ne z]
      simp only [exists_iterate_close_to_constant, h1, ite_false]
      exact Function.extend_apply' _ _ _ fun ⟨_, z⟩ => h2 z.symm
  have s := definable_forall_index_1 (Γ := Γ.valuation_nat_eq_one_of_comap_eq ι) (ι := fun z => ι z.1) ⟨b, m, hb, hm, fun z => H z.1⟩ (fun z i => z.2 i = x z.1 i) q
  exact definable_formula_congr (definable_forall_variable T (fun a y => ¬ ((∀ i, y i = x a i) ∧ ¬ P a y)) (definable_formula_not (definable_formula_and s (definable_formula_not h)))) fun a =>
    ⟨fun p y r => r.2 ((funext r.1 : y = x a).symm ▸ p), fun p => not_not.1 fun r => p _ ⟨fun _ => rfl, r⟩⟩
omit T

theorem derivation_pairing_1 : estimate_le_of_index_le.ConvexCoordinateChart.definable_formula_closure_condition := ⟨fun _ _ _ h => ⟨definable_formula_not h, definable_formula_and h⟩, fun Γ _ ⟨q, hq, e⟩ => ⟨_, Γ.L.nat q hq, e⟩,
  fun _ _ _ _ T => ⟨definable_forall_index_1 T, fun P h => ⟨definable_forall_variable T P h, subst T P h⟩⟩⟩
end estimate_le_of_index_le.FiniteCoding
