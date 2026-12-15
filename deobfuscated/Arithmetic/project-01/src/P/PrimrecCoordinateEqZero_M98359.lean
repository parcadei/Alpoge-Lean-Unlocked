import P.IsHypersurfacePresentation_M09621

set_option autoImplicit false
namespace estimate_le_of_index_le.PrimitiveRecursion_1
open estimate_le_of_index_le.ConvexCoordinateChart estimate_le_of_index_le.ConvexCoordinateChart.period_endomorphism_algebra Function

theorem graph_imp (L : ArithmeticGraphSystem) {P Q : ℕ → (ℕ → ℂ) → Prop} (p : L.G P) (q : L.G Q) : L.G fun k t => P k t → Q k t := by
  simpa only [not_and, not_not] using L.not _ (L.and _ _ p (L.not _ q))
theorem pri_109 (L : ArithmeticGraphSystem) {v : ℕ → ℕ} (h : Primrec v) : L.G fun k t => t (v k) = 0 := by
  simpa only [comp_apply, left_eq_add] using L.exists_polynomial_lift_with_support _ id (fun k _ => v k) L.add Primrec.id (h.comp Primrec.fst)
theorem primrec_rel_unpair (L : ArithmeticGraphSystem) {m : ℕ → ℕ → Prop} (h : PrimrecRel m) : L.G fun k _ => m k.unpair.1 k.unpair.2 :=
  L.nat _ (h.comp (Primrec.fst.comp Primrec.unpair) (Primrec.snd.comp Primrec.unpair))
theorem exists_nonzero_unit_weight_parametrization {v : ℕ → ℕ} (h : Primrec v) : Primrec fun k => 2 * v k + 1 := Primrec.nat_double_succ.comp h
theorem interleave_odd (t u : ℕ → ℂ) (n : ℕ) : exists_iterate_close_to_constant t u (2 * n + 1) = u n := by
  rw [exists_iterate_close_to_constant, ite_eq_right (by omega), show (2 * n + 1) / 2 = n by omega]

variable {Γ : BoundedCoefficientFamily} {ι : Γ.α → Type} [∀ a, period_endomorphism_algebra (ι a)]
theorem definable_imp {P Q : Γ.α → Prop} (p : DefinableFormula Γ P) (q : DefinableFormula Γ Q) : DefinableFormula Γ fun a => P a → Q a :=
  p.elim fun _ p => q.elim fun _ q => ⟨_, graph_imp _ p.1 q.1, fun a => imp_congr (p.2 a) (q.2 a)⟩
theorem definable_forall_index (T : SelfAdjointLieProjection Γ ι) {P : ∀ a, ι a → Prop} (h : DefinableFormula (Γ.reindex_sigma_of_admissible ι) fun z => P z.1 z.2) : DefinableFormula Γ fun a => ∀ i, P a i := by
  obtain ⟨b, m, pb, pm, t⟩ := T
  obtain ⟨P', g, e⟩ := h
  refine ⟨_, Γ.L.exists_uniform_lattice_bound_1 _ b (graph_imp _ (primrec_rel_unpair _ pm) g) pb, fun a => ⟨fun h n _ u => ?_, fun h i => (e ⟨a, i⟩).2 (h _ ((t a).1 i) ?_)⟩⟩
  · rw [Nat.unpair_pair] at u
    obtain ⟨i, rfl⟩ := ((t a).2 n).1 u
    exact (e ⟨a, i⟩).1 (h i)
  · rw [Nat.unpair_pair]
    exact ((t a).2 _).2 ⟨i, rfl⟩
theorem definable_forall_element (T : SelfAdjointLieProjection Γ ι) {P : ∀ a, (ι a → ℂ) → Prop} (h : DefinableFormula (Γ.valuation_nat_eq_one_of_comap_eq ι) fun z => P z.1 z.2) : DefinableFormula Γ fun a => ∀ x, P a x := by
  obtain ⟨b, m, pb, pm, t⟩ := T
  obtain ⟨P', g, e⟩ := h
  refine ⟨_, Γ.L.all _ b (graph_imp _ (Γ.L.exists_uniform_lattice_bound_1 _ b (graph_imp _ (Γ.L.not _ (primrec_rel_unpair _ pm)) (pri_109 _ (exists_nonzero_unit_weight_parametrization (Primrec.snd.comp Primrec.unpair)))) pb) g) pb, fun a => ?_⟩
  simp only [Nat.unpair_pair, interleave_odd, (t a).2]
  refine ⟨fun h u u1 mem_subfield_of_algebraic_sequence => ?_, fun h x => (e ⟨a, x⟩).2 (h _ (fun n l => extend_apply' _ _ _ fun ⟨i, w⟩ => (w ▸ (t a).1 i).not_ge l) fun n _ w => extend_apply' _ _ _ w)⟩
  have : u = extend cd (fun i : ι a => u (cd i)) 0 := funext fun n => by
    by_cases w : ∃ i : ι a, cd i = n
    · obtain ⟨i, rfl⟩ := w
      rw [inj.extend_apply]
    · rw [extend_apply' _ _ _ w]
      exact (lt_or_ge n _).elim (mem_subfield_of_algebraic_sequence n · w) (u1 n)
  rw [this]
  exact (e ⟨a, _⟩).1 (h _)
theorem decomposition_coeff_scale (T : SelfAdjointLieProjection Γ ι) {x : ∀ a, ι a → ℂ} (h : complex_coordinate_condition Γ x) : DefinableFormula ((Γ.valuation_nat_eq_one_of_comap_eq ι).reindex_sigma_of_admissible fun z => ι z.1) fun z => z.1.2 z.2 = x z.1.1 z.2 := by
  obtain ⟨b, m, pb, -, t⟩ := T
  obtain ⟨Q, g, e⟩ := h
  refine ⟨_, Γ.L.exists_polynomial_lift_with_support Q id (fun k n => if n % 2 = 0 then n else if n = 1 then 2 * k.unpair.2 + 1 else 2 * b k.unpair.1 + 1) g Primrec.id
    (Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.snd (Primrec.const 2)) (Primrec.const 0)) Primrec.snd
      (Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const 1)) ((exists_nonzero_unit_weight_parametrization (Primrec.snd.comp Primrec.unpair)).comp Primrec.fst)
        ((exists_nonzero_unit_weight_parametrization (pb.comp (Primrec.fst.comp Primrec.unpair))).comp Primrec.fst))), fun ⟨⟨a, y⟩, i⟩ => (e ⟨⟨a, i⟩, fun _ => y i⟩).trans (congrArg (Q _) (funext fun n => ?_)).to_iff⟩
  simp only [comp_apply, Nat.unpair_pair]
  split_ifs with p q
  · simp only [exists_iterate_close_to_constant, p, ite_true]
  · rw [q, interleave_odd, inj.extend_apply]
    exact (interleave_odd _ _ 0).trans (inj.extend_apply _ _ ())
  · rw [interleave_odd, extend_apply' _ _ _ fun ⟨j, w⟩ => ((t a).1 j).ne w, exists_iterate_close_to_constant, ite_eq_right p]
    exact extend_apply' _ _ _ fun ⟨_, (w : 0 = n / 2)⟩ => by omega

theorem derivation_pairing_1 : definable_formula_closure_condition := ⟨fun Γ _ _ ⟨_, g, e⟩ => ⟨⟨_, Γ.L.not _ g, fun a => (e a).not⟩, fun ⟨_, g', e'⟩ => ⟨_, Γ.L.and _ _ g g', fun a => (e a).and (e' a)⟩⟩,
  fun Γ _ ⟨q, h, e⟩ => ⟨_, Γ.L.nat q h, e⟩, fun Γ ι _ _ T => ⟨fun _ => definable_forall_index T, fun P h => ⟨definable_forall_element T h, fun x v => by
    have T' : SelfAdjointLieProjection (Γ.valuation_nat_eq_one_of_comap_eq ι) fun z => ι z.1 := T.imp fun _ => Exists.imp fun _ u => ⟨u.1, u.2.1, fun z => u.2.2 z.1⟩
    simpa only [← funext_iff, forall_eq] using definable_forall_element T (P := fun a y => (∀ i, y i = x a i) → P a y)
      (definable_imp (definable_forall_index T' (P := fun z i => z.2 i = x z.1 i) (decomposition_coeff_scale T v)) h)⟩⟩⟩
end estimate_le_of_index_le.PrimitiveRecursion_1
