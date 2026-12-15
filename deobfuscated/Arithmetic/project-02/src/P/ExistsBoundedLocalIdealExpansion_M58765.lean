import P.OrderedRootData_M33554

noncomputable section

namespace w_arith.EffectiveForm_1.integrality_reduction

open V.SchemeSetting_1 SearchHeights_1

variable {α β : Type} [Primcodable α] [Primcodable β]

theorem uniform_padic_predicate_congr {R S : α → (ℕ → ℂ) → Prop} (h : uniform_padic_predicate R) (e : ∀ a x, S a x ↔ R a x) :
    uniform_padic_predicate S := by
  obtain ⟨E, hE, h⟩ := h
  exact ⟨E, hE, fun a x => (e a x).trans (h a x)⟩

theorem sequence_relation_congr_1 {R S : α → (ℕ → ℂ) → Prop} (h : sequence_relation_property R) (e : ∀ a x, S a x ↔ R a x) :
    sequence_relation_property S :=
  ⟨uniform_padic_predicate_congr h.1 e, uniform_padic_predicate_congr h.2 fun a x => not_congr (e a x)⟩

theorem coefficient_product_eq_indicator_mul {φ ψ : α → (ℕ → ℂ) → ℂ} (h : RingExpr φ) (e : ∀ a x, ψ a x = φ a x) : RingExpr ψ := by
  rwa [show ψ = φ from funext fun a => funext fun x => e a x]

theorem sequence_relation_reindex (T : GrowthDualityHypotheses) {R : β → (ℕ → ℂ) → Prop} (h : sequence_relation_property R) {f : α → β}
    (hf : Computable f) {v : α × ℕ → ℕ} (wed_100 : Computable v) :
    sequence_relation_property fun a x => R (f a) fun i => x (v (a, i)) :=
  ⟨T.computation_data.comp h.1 hf wed_100, T.computation_data.comp h.2 hf wed_100⟩

theorem exists_bounded_local_ideal_expansion (T : GrowthDualityHypotheses) {φ : α → (ℕ → ℂ) → ℂ} (h : RingExpr φ) : sequence_relation_property fun a x => φ a x = 0 :=
  sequence_relation_congr_1 (T.term.eq h (T.term.int (f := fun _ : α => (0 : ℤ)) (Computable.const 0)))
    fun a x => by simp

theorem ring_expr_of_computable (T : GrowthDualityHypotheses) {c : α → Sea_100} (hc : Computable c) : RingExpr fun a x => (c a).val x :=
  T.term.val (φ := fun p x => x p.2) hc (T.term.var Computable.snd)

theorem ring_expr_shift (T : GrowthDualityHypotheses) {c : α → Sea_100} (hc : Computable c) :
    RingExpr fun a (z : ℕ → ℂ) => (c a).val fun i => z (i + 1) :=
  T.term.val (φ := fun p z => z (p.2 + 1)) hc (T.term.var (Computable.succ.comp Computable.snd))

@[reducible] def GeneratedFunctionAlgebra (q : List Sea_100 × Sea_100) (x : ℕ → ℂ) : Prop := (∀ c ∈ q.1, c.val x = 0) ∧ q.2.val x ≠ 0

theorem generated_algebra_sequence_relation (T : GrowthDualityHypotheses) : sequence_relation_property fun (q : List Sea_100 × Sea_100) x => GeneratedFunctionAlgebra q x := by
  have h0 : sequence_relation_property fun (p : (List Sea_100 × Sea_100) × Sea_100) x => p.2.val x = 0 :=
    exists_bounded_local_ideal_expansion T (ring_expr_of_computable T Computable.snd)
  have h1 := (T.term.list_witness_eq h0 (l := fun q : List Sea_100 × Sea_100 => q.1) Computable.fst).1
  have h2 := T.term.not (exists_bounded_local_ideal_expansion T (ring_expr_of_computable T (c := fun q : List Sea_100 × Sea_100 => q.2) Computable.snd))
  exact sequence_relation_congr_1 (T.term.and h1 h2) fun q x => Iff.rfl

abbrev FinitaryPlaceInvolution : Type := List Sea_100 × List Sea_100 × List Sea_100 × Sea_100 × ℕ

abbrev LatticeSpanningWitness : Type := List Sea_100 × Sea_100

abbrev ValuationOperatorBounds : Type := List FinitaryPlaceInvolution × List LatticeSpanningWitness

theorem computable_place_projection_1 : Computable fun p : FinitaryPlaceInvolution => p.1 := Computable.fst
theorem computable_snd_fst : Computable fun p : FinitaryPlaceInvolution => p.2.1 := Computable.fst.comp Computable.snd
theorem computable_place_component : Computable fun p : FinitaryPlaceInvolution => p.2.2.1 := Computable.fst.comp (Computable.snd.comp Computable.snd)
theorem computable_place_projection : Computable fun p : FinitaryPlaceInvolution => p.2.2.2.1 :=
  Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))
theorem computable_place_last_projection : Computable fun p : FinitaryPlaceInvolution => p.2.2.2.2 :=
  Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))

def LocalPeriodChart (p : FinitaryPlaceInvolution) (z : ℕ → ℂ) : ℂ := p.2.2.2.1.val (fun i => z (i + 1)) * z 0 ^ (p.2.2.2.2 + 1) +
  ((List.range (p.2.2.2.2 + 1)).map fun i => (p.2.1.getD i []).val (fun i => z (i + 1)) * z 0 ^ i).sum

def FilteredRationalSection (p : FinitaryPlaceInvolution) (z : ℕ → ℂ) : ℕ → ℂ :=
  exists_iterate_close_to_constant (fun i => z (i + 1)) fun j => (p.2.2.1.getD j []).val z / p.2.2.2.1.val fun i => z (i + 1)

@[reducible] def CoprimeTripleSequence (E : α → List Sea_100) (q : α × FinitaryPlaceInvolution) (z : ℕ → ℂ) : Prop :=
  GeneratedFunctionAlgebra (q.2.1, q.2.2.2.2.1) (fun i => z (i + 1)) ∧ LocalPeriodChart q.2 z = 0 ∧ ∃ c ∈ E q.1, c.val (FilteredRationalSection q.2 z) ≠ 0

theorem ring_expr_local_period_chart (T : GrowthDualityHypotheses) : RingExpr fun (p : FinitaryPlaceInvolution) z => LocalPeriodChart p z := by
  have hθ : RingExpr fun (_ : FinitaryPlaceInvolution) (z : ℕ → ℂ) => z 0 := T.term.var (f := fun _ => 0) (Computable.const 0)
  have h_loc_10794 : RingExpr fun (_ : FinitaryPlaceInvolution × ℕ) (z : ℕ → ℂ) => z 0 := T.term.var (f := fun _ => 0) (Computable.const 0)
  have hs : RingExpr fun (pi : FinitaryPlaceInvolution × ℕ) (z : ℕ → ℂ) =>
      (pi.1.2.1.getD pi.2 []).val (fun i => z (i + 1)) * z 0 ^ pi.2 :=
    T.term.mul (ring_expr_shift T ((Primrec.list_getD []).to_comp.comp (computable_snd_fst.comp Computable.fst) Computable.snd))
      (T.term.pow h_loc_10794 Computable.snd)
  have hsum := T.term.sum hs (l := fun p : FinitaryPlaceInvolution => List.range (p.2.2.2.2 + 1))
    (Primrec.list_range.to_comp.comp (Computable.succ.comp computable_place_last_projection))
  exact T.term.add (T.term.mul (ring_expr_shift T computable_place_projection) (T.term.pow hθ (Computable.succ.comp computable_place_last_projection))) hsum

theorem ring_expr_filtered_section (T : GrowthDualityHypotheses) : RingExpr fun (pj : FinitaryPlaceInvolution × ℕ) z => FilteredRationalSection pj.1 z pj.2 := by
  have hb : ComputablePred fun pj : FinitaryPlaceInvolution × ℕ => pj.2 % 2 = 0 :=
    (PrimrecRel.comp Primrec.eq (Primrec.nat_mod.comp Primrec.snd (Primrec.const 2))
      (Primrec.const 0)).computablePred
  have hA : RingExpr fun (pj : FinitaryPlaceInvolution × ℕ) (z : ℕ → ℂ) => z (pj.2 / 2 + 1) :=
    T.term.var (Computable.succ.comp (Primrec.nat_div.to_comp.comp Computable.snd (Computable.const 2)))
  have hB : RingExpr fun (pj : FinitaryPlaceInvolution × ℕ) (z : ℕ → ℂ) =>
      (pj.1.2.2.1.getD (pj.2 / 2) []).val z / pj.1.2.2.2.1.val fun i => z (i + 1) :=
    T.term.div (ring_expr_of_computable T ((Primrec.list_getD []).to_comp.comp (computable_place_component.comp Computable.fst)
      (Primrec.nat_div.to_comp.comp Computable.snd (Computable.const 2)))) (ring_expr_shift T (computable_place_projection.comp Computable.fst))
  exact coefficient_product_eq_indicator_mul (T.term.ite hb hA hB) fun pj z => rfl

theorem coprime_sequence_uniform_predicate (T : GrowthDualityHypotheses) {E : α → List Sea_100} (hE : Computable E) :
    uniform_padic_predicate fun (q : α × FinitaryPlaceInvolution) z => CoprimeTripleSequence E q z := by
  have h1 : uniform_padic_predicate fun (q : α × FinitaryPlaceInvolution) (z : ℕ → ℂ) => GeneratedFunctionAlgebra (q.2.1, q.2.2.2.2.1) fun i => z (i + 1) :=
    T.computation_data.comp (generated_algebra_sequence_relation T).1 (f := fun q : α × FinitaryPlaceInvolution => (q.2.1, q.2.2.2.2.1))
      ((computable_place_projection_1.comp Computable.snd).pair (computable_place_projection.comp Computable.snd))
      (v := fun real_coordinate : (α × FinitaryPlaceInvolution) × ℕ => real_coordinate.2 + 1) (Computable.succ.comp Computable.snd)
  have h2 : uniform_padic_predicate fun (q : α × FinitaryPlaceInvolution) (z : ℕ → ℂ) => LocalPeriodChart q.2 z = 0 :=
    (exists_bounded_local_ideal_expansion T (T.term.comp (ring_expr_local_period_chart T) (f := fun q : α × FinitaryPlaceInvolution => q.2) Computable.snd
      (v := fun real_coordinate : (α × FinitaryPlaceInvolution) × ℕ => real_coordinate.2) Computable.snd)).1
  have wed_100 : RingExpr fun (qc : (α × FinitaryPlaceInvolution) × Sea_100) (z : ℕ → ℂ) => qc.2.val (FilteredRationalSection qc.1.2 z) :=
    T.term.val (c := fun qc : (α × FinitaryPlaceInvolution) × Sea_100 => qc.2) Computable.snd
      (φ := fun (h_arg_10278 : ((α × FinitaryPlaceInvolution) × Sea_100) × ℕ) z => FilteredRationalSection h_arg_10278.1.1.2 z h_arg_10278.2)
      (T.term.comp (ring_expr_filtered_section T) (f := fun h_arg_10278 : ((α × FinitaryPlaceInvolution) × Sea_100) × ℕ => (h_arg_10278.1.1.2, h_arg_10278.2))
        ((Computable.snd.comp (Computable.fst.comp Computable.fst)).pair Computable.snd)
        (v := fun p : (((α × FinitaryPlaceInvolution) × Sea_100) × ℕ) × ℕ => p.2) Computable.snd)
  have h3 : uniform_padic_predicate fun (q : α × FinitaryPlaceInvolution) (z : ℕ → ℂ) => ∃ c ∈ E q.1, c.val (FilteredRationalSection q.2 z) ≠ 0 :=
    T.computation_data.any (R := fun (qc : (α × FinitaryPlaceInvolution) × Sea_100) z => qc.2.val (FilteredRationalSection qc.1.2 z) ≠ 0)
      (T.term.not (exists_bounded_local_ideal_expansion T wed_100)).1 (hE.comp Computable.fst)
  exact uniform_padic_predicate_congr (T.computation_data.and h1 (T.computation_data.and h2 h3)) fun q z => Iff.rfl

theorem cons_head_tail_1 (z : ℕ → ℂ) : bound_of_adjoint_spectral_condition (z 0) (fun i => z (i + 1)) = z := funext fun i => by cases i <;> rfl

theorem list_range_sum_eq_finset_sum_1 (g : ℕ → ℂ) (m : ℕ) : ((List.range m).map g).sum = ∑ i ∈ Finset.range m, g i := by
  induction m with
  | zero => simp
  | succ m ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

open Polynomial in
theorem exists_complex_root_of_leading_term (d : ℂ) (hd : d ≠ 0) (w : ℕ → ℂ) (n : ℕ) :
    ∃ θ : ℂ, d * θ ^ (n + 1) + ((List.range (n + 1)).map fun i => w i * θ ^ i).sum = 0 := by
  let f : ℂ[X] := C d * X ^ (n + 1) + ∑ i : Fin (n + 1), C (w i) * X ^ (i : ℕ)
  have h1 : (C d * X ^ (n + 1)).degree = ((n + 1 : ℕ) : WithBot ℕ) := degree_C_mul_X_pow _ hd
  have h2 : (∑ i : Fin (n + 1), C (w i) * X ^ (i : ℕ)).degree < (C d * X ^ (n + 1)).degree := by
    rw [h1]; exact degree_sum_fin_lt (fun i : Fin (n + 1) => w i)
  have exists_weighted_homogeneous_monic_relation : 0 < f.degree := by
    change 0 < (C d * X ^ (n + 1) + ∑ i : Fin (n + 1), C (w i) * X ^ (i : ℕ)).degree
    rw [degree_add_eq_left_of_degree_lt h2, h1]
    exact_mod_cast Nat.succ_pos n
  obtain ⟨θ, hθ⟩ := Complex.exists_root exists_weighted_homogeneous_monic_relation
  refine ⟨θ, ?_⟩
  have h := hθ.eq_zero
  simp only [f, eval_add, eval_mul, eval_C, eval_pow, eval_X, eval_finsetSum] at h
  rw [list_range_sum_eq_finset_sum_1, ← h, Fin.sum_univ_eq_sum_range (fun i => w i * θ ^ i)]

end w_arith.EffectiveForm_1.integrality_reduction
