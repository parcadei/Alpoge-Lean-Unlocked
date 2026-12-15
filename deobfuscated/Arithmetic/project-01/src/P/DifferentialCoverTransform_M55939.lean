import P.ExistsIntegralPolynomialSimpleRoot_M50358
import P.ValuationBaseChangeOfOrderOne_M52454

namespace ind_102.FormalPointLifts

open Polynomial Filter

variable {Ω : Type} [Field Ω] {P O : Set Ω}

abbrev UltrafilterFieldPresentation (Ω : Type) := Germ (hyperfilter ℕ : Filter ℕ) Ω

def star (P : Set Ω) : Set (UltrafilterFieldPresentation Ω) := {x | x.LiftPred (· ∈ P)}

theorem ultrafilter_eval_eq (w : ℕ → ℕ → Ω) (t : RingExpr) :
    (t.eval fun i => (w i : UltrafilterFieldPresentation Ω)) = ((fun m => t.eval fun i => w i m : ℕ → Ω) : UltrafilterFieldPresentation Ω) := by
  induction t with
  | var i => rfl
  | nat n => rfl
  | add a b h h' => rw [RingExpr.eval, h, h']; rfl
  | mul a b h h' => rw [RingExpr.eval, h, h']; rfl
  | neg a h => rw [RingExpr.eval, h]; rfl
  | inv a h => rw [RingExpr.eval, h]; rfl

omit [Field Ω] in
theorem ultrafilter_field_sequence_presentation (x : ℕ → Ω) (w : ℕ → ℕ → Ω) :
    (fun i => Nat.casesOn i (x : UltrafilterFieldPresentation Ω) fun i => (w i : UltrafilterFieldPresentation Ω) : ℕ → UltrafilterFieldPresentation Ω) =
      fun i => ((fun m => (Nat.casesOn i (x m) fun i => w i m : Ω) : ℕ → Ω) : UltrafilterFieldPresentation Ω) :=
  funext fun i => by cases i <;> rfl

theorem map_eval_two_eq_projection (φ : FormalPointLift) (w : ℕ → ℕ → Ω) : (φ.PolynomialTraceRealization (star P) (star O) fun i => (w i : UltrafilterFieldPresentation Ω)) ↔
    ∀ᶠ m in hyperfilter ℕ, φ.PolynomialTraceRealization P O fun i => w i m := by
  induction φ generalizing w with
  | eq a b => rw [FormalPointLift.PolynomialTraceRealization, ultrafilter_eval_eq, ultrafilter_eval_eq]; exact Germ.coe_eq
  | base a => rw [FormalPointLift.PolynomialTraceRealization, ultrafilter_eval_eq]; rfl
  | int a => rw [FormalPointLift.PolynomialTraceRealization, ultrafilter_eval_eq]; rfl
  | not φ ih => exact (not_congr (ih w)).trans Ultrafilter.eventually_not.symm
  | and φ ψ ih ih' => exact (and_congr (ih w) (ih' w)).trans eventually_and.symm
  | exists_polynomial_lift_with_support l φ ih => exact ih _
  | ex φ ih =>
    constructor
    · rintro ⟨x, hx⟩
      induction x using Germ.inductionOn with | h x => ?_
      rw [ultrafilter_field_sequence_presentation, ih] at hx
      exact hx.mono fun m k => ⟨_, k⟩
    · intro h
      obtain ⟨x, hx⟩ := Eventually.choice h
      exact ⟨x, by rwa [ultrafilter_field_sequence_presentation, ih]⟩

omit [Field Ω] in
theorem differential_cover_transform (v : ℕ → UltrafilterFieldPresentation Ω) : ∃ w : ℕ → ℕ → Ω, v = fun i => (w i : UltrafilterFieldPresentation Ω) := by
  choose w hw using fun i => Quotient.exists_rep (v i)
  exact ⟨w, funext fun i => (hw i).symm⟩

theorem integral_projective_family_star {p : ℕ} (h : IntegralProjectiveFamily p P O) : IntegralProjectiveFamily p (star P) (star O) := by
  obtain ⟨φ, -, k⟩ := approximate_derivation_pair
  refine approximate_derivation_iff_integral_family.1 fun n v => ?_
  obtain ⟨w, rfl⟩ := differential_cover_transform v
  rw [k, map_eval_two_eq_projection]
  exact Eventually.of_forall fun m => (k ..).1 (approximate_derivation_iff_integral_family.2 h n _)

def ultrafilter_presentation_condition (S : UltrafilterFieldPresentation Ω → Prop) : Prop :=
  ∃ T : ℕ → Ω → Prop, ∀ x : ℕ → Ω, S x ↔ ∀ᶠ m in hyperfilter ℕ, T m (x m)

theorem ultrafilter_valuation_condition {R : ∀ (Ω : Type) [Field Ω], Set Ω → Set Ω → Ω → (ℕ → Ω) → Prop}
    (h : polynomial_pair_relation fun (_ : ℕ) Ω _ P O v => R Ω P O (v 0) fun i => v (i + 1)) (v : ℕ → UltrafilterFieldPresentation Ω) :
    ultrafilter_presentation_condition fun x => R _ (star P) (star O) x v := by
  obtain ⟨φ, -, k⟩ := h
  obtain ⟨w, rfl⟩ := differential_cover_transform v
  refine ⟨fun m y => (φ 0).PolynomialTraceRealization P O fun i => Nat.casesOn i y fun i => w i m, fun x => ?_⟩
  rw [← map_eval_two_eq_projection, ← ultrafilter_field_sequence_presentation, ← k]
  rfl

theorem exists_forall_of_finite_prefix {S : ℕ → UltrafilterFieldPresentation Ω → Prop} (hS : ∀ i, ultrafilter_presentation_condition (S i))
    (h : ∀ k, ∃ x, ∀ i < k, S i x) : ∃ x, ∀ i, S i x := by
  classical
  choose T hT using hS
  have h1 : ∀ k, ∀ᶠ m in hyperfilter ℕ, ∃ y, ∀ i < k, T i m y := fun k => by
    obtain ⟨x, hx⟩ := h k
    induction x using Germ.inductionOn with | h x => ?_
    exact ((eventually_all_finite (Set.finite_lt_nat k)).2 fun i hi => (hT i x).1 (hx i hi)).mono
      fun m e => ⟨_, e⟩
  choose y hy using fun m => Nat.findGreatest_spec (P := fun k => ∃ y, ∀ i < k, T i m y)
    m.zero_le ⟨0, by simp⟩
  exact ⟨y, fun i => (hT i y).2 (((h1 (i + 1)).and
    ((eventually_ge_atTop (i + 1)).filter_mono Nat.hyperfilter_le_atTop)).mono
      fun m e => hy m i (Nat.le_findGreatest e.2 e.1))⟩

def valuation_sequence_condition_2 (N n : ℕ) (Ω : Type) [Field Ω] (P O : Set Ω) (x : Ω) (v : ℕ → Ω) : Prop :=
  x ∈ P ∧ (¬ ∃ a ∈ O, a * ∑ i ∈ Finset.range N, v (3 * i) * x ^ i =
    ∑ i ∈ Finset.range N, v (3 * i + 1) * x ^ i) ∧ ∃ y ∈ P, y ^ n = v 2 * x

theorem projective_relation_iff_valuation_and_root (P : Subfield Ω) (O : ValuationSubring P) (g h : P[X]) (n : ℕ) (c : P) :
    ∃ N v, ∀ x : P, valuation_sequence_condition_2 N n Ω P (Subtype.val '' (O : Set P)) x v ↔
      O.valuation (g.eval x) < O.valuation (h.eval x) ∧ ∃ y, y ^ n = c * x := by
  refine ⟨g.natDegree + h.natDegree + 1, fun i =>
    if i % 3 = 0 then g.coeff (i / 3) else if i % 3 = 1 then h.coeff (i / 3) else c, fun x => ?_⟩
  have e : ∀ i, (3 * i + 1) / 3 = i := fun i => by omega
  rw [eval_eq_sum_range' (p := g) (n := g.natDegree + h.natDegree + 1) (by omega),
    eval_eq_sum_range' (p := h) (n := g.natDegree + h.natDegree + 1) (by omega), ← not_le,
    O.valuation_le_iff]
  refine (and_iff_right x.2).trans (and_congr (not_congr ?_) ?_)
  · exact ⟨fun ⟨_, ⟨a, a1, rfl⟩, k⟩ => ⟨⟨a, a1⟩, Subtype.ext (by simpa [e] using k)⟩,
      fun ⟨a, k⟩ => ⟨_, ⟨a, a.2, rfl⟩, by simpa [e] using congrArg Subtype.val k⟩⟩
  · exact ⟨fun ⟨y, mixed_anticommutator_eq_scaled_delta, k⟩ => ⟨⟨y, mixed_anticommutator_eq_scaled_delta⟩, Subtype.ext k⟩, fun ⟨y, k⟩ => ⟨y, y.2, congrArg Subtype.val k⟩⟩

theorem relation_counting_bound_star {p : ℕ} [Fact p.Prime] (h : IntegralProjectiveFamily p P O) : RelationCountingBound p (star P) (star O) := by
  obtain ⟨h1, P', O', e1, e2, h2⟩ := integral_projective_family_star h
  refine ⟨h1, P', O', e1, e2, h2, fun g h n c k => ?_, fun a => ?_⟩
  · choose N v wed_100 using fun i => projective_relation_iff_valuation_and_root P' O' (g i) (h i) (n i) (c i)
    obtain ⟨x, hx⟩ := exists_forall_of_finite_prefix (S := fun i x => valuation_sequence_condition_2 (N i) (n i) _ (star P) (star O) x (v i))
      (fun i => ultrafilter_valuation_condition (by unfold valuation_sequence_condition_2; g_of_lefschetz_and_symmetric_operators) _) fun m => by
        obtain ⟨x, hx⟩ := k m
        rw [e1, e2]
        exact ⟨x, fun i hi => (wed_100 i x).2 (hx i hi)⟩
    rw [e1, e2] at hx
    exact ⟨⟨x, (hx 0).1⟩, fun i => (wed_100 i _).1 (hx i)⟩
  · obtain ⟨b, hb⟩ := exists_nonzero_rename_mem_prime P' a
    obtain ⟨x, hx⟩ := exists_forall_of_finite_prefix (S := fun N x => ¬ linear_transform_condition N (star P) b x)
      (fun N => ultrafilter_valuation_condition (O := O) (R := fun _ _ P _ x b => ¬ linear_transform_condition N P b x) (by unfold linear_transform_condition; g_of_lefschetz_and_symmetric_operators) _)
      (e1 ▸ exists_avoiding_finite_transforms (polynomial_condition_of_padic_ring h2) b)
    rw [e1] at hx ⊢
    exact ⟨x, fun k => (hb x k).elim hx⟩

end ind_102.FormalPointLifts

namespace ind_102

theorem cusp_derivation_estimate {p : ℕ} [Fact p.Prime] {Ω : Type} [Field Ω] {P O : Set Ω}
    (h : IntegralProjectiveFamily p P O) : ∃ (Ω' : Type) (_ : Field Ω') (P' O' : Set Ω'), RelationCountingBound p P' O' ∧
      ∀ φ : FormalPointLift, (φ.PolynomialTraceRealization P O fun _ => 0) ↔ φ.PolynomialTraceRealization P' O' fun _ => 0 := by
  exact ⟨_, _, _, _, FormalPointLifts.relation_counting_bound_star h,
    fun φ => Filter.eventually_const.symm.trans (FormalPointLifts.map_eval_two_eq_projection φ fun _ _ => 0).symm⟩

end ind_102
