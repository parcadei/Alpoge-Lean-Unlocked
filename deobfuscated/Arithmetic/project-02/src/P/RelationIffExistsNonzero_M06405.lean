import P.FirstIterateEqJointValue_M34534
noncomputable section
namespace w_arith.EffectiveForm_1.ComputablePolynomial
open MvPolynomial V.SchemeSetting_1 SearchHeights_1 Encodable
open scoped Classical

theorem uniform_projection_predicate (T : GrowthDualityHypotheses) : uniform_padic_predicate fun (a : List Sea_100 × ℕ) x => EffectiveForm_1.Proj a.1 a.2 x := by
  have wed_100 : Primrec fun s : (List Sea_100 × ℕ) × ℕ => if s.2 < 2 * s.1.2 then 2 * s.2 else 2 * s.2 + 1 :=
    Primrec.ite (Primrec.nat_lt.comp Primrec.snd (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.snd.comp Primrec.fst)))
      (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd)
      (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd))
  have hR : uniform_padic_predicate fun (a : List Sea_100 × ℕ) w =>
      siegel_scale_estimate a.1 fun i => w (if i < 2 * a.2 then 2 * i else 2 * i + 1) :=
    uniform_padic_predicate_reindex_2 T uniform_padic_siegel_estimate (f := fun a : List Sea_100 × ℕ => a.1) Computable.fst wed_100.to_comp fun _ _ => Iff.rfl
  refine uniform_padic_congr (uniform_padic_exists_1 T hR) fun a x => ?_
  have e : ∀ y : ℕ → ℂ, (fun i => exists_iterate_close_to_constant x y (if i < 2 * a.2 then 2 * i else 2 * i + 1)) =
      fun i => if i < 2 * a.2 then x i else y i := fun y => by
    funext i
    split_ifs <;> simp
  show (∃ y, _) ↔ _
  exact exists_congr fun y => by rw [e y]

theorem indexed_compatibility_relation (T : GrowthDualityHypotheses) : sequence_relation_property fun (r : ℕ) x => EffectiveForm_1.IndexedFunctionCompatibility r x := by
  have h1 : sequence_relation_property fun (p : ℕ × ℕ) x => x (2 * p.2) ≠ 0 :=
    counting_factors_ne_zero T (T.term.var (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd).to_comp) (theta_term_at_zero T)
  have h2 : sequence_relation_property fun (p : ℕ × ℕ) x => x (2 * p.2 + 1) ≠ 0 :=
    counting_factors_ne_zero T (T.term.var (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd)).to_comp)
      (theta_term_at_zero T)
  exact estimate_invariant (T.term.and (T.term.below h1 (n := fun r : ℕ => r) Computable.id).2
    (T.term.below h2 (n := fun r : ℕ => r) Computable.id).2) fun _ _ => Iff.rfl

def effective_valuation_condition_2 (r n N l i e : ℕ) (x γ : ℕ → ℂ) (τ f : ℂ) : Prop :=
  x (2 * l + 1) = 0 ∨ EffectiveForm_1.ValuationOperatorBounds N (f * x (2 * i) ^ n * τ ^ e / x (2 * l + 1) ^ n)
    fun u => if u % 2 = 0 then γ (u / 2) else EffectiveForm_1.mat_100 r x u / x (2 * l + 1)

theorem relation_iff_exists_nonzero (r : ℕ) (x : ℕ → ℂ) (n N : ℕ) (γ : ℕ → ℂ) (τ : ℂ) :
    EffectiveForm_1.coefficient_sequence_condition r x n N γ τ ↔ ∃ f, f ≠ 0 ∧ ∀ l < r, ∀ i < r, ∀ e ≤ 1, effective_valuation_condition_2 r n N l i e x γ τ f := Iff.rfl

abbrev nat_sextuple_index : Type := (((ℕ × ℕ × ℕ) × ℕ) × ℕ) × ℕ

theorem interleaved_sequence_relation (T : GrowthDualityHypotheses) : sequence_relation_property fun (p : nat_sextuple_index) w =>
    effective_valuation_condition_2 p.1.1.1.1 p.1.1.1.2.1 p.1.1.1.2.2 p.1.1.2 p.1.2 p.2 (fun k => w (2 * (2 * k + 1)))
      (fun k => w (2 * (2 * (k + 1)))) (w (2 * 0)) (w 1) := by
  have pa : Primrec fun p : nat_sextuple_index => p.1.1.1 := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have pr : Primrec fun p : nat_sextuple_index => p.1.1.1.1 := Primrec.fst.comp pa
  have exists_factorial_unit_bound : Primrec fun p : nat_sextuple_index => p.1.1.1.2.1 := Primrec.fst.comp (Primrec.snd.comp pa)
  have residue_comparison_coordinate_transform : Primrec fun p : nat_sextuple_index => p.1.1.1.2.2 := Primrec.snd.comp (Primrec.snd.comp pa)
  have pl : Primrec fun p : nat_sextuple_index => p.1.1.2 := Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have pi : Primrec fun p : nat_sextuple_index => p.1.2 := Primrec.snd.comp Primrec.fst
  have valuation_bound_polynomial_eval : Primrec fun p : nat_sextuple_index => p.2 := Primrec.snd
  have aeval_section_eq_inv_smul : ∀ {γ : Type} [Primcodable γ] {g : γ → ℕ}, Primrec g → Primrec fun c => 2 * (2 * g c + 1) :=
    fun hg => Primrec.nat_mul.comp (Primrec.const 2) (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) hg))
  have hxl : RingExpr fun (p : nat_sextuple_index) w => w (2 * (2 * (2 * p.1.1.2 + 1) + 1)) :=
    T.term.var (aeval_section_eq_inv_smul (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) pl))).to_comp
  have hxi : RingExpr fun (p : nat_sextuple_index) w => w (2 * (2 * (2 * p.1.2) + 1)) :=
    T.term.var (aeval_section_eq_inv_smul (Primrec.nat_mul.comp (Primrec.const 2) pi)).to_comp
  have hτ : RingExpr fun (_ : nat_sextuple_index) w => w (2 * 0) := T.term.var (Computable.const (2 * 0))
  have hf : RingExpr fun (_ : nat_sextuple_index) w => w 1 := T.term.var (Computable.const 1)
  have hy : RingExpr fun (p : nat_sextuple_index) w => w 1 * w (2 * (2 * (2 * p.1.2) + 1)) ^ p.1.1.1.2.1 * w (2 * 0) ^ p.2 /
      w (2 * (2 * (2 * p.1.1.2 + 1) + 1)) ^ p.1.1.1.2.1 :=
    T.term.div (T.term.mul (T.term.mul hf (T.term.pow hxi exists_factorial_unit_bound.to_comp)) (T.term.pow hτ valuation_bound_polynomial_eval.to_comp))
      (T.term.pow hxl exists_factorial_unit_bound.to_comp)
  have hγ : RingExpr fun (q : nat_sextuple_index × ℕ) w => w (2 * (2 * (q.2 / 2 + 1))) :=
    T.term.var (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.nat_mul.comp (Primrec.const 2)
      (Primrec.succ.comp (Primrec.nat_div.comp Primrec.snd (Primrec.const 2))))).to_comp
  have h_loc_11894 : RingExpr fun (q : nat_sextuple_index × ℕ) w => EffectiveForm_1.mat_100 q.1.1.1.1.1 (fun k => w (2 * (2 * k + 1))) q.2 :=
    T.term.comp (local_mean_square_limit T) (f := fun q : nat_sextuple_index × ℕ => (q.1.1.1.1.1, q.2))
      (v := fun s : (nat_sextuple_index × ℕ) × ℕ => 2 * (2 * s.2 + 1))
      (Primrec.pair (pr.comp Primrec.fst) Primrec.snd).to_comp (aeval_section_eq_inv_smul Primrec.snd).to_comp
  have h_loc_7936 : RingExpr fun (q : nat_sextuple_index × ℕ) w => w (2 * (2 * (2 * q.1.1.1.2 + 1) + 1)) :=
    T.term.var (aeval_section_eq_inv_smul (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) (pl.comp Primrec.fst)))).to_comp
  have hz : RingExpr fun (q : nat_sextuple_index × ℕ) w => if q.2 % 2 = 0 then w (2 * (2 * (q.2 / 2 + 1))) else
      EffectiveForm_1.mat_100 q.1.1.1.1.1 (fun k => w (2 * (2 * k + 1))) q.2 / w (2 * (2 * (2 * q.1.1.1.2 + 1) + 1)) :=
    T.term.ite (b := fun q : nat_sextuple_index × ℕ => q.2 % 2 = 0)
      (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.snd (Primrec.const 2)) (Primrec.const 0)).computablePred
      hγ (T.term.div h_loc_11894 h_loc_7936)
  have h0 := ring_expr_zero_relation T hxl
  have hc := valuation_operator_bounds_relation T (N := fun p : nat_sextuple_index => p.1.1.1.2.2) residue_comparison_coordinate_transform.to_comp hy hz
  exact estimate_invariant (T.term.or h0 hc) fun p w => Iff.rfl

theorem odd_even_subsequence_condition (T : GrowthDualityHypotheses) : uniform_padic_predicate fun (b : ℕ × ℕ × ℕ) u =>
    EffectiveForm_1.coefficient_sequence_condition b.1 (fun i => u (2 * i + 1)) b.2.1 b.2.2 (fun i => u (2 * (i + 1))) (u 0) := by
  have h2 := adjoint_translation_comparison T (interleaved_sequence_relation T) (n := fun _ => 1) (Computable.const 1)
  have h1 := (T.term.below h2 (n := fun q : (ℕ × ℕ × ℕ) × ℕ => q.1.1)
    (Primrec.fst.comp Primrec.fst).to_comp).1
  have h0 := (T.term.below h1 (n := fun b : ℕ × ℕ × ℕ => b.1) Computable.fst).1
  have hf := counting_factors_ne_zero T (T.term.var (f := fun _ : ℕ × ℕ × ℕ => 1) (Computable.const 1)) (theta_term_at_zero T)
  refine uniform_padic_congr (uniform_padic_exists_1 T (T.term.and hf h0).1) fun b u => ?_
  simp only [first_iterate_eq_joint_value, interleave_even_1, Nat.mul_zero, iterate_close_zero, relation_iff_exists_nonzero]
  constructor
  · rintro ⟨f, hf, h⟩
    exact ⟨fun _ => f, hf, h⟩
  · rintro ⟨y, hy, h⟩
    exact ⟨y 0, hy, h⟩

theorem effective_form_relation (T : GrowthDualityHypotheses) : uniform_padic_predicate fun (a : List Sea_100 × ℕ × ℕ × ℕ) z => ∃ x, EffectiveForm_1.Proj a.1 a.2.1 x ∧
    EffectiveForm_1.IndexedFunctionCompatibility a.2.1 x ∧ EffectiveForm_1.coefficient_sequence_condition a.2.1 x a.2.2.1 a.2.2.2 (fun i => z (i + 1)) (z 0) := by
  have odd : Computable fun s : (List Sea_100 × ℕ × ℕ × ℕ) × ℕ => 2 * s.2 + 1 :=
    (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd)).to_comp
  have hP : uniform_padic_predicate fun (a : List Sea_100 × ℕ × ℕ × ℕ) w => EffectiveForm_1.Proj a.1 a.2.1 fun i => w (2 * i + 1) :=
    uniform_padic_predicate_reindex_2 T (uniform_projection_predicate T) (f := fun a : List Sea_100 × ℕ × ℕ × ℕ => (a.1, a.2.1))
      (Computable.pair Computable.fst (Computable.fst.comp Computable.snd)) odd fun _ _ => Iff.rfl
  have hL : uniform_padic_predicate fun (a : List Sea_100 × ℕ × ℕ × ℕ) w => EffectiveForm_1.IndexedFunctionCompatibility a.2.1 fun i => w (2 * i + 1) :=
    uniform_padic_predicate_reindex_2 T (indexed_compatibility_relation T).1 (f := fun a : List Sea_100 × ℕ × ℕ × ℕ => a.2.1)
      (Computable.fst.comp Computable.snd) odd fun _ _ => Iff.rfl
  have hN : uniform_padic_predicate fun (a : List Sea_100 × ℕ × ℕ × ℕ) w =>
      EffectiveForm_1.coefficient_sequence_condition a.2.1 (fun i => w (2 * i + 1)) a.2.2.1 a.2.2.2 (fun i => w (2 * (i + 1))) (w 0) :=
    uniform_padic_predicate_reindex_2 T (odd_even_subsequence_condition T) (f := fun a : List Sea_100 × ℕ × ℕ × ℕ => a.2)
      (v := fun s : (List Sea_100 × ℕ × ℕ × ℕ) × ℕ => s.2) Computable.snd Computable.snd fun _ _ => Iff.rfl
  refine uniform_padic_congr (uniform_padic_exists_1 T (T.computation_data.and hP (T.computation_data.and hL hN))) fun a z => ?_
  simp only [interleave_odd, interleave_even_1, iterate_close_zero]

end w_arith.EffectiveForm_1.ComputablePolynomial
