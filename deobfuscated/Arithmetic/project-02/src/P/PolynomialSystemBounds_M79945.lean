import P.FirstIterateEqJointValue_M34534
noncomputable section
namespace w_arith.EffectiveForm_1.ComputablePolynomial
open MvPolynomial V.SchemeSetting_1 SearchHeights_1 Encodable
open scoped Classical

def complex_sequence_relation (r m n N i j l : ℕ) (x : ℕ → ℂ) (f : ℂ) : Prop :=
  x (2 * i) * bound_of_adjoint_spectral_condition 1 x j = 0 ∨ EffectiveForm_1.ValuationOperatorBounds N (f * x (2 * l + 1) ^ (m * n + 1) / (x (2 * i) ^ (m * n) * bound_of_adjoint_spectral_condition 1 x j ^ n))
    fun u => if u % 2 = 0 then EffectiveForm_1.mat_100 r x u / x (2 * i) else bound_of_adjoint_spectral_condition 1 (EffectiveForm_1.mat_100 r x) (u / 2) / bound_of_adjoint_spectral_condition 1 x j

theorem polynomial_system_bounds (r : ℕ) (x : ℕ → ℂ) (m n N : ℕ) :
    EffectiveForm_1.AlgebraicCoordinateData r x m n N ↔ ∃ f, f ≠ 0 ∧ ∀ i < r, ∀ j ≤ 2 * r, ∀ l < r, complex_sequence_relation r m n N i j l x f := Iff.rfl

abbrev polynomial_parameter_space : Type := (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ) × ℕ

theorem even_coordinate_reindex (T : GrowthDualityHypotheses) : sequence_relation_property fun (p : polynomial_parameter_space) w =>
    complex_sequence_relation p.1.1.1.1 p.1.1.1.2.1 p.1.1.1.2.2.1 p.1.1.1.2.2.2 p.1.1.2 p.1.2 p.2 (fun k => w (2 * k)) (w 1) := by
  have pa : Primrec fun p : polynomial_parameter_space => p.1.1.1 := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have pr : Primrec fun p : polynomial_parameter_space => p.1.1.1.1 := Primrec.fst.comp pa
  have pm : Primrec fun p : polynomial_parameter_space => p.1.1.1.2.1 := Primrec.fst.comp (Primrec.snd.comp pa)
  have exists_factorial_unit_bound : Primrec fun p : polynomial_parameter_space => p.1.1.1.2.2.1 := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp pa))
  have residue_comparison_coordinate_transform : Primrec fun p : polynomial_parameter_space => p.1.1.1.2.2.2 := Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp pa))
  have pi : Primrec fun p : polynomial_parameter_space => p.1.1.2 := Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have pj : Primrec fun p : polynomial_parameter_space => p.1.2 := Primrec.snd.comp Primrec.fst
  have pl : Primrec fun p : polynomial_parameter_space => p.2 := Primrec.snd
  have two : Primrec fun s : ℕ × ℕ => 2 * s.2 := Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd
  have sum_coordinate_bounds : Primrec fun s : (polynomial_parameter_space × ℕ) × ℕ => 2 * s.2 := Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd
  have hxi : RingExpr fun (p : polynomial_parameter_space) w => w (2 * (2 * p.1.1.2)) :=
    T.term.var (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.nat_mul.comp (Primrec.const 2) pi)).to_comp
  have hxl : RingExpr fun (p : polynomial_parameter_space) w => w (2 * (2 * p.2 + 1)) :=
    T.term.var (Primrec.nat_mul.comp (Primrec.const 2)
      (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) pl))).to_comp
  have hf : RingExpr fun (_ : polynomial_parameter_space) w => w 1 := T.term.var (Computable.const 1)
  have hcj : RingExpr fun (p : polynomial_parameter_space) w => bound_of_adjoint_spectral_condition 1 (fun k => w (2 * k)) p.1.2 :=
    T.term.comp (ring_expr_prepend_one T) (f := fun p : polynomial_parameter_space => p.1.2) (v := fun s : polynomial_parameter_space × ℕ => 2 * s.2) pj.to_comp
      (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd).to_comp
  have hy : RingExpr fun (p : polynomial_parameter_space) w => w 1 * w (2 * (2 * p.2 + 1)) ^ (p.1.1.1.2.1 * p.1.1.1.2.2.1 + 1) /
      (w (2 * (2 * p.1.1.2)) ^ (p.1.1.1.2.1 * p.1.1.1.2.2.1) * bound_of_adjoint_spectral_condition 1 (fun k => w (2 * k)) p.1.2 ^ p.1.1.1.2.2.1) :=
    T.term.div (T.term.mul hf (T.term.pow hxl (Primrec.succ.comp (Primrec.nat_mul.comp pm exists_factorial_unit_bound)).to_comp))
      (T.term.mul (T.term.pow hxi (Primrec.nat_mul.comp pm exists_factorial_unit_bound).to_comp) (T.term.pow hcj exists_factorial_unit_bound.to_comp))
  have h_loc_11894 : RingExpr fun (q : polynomial_parameter_space × ℕ) w => EffectiveForm_1.mat_100 q.1.1.1.1.1 (fun k => w (2 * k)) q.2 :=
    T.term.comp (local_mean_square_limit T) (f := fun q : polynomial_parameter_space × ℕ => (q.1.1.1.1.1, q.2)) (v := fun s : (polynomial_parameter_space × ℕ) × ℕ => 2 * s.2)
      (Primrec.pair (pr.comp Primrec.fst) Primrec.snd).to_comp sum_coordinate_bounds.to_comp
  have hcc : RingExpr fun (q : polynomial_parameter_space × ℕ) w => bound_of_adjoint_spectral_condition 1 (EffectiveForm_1.mat_100 q.1.1.1.1.1 fun k => w (2 * k)) (q.2 / 2) :=
    T.term.comp (adjoint_spectral_estimate T) (f := fun q : polynomial_parameter_space × ℕ => (q.1.1.1.1.1, q.2 / 2))
      (v := fun s : (polynomial_parameter_space × ℕ) × ℕ => 2 * s.2)
      (Primrec.pair (pr.comp Primrec.fst) (Primrec.nat_div.comp Primrec.snd (Primrec.const 2))).to_comp sum_coordinate_bounds.to_comp
  have h_loc_11778 : RingExpr fun (q : polynomial_parameter_space × ℕ) w => w (2 * (2 * q.1.1.1.2)) :=
    T.term.var (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.nat_mul.comp (Primrec.const 2)
      (pi.comp Primrec.fst))).to_comp
  have h_loc_564 : RingExpr fun (q : polynomial_parameter_space × ℕ) w => bound_of_adjoint_spectral_condition 1 (fun k => w (2 * k)) q.1.1.2 :=
    T.term.comp (ring_expr_prepend_one T) (f := fun q : polynomial_parameter_space × ℕ => q.1.1.2) (v := fun s : (polynomial_parameter_space × ℕ) × ℕ => 2 * s.2)
      (pj.comp Primrec.fst).to_comp sum_coordinate_bounds.to_comp
  have hz : RingExpr fun (q : polynomial_parameter_space × ℕ) w => if q.2 % 2 = 0 then EffectiveForm_1.mat_100 q.1.1.1.1.1 (fun k => w (2 * k)) q.2 /
      w (2 * (2 * q.1.1.1.2)) else bound_of_adjoint_spectral_condition 1 (EffectiveForm_1.mat_100 q.1.1.1.1.1 fun k => w (2 * k)) (q.2 / 2) /
        bound_of_adjoint_spectral_condition 1 (fun k => w (2 * k)) q.1.1.2 :=
    T.term.ite (b := fun q : polynomial_parameter_space × ℕ => q.2 % 2 = 0)
      (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.snd (Primrec.const 2)) (Primrec.const 0)).computablePred
      (T.term.div h_loc_11894 h_loc_11778) (T.term.div hcc h_loc_564)
  have h0 := ring_expr_zero_relation T (T.term.mul hxi hcj)
  have hc := valuation_operator_bounds_relation T (N := fun p : polynomial_parameter_space => p.1.1.1.2.2.2) residue_comparison_coordinate_transform.to_comp hy hz
  exact estimate_invariant (T.term.or h0 hc) fun p w => Iff.rfl

theorem effective_algebraic_coordinate_predicate (T : GrowthDualityHypotheses) : uniform_padic_predicate fun (a : ℕ × ℕ × ℕ × ℕ) x => EffectiveForm_1.AlgebraicCoordinateData a.1 x a.2.1 a.2.2.1 a.2.2.2 := by
  have h2 := (T.term.below (even_coordinate_reindex T) (n := fun q : ((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ => q.1.1.1)
    (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)).to_comp).1
  have h1 := adjoint_translation_comparison T h2 (n := fun s : (ℕ × ℕ × ℕ × ℕ) × ℕ => 2 * s.1.1)
    (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.fst.comp Primrec.fst)).to_comp
  have h0 := (T.term.below h1 (n := fun a : ℕ × ℕ × ℕ × ℕ => a.1) Computable.fst).1
  have hf := counting_factors_ne_zero T (T.term.var (f := fun _ : ℕ × ℕ × ℕ × ℕ => 1) (Computable.const 1)) (theta_term_at_zero T)
  refine uniform_padic_congr (uniform_padic_exists_1 T (T.term.and hf h0).1) fun a x => ?_
  simp only [first_iterate_eq_joint_value, interleave_even_1, polynomial_system_bounds]
  constructor
  · rintro ⟨f, hf, h⟩
    exact ⟨fun _ => f, hf, h⟩
  · rintro ⟨y, hy, h⟩
    exact ⟨y 0, hy, h⟩

end w_arith.EffectiveForm_1.ComputablePolynomial
