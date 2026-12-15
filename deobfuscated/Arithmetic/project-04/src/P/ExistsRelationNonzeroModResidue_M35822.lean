import P.SubstitutionOfIntegralPolynomialTests_M98322

noncomputable section

open Set MeasureTheory intervalIntegral

namespace w_arith.Hyperbolic_1.Log_1.AnalyticContinuity_11

variable {N R : ℕ}

private theorem continuous_clamp_extension (f : C(Icc (0 : ℝ) 1, ℂ)) :
    Continuous fun s : ℝ => f (projIcc 0 1 zero_le_one s) :=
  f.continuous.comp continuous_projIcc

private def unit_interval_transform (f : C(Icc (0 : ℝ) 1, ℂ)) : C(Icc (0 : ℝ) 1, ℂ) where
  toFun t := ∫ s in (0 : ℝ)..t, f (projIcc 0 1 zero_le_one s)
  continuous_toFun :=
    (continuous_primitive (fun a b => (continuous_clamp_extension f).intervalIntegrable a b) 0).comp
      continuous_subtype_val

private theorem norm_interval_integral_le (f : C(Icc (0 : ℝ) 1, ℂ)) : ‖unit_interval_transform f‖ ≤ ‖f‖ := by
  refine (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun t => ?_
  have h := norm_integral_le_of_norm_le_const (a := 0) (b := (t : ℝ)) (C := ‖f‖)
    (f := fun s => f (projIcc 0 1 zero_le_one s)) fun s _ => ContinuousMap.norm_coe_le_norm f _
  have ht : |(t : ℝ) - 0| ≤ 1 := by
    rw [sub_zero, abs_of_nonneg t.2.1]; exact t.2.2
  calc ‖unit_interval_transform f t‖ ≤ ‖f‖ * |(t : ℝ) - 0| := h
    _ ≤ ‖f‖ * 1 := mul_le_mul_of_nonneg_left ht (norm_nonneg _)
    _ = ‖f‖ := mul_one _

def exists_relation_nonzero_mod_residue : C(Icc (0 : ℝ) 1, ℂ) →L[ℂ] C(Icc (0 : ℝ) 1, ℂ) :=
  LinearMap.mkContinuous
    { toFun := unit_interval_transform
      map_add' := fun f g => by
        ext t
        simp only [unit_interval_transform, ContinuousMap.coe_mk, ContinuousMap.add_apply]
        exact integral_add ((continuous_clamp_extension f).intervalIntegrable _ _)
          ((continuous_clamp_extension g).intervalIntegrable _ _)
      map_smul' := fun a f => by
        ext t
        simp only [unit_interval_transform, ContinuousMap.coe_mk, ContinuousMap.smul_apply, RingHom.id_apply]
        exact integral_smul a _ }
    1 fun f => by simpa using norm_interval_integral_le f

theorem primitive_eq_interval_integral (f : C(Icc (0 : ℝ) 1, ℂ)) (t : Icc (0 : ℝ) 1) :
    exists_relation_nonzero_mod_residue f t = ∫ s in (0 : ℝ)..t, f (projIcc 0 1 zero_le_one s) :=
  rfl

theorem norm_interval_functional_le (f : C(Icc (0 : ℝ) 1, ℂ)) : ‖exists_relation_nonzero_mod_residue f‖ ≤ ‖f‖ :=
  norm_interval_integral_le f

theorem evaluate_eisenstein_pair (P : MvPolynomial (Fin N) ℂ) (x : Fin N → C(Icc (0 : ℝ) 1, ℂ)) (t : Icc (0 : ℝ) 1) :
    MvPolynomial.aeval x P t = MvPolynomial.eval (fun l => x l t) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [Algebra.algebraMap_eq_smul_one]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

def polynomial_path_operator (F : Fin R → Fin N → MvPolynomial (Fin N) ℂ) (p : Space_1 N × Space_1 R)
    (x : Fin N → C(Icc (0 : ℝ) 1, ℂ)) : Fin N → C(Icc (0 : ℝ) 1, ℂ) :=
  fun l => ContinuousMap.const _ (p.1 l) + exists_relation_nonzero_mod_residue (∑ i, p.2 i • MvPolynomial.aeval x (F i l))

theorem operator_eq_initial_add_integral (F : Fin R → Fin N → MvPolynomial (Fin N) ℂ) (p : Space_1 N × Space_1 R)
    (x : Fin N → C(Icc (0 : ℝ) 1, ℂ)) (l : Fin N) (t : Icc (0 : ℝ) 1) :
    polynomial_path_operator F p x l t =
      p.1 l + ∫ s in (0 : ℝ)..t, coordinate_representation_binop F (fun m => x m (projIcc 0 1 zero_le_one s)) p.2 l := by
  simp only [polynomial_path_operator, ContinuousMap.add_apply, ContinuousMap.const_apply, primitive_eq_interval_integral, coordinate_representation_binop]
  congr 1
  refine integral_congr fun s _ => ?_
  simp [ContinuousMap.sum_apply, evaluate_eisenstein_pair]

theorem continuous_polynomial_path_operator (F : Fin R → Fin N → MvPolynomial (Fin N) ℂ)
    (q : (Space_1 N × Space_1 R) × (Fin N → C(Icc (0 : ℝ) 1, ℂ))) :
    AnalyticAt ℂ (fun q : (Space_1 N × Space_1 R) × (Fin N → C(Icc (0 : ℝ) 1, ℂ)) => polynomial_path_operator F q.1 q.2) q := by
  rw [analyticAt_pi_iff]
  intro l
  have hy : AnalyticAt ℂ (fun q : (Space_1 N × Space_1 R) × (Fin N → C(Icc (0 : ℝ) 1, ℂ)) => q.1.1 l) q :=
    (((ContinuousLinearMap.proj l).comp (ContinuousLinearMap.fst ℂ _ _)).comp
      (ContinuousLinearMap.fst ℂ _ _)).analyticAt q
  have hc : ∀ i, AnalyticAt ℂ (fun q : (Space_1 N × Space_1 R) × (Fin N → C(Icc (0 : ℝ) 1, ℂ)) => q.1.2 i) q :=
    fun i => (((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℂ _ _)).comp
      (ContinuousLinearMap.fst ℂ _ _)).analyticAt q
  have hx : ∀ m, AnalyticAt ℂ (fun q : (Space_1 N × Space_1 R) × (Fin N → C(Icc (0 : ℝ) 1, ℂ)) => q.2 m) q :=
    fun m => ((ContinuousLinearMap.proj m).comp (ContinuousLinearMap.snd ℂ _ _)).analyticAt q
  have hconst : (fun q : (Space_1 N × Space_1 R) × (Fin N → C(Icc (0 : ℝ) 1, ℂ)) =>
      ContinuousMap.const (Icc (0 : ℝ) 1) (q.1.1 l)) = fun q => q.1.1 l • (1 : C(Icc (0 : ℝ) 1, ℂ)) := by
    funext q; ext t; simp
  have h1 : AnalyticAt ℂ (fun q : (Space_1 N × Space_1 R) × (Fin N → C(Icc (0 : ℝ) 1, ℂ)) =>
      ContinuousMap.const (Icc (0 : ℝ) 1) (q.1.1 l)) q := by
    rw [hconst]; exact hy.smul (analyticAt_const (v := (1 : C(Icc (0 : ℝ) 1, ℂ))))
  have h2 : AnalyticAt ℂ (fun q : (Space_1 N × Space_1 R) × (Fin N → C(Icc (0 : ℝ) 1, ℂ)) =>
      ∑ i, q.1.2 i • MvPolynomial.aeval q.2 (F i l)) q := by
    have ha : ∀ i, AnalyticAt ℂ (fun q : (Space_1 N × Space_1 R) × (Fin N → C(Icc (0 : ℝ) 1, ℂ)) =>
        MvPolynomial.aeval q.2 (F i l)) q := fun i =>
      AnalyticAt.aeval_mvPolynomial (f := fun q : (Space_1 N × Space_1 R) × (Fin N → C(Icc (0 : ℝ) 1, ℂ)) => q.2)
        hx (F i l)
    have := Finset.analyticAt_sum Finset.univ fun i _ => (hc i).smul (ha i)
    convert this using 1
    funext q
    simp
  exact h1.add (exists_relation_nonzero_mod_residue.analyticAt _ |>.comp h2)

end w_arith.Hyperbolic_1.Log_1.AnalyticContinuity_11
