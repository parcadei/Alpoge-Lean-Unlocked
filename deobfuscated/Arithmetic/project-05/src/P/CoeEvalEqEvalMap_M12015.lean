module
public import P.IndexBlockHypothesis_M62425
public import P.EvalSmulOfHomogeneousTernary_M67628

@[expose] public section

noncomputable section

namespace w_arith.uniform_boundedness_of_preperiodic_points

open MvPolynomial

namespace binary_form_base_change

variable {F : Type} [Field F] [CharZero F] {E : IntermediateField ℚ F}

private theorem coe_eval_eq_eval_map (p : MvPolynomial (Fin 2) E) (x : Fin 2 → E) :
    ((eval x p : E) : F) = eval (fun i => (x i : F)) (p.map (algebraMap E F)) := by
  change algebraMap E F (eval x p) = _
  rw [eval_map, eval, coe_eval₂Hom, eval₂_comp_left, RingHom.comp_id]
  rfl

private theorem coe_derivation_comparison (u w : Fin 2 → E) :
    derivation_expansion_comparison (fun i => (u i : F)) (fun i => (w i : F)) = ((derivation_expansion_comparison u w : E) : F) := by
  simp [derivation_expansion_comparison]

omit [CharZero F] in
private theorem derivation_comparison_smul (a b : F) (u w : Fin 2 → F) :
    derivation_expansion_comparison (a • u) (b • w) = a * b * derivation_expansion_comparison u w := by
  simp only [derivation_expansion_comparison, Pi.smul_apply, smul_eq_mul]
  ring

private theorem coe_lift_eq_smul_of_map {δ : ℕ} {f : HomogeneousBinaryMap F δ} {h : HomogeneousBinaryMap E δ} {c : F}
    (hf : ∀ e, (h.form e).map (algebraMap E F) = C c * f.form e) (x : Fin 2 → E) :
    (fun i => (h.lift x i : F)) = c • f.lift (fun i => (x i : F)) := by
  funext e
  simp only [HomogeneousBinaryMap.lift, Pi.smul_apply, smul_eq_mul]
  rw [coe_eval_eq_eval_map, hf e, eval_mul, eval_C]

private theorem iterate_lift_eq_smul {δ : ℕ} {f : HomogeneousBinaryMap F δ} {h : HomogeneousBinaryMap E δ} {c : F}
    (hf : ∀ e, (h.form e).map (algebraMap E F) = C c * f.form e) (hc : c ≠ 0) (x : Fin 2 → E) :
    ∀ n : ℕ, ∃ a : F, a ≠ 0 ∧
      (fun i => ((h.lift^[n] x) i : F)) = a • f.lift^[n] (fun i => (x i : F))
  | 0 => ⟨1, one_ne_zero, by simp⟩
  | n + 1 => by
    obtain ⟨a, ha, hx⟩ := iterate_lift_eq_smul hf hc x n
    refine ⟨c * a ^ δ, mul_ne_zero hc (pow_ne_zero _ ha), ?_⟩
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', coe_lift_eq_smul_of_map hf, hx,
      finite_coordinate_polynomial_condition F δ f a, smul_smul]

private theorem coe_pair_ne_zero_iff (x : Fin 2 → E) : (fun i => (x i : F)) ≠ 0 ↔ x ≠ 0 := by
  refine not_congr ⟨fun h0 => funext fun i => ?_, fun h0 => ?_⟩
  · simpa using congrFun h0 i
  · funext i
    simp [h0]

end binary_form_base_change

theorem binary_form_base_change_1 : binary_form_base_change := by
  intro F _ _ E δ f h c hc hf x
  unfold HomogeneousBinaryMap.projective_iterates_proportional
  rw [binary_form_base_change.coe_pair_ne_zero_iff]
  refine and_congr_right' (exists_congr fun i => exists_congr fun j => and_congr_right' ?_)
  obtain ⟨a, ha, hi⟩ := binary_form_base_change.iterate_lift_eq_smul hf hc x i
  obtain ⟨b, hb, hj⟩ := binary_form_base_change.iterate_lift_eq_smul hf hc x j
  have key := binary_form_base_change.derivation_comparison_smul a b (f.lift^[i] fun k => (x k : F))
    (f.lift^[j] fun k => (x k : F))
  rw [← hi, ← hj, binary_form_base_change.coe_derivation_comparison] at key
  have hE : ((derivation_expansion_comparison (h.lift^[i] x) (h.lift^[j] x) : E) : F) = 0 ↔
      derivation_expansion_comparison (h.lift^[i] x) (h.lift^[j] x) = 0 := by simp
  rw [← hE, key]
  simp [ha, hb]

end w_arith.uniform_boundedness_of_preperiodic_points
