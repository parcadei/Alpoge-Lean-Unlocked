module

public import P.PolynomialDependencyCondition_M08075

@[expose] public section

noncomputable section

namespace w_arith.uniform_boundedness_of_preperiodic_points

open MvPolynomial

variable {F : Type} [Field F] {δ : ℕ}

private theorem eval_smul_of_homogeneous_ternary {p : MvPolynomial (Fin 2) F} {m : ℕ} (hp : p.IsHomogeneous m)
    (a : F) (x : Fin 2 → F) : eval (a • x) p = a ^ m * eval x p := by
  classical
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have exists_weighted_homogeneous_monic_relation := hp (mem_support_iff.mp hd)
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have hw : Finsupp.weight 1 d = ∑ i ∈ d.support, d i := by simp [Finsupp.weight_apply, Finsupp.sum]
  rw [← exists_weighted_homogeneous_monic_relation, hw]
  ring

private theorem derivation_comparison_smul (a b : F) (x y : Fin 2 → F) : derivation_expansion_comparison (a • x) (b • y) = a * b * derivation_expansion_comparison x y := by
  simp only [derivation_expansion_comparison, Pi.smul_apply, smul_eq_mul]
  ring

private theorem vector_eq_smul_affine {v : Fin 2 → F} (h : v 1 ≠ 0) : v = v 1 • ![v 0 / v 1, 1] := by
  funext i
  fin_cases i <;> simp [mul_div_cancel₀ _ h]

private theorem vector_eq_smul_infinity {v : Fin 2 → F} (h : v 1 = 0) : v = v 0 • ![1, 0] := by
  funext i
  fin_cases i <;> simp [h]

namespace HomogeneousBinaryMap

private theorem derivation_smul_constant (f : HomogeneousBinaryMap F δ) (a : F) (x : Fin 2 → F) : f.lift (a • x) = a ^ δ • f.lift x := by
  funext e
  simp only [lift, Pi.smul_apply, smul_eq_mul]
  exact eval_smul_of_homogeneous_ternary (f.homogeneous e) a x

private theorem iterate_lift_smul (f : HomogeneousBinaryMap F δ) (a : F) (x : Fin 2 → F) (n : ℕ) :
    f.lift^[n] (a • x) = a ^ δ ^ n • f.lift^[n] x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, derivation_smul_constant, ← pow_mul, pow_succ]

private theorem projective_condition_of_smul (f : HomogeneousBinaryMap F δ) {a : F} {x : Fin 2 → F} (h : f.projective_iterates_proportional (a • x)) :
    f.projective_iterates_proportional x := by
  obtain ⟨hx, i, j, hij, hb⟩ := h
  have ha : a ≠ 0 := by
    rintro rfl
    exact hx (zero_smul _ _)
  refine ⟨fun h0 => hx (by simp [h0]), i, j, hij, ?_⟩
  rw [iterate_lift_smul, iterate_lift_smul, derivation_comparison_smul] at hb
  simpa [ha] using hb

end HomogeneousBinaryMap

open Classical in
private def projective_affine_coordinate (P : Projectivization F (Fin 2 → F)) : Option F :=
  if P.rep 1 = 0 then none else some (P.rep 0 / P.rep 1)

private theorem field_map_injective : Function.Injective (projective_affine_coordinate (F := F)) := by
  intro P Q h
  unfold projective_affine_coordinate at h
  rw [← P.mk_rep, ← Q.mk_rep, Projectivization.mk_eq_mk_iff']
  split_ifs at h with hP hQ hQ
  · have h_ne_zero_368 : Q.rep 0 ≠ 0 := fun h0 =>
      Q.rep_nonzero (by rw [vector_eq_smul_infinity hQ, h0, zero_smul])
    refine ⟨P.rep 0 / Q.rep 0, ?_⟩
    calc (P.rep 0 / Q.rep 0) • Q.rep = (P.rep 0 / Q.rep 0) • Q.rep 0 • ![1, 0] := by
          rw [← vector_eq_smul_infinity hQ]
      _ = P.rep 0 • ![1, 0] := by rw [smul_smul, div_mul_cancel₀ _ h_ne_zero_368]
      _ = P.rep := (vector_eq_smul_infinity hP).symm
  · refine ⟨P.rep 1 / Q.rep 1, ?_⟩
    calc (P.rep 1 / Q.rep 1) • Q.rep = (P.rep 1 / Q.rep 1) • Q.rep 1 • ![Q.rep 0 / Q.rep 1, 1] := by
          rw [← vector_eq_smul_affine hQ]
      _ = P.rep 1 • ![P.rep 0 / P.rep 1, 1] := by rw [smul_smul, div_mul_cancel₀ _ hQ, Option.some.inj h]
      _ = P.rep := (vector_eq_smul_affine hP).symm

theorem polynomial_field_condition_5 : coefficient_polynomial_condition := by
  intro F _ δ f S B hS hB
  have h_loc_2541 : projective_affine_coordinate '' {P : Projectivization F (Fin 2 → F) | f.projective_iterates_proportional P.rep} ⊆
      insert none (Option.some '' S) := by
    rintro _ ⟨P, hP, rfl⟩
    unfold projective_affine_coordinate
    split_ifs with h
    · exact Set.mem_insert _ _
    · refine Set.mem_insert_of_mem _ ⟨_, hS ?_, rfl⟩
      rw [Set.mem_ofPred_eq, vector_eq_smul_affine h] at hP
      exact f.projective_condition_of_smul hP
  unfold HomogeneousBinaryMap.binary_map_bound_condition
  calc _ = (projective_affine_coordinate '' {P : Projectivization F (Fin 2 → F) | f.projective_iterates_proportional P.rep}).encard :=
        (field_map_injective.encard_image _).symm
    _ ≤ (insert none (Option.some '' S)).encard := Set.encard_le_encard h_loc_2541
    _ ≤ (Option.some '' S).encard + 1 := Set.encard_insert_le _ _
    _ = S.encard + 1 := by rw [(Option.some_injective F).encard_image]
    _ ≤ B + 1 := by gcongr
    _ = ((B + 1 : ℕ) : ℕ∞) := by push_cast; rfl

end w_arith.uniform_boundedness_of_preperiodic_points
