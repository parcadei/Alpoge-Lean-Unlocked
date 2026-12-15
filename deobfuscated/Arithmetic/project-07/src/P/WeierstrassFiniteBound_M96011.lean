module

public import P.WeierstrassValue_M10332

@[expose] public section

namespace Corollaries_1

open WeierstrassCurve

private lemma two_cubic_variable_change {K : Type} [Field K] (W : WeierstrassCurve K)
    (C : VariableChange K) (x : K) :
    twoCubic_1 W ((C.u : K) ^ 2 * x + C.r) = (C.u : K) ^ 6 * twoCubic_1 (C • W) x := by
  have hu : (C.u : K) ≠ 0 := C.u.ne_zero
  simp only [twoCubic_1, variableChange_b₂, variableChange_b₄, variableChange_b₆,
    Units.val_inv_eq_inv_val]
  field_simp
  ring

theorem weierstrass_finite_bound_2 : weierstrass_discriminant_hypothesis := by
  classical
  intro h_mem_1423 K _ W C
  obtain ⟨e, he⟩ := h_mem_1423 K W C
  refine ⟨e, fun p T _ hT => ?_⟩
  have height_bound_prod : ∏ k ∈ Finset.Ico 1 p, twoCubic_1 W ((k • e T).xRep 0) =
      ((C.u : K) ^ 6) ^ (p - 1) * ∏ k ∈ Finset.Ico 1 p, twoCubic_1 (C • W) ((k • T).xRep 0) := by
    rw [← Nat.card_Ico 1 p, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k hk => ?_
    rw [Finset.mem_Ico] at hk
    have h_mem_1543 : k • T ≠ 0 := nsmul_ne_zero_of_lt_addOrderOf (by omega) (hT ▸ hk.2)
    rw [← map_nsmul, he _ h_mem_1543, two_cubic_variable_change]
  rw [torsion_point_invariant, torsion_point_invariant, height_bound_prod, variableChange_Δ, Units.val_inv_eq_inv_val]
  have hu : (C.u : K) ^ 12 ≠ 0 := pow_ne_zero _ C.u.ne_zero
  generalize ∏ k ∈ Finset.Ico 1 p, twoCubic_1 (C • W) ((k • T).xRep 0) = P
  rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, inv_pow, inv_pow, div_eq_mul_inv, div_eq_mul_inv,
    mul_inv, inv_inv]
  ring

end Corollaries_1
