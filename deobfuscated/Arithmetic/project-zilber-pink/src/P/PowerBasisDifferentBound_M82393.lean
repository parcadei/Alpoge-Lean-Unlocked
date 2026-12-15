import P.FiniteCriterionOfSpecialization_M59918
import P.AlgebraicIndependentOfAdjoinEqTop_M73942

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.fib_100.descends_to_subfield
open Matrix Module finite_scale_index.L finite_scale_index.IsHypersurfacePresentation
open SiegelGeometry (HomogeneousEliminationData)

section
variable {n : ℕ} {N : ℕ} {A B : transform_compatible n ℤ}
def pow_100 (N : ℕ) : transform_compatible n ℤ →+* transform_compatible n (ZMod N) := (Int.castRingHom (ZMod N)).mapMatrix
theorem conjugate_period_lattice_iff_local : ConjugatePeriodLattice N A B ↔ pow_100 N A = pow_100 N B := by
  rw [← sub_eq_zero, ← map_sub, ← Matrix.ext_iff]
  exact forall₂_congr fun i j => (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).symm
theorem jacobian_power_relation_specialization {a : ℤ} (h : ∀ N : ℕ, 0 < N → (N : ℤ) ∣ a) : a = 0 :=
  Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (h _ (Nat.succ_pos a.natAbs)) (Nat.lt_succ_self _)
theorem eq_limit_of_normalized_gap (h : ∀ N, 0 < N → ConjugatePeriodLattice N A B) : A = B :=
  sub_eq_zero.1 (Matrix.ext fun i j => jacobian_power_relation_specialization fun N a => h N a i j)
theorem trace_matrix_lift (A : transform_compatible n ℤ) : (pow_100 N A).trace = (A.trace : ℤ) := by simp [pow_100, trace]

theorem trace_transpose_mul_pos_1 {Q T : transform_compatible n ℝ} (h : Q.PosDef) (s : Tᵀ * Q = Q * T) (z : T ≠ 0) : 0 < (T * T).trace := by
  obtain ⟨P, P', d, e, -, rfl⟩ := exists_quadratic_lie_separator h s
  rw [mul_assoc, ← mul_assoc P', ← mul_assoc P', mul_eq_one_comm.1 e, one_mul, ← mul_assoc, trace_mul_comm, ← mul_assoc,
    ← mul_assoc, mul_eq_one_comm.1 e, one_mul, diagonal_mul_diagonal, trace_diagonal]
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (show d ≠ 0 by rintro rfl; exact z (by simp))
  exact Finset.sum_pos' (fun j _ => mul_self_nonneg _) ⟨i, Finset.mem_univ i, mul_self_pos.2 hi⟩
end

variable {D : IsHypersurfacePresentation} {u u' : ℕ → transform_compatible D.n ℤ} {y : complex_coordinate_condition D.n ℝ}

theorem compressed_linear_combination (w : CompatibleLieCongruences D u u') {A B : transform_compatible D.n ℤ} (h : ∀ N, 0 < N → pow_100 N A * pow_100 N (u N) = pow_100 N B * pow_100 N (u N)) : A = B :=
  eq_limit_of_normalized_gap fun N a => conjugate_period_lattice_iff_local.2 (by
    have e := conjugate_period_lattice_iff_local.1 (w.inv N a).2
    rw [map_mul, map_one] at e
    rw [← mul_one (pow_100 N A), ← e, ← mul_assoc, h N a, mul_assoc, e, mul_one])

theorem exists_base_coordinates_of_galois_stable_line (map_ring_bifiltration_exp_mul_exp : binary_cubic_value_1) (w : CompatibleLieCongruences D u u') (triple_sub_one_mul_eq_zero : ConjugatePeriodLattice 3 (u 3) 1) {Q : transform_compatible D.n ℝ} (hQ : Q.PosDef) (S : Set (transform_compatible D.n ℤ))
    (h : ∀ z ∈ S, (z.map Int.cast)ᵀ * Q = Q * z.map Int.cast ∧ ∃ z' ∈ S, ∀ M, 0 < M → ConjugatePeriodLattice M (u M * z) (z' * u M)) :
    ∀ z ∈ S, ∀ M, 0 < M → ConjugatePeriodLattice M (u M * z) (z * u M) := by
  let c : transform_compatible D.n ℤ →+* transform_compatible D.n ℝ := (Int.castRingHom ℝ).mapMatrix
  let A : AddSubgroup (ℕ → transform_compatible D.n ℤ) :=
    { carrier := {z | ∀ j, (c (z j))ᵀ * Q = Q * c (z j) ∧
        ∀ M, 0 < M → pow_100 M (u M) * pow_100 M (z j) = pow_100 M (z (j + 1)) * pow_100 M (u M)}
      add_mem' := fun a b j => ⟨by rw [Pi.add_apply, map_add, transpose_add, add_mul, mul_add, (a j).1, (b j).1],
        fun M m => by rw [Pi.add_apply, Pi.add_apply, map_add, map_add, add_mul, mul_add, (a j).2 M m, (b j).2 M m]⟩
      zero_mem' := fun j => ⟨by simp, fun M m => by simp⟩
      neg_mem' := fun a j => ⟨by rw [Pi.neg_apply, map_neg, transpose_neg, neg_mul, mul_neg, (a j).1],
        fun M m => by rw [Pi.neg_apply, Pi.neg_apply, map_neg, map_neg, neg_mul, mul_neg, (a j).2 M m]⟩ }
  have key := map_ring_bifiltration_exp_mul_exp A (AddMonoidHom.mk' (fun a => AddMonoidHom.mk' (fun b => (a.1 0 * b.1 0).trace) fun b b' => by
      rw [← trace_add, ← mul_add]; rfl) fun a a' => AddMonoidHom.ext fun b =>
        show ((a.1 0 + a'.1 0) * b.1 0).trace = _ + _ by rw [add_mul, trace_add]; rfl)
    (fun a => ⟨fun j => a.1 (j + 1), fun j => a.2 (j + 1)⟩) (fun a b => trace_mul_comm (a.1 0) (b.1 0)) (fun a ne => by
      have z : c (a.1 0) ≠ 0 := fun e => ne (Subtype.ext (funext fun j => by
        induction j with
        | zero => exact Matrix.ext fun p q => Int.cast_eq_zero.1 (congrFun (congrFun e p) q)
        | succ j ih =>
          refine compressed_linear_combination w fun M m => ?_
          rw [← (a.2 j).2 M m, show a.1 j = 0 from ih]
          simp))
      have := trace_transpose_mul_pos_1 hQ (a.2 0).1 z
      rw [← map_mul, show (c (a.1 0 * a.1 0)).trace = ((a.1 0 * a.1 0).trace : ℤ) by simp [c, trace, mul_apply]] at this
      exact_mod_cast this) (fun a b => sub_eq_zero.1 (jacobian_power_relation_specialization fun M m => by
      have e := conjugate_period_lattice_iff_local.1 (w.inv M m).2
      rw [map_mul, map_one] at e
      refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ M).1 ?_
      change (((a.1 1 * b.1 1).trace - (a.1 0 * b.1 0).trace : ℤ) : ZMod M) = 0
      rw [Int.cast_sub, ← trace_matrix_lift, ← trace_matrix_lift, map_mul, map_mul, ← mul_one (pow_100 M (b.1 1)), ← e, ← mul_assoc (pow_100 M (b.1 1)),
        ← (b.2 0).2 M m, ← mul_assoc, ← mul_assoc, ← (a.2 0).2 M m, trace_mul_comm, ← mul_assoc, ← mul_assoc,
        mul_eq_one_comm.1 e, one_mul, sub_self])) (fun a => by
      have e : ∀ j, ConjugatePeriodLattice 3 (a.1 (j + 1)) (a.1 j) := fun j => conjugate_period_lattice_iff_local.2 (by
        have := (a.2 j).2 3 three_pos
        rw [conjugate_period_lattice_iff_local.1 triple_sub_one_mul_eq_zero, map_one, one_mul, mul_one] at this
        exact this.symm)
      choose b hb using e
      obtain ⟨b, hb⟩ : ∃ b : ℕ → transform_compatible D.n ℤ, ∀ j, a.1 (j + 1) - a.1 j = 3 • b j :=
        ⟨fun j => Matrix.of (b j), fun j => Matrix.ext fun p q => (hb j p q).trans (nsmul_eq_mul 3 _).symm⟩
      refine ⟨⟨b, fun j => ⟨?_, fun M m => ?_⟩⟩, Subtype.ext (funext hb)⟩
      · have hc : (3 : ℝ) • c (b j) = c (a.1 (j + 1)) - c (a.1 j) := by
          rw [← map_sub, hb, map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_ofNat]
        refine smul_right_injective _ (three_ne_zero (α := ℝ)) (show (3 : ℝ) • (_ * Q) = (3 : ℝ) • (Q * _) from ?_)
        rw [← smul_mul_assoc, ← transpose_smul, ← mul_smul_comm, hc, transpose_sub, sub_mul, mul_sub, (a.2 j).1, (a.2 (j + 1)).1]
      · have ad_cube_apply_eq_ad_apply := Nat.mul_pos three_pos m
        have e : ConjugatePeriodLattice (3 * M) (u (3 * M) * 3 • b j) (3 • b (j + 1) * u (3 * M)) := conjugate_period_lattice_iff_local.2 (by
          rw [← hb, ← hb, map_mul, map_mul, map_sub, map_sub, mul_sub, sub_mul, (a.2 j).2 _ ad_cube_apply_eq_ad_apply, (a.2 (j + 1)).2 _ ad_cube_apply_eq_ad_apply])
        rw [conjugate_period_lattice_iff_local.1 (w.cyclotomic_exponents_compatible M _ ad_cube_apply_eq_ad_apply (Dvd.intro_left 3 rfl)).1, ← map_mul, ← map_mul]
        refine conjugate_period_lattice_iff_local.1 fun p q => (mul_dvd_mul_iff_left (three_ne_zero (α := ℤ))).1 ?_
        have := e p q
        rwa [mul_smul_comm, smul_mul_assoc, ← smul_sub, Nat.cast_mul, Matrix.smul_apply, nsmul_eq_mul] at this)
  choose! f f1 f2 using fun z a => (h z a).2
  intro z hz M m
  have s : ∀ j, f^[j] z ∈ S := fun j => Function.Iterate.rec (· ∈ S) hz f1 j
  have := congrFun (congrArg Subtype.val (key ⟨fun j => f^[j] z, fun j => ⟨(h _ (s j)).1, fun M m => by
    simp only [← map_mul, Function.iterate_succ_apply']
    exact conjugate_period_lattice_iff_local.1 (f2 _ (s j) M m)⟩⟩)) 0
  have e := f2 z hz M m
  rwa [show f z = z from this] at e

theorem exponential_matrix_intertwining {U : RootCorootAxioms D.n} {N : ℕ} {v : transform_compatible D.n ℤ} (h : D.lie_subspace_compatible U y) (p : D.HomogeneousMetricData U N v) :
    (v.map Int.cast)ᵀ * D.exists_exponential_summability y = D.exists_exponential_summability y * v.map Int.cast := by
  have e : ((N : ℝ) • 1 - v.map Int.cast)ᵀ * D.exists_exponential_summability y * v.map Int.cast = 0 := Matrix.ext fun i j => by
    have a := killing_pairing_eq_zero (p.2 (Pi.single i 1)).2 (local_approximation_bound.mul_vec_mem_residue_set h (rational_cast_mem_real_span (p.2 (Pi.single j 1)).1))
    rw [killing_pairing_ne_zero, ← neg_eq_zero, ← local_approximation_bound.bilinear_form_eq_trace] at a
    rw [mul_assoc, Matrix.zero_apply, ← a, mul_apply, dotProduct]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    · simp [cartier_operator_of_perfect_field, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, one_apply, Pi.single_apply, apply_ite]
    · simp [cartier_operator_of_perfect_field, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, mul_apply, mulVec, dotProduct, Pi.single_apply]
  have s : (D.exists_exponential_summability y)ᵀ = D.exists_exponential_summability y := (local_approximation_bound.matrix_pos_def_of_mem h.1).isHermitian
  have e' := congrArg transpose e
  rw [transpose_mul, transpose_mul, transpose_transpose, s, transpose_zero, mul_sub, mul_sub, sub_eq_zero] at e'
  rw [transpose_sub, sub_mul, sub_mul, sub_eq_zero, mul_assoc _ᵀ, mul_assoc _ᵀ, ← e'] at e
  refine smul_right_injective _ (Nat.cast_ne_zero.2 p.1.ne' : (N : ℝ) ≠ 0) ?_
  simpa using e.symm

theorem prefix_permutation_of_compatibility (map_ring_bifiltration_exp_mul_exp : binary_cubic_value_1) (count_le_succ_height_mul_pi : F.lie_trace_nondegeneracy) (m0 : integer_exponent_data) (k : K) (matrix_reduction_of_auxiliary_bounds : differential_continuity_condition_35) {C : CompatibleLevelSystem D} (c1 : InvariantPolynomialCorrespondence C) {σ : ℂ ≃+* ℂ} {U : RootCorootAxioms D.n}
    (m : C.GaloisLevelCompatibility σ y y u) (inu_100 : D.ultrafilter_bounded U y) : FinitePrefixPermutation u U U := by
  obtain ⟨u', w, -⟩ := (m0 D C σ y y u m).1
  have st : ∀ N U v, D.ultrafilter_bounded U y → D.HomogeneousMetricData U N v → ∃ U' v', D.ultrafilter_bounded U' y ∧ D.HomogeneousMetricData U' N v' ∧ FinitePrefixPermutation u U U' ∧
      ∀ M, 0 < M → ConjugatePeriodLattice M (u M * v) (v' * u M) := fun N U v t p => by
    obtain ⟨U', t', a1, a2, -⟩ := matrix_reduction_of_auxiliary_bounds D C σ y y u U c1 m t
    obtain ⟨N', d⟩ := (count_le_succ_height_mul_pi D U' y t'.1).1
    obtain ⟨v', evr_100, blm_100⟩ := ((k D u u' w U U' a1).2.2.2.2 a2.le).2 N v N' p d
    exact ⟨U', v', t', evr_100, a1, blm_100⟩
  obtain ⟨N, d⟩ := (count_le_succ_height_mul_pi D U y inu_100.1).1
  obtain ⟨v, p⟩ := ((count_le_succ_height_mul_pi D U y inu_100.1).2.1 N).1 d
  have fx := exists_base_coordinates_of_galois_stable_line map_ring_bifiltration_exp_mul_exp w (C.wf _ _ _ _ m).2.2.1 (local_approximation_bound.matrix_pos_def_of_mem inu_100.1.1) {v | ∃ U, D.ultrafilter_bounded U y ∧ D.HomogeneousMetricData U N v}
    (fun v ⟨U, t, p⟩ => ⟨exponential_matrix_intertwining t.1 p, (st N U v t p).elim fun U' ⟨v', a⟩ => ⟨v', ⟨U', a.1, a.2.1⟩, a.2.2.2⟩⟩) v ⟨U, inu_100, p⟩
  obtain ⟨U', v', t', p', a1, a2⟩ := st N U v inu_100 p
  obtain rfl : v = v' := compressed_linear_combination w fun M a => by
    rw [← map_mul, ← map_mul, ← conjugate_period_lattice_iff_local.1 (fx M a), conjugate_period_lattice_iff_local.1 (a2 M a)]
  refine fun M a x hx => (a1 M a x hx).imp fun b hb => ⟨?_, hb.2⟩
  have e := local_approximation_bound.eq_zero_of_residue_pairings t'.1 (sub_mem (U'.smul_mem (N : ℚ) hb.1) (p'.2 b).1) (p'.2 b).2
  rw [← U.smul_mem_iff (Nat.cast_ne_zero.2 p.1.ne' : (N : ℚ) ≠ 0), sub_eq_zero.1 e]
  exact (p.2 b).1

theorem polynomial_analyticity_of_continuity (map_ring_bifiltration_exp_mul_exp : binary_cubic_value_1) (count_le_succ_height_mul_pi : F.lie_trace_nondegeneracy) (m0 : integer_exponent_data) (k : K) (c1 : exists_dvd_of_box_dimension) (matrix_reduction_of_auxiliary_bounds : differential_continuity_condition_35) : polynomial_analyticity_condition_1 :=
  fun D C _ _ _ _ m inu_100 => prefix_permutation_of_compatibility map_ring_bifiltration_exp_mul_exp count_le_succ_height_mul_pi m0 k matrix_reduction_of_auxiliary_bounds (c1 D C) m inu_100

end finite_scale_index.fib_100.descends_to_subfield
