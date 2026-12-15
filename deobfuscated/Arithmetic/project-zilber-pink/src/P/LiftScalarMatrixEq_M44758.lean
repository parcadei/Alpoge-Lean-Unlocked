import P.MatrixImageIntCast_M71115

open scoped BigOperators ENNReal
noncomputable section
namespace w_arith.AllDegreesForm_1
open Ari_102 NumberField Module translated_modular_norm

namespace NumberFieldScalarExtension
variable {A : DenseRationalPlaceSystem} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
  (E : NumberFieldScalarExtension A.toNormalizedMeasureAction 𝔽 ω) (ℓ : Nat.Primes) {T' : Closed_1}
  (h : SubobjectReindexing (A.pl ℓ).T T' (Fin (finrank ℚ 𝔽)))

private theorem lift_scalar_matrix_eq (c : 𝓞 𝔽) (hc : c ≠ 0) (S : E.B.M.Sub Unit) :
    (E.st.e Unit S).map (cast_int_matrix ℚ (exists_lift_of_reduction ω (Matrix.of fun _ _ : Unit => c))) = E.st.e Unit S := by
  have hc' : (algebraMap (𝓞 𝔽) 𝔽 c) ≠ 0 := by simpa using hc
  have ht : integer_matrix_to_field (Matrix.of fun _ _ : Unit => c) = (algebraMap (𝓞 𝔽) 𝔽 c) • (1 : Matrix Unit Unit 𝔽) := by
    ext i j
    simp [integer_matrix_to_field]
  rw [← lift_integer_matrix_eq_cast E.b_eq, ← E.st.map, ht, map_smul_one_eq_self hc']

private theorem scalar_matrix_norm_le (c : 𝓞 𝔽) (hc : c ≠ 0) (S : E.B.M.Sub Unit) :
    (A.disjoint_average_norm_dist_bounds ℓ (E.st.e Unit S)).map (exists_lift_of_reduction ω (Matrix.of fun _ _ : Unit => c)) ≤ A.disjoint_average_norm_dist_bounds ℓ (E.st.e Unit S) := by
  have key := A.local_subspace_map ℓ (exists_lift_of_reduction ω (Matrix.of fun _ _ : Unit => c)) (E.st.e Unit S)
  rwa [lift_scalar_matrix_eq E c hc S] at key

private theorem map_integral_scalar_compatibility (a : 𝓞 𝔽) (ha : a ≠ 0) (S : E.B.M.Sub Unit) :
    A.disjoint_average_norm_dist_bounds ℓ (E.st.e Unit S) ⊓ ((A.pl ℓ).T.o.pow (Unit × Fin (finrank ℚ 𝔽))).map (exists_lift_of_reduction ω (Matrix.of fun _ _ : Unit => a)) =
      (A.disjoint_average_norm_dist_bounds ℓ (E.st.e Unit S)).map (exists_lift_of_reduction ω (Matrix.of fun _ _ : Unit => a)) := by
  classical
  set T := (A.pl ℓ).T
  set RootCorootAxioms := A.disjoint_average_norm_dist_bounds ℓ (E.st.e Unit S)
  set O := T.o.pow (Unit × Fin (finrank ℚ 𝔽))
  set R := exists_lift_of_reduction ω (Matrix.of fun _ _ : Unit => a)
  have hpure := (A.prime_congruence_1 ℓ (E.st.e Unit S)).1
  have hC : RootCorootAxioms ∈ T.C _ := hpure.1
  have h_mem_1787 : O ∈ T.C _ := Closed_1.origin_mem_unit_cone_1
  refine le_antisymm ?_ (le_inf (scalar_matrix_norm_le E ℓ a ha S) (int_102.Sub.map_monomial_1 _ hpure.2.1))
  set Y := RootCorootAxioms ⊓ O.map R
  have hY : Y ∈ T.C _ := (T.C _).inf_mem hC (T.matrix_mem_1 R O h_mem_1787)
  set Z := O ⊓ Y.exi_108 R
  have int_109 : Z ∈ T.C _ := T.subspace_correspondence_inf_matrix R O h_mem_1787 Y hY
  have h_loc_1991 : Z.map R = Y := by
    rw [int_102.Sub.map_inf_comap]
    exact inf_eq_right.2 inf_le_right
  obtain ⟨a', ha'⟩ : a ∣ (((Algebra.norm ℤ a).natAbs : ℕ) : 𝓞 𝔽) := by
    have key := Ideal.absNorm_mem (Ideal.span {a})
    rw [Ideal.absNorm_span_singleton] at key
    exact Ideal.mem_span_singleton.1 key
  set q : ℤ := ((Algebra.norm ℤ a).natAbs : ℤ)
  have hN : Algebra.norm ℤ a ≠ 0 := Algebra.norm_ne_zero_iff.2 ha
  have hq : q ≠ 0 := by simpa [q] using hN
  have h_lt_1251 : a' ≠ 0 := by
    rintro rfl
    rw [mul_zero, Nat.cast_eq_zero, Int.natAbs_eq_zero] at ha'
    exact hN ha'
  set R' := exists_lift_of_reduction ω (Matrix.of fun _ _ : Unit => a')
  have h_loc_4634 : R' * R = q • (1 : Matrix (Unit × Fin (finrank ℚ 𝔽)) (Unit × Fin (finrank ℚ 𝔽)) ℤ) := by
    have e1 : (Matrix.of fun _ _ : Unit => a') * (Matrix.of fun _ _ : Unit => a) =
        cast_int_matrix (𝓞 𝔽) (q • (1 : Matrix Unit Unit ℤ)) := by
      refine Matrix.ext fun i j => ?_
      simp only [Matrix.mul_apply, Matrix.of_apply, Finset.univ_unique, Finset.sum_singleton, cast_int_matrix,
        Matrix.map_apply, Matrix.smul_apply, Subsingleton.elim i j, Matrix.one_apply_eq, smul_eq_mul, mul_one]
      rw [mul_comm, ← ha']
      exact (Int.cast_natCast _).symm
    show exists_lift_of_reduction ω _ * exists_lift_of_reduction ω _ = _
    rw [← exists_lift_of_reduction_mul, e1, cast_tensor_identity, matrix_tensor_identity_smul_one]
    exact Matrix.ext fun i j => by simp only [cast_int_matrix, Matrix.map_apply, Int.cast_id]
  have h1 : Z.map (q • 1) = T.exists_uniform_valuation_bound_of_is_algebraic (padicValInt ℓ q) Z := A.prime_condition_of_integral_family ℓ Z int_109 q hq
  have h2 : RootCorootAxioms ⊓ O.map (q • 1) = T.exists_uniform_valuation_bound_of_is_algebraic (padicValInt ℓ q) RootCorootAxioms := by
    rw [A.prime_condition_of_integral_family ℓ O h_mem_1787 q hq]
    exact hpure.2.2 _ (Nat.cast_nonneg _)
  have h3 : Z.map (q • 1) ≤ RootCorootAxioms ⊓ O.map (q • 1) := by
    rw [← h_loc_4634, ← int_102.Sub.ring_map_comp_compatible, ← int_102.Sub.ring_map_comp_compatible, h_loc_1991]
    exact le_inf ((int_102.Sub.map_monomial_1 _ inf_le_left).trans (scalar_matrix_norm_le E ℓ a' h_lt_1251 S))
      (int_102.Sub.map_monomial_1 _ inf_le_right)
  rw [h1, h2] at h3
  rw [← h_loc_1991]
  exact int_102.Sub.map_monomial_1 _ ((Closed_1.transform_le_transform_iff _ int_109 hC).1 h3)

theorem scalar_index_eq_norm_valuation (hs : E.subobject_predicate_condition fun _ _ _ => True) (a : 𝓞 𝔽) (S : E.B.M.Sub Unit) (ha : a ≠ 0) :
    T'.rel (E.subobject_order_map ℓ h Unit S) (h.matrix_image ω (Matrix.of fun _ _ : Unit => a) T'.o) =
      ENNReal.ofReal (padicValInt ℓ (Algebra.norm ℤ a) / finrank ℚ 𝔽 * Fin_101.eta_100 S) := by
  classical
  have hidx := hs ℓ Unit S a trivial ha
  have e1 : (a • (1 : Matrix Unit Unit (𝓞 𝔽))) = Matrix.of fun _ _ => a := by
    ext i j
    simp
  rw [e1] at hidx
  simp only [DenseRationalPlaceSystem.local_matrix_error] at hidx
  rw [lift_scalar_matrix_eq E a ha S] at hidx
  have hrel := h.rel (E.subobject_order_map ℓ h Unit S) (h.matrix_image ω (Matrix.of fun _ _ : Unit => a) T'.o)
  have pri_108 : h.e Unit (h.matrix_image ω (Matrix.of fun _ _ : Unit => a) T'.o) =
      ((A.pl ℓ).T.o.pow (Unit × Fin (finrank ℚ 𝔽))).map (exists_lift_of_reduction ω (Matrix.of fun _ _ : Unit => a)) := by
    rw [SubobjectReindexing.matrix_image, OrderIso.apply_symm_apply, h.map_origin_eq_pow]
  rw [E.embedding_map_compatibility, pri_108, ← (A.pl ℓ).T.rel_inf_right,
    map_integral_scalar_compatibility E ℓ a ha S, hidx, Fintype.card_fin] at hrel
  have hd : (0 : ℝ) < finrank ℚ 𝔽 := by exact_mod_cast Module.finrank_pos
  rw [show (padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / finrank ℚ 𝔽 * Fin_101.eta_100 S =
      padicValInt ℓ (Algebra.norm ℤ a) * Fin_101.eta_100 S / finrank ℚ 𝔽 by ring, ENNReal.ofReal_div_of_pos hd,
    ENNReal.ofReal_natCast, ENNReal.eq_div_iff (by exact_mod_cast hd.ne') (ENNReal.natCast_ne_top _)]
  exact hrel

end NumberFieldScalarExtension
end w_arith.AllDegreesForm_1
