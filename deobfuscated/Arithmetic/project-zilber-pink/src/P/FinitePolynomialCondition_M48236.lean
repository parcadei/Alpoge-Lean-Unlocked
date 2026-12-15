import P.DifferentialHeightData_M51859
import P.ExistsBoundedAnnihilatorOfAeval_M86607
import P.GrowthGroupPowersConjugatesAndClasses_M40508
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PolynomialMethods.ArithmeticPolynomial_4.LocalScaleSystem]
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.RankedValueSpace.PolynomialMatrices_3
open Matrix Polynomial finite_scale_index.L finite_scale_index.growth_subalgebra.coordinate_relation_set
open IsNilpotent (exp)
variable {n : ℕ} {L : IntegralLieBracket n} {K : Type} [Field K] [CharZero K] {A X Y : transform_compatible n K} {x e h t : complex_coordinate_condition n K} {a : K}
variable {s : Finset ℤ} {O : Finset (complex_coordinate_condition n K)} {χ ψ : complex_coordinate_condition n K → ℤ}
theorem finite_polynomial_condition_12 : polynomial_matrix_condition_1 := by
  refine fun n L u => ⟨_, Nat.factorial_pos ((n + 1) ^ n), fun K _ _ h z z0 ⟨s, hs⟩ => ?_⟩
  classical
  replace u : (scaled_mul_mem_filtration L K).det ≠ 0 := by
    rw [show scaled_mul_mem_filtration L K = (Rat.castHom K).mapMatrix (scaled_mul_mem_filtration L ℚ) from Matrix.ext fun _ _ => (Rat.cast_intCast _).symm, ← RingHom.map_det]
    exact (_root_.map_ne_zero _).2 u
  replace hs : complex_scalar_tuple_condition L s h := by
    rw [← aeval_map_algebraMap K] at hs
    simpa [complex_scalar_tuple_condition, Lagrange.nodal, Polynomial.map_prod] using hs
  have it : ∀ t, (∃ w ∈ U L K, w *ᵥ h = t) → complex_scalar_tuple_condition L s t := by
    rintro _ ⟨w, tez_100, rfl⟩
    obtain ⟨a, ⟨w', -, j⟩, -⟩ := unipotent_inverse_and_conjugation tez_100
    rw [complex_scalar_tuple_condition, ← mul_one (aeval _ _), ← j, ← mul_assoc, ← uniform_bound_self_adjoint_integral_matrix (a h), hs, mul_zero, zero_mul]
  obtain ⟨O, ⟨def_101, ist_100, matrix_criterion_of_valuation_reduction⟩, homogeneous_relation_matrix⟩ := Set.Finite.exists_maximalFor' Finset.card
    {O : Finset (complex_coordinate_condition n K) | h ∈ O ∧ (∀ t ∈ O, DifferentialHeightData L O 0 t) ∧ ∀ t ∈ O, ∃ w ∈ U L K, w *ᵥ h = t}
    ((Set.finite_Iic _).subset (Set.forall_mem_image.2 fun O m => bound u (fun t a => it t (m.2.2 t a)) m.2.1 m.2.2))
    ⟨{h}, by simp, by simp [DifferentialHeightData, ad_mul_vec_self_1], by simpa using ⟨1, one_mem _, one_mulVec h⟩⟩
  have i := fun t a => it t (matrix_criterion_of_valuation_reduction t a)
  obtain ⟨q, hq⟩ := Nat.dvd_factorial (Finset.card_pos.2 ⟨h, def_101⟩) (bound u i ist_100 matrix_criterion_of_valuation_reduction)
  have D : ∀ (j : ℤ) χ x, DifferentialHeightData L O χ x → ∀ t ∈ O, trace_mul_nilpotent_eq_zero L s (fun i => z ^ (j * i)) t *ᵥ x = z ^ (j * χ t) • x :=
    fun j χ x v t m => (i t m).trace_mul_nilpotent_eq_zero (v t m) _
  have cont_diff_at_smul_fderiv_apply : ∀ χ x, DifferentialHeightData L O χ x → x ≠ 0 → ∑ t ∈ O, χ t = 0 := fun χ x v x0 => by_contra fun ne => by
    obtain ⟨t, m, z⟩ := Finset.exists_ne_zero_of_sum_ne_zero ne
    obtain ⟨r, r1, k, shifted_commutator_sandwich_eq_zero, mul_106, r2⟩ := exists_root_reflection_matrix u i ist_100 v m z
    obtain ⟨-, ⟨r', -, j⟩, -⟩ := unipotent_inverse_and_conjugation r1
    have st : ∀ t ∈ O, r *ᵥ t ∈ O := fun t m => by_contra fun n => by
      have c : ∀ t' ∈ O, ad L K t' *ᵥ r *ᵥ t = 0 := fun t' m' => by
        rw [r2 t m, mulVec_sub, mulVec_smul, ist_100 t m t' m', shifted_commutator_sandwich_eq_zero t' m']
        simp
      have := homogeneous_relation_matrix (j := insert (r *ᵥ t) O) ⟨Finset.mem_insert_of_mem def_101, by
        simp only [DifferentialHeightData, Finset.forall_mem_insert, Pi.zero_apply, Int.cast_zero, zero_smul] at ist_100 ⊢
        exact ⟨⟨ad_mul_vec_self_1 _, c⟩, fun t' m' => ⟨by rw [ad_mul_vec_eq_neg_swap, c t' m', neg_zero], ist_100 t' m'⟩⟩,
        (Finset.forall_mem_insert _ _ _).2 ⟨(matrix_criterion_of_valuation_reduction t m).elim fun w e => ⟨_, mul_mem r1 e.1, by rw [← mulVec_mulVec, e.2]⟩, matrix_criterion_of_valuation_reduction⟩⟩
        (Finset.card_le_card (Finset.subset_insert _ _))
      rw [Finset.card_insert_of_notMem n] at this
      omega
    have inj : Function.Injective r.mulVec := mulVec_injective_iff_isUnit.2 (.of_mul_eq_one _ j)
    have := Finset.sum_image (s := O) (f := id) inj.injOn
    rw [Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.2 st) (Finset.card_image_of_injective _ inj).ge,
      Finset.sum_congr rfl (show ∀ t ∈ O, id (r *ᵥ t) = id t - _ from r2), Finset.sum_sub_distrib, ← Finset.sum_smul, eq_comm,
      sub_eq_self, ← Int.cast_sum] at this
    rw [(smul_eq_zero.1 this).resolve_left (Int.cast_ne_zero.2 ne), ad_zero_2, zero_mulVec] at mul_106
    exact smul_ne_zero two_ne_zero x0 mul_106.symm
  have aut : SurjectiveParabolicLieEndomorphism L (trace_mul_nilpotent_eq_zero L s (fun i => z ^ (q * i)) h) := is_unit_of_specialized_block_matrix i ist_100 (LinearMap.eqLocus (left_mul_linear_map _ (matrix_to_derivation_polynomial L K)) (mem_theta_addition_law_iff _ (ad_commutes_with_local_operators _ (matrix_to_derivation_polynomial L K))))
    fun χ x v => matrix_ext_of_eval_eq i ist_100 fun ψ y v' => by
      rw [left_mul_apply, right_mul_apply, matrix_pullback_apply, ← ad_eq_structure_matrix, ← ad_eq_structure_matrix, ← mulVec_mulVec, ← mulVec_mulVec, D _ _ _ (v.exists_integral_commutator_expansion v') h def_101, D _ _ _ v h def_101,
        D _ _ _ v' h def_101, ad_smul_of_comm_ring, mulVec_smul, smul_mulVec, smul_smul, Pi.add_apply, mul_add, zpow_add₀ z0, mul_comm]
  obtain ⟨τ, t1, t2⟩ := witt_filtration_finset_prod (L := L) (O := O) (U L K) (fun t χ => z ^ (-q * χ t) * z ^ (q * χ h)) O fun t m => by
    obtain ⟨w, tez_100, rfl⟩ := matrix_criterion_of_valuation_reduction t m
    obtain ⟨a, ⟨w', twm_100, j⟩, c⟩ := unipotent_inverse_and_conjugation tez_100
    refine ⟨_, mul_mem (c _ (trace_mul_nilpotent_eq_zero L s (fun i => z ^ (-q * i)) h) aut (matrix_ext_of_eval_eq i ist_100 fun χ x v => ?_)) twm_100, fun χ x v => ?_⟩
    · rw [← mulVec_mulVec, D _ _ _ v h def_101, mulVec_smul, D _ _ _ v h def_101, smul_smul, ← zpow_add₀ z0]
      simp
    · rw [mul_assoc _ w, show w * trace_mul_nilpotent_eq_zero L s _ h = trace_mul_nilpotent_eq_zero L s _ (w *ᵥ h) * w from uniform_bound_self_adjoint_integral_matrix (a h) _, mul_assoc, mul_assoc, j, mul_one,
        ← mulVec_mulVec, D _ _ _ v _ m, mulVec_smul, D _ _ _ v h def_101, smul_smul]
  refine ⟨τ, t1, fun x j e => ?_⟩
  rw [show τ = trace_mul_nilpotent_eq_zero L s (fun i => z ^ ((O.card * q : ℕ) * i)) h from matrix_ext_of_eval_eq i ist_100 fun χ x v => ?_, hq]
  · exact hs.trace_mul_nilpotent_eq_zero e _
  obtain rfl | x0 := eq_or_ne x 0
  · simp
  rw [t2 χ x v, D _ _ _ v h def_101, Finset.prod_mul_distrib, Finset.prod_const, ← _root_.zpow_natCast, ← _root_.zpow_mul,
    show ∏ t ∈ O, z ^ (-q * χ t) = z ^ ∑ t ∈ O, -q * χ t from ?_, ← Finset.mul_sum, cont_diff_at_smul_fderiv_apply χ x v x0, mul_zero, zpow_zero, one_mul,
    Nat.cast_mul, mul_comm _ (O.card : ℤ), mul_assoc]
  exact O.induction_on (by simp) fun a T m ih => by rw [Finset.prod_insert m, Finset.sum_insert m, zpow_add₀ z0, ih]
end finite_scale_index.RankedValueSpace.PolynomialMatrices_3
