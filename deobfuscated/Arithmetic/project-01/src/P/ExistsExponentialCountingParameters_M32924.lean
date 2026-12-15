import P.FiniteRelationWitnesses_M99403
import P.EventuallyNormSubFderivLeSecondVariabl_M98716
import P.ExistsKernelVectorOrBoundedMultiplier_M35805

set_option autoImplicit false

namespace SmoothHypersurfaces_1.EffectiveForm_1
namespace NumberFieldPlaces_2
open NumberField Module

theorem exists_exponential_counting_parameters {σ n k m : ℕ} (hn : n ≤ σ) (hk : 1 ≤ k) (hm : m ≤ n * k) :
    2 * ((6 * m + 13) ^ m * n) ≤ 2 ^ (2 * k) ^ (6 * (σ * σ) + 14 * σ + 1 + 2) := by
  have h1 : (6 * m + 13) ^ m ≤ (2 ^ (6 * m + 13)) ^ m := Nat.pow_le_pow_left Nat.lt_two_pow_self.le m
  have h2 : n ≤ 2 ^ n := Nat.lt_two_pow_self.le
  have h3 : m ≤ σ * k := hm.trans (Nat.mul_le_mul_right k hn)
  have h4 : k ≤ k * k := Nat.le_mul_of_pos_left k hk
  have h5 : (6 * m + 13) * m + n + 1 ≤ (6 * (σ * σ) + 14 * σ + 1) * (k * k) := by
    have a : m * m ≤ (σ * k) * (σ * k) := Nat.mul_le_mul h3 h3
    have b : σ * k ≤ σ * (k * k) := Nat.mul_le_mul_left σ h4
    have c : σ ≤ σ * k := Nat.le_mul_of_pos_right σ hk
    nlinarith
  have abv_100 : ∀ A : ℕ, A * (k * k) ≤ (2 * k) ^ (A + 2) := fun A => by
    rw [pow_add, sq]
    exact Nat.mul_le_mul (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) A))
      (Nat.mul_le_mul (by omega) (by omega))
  calc 2 * ((6 * m + 13) ^ m * n) ≤ 2 * ((2 ^ (6 * m + 13)) ^ m * 2 ^ n) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul h1 h2)
    _ = 2 ^ ((6 * m + 13) * m + n + 1) := by
      rw [← pow_mul, ← pow_add]
      exact (pow_succ' _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right two_pos (h5.trans (abv_100 _))

theorem exists_explicit_number_field_bound (red : lattice_basis_coordinate_bound) {σ n : ℕ} (hn : n ≤ σ) (K : Type) {L : Type} [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] (g : GL (Fin n) L) : ∃ c : ℕ,
    2 * c ≤ 2 ^ (2 * finrank ℚ K) ^ (6 * (σ * σ) + 14 * σ + 1 + 2) * finrank ℚ L ∧
    ∃ γ : GL (Fin n) K, ∀ (φ : Fin n → K) (j : Fin n),
    ((∀ i, IsIntegral ℤ (∑ l, algebraMap K L (φ l) * g.val l i)) →
      ∃ t : ℤ, Algebra.trace ℚ K (∑ l, φ l * γ.val l j) = t) ∧
    ∀ B : ℝ, (∀ (ι : L →+* ℂ) i, ‖ι (∑ l, algebraMap K L (φ l) * g.val l i)‖ ≤ B) →
      |(Algebra.trace ℚ K (∑ l, φ l * γ.val l j) : ℝ)| ≤ c * B := by
  have := (RingOfIntegersArithmetic.exists_kernel_vector_or_bounded_multiplier K g).1
  obtain ⟨b, hb⟩ := red _ (RingOfIntegersArithmetic.M K g) _ ((RingOfIntegersArithmetic.Q K g).comp (RingOfIntegersArithmetic.M K g).subtype.toAddMonoidHom) rfl (RingOfIntegersArithmetic.exists_kernel_vector_or_bounded_multiplier K g).2.2
  obtain ⟨γ, h⟩ := RingOfIntegersArithmetic.exists_dual_coordinate_expansion K g b hb
  refine ⟨(6 * finrank ℤ (RingOfIntegersArithmetic.M K g) + 13) ^ finrank ℤ (RingOfIntegersArithmetic.M K g) * (finrank ℚ L * n), ?_, γ,
    fun φ j => ⟨(h φ j).1, fun B k => (h φ j).2.trans ?_⟩⟩
  · have li := ((LinearIndependent.iff_fractionRing ℤ ℚ).1
      (b.linearIndependent.map' (RingOfIntegersArithmetic.M K g).subtype (RingOfIntegersArithmetic.M K g).ker_subtype)).fintype_card_le_finrank
    have hm : finrank ℤ (RingOfIntegersArithmetic.M K g) ≤ n * finrank ℚ K := by
      rw [Fintype.card_fin, finrank_pi_fintype] at li
      simpa using li
    refine le_trans (le_of_eq ?_) (Nat.mul_le_mul_right _ (exists_exponential_counting_parameters hn finrank_pos hm))
    simp only [mul_assoc, mul_comm n]
  · have constantZero_1 : 0 ≤ B := (norm_nonneg _).trans (k (Classical.arbitrary _) j)
    rw [Nat.cast_mul, mul_assoc]
    exact mul_le_mul (le_of_eq (by push_cast; rfl)) (RingOfIntegersArithmetic.up K g φ constantZero_1 k) (norm_nonneg _) (Nat.cast_nonneg _)

theorem valuation_specialization {c P k R : ℕ} (local_pair_relation : 1 ≤ R) (h : 2 * c ≤ 2 ^ (2 * k) ^ P * R) :
    ((2 * c * R * R : ℕ) : ℝ) ≤ norm_sq_mul_pow_le_sum_of_squares P k 1 * (R : ℝ) ^ 4 := by
  have a : 2 * c * R * R ≤ 2 ^ (2 * k) ^ P * R ^ 4 :=
    calc 2 * c * R * R ≤ 2 ^ (2 * k) ^ P * R * R * R := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h)
      _ = 2 ^ (2 * k) ^ P * R ^ 3 := by simp only [mul_assoc, pow_three]
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right local_pair_relation (by norm_num))
  rw [norm_sq_mul_pow_le_sum_of_squares, mul_one]
  exact_mod_cast a

end NumberFieldPlaces_2

open NumberField Module SmoothHypersurfaces_1.NumberFieldPolynomials_5 in
theorem valuation_condition_of_field_extension : primrec_computable_arithmetic_closure → dedekind_domain_arithmetic_condition_2 → polynomial_size_local_condition → lattice_basis_coordinate_bound → dedekind_extension_property → dedekind_arithmetic_condition_35 → galois_matrix_descent_entry_bounds := by
  intro exists_map_of_projective_relations _ rel_index_eq_map_mul_ker red total_degree_aeval_le_sq ta
  have ad := fun f g a b => ((exists_map_of_projective_relations f g).2 a b).1
  have mu := fun f g a b => ((exists_map_of_projective_relations f g).2 a b).2.1
  refine ⟨fun σ => 6 * (σ * σ) + 14 * σ + 1 + 2, ad _ _ (ad _ _ (ad _ _ (mu _ _ (.const 6) (mu _ _ .id .id))
    (mu _ _ (.const 14) .id)) (.const 1)) (.const 2), fun σ n hn K L _ _ _ _ _ exists_independent_descent g b N B exi_122 is_compatible_lie_extension co hO => ?_⟩
  have := Module.Finite.of_restrictScalars_finite ℚ K L
  have := IsGalois.tower_top_of_isGalois ℚ K L
  obtain ⟨c, hc, γ, hγ⟩ := NumberFieldPlaces_2.exists_explicit_number_field_bound red hn K g
  have k := fun z i j => hγ (fun l => Algebra.trace K L (z * (g⁻¹).val i l)) j
  simp only [trdeg_of_surjective_eval_with_relation, trdeg_quotient_ker_of_independent_vars, Algebra.trace_trace] at k
  have has_deriv_at_linear_exp_action : ∀ O : ValuationSubring L, O.valuation (N : L) = 1 → ∀ l j,
      (discr K : L) * algebraMap K L (γ.val l j) ∈ O := fun O o l j => by
    obtain ⟨e, he⟩ := eventually_norm_sub_fderiv_le_second_variable fun m => (rel_index_eq_map_mul_ker.1 L N (g.val l m) is_compatible_lie_extension).1 fun O o => (hO O o l m).1
    have a := is_integral_map_int (algebraMap K L) (total_degree_aeval_le_sq K ((N : K) ^ e * γ.val l j) fun w hw => by
      have q := (hγ (Pi.single l (w * (N : K) ^ e)) j).1 fun m => by
        rw [real_bound_of_theta_relations (algebraMap K L) l _ fun l => g.val l m, map_mul, map_pow, map_natCast, mul_assoc]
        exact (is_integral_map_int _ hw).mul (he m)
      exact q.imp fun t u => (congrArg _ ((mul_assoc _ _ _).symm.trans
        (real_bound_of_theta_relations (RingHom.id K) l _ fun l => γ.val l j).symm)).trans u).1
    rw [map_mul, map_mul, map_pow, map_natCast, map_intCast, mul_left_comm] at a
    exact (rel_index_eq_map_mul_ker.1 L N _ is_compatible_lie_extension).2 ⟨e, a⟩ O o
  obtain ⟨γ', h'⟩ := scalar_of_preserves_annihilator (L := L) γ (s := ((finrank ℚ L * N : ℕ) : K) * ((discr K : K) * b))
    (mul_ne_zero (Nat.cast_ne_zero.2 (mul_pos finrank_pos is_compatible_lie_extension).ne')
      (mul_ne_zero (Int.cast_ne_zero.2 (discr_ne_zero K)) (Nat.cast_ne_zero.2 exi_122.ne')))
  refine ⟨γ', fun i j => ?_⟩
  rw [h', map_mul, map_mul, map_natCast, map_natCast, map_intCast, mul_assoc ((finrank ℚ L * N : ℕ) : L),
    mul_assoc (discr K : L)]
  refine ⟨(total_degree_aeval_le_sq L _ fun z hz => ?_).2 N exists_independent_descent fun O o => ?_,
    fun e => (size (c := c) (B := B) e _ le_rfl (ta L _ _ (fun z A hz => ?_) e)).trans ?_⟩
  · rw [← mul_assoc, ← mul_assoc]
    refine (k _ i j).1 fun m => IsIntegral.sum _ fun s _ => is_integral_map_int (s : L →+* L) ?_
    rw [mul_assoc]
    exact (hz.mul (is_integral_int_cast_1 _)).mul (co s.symm i m).1
  · rw [mul_left_comm, Matrix.mul_apply, Finset.mul_sum]
    refine mul_mem (natCast_mem O b) (sum_mem fun l _ => ?_)
    rw [mul_left_comm]
    exact mul_mem (hO O o i l).2 (has_deriv_at_linear_exp_action O o l j)
  · exact ((k z i j).2 _ fun e m => embedding_norm_bound_of_galois_bounds le_rfl hz (fun s => (co s.symm i m).2) e).trans_eq (by ring)
  · have constantZero_1 : 0 ≤ B := (norm_nonneg _).trans ((co 1 i j).2 e)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (NumberFieldPlaces_2.valuation_specialization finrank_pos hc) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) (abs_nonneg _)) constantZero_1

end SmoothHypersurfaces_1.EffectiveForm_1
