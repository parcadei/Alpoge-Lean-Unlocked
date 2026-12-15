import P.ExistsFiniteLieFiltration_M42526
import P.PowerBasisDifferentBound_M68619
import P.MRingComplexityFiltration_M36148

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.has_prescribed_valuation_exponents
open Polynomial IntermediateField Finset Matrix
open multivariate_polynomial_analytic_hypothesis (Pad_200 pairing_condition_of_abs_det_le Eqv)
open Top (BoundedLieFiltration)
open Top.AbsoluteValueExtension

variable {n p : ℕ} {v : Pad_200 p} {r : ℝ} {x y : ℂ}
theorem mul_mem_analytic_subring (l : r < 1) (h : v.ν (x - 1) ≤ r) (k : v.ν (y - 1) ≤ r) : v.ν (x * y - 1) ≤ r := by
  have := one_add_sum_le_prod v.nonarchimedean_sum_le_one_mul (h.trans_lt l)
  rw [show x * y - 1 = (1 + (x - 1)) * (y - 1) + (x - 1) by ring]
  exact (v.nonarchimedean_sum_le_one_mul _ _).trans (max_le (by rwa [map_mul, this, one_mul]) h)
theorem exists_subordinate_idempotents (h : v.ν (x - 1) ≤ r) : v.ν (1 - 1) ≤ r := by simpa using (v.ν.nonneg _).trans h
theorem inv_mem_rational_points (l : r < 1) (h : v.ν (x - 1) ≤ r) : v.ν (x⁻¹ - 1) ≤ r := by
  have := one_add_sum_le_prod v.nonarchimedean_sum_le_one_mul (h.trans_lt l)
  rw [add_sub_cancel] at this
  rwa [← one_div, div_sub_one (v.ν.ne_zero_iff.1 (this.trans_ne one_ne_zero)), map_div₀, this, div_one, v.ν.map_sub]
theorem valuation_pow_sub_one_le (l : r < 1) (h : v.ν (x - 1) ≤ r) (i : ℕ) : v.ν (x ^ i - 1) ≤ r := by
  induction i with
  | zero => exact pow_zero x ▸ exists_subordinate_idempotents h
  | succ i ih => exact pow_succ x i ▸ mul_mem_analytic_subring l ih h
theorem valuation_zpow_sub_one_le (l : r < 1) (h : v.ν (x - 1) ≤ r) (i : ℤ) : v.ν (x ^ i - 1) ≤ r := by
  obtain ⟨i, rfl | rfl⟩ := i.eq_nat_or_neg
  · exact zpow_natCast x i ▸ valuation_pow_sub_one_le l h i
  · rw [_root_.zpow_neg, zpow_natCast]; exact inv_mem_rational_points l (valuation_pow_sub_one_le l h i)
theorem valuation_prod_sub_one_le (l : r < 1) (tendsto_inv_pow_at_top_zero : 0 ≤ r) {ι : Type} [Fintype ι] {f : ι → ℂ} (h : ∀ i, v.ν (f i - 1) ≤ r) : v.ν (∏ i, f i - 1) ≤ r :=
  prod_induction _ (fun x => v.ν (x - 1) ≤ r) (fun _ _ => mul_mem_analytic_subring l) (by simpa) fun i _ => h i
theorem root_of_unity_eq_one_of_close_1 (v : Pad_200 3) (m : ℕ) : ∀ x : ℂ, 0 < m → x ^ m = 1 → v.ν (x - 1) ≤ v.ν 3 → x = 1 := by
  have l : v.ν 3 < 1 := valuation_aeval_le_height_pow v
  induction m using Nat.strong_induction_on with | _ m ih =>
  intro x m0 e h
  by_cases d : 3 ∣ m; swap
  · exact eq_of_pow_eq_of_valuation_sub_lt_one v d (e.trans (one_pow m).symm) v.ν.map_one (h.trans_lt l)
  obtain ⟨m, rfl⟩ := d
  have := ih m (by omega) (x ^ 3) (by omega) (pow_mul x 3 m ▸ e) (valuation_pow_sub_one_le l h 3)
  by_contra ne
  have k := congrArg v.ν (show (x - 1) * (x - 1) = -(3 * (1 + (x - 1))) from mul_left_cancel₀ (sub_ne_zero.2 ne) (by
    linear_combination this))
  rw [v.ν.map_neg, map_mul, map_mul, one_add_sum_le_prod v.nonarchimedean_sum_le_one_mul (h.trans_lt l), mul_one] at k
  have := v.ν.pos (sub_ne_zero.2 ne)
  nlinarith

variable {δ : transform_compatible n ℚ} {wt : ℂ → ℤ} {k : BoundedLieFiltration} {u : InvariantTensorStabilizer → ℕ → transform_compatible n ℤ} {b : ℂ}
theorem valuation_bound_of_derivation_basis {q : ℕ} (w : Pad_200 q) {t : ℕ} (h : ¬ q ∣ t) : w.ν t = 1 := (weight_le_one_1 w.nonarchimedean_sum_le_one_mul t).eq_of_not_lt ((valuation_nat_eq_prime_zpow w).not.2 h)
theorem unit_evaluation_coordinate_estimate (hr : ∀ b ∈ definable_coordinate_bounds δ, b ∈ k ∧ ‖b‖ = 1 ∧ wt b⁻¹ = -wt b) (h3 : ∀ σ, bou_100 k σ → ConjugatePeriodLattice 3 (u σ 3) 1) {q : ℕ} (w : Pad_200 q) {P : ℚ[X]}
    (polynomial_bound_by_sixth_power : ¬ q ∣ 3) (f : bou_100 k w.σ) (h1 : ∀ b ∈ definable_coordinate_bounds δ, ‖aeval b P‖ = 1) (h2 : ∀ M, 0 < M → M.Coprime q →
      Eqv q M (aeval δ P) (pairing_condition_of_abs_det_le (u w.σ M))) (r : ℕ) (y : Pad_200 r) (ne : r ≠ q) : y.ν q = 1 ∧ ∀ b ∈ definable_coordinate_bounds δ, y.ν (aeval b P) = 1 ∧
        y.ν (aeval b P - 1) ≤ y.ν 3 := by
  have mixed_anticommutator_eq_scaled_delta := valuation_bound_of_derivation_basis y fun l => ne ((Nat.prime_dvd_prime_iff_eq y.hp.1 w.hp.1).1 l)
  obtain ⟨c, B, x⟩ := period_equiv_of_conjugate dvd_rfl (prime_power_sum_eq_sum_components.1 (prime_power_sum_eq_sum_components.2 (h3 _ f)).symm) (h2 3 three_pos (w.hp.1.coprime_iff_not_dvd.2 polynomial_bound_by_sixth_power).symm)
  have l : ∀ b ∈ definable_coordinate_bounds δ, y.ν (aeval b P - 1) ≤ y.ν 3 := fun b m => by
    simpa [mixed_anticommutator_eq_scaled_delta, Rat.smul_def, inv_mul_le_one₀ (y.ν.pos three_ne_zero)] using exists_monic_of_mem_valuation_subrings y (factorial_smul_is_integral (P := (3 : ℚ)⁻¹ • (q : ℚ) ^ c • (P - 1)) m (by
      rw [map_smul, map_smul, map_sub, map_one, ← map_one (Int.castRingHom ℚ).mapMatrix, ← rational_matrix_eq_map_cast, x]
      exact (inv_smul_smul₀ (three_ne_zero' ℚ) (pairing_condition_of_abs_det_le B)).symm ▸ integral_of_integer_matrix B))
  have l1 : ∀ b ∈ definable_coordinate_bounds δ, y.ν (aeval b P) ≤ 1 := fun b m => sub_add_cancel (aeval b P) 1 ▸
    (y.nonarchimedean_sum_le_one_mul _ _).trans (max_le ((l b m).trans (weight_le_one_1 y.nonarchimedean_sum_le_one_mul 3)) y.ν.map_one.le)
  refine ⟨mixed_anticommutator_eq_scaled_delta, fun b m => ⟨(l1 b m).antisymm ((inv_le_one₀ (y.ν.pos (norm_ne_zero_iff.1 ((h1 b m).trans_ne one_ne_zero)))).1 ?_), l b m⟩⟩
  rw [← map_inv₀, Complex.inv_eq_conj (h1 b m)]
  exact (congrArg y.ν (conjugation_eq_of_commute m (hr b m).2.1).2).trans_le (l1 _ (conjugation_eq_of_commute (P := 0) m (hr b m).2.1).1)
theorem valuation_embedding_separation {K : BoundedLieFiltration} {φ : K →ₐ[ℚ] ℂ} (h : ∀ x : K, IsIntegral ℤ x → v.ν x < 1 → v.ν (φ x) < 1) {c : K} {d d' : ℕ} (nb : ¬ p ∣ d * d')
    (hd : IsIntegral ℤ (d * c.1)) (hd' : IsIntegral ℤ (d' * (c.1 - φ c)⁻¹)) (o : ∃ q : ℚ, v.ν (d * c.1 - q) < 1) : c.1 = φ c := by
  obtain ⟨q, l⟩ := o
  have bracket_quadratic_form_le : v.ν q.den = 1 := valuation_bound_of_derivation_basis v fun x => (mul_lt_one_of_nonneg_of_lt_one_right (sub_sub_cancel _ (q : ℂ) ▸ le_valuation_sub_of_perturbations v.nonarchimedean_sum_le_one_mul (exists_monic_of_mem_valuation_subrings v hd)
    l.le) (v.ν.nonneg _) ((valuation_nat_eq_prime_zpow v).2 x)).ne (by
      rw [← map_mul, show (q : ℂ) * q.den = q.num by exact_mod_cast q.mul_den_eq_num]
      exact exists_adjoin_coeffs_of_valuation_cover v.nonarchimedean_sum_le_one_mul v.hp.1 (valuation_aeval_le_height_pow v) fun y => v.hp.1.one_lt.ne' (Nat.eq_one_of_dvd_coprimes q.reduced (Int.natCast_dvd.1 y) x))
  have l' : v.ν (q.den * (d * c) - q.num) < 1 := by
    rwa [show (q.num : ℂ) = q.den * q by exact_mod_cast q.den_mul_eq_num.symm, ← mul_sub, map_mul, bracket_quadratic_form_le, one_mul]
  have := abs_sub_lt v.nonarchimedean_sum_le_one_mul l' (h (q.den * (d * c) - q.num) (((is_integral_int_nat_cast _).mul
    ((isIntegral_algHom_iff K.val.toRingHom.toIntAlgHom Subtype.val_injective).1 hd)).sub isIntegral_algebraMap) l')
  rw [map_sub φ, map_mul φ, map_mul φ, map_natCast, map_natCast, map_intCast, sub_sub_sub_cancel_right, ← mul_sub, ← mul_sub,
    map_mul, map_mul, bracket_quadratic_form_le, valuation_bound_of_derivation_basis v fun x => nb (x.mul_right _), one_mul, one_mul] at this
  refine by_contra fun ne => (mul_lt_one_of_nonneg_of_lt_one_right (exists_monic_of_mem_valuation_subrings v hd') (v.ν.nonneg _) this).ne ?_
  rw [← map_mul, inv_mul_cancel_right₀ (sub_ne_zero.2 ne)]
  exact valuation_bound_of_derivation_basis v fun x => nb (x.mul_left _)
theorem exists_pos_of_local_eval_bounds [FiniteDimensional ℚ k] {A B : ℚ[X]} (m : b ∈ k) (h : ∀ q, q.Prime → ∃ w : Pad_200 q, ∀ σ : InvariantTensorStabilizer,
    w.ν (aeval (σ b) A) ≤ w.ν (aeval (σ b) B)) (h' : ∀ σ : InvariantTensorStabilizer, ‖aeval (σ b) A‖ = 1 ∧ ‖aeval (σ b) B‖ = 1) :
    ∃ t, 0 < t ∧ (aeval b A / aeval b B) ^ t = 1 := by
  have : NumberField k := {}
  have complex_linear_part_basis : ∀ Q : ℚ[X], k.val.toRingHom (aeval ⟨b, m⟩ Q) = aeval b Q := fun Q => (aeval_algHom_apply k.val _ Q).symm
  have e2 := (map_div₀ k.val.toRingHom _ _).trans (congrArg₂ _ (complex_linear_part_basis A) (complex_linear_part_basis B))
  obtain ⟨t, t0, e⟩ := NumberField.Embeddings.pow_eq_one_of_norm_eq_one k ℂ
    ((isIntegral_algHom_iff k.val.toRingHom.toIntAlgHom Subtype.val_injective).1 ((congrArg (IsIntegral ℤ) e2).mpr
      (integral_of_prime_tests (e2 ▸ (Algebra.IsAlgebraic.isAlgebraic _).algHom k.val) fun q hq => (h q hq).imp fun y h σ => by
        rw [map_div₀ σ, polynomial_intertwine_of_linear, polynomial_intertwine_of_linear, map_div₀]; exact div_le_one_of_le₀ (h σ) (y.ν.nonneg _)))) fun φ => by
      obtain ⟨σ, s⟩ := ext k.val.toRingHom φ
      rw [← s, e2, map_div₀, polynomial_intertwine_of_linear, polynomial_intertwine_of_linear, norm_div, (h' σ).1, (h' σ).2, div_one]
  exact ⟨t, t0, by rw [← e2, ← map_pow, e, map_one]⟩
theorem valuation_prime_pow_mul_le {J : ℕ} (h : v.ν y ≤ 1) : v.ν ((p ^ J : ℕ) * y) ≤ v.ν p ^ J := by
  rw [map_mul, Nat.cast_pow, map_pow]; exact mul_le_of_le_one_right (by positivity) h
theorem valuation_specialization {J : ℕ} {V : transform_compatible n ℤ} {X : ℚ[X]} {l : ℂ} {z' : complex_coordinate_condition n ℂ} (R : ReductionCompatible (pairing_condition_of_abs_det_le V * aeval δ X) (1 : transform_compatible n (ZMod (p ^ (J + 1)))))
    (exists_minor_with_bounded_coordinates_1 : v.ν (aeval b X) = 1) (padic_value_prime_zpow : v.ν (l * aeval b X - 1) ≤ v.ν p ^ (J + 1)) (hz : δ.map Rat.cast *ᵥ z' = b • z')
    (map_zeta_ratio_inv_action : ∀ i, v.ν (z' i) ≤ 1) : ∀ i, v.ν ((V.map Int.cast *ᵥ z' - l • z') i) ≤ v.ν p ^ (J + 1) := by
  obtain ⟨e, B, ce, e1, e2⟩ := R
  choose C hC using prime_power_sum_eq_sum_components.1 (e2.trans (show _ = pow_100 _ (e • 1) by rw [map_nsmul, map_one]))
  have le : ∀ (U : transform_compatible n ℤ) i, v.ν ((U.map Int.cast *ᵥ z') i) ≤ 1 := fun U i => le_of_forall_gt fun r l =>
    complex_scalar_tuple_condition.aeval_preserves_congruence (fun _ _ => integer_specialization_nonvanishing v.nonarchimedean_sum_le_one_mul _) (one_pos.trans l) (fun j => (map_zeta_ratio_inv_action j).trans_lt l) i
  have l1 := one_add_sum_le_prod v.nonarchimedean_sum_le_one_mul (padic_value_prime_zpow.trans_lt (pow_lt_one₀ (v.ν.nonneg _) (valuation_aeval_le_height_pow v) J.succ_ne_zero))
  rw [add_sub_cancel, map_mul, exists_minor_with_bounded_coordinates_1, mul_one] at l1
  replace e1 := congrArg (fun A => (Algebra.ofId ℚ ℂ).mapMatrix A *ᵥ z') e1
  simp only [map_nsmul, map_mul, ← aeval_algHom_apply, smul_mulVec, ← mulVec_mulVec] at e1
  rw [← aeval_map_algebraMap ℂ, aeval_mul_vec_of_mul_vec_eq_smul_1 (A := (Algebra.ofId ℚ ℂ).mapMatrix δ) hz, eval_map_algebraMap, mulVec_smul,
    show (Algebra.ofId ℚ ℂ).mapMatrix (pairing_condition_of_abs_det_le B) = (p ^ (J + 1) : ℕ) • (of C).map Int.cast + e • 1 from eq_add_of_sub_eq (Matrix.ext fun x y => by
      simpa [pairing_condition_of_abs_det_le, one_apply, Matrix.natCast_apply, -nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℂ] using congrArg (Int.cast : ℤ → ℂ) (hC x y)),
    show (Algebra.ofId ℚ ℂ).mapMatrix (pairing_condition_of_abs_det_le V) = V.map Int.cast from Matrix.ext fun _ _ => Rat.cast_intCast _,
    add_mulVec, smul_mulVec, smul_mulVec, one_mulVec, ← sub_eq_iff_eq_add, ← smul_sub] at e1
  intro x
  have := (congrArg (fun f => v.ν (f x)) e1).trans_le ((congrArg v.ν (nsmul_eq_mul _ _)).trans_le (valuation_prime_pow_mul_le (le _ x)))
  simp only [Pi.smul_apply, Pi.sub_apply, nsmul_eq_mul, smul_eq_mul, map_mul, one_mul,
    valuation_bound_of_derivation_basis v (v.hp.1.coprime_iff_not_dvd.1 (Nat.Coprime.of_dvd_right (dvd_pow_self p J.succ_ne_zero) ce).symm)] at this ⊢
  rw [← one_mul (v.ν _), ← l1, ← map_mul] at this
  refine (congrArg v.ν ?_).trans_le (le_valuation_sub_of_perturbations v.nonarchimedean_sum_le_one_mul this (((map_mul v.ν _ _).trans_le (mul_le_of_le_one_right (v.ν.nonneg _) (le V x))).trans padic_value_prime_zpow))
  ring

theorem bounded_parameters_congruent {N : ℕ} (is_compatible_lie_extension : 0 < N) [FiniteDimensional ℚ k]
    (hr : ∀ b ∈ definable_coordinate_bounds δ, b ∈ k ∧ ‖b‖ = 1 ∧ wt b⁻¹ = -wt b) (h3 : ∀ σ, bou_100 k σ → ConjugatePeriodLattice 3 (u σ 3) 1)
    (hu : ∀ M, 0 < M → (∀ σ σ', bou_100 k σ → bou_100 k σ' → ConjugatePeriodLattice M (u (σ * σ') M) (u σ M * u σ' M)) ∧
      ∃ E : BoundedLieFiltration, FiniteDimensional ℚ E ∧ ∀ σ, bou_100 k σ → bou_100 E σ → ConjugatePeriodLattice M (u σ M) 1)
    (H : ∀ q (w : Pad_200 q), ¬ q ∣ N → One w k → ∃ P : ℚ[X], (∀ b ∈ definable_coordinate_bounds δ, ‖aeval b P‖ = 1 ∧ w.ν (aeval b P) = w.ν q ^ wt b) ∧
      ∀ M, 0 < M → M.Coprime q → Eqv q M (aeval δ P) (pairing_condition_of_abs_det_le (u w.σ M))) : ∃ N', 0 < N' ∧ ∀ p (v : Pad_200 p), ¬ p ∣ N' → One v k →
    ∃ l : ℂ → ℂ, ∀ τ (J c : ℕ), bou_100 k τ → frobenius_tensor_condition v 1 τ → (∀ ζ : ℂ, ζ ^ p ^ (J + 1) = 1 → τ ζ = ζ ^ c) → ∀ b ∈ definable_coordinate_bounds δ, v.ν (l b) = 1 ∧
      ∀ z, δ.map Rat.cast *ᵥ z = b • z → (∀ i, v.ν (z i) ≤ 1) → ∀ i,
        v.ν (((u τ (p ^ (J + 1))).map Int.cast *ᵥ z - (l b * c ^ wt b) • z) i) ≤ v.ν p ^ (J + 1) := by
  classical
  have := (finite_coordinate_estimates δ).fintype
  have al : ∀ b : definable_coordinate_bounds δ, IsAlgebraic ℚ b.1 := fun b => ⟨_, mem_rootSet.1 b.2⟩
  choose d d0 hd using fun b => exists_derivation_extension_of_separable (al b)
  choose d' d1 hd' using fun b : definable_coordinate_bounds δ × definable_coordinate_bounds δ => exists_derivation_extension_of_separable ((al b.1).sub (al b.2)).inv
  refine ⟨3 * N * ∏ b : definable_coordinate_bounds δ × definable_coordinate_bounds δ, d b.1 * d' b, mul_pos (by omega) (prod_pos fun b _ => mul_pos (d0 _) (d1 _)), fun p v nd o => ?_⟩
  have hp := v.hp.1
  have nb := fun b x => nd ((dvd_trans x (dvd_prod_of_mem (fun b : definable_coordinate_bounds δ × definable_coordinate_bounds δ => d b.1 * d' b) (mem_univ b))).mul_left _)
  obtain ⟨P, hP, hP'⟩ := H p v (fun x => nd ((x.mul_left 3).mul_right _)) o
  have p0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  refine ⟨fun b => aeval b P / p ^ wt b, fun τ J c coordinate_bound_of_growth projective_realization_bound hc b m => ⟨by
    rw [map_div₀, (hP b m).2, map_zpow₀, div_self (zpow_ne_zero _ (v.ν.pos p0).ne')], fun z' hz map_zeta_ratio_inv_action => ?_⟩⟩
  have M0 := pow_pos hp.pos (J + 1)
  have r1 : v.ν p ^ (J + 1) < 1 := pow_lt_one₀ (v.ν.nonneg _) (valuation_aeval_le_height_pow v) J.succ_ne_zero
  obtain ⟨mu, E, _, hE⟩ := hu _ M0
  have z := Complex.isPrimitiveRoot_exp _ M0.ne'
  generalize Complex.exp _ = ζ at z
  have := adjoin.finiteDimensional ((z.isIntegral M0).tower_top (A := ℚ))
  have h_le_963 := le_sup_right (a := k ⊔ E) (mem_adjoin_simple_self ℚ ζ)
  obtain ⟨K, _, a, s, j, i, kK, ia, ht, cl, pl, pp⟩ := exists_finite_lie_filtration k (k ⊔ E ⊔ ℚ⟮ζ⟯) 1 (3 * N) (J + 1) v τ (le_sup_left.trans le_sup_left) coordinate_bound_of_growth projective_realization_bound
    (by omega) (hp.coprime_iff_not_dvd.2 fun x => nd (x.mul_right _)).symm
  choose w signed_perm hw un using fun q : s => (pl q q.2).2
  have quadratic_forms_eq_sum_embeddings := fun q : s => (pl q q.2).1
  choose ψ h1 h2 using fun q : s => H q (w q) (fun x => quadratic_forms_eq_sum_embeddings q ((x.mul_left _).mul_right _)) (signed_perm q)
  rw [← prod_coe_sort s, pow_one] at ht
  rw [← sum_coe_sort s] at cl
  have a0 := fun φ => prod_ne_zero_iff.1 (ht.trans_ne (Nat.cast_ne_zero.2 (mul_pos hp.pos (prod_pos fun q _ =>
    pow_pos (w q).hp.1.pos _)).ne')) φ (mem_univ _)
  obtain ⟨ω, hω, hA⟩ := sum_sq_norm_inner_matrix_mul_vec_eq exists_polynomial_on_weight_spaces (fun b m => kK (hr b m).1) wt
  obtain ⟨A, hA⟩ := hA a
  have ite_102 : ∀ φ : K →ₐ[ℚ] ℂ, IsIntegral ℤ ((φ a - 1) / 3) := fun φ => by
    have := (map_isIntegral_int φ ia).mul (is_integral_int_nat_cast N)
    rwa [map_div₀, map_sub, map_one, map_natCast, Nat.cast_mul, ← div_div, div_mul_cancel₀ _ (Nat.cast_ne_zero.2 is_compatible_lie_extension.ne')] at this
  have exists_uniform_valuation_bound_of_is_algebraic : ∀ φ, (∀ b ∈ definable_coordinate_bounds δ, ω φ b = b) ∨ v.ν (φ a - 1) ≤ v.ν p ^ (J + 1) := fun φ => (pp φ).imp_left fun h b m => by
    have m' := factorization_residue_coordinates (ω φ) m
    have e : φ ⟨_, kK (hr _ m').1⟩ = b := (ω φ).injective (hω φ _)
    generalize ω φ b = c at m' e
    exact (valuation_embedding_separation h (nb (⟨c, m'⟩, ⟨b, m⟩)) (hd ⟨c, m'⟩) (e.symm ▸ hd' (⟨c, m'⟩, ⟨b, m⟩))
      (o.2 _ (mul_mem (k.natCast_mem _) (hr c m').1) 1 one_pos)).trans e
  have vA : ∀ {q} (y : Pad_200 q), (∀ φ, (∀ b ∈ definable_coordinate_bounds δ, ω φ b = b) ∨ y.ν (φ a) = 1) → ∀ b ∈ definable_coordinate_bounds δ,
      y.ν (aeval b A) = y.ν (p * ∏ q : s, q.1 ^ j q : ℕ) ^ wt b := fun y h b m => by
    rw [hA b m, ← ht, map_prod, map_prod, ← prod_zpow]
    exact prod_congr rfl fun φ _ => (map_zpow₀ _ _ _).trans ((h φ).elim (fun x => by rw [x b m]) fun x => by
      rw [x, _root_.one_zpow, _root_.one_zpow])
  have h_le_5781 := unit_evaluation_coordinate_estimate hr h3 v (fun x => nd ((x.mul_right _).mul_right _)) o.exists_base_coordinates_of_galois_stable_line (fun b m => (hP b m).1) hP'
  have paired_splitting_comparison := fun q : s => unit_evaluation_coordinate_estimate hr h3 (w q) (fun x => quadratic_forms_eq_sum_embeddings q ((x.mul_right _).mul_right _)) (signed_perm q).exists_base_coordinates_of_galois_stable_line (fun b m => (h1 q b m).1) (h2 q)
  have qp : ∀ q : s, q.1 ≠ p := fun q x => quadratic_forms_eq_sum_embeddings q (x.dvd.mul_left _)
  have x1 : ∀ b ∈ definable_coordinate_bounds δ, ‖aeval b (P * ∏ q, ψ q ^ j q)‖ = 1 := fun b m => by simp [map_prod, fun q => (h1 q b m).1, (hP b m).1]
  have ex : aeval b A / aeval b (P * ∏ q, ψ q ^ j q) = 1 := by
    obtain ⟨y, -⟩ := definable_formula_comp_1 Nat.prime_three
    obtain ⟨t, t0, e⟩ := exists_pos_of_local_eval_bounds (A := A) (B := P * ∏ q, ψ q ^ j q) (hr b m).1 (fun q hq => by
          suffices ∃ y : Pad_200 q, (∀ φ, (∀ b ∈ definable_coordinate_bounds δ, ω φ b = b) ∨ y.ν (φ a) = 1) ∧ ∀ b ∈ definable_coordinate_bounds δ, y.ν (aeval b P) = y.ν p ^ wt b ∧
              ∀ q : s, y.ν (aeval b (ψ q)) = y.ν q ^ wt b from this.imp fun y h σ => by
            refine ((vA y h.1 _ (factorization_residue_coordinates σ m)).trans ?_).le
            simp only [Nat.cast_mul, Nat.cast_prod, Nat.cast_pow, map_mul, map_prod, map_pow, h.2 _ (factorization_residue_coordinates σ m), mul_zpow, ← prod_zpow]
            simp only [← zpow_natCast, ← _root_.zpow_mul, mul_comm]
          have t1 : ∀ (y : Pad_200 q) b, b ∈ definable_coordinate_bounds δ → q ≠ p → y.ν (aeval b P) = y.ν p ^ wt b := fun y b m ne => by
            rw [(h_le_5781 q y ne).1, ((h_le_5781 q y ne).2 b m).1, _root_.one_zpow]
          have t2 : ∀ (y : Pad_200 q) b, b ∈ definable_coordinate_bounds δ → ∀ r : s, q ≠ r → y.ν (aeval b (ψ r)) = y.ν r ^ wt b := fun y b m r ne => by
            rw [(paired_splitting_comparison r q y ne).1, ((paired_splitting_comparison r q y ne).2 b m).1, _root_.one_zpow]
          by_cases hs : q ∈ s
          · obtain ⟨q, rfl⟩ : ∃ r : s, r.1 = q := ⟨⟨q, hs⟩, rfl⟩
            exact ⟨w q, fun φ => (eq_or_ne φ K.val).imp (fun (x : φ = K.val) b m => x ▸ hω K.val ⟨b, kK (hr b m).1⟩) (un q φ), fun b m =>
              ⟨t1 _ b m (qp q), fun r => (eq_or_ne q r).elim (fun x => x ▸ (h1 q b m).2) fun x => t2 _ b m r (Subtype.coe_ne_coe.2 x)⟩⟩
          rcases eq_or_ne q p with rfl | ne
          · exact ⟨v, fun φ => (exists_uniform_valuation_bound_of_is_algebraic φ).imp_right fun x => add_sub_cancel 1 (φ a) ▸ one_add_sum_le_prod v.nonarchimedean_sum_le_one_mul (x.trans_lt r1), fun b m =>
              ⟨(hP b m).2, fun r => t2 _ b m r (qp r).symm⟩⟩
          obtain ⟨y, -⟩ := definable_formula_comp_1 hq
          have le : ∀ φ : K →ₐ[ℚ] ℂ, y.ν (φ a) ≤ 1 := fun φ => by
            simpa using exists_monic_of_mem_valuation_subrings y (((ite_102 φ).mul (is_integral_int_nat_cast 3)).add isIntegral_one)
          refine ⟨y, fun φ => .inr ((le φ).antisymm ?_), fun b m => ⟨t1 _ b m ne, fun r => t2 _ b m r fun x => hs (x ▸ r.2)⟩⟩
          have := congrArg y.ν ht
          simp only [Nat.cast_mul, Nat.cast_prod, Nat.cast_pow, map_mul, map_prod, map_pow, (h_le_5781 q y ne).1,
            fun r : s => (paired_splitting_comparison r q y fun x => hs (x ▸ r.2)).1, one_pow, prod_const_one, mul_one] at this
          rw [← this, ← mul_prod_erase _ _ (mem_univ φ)]
          exact mul_le_of_le_one_right (y.ν.nonneg _) (prod_induction _ (fun x => 0 ≤ x ∧ x ≤ 1) (fun _ _ a b =>
            ⟨mul_nonneg a.1 b.1, mul_le_one₀ a.2 b.1 b.2⟩) ⟨zero_le_one, le_rfl⟩ fun φ _ => ⟨y.ν.nonneg _, le φ⟩).2) fun σ => by
        have m := factorization_residue_coordinates σ m
        obtain ⟨m', c⟩ := conjugation_eq_of_commute (P := A) m (hr _ m).2.1
        have : aeval (σ b) A * aeval (σ b)⁻¹ A = 1 := by
          rw [hA _ m, hA _ m', ← prod_mul_distrib]
          exact prod_eq_one fun φ _ => by rw [map_inv₀, (hr _ (factorization_residue_coordinates (ω φ) m)).2.2, ← zpow_add₀ (a0 φ), add_neg_cancel, zpow_zero]
        replace this := congrArg norm this
        rw [← c, norm_mul, norm_star, norm_one, mul_self_eq_one_iff] at this
        exact ⟨this.resolve_right (neg_one_lt_zero.trans_le (norm_nonneg _)).ne', x1 _ m⟩
    have l : y.ν 3 < 1 := valuation_aeval_le_height_pow y
    refine root_of_unity_eq_one_of_close_1 y t _ t0 e ?_
    rw [div_eq_mul_inv, hA b m, map_mul, map_prod]
    exact mul_mem_analytic_subring l (valuation_prod_sub_one_le l (y.ν.nonneg _) fun φ => valuation_zpow_sub_one_le l ((div_le_one₀ (y.ν.pos three_ne_zero)).1
      (map_div₀ y.ν _ _ ▸ exists_monic_of_mem_valuation_subrings y (ite_102 φ))) _) (inv_mem_rational_points l (mul_mem_analytic_subring l ((h_le_5781 3 y fun x => nd ((x.symm.dvd.mul_right _).mul_right _)).2 b m).2
        (valuation_prod_sub_one_le l (y.ν.nonneg _) fun q => map_pow (aeval b) (ψ q) _ ▸ valuation_pow_sub_one_le l
          ((paired_splitting_comparison q 3 y fun x => quadratic_forms_eq_sum_embeddings q ((x.symm.dvd.mul_right _).mul_right _)).2 b m).2 _)))
  have cartier_operator_of_perfect_field : ∀ q : s, (p ^ (J + 1)).Coprime q := fun q => ((Nat.coprime_primes hp (w q).hp.1).2 (qp q).symm).pow_left _
  have dyadic_quadratic_valuation_bound := fun a b => (z.isOfFinOrder M0.ne').pow_eq_pow_iff_modEq (n := a) (m := b)
  rw [← z.eq_orderOf] at dyadic_quadratic_valuation_bound
  obtain ⟨g, hg⟩ := ((Nat.ModEq.mul_left c (Nat.ModEq.prod (s := univ) fun (q : s) _ => Nat.ModEq.pow (j q) ((dyadic_quadratic_valuation_bound _ _).1
    ((frobenius_eq_pow_of_root_of_unity (w q) ((w q).hp.1.coprime_iff_not_dvd.1 (cartier_operator_of_perfect_field q).symm) z.pow_eq_one ((w q).fr ζ).2).symm.trans
      ((hw q _ h_le_963).trans (automorphism_pow_apply_of_power (hc _ z.pow_eq_one) _)))))).trans ((dyadic_quadratic_valuation_bound _ 1).1 (by
        simp only [← pow_mul, prod_pow_eq_pow_sum, ← pow_succ']
        rw [← automorphism_pow_apply_of_power (hc _ z.pow_eq_one), pow_one, add_comm]; exact cl _ h_le_963))).symm.dvd
  replace hg := (congrArg (fun x : ℤ => v.ν x) hg).trans_le ((congrArg v.ν (by push_cast; rfl)).trans_le (valuation_prime_pow_mul_le (integer_specialization_nonvanishing v.nonarchimedean_sum_le_one_mul g)))
  have exists_minor_with_bounded_coordinates_1 : v.ν (aeval b (∏ q, ψ q ^ j q)) = 1 := by simp [map_prod, fun q => ((paired_splitting_comparison q p v (qp q).symm).2 b m).1]
  have padic_value_prime_zpow : v.ν (aeval b P / p ^ wt b * c ^ wt b * aeval b (∏ q, ψ q ^ j q) - 1) ≤ v.ν p ^ (J + 1) := by
    refine (congrArg (fun x => v.ν (x - 1)) ?_).trans_le (mul_mem_analytic_subring r1 (valuation_zpow_sub_one_le (x := (c * ∏ q : s, q.1 ^ j q : ℕ)) r1
      (by simpa only [Int.cast_sub, Int.cast_natCast, Nat.cast_one, Int.cast_one] using hg) (wt b))
      (valuation_prod_sub_one_le (f := fun φ => φ a ^ (wt (ω φ b) - wt b)) r1 (by positivity) fun φ => (exists_uniform_valuation_bound_of_is_algebraic φ).elim
        (fun x => by rw [x b m, sub_self, zpow_zero, sub_self, map_zero]; positivity) fun x => valuation_zpow_sub_one_le r1 x _))
    have t0 := prod_ne_zero_iff.2 fun φ (_ : φ ∈ univ) => a0 φ
    simp only [zpow_sub₀ (a0 _), prod_div_distrib, prod_zpow, ← hA b m, eq_of_div_eq_one ex]
    rw [ht, Nat.cast_mul] at t0 ⊢
    have := zpow_ne_zero (wt b) (right_ne_zero_of_mul t0)
    rw [Nat.cast_mul, mul_zpow, mul_zpow, map_mul]
    field_simp
  let χ : projection_sum_smul_eq_self k →* transform_compatible n (ZMod (p ^ (J + 1))) := ⟨⟨fun σ => pow_100 _ (u σ _), (prime_power_sum_eq_sum_components.2 (hE 1 (fun _ _ => rfl) fun _ _ => rfl)).trans (map_one _)⟩,
    fun σ σ' => (prime_power_sum_eq_sum_components.2 (mu _ _ σ.2 σ'.2)).trans (map_mul _ _ _)⟩
  have h_cont_100 : ∀ σ : projection_sum_smul_eq_self k, bou_100 (k ⊔ E ⊔ ℚ⟮ζ⟯) σ → χ σ = 1 := fun σ h =>
    (prime_power_sum_eq_sum_components.2 (hE _ σ.2 fun b m => h b (le_sup_left (a := k ⊔ E) (le_sup_right (a := k) m)))).trans (map_one _)
  let T : projection_sum_smul_eq_self k := ⟨τ, coordinate_bound_of_growth⟩
  have h_loc_18116 : ∀ S : Finset s, ReductionCompatible (aeval δ (∏ q ∈ S, ψ q ^ j q)) (χ T ^ ∑ q ∈ S, i q * j q) := fun S => by
    induction S using Finset.induction_on with
    | empty => simpa using ReductionCompatible.tendsto_of_flat_valuation_transfer
    | insert q S h ih =>
      obtain ⟨c, B, x⟩ := h2 q _ M0 (cartier_operator_of_perfect_field q)
      rw [prod_insert h, sum_insert h, pow_add (χ T), pow_mul, map_mul, map_pow, ← map_pow χ, ← mul_one (χ _),
        ← h_cont_100 ((T ^ i q)⁻¹ * ⟨_, (signed_perm q).exists_base_coordinates_of_galois_stable_line⟩) fun b m => (τ ^ i q).symm_apply_eq.2 (hw q b m), ← map_mul χ, mul_inv_cancel_left]
      exact ((ReductionCompatible.reindex_bounded_family ((cartier_operator_of_perfect_field q).symm.pow_left c) (Nat.cast_pow (α := ℚ) q c ▸ x)).pow _).mul ih
  exact valuation_specialization ((show χ T * χ T ^ ∑ q : s, i q * j q = 1 by rw [← pow_succ', add_comm (∑ q, _), ← map_pow, h_cont_100 _ cl]) ▸
    (ReductionCompatible.int (u τ (p ^ (J + 1)))).mul (h_loc_18116 univ)) exists_minor_with_bounded_coordinates_1 padic_value_prime_zpow hz map_zeta_ratio_inv_action

end finite_scale_index.has_prescribed_valuation_exponents
