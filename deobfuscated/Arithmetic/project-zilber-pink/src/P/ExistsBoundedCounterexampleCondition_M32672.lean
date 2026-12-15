import P.PolynomialAtlasHypotheses_M88494
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.is_adjoint_weight_basis.AlgebraicSpectra
open Matrix Finset Polynomial

variable {n n' n'' : Type} {T T' : ℕ}
def R (M : Matrix n n' ℚ) : Matrix n n' ℝ := M.map Rat.cast
def auxiliary_matrix_minor (N : ℕ) (A : Matrix n n' ℚ) : Prop := ∃ q, 0 < q ∧ q ≤ N ∧ ∀ i j, (A i j).den ∣ q
section
variable {A B : Matrix n n' ℚ}
theorem fst_eq_of_pair_image_eq (h : R A = R B) : A = B := Matrix.map_injective Rat.cast_injective h
@[simp] theorem lift_add_1 : R (A + B) = R A + R B := Matrix.ext fun _ _ => Rat.cast_add _ _
@[simp] theorem lift_sub : R (A - B) = R A - R B := Matrix.ext fun _ _ => Rat.cast_sub _ _
@[simp] theorem realize_neg_1 : R (-A) = -R A := Matrix.ext fun _ _ => Rat.cast_neg _
@[simp] theorem eq_zero_iff_of_rel : R (0 : Matrix n n' ℚ) = 0 := Matrix.ext fun _ _ => Rat.cast_zero
@[simp] theorem lift_transpose : R Aᵀ = (R A)ᵀ := rfl
@[simp] theorem realize_rat_smul (s : ℚ) : R (s • A) = (s : ℝ) • R A := Matrix.ext fun _ _ => Rat.cast_mul _ _
@[simp] theorem relation_mul [Fintype n'] {B : Matrix n' n'' ℚ} : R (A * B) = R A * R B := Matrix.map_mul (f := Rat.castHom ℝ)
theorem singleton_minor_iff_exists_multiplier : auxiliary_matrix_minor T A ↔ ∃ q : ℕ, 0 < q ∧ q ≤ T ∧ ∀ i j, q * A i j ∈ (⊥ : Subring ℚ) :=
  exists_congr fun q => and_congr_right fun q0 => and_congr_right fun _ => forall₂_congr fun i j => by
    rw [Subring.mem_bot]
    refine ⟨fun ⟨k, e⟩ => ⟨(A i j).num * k, by rw [e]; push_cast; rw [← Rat.den_mul_eq_num]; ring⟩, fun ⟨z, e⟩ => ?_⟩
    rw [show A i j = Rat.divInt z q by rw [Rat.divInt_eq_div, e]; field_simp; rfl]
    exact Int.natCast_dvd_natCast.1 (Rat.den_dvd z q)
theorem unit_denominator_iff_integral_entries : auxiliary_matrix_minor 1 A ↔ ∀ i j, A i j ∈ (⊥ : Subring ℚ) :=
  singleton_minor_iff_exists_multiplier.trans ⟨fun ⟨q, a, b, h⟩ => by simpa [le_antisymm b a] using h, fun h => ⟨1, one_pos, le_rfl, by simpa using h⟩⟩
theorem auxiliary_matrix_minor.int (h : auxiliary_matrix_minor 1 A) : ∃ Z : Matrix n n' ℤ, Z.map (algebraMap ℤ ℚ) = A := by
  choose z hz using fun i j => Subring.mem_bot.1 (unit_denominator_iff_integral_entries.1 h i j)
  exact ⟨of z, Matrix.ext hz⟩
theorem auxiliary_minor_int_cast (Z : Matrix n n' ℤ) : auxiliary_matrix_minor 1 (Z.map (algebraMap ℤ ℚ)) := unit_denominator_iff_integral_entries.2 fun _ _ => intCast_mem _ _
theorem auxiliary_matrix_minor.mono (h : auxiliary_matrix_minor T A) (l : T ≤ T') : auxiliary_matrix_minor T' A := h.imp fun _ k => ⟨k.1, k.2.1.trans l, k.2.2⟩
theorem auxiliary_matrix_minor.sum_vanishes_iff_on_uniqueness_sets (h : auxiliary_matrix_minor T A) : auxiliary_matrix_minor T Aᵀ := h.imp fun _ k => ⟨k.1, k.2.1, fun i j => k.2.2 j i⟩
theorem auxiliary_matrix_minor.exi_106 (h : auxiliary_matrix_minor T A) : auxiliary_matrix_minor T (-A) := h
theorem auxiliary_matrix_minor.scalar_of_preserves_annihilator (h : auxiliary_matrix_minor T A) : ∃ q : ℕ, 0 < q ∧ q ≤ T ∧ auxiliary_matrix_minor 1 ((q : ℚ) • A) := (singleton_minor_iff_exists_multiplier.1 h).imp fun _ k => ⟨k.1, k.2.1, unit_denominator_iff_integral_entries.2 k.2.2⟩
theorem auxiliary_matrix_minor.add (h : auxiliary_matrix_minor T A) (k : auxiliary_matrix_minor T' B) : auxiliary_matrix_minor (T * T') (A + B) := by
  obtain ⟨q, a, b, h⟩ := h
  obtain ⟨q', a', b', k⟩ := k
  exact ⟨q * q', mul_pos a a', Nat.mul_le_mul b b', fun i j => (Rat.add_den_dvd _ _).trans (mul_dvd_mul (h i j) (k i j))⟩
theorem auxiliary_matrix_minor.mul [Fintype n'] {B : Matrix n' n'' ℚ} (h : auxiliary_matrix_minor T A) (k : auxiliary_matrix_minor T' B) : auxiliary_matrix_minor (T * T') (A * B) := by
  obtain ⟨q, a, b, h⟩ := singleton_minor_iff_exists_multiplier.1 h
  obtain ⟨q', a', b', k⟩ := singleton_minor_iff_exists_multiplier.1 k
  refine singleton_minor_iff_exists_multiplier.2 ⟨q * q', mul_pos a a', Nat.mul_le_mul b b', fun i j => ?_⟩
  rw [mul_apply, Finset.mul_sum, Nat.cast_mul]
  exact sum_mem fun l _ => mul_mul_mul_comm (q : ℚ) _ _ _ ▸ mul_mem (h i l) (k l j)
theorem minor_of_normalized_quotient {r : ℤ} (tendsto_inv_pow_at_top_zero : r ≠ 0) (l : |r| ≤ T) (h : auxiliary_matrix_minor 1 ((r : ℚ) • A)) : auxiliary_matrix_minor T A :=
  singleton_minor_iff_exists_multiplier.2 ⟨r.natAbs, Int.natAbs_pos.2 tendsto_inv_pow_at_top_zero, by rw [Int.abs_eq_natAbs] at l; exact_mod_cast l, fun i j => by
    rw [Nat.cast_natAbs, Int.cast_abs]
    rcases abs_choice (r : ℚ) with e | e <;> rw [e]
    exacts [unit_denominator_iff_integral_entries.1 h i j, by rw [neg_mul]; exact neg_mem (unit_denominator_iff_integral_entries.1 h i j)]⟩
end
variable [Fintype n] [DecidableEq n] {a π ψ H : Matrix n n ℚ} {Q j : Matrix n n ℝ}
omit [Fintype n] in
@[simp] theorem matrix_value_one : R (1 : Matrix n n ℚ) = 1 := Matrix.map_one _ Rat.cast_zero Rat.cast_one
@[simp] theorem valuation_relation_pow_1 (k : ℕ) : R (a ^ k) = R a ^ k := map_pow (Rat.castHom ℝ).mapMatrix a k
omit [DecidableEq n] in
theorem trace_transport : (R a).trace = a.trace := by simp [R, trace]
theorem map_rational_polynomial_aeval (p : ℚ[X]) : R (aeval a p) = aeval (R a) (p.map (algebraMap ℚ ℝ)) :=
  (aeval_algHom_apply (Algebra.ofId ℚ ℝ).mapMatrix a p).symm.trans (aeval_map_algebraMap ℝ _ p).symm
omit [DecidableEq n] in
theorem matrix_pair_compatibility_1.R {M M' : Matrix n n ℚ} (h : matrix_pair_compatibility_1 ψ M M') : matrix_pair_compatibility_1 (R ψ) (R M) (R M') := by simpa [matrix_pair_compatibility_1] using congrArg AlgebraicSpectra.R h
omit [Fintype n] in
theorem identity_auxiliary_minor : auxiliary_matrix_minor 1 (1 : Matrix n n ℚ) := unit_denominator_iff_integral_entries.2 fun i j => by rw [one_apply]; split_ifs; exacts [one_mem _, zero_mem _]
theorem auxiliary_matrix_minor.pow (h : auxiliary_matrix_minor 1 a) (k : ℕ) : auxiliary_matrix_minor 1 (a ^ k) := by
  induction k with
  | zero => exact identity_auxiliary_minor
  | succ k ih => rw [pow_succ]; exact ih.mul h
theorem auxiliary_matrix_minor.exi_104 {Γ Γ' : Matrix n n ℚ} (h : auxiliary_matrix_minor T Γ) (e : Γ * Γ' = 1) (b : ∀ i j, |Γ i j| ≤ T) (f : (Fintype.card n).factorial ≤ T) :
    auxiliary_matrix_minor (T ^ (2 * Fintype.card n + 2)) Γ' ∧ ∀ i j, |Γ' i j| ≤ (T ^ (2 * Fintype.card n + 2) : ℕ) := by
  obtain ⟨q, q0, augmented_variable, h⟩ := h.scalar_of_preserves_annihilator
  obtain ⟨Z, int_109⟩ := h.int
  have T1 : (1 : ℤ) ≤ T := by exact_mod_cast q0.trans_le augmented_variable
  have z : ∀ i j, |Z i j| ≤ T ^ 2 := fun i j => by
    have : |(Z i j : ℚ)| ≤ T * T := by
      rw [show (Z i j : ℚ) = q * Γ i j from congrFun₂ int_109 i j, abs_mul, Nat.abs_cast]; gcongr; exact b i j
    rw [sq]; exact_mod_cast this
  have dl : ∀ W : Matrix n n ℤ, (∀ i j, |W i j| ≤ T ^ 2) → |W.det| ≤ T ^ (2 * Fintype.card n + 1) := fun W w =>
    (det_le (abv := AbsoluteValue.abs) w).trans (by rw [nsmul_eq_mul, pow_succ' _ (2 * _), pow_mul]; gcongr)
  have k : (Z.det : ℚ) • Γ' = (q : ℚ) • Z.adjugate.map (algebraMap ℤ ℚ) := by
    have := congrArg (fun W => W.map (algebraMap ℤ ℚ) * Γ') Z.adjugate_mul
    simp only [Matrix.map_mul, int_109, mul_smul_comm, smul_mul_assoc, mul_assoc, e, mul_one] at this
    rw [this, show (Z.det • (1 : Matrix n n ℤ)).map (algebraMap ℤ ℚ) = (Z.det : ℚ) • 1 from Matrix.ext fun i j => by
      rw [map_apply, Matrix.smul_apply, Matrix.smul_apply, one_apply, one_apply]; split_ifs <;> simp, smul_mul_assoc, one_mul]
  have d0 : Z.det ≠ 0 := fun d => (isUnit_det_of_right_inverse e).ne_zero (by
    have := (algebraMap ℤ ℚ).map_det Z
    rw [d, map_zero, RingHom.mapMatrix_apply, int_109, det_smul] at this
    exact (mul_eq_zero.1 this.symm).resolve_left (by positivity))
  refine ⟨minor_of_normalized_quotient d0 ((dl Z z).trans (by push_cast; exact pow_le_pow_right₀ T1 (by omega))) (k ▸ unit_denominator_iff_integral_entries.2 fun i j =>
    mul_mem (natCast_mem _ q) (intCast_mem _ _)), fun i j => ?_⟩
  have a1 : |(Z.adjugate i j : ℚ)| ≤ T ^ (2 * Fintype.card n + 1) := by
    rw [adjugate_apply]
    exact_mod_cast dl _ fun r s => by
      rw [updateRow_apply, Pi.single_apply]
      split_ifs
      exacts [one_le_pow₀ T1, by positivity, z r s]
  have a2 : (1 : ℚ) ≤ |(Z.det : ℚ)| := by exact_mod_cast Int.one_le_abs d0
  refine (le_mul_of_one_le_left (abs_nonneg _) a2).trans ?_
  rw [← abs_mul, show (Z.det : ℚ) * Γ' i j = q * Z.adjugate i j from congrFun₂ k i j, abs_mul, Nat.abs_cast, Nat.cast_pow, pow_succ' _ (_ + 1)]
  gcongr
theorem exi_111 (h : π * π = π) : π.trace = π.rank :=
  (trace_toLin'_eq π).symm.trans (LinearMap.IsIdempotentElem.isProj_range _ ((toLin'_mul π π).symm.trans (congrArg _ h))).trace

theorem finite_evaluation_comparison (h : π.rank = 0) : π = 0 := matrix_eq_zero_of_mul_vec_eq_zero fun x => (Submodule.finrank_eq_zero.1 h).le ⟨x, rfl⟩

abbrev coefficient_bound_of_algebraic_independence (a : Matrix n n ℚ) : ℕ := (minpoly ℚ a).natDegree
def vector_column_matrix (a : Matrix n n ℚ) (v : n → ℚ) : Matrix n (Fin (coefficient_bound_of_algebraic_independence a)) ℚ := of fun i k => (a ^ k.1 *ᵥ v) i
theorem vector_column_mul_coeff_eq_aeval_mul_vec (v : n → ℚ) {p : ℚ[X]} (h : p.natDegree < coefficient_bound_of_algebraic_independence a) : vector_column_matrix a v *ᵥ (fun k => p.coeff k) = aeval a p *ᵥ v := by
  rw [aeval_eq_sum_range' h, sum_range, sum_mulVec]
  ext i
  simp only [Finset.sum_apply, smul_mulVec, Pi.smul_apply, smul_eq_mul]
  exact sum_congr (s₁ := univ) rfl fun (k : Fin (coefficient_bound_of_algebraic_independence a)) _ => mul_comm ((a ^ k.1 *ᵥ v) i) (p.coeff k)
variable (ir : Irreducible (minpoly ℚ a))
include ir
theorem comp (h : auxiliary_matrix_minor 1 a) : ∃ C : Matrix (Fin (coefficient_bound_of_algebraic_independence a)) (Fin (coefficient_bound_of_algebraic_independence a)) ℚ, auxiliary_matrix_minor 1 C ∧ ∀ v, a * vector_column_matrix a v = vector_column_matrix a v * C := by
  obtain ⟨Z, rfl⟩ := h.int
  have m := minpoly.monic (Matrix.isIntegral (Z.map (algebraMap ℤ ℚ)))
  obtain ⟨g, e⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd ℚ Z.charpoly_monic ((minpoly_dvd_charpoly _).trans (charpoly_map Z _).dvd)
  rw [m.leadingCoeff, map_one, mul_one] at e
  refine ⟨of fun k l => (X ^ (l.1 + 1) %ₘ minpoly ℚ (Z.map (algebraMap ℤ ℚ))).coeff k, unit_denominator_iff_integral_entries.2 fun k l => ?_, fun v => Matrix.ext fun i l => ?_⟩
  · have := map_modByMonic (p := X ^ (l.1 + 1)) (algebraMap ℤ ℚ) (monic_of_injective Int.cast_injective (e ▸ m))
    rw [e, Polynomial.map_pow, map_X] at this
    rw [of_apply, ← this, coeff_map]
    exact intCast_mem _ _
  · refine .trans ?_ (congrFun (vector_column_mul_coeff_eq_aeval_mul_vec v (natDegree_modByMonic_lt _ m ir.ne_one)) i).symm
    rw [minpoly.aeval_modByMonic_minpoly, map_pow, aeval_X, pow_succ', ← mulVec_mulVec]; rfl
theorem monotone_scale_operator_estimate (i : π * π = π) (c : a * π = π * a) {v : n → ℚ} (v0 : v ≠ 0) (e : π *ᵥ v = v) :
    ∃ Y : Matrix (Fin (coefficient_bound_of_algebraic_independence a)) n ℚ, Y * vector_column_matrix a v = 1 ∧ coefficient_bound_of_algebraic_independence a ≤ π.rank ∧ (π.rank ≤ coefficient_bound_of_algebraic_independence a → vector_column_matrix a v * Y = π) := by
  obtain ⟨g, hg⟩ := (toLin' (vector_column_matrix a v)).exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 fun x z => by_contra fun x0 => by
    have l := ofFn_natDegree_lt ir.natDegree_pos x
    obtain ⟨r, s, b⟩ := ir.coprime_iff_not_dvd.2 (not_dvd_of_natDegree_lt (mt (fun k => injective_ofFn _ (k.trans (map_zero _).symm)) x0) l)
    have k := vector_column_mul_coeff_eq_aeval_mul_vec v l
    rw [show (fun k : Fin _ => _) = x from funext fun k => ofFn_coeff_eq_val_of_lt x k.2, show _ *ᵥ x = 0 from z] at k
    refine v0 ?_
    rw [← one_mulVec v, ← map_one (aeval (R := ℚ) a), ← b, map_add, map_mul, map_mul, minpoly.aeval, mul_zero, zero_add, ← mulVec_mulVec, ← k,
      mulVec_zero])
  have y : LinearMap.toMatrix' g * vector_column_matrix a v = 1 := by simpa [LinearMap.toMatrix'_comp] using congrArg LinearMap.toMatrix' hg
  have k : π * vector_column_matrix a v = vector_column_matrix a v := Matrix.ext fun i l => congrFun (show π *ᵥ a ^ l.1 *ᵥ v = a ^ l.1 *ᵥ v by
    rw [mulVec_mulVec, ← (Commute.pow_left c l).eq, ← mulVec_mulVec, e]) i
  generalize vector_column_matrix a v = K, LinearMap.toMatrix' g = Y at *
  have t := exi_111 (π := π - K * (Y * π)) (by
    simp only [mul_sub, sub_mul, Matrix.mul_assoc, ← Matrix.mul_assoc π K, ← Matrix.mul_assoc Y K, i, k, y, Matrix.one_mul]; simp)
  rw [trace_sub, trace_mul_comm, Matrix.mul_assoc, k, y, trace_one, Fintype.card_fin, exi_111 i, sub_eq_iff_eq_add] at t
  norm_cast at t
  exact ⟨Y * π, by rw [Matrix.mul_assoc, k, y], by omega, fun l => (sub_eq_zero.1 (finite_evaluation_comparison (by omega))).symm⟩
omit ir
theorem exi_148 (h : BoundedMatrixComparison Q) (s : matrix_pair_compatibility_1 Q (R H) (R H)) (d : auxiliary_matrix_minor 1 H) (T1 : 1 ≤ T) (t : (R H * R H).trace ≤ T ^ 2) :
    ∃ p : ℚ[X], H * (1 - aeval H p * H) = 0 ∧ auxiliary_matrix_minor ((T * 2) ^ Fintype.card n) (1 - aeval H p * H) := by
  obtain ⟨Z, rfl⟩ := d.int
  obtain ⟨r, e, tendsto_inv_pow_at_top_zero⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd _ Z.charpoly_monic.ne_zero 0
  rw [map_zero, sub_zero] at e tendsto_inv_pow_at_top_zero
  rw [X_dvd_iff] at tendsto_inv_pow_at_top_zero
  have b := h.abs_charpoly_coeff_le s (Nat.one_le_cast.2 T1) t (0 + rootMultiplicity 0 Z.charpoly)
  generalize rootMultiplicity 0 Z.charpoly = k at e b
  rw [show R (Z.map (algebraMap ℤ ℚ)) = Z.map (Int.castRingHom ℝ) from Matrix.ext fun _ _ => Rat.cast_intCast _, charpoly_map, coeff_map, e, coeff_X_pow_mul] at b
  have z := congrArg (fun W => R (W.map (algebraMap ℤ ℚ))) Z.aeval_self_charpoly
  simp only [e, map_mul, map_pow, aeval_X, Matrix.map_mul, Matrix.map_pow, relation_mul, valuation_relation_pow_1, Matrix.map_zero _ (map_zero _), eq_zero_iff_of_rel] at z
  have q0 : (r.coeff 0 : ℚ) ≠ 0 := Int.cast_ne_zero.2 tendsto_inv_pow_at_top_zero
  have f : (r.coeff 0 : ℚ) • (1 - aeval (Z.map (algebraMap ℤ ℚ)) (-(r.coeff 0 : ℚ)⁻¹ • r.divX.map (algebraMap ℤ ℚ)) * Z.map (algebraMap ℤ ℚ)) =
      (aeval Z r).map (algebraMap ℤ ℚ) := by
    refine .trans ?_ (aeval_algHom_apply (Algebra.ofId ℤ ℚ).mapMatrix Z r)
    conv_rhs => rw [← r.divX_mul_X_add, map_add, map_mul, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one, ← Int.cast_smul_eq_zsmul ℚ]
    rw [map_smul, aeval_map_algebraMap, smul_sub, smul_mul_assoc, smul_smul, mul_neg, mul_inv_cancel₀ q0, neg_one_smul, sub_neg_eq_add, add_comm]
    rfl
  refine ⟨_, smul_right_injective _ q0 ?_, minor_of_normalized_quotient tendsto_inv_pow_at_top_zero (by exact_mod_cast (show |((r.coeff 0 : ℤ) : ℝ)| ≤ _ from b)) (f ▸ auxiliary_minor_int_cast _)⟩
  show _ • _ = _ • _
  rw [← mul_smul_comm, f, smul_zero]
  exact fst_eq_of_pair_image_eq (by simpa using h.map_coefficients_of_algebra_compatibility s k z)
end finite_scale_index.is_adjoint_weight_basis.AlgebraicSpectra
