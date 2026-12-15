import Mathlib
import P.ExistsBoundedIntegerKernelGenerators_M39599
import P.MapAevalEqZeroOfKerLe_M85267
import P.HeightBoundReduction_M84747
import P.SiegelZilberPinkHeightBound_M91952

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.integral_polynomial_hypothesis
open Matrix

section
open Polynomial

theorem exists_monic_factor_nonzero_constant (p : ℤ[X]) (hp : p.Monic) : ∃ (k : ℕ) (h : ℤ[X]), p = X ^ k * h ∧ h.Monic ∧ h.coeff 0 ≠ 0 := by
  obtain ⟨h, e, n⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp.ne_zero 0
  rw [map_zero, sub_zero] at e n
  exact ⟨_, h, e, (monic_X.pow _).of_mul_monic_left (e ▸ hp), fun z => n (X_dvd_iff.2 z)⟩

theorem norm_eval_int_polynomial_le {p : ℤ[X]} {c C : ℕ} (hd : p.natDegree ≤ c) (hc : ∀ i, |p.coeff i| ≤ C) {μ : ℂ} {B : ℕ} (hμ : ‖μ‖ ≤ B) :
    ‖(p.map (Int.castRingHom ℂ)).eval μ‖ ≤ ((c : ℝ) + 1) * C * ((B : ℝ) + 1) ^ c := by
  rw [eval_map, eval₂_eq_sum_range' _ (Nat.lt_succ_of_le hd) μ]
  refine (norm_sum_le _ _).trans ?_
  have exi_122 : (0 : ℝ) ≤ B := B.cast_nonneg
  have : ∀ i ∈ Finset.range (c + 1), ‖(Int.castRingHom ℂ) (p.coeff i) * μ ^ i‖ ≤ C * ((B : ℝ) + 1) ^ c := fun i hi => by
    rw [norm_mul, norm_pow, eq_intCast, Complex.norm_intCast]
    refine mul_le_mul (by exact_mod_cast hc i) ((pow_le_pow_left₀ (norm_nonneg _) (hμ.trans (by linarith)) i).trans
      (pow_le_pow_right₀ (by linarith) (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)))) (by positivity) (by positivity)
  refine (Finset.sum_le_sum this).trans_eq ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast; ring

theorem eval_sub_integer_polynomial (P : ℤ[X][X]) (q : ℤ[X]) (t : ℤ) (μ : ℂ) :
    ((P.map (evalRingHom t) - C (q.eval t)).map (Int.castRingHom ℂ)).eval μ =
      (indexed_polynomial_row.AlgebraicFunctions.ev P μ).eval (t : ℂ) - (q.map (Int.castRingHom ℂ)).eval (t : ℂ) := by
  rw [Polynomial.map_sub, eval_sub, map_C, eval_C, eval_intCast_map, Int.cast_id]
  congr 1
  exact RingHom.congr_fun (f := (evalRingHom μ).comp ((mapRingHom (Int.castRingHom ℂ)).comp (mapRingHom (evalRingHom t))))
    (g := (evalRingHom (t : ℂ)).comp ((evalRingHom (C μ)).comp (mapRingHom (mapRingHom (Int.castRingHom ℂ)))))
    (ringHom_ext' (ringHom_ext' (RingHom.ext_int _ _) (by simp)) (by simp)) P

theorem map_specialized_polynomial_sub_const {R : Type} [CommRing R] (φ : ℤ →+* R) (P : ℤ[X][X]) (q : ℤ[X]) (t : ℤ) :
    (P.map (evalRingHom t) - C (q.eval t)).map φ = P.map (eval₂RingHom φ (φ t)) - C (q.eval₂ φ (φ t)) := by
  have e : φ.comp (evalRingHom t) = eval₂RingHom φ (φ t) := ringHom_ext (fun a => by simp) (by simp)
  rw [Polynomial.map_sub, map_C, Polynomial.map_map, e]
  exact congrArg (_ - C ·) (RingHom.congr_fun e q)
end

theorem norm_mul_vec_le_of_entries {n l : ℕ} [Fact l.Prime] {R : transform_compatible n ℚ_[l]} (hR : ∀ i j, ‖R i j‖ ≤ 1) (z : complex_coordinate_condition n ℚ_[l]) : ‖R *ᵥ z‖ ≤ ‖z‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg z)).2 fun i => by
    simp only [mulVec, dotProduct]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg z) fun j _ =>
      (norm_mul_le _ _).trans ((mul_le_mul (hR i j) (norm_le_pi_norm z j) (norm_nonneg _) zero_le_one).trans_eq (one_mul _))

theorem padic_matrix_polynomial_relation {n l : ℕ} [Fact l.Prime] (S IntegralFieldRealization : transform_compatible n ℚ_[l]) (K V complex_valuation_condition M : transform_compatible n ℤ) (definable_chart_fiber_condition ρ : ℤ) (hq : definable_chart_fiber_condition ≠ 0) (hρ : ρ ≠ 0)
    (hS : (definable_chart_fiber_condition : ℚ_[l]) • (S - 1) = complex_valuation_condition.map (Int.castRingHom ℚ_[l]))
    (hP : (ρ : ℚ_[l]) • (1 - IntegralFieldRealization) = M.map (Int.castRingHom ℚ_[l]))
    (hK : V * complex_valuation_condition * M = K * M) (dif_105 : ¬ (l : ℤ) ∣ K.det) (hSP : S * IntegralFieldRealization = IntegralFieldRealization) (x : complex_coordinate_condition n ℚ_[l]) :
    ‖x - IntegralFieldRealization *ᵥ x‖ ≤ ‖S *ᵥ x - x‖ := by
  let ι : ℤ_[l] →+* ℚ_[l] := PadicInt.Coe.ringHom
  let preserves_product_and_polynomial := K.map (Int.castRingHom ℤ_[l])
  have hu : IsUnit preserves_product_and_polynomial.det := by
    have e : preserves_product_and_polynomial.det = ((K.det : ℤ) : ℤ_[l]) := (RingHom.map_det (Int.castRingHom ℤ_[l]) K).symm
    rw [e, PadicInt.isUnit_iff]
    exact le_antisymm (PadicInt.norm_le_one _) (not_lt.1 fun h => dif_105 ((PadicInt.norm_int_lt_one_iff_dvd _).1 h))
  have pre_100 : ∀ Z : transform_compatible n ℤ, (Z.map (Int.castRingHom ℤ_[l])).map ι = Z.map (Int.castRingHom ℚ_[l]) := fun Z =>
    Matrix.ext fun i j => by simp [ι]
  let R : transform_compatible n ℚ_[l] := (definable_chart_fiber_condition : ℚ_[l]) • ((preserves_product_and_polynomial⁻¹ * V.map (Int.castRingHom ℤ_[l])).map ι)
  have hR : ∀ i j, ‖R i j‖ ≤ 1 := fun i j => by
    simp only [R, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, norm_mul]
    exact (mul_le_mul (Padic.norm_int_le_one definable_chart_fiber_condition) (PadicInt.norm_le_one _) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have e1 : (S - 1) * (1 - IntegralFieldRealization) = S - 1 := by rw [mul_sub, mul_one, sub_mul, one_mul, hSP, sub_self, sub_zero]
  have family_projection_1 : (ρ : ℚ_[l]) ≠ 0 := Int.cast_ne_zero.2 hρ
  have e2 : 1 - IntegralFieldRealization = (ρ : ℚ_[l])⁻¹ • M.map (Int.castRingHom ℚ_[l]) := by rw [← hP, smul_smul, inv_mul_cancel₀ family_projection_1, one_smul]
  have spe_100 : (preserves_product_and_polynomial⁻¹).map ι * preserves_product_and_polynomial.map ι = 1 := by
    rw [← Matrix.map_mul, Matrix.nonsing_inv_mul _ hu, Matrix.map_one _ (map_zero ι) (map_one ι)]
  have q0 : (definable_chart_fiber_condition : ℚ_[l]) ≠ 0 := Int.cast_ne_zero.2 hq
  have e0 : S - 1 = (definable_chart_fiber_condition : ℚ_[l])⁻¹ • complex_valuation_condition.map (Int.castRingHom ℚ_[l]) := by rw [← hS, smul_smul, inv_mul_cancel₀ q0, one_smul]
  have key : R * (S - 1) = 1 - IntegralFieldRealization := by
    calc R * (S - 1) = R * (S - 1) * (1 - IntegralFieldRealization) := by rw [mul_assoc, e1]
      _ = (ρ : ℚ_[l])⁻¹ • ((preserves_product_and_polynomial⁻¹).map ι * (V * complex_valuation_condition * M).map (Int.castRingHom ℚ_[l])) := by
          rw [e0, e2]
          simp only [R, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.map_mul, pre_100, mul_assoc]
          congr 1
          field_simp
      _ = 1 - IntegralFieldRealization := by rw [hK, Matrix.map_mul, ← pre_100 K, ← mul_assoc, spe_100, one_mul, e2]
  have h1 : (S - 1) *ᵥ x = S *ᵥ x - x := by rw [sub_mulVec, one_mulVec]
  calc ‖x - IntegralFieldRealization *ᵥ x‖ = ‖R *ᵥ (S *ᵥ x - x)‖ := by rw [← h1, mulVec_mulVec, key, sub_mulVec, one_mulVec]
    _ ≤ _ := norm_mul_vec_le_of_entries hR _

section
open Polynomial

theorem norm_neg_product_le {s : Multiset ℂ} {has_normalized_inverse_data : ℝ} (h1 : 0 ≤ has_normalized_inverse_data) (h : ∀ a ∈ s, ‖a‖ ≤ has_normalized_inverse_data) :
    ‖(s.map fun a => (0 : ℂ) - a).prod‖ ≤ has_normalized_inverse_data ^ Multiset.card s := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, norm_mul, Multiset.card_cons, pow_succ]
    calc _ ≤ has_normalized_inverse_data * has_normalized_inverse_data ^ Multiset.card s := mul_le_mul (by rw [zero_sub, norm_neg]; exact h a (Multiset.mem_cons_self a s))
          (ih fun b hb => h b (Multiset.mem_cons_of_mem hb)) (norm_nonneg _) h1
      _ = _ := by ring

theorem polynomial_action_on_eigenspaces {n : ℕ} (A : transform_compatible n ℤ) (S : Set ℂ) (hS : S.Finite)
    (ex : ∀ FreeGradedGenerators M2 : transform_compatible n ℂ, (∀ μ ∈ S, ∀ v, A.map (Int.castRingHom ℂ) *ᵥ v = μ • v → FreeGradedGenerators *ᵥ v = M2 *ᵥ v) → FreeGradedGenerators = M2)
    (y : ℤ[X]) (hy : ∀ μ ∈ S, (y.map (Int.castRingHom ℂ)).eval μ = 0 ↔ μ = 0) :
    ∃ (ρ : ℤ) (V : transform_compatible n ℤ), ρ ≠ 0 ∧ (V * aeval A y) * (V * aeval A y) = ρ • (V * aeval A y) ∧
      A * (ρ • 1 - V * aeval A y) = 0 ∧ ∀ has_normalized_inverse_data : ℝ, 1 ≤ has_normalized_inverse_data → (∀ μ ∈ S, ‖(y.map (Int.castRingHom ℂ)).eval μ‖ ≤ has_normalized_inverse_data) →
        |(ρ : ℝ)| ≤ has_normalized_inverse_data ^ n := by
  set ι := Int.castRingHom ℂ
  set Z := aeval A y
  have hZc : Z.map ι = aeval (A.map ι) (y.map ι) := indexed_polynomial_row.AlgebraicFunctions.map_aeval_matrix ι A y
  obtain ⟨k, h, hχ, hm, h0⟩ := exists_monic_factor_nonzero_constant Z.charpoly (charpoly_monic Z)
  set ρ := h.coeff 0
  set V : transform_compatible n ℤ := -aeval Z h.divX
  set derivation_expansion_with_integral_remainder : ℂ → ℂ := fun μ => (y.map ι).eval μ
  have ev : ∀ μ v, A.map ι *ᵥ v = μ • v → Z.map ι *ᵥ v = derivation_expansion_with_integral_remainder μ • v := fun μ v e => by
    rw [hZc]; exact indexed_polynomial_row.AlgebraicFunctions.eventually_span_le_adjoin e _
  have hc : (Z.map ι).charpoly = X ^ k * h.map ι := by rw [charpoly_map, hχ, Polynomial.map_mul, Polynomial.map_pow, map_X]
  have scaled_root_bound : ∀ μ ∈ S, ∀ v, v ≠ 0 → A.map ι *ᵥ v = μ • v → μ ≠ 0 → (h.map ι).eval (derivation_expansion_with_integral_remainder μ) = 0 := fun μ m v z e n => by
    have t := indexed_polynomial_row.AlgebraicFunctions.eventually_span_le_adjoin (ev μ v e) (Z.map ι).charpoly
    rw [aeval_self_charpoly, zero_mulVec] at t
    have t' := (smul_eq_zero.1 t.symm).resolve_right z
    rw [hc, eval_mul, eval_pow, eval_X] at t'
    exact (mul_eq_zero.1 t').resolve_left (pow_ne_zero _ (mt (hy μ m).1 n))
  have hd : ∀ w : ℂ, (h.map ι).eval w = w * (h.divX.map ι).eval w + ρ := fun w => by
    conv_lhs => rw [← X_mul_divX_add h]
    simp [ρ]
  have hM : ∀ μ v, A.map ι *ᵥ v = μ • v → (V * Z).map ι *ᵥ v = ((ρ : ℂ) - (h.map ι).eval (derivation_expansion_with_integral_remainder μ)) • v := fun μ v e => by
    have polynomial_eval_at_point : V.map ι = -aeval (Z.map ι) (h.divX.map ι) := by
      rw [Matrix.map_neg _ (map_neg ι), indexed_polynomial_row.AlgebraicFunctions.map_aeval_matrix]
    rw [Matrix.map_mul, ← mulVec_mulVec, ev μ v e, mulVec_smul, polynomial_eval_at_point, neg_mulVec, indexed_polynomial_row.AlgebraicFunctions.eventually_span_le_adjoin (ev μ v e), hd, smul_neg,
      smul_smul, ← neg_smul]
    congr 1; ring
  have mv : ∀ μ ∈ S, ∀ v, v ≠ 0 → A.map ι *ᵥ v = μ • v →
      ((ρ : ℂ) - (h.map ι).eval (derivation_expansion_with_integral_remainder μ) = 0 ∧ μ = 0) ∨ ((ρ : ℂ) - (h.map ι).eval (derivation_expansion_with_integral_remainder μ) = ρ ∧ μ ≠ 0) := fun μ m v z e => by
    by_cases n : μ = 0
    · left; refine ⟨?_, n⟩
      rw [show derivation_expansion_with_integral_remainder μ = 0 from (hy μ m).2 n, hd, zero_mul, zero_add, sub_self]
    · right; exact ⟨by rw [scaled_root_bound μ m v z e n, sub_zero], n⟩
  have inj : Function.Injective fun M : transform_compatible n ℤ => M.map ι := Matrix.map_injective (Int.castRingHom ℂ).injective_int
  refine ⟨ρ, V, h0, inj (ex ((V * Z * (V * Z)).map ι) ((ρ • (V * Z)).map ι) fun μ m v e => ?_),
    inj (ex ((A * (ρ • 1 - V * Z)).map ι) ((0 : transform_compatible n ℤ).map ι) fun μ m v e => ?_), fun has_normalized_inverse_data evr_100 hb => ?_⟩
  · obtain rfl | z := eq_or_ne v 0
    · simp
    rw [Matrix.map_mul, ← mulVec_mulVec, hM μ v e, mulVec_smul, hM μ v e, smul_smul,
      show (ρ • (V * Z)).map ι = (ρ : ℂ) • (V * Z).map ι from Matrix.ext fun i j => by
        rw [Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, smul_eq_mul, map_mul, eq_intCast], smul_mulVec, hM μ v e, smul_smul]
    rcases mv μ m v z e with ⟨t, -⟩ | ⟨t, -⟩ <;> rw [t] <;> ring_nf
  · obtain rfl | z := eq_or_ne v 0
    · simp
    rw [Matrix.map_zero _ (map_zero ι), zero_mulVec, Matrix.map_mul, ← mulVec_mulVec,
      show (ρ • 1 - V * Z).map ι = (ρ : ℂ) • 1 - (V * Z).map ι from Matrix.ext fun i j => by
        rw [Matrix.map_apply, Matrix.sub_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.map_apply, map_sub,
          smul_eq_mul, smul_eq_mul, map_mul, eq_intCast, Matrix.one_apply, Matrix.one_apply]
        split_ifs <;> simp, sub_mulVec, smul_mulVec, one_mulVec, hM μ v e, ← sub_smul,
      mulVec_smul, e, smul_smul]
    rcases mv μ m v z e with ⟨t, t'⟩ | ⟨t, t'⟩
    · rw [t', mul_zero, zero_smul]
    · rw [t, sub_self, zero_mul, zero_smul]
  have commuting_matrix_polynomial_relation := IsAlgClosed.splits (h.map ι)
  have exists_log_height_bound_of_monic : ∀ ν ∈ (h.map ι).roots, ‖ν‖ ≤ has_normalized_inverse_data := fun ν hν => by
    have tendsto_inv_pow_at_top_zero : (h.map ι).eval ν = 0 := (mem_roots (hm.map ι).ne_zero).1 hν
    have r1 : (Z.map ι).charpoly.eval ν = 0 := by rw [hc, eval_mul, tendsto_inv_pow_at_top_zero, mul_zero]
    rw [eval_charpoly] at r1
    obtain ⟨v, z, wed_100⟩ := Matrix.exists_mulVec_eq_zero_iff.2 r1
    have e : Z.map ι *ᵥ v = ν • v := by
      rw [sub_mulVec, sub_eq_zero] at wed_100
      rw [← wed_100]; funext i; simp [mulVec_diagonal]
    let Φ : ℂ[X] := ∏ rr ∈ hS.toFinset, (X - C (derivation_expansion_with_integral_remainder rr))
    have h1 : aeval (Z.map ι) Φ = 0 := ex _ _ fun μ m w e' => by
      rw [indexed_polynomial_row.AlgebraicFunctions.eventually_span_le_adjoin (ev μ w e'), zero_mulVec, eval_prod]
      rw [Finset.prod_eq_zero (hS.mem_toFinset.2 m) (by simp), zero_smul]
    have h2 := indexed_polynomial_row.AlgebraicFunctions.eventually_span_le_adjoin e Φ
    rw [h1, zero_mulVec] at h2
    have h3 := (smul_eq_zero.1 h2.symm).resolve_right z
    rw [eval_prod, Finset.prod_eq_zero_iff] at h3
    obtain ⟨rr, m, t⟩ := h3
    simp only [eval_sub, eval_X, eval_C, sub_eq_zero] at t
    exact t ▸ hb rr (hS.mem_toFinset.1 m)
  have e0 : (ρ : ℂ) = ((h.map ι).roots.map fun a => (0 : ℂ) - a).prod := by
    rw [← commuting_matrix_polynomial_relation.eval_eq_prod_roots_of_monic (hm.map ι) 0, ← coeff_zero_eq_eval_zero, coeff_map]
    rfl
  have c1 : Multiset.card (h.map ι).roots ≤ n := by
    rw [splits_iff_card_roots.1 commuting_matrix_polynomial_relation, natDegree_map_eq_of_injective (Int.castRingHom ℂ).injective_int]
    have := charpoly_natDegree_eq_dim Z
    rw [hχ, (monic_X.pow k).natDegree_mul hm, natDegree_X_pow, Fintype.card_fin] at this
    omega
  calc |(ρ : ℝ)| = ‖(ρ : ℂ)‖ := (Complex.norm_intCast ρ).symm
    _ ≤ has_normalized_inverse_data ^ Multiset.card (h.map ι).roots := e0 ▸ norm_neg_product_le (by linarith) exists_log_height_bound_of_monic
    _ ≤ has_normalized_inverse_data ^ n := pow_le_pow_right₀ evr_100 c1
end

section
open Polynomial indexed_polynomial_row.AlgebraicFunctions finite_scale_index.L
open multivariate_polynomial_analytic_hypothesis (pairing_condition_of_abs_det_le polynomial_ideal_point_set_condition)

theorem le_add_two_pow_self (K B : ℕ) : K ≤ (B + 2) ^ K := K.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) K)

theorem abs_eval_le_of_coeff_bound {p : ℤ[X]} {c C : ℕ} (hd : p.natDegree ≤ c) (hc : ∀ i, |p.coeff i| ≤ C) {z c' : ℕ} (hz : z ≤ c') :
    |p.eval (z : ℤ)| ≤ ((c + 1) * C * (c' + 1) ^ c : ℕ) := by
  have t := norm_eval_int_polynomial_le hd hc (μ := (z : ℂ)) (B := c') (by rw [Complex.norm_natCast]; exact_mod_cast hz)
  rw [show ((z : ℂ)) = (((z : ℤ) : ℤ) : ℂ) by push_cast; rfl, eval_intCast_map, eq_intCast, Complex.norm_intCast] at t
  exact_mod_cast t

theorem aeval_int_cast_rat (p : ℤ[X]) (t : ℤ) : aeval (t : ℚ) p = ((p.eval t : ℤ) : ℚ) := by
  rw [aeval_def, eval₂_at_intCast, eq_intCast, Int.cast_id]

theorem exists_polynomial_of_scaled_eval {n : ℕ} (G : transform_compatible n ℤ[X]) (entry_condition : ℤ) (hG : ∀ i j, (G i j).coeff 0 = if i = j then entry_condition else 0) (N w : ℤ)
    (q : ℤ[X]) (u' : ℤ) (hq : q.eval (entry_condition * N * w) = entry_condition * u') (hu : u' ≠ 0) (hQ : entry_condition ≠ 0) :
    ∃ H : transform_compatible n ℤ, (((q.eval (entry_condition * N * w) : ℤ) : ℚ))⁻¹ • G.map (aeval ((entry_condition * N * w : ℤ) : ℚ)) =
      (u' : ℚ)⁻¹ • (1 + ((N * w : ℤ) : ℚ) • pairing_condition_of_abs_det_le H) := by
  have k : ∀ i j, ∃ h : ℤ, (G i j).eval (entry_condition * N * w) = (if i = j then entry_condition else 0) + entry_condition * N * w * h := fun i j => by
    obtain ⟨h, e⟩ := sub_dvd_eval_sub (entry_condition * N * w) 0 (G i j)
    exact ⟨h, by rw [← hG, coeff_zero_eq_eval_zero, ← sub_eq_iff_eq_add', e, sub_zero]⟩
  choose H hH using k
  refine ⟨Matrix.of H, Matrix.ext fun i j => ?_⟩
  have q0 : (entry_condition : ℚ) ≠ 0 := Int.cast_ne_zero.2 hQ
  have u0 : (u' : ℚ) ≠ 0 := Int.cast_ne_zero.2 hu
  simp only [Matrix.smul_apply, Matrix.map_apply, Matrix.add_apply, Matrix.one_apply, smul_eq_mul, pairing_condition_of_abs_det_le, Matrix.of_apply,
    aeval_int_cast_rat, hH, hq]
  split_ifs <;> push_cast <;> field_simp <;> ring


theorem scaled_padic_difference_eq_integer_matrix {n l : ℕ} [Fact l.Prime] {c : ℤ} {X W : transform_compatible n ℚ} {Y : transform_compatible n ℤ} (h : (c : ℚ) • (X - W) = pairing_condition_of_abs_det_le Y) :
    (c : ℚ_[l]) • (E.complex_linear_map_of_rational X - E.complex_linear_map_of_rational W) = Y.map (Int.castRingHom ℚ_[l]) := Matrix.ext fun i j => by
  have := congrArg (fun r : ℚ => (r : ℚ_[l])) (congrFun (congrFun h i) j)
  simpa [E.complex_linear_map_of_rational, pairing_condition_of_abs_det_le] using this

theorem padic_extension_one {n l : ℕ} [Fact l.Prime] : (E.complex_linear_map_of_rational (1 : transform_compatible n ℚ) : transform_compatible n ℚ_[l]) = 1 := Matrix.map_one _ Rat.cast_zero Rat.cast_one

theorem period_pairing_exists : period_lattice_pairing_1 := by
  intro D
  have a2 : SiegelGeometry.F.complex_automorphism_orbit_laws := SiegelGeometry.F.height_bound_reduction SiegelGeometry.F.siegel_zilber_pink_height_bound_1
  obtain ⟨c, h_arg_6707⟩ := exists_separating_polynomial_data a2 (1 + D.n + D.n)
  obtain ⟨e1, he1⟩ : ∃ e, e = (c + 1) + c + (c + 1) * c := ⟨_, rfl⟩
  obtain ⟨e2, intertwine_transformed_operator⟩ : ∃ e, e = (c + 1) + (1 + e1) + c := ⟨_, rfl⟩
  refine ⟨c + e1 + e2 * D.n, fun 𝔱 x B a f d valuation_test_element hT => ?_⟩
  set ι := Int.castRingHom ℂ
  set h_loc_21445 := ad D.L ℤ a
  set MultiplicativeBifiltration := h_loc_21445.map ι
  have bracket_quadratic_form_le : ad D.L ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a) = pairing_condition_of_abs_det_le h_loc_21445 := (analytic_matrix_data.ProjectiveCoordinates.map_matrix_ad (Int.castRingHom ℚ) a).symm
  have hA : (ad D.L ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a)).map (Rat.cast : ℚ → ℂ) = MultiplicativeBifiltration := bracket_quadratic_form_le ▸ Matrix.ext fun _ _ => Rat.cast_intCast _
  have hx : x ∈ D.X := valuation_test_element.1
  have H : fib_100.centralizes_rational_vector D x (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a) := by
    show ad D.L ℝ x *ᵥ cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a) = 0
    refine Submodule.span_induction (p := fun y _ => ad D.L ℝ y *ᵥ cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a) = 0) ?_ ?_ ?_ ?_ valuation_test_element.2.2
    · rintro _ ⟨b, hb, rfl⟩
      rw [ad_mul_vec_eq_neg_swap, ad_rat_cast_2, lifted_matrix_mul_vec, show ad D.L ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a) *ᵥ b = 0 from ((hT.ker b).1.1 hb)]
      funext i; simp [cartier_operator_of_perfect_field]
    · rw [ad_zero_2, zero_mulVec]
    · intro y z _ _ hy hz; rw [ad_add_3, add_mulVec, hy, hz, add_zero]
    · intro r y _ hy; rw [ad_smul_of_comm_ring, smul_mulVec, hy, smul_zero]
  have integer_lattice_induction := @ex D x hx (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a) H MultiplicativeBifiltration hA
  have ex' : ∀ FreeGradedGenerators M2 : transform_compatible D.n ℂ, (∀ μ ∈ GermExpressionBound MultiplicativeBifiltration, ∀ v, MultiplicativeBifiltration *ᵥ v = μ • v → FreeGradedGenerators *ᵥ v = M2 *ᵥ v) → FreeGradedGenerators = M2 :=
    fun FreeGradedGenerators M2 hh => integer_lattice_induction fun μ m _ v k => hh μ m v k
  obtain ⟨s1, s2, mul_vec_eq_zero_of_det_ne_zero⟩ := map_aeval_eq_zero_of_ker_le h_loc_21445
  have hfr : ∀ (μ : ℂ) v, v ≠ 0 → MultiplicativeBifiltration *ᵥ v = μ • v → ‖μ‖ ≤ B := fun μ v z e => by
    have t := eventually_span_le_adjoin e (f.map ι)
    rw [← map_aeval_matrix, hT.cont_diff_and_polynomial_of_linear_generators.2.2.2.1, Matrix.map_zero _ (map_zero ι), zero_mulVec] at t
    have t' := (smul_eq_zero.1 t.symm).resolve_right z
    refine hT.cont_diff_and_polynomial_of_linear_generators.2.2.2.2 μ (mem_rootSet.2 ⟨hT.cont_diff_and_polynomial_of_linear_generators.1.ne_zero, ?_⟩)
    rw [aeval_def, eval₂_eq_eval_map, algebraMap_int_eq]; exact t'
  have h_le_6888 : ∀ μ ∈ GermExpressionBound MultiplicativeBifiltration, ‖μ‖ ≤ B := fun μ m => by
    rcases m with rfl | ⟨v, z, e | e⟩
    · simp
    · exact hfr μ v z e
    · exact norm_neg μ ▸ hfr (-μ) v z (by rw [neg_smul, ← e, neg_mulVec, neg_neg])
  obtain ⟨P, q, m, z₀, u⟩ := h_arg_6707 (GermExpressionBound MultiplicativeBifiltration) B s1 s2 fun μ hμ => ⟨(mul_vec_eq_zero_of_det_ne_zero μ hμ).1, h_le_6888 μ hμ, (mul_vec_eq_zero_of_det_ne_zero μ hμ).2⟩
  obtain ⟨h_loc_13041, hPc, hqs, hm0, hz₀, tan_101, hqz⟩ := u.sz
  have hy0 : ∀ μ ∈ GermExpressionBound MultiplicativeBifiltration, ((P.map (evalRingHom (z₀ : ℤ)) - C (q.eval (z₀ : ℤ))).map ι).eval μ = 0 ↔ μ = 0 := fun μ hμ => by
    rw [eval_sub_integer_polynomial, Int.cast_natCast, ← u.zero (.inl rfl), sub_eq_zero]
    exact ⟨fun t => u.inj hμ (.inl rfl) t, fun t => t ▸ rfl⟩
  obtain ⟨ρ, V, h_lt_505, h_loc_10984, h_mem_1466, h_loc_21028⟩ := polynomial_action_on_eigenspaces h_loc_21445 (GermExpressionBound MultiplicativeBifiltration) s1 ex' _ hy0
  obtain ⟨C1, h_arg_5210⟩ : ∃ C1 : ℕ, C1 = (c + 1) * (B + 2) ^ c * (c + 1) ^ c := ⟨_, rfl⟩
  have hqc : ∀ i, |q.coeff i| ≤ ((B + 2) ^ c : ℕ) := hqs.2
  have hQz : |q.eval (z₀ : ℤ)| ≤ C1 := h_arg_5210 ▸ abs_eval_le_of_coeff_bound hqs.1 hqc hz₀
  have hPz : ∀ k, |(P.coeff k).eval (z₀ : ℤ)| ≤ C1 := fun k => h_arg_5210 ▸ abs_eval_le_of_coeff_bound (hPc k).1 (hPc k).2 hz₀
  have h_loc_14963 : (P.map (evalRingHom (z₀ : ℤ)) - C (q.eval (z₀ : ℤ))).natDegree ≤ c :=
    (natDegree_sub_le _ _).trans (max_le ((natDegree_map_le (f := evalRingHom (z₀ : ℤ)) (p := P)).trans h_loc_13041) (by rw [natDegree_C]; exact Nat.zero_le _))
  have hyc : ∀ i, |(P.map (evalRingHom (z₀ : ℤ)) - C (q.eval (z₀ : ℤ))).coeff i| ≤ ((2 * C1 : ℕ) : ℤ) := fun i => by
    rw [coeff_sub, coeff_map, coeff_C, coe_evalRingHom, sub_eq_add_neg]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg]
    push_cast
    split_ifs
    · linarith [hPz i, hQz]
    · rw [abs_zero]; linarith [hPz i, abs_nonneg ((P.coeff i).eval (z₀ : ℤ))]
  obtain ⟨has_normalized_inverse_data, h_arg_9738⟩ : ∃ has_normalized_inverse_data : ℕ, has_normalized_inverse_data = (c + 1) * (2 * C1) * (B + 1) ^ c := ⟨_, rfl⟩
  have h_lt_345 : 0 < C1 := by rw [h_arg_5210]; positivity
  have h_lt_406 : 0 < has_normalized_inverse_data := by rw [h_arg_9738]; positivity
  have h_loc_24594 : ρ.natAbs ≤ has_normalized_inverse_data ^ D.n := by
    have t := h_loc_21028 has_normalized_inverse_data (by exact_mod_cast h_lt_406) fun μ hμ => (norm_eval_int_polynomial_le h_loc_14963 hyc (h_le_6888 μ hμ)).trans_eq (by rw [h_arg_9738]; push_cast; ring)
    have : (ρ.natAbs : ℝ) ≤ (has_normalized_inverse_data : ℝ) ^ D.n := by rw [Nat.cast_natAbs]; push_cast; exact t
    exact_mod_cast this
  refine ⟨(q.eval 0 * q.eval (z₀ : ℤ) * ρ).natAbs, Int.natAbs_pos.2 (mul_ne_zero (mul_ne_zero tan_101 hqz) h_lt_505), ?_, ?_⟩
  · rw [Int.natAbs_mul, Int.natAbs_mul]
    have blm_100 : 2 ≤ B + 2 := by omega
    have h1 : (q.eval 0).natAbs ≤ (B + 2) ^ c := by
      have := hqc 0
      rw [coeff_zero_eq_eval_zero] at this
      exact Int.ofNat_le.1 (by rw [Int.natCast_natAbs]; exact_mod_cast this)
    have h2 : (q.eval (z₀ : ℤ)).natAbs ≤ C1 := Int.ofNat_le.1 (by rw [Int.natCast_natAbs]; exact hQz)
    have integral_finset : C1 ≤ (B + 2) ^ e1 := by
      rw [h_arg_5210, he1, pow_add, pow_add, pow_mul]
      exact Nat.mul_le_mul (Nat.mul_le_mul (le_add_two_pow_self _ _) le_rfl) (Nat.pow_le_pow_left (le_add_two_pow_self _ _) _)
    have h_le_2249 : has_normalized_inverse_data ≤ (B + 2) ^ e2 := by
      calc has_normalized_inverse_data = (c + 1) * (2 * C1) * (B + 1) ^ c := h_arg_9738
        _ ≤ (B + 2) ^ (c + 1) * ((B + 2) ^ 1 * (B + 2) ^ e1) * (B + 2) ^ c :=
          Nat.mul_le_mul (Nat.mul_le_mul (le_add_two_pow_self _ _) (Nat.mul_le_mul (by rw [pow_one]; exact blm_100) integral_finset)) (Nat.pow_le_pow_left (by omega) _)
        _ = (B + 2) ^ e2 := by rw [intertwine_transformed_operator, pow_add, pow_add, pow_add]; ring
    calc _ ≤ (B + 2) ^ c * (B + 2) ^ e1 * ((B + 2) ^ e2) ^ D.n :=
          Nat.mul_le_mul (Nat.mul_le_mul h1 (h2.trans integral_finset)) (h_loc_24594.trans (Nat.pow_le_pow_left h_le_2249 _))
      _ = _ := by rw [pow_add, pow_add, pow_mul]
  · intro l _ N hl hN h_loc_6076
    have hp : l.Prime := Fact.out
    have hz : ∀ z : ℤ, (z : ZMod l) = 0 ↔ (l : ℤ) ∣ z := fun z => ZMod.intCast_zmod_eq_zero_iff_dvd z l
    have hl' : ¬ (l : ℤ) ∣ q.eval 0 * q.eval (z₀ : ℤ) * ρ := fun h => hl (Int.natCast_dvd.1 h)
    have h_loc_25034 : ((q.eval 0 : ℤ) : ZMod l) ≠ 0 := fun h => hl' (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ((hz _).1 h) _) _)
    have h_loc_9150 : ((q.eval (z₀ : ℤ) : ℤ) : ZMod l) ≠ 0 := fun h => hl' (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ((hz _).1 h) _) _)
    have h_loc_13883 : ((ρ : ℤ) : ZMod l) ≠ 0 := fun h => hl' (dvd_mul_of_dvd_right ((hz _).1 h) _)
    have h_loc_8119 : ¬ l ∣ N := (Nat.Prime.coprime_iff_not_dvd hp).1 (Nat.coprime_comm.1 h_loc_6076)
    have fN : (N : ZMod l) ≠ 0 := fun h => h_loc_8119 ((ZMod.natCast_eq_zero_iff N l).1 h)
    obtain ⟨w, hw⟩ : ∃ w : ℤ, ((q.eval 0 * N * w : ℤ) : ZMod l) = ((z₀ : ℤ) : ZMod l) := by
      refine ⟨((((z₀ : ℤ) : ZMod l) * (((q.eval 0 : ℤ) : ZMod l) * (N : ZMod l))⁻¹ : ZMod l).val : ℤ), ?_⟩
      simp only [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
      field_simp
    set φ := Int.castRingHom (ZMod l)
    have hφt : φ (q.eval 0 * N * w) = φ (z₀ : ℤ) := hw
    have hqt : φ (q.eval (q.eval 0 * N * w)) = φ (q.eval (z₀ : ℤ)) := by rw [← eval₂_hom, hφt, eval₂_hom]
    have h_ne_zero_291 : φ (q.eval (q.eval 0 * N * w)) ≠ 0 := hqt ▸ h_loc_9150
    have h_ne_zero_220 : q.eval (q.eval 0 * N * w) ≠ 0 := fun h => h_ne_zero_291 (by rw [h, map_zero])
    obtain ⟨transfer_of_algebraic_independent_images, h_le_515⟩ := sub_dvd_eval_sub (q.eval 0 * N * w) 0 q
    have h_loc_10071 : q.eval (q.eval 0 * N * w) = q.eval 0 * (1 + N * w * transfer_of_algebraic_independent_images) := by linear_combination h_le_515
    have hu0 : (1 + N * w * transfer_of_algebraic_independent_images : ℤ) ≠ 0 := fun h => h_ne_zero_220 (by rw [h_loc_10071, h, mul_zero])
    have ht' : aeval ((q.eval 0 * N * w : ℤ) : ℚ) q ≠ 0 := by rw [aeval_int_cast_rat]; exact Int.cast_ne_zero.2 h_ne_zero_220
    have n' := (Rat.cast_ne_zero (α := ℂ)).2 ht'
    have com_109 : aeval (0 : ℂ) (is_term_eval_section P q ((q.eval 0 * N * w : ℤ) : ℚ)) = 1 := by
      rw [(aeval_rational_section P q _ 0).1, u.zero (.inl rfl), ← (aeval_rational_section P q _ 0).2, inv_mul_cancel₀ n']
    obtain ⟨Is, inv, fix⟩ := symplectic_similitude_product_transport hx H hA com_109 fun μ m ν m' exc_100 => by
      have := congrArg (eval ((((q.eval 0 * N * w : ℤ) : ℚ)) : ℂ)) (u.mul μ m ν m' exc_100)
      rw [eval_mul, eval_mul, ← (aeval_rational_section P q _ 0).2] at this
      rw [(aeval_rational_section P q _ _).1, (aeval_rational_section P q _ _).1, (aeval_rational_section P q _ _).1, mul_mul_mul_comm, ← this]
      field_simp
    set s := aeval (ad D.L ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a)) (is_term_eval_section P q ((q.eval 0 * N * w : ℤ) : ℚ))
    have blo_104 : ∀ (A' : transform_compatible D.n ℤ) (sg : ℂ → ℂ), (∀ μ v, MultiplicativeBifiltration *ᵥ v = μ • v → A'.map ι *ᵥ v = sg μ • v) →
        (∀ μ ∈ GermExpressionBound MultiplicativeBifiltration, -μ ∈ GermExpressionBound MultiplicativeBifiltration → sg μ ∈ GermExpressionBound MultiplicativeBifiltration) → ∀ i j, (aeval (A'.map C) P i j).coeff 0 = if i = j then q.eval 0 else 0 := by
      intro A' sg h_loc_19995 h_loc_9570 i j
      have := Matrix.map_injective (Int.castRingHom ℂ).injective_int (integer_lattice_induction (M := (((aeval (A'.map C) P).map (·.coeff 0))).map ι)
        (M' := (q.coeff 0 • (1 : transform_compatible D.n ℤ)).map ι) fun μ m m' v k => (polynomial_action_on_eigenvector P 0 (h_loc_19995 μ v k)).trans (by
          rw [← RingHom.mapMatrix_apply, map_zsmul, RingHom.map_one, smul_mulVec, one_mulVec, (u.exists_glued_residue_data _ (h_loc_9570 μ m m')).1,
            Int.cast_smul_eq_zsmul]))
      have t := congrFun (congrFun this i) j
      simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at t
      rw [t, coeff_zero_eq_eval_zero]; split_ifs <;> simp
    have extend_with_witnesses := blo_104 h_loc_21445 id (fun μ v k => k) fun μ m _ => m
    have G2 := blo_104 (-h_loc_21445) Neg.neg (fun μ v k => by rw [Matrix.map_neg _ (map_neg ι), neg_mulVec, k, neg_smul]) fun μ _ m' => m'
    obtain ⟨H1, hle_101⟩ := exists_polynomial_of_scaled_eval _ _ extend_with_witnesses N w q _ h_loc_10071 hu0 tan_101
    obtain ⟨H2, hle_122⟩ := exists_polynomial_of_scaled_eval _ _ G2 N w q _ h_loc_10071 hu0 tan_101
    have hs : s = ((1 + N * w * transfer_of_algebraic_independent_images : ℤ) : ℚ)⁻¹ • (1 + ((N * w : ℤ) : ℚ) • pairing_condition_of_abs_det_le H1) := by
      rw [← hle_101, ← aeval_int_cast_rat, ← aeval_section_eq_inv_smul, ← bracket_quadratic_form_le]
    have hs' : aeval (-ad D.L ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a)) (is_term_eval_section P q ((q.eval 0 * N * w : ℤ) : ℚ)) =
        ((1 + N * w * transfer_of_algebraic_independent_images : ℤ) : ℚ)⁻¹ • (1 + ((N * w : ℤ) : ℚ) • pairing_condition_of_abs_det_le H2) := by
      rw [← hle_122, ← aeval_int_cast_rat, ← aeval_section_eq_inv_smul, bracket_quadratic_form_le, pairing_condition_of_abs_det_le, pairing_condition_of_abs_det_le, Matrix.map_neg _ Int.cast_neg]
    have hs0 : s = (aeval ((q.eval 0 * N * w : ℤ) : ℚ) q)⁻¹ • (aeval (h_loc_21445.map C) P).map (aeval ((q.eval 0 * N * w : ℤ) : ℚ)) := by
      show aeval (ad D.L ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a)) _ = _
      rw [bracket_quadratic_form_le]; exact aeval_section_eq_inv_smul P q _ h_loc_21445
    generalize hu : (1 + N * w * transfer_of_algebraic_independent_images : ℤ) = u at hs hs' h_loc_10071 hu0
    obtain ⟨ε, congruent_one_pow, hε2⟩ : ∃ ε : ℤ, ((u.natAbs : ℤ)) = ε * u ∧ ε * ε = 1 := by
      rcases Int.natAbs_eq u with h | h
      · exact ⟨1, by linarith, by norm_num⟩
      · exact ⟨-1, by linarith, by norm_num⟩
    have h_le_3146 : ((u.natAbs : ℕ) : ℚ) = ε * u := by
      rw [show ((u.natAbs : ℕ) : ℚ) = ((u.natAbs : ℤ) : ℚ) from (Int.cast_natCast _).symm, congruent_one_pow, Int.cast_mul]
    have paired_splitting_comparison : (u : ℚ) ≠ 0 := Int.cast_ne_zero.2 hu0
    have hsi : s⁻¹ = aeval (-ad D.L ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a)) (is_term_eval_section P q ((q.eval 0 * N * w : ℤ) : ℚ)) := Matrix.inv_eq_right_inv inv
    refine ⟨s, u.natAbs, (ε * w) • (H1 - transfer_of_algebraic_independent_images • 1), Is.2.2, fun b hb => fix b ((hT.ker b).1.1 hb), ?_,
      ⟨Int.natAbs_pos.2 hu0, (isUnit_det_of_right_inverse inv).ne_zero, ε • (1 + (N * w) • H1), ε • (1 + (N * w) • H2), ?_, ?_⟩,
      ?_, ?_⟩
    · refine Nat.Coprime.mul_right ?_ ?_
      · refine Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hp).2 fun h => h_ne_zero_291 ?_)
        rw [h_loc_10071, map_mul, show φ u = 0 from (hz u).2 (Int.natCast_dvd.2 h), mul_zero]
      · show Nat.gcd u.natAbs N = 1
        have h1 : ((Nat.gcd u.natAbs N : ℕ) : ℤ) ∣ u := Int.natCast_dvd.2 (Nat.gcd_dvd_left _ _)
        have h2 : ((Nat.gcd u.natAbs N : ℕ) : ℤ) ∣ (N : ℤ) := Int.natCast_dvd_natCast.2 (Nat.gcd_dvd_right _ _)
        have h3 : ((Nat.gcd u.natAbs N : ℕ) : ℤ) ∣ 1 := by
          have := dvd_sub h1 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h2 w) transfer_of_algebraic_independent_images)
          rwa [show u - ↑N * w * transfer_of_algebraic_independent_images = 1 by rw [← hu]; ring] at this
        exact Nat.dvd_one.1 (Int.natCast_dvd_natCast.1 (by simpa using h3))
    · rw [hs]
      refine Matrix.ext fun i j => ?_
      simp only [pairing_condition_of_abs_det_le, Matrix.map_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, smul_eq_mul, h_le_3146]
      split_ifs <;> push_cast <;> field_simp
    · rw [hsi, hs']
      refine Matrix.ext fun i j => ?_
      simp only [pairing_condition_of_abs_det_le, Matrix.map_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, smul_eq_mul, h_le_3146]
      split_ifs <;> push_cast <;> field_simp
    · rw [hs]
      refine Matrix.ext fun i j => ?_
      simp only [pairing_condition_of_abs_det_le, Matrix.map_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply, smul_eq_mul, h_le_3146]
      have hu' : (u : ℚ) = 1 + N * w * transfer_of_algebraic_independent_images := by rw [← hu]; push_cast; ring
      split_ifs <;> push_cast <;> field_simp <;> rw [hu'] <;> ring
    · intro definable_exists_coordinates _
      set ScaledDerivationConditions := aeval h_loc_21445 (P.map (evalRingHom (z₀ : ℤ)) - C (q.eval (z₀ : ℤ)))
      set complex_valuation_condition := aeval h_loc_21445 (P.map (evalRingHom (q.eval 0 * N * w)) - C (q.eval (q.eval 0 * N * w)))
      set MapComplexityBound : transform_compatible D.n ℚ := 1 - (ρ : ℚ)⁻¹ • pairing_condition_of_abs_det_le (V * ScaledDerivationConditions)
      have h_loc_11423 : (ρ : ℚ) ≠ 0 := Int.cast_ne_zero.2 h_lt_505
      have h_loc_17130 : ∀ A X : transform_compatible D.n ℤ, pairing_condition_of_abs_det_le A * pairing_condition_of_abs_det_le X = pairing_condition_of_abs_det_le (A * X) := fun A X => (Matrix.map_mul (f := Int.castRingHom ℚ)).symm
      have h_loc_6647 : pairing_condition_of_abs_det_le h_loc_21445 * MapComplexityBound = 0 := by
        have e : MapComplexityBound = (ρ : ℚ)⁻¹ • pairing_condition_of_abs_det_le (ρ • 1 - V * ScaledDerivationConditions) := Matrix.ext fun i j => by
          simp only [MapComplexityBound, pairing_condition_of_abs_det_le, Matrix.map_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, smul_eq_mul]
          split_ifs <;> push_cast <;> field_simp
        rw [e, Matrix.mul_smul, h_loc_17130, h_mem_1466]
        ext i j; simp [pairing_condition_of_abs_det_le]
      have hcol : ∀ j, ad D.L ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a) *ᵥ (fun k => MapComplexityBound k j) = 0 := fun j => funext fun i => by
        have := congrFun (congrFun h_loc_6647 i) j
        rw [bracket_quadratic_form_le]; simpa [Matrix.mul_apply, mulVec, dotProduct] using this
      have hsP : s * MapComplexityBound = MapComplexityBound := Matrix.ext fun i j => by
        have := congrFun (fix _ (hcol j)) i
        simpa [Matrix.mul_apply, mulVec, dotProduct] using this
      have hmem : (E.complex_linear_map_of_rational MapComplexityBound : transform_compatible D.n ℚ_[l]) *ᵥ definable_exists_coordinates ∈ translated_coordinate_estimate l 𝔱 := by
        have e : (E.complex_linear_map_of_rational MapComplexityBound : transform_compatible D.n ℚ_[l]) *ᵥ definable_exists_coordinates = ∑ j, definable_exists_coordinates j • indexed_polynomial_row.coordinate_lift_mul_vec (fun k => MapComplexityBound k j) := funext fun i => by
          simp [mulVec, dotProduct, E.complex_linear_map_of_rational, indexed_polynomial_row.coordinate_lift_mul_vec, Finset.sum_apply, mul_comm]
        rw [e]
        exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, (hT.ker _).1.2 (hcol j), rfl⟩)
      have h_loc_6922 : pairing_condition_of_abs_det_le complex_valuation_condition = (aeval (h_loc_21445.map C) P).map (aeval ((q.eval 0 * N * w : ℤ) : ℚ)) -
          ((q.eval (q.eval 0 * N * w) : ℤ) : ℚ) • 1 := by
        have h_loc_19995 := map_aeval_matrix (evalRingHom (q.eval 0 * N * w)) (h_loc_21445.map C) P
        rw [show (h_loc_21445.map C).map (evalRingHom (q.eval 0 * N * w)) = h_loc_21445 from Matrix.ext fun i j => by simp] at h_loc_19995
        ext i j
        simp only [complex_valuation_condition, map_sub, aeval_C, ← h_loc_19995, Algebra.algebraMap_eq_smul_one, pairing_condition_of_abs_det_le, Matrix.map_apply, Matrix.sub_apply,
          Matrix.smul_apply, Matrix.one_apply, aeval_int_cast_rat, smul_eq_mul, coe_evalRingHom]
        push_cast; split_ifs <;> simp
      have h_loc_16225 : ((q.eval (q.eval 0 * N * w) : ℤ) : ℚ) • (s - 1) = pairing_condition_of_abs_det_le complex_valuation_condition := by
        rw [h_loc_6922, hs0, aeval_int_cast_rat, smul_sub, smul_smul, mul_inv_cancel₀ (Int.cast_ne_zero.2 h_ne_zero_220), one_smul]
      have hS := scaled_padic_difference_eq_integer_matrix (l := l) h_loc_16225
      rw [padic_extension_one] at hS
      have h_loc_3991 : ((ρ : ℤ) : ℚ) • (1 - MapComplexityBound) = pairing_condition_of_abs_det_le (V * ScaledDerivationConditions) := by
        simp only [MapComplexityBound, sub_sub_cancel, smul_smul, mul_inv_cancel₀ h_loc_11423, one_smul]
      have hP := scaled_padic_difference_eq_integer_matrix (l := l) h_loc_3991
      rw [padic_extension_one] at hP
      have hK : V * complex_valuation_condition * (V * ScaledDerivationConditions) = (ρ • 1 + V * (complex_valuation_condition - ScaledDerivationConditions)) * (V * ScaledDerivationConditions) := by
        calc V * complex_valuation_condition * (V * ScaledDerivationConditions) = V * ScaledDerivationConditions * (V * ScaledDerivationConditions) + V * (complex_valuation_condition - ScaledDerivationConditions) * (V * ScaledDerivationConditions) := by noncomm_ring
          _ = _ := by rw [h_loc_10984, add_mul, smul_mul, one_mul]
      have h_exists_100 : complex_valuation_condition.map φ = ScaledDerivationConditions.map φ := by
        simp only [complex_valuation_condition, ScaledDerivationConditions]
        rw [map_aeval_matrix, map_aeval_matrix, map_specialized_polynomial_sub_const, map_specialized_polynomial_sub_const, hφt]
      have h_le_6180 : φ.mapMatrix (ρ • 1 + V * (complex_valuation_condition - ScaledDerivationConditions)) = φ ρ • (1 : transform_compatible D.n (ZMod l)) := by
        rw [map_add, map_mul, map_sub, RingHom.mapMatrix_apply φ complex_valuation_condition, RingHom.mapMatrix_apply φ ScaledDerivationConditions, h_exists_100, sub_self, mul_zero, add_zero]
        ext i j
        rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.one_apply]
        split_ifs <;> simp
      have dif_105 : ¬ (l : ℤ) ∣ (ρ • 1 + V * (complex_valuation_condition - ScaledDerivationConditions)).det := fun hd => by
        have e := (hz _).2 hd
        rw [← eq_intCast φ, RingHom.map_det, h_le_6180, det_smul, det_one, mul_one, Fintype.card_fin] at e
        exact pow_ne_zero _ h_loc_13883 e
      have hSP : (E.complex_linear_map_of_rational s : transform_compatible D.n ℚ_[l]) * E.complex_linear_map_of_rational MapComplexityBound = E.complex_linear_map_of_rational MapComplexityBound :=
        (Matrix.map_mul (f := Rat.castHom ℚ_[l])).symm.trans (congrArg (·.map (Rat.castHom ℚ_[l])) hsP)
      refine ⟨E.complex_linear_map_of_rational MapComplexityBound *ᵥ definable_exists_coordinates, ⟨Submodule.mem_top, hmem⟩, ?_⟩
      rw [pow_zero, one_mul]
      exact padic_matrix_polynomial_relation _ _ _ V complex_valuation_condition (V * ScaledDerivationConditions) _ ρ h_ne_zero_220 h_lt_505 hS hP hK dif_105 hSP definable_exists_coordinates
end

end finite_scale_index.integral_polynomial_hypothesis
