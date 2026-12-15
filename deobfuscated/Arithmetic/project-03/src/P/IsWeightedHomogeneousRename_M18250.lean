import P.WeightMapDomain_M22378
import P.IsWeightedHomogeneousPderiv_M86456
import P.BinaryWeightEqSum_M62534

noncomputable section
namespace w_arith.D
open Polynomial

section Rename
variable {σ τ : Type}

theorem is_weighted_homogeneous_rename {R M : Type} [CommRing R] [AddCommMonoid M] {w : τ → M} {f : σ → τ}
    {φ : MvPolynomial σ R} {m : M} (h : φ.IsWeightedHomogeneous (w ∘ f) m) :
    (MvPolynomial.rename f φ).IsWeightedHomogeneous w m := by
  intro d hd
  by_contra eva_108
  apply hd
  apply MvPolynomial.coeff_rename_eq_zero
  intro u hu
  by_contra hu0
  exact eva_108 (by rw [← hu, weight_map_domain_2]; exact h hu0)

end Rename

section Level
variable {K : Type} [Field K]

theorem injective_pair_zero : Function.Injective fun j : Fin 3 => (j, (0 : Fin 2)) := fun _ _ e => congrArg Prod.fst e

theorem block_matrix_weighted_homogeneous {a p : ℕ} {h : MvPolynomial (Fin 3) K} {e : ℤ}
    (hh : h.IsWeightedHomogeneous (fun j => (analytic_tensor_entry a j : ℤ)) e) :
    (block_matrix_eval K h).IsWeightedHomogeneous (fun v => (exponent_table a p v : ℤ)) e :=
  is_weighted_homogeneous_rename (f := fun j : Fin 3 => (j, (0 : Fin 2))) (by
    convert hh using 2 with j
    simp [exponent_table])

theorem pderiv_block_eval_left (h : MvPolynomial (Fin 3) K) (i : Fin 3) :
    MvPolynomial.pderiv (i, (0 : Fin 2)) (block_matrix_eval K h) = block_matrix_eval K (MvPolynomial.pderiv i h) :=
  MvPolynomial.pderiv_rename injective_pair_zero i h

theorem pderiv_block_eval_right (h : MvPolynomial (Fin 3) K) (i : Fin 3) :
    MvPolynomial.pderiv (i, (1 : Fin 2)) (block_matrix_eval K h) = 0 := by
  refine MvPolynomial.induction_on (motive := fun h => MvPolynomial.pderiv (i, (1 : Fin 2)) (block_matrix_eval K h) = 0) h
    ?_ ?_ ?_
  · intro c
    simp [block_matrix_eval]
  · intro f g hf hg
    rw [map_add, map_add, hf, hg, add_zero]
  · intro f j hf
    rw [map_mul, Derivation.leibniz, hf]
    simp [block_matrix_eval, MvPolynomial.pderiv_X]

theorem pderiv_pow_char_eq_zero (p : ℕ) [CharP K p] (v : Fin 3 × Fin 2) (u : block_matrix_data K) :
    MvPolynomial.pderiv v (u ^ p) = 0 := by
  rw [Derivation.leibniz_pow, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]

theorem block_eval_pderiv (p : ℕ) (h : MvPolynomial (Fin 3) K) : block_derivation p K (block_matrix_eval K h) = block_matrix_eval K (MvPolynomial.pderiv 1 h) := by
  rw [block_derivation_eq_pderiv_sub, pderiv_block_eval_left, pderiv_block_eval_right, mul_zero, sub_zero]

theorem block_derivation_of_partial_identity (p : ℕ) [CharP K p] (f C0 : MvPolynomial (Fin 3) K)
    (h_loc_9808 : ∀ j, MvPolynomial.pderiv j C0 = MvPolynomial.pderiv j f ^ p * MvPolynomial.X j ^ (p - 1) -
      f ^ (p - 1) * MvPolynomial.pderiv j f) :
    block_derivation p K (∑ j, block_matrix_eval K (MvPolynomial.pderiv j f ^ p) * MvPolynomial.X (j, 1) + block_matrix_eval K C0) =
      -(block_matrix_eval K f ^ (p - 1) * block_derivation p K (block_matrix_eval K f)) := by
  rw [block_eval_pderiv, block_derivation_eq_pderiv_sub]
  simp only [map_add, Derivation.leibniz, pderiv_block_eval_left, pderiv_block_eval_right, h_loc_9808, map_pow,
    MvPolynomial.pderiv_X, Fin.sum_univ_three, smul_eq_mul, map_sub, map_mul, pderiv_pow_char_eq_zero]
  simp [block_matrix_eval]
  ring
end Level

section Point
variable {K : Type} [Field K]

theorem is_homogeneous_coeff_derivative {a N : ℕ} {G : (OrthogonalTripotentDecomposition K)[X]} (hG : CommonFormallyEtaleHypersurfaceChart a N G) (i : ℕ) :
    ((derivative G).coeff i).IsHomogeneous (a * (N - 1) - a * i) := by
  rw [coeff_derivative]
  by_cases hi : i + 1 ≤ N
  · have h := hG.hom (i + 1) hi
    have he : a * (N - (i + 1)) = a * (N - 1) - a * i := by
      rw [show N - (i + 1) = N - 1 - i by omega, Nat.mul_sub]
    rw [he] at h
    have hc : ((i : OrthogonalTripotentDecomposition K) + 1) = MvPolynomial.C ((i : K) + 1) := by
      rw [map_add, map_one, map_natCast]
    rw [hc]
    simpa using h.mul (MvPolynomial.isHomogeneous_C (Fin 2) ((i : K) + 1))
  · rw [coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega), zero_mul]
    exact MvPolynomial.isHomogeneous_zero _ _ _

theorem derivative_coeff_zero_of_weight_lt {a N : ℕ} {G : (OrthogonalTripotentDecomposition K)[X]} (hG : CommonFormallyEtaleHypersurfaceChart a N G) (i : ℕ)
    (hi : a * (N - 1) < a * i) : (derivative G).coeff i = 0 := by
  rw [coeff_derivative, coeff_eq_zero_of_natDegree_lt, zero_mul]
  rw [hG.deg]
  by_contra h
  exact absurd hi (not_lt.2 (Nat.mul_le_mul_left a (by omega)))

theorem eval_binary_homogeneous {φ : MvPolynomial (Fin 2) K} {n : ℕ} (hφ : φ.IsHomogeneous n) {x0 : K}
    (hx : x0 ≠ 0) (z0 : K) :
    MvPolynomial.eval ![x0, z0] φ = x0 ^ n * MvPolynomial.eval ![1, z0 / x0] φ := by
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have h : d 0 + d 1 = n := (binary_weight_eq_sum d).symm.trans (hφ (MvPolynomial.mem_support_iff.1 hd))
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, one_pow, one_mul,
    div_pow]
  rw [← h, pow_add]
  field_simp

theorem eval_weighted_homogeneous_chart {H : (OrthogonalTripotentDecomposition K)[X]} {a w : ℕ}
    (hH : ∀ i, H.coeff i ≠ 0 → (H.coeff i).IsHomogeneous (w - a * i) ∧ a * i ≤ w) {x0 : K} (hx : x0 ≠ 0)
    (z0 s0 : K) :
    H.eval₂ (MvPolynomial.eval ![x0, z0]) (x0 ^ a * s0) =
      x0 ^ w * H.eval₂ (MvPolynomial.eval ![1, z0 / x0]) s0 := by
  rw [Polynomial.eval₂_eq_sum, Polynomial.eval₂_eq_sum, Polynomial.sum_def, Polynomial.sum_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  obtain ⟨hh, hle⟩ := hH i (Polynomial.mem_support_iff.1 hi)
  have hw : x0 ^ w = x0 ^ (w - a * i) * x0 ^ (a * i) := by rw [← pow_add, Nat.sub_add_cancel hle]
  rw [eval_binary_homogeneous hh hx, hw, mul_pow, ← pow_mul]
  ring

theorem eval_comp_dehomogenization (t0 : K) :
    (Polynomial.evalRingHom t0).comp (MvPolynomial.aeval ![(1 : K[X]), (Polynomial.X : K[X])]).toRingHom =
      MvPolynomial.eval ![1, t0] := by
  refine MvPolynomial.ringHom_ext (fun c => by simp) fun i => ?_
  fin_cases i <;> simp

theorem eval_dehomogenization (Δ : OrthogonalTripotentDecomposition K) (t0 : K) : (tripotent_polynomial_2 Δ).eval t0 = MvPolynomial.eval ![1, t0] Δ :=
  DFunLike.congr_fun (eval_comp_dehomogenization t0) Δ

theorem eval_dehomogenized_section (H : (OrthogonalTripotentDecomposition K)[X]) (t0 s0 : K) :
    aeval_section_eq_inv_smul (dehomogenize_ne_zero_of_is_homogeneous H) t0 s0 = H.eval₂ (MvPolynomial.eval ![1, t0]) s0 := by
  rw [aeval_section_eq_inv_smul, dehomogenize_ne_zero_of_is_homogeneous, Polynomial.eval_map, ← Polynomial.coe_evalRingHom, Polynomial.hom_eval₂,
    eval_comp_dehomogenization, Polynomial.coe_evalRingHom, Polynomial.eval_C]

theorem eval_block_trivariate (ξ : Fin 3 × Fin 2 → K) (H : (OrthogonalTripotentDecomposition K)[X]) :
    MvPolynomial.eval ξ (block_matrix_eval K (to_trivariate_polynomial H)) = H.eval₂ (MvPolynomial.eval ![ξ (0, 0), ξ (2, 0)]) (ξ (1, 0)) := by
  rw [block_matrix_eval, MvPolynomial.eval_rename, to_trivariate_polynomial, Polynomial.hom_eval₂]
  congr 1
  · refine RingHom.ext fun c => ?_
    simp only [RingHom.coe_comp, Function.comp_apply, MvPolynomial.coe_eval₂Hom, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, MvPolynomial.eval_rename]
    rw [show ((ξ ∘ fun j : Fin 3 => (j, (0 : Fin 2))) ∘ ![(0 : Fin 3), 2]) = ![ξ (0, 0), ξ (2, 0)] from by
      funext i; fin_cases i <;> rfl]
  · simp

theorem partial_middle_rename_eq_zero (c : OrthogonalTripotentDecomposition K) : MvPolynomial.pderiv (1 : Fin 3) (MvPolynomial.rename ![(0 : Fin 3), 2] c) = 0 := by
  refine MvPolynomial.induction_on (motive := fun c => MvPolynomial.pderiv (1 : Fin 3)
    (MvPolynomial.rename ![(0 : Fin 3), 2] c) = 0) c ?_ ?_ ?_
  · intro c
    simp
  · intro f g hf hg
    rw [map_add, map_add, hf, hg, add_zero]
  · intro f j hf
    rw [map_mul, Derivation.leibniz, hf]
    fin_cases j <;> simp [MvPolynomial.pderiv_X, Pi.single_apply]

theorem partial_middle_trivariate_polynomial (H : (OrthogonalTripotentDecomposition K)[X]) : MvPolynomial.pderiv (1 : Fin 3) (to_trivariate_polynomial H) = to_trivariate_polynomial (derivative H) := by
  induction H using Polynomial.induction_on' with
  | add f g hf hg =>
    simp only [to_trivariate_polynomial, Polynomial.eval₂_add, map_add, derivative_add] at hf hg ⊢
    rw [hf, hg]
  | monomial n c =>
    rw [to_trivariate_polynomial, to_trivariate_polynomial, Polynomial.eval₂_monomial, derivative_monomial, Polynomial.eval₂_monomial, Derivation.leibniz]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, partial_middle_rename_eq_zero, smul_zero, add_zero,
      Derivation.leibniz_pow, MvPolynomial.pderiv_X, map_mul, map_natCast]
    simp
    ring
end Point

theorem exists_bounded_degree_rename : scalar_tower_polynomial_relation_condition := by
  intro p _ K _ _ a N chart_arithmetic_condition C0 b ξ h_le_8207 hhom h_loc_19655 h_loc_15054
  obtain ⟨α, β, lam, hD⟩ := h_le_8207.data
  have hN : 1 ≤ N := by have := hD.N2; omega
  have log_height_nat_cast_le_finrank_mul := map_to_trivariate (witt_constant_coeff_1 (p := p) (K := K)) chart_arithmetic_condition
  have hf : (MvPolynomial.map witt_constant_coeff_1 (to_trivariate_polynomial chart_arithmetic_condition)).IsWeightedHomogeneous (fun j => (analytic_tensor_entry a j : ℤ)) ((a * N : ℕ) : ℤ) := by
    refine (weighted_homogeneous_int_cast_iff_1 _ _ _).2 fun d hd => hhom ?_
    rw [MvPolynomial.coeff_map] at hd
    exact fun h => hd (by rw [h, map_zero])
  have h_loc_20772 : witt_polynomial_component p K chart_arithmetic_condition 1 = ∑ j, block_matrix_eval K (MvPolynomial.pderiv j (MvPolynomial.map witt_constant_coeff_1 (to_trivariate_polynomial chart_arithmetic_condition)) ^ p) *
      MvPolynomial.X (j, 1) + block_matrix_eval K C0 := h_le_8207.tez_100
  have h1 : (analytic_tensor_entry a 1 : ℤ) = a := by simp [analytic_tensor_entry]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [← log_height_nat_cast_le_finrank_mul, h_loc_20772]
    exact block_derivation_of_partial_identity p _ C0 h_le_8207.bounded_relation_complexity_of_projection
  · rw [← log_height_nat_cast_le_finrank_mul, block_eval_pderiv, ← weighted_homogeneous_int_cast_iff_1]
    have h := block_matrix_weighted_homogeneous (p := p) (is_weighted_homogeneous_pderiv hf 1)
    convert h using 1
    rw [h1, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hN]
    ring
  · rw [← log_height_nat_cast_le_finrank_mul, ← weighted_homogeneous_int_cast_iff_1]
    exact block_matrix_weighted_homogeneous hf
  · rw [h_loc_20772, ← weighted_homogeneous_int_cast_iff_1]
    refine MvPolynomial.IsWeightedHomogeneous.add (weighted_homogeneous_sum_2 _ _ fun j _ => ?_) ?_
    · have h := (block_matrix_weighted_homogeneous (p := p) ((is_weighted_homogeneous_pderiv hf j).pow p)).mul
        (MvPolynomial.isWeightedHomogeneous_X K (fun v => (exponent_table a p v : ℤ)) (j, 1))
      convert h using 1
      simp [exponent_table]
      ring
    · exact block_matrix_weighted_homogeneous ((weighted_homogeneous_int_cast_iff_1 _ _ _).2 h_le_8207.hom)
  · intro h0 hx hΔ
    have hG := hD.form
    have hxa : ξ (0, 0) ^ a ≠ 0 := pow_ne_zero _ hx
    have hy : ξ (1, 0) = ξ (0, 0) ^ a * (ξ (1, 0) / ξ (0, 0) ^ a) := by field_simp
    have combine_polynomial_atlases : ∀ i, (chart_arithmetic_condition.map (MvPolynomial.map witt_constant_coeff_1)).coeff i ≠ 0 →
        ((chart_arithmetic_condition.map (MvPolynomial.map witt_constant_coeff_1)).coeff i).IsHomogeneous (a * N - a * i) ∧ a * i ≤ a * N := by
      intro i hi
      have nonnegative_scale_3 : i ≤ N := by
        by_contra h
        exact hi (coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega))
      refine ⟨?_, Nat.mul_le_mul_left a nonnegative_scale_3⟩
      rw [← Nat.mul_sub]
      exact hG.hom i nonnegative_scale_3
    have h_ne_zero_817 : ∀ i, (derivative (chart_arithmetic_condition.map (MvPolynomial.map witt_constant_coeff_1))).coeff i ≠ 0 →
        ((derivative (chart_arithmetic_condition.map (MvPolynomial.map witt_constant_coeff_1))).coeff i).IsHomogeneous (a * (N - 1) - a * i) ∧
          a * i ≤ a * (N - 1) :=
      fun i hi => ⟨is_homogeneous_coeff_derivative hG i, not_lt.1 fun h => hi (derivative_coeff_zero_of_weight_lt hG i h)⟩
    have hat : aeval_section_eq_inv_smul (dehomogenize_ne_zero_of_is_homogeneous (chart_arithmetic_condition.map (MvPolynomial.map witt_constant_coeff_1))) (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) = 0 := by
      rw [eval_block_trivariate, hy, eval_weighted_homogeneous_chart combine_polynomial_atlases hx] at h0
      rw [eval_dehomogenized_section]
      exact (mul_eq_zero.1 h0).resolve_left (pow_ne_zero _ hx)
    have hd : (tripotent_polynomial_2 (exists_residue_specialization (chart_arithmetic_condition.map (MvPolynomial.map witt_constant_coeff_1)) (derivative (chart_arithmetic_condition.map (MvPolynomial.map witt_constant_coeff_1))))).eval
        (ξ (2, 0) / ξ (0, 0)) ≠ 0 := by
      rw [eval_dehomogenization]
      rw [eval_binary_homogeneous h_loc_15054 hx] at hΔ
      exact right_ne_zero_of_mul hΔ
    refine ⟨hat, hd, ?_⟩
    rw [block_eval_pderiv, partial_middle_trivariate_polynomial, eval_block_trivariate, hy, eval_weighted_homogeneous_chart h_ne_zero_817 hx]
    refine mul_ne_zero (pow_ne_zero _ hx) ?_
    rw [← eval_dehomogenized_section, dehomogenize_ne_zero_of_is_homogeneous, ← Polynomial.derivative_map, ← dehomogenize_ne_zero_of_is_homogeneous]
    obtain ⟨q, hq⟩ := h_loc_19655.hb
    have hE := congrArg (fun u : K[X][X] => aeval_section_eq_inv_smul u (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a)) hq
    simp only [aeval_section_eq_inv_smul, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C] at hE hat ⊢
    rw [hat, zero_mul] at hE
    intro h
    rw [h, mul_zero, sub_zero] at hE
    exact hd hE

end w_arith.D
