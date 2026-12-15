import P.WeightMapDomain_M36808
import P.PrimeDerivationEq_M96017
import P.DerivativeCoeffEqZeroOfLe_M55147
import P.BinaryWeightEqSum_M98036

noncomputable section
namespace ExplicitBounds_1.Curves_1
open Polynomial

section Level
variable {K : Type} [Field K]

private theorem is_weighted_homogeneous_rename {σ τ R M : Type} [CommRing R] [AddCommMonoid M]
    {w : τ → M} {f : σ → τ} {φ : MvPolynomial σ R} {m : M}
    (h : φ.IsWeightedHomogeneous (w ∘ f) m) :
    (MvPolynomial.rename f φ).IsWeightedHomogeneous w m := by
  intro d hd
  by_contra eva_108
  refine hd (MvPolynomial.coeff_rename_eq_zero _ _ _ fun u hu => ?_)
  by_contra hu0
  exact eva_108 (by rw [← hu, weight_map_domain_2]; exact h hu0)

private theorem constant_atlas_weighted_homogeneous {a p : ℕ} {h : MvPolynomial (Fin 3) K} {e : ℤ}
    (hh : h.IsWeightedHomogeneous (fun j => (ternary_exponent a j : ℤ)) e) :
    (constant_degree_atlas K h).IsWeightedHomogeneous (fun v => (exponent_table_1 a p v : ℤ)) e := by
  have hw : (fun v => (exponent_table_1 a p v : ℤ)) ∘ (fun j : Fin 3 => (j, (0 : Fin 2))) =
      fun j => (ternary_exponent a j : ℤ) := by
    funext j
    simp [exponent_table_1]
  exact is_weighted_homogeneous_rename (hw ▸ hh)

private theorem pderiv_constant_atlas_first (h : MvPolynomial (Fin 3) K) (i : Fin 3) :
    MvPolynomial.pderiv (i, (0 : Fin 2)) (constant_degree_atlas K h) =
      constant_degree_atlas K (MvPolynomial.pderiv i h) := by
  unfold constant_degree_atlas
  exact MvPolynomial.pderiv_rename (f := fun j : Fin 3 => (j, (0 : Fin 2)))
    (fun _ _ e => congrArg Prod.fst e) i h

private theorem pderiv_constant_atlas_second_eq_zero (h : MvPolynomial (Fin 3) K) (i : Fin 3) :
    MvPolynomial.pderiv (i, (1 : Fin 2)) (constant_degree_atlas K h) = 0 := by
  induction h using MvPolynomial.induction_on with
  | C c => simp [constant_degree_atlas]
  | add f g hf hg => rw [map_add, map_add, hf, hg, add_zero]
  | mul_X f j hf => simp [constant_degree_atlas, Derivation.leibniz, hf, MvPolynomial.pderiv_X] at hf ⊢

private theorem prime_derivation_constant_atlas (p : ℕ) (h : MvPolynomial (Fin 3) K) :
    prime_derivation p K (constant_degree_atlas K h) = constant_degree_atlas K (MvPolynomial.pderiv 1 h) := by
  rw [prime_derivation_eq, pderiv_constant_atlas_first, pderiv_constant_atlas_second_eq_zero, mul_zero, sub_zero]

private theorem prime_derivation_sum_identity (p : ℕ) [CharP K p] (f C0 : MvPolynomial (Fin 3) K)
    (h_loc_9808 : ∀ j, MvPolynomial.pderiv j C0 = MvPolynomial.pderiv j f ^ p * MvPolynomial.X j ^ (p - 1)
      - f ^ (p - 1) * MvPolynomial.pderiv j f) :
    prime_derivation p K (∑ j, constant_degree_atlas K (MvPolynomial.pderiv j f ^ p) * MvPolynomial.X (j, 1) +
      constant_degree_atlas K C0) = -(constant_degree_atlas K f ^ (p - 1) * prime_derivation p K (constant_degree_atlas K f)) := by
  have ten_101 (u : polynomial_algebra K) (v) : MvPolynomial.pderiv v (u ^ p) = 0 := by
    rw [Derivation.leibniz_pow, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]
  rw [prime_derivation_constant_atlas, prime_derivation_eq]
  simp only [map_add, Derivation.leibniz, pderiv_constant_atlas_first, pderiv_constant_atlas_second_eq_zero, h_loc_9808,
    map_pow, MvPolynomial.pderiv_X, Fin.sum_univ_three, smul_eq_mul, map_sub, map_mul, ten_101]
  simp [constant_degree_atlas]
  ring

end Level

section Point
variable {K : Type} [Field K]

theorem derivative_coeff_eq_zero_of_weight_lt {a N : ℕ} {G : (w_arith.D.OrthogonalTripotentDecomposition K)[X]}
    (hG : w_arith.D.CommonFormallyEtaleHypersurfaceChart a N G) (i : ℕ)
    (hi : a * (N - 1) < a * i) : (derivative G).coeff i = 0 :=
  derivative_coeff_eq_zero_of_le hG hi

private theorem homogeneous_eval_dehomogenize {φ : w_arith.D.OrthogonalTripotentDecomposition K} {n : ℕ} (hφ : φ.IsHomogeneous n)
    {x0 : K} (hx : x0 ≠ 0) (z0 : K) :
    MvPolynomial.eval ![x0, z0] φ = x0 ^ n * MvPolynomial.eval ![1, z0 / x0] φ := by
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have h : d 0 + d 1 = n :=
    (binary_weight_eq_sum d).symm.trans <| hφ <| MvPolynomial.mem_support_iff.1 hd
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, one_mul,
    div_pow]
  rw [← h, pow_add]
  field_simp

private theorem weighted_eval_dehomogenize {H : (w_arith.D.OrthogonalTripotentDecomposition K)[X]} {a w : ℕ}
    (hH : ∀ i, H.coeff i ≠ 0 → (H.coeff i).IsHomogeneous (w - a * i) ∧ a * i ≤ w) {x0 : K}
    (hx : x0 ≠ 0) (z0 s0 : K) :
    H.eval₂ (MvPolynomial.eval ![x0, z0]) (x0 ^ a * s0) =
      x0 ^ w * H.eval₂ (MvPolynomial.eval ![1, z0 / x0]) s0 := by
  rw [eval₂_eq_sum, eval₂_eq_sum, sum_def, sum_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  obtain ⟨hh, hle⟩ := hH i (mem_support_iff.1 hi)
  rw [homogeneous_eval_dehomogenize hh hx, ← Nat.sub_add_cancel hle, pow_add, mul_pow, ← pow_mul,
    Nat.add_sub_cancel]
  ring

private theorem eval_comp_dehomogenization_1 (t0 : K) :
    (evalRingHom t0).comp (MvPolynomial.aeval ![(1 : K[X]), (X : K[X])]).toRingHom =
      MvPolynomial.eval ![1, t0] :=
  MvPolynomial.ringHom_ext (fun c => by simp) fun i => by fin_cases i <;> simp

theorem eval_tripotent_polynomial (Δ : w_arith.D.OrthogonalTripotentDecomposition K) (t0 : K) : (tripotent_polynomial Δ).eval t0
    = MvPolynomial.eval ![1, t0] Δ :=
  DFunLike.congr_fun (eval_comp_dehomogenization_1 t0) Δ

private theorem eval_atlas_endomorphism (H : (w_arith.D.OrthogonalTripotentDecomposition K)[X]) (t0 s0 : K) :
    bivariate_eval (atlas_endomorphism H) t0 s0 = H.eval₂ (MvPolynomial.eval ![1, t0]) s0 := by
  rw [bivariate_eval, atlas_endomorphism, eval_map, ← coe_evalRingHom, hom_eval₂, eval_comp_dehomogenization_1,
    coe_evalRingHom, eval_C]

private theorem eval_bivariate_specialization (ξ : Fin 3 × Fin 2 → K) (H : (w_arith.D.OrthogonalTripotentDecomposition K)[X]) :
    MvPolynomial.eval ξ (constant_degree_atlas K (flatten_trivariate H)) =
      H.eval₂ (MvPolynomial.eval ![ξ (0, 0), ξ (2, 0)]) (ξ (1, 0)) := by
  rw [constant_degree_atlas, MvPolynomial.eval_rename, flatten_trivariate, hom_eval₂]
  congr 1
  · refine RingHom.ext fun c => ?_
    simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      MvPolynomial.eval_rename]
    rw [show (ξ ∘ fun j : Fin 3 => (j, (0 : Fin 2))) ∘ ![(0 : Fin 3), 2] = ![ξ (0, 0), ξ (2, 0)]
      from funext fun i => by fin_cases i <;> rfl]
  · simp

private theorem pderiv_rename_skip_middle (c : w_arith.D.OrthogonalTripotentDecomposition K) :
    MvPolynomial.pderiv (1 : Fin 3) (MvPolynomial.rename ![(0 : Fin 3), 2] c) = 0 := by
  induction c using MvPolynomial.induction_on with
  | C c => simp
  | add f g hf hg => rw [map_add, map_add, hf, hg, add_zero]
  | mul_X f j hf =>
    rw [map_mul, Derivation.leibniz, hf]
    fin_cases j <;> simp [MvPolynomial.pderiv_X]

private theorem pderiv_flatten_trivariate (H : (w_arith.D.OrthogonalTripotentDecomposition K)[X]) :
    MvPolynomial.pderiv (1 : Fin 3) (flatten_trivariate H) = flatten_trivariate (derivative H) := by
  induction H using Polynomial.induction_on' with
  | add f g hf hg =>
    simp only [flatten_trivariate, eval₂_add, map_add] at hf hg ⊢
    rw [hf, hg]
  | monomial n c =>
    rw [flatten_trivariate, flatten_trivariate, eval₂_monomial, derivative_monomial, eval₂_monomial,
      Derivation.leibniz]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, pderiv_rename_skip_middle, smul_zero, add_zero,
      Derivation.leibniz_pow, MvPolynomial.pderiv_X, map_mul, map_natCast]
    simp
    ring

end Point

theorem flatten_witness_relation {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {a N : ℕ}
    {chart_arithmetic_condition : (MvPolynomial (Fin 2) (WittVector p K))[X]} {C0 : MvPolynomial (Fin 3) K} {b : K[X][X]}
    (hL : WittPolynomialWitness_2 p K a N chart_arithmetic_condition C0)
    (hw : (flatten_trivariate chart_arithmetic_condition).IsWeightedHomogeneous (ternary_exponent a) (a * N))
    (hA : MonicDegreeHypotheses p a N (atlas_endomorphism (chart_arithmetic_condition.map (MvPolynomial.map witt_constant_coeff))) b
      (ternary_to_bivariate C0)
      (tripotent_polynomial (w_arith.D.exists_residue_specialization (chart_arithmetic_condition.map (MvPolynomial.map witt_constant_coeff)) (derivative
        (chart_arithmetic_condition.map (MvPolynomial.map witt_constant_coeff))))))
    (hΔ : (w_arith.D.exists_residue_specialization (chart_arithmetic_condition.map (MvPolynomial.map witt_constant_coeff)) (derivative (chart_arithmetic_condition.map
      (MvPolynomial.map witt_constant_coeff)))).IsHomogeneous (a * N * (N - 1)))
    (ξ : Fin 3 × Fin 2 → K) :
    prime_derivation p K (witt_polynomial_component_1 p K chart_arithmetic_condition 1) = -(constant_degree_atlas K (flatten_trivariate (chart_arithmetic_condition.map
      (MvPolynomial.map witt_constant_coeff))) ^ (p - 1) *
      prime_derivation p K (constant_degree_atlas K (flatten_trivariate (chart_arithmetic_condition.map (MvPolynomial.map witt_constant_coeff))))) ∧
    (prime_derivation p K (constant_degree_atlas K (flatten_trivariate (chart_arithmetic_condition.map
      (MvPolynomial.map witt_constant_coeff))))).IsWeightedHomogeneous
      (exponent_table_1 a p) (a * (N - 1)) ∧
    (constant_degree_atlas K (flatten_trivariate (chart_arithmetic_condition.map
      (MvPolynomial.map witt_constant_coeff)))).IsWeightedHomogeneous (exponent_table_1 a p) (a * N) ∧
    (witt_polynomial_component_1 p K chart_arithmetic_condition 1).IsWeightedHomogeneous (exponent_table_1 a p) (p * (a * N)) ∧
    (MvPolynomial.eval ξ (constant_degree_atlas K (flatten_trivariate (chart_arithmetic_condition.map
      (MvPolynomial.map witt_constant_coeff)))) = 0 → ξ (0, 0) ≠ 0 →
      MvPolynomial.eval ![ξ (0, 0), ξ (2, 0)] (w_arith.D.exists_residue_specialization (chart_arithmetic_condition.map
        (MvPolynomial.map witt_constant_coeff)) (derivative (chart_arithmetic_condition.map (MvPolynomial.map witt_constant_coeff))))
          ≠ 0 →
      bivariate_eval (atlas_endomorphism (chart_arithmetic_condition.map (MvPolynomial.map witt_constant_coeff))) (ξ (2, 0) / ξ (0, 0)) (ξ
        (1, 0) / ξ (0, 0) ^ a) = 0 ∧
      (tripotent_polynomial (w_arith.D.exists_residue_specialization (chart_arithmetic_condition.map (MvPolynomial.map witt_constant_coeff)) (derivative
        (chart_arithmetic_condition.map (MvPolynomial.map witt_constant_coeff))))).eval (ξ (2, 0) / ξ (0, 0)) ≠ 0 ∧
      MvPolynomial.eval ξ (prime_derivation p K (constant_degree_atlas K (flatten_trivariate (chart_arithmetic_condition.map
        (MvPolynomial.map witt_constant_coeff))))) ≠ 0) := by
  set G := chart_arithmetic_condition.map (MvPolynomial.map witt_constant_coeff)
  obtain ⟨_, _, _, hD⟩ := hL.exists_orthogonal_tripotent_decomposition
  have hN : 1 ≤ N := by have := hD.two_le; omega
  have hG := hD.singular_etale_chart_2
  have log_height_nat_cast_le_finrank_mul := map_flatten_trivariate (witt_constant_coeff (p := p) (K := K)) chart_arithmetic_condition
  have hf : (MvPolynomial.map witt_constant_coeff (flatten_trivariate chart_arithmetic_condition)).IsWeightedHomogeneous
      (fun j => (ternary_exponent a j : ℤ)) ((a * N : ℕ) : ℤ) := by
    refine (weighted_homogeneous_int_cast_iff_1 _ _ _).2 fun d hd => hw ?_
    rw [MvPolynomial.coeff_map] at hd
    exact fun h => hd (by rw [h, map_zero])
  have polynomial_condition_6 : witt_polynomial_component_1 p K chart_arithmetic_condition 1 = ∑ j, constant_degree_atlas K (MvPolynomial.pderiv j
      (MvPolynomial.map witt_constant_coeff (flatten_trivariate chart_arithmetic_condition)) ^ p) * MvPolynomial.X (j, 1) +
      constant_degree_atlas K C0 := hL.witt_eval
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [← log_height_nat_cast_le_finrank_mul, polynomial_condition_6]
    exact prime_derivation_sum_identity p _ C0 hL.pderiv_eq
  · rw [← log_height_nat_cast_le_finrank_mul, prime_derivation_constant_atlas, ← weighted_homogeneous_int_cast_iff_1]
    convert constant_atlas_weighted_homogeneous (p := p) (is_weighted_homogeneous_pderiv hf 1) using 1
    simp [ternary_exponent, Nat.cast_sub hN]
    ring
  · rw [← log_height_nat_cast_le_finrank_mul, ← weighted_homogeneous_int_cast_iff_1]
    exact constant_atlas_weighted_homogeneous hf
  · rw [polynomial_condition_6, ← weighted_homogeneous_int_cast_iff_1]
    refine (weighted_homogeneous_sum_2 _ _ fun j _ => ?_).add
      (constant_atlas_weighted_homogeneous ((weighted_homogeneous_int_cast_iff_1 _ _ _).2
        hL.is_weighted_homogeneous_of_mem))
    convert (constant_atlas_weighted_homogeneous (p := p)
      ((is_weighted_homogeneous_pderiv hf j).pow p)).mul
      (MvPolynomial.isWeightedHomogeneous_X K (fun v => (exponent_table_1 a p v : ℤ)) (j, 1))
      using 1
    simp [exponent_table_1]
    ring
  · intro h0 hx h_ne_zero_285
    have hy : ξ (1, 0) = ξ (0, 0) ^ a * (ξ (1, 0) / ξ (0, 0) ^ a) := by field_simp
    have combine_polynomial_atlases : ∀ i, G.coeff i ≠ 0 → (G.coeff i).IsHomogeneous (a * N - a * i) ∧ a * i ≤ a * N := by
      intro i hi
      have nonnegative_scale_3 : i ≤ N := by
        by_contra h
        exact hi (coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega))
      exact ⟨Nat.mul_sub a N i ▸ hG.hom i nonnegative_scale_3, Nat.mul_le_mul_left a nonnegative_scale_3⟩
    have h_ne_zero_817 : ∀ i, (derivative G).coeff i ≠ 0 →
        ((derivative G).coeff i).IsHomogeneous (a * (N - 1) - a * i) ∧ a * i ≤ a * (N - 1) :=
      fun i hi => ⟨derivative_coeff_homogeneous_1 hG i,
        not_lt.1 fun h => hi (derivative_coeff_eq_zero_of_le hG h)⟩
    have hat : bivariate_eval (atlas_endomorphism G) (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) = 0 := by
      rw [eval_bivariate_specialization, hy, weighted_eval_dehomogenize combine_polynomial_atlases hx] at h0
      rw [eval_atlas_endomorphism]
      exact (mul_eq_zero.1 h0).resolve_left (pow_ne_zero _ hx)
    have hd : (tripotent_polynomial (w_arith.D.exists_residue_specialization G (derivative G))).eval
        (ξ (2, 0) / ξ (0, 0)) ≠ 0 := by
      rw [eval_tripotent_polynomial]
      rw [homogeneous_eval_dehomogenize hΔ hx] at h_ne_zero_285
      exact right_ne_zero_of_mul h_ne_zero_285
    refine ⟨hat, hd, ?_⟩
    rw [prime_derivation_constant_atlas, pderiv_flatten_trivariate, eval_bivariate_specialization, hy,
      weighted_eval_dehomogenize h_ne_zero_817 hx]
    refine mul_ne_zero (pow_ne_zero _ hx) ?_
    rw [← eval_atlas_endomorphism, atlas_endomorphism, ← derivative_map, ← atlas_endomorphism]
    obtain ⟨q, hq⟩ := hA.dvd_const_sub_mul_derivative
    have hE := congrArg (fun u : K[X][X] => bivariate_eval u (ξ (2, 0) / ξ (0, 0))
      (ξ (1, 0) / ξ (0, 0) ^ a)) hq
    simp only [bivariate_eval, eval_sub, eval_mul, eval_C] at hE hat ⊢
    rw [hat, zero_mul] at hE
    intro h
    rw [h, mul_zero, sub_zero] at hE
    exact hd hE

end ExplicitBounds_1.Curves_1
