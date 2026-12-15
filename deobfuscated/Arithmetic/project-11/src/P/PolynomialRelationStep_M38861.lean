import P.PolynomialLiftDecomposition_M83091
import P.HeightOneMulOfValuationLeOne_M31080
import P.CoeffBivariateTransform_M01870

noncomputable section
namespace ExplicitBounds_1.Curves_1
open Polynomial

section
variable {K : Type} [Field K]

private theorem bivariate_eval_mod_monic {G : K[X][X]} {t0 s0 : K} (h0 : bivariate_eval G t0 s0 = 0)
    (u : K[X][X]) : bivariate_eval (u %ₘ G) t0 s0 = bivariate_eval u t0 s0 := by
  conv_rhs => rw [← modByMonic_add_div u G]
  simp only [bivariate_eval, eval_add, eval_mul] at h0 ⊢
  rw [h0, zero_mul, add_zero]

private theorem prime_cutoff_bound.submodule_limit_model_mod_by_monic {p : ℕ} {G b c : K[X][X]} {Δ : K[X]}
    {q qs definable_chart_fiber_condition R R' : K[X][X]} (h : prime_cutoff_bound p G b c Δ q qs definable_chart_fiber_condition R R') :
    prime_cutoff_bound p G b c Δ q qs definable_chart_fiber_condition (R %ₘ G) (R' %ₘ G) := by
  constructor
  · convert dvd_sub h.1 (dvd_modByMonic_sub R G) using 1
    ring
  · convert dvd_sub h.2 (dvd_modByMonic_sub R' G) using 1
    ring

private theorem exists_coeffwise_division (h : K[X]) (u : K[X][X]) :
    ∃ m ρ : K[X][X], u = C h * m + ρ ∧ ∀ i, ρ.coeff i = u.coeff i % h := by
  classical
  have key (f : K[X] → K[X]) (hf : f 0 = 0) (i : ℕ) :
      (∑ j ∈ u.support, monomial j (f (u.coeff j))).coeff i = f (u.coeff i) := by
    simp only [finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq', mem_support_iff]
    split_ifs with hi
    · rfl
    · rw [not_not.mp hi, hf]
  refine ⟨∑ j ∈ u.support, monomial j (u.coeff j / h), _, ?_, key (· % h) (by simp)⟩
  ext1 i
  rw [coeff_add, coeff_C_mul, key (· / h) (by simp), key (· % h) (by simp)]
  exact (EuclideanDomain.div_add_mod _ _).symm

private theorem ideal_condition_of_coeff_remainders {a N : ℕ} {h : K[X]} (hh : h ≠ 0) {u ρ : K[X][X]}
    (hu : u.natDegree < N) (hρ : ∀ i, ρ.coeff i = u.coeff i % h) :
    iterated_polynomial_condition_1 a (h.natDegree + a * N - a - 1) ρ := by
  intro i hi
  have hui : u.coeff i ≠ 0 := fun h0 => hi (by rw [hρ, h0, EuclideanDomain.zero_mod])
  have nonnegative_scale_3 : (i : ℤ) + 1 ≤ N := by exact_mod_cast (le_natDegree_of_ne_zero hui).trans_lt hu
  have exists_weighted_homogeneous_monic_relation : ((ρ.coeff i).natDegree : ℤ) + 1 ≤ h.natDegree := by
    exact_mod_cast natDegree_lt_natDegree hi (hρ i ▸ degree_mod_lt _ hh)
  nlinarith [mul_le_mul_of_nonneg_left nonnegative_scale_3 (Int.natCast_nonneg a)]

private theorem exists_mul_eq_norm {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [Module.Free R S] [Module.Finite R S] (x : S) :
    ∃ y : S, x * y = algebraMap R S (Algebra.norm R x) := by
  classical
  let b := Module.Free.chooseBasis R S
  set χ := (Algebra.leftMulMatrix b x).charpoly
  have hχ : aeval x χ = 0 := by
    apply Algebra.leftMulMatrix_injective b
    rw [map_zero, ← Polynomial.aeval_algHom_apply, Matrix.aeval_self_charpoly]
  refine ⟨-((-1) ^ Fintype.card (Module.Free.ChooseBasisIndex R S) * aeval x χ.divX), ?_⟩
  have e := congrArg (aeval x) (X_mul_divX_add χ)
  rw [hχ, map_add, map_mul, aeval_X, aeval_C] at e
  rw [Algebra.norm_eq_matrix_det b, Matrix.det_eq_sign_charpoly_coeff]
  simp only [map_mul, map_pow, map_neg, map_one]
  linear_combination (-(-1 : S) ^ Fintype.card (Module.Free.ChooseBasisIndex R S)) * e

private theorem exists_nonzero_constant_bezout {G H : K[X][X]} (hG : G.Monic) (hirr : Irreducible G)
    (hH : ¬ G ∣ H) : ∃ h : K[X], h ≠ 0 ∧ ∃ finite_place_sum : K[X][X], G ∣ C h - H * finite_place_sum := by
  have : IsDomain (AdjoinRoot G) := AdjoinRoot.isDomain_of_prime hirr.prime
  let pb := AdjoinRoot.powerBasis' hG
  have : Module.Free K[X] (AdjoinRoot G) := Module.Free.of_basis pb.basis
  have : Module.Finite K[X] (AdjoinRoot G) := Module.Finite.of_basis pb.basis
  refine ⟨Algebra.norm K[X] (AdjoinRoot.mk G H), ?_, ?_⟩
  · rwa [Ne, Algebra.norm_eq_zero_iff, AdjoinRoot.mk_eq_zero]
  · obtain ⟨y, hy⟩ := exists_mul_eq_norm (R := K[X]) (AdjoinRoot.mk G H)
    obtain ⟨finite_place_sum, rfl⟩ := AdjoinRoot.mk_surjective y
    refine ⟨finite_place_sum, AdjoinRoot.mk_eq_mk.mp ?_⟩
    rw [map_mul, hy, AdjoinRoot.mk_C, AdjoinRoot.algebraMap_eq]

private theorem iterated_polynomial_condition_1.polynomial_relation_step {a N : ℕ} {G u : K[X][X]} {n : ℤ}
    (hu : iterated_polynomial_condition_1 a n u) (hG : iterated_polynomial_condition_1 a (a * N) G) :
    iterated_polynomial_condition_1 a (n + a * N - a - 1) (polynomial_relation_step G u) :=
  iterated_polynomial_condition_1.fg_adjoin_and_is_transcendence_basis ((hG.derivative_size_le_iterate.mul hu.polynomial_ideal_condition_transform).mono (by linarith))
    ((hG.polynomial_ideal_condition_transform.mul hu.derivative_size_le_iterate).mono (by linarith))

private theorem ideal_condition_mod_monic {a N : ℕ} {G Y Z : K[X][X]} {h : K[X]} {n : ℤ}
    (hG : G.Monic) (hN : G.natDegree = N) (hwG : iterated_polynomial_condition_1 a (a * N) G) (hh : h ≠ 0)
    (hd : G ∣ C h * Y - Z) (int_109 : iterated_polynomial_condition_1 a n Z) : iterated_polynomial_condition_1 a (n - h.natDegree) (Y %ₘ G) := by
  have e : C h * (Y %ₘ G) = Z %ₘ G := by
    rw [← smul_eq_C_mul, ← smul_modByMonic, smul_eq_C_mul]
    exact modByMonic_eq_of_dvd_sub hG hd
  have hw := (iterated_polynomial_condition_1.height_mod_div_monic hG hN hwG int_109).1
  rw [← e] at hw
  exact (iterated_polynomial_condition_1.height_const_mul_iff hh).mp (hw.mono (by linarith))

end

theorem bivariate_root_of_discriminant {K : Type} [Field K] [IsAlgClosed K] {p : ℕ} [Fact p.Prime]
    [CharP K p] {a N : ℕ} {G b c : K[X][X]} {Δ : K[X]} (hA : MonicDegreeHypotheses p a N G b c Δ)
    (hp : 12 * a * N ^ 2 < p) {t0 s0 t1 : K} (hne_106 : bivariate_eval G t0 s0 = 0) (hΔ : Δ.eval t0 ≠ 0) :
    ∃ q qs definable_chart_fiber_condition R R' : K[X][X], prime_cutoff_bound p G b c Δ q qs definable_chart_fiber_condition R R' ∧
      polynomial_congruence_condition_2 p a N (ideal_degree_bound_2 p N : ℤ) R R' ∧
      bivariate_eval R t0 s0 + bivariate_eval R' t0 s0 * t1 ≠ 0 := by
  obtain ⟨q, qs, definable_chart_fiber_condition, R, R', hrep, ⟨h_loc_11357, h_mem_652⟩, hR'⟩ := prime_cutoff_bound_polynomials hA hp
  have harnack_imaginary_part : (1 : ℤ) ≤ a := by exact_mod_cast hA.one_le
  have hN2 : (2 : ℤ) ≤ N := by exact_mod_cast hA.two_le
  have haN : (1 : ℤ) ≤ a * N - a := by nlinarith
  have hp1 : ((p - 1 : ℕ) : ℤ) + 1 = p := by have := (Fact.out : p.Prime).pos; omega
  have hk : ((ideal_degree_bound_2 p N + 2 * a * N : ℕ) : ℤ) =
      ideal_degree_bound_2 p N + 2 * a * N := by push_cast; ring
  rw [hk] at h_loc_11357 h_mem_652
  have adjoint_annihilator_products_zero : iterated_polynomial_condition_1 a ((p - 1 : ℕ) : ℤ) (iterated_polynomial p : K[X][X]) := by
    have := iterated_polynomial_condition_1.abs_monomial_le_sup_pow (K := K) (a := a) (p - 1) 0
    rwa [pow_zero, mul_one, mul_zero, add_zero] at this
  have h_loc_14271 := (h_loc_11357.polynomial_relation_step hA.scaled_polynomial_data).fg_adjoin_and_is_transcendence_basis
    (((hA.scaled_polynomial_data.derivative_size_le_iterate.mul adjoint_annihilator_products_zero).mul h_mem_652).mono (by linarith))
  have h_loc_7558 := h_mem_652.polynomial_relation_step hA.scaled_polynomial_data
  have h_loc_9892 := hrep.polynomial_relation_step hA
  obtain ⟨h, hh, finite_place_sum, hHs⟩ := exists_nonzero_constant_bezout hA.monic hA.irreducible
    (not_dvd_relation_step_product hA hp hR')
  have continuous_matrix_eq : G ≠ 1 := fun e => by
    have h1 := hA.natDegree_eq
    rw [e, natDegree_one] at h1
    have := hA.two_le
    omega
  have exists_weighted_homogeneous_monic_relation (u : K[X][X]) : (u %ₘ G).natDegree < N :=
    hA.natDegree_eq ▸ natDegree_modByMonic_lt u hA.monic continuous_matrix_eq
  obtain ⟨m1, h_loc_7310, hA1, h_le_5827⟩ :=
    exists_coeffwise_division h ((C (Δ ^ p) * finite_place_sum * R') %ₘ G)
  obtain ⟨dot_product_singleton_words, rho_eq_of_mem_level_two, hA2, h_le_2977⟩ :=
    exists_coeffwise_division h ((-(C (Δ ^ p) * finite_place_sum * polynomial_relation_step G R')) %ₘ G)
  have h_loc_12247 := ideal_condition_of_coeff_remainders (a := a) hh (exists_weighted_homogeneous_monic_relation _) h_le_5827
  have h_loc_17305 := ideal_condition_of_coeff_remainders (a := a) hh (exists_weighted_homogeneous_monic_relation _) h_le_2977
  have d1 : G ∣ C h * m1 + h_loc_7310 - C (Δ ^ p) * finite_place_sum * R' := hA1 ▸ dvd_modByMonic_sub _ _
  have d2 : G ∣ C h * dot_product_singleton_words + rho_eq_of_mem_level_two + C (Δ ^ p) * finite_place_sum * polynomial_relation_step G R' := by
    simpa only [hA2, sub_neg_eq_add] using dvd_modByMonic_sub
      (-(C (Δ ^ p) * finite_place_sum * polynomial_relation_step G R')) G
  have tendsto_inv_pow_at_top_zero := ((prime_cutoff_constant.add (h_loc_9892.height_one_mul_of_valuation_le_one (-m1))).add (hrep.height_one_mul_of_valuation_le_one (-dot_product_singleton_words))).submodule_limit_model_mod_by_monic
  set coordinate_derivations := polynomial_relation_step G R - derivative G * iterated_polynomial p * R'
  have dX : G ∣ C h * (C (Δ ^ p) + -m1 * coordinate_derivations + -dot_product_singleton_words * R) - (h_loc_7310 * coordinate_derivations + rho_eq_of_mem_level_two * R) := by
    convert dvd_sub (dvd_sub (dvd_mul_of_dvd_right hHs (C (Δ ^ p)))
      (dvd_mul_of_dvd_right d1 coordinate_derivations)) (dvd_mul_of_dvd_right d2 R) using 1
    ring
  have diagonal_commutator_eq_smul : G ∣ C h * (0 + -m1 * polynomial_relation_step G R' + -dot_product_singleton_words * R') -
      (h_loc_7310 * polynomial_relation_step G R' + rho_eq_of_mem_level_two * R') := by
    convert dvd_sub (dvd_neg.mpr (dvd_mul_of_dvd_right d1 (polynomial_relation_step G R')))
      (dvd_mul_of_dvd_right d2 R') using 1
    ring
  have h_loc_7702 := ideal_condition_mod_monic hA.monic hA.natDegree_eq hA.scaled_polynomial_data hh dX
    ((h_loc_12247.mul h_loc_14271).add ((h_loc_17305.mul h_loc_11357).mono (by linarith)))
  have h_loc_20900 := ideal_condition_mod_monic hA.monic hA.natDegree_eq hA.scaled_polynomial_data hh diagonal_commutator_eq_smul
    ((h_loc_12247.mul h_loc_7558).add ((h_loc_17305.mul h_mem_652).mono (by linarith)))
  by_cases wed_100 : bivariate_eval R t0 s0 + bivariate_eval R' t0 s0 * t1 = 0
  swap
  · exact ⟨q, qs, definable_chart_fiber_condition, R, R', hrep, ⟨h_loc_11357.mono (by linarith), h_mem_652.mono (by linarith)⟩, wed_100⟩
  by_cases h_loc_17015 : bivariate_eval coordinate_derivations t0 s0 + bivariate_eval (polynomial_relation_step G R') t0 s0 * t1 = 0
  swap
  · exact ⟨_, _, _, _, _, h_loc_9892, ⟨h_loc_14271.mono (by linarith), h_loc_7558.mono (by linarith)⟩, h_loc_17015⟩
  refine ⟨_, _, _, _, _, tendsto_inv_pow_at_top_zero, ⟨h_loc_7702.mono (by linarith), h_loc_20900.mono (by linarith)⟩, ?_⟩
  rw [bivariate_eval_mod_monic hne_106, bivariate_eval_mod_monic hne_106]
  intro hz
  apply pow_ne_zero p hΔ
  simp only [bivariate_eval, eval_add, eval_mul, eval_neg, eval_C, eval_pow, eval_zero] at hz wed_100 h_loc_17015
  linear_combination hz + ((m1.eval (C s0)).eval t0) * h_loc_17015 + ((dot_product_singleton_words.eval (C s0)).eval t0) * wed_100

end ExplicitBounds_1.Curves_1
