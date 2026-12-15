import P.CoordinateDerivationData_M72587
import P.ExistsHomogeneousPair_M42316

open scoped BigOperators
noncomputable section
namespace w_arith.Flat
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.AllDegreesForm_1
open Ari_102.Pri_101.PolynomialElimination_2.Alg_101 (exists_homogeneous_pair_1)

namespace number_field_multivariate_polynomial_condition_1

section DifferentialExactness
variable {K : Type} [Field K]

theorem total_degree_nat_mul_le {σ : Type} (j : ℕ) (x : MvPolynomial σ K) :
    ((j : MvPolynomial σ K) * x).totalDegree ≤ x.totalDegree := by
  rw [← map_natCast (C : K →+* MvPolynomial σ K) j]
  exact (totalDegree_mul _ _).trans (by rw [totalDegree_C, zero_add])

theorem exists_homogeneous_power_certificate {σ : Type} (x y : MvPolynomial σ K) (N d : ℕ) (hx : x.totalDegree ≤ d)
    (hy : y.totalDegree ≤ d) : ∃ Q : MvPolynomial σ K, Q.totalDegree ≤ N * d ∧ x ^ N = y ^ N + (x - y) * Q := by
  refine ⟨∑ i ∈ Finset.range N, x ^ i * y ^ (N - 1 - i), ?_, ?_⟩
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => ?_)
    have hi' := Finset.mem_range.1 hi
    refine (totalDegree_mul _ _).trans ?_
    have h1 := (totalDegree_pow x i).trans (Nat.mul_le_mul_left i hx)
    have h2 := (totalDegree_pow y (N - 1 - i)).trans (Nat.mul_le_mul_left (N - 1 - i) hy)
    have h3 : i * d + (N - 1 - i) * d ≤ N * d := by
      rw [← add_mul]
      exact Nat.mul_le_mul_right _ (by omega)
    omega
  · have := geom_sum₂_mul x y N
    linear_combination (-1 : MvPolynomial σ K) * this

theorem exists_substitution_difference {σ : Type} (f : MvPolynomial (Fin 2) K) (u w y : MvPolynomial σ K) (hu : u.totalDegree ≤ 1)
    (hw : w.totalDegree ≤ 1) (hy : y.totalDegree ≤ 1) : ∃ Q : MvPolynomial σ K, Q.totalDegree ≤ f.totalDegree ∧
      aeval ![u, y] f = aeval ![w, y] f + (u - w) * Q := by
  classical
  have key : ∀ (m : Fin 2 →₀ ℕ) (c : K), ∃ Q : MvPolynomial σ K, Q.totalDegree ≤ m 0 + m 1 ∧
      aeval ![u, y] (monomial m c) = aeval ![w, y] (monomial m c) + (u - w) * Q := by
    intro m c
    obtain ⟨Q, hQ, e⟩ := exists_homogeneous_power_certificate u w (m 0) 1 hu hw
    refine ⟨C c * Q * y ^ m 1, ?_, ?_⟩
    · have h1 := (totalDegree_pow y (m 1)).trans (Nat.mul_le_mul_left (m 1) hy)
      have h2 := totalDegree_mul (C c * Q) (y ^ m 1)
      have h3 := totalDegree_mul (C c) Q
      rw [totalDegree_C] at h3
      omega
    · simp only [aeval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _), Fin.prod_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, algebraMap_eq]
      rw [e]
      ring
  choose Q hQ e using key
  have exists_weighted_homogeneous_monic_relation : ∀ m ∈ f.support, m 0 + m 1 ≤ f.totalDegree := fun m hm => by
    have := le_totalDegree hm
    simpa [Finsupp.sum_fintype, Fin.sum_univ_two] using this
  refine ⟨∑ m ∈ f.support, Q m (f.coeff m), (totalDegree_finsetSum _ _).trans
    (Finset.sup_le fun m hm => (hQ m _).trans (exists_weighted_homogeneous_monic_relation m hm)), ?_⟩
  have hs : ∀ v : Fin 2 → MvPolynomial σ K, aeval v f = ∑ m ∈ f.support, aeval v (monomial m (f.coeff m)) := by
    intro v
    conv_lhs => rw [f.as_sum]
    rw [map_sum]
  rw [hs, hs, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun m _ => e m _

def finite_polynomial_system_estimate (j : ℕ) (h : MvPolynomial (Fin 2) K) : MvPolynomial (Fin 2) K := aeval ![X 1 - C (j : K) * X 0, X 0] h

theorem binary_transform_ne_zero (j : ℕ) {h : MvPolynomial (Fin 2) K} (h0 : h ≠ 0) : finite_polynomial_system_estimate j h ≠ 0 := by
  intro e
  apply h0
  have hc : (aeval ![X 1, X 0 + C (j : K) * X 1]).comp (aeval ![X 1 - C (j : K) * X 0, X 0]) =
      AlgHom.id K (MvPolynomial (Fin 2) K) := by
    refine algHom_ext fun i => ?_
    fin_cases i <;> simp
  have := DFunLike.congr_fun hc h
  rw [AlgHom.comp_apply, AlgHom.id_apply] at this
  unfold finite_polynomial_system_estimate at e
  rw [e, map_zero] at this
  exact this.symm

theorem binary_transform_homogeneous (j : ℕ) {h : MvPolynomial (Fin 2) K} {δ : ℕ} (hh : h.IsHomogeneous δ) :
    (finite_polynomial_system_estimate j h).IsHomogeneous δ := by
  have h1 : (X 1 - C (j : K) * X 0 : MvPolynomial (Fin 2) K).IsHomogeneous 1 := by
    have hc := (isHomogeneous_C (Fin 2) (j : K)).mul (isHomogeneous_X K (0 : Fin 2))
    rw [zero_add] at hc
    exact (isHomogeneous_X K (1 : Fin 2)).sub hc
  have hg : ∀ i, (![X 1 - C (j : K) * X 0, X 0] i : MvPolynomial (Fin 2) K).IsHomogeneous 1 := by
    intro i
    fin_cases i
    · exact h1
    · exact isHomogeneous_X K (0 : Fin 2)
  have := hh.eval₂ (algebraMap K (MvPolynomial (Fin 2) K)) ![X 1 - C (j : K) * X 0, X 0]
    (fun r => isHomogeneous_C _ r) hg
  rw [one_mul] at this
  unfold finite_polynomial_system_estimate
  rw [aeval_def]
  exact this

end DifferentialExactness

section Identity
variable {K : Type} [Field K]

theorem total_degree_le_of_homogeneous {σ : Type} {φ : MvPolynomial σ K} {n : ℕ} (hφ : φ.IsHomogeneous n) :
    φ.totalDegree ≤ n := by
  by_cases h0 : φ = 0
  · simp [h0]
  · exact (hφ.totalDegree h0).le

theorem exists_bounded_binary_decomposition (j δ G N : ℕ) {h : MvPolynomial (Fin 2) K} (h0 : h ≠ 0) (hh : h.IsHomogeneous δ)
    (hG : G ≤ N) : ∃ A₁ A₂ : MvPolynomial (Fin 6) K, A₁.totalDegree ≤ 2 * N ∧ A₂.totalDegree ≤ 2 * N + δ - G ∧
      X 2 ^ δ * (X 3 * X 2 + X 4 * X 1) ^ N =
        aeval ![X 2 - C (j : K) * X 1, X 1] h * A₁ + X 2 ^ G * A₂ := by
  have key : ∀ r : ℕ, ∃ q₁ q₂ : MvPolynomial (Fin 2) K, q₁.IsHomogeneous N ∧ q₂.IsHomogeneous (N + δ - G) ∧
      (r ≤ N → X 1 ^ δ * (X 1 ^ r * X 0 ^ (N - r)) = finite_polynomial_system_estimate j h * q₁ + X 1 ^ G * q₂) := by
    intro r
    by_cases hr : r ≤ N
    · have hF : (X 1 ^ r * X 0 ^ (N - r) : MvPolynomial (Fin 2) K).IsHomogeneous N := by
        have := (isHomogeneous_X_pow (R := K) (1 : Fin 2) r).mul (isHomogeneous_X_pow (R := K) (0 : Fin 2) (N - r))
        convert this using 1
        omega
      obtain ⟨q₁, q₂, h₁, h₂, e⟩ := exists_homogeneous_pair_1 (binary_transform_ne_zero j h0) (binary_transform_homogeneous j hh) hF hG
      exact ⟨q₁, q₂, h₁, h₂, fun _ => e⟩
    · exact ⟨0, 0, isHomogeneous_zero _ _ _, isHomogeneous_zero _ _ _, fun h' => absurd h' hr⟩
  choose q₁ q₂ h₁ h₂ e using key
  set ψ : MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (Fin 6) K := rename ![(1 : Fin 6), 2] with hψ
  have h_loc_20222 : ψ (finite_polynomial_system_estimate j h) = aeval ![X 2 - C (j : K) * X 1, X 1] h := by
    have hc : ψ.comp (aeval ![X 1 - C (j : K) * X 0, X 0]) = aeval ![X 2 - C (j : K) * X 1, X 1] := by
      refine algHom_ext fun i => ?_
      fin_cases i <;> simp [hψ]
    exact DFunLike.congr_fun hc h
  have hwt : ∀ r ≤ N, ((N.choose r : MvPolynomial (Fin 6) K) * (X 3 ^ r * X 4 ^ (N - r))).totalDegree ≤ N := by
    intro r hr
    refine (total_degree_nat_mul_le _ _).trans ((totalDegree_mul _ _).trans ?_)
    rw [totalDegree_X_pow, totalDegree_X_pow]
    omega
  refine ⟨∑ r ∈ Finset.range (N + 1), (N.choose r : MvPolynomial (Fin 6) K) * (X 3 ^ r * X 4 ^ (N - r)) * ψ (q₁ r),
    ∑ r ∈ Finset.range (N + 1), (N.choose r : MvPolynomial (Fin 6) K) * (X 3 ^ r * X 4 ^ (N - r)) * ψ (q₂ r),
    ?_, ?_, ?_⟩
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun r hr => ?_)
    have hr' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have : (ψ (q₁ r)).totalDegree ≤ N := by
      rw [hψ]
      exact (totalDegree_rename_le _ _).trans (total_degree_le_of_homogeneous (h₁ r))
    exact (totalDegree_mul _ _).trans ((add_le_add (hwt r hr') this).trans (by omega))
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun r hr => ?_)
    have hr' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have : (ψ (q₂ r)).totalDegree ≤ N + δ - G := by
      rw [hψ]
      exact (totalDegree_rename_le _ _).trans (total_degree_le_of_homogeneous (h₂ r))
    exact (totalDegree_mul _ _).trans ((add_le_add (hwt r hr') this).trans (by omega))
  · rw [← h_loc_20222, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr => ?_
    have eval_append_rename_right := congrArg ψ (e r (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)))
    simp only [map_mul, map_add, map_pow, hψ, rename_X, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons] at eval_append_rename_right
    rw [← hψ] at eval_append_rename_right
    simp only [mul_pow]
    linear_combination ((N.choose r : MvPolynomial (Fin 6) K) * (X 3 ^ r * X 4 ^ (N - r))) * eval_append_rename_right

theorem exists_three_bounded_polynomials (j δ k G : ℕ) {h : MvPolynomial (Fin 2) K} (h0 : h ≠ 0) (hh : h.IsHomogeneous δ)
    (hδ : δ ≤ k) : ∃ Q₁ Q₂ Q₃ Q₄ : MvPolynomial (Fin 6) K, Q₁.totalDegree ≤ 2 * G + 3 * k ∧
      Q₂.totalDegree ≤ 2 * G + 3 * k ∧ Q₃.totalDegree ≤ 2 * G + 3 * k ∧ Q₄.totalDegree ≤ 2 * G + 3 * k ∧
      X 2 ^ k * X 5 ^ (G + k) = rename ![(0 : Fin 6), 1] h * Q₁ + X 2 ^ G * Q₂ +
        (X 2 - X 0 - (j : MvPolynomial (Fin 6) K) * X 1) * Q₃ + (X 5 - X 3 * X 2 - X 4 * X 1) * Q₄ := by
  set N := G + k with hN
  have hL : (X 3 * X 2 + X 4 * X 1 : MvPolynomial (Fin 6) K).totalDegree ≤ 2 := by
    refine (totalDegree_add _ _).trans (max_le ?_ ?_) <;>
      exact (totalDegree_mul _ _).trans (by rw [totalDegree_X, totalDegree_X])
  have h_le_7900 : (X 5 : MvPolynomial (Fin 6) K).totalDegree ≤ 2 := by rw [totalDegree_X]; omega
  obtain ⟨ConvexEquivariantParametrization, h_measurable_43, eA⟩ := exists_homogeneous_power_certificate (X 5) (X 3 * X 2 + X 4 * X 1) N 2 h_le_7900 hL
  obtain ⟨A₁, A₂, hA₁, hA₂, eB⟩ := exists_bounded_binary_decomposition (K := K) j δ G N h0 hh (by omega)
  have hu : (X 2 - C (j : K) * X 1 : MvPolynomial (Fin 6) K).totalDegree ≤ 1 := by
    refine (totalDegree_sub _ _).trans (max_le (by rw [totalDegree_X]) ?_)
    exact (totalDegree_mul _ _).trans (by rw [totalDegree_C, totalDegree_X])
  obtain ⟨D, hD, lie_derivation_defects⟩ := exists_substitution_difference h (X 2 - C (j : K) * X 1) (X 0) (X 1) hu (by rw [totalDegree_X])
    (by rw [totalDegree_X])
  have h_loc_25116 : (rename ![(0 : Fin 6), 1] : MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (Fin 6) K) =
      aeval ![X 0, X 1] := by
    refine algHom_ext fun i => ?_
    fin_cases i <;> simp
  have hj : (C (j : K) : MvPolynomial (Fin 6) K) = (j : MvPolynomial (Fin 6) K) := map_natCast C j
  have prime_bound_of_valuation_reduction : (X 2 : MvPolynomial (Fin 6) K) ^ k = X 2 ^ (k - δ) * X 2 ^ δ := by
    rw [← pow_add]
    congr 1
    omega
  have h_loc_17854 : D.totalDegree ≤ δ := hD.trans (total_degree_le_of_homogeneous hh)
  refine ⟨X 2 ^ (k - δ) * A₁, X 2 ^ (k - δ) * A₂, X 2 ^ (k - δ) * D * A₁, X 2 ^ k * ConvexEquivariantParametrization, ?_, ?_, ?_, ?_, ?_⟩
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_X_pow]
    omega
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_X_pow]
    omega
  · refine (totalDegree_mul _ _).trans ?_
    have := totalDegree_mul (X 2 ^ (k - δ) : MvPolynomial (Fin 6) K) D
    rw [totalDegree_X_pow] at this
    omega
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_X_pow]
    omega
  · rw [DFunLike.congr_fun h_loc_25116 h]
    rw [hj] at eB lie_derivation_defects
    linear_combination (X 2 ^ k : MvPolynomial (Fin 6) K) * eA + X 2 ^ (k - δ) * eB +
      (X 2 ^ (k - δ) * A₁) * lie_derivation_defects + (X 3 * X 2 + X 4 * X 1) ^ N * prime_bound_of_valuation_reduction

end Identity

section NormalizedMomentBounds
variable {p : ℕ} [Fact p.Prime] {n : ℕ}
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform)

theorem mem_weight_filtration_of_le_6 {ι : Type} {ω : ι → ℝ} {γ γ' : ℝ} (h : γ ≤ γ') {Q : NormalizedMomentBounds p n ι}
    (hQ : Q ∈ weight_filtration_1 p (fun _ : ι => n) (padic_matrix_set_transform p) ω γ) : Q ∈ weight_filtration_1 p (fun _ : ι => n) (padic_matrix_set_transform p) ω γ' :=
  (mem_iff_support_weight_le (p := p)).2 fun a ha => ((mem_iff_support_weight_le (p := p)).1 hQ a ha).trans h

theorem transform_variable (hn : 0 < n) {ι : Type} (l : ι) :
    disjoint_average_norm_dist_bounds p (fun _ : ι => n) (padic_matrix_set_transform p) (X l) = X (σ := RelationTerm (fun _ : ι => n)) ⟨(l, 0), hn⟩ ^ p ^ (n - 1) := by
  rw [disjoint_average_norm_dist_bounds, aeval_X]
  simp only [exists_universal_support_polynomial, WittVector.coeff_mk, dif_pos hn]

theorem weight_single_prime_pow (hn : 0 < n) {ι : Type} (ω : ι → ℝ) (v : RelationTerm (fun _ : ι => n)) (wed_100 : v.1.2 = 0) :
    finrank_adjoin_le_card_of_galois_labels p ω (Finsupp.single v (p ^ (n - 1))) = ω v.1.1 := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_apply]
  rw [Finsupp.sum_single_index (by simp)]
  simp only [exists_monic_division_degree_bound, nsmul_eq_mul, Nat.cast_pow, wed_100, zero_add, Nat.add_sub_cancel]
  field_simp
  ring

theorem lifted_variable_mem_weight_filtration_one (hn : 0 < n) {ι : Type} (ω : ι → ℝ) (l : ι) :
    disjoint_average_norm_dist_bounds p (fun _ : ι => n) (padic_matrix_set_transform p) (X l) ∈ weight_filtration_1 p (fun _ : ι => n) (padic_matrix_set_transform p) ω (ω l) := by
  classical
  let v : RelationTerm (fun _ : ι => n) := ⟨(l, 0), hn⟩
  have hsupp : (X v ^ p ^ (n - 1) : Pol_101 (padic_matrix_set_transform p) (fun _ : ι => n)).support = {Finsupp.single v (p ^ (n - 1))} := by
    rw [X_pow_eq_monomial]
    simp [support_monomial]
  rw [transform_variable hn]
  refine (mem_iff_support_weight_le (p := p)).2 fun a ha => ?_
  change a ∈ (X v ^ p ^ (n - 1) : Pol_101 (padic_matrix_set_transform p) (fun _ : ι => n)).support at ha
  rw [hsupp, Finset.mem_singleton] at ha
  subst ha
  exact (weight_single_prime_pow hn ω _ rfl).le

theorem symbol_eq_eval_map_witt_vector {ι : Type} (f : MvPolynomial ι ℤ) :
    symbol p n f = eval₂ (WittVector.map C) (exists_universal_support_polynomial p (fun _ : ι => n) (padic_matrix_set_transform p)) (map (Int.castRingHom (witt_vector_ring p)) f) := by
  rw [symbol, eval₂_map]
  congr 1
  exact RingHom.ext_int _ _

theorem integer_polynomial_hom_ext_1 {σ S : Type} [CommRing S] {f g : MvPolynomial σ ℤ →+* S} (h : ∀ i, f (X i) = g (X i)) :
    f = g :=
  MvPolynomial.ringHom_ext (fun a => RingHom.congr_fun (RingHom.ext_int (f.comp C) (g.comp C)) a) h

theorem padic_polynomial_hom_eq_coeff_pow {ι : Type} (f : MvPolynomial ι ℤ) : padic_polynomial_hom p n f = (symbol p n f).coeff 0 ^ p ^ (n - 1) := by
  haveI : CharP (padic_matrix_set_transform p) p := charP_of_injective_algebraMap (algebraMap (ZMod p) _).injective p
  haveI : CharP (NormalizedMomentBounds p n ι) p := charP_of_injective_algebraMap (MvPolynomial.C_injective _ _) p
  haveI : ExpChar (NormalizedMomentBounds p n ι) p := ExpChar.prime (Fact.out : p.Prime)
  have h : (disjoint_average_norm_dist_bounds p (fun _ : ι => n) (padic_matrix_set_transform p)).toRingHom.comp (map (Int.castRingHom _)) =
      (iterateFrobenius (NormalizedMomentBounds p n ι) p (n - 1)).comp
        ((WittVector.constantCoeff (p := p)).comp (eval₂Hom (Int.castRingHom _) (exists_universal_support_polynomial p (fun _ : ι => n) (padic_matrix_set_transform p)))) := by
    refine integer_polynomial_hom_ext_1 fun l => ?_
    simp [disjoint_average_norm_dist_bounds, iterateFrobenius_def, WittVector.constantCoeff_apply]
  have := RingHom.congr_fun h f
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, coe_eval₂Hom, iterateFrobenius_def,
    WittVector.constantCoeff_apply] at this
  rw [padic_polynomial_hom, symbol]
  exact this

theorem padic_symbol_transform (hn : 0 < n) {ι κ : Type} (k : ℕ) (hk : 1 ≤ k) (r : κ → MvPolynomial ι ℤ) (j : κ) :
    padic_polynomial_hom p n (r j) ∈ associated_submodule_2 p (padic_matrix_set_transform p) n k (fun i => symbol p n (r i)) := by
  classical
  let v : RelationTerm (fun _ : κ => n) := ⟨(j, 0), hn⟩
  have hsupp : (X v ^ p ^ (n - 1) : Pol_101 (padic_matrix_set_transform p) (fun _ : κ => n)).support = {Finsupp.single v (p ^ (n - 1))} := by
    rw [X_pow_eq_monomial]
    simp [support_monomial]
  have exists_weighted_homogeneous_monic_relation : finrank_adjoin_le_card_of_galois_labels p (1 : κ → ℝ) (Finsupp.single v (p ^ (n - 1))) = 1 := weight_single_prime_pow hn 1 v rfl
  refine Submodule.mem_map.2 ⟨X v ^ p ^ (n - 1), Submodule.mem_inf.2 ⟨?_, ?_⟩, ?_⟩
  · refine (mem_filtration_iff_support (p := p)).2 fun a ha => ?_
    rw [hsupp, Finset.mem_singleton] at ha
    subst ha
    exact exists_weighted_homogeneous_monic_relation.ge
  · refine (mem_iff_support_weight_le (p := p)).2 fun a ha => ?_
    rw [hsupp, Finset.mem_singleton] at ha
    subst ha
    rw [exists_weighted_homogeneous_monic_relation]
    exact_mod_cast hk
  · rw [padic_polynomial_hom_eq_coeff_pow]
    simp only [AlgHom.toLinearMap_apply, map_pow, ev_variable]
    rfl

theorem aeval_mem_weight_filtration_1 {ι σ : Type} (g : σ → NormalizedMomentBounds p n ι) (hg : ∀ i, g i ∈ weight_filtration_1 p (fun _ : ι => n) (padic_matrix_set_transform p) 1 1)
    (f : MvPolynomial σ (padic_matrix_set_transform p)) {d : ℕ} (hf : f.totalDegree ≤ d) :
    aeval g f ∈ weight_filtration_1 p (fun _ : ι => n) (padic_matrix_set_transform p) 1 d := by
  classical
  have height_bound_prod : ∀ (m : σ →₀ ℕ) (s : Finset σ),
      ∏ i ∈ s, g i ^ m i ∈ weight_filtration_1 p (fun _ : ι => n) (padic_matrix_set_transform p) 1 (∑ i ∈ s, (m i : ℝ)) := by
    intro m s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty, Finset.sum_empty]
      refine (mem_iff_support_weight_le (p := p)).2 fun a ha => ?_
      have ha0 : a = 0 := by
        by_contra h'
        exact (mem_support_iff.1 ha) (by simp [coeff_one, Ne.symm h'])
      subst ha0
      simp [finrank_adjoin_le_card_of_galois_labels]
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      have := pow_mem_weight_filtration_4 (hg a) (m a)
      rw [mul_one] at this
      exact mul_mem_weight_filtration_add_2 this ih
  rw [f.as_sum, map_sum]
  refine Submodule.sum_mem _ fun m hm => ?_
  rw [aeval_monomial, ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ (mem_weight_filtration_of_le_6 ?_ (height_bound_prod m m.support))
  have := (le_totalDegree hm).trans hf
  have e : (∑ i ∈ m.support, (m i : ℝ)) = ((m.sum fun _ e => e : ℕ) : ℝ) := by
    rw [Finsupp.sum, Nat.cast_sum]
  rw [e]
  exact_mod_cast this

end NormalizedMomentBounds

end number_field_multivariate_polynomial_condition_1

open number_field_multivariate_polynomial_condition_1 in
theorem number_field_polynomial_condition_67 : number_field_multivariate_polynomial_condition_1 := by
  intro p _ n k k₁ k' G j δ ι κ x i₀ i₁ ρ u e τ γ Ω W h hn h0 hh hδ hk' h_le_1312 h_le_7006 hu he h_mem_2487 hγ hyp
  classical
  obtain ⟨Q₁, Q₂, Q₃, Q₄, hQ₁, hQ₂, h_loc_19449, h_arg_9967, eq⟩ := exists_three_bounded_polynomials (K := PrimeLocalAnalysis.padic_matrix_set_transform p) j δ k G h0 hh hδ
  obtain ⟨g, hg⟩ : ∃ g : Fin 6 → NormalizedMomentBounds p n ι, g = fun i => disjoint_average_norm_dist_bounds p (fun _ : ι => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X (x i)) :=
    ⟨_, rfl⟩
  have hg1 : ∀ i, g i ∈ weight_filtration_1 p (fun _ : ι => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 1 := fun i => by
    rw [hg]
    simpa using lifted_variable_mem_weight_filtration_one (p := p) hn 1 (x i)
  have hX : padic_polynomial_hom p n (Ω * X (x 2) ^ k * X (x 5) ^ (G + k)) =
      padic_polynomial_hom p n Ω * aeval g (X 2 ^ k * X 5 ^ (G + k) : MvPolynomial (Fin 6) (PrimeLocalAnalysis.padic_matrix_set_transform p)) := by
    simp [padic_polynomial_hom, hg, mul_assoc]
  have hH : aeval g (rename ![(0 : Fin 6), 1] h) =
      disjoint_average_norm_dist_bounds p (fun _ : ι => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) (rename ![x 0, x 1] h) := by
    rw [aeval_rename]
    have hc : (disjoint_average_norm_dist_bounds p (fun _ : ι => n) (PrimeLocalAnalysis.padic_matrix_set_transform p)).comp (rename ![x 0, x 1]) =
        aeval (g ∘ ![(0 : Fin 6), 1]) := by
      refine algHom_ext fun i => ?_
      fin_cases i <;> simp [hg]
    exact (DFunLike.congr_fun hc h).symm
  have hR₀ : aeval g (X 2 - X 0 - (j : MvPolynomial (Fin 6) (PrimeLocalAnalysis.padic_matrix_set_transform p)) * X 1) = padic_polynomial_hom p n (ρ i₀) := by
    rw [h_le_1312]
    simp [padic_polynomial_hom, hg]
  have hR₁ : aeval g (X 5 - X 3 * X 2 - X 4 * X 1 : MvPolynomial (Fin 6) (PrimeLocalAnalysis.padic_matrix_set_transform p)) = padic_polynomial_hom p n (ρ i₁) := by
    rw [h_le_7006]
    simp [padic_polynomial_hom, hg]
  have hsplit : padic_polynomial_hom p n (Ω * X (x 2) ^ k * X (x 5) ^ (G + k)) =
      padic_polynomial_hom p n Ω * disjoint_average_norm_dist_bounds p (fun _ : ι => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) (rename ![x 0, x 1] h) * aeval g Q₁ +
        g 2 ^ G * (padic_polynomial_hom p n Ω * aeval g Q₂) + padic_polynomial_hom p n (ρ i₀) * (padic_polynomial_hom p n Ω * aeval g Q₃) +
        padic_polynomial_hom p n (ρ i₁) * (padic_polynomial_hom p n Ω * aeval g Q₄) := by
    rw [hX, eq]
    simp only [map_add, map_mul, map_pow, aeval_X]
    rw [hH, hR₀, hR₁]
    ring
  unfold weighted_poly_filtration at hyp ⊢
  simp only [← symbol_eq_eval_map_witt_vector] at hyp ⊢
  set N₀ := associated_submodule_2 p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k' (fun i => symbol p n (ρ i))
  set N₁ := null (φ := Unit) p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k' (fun i => symbol p n (ρ i)) τ γ
    (fun j _ => disjoint_average_norm_dist_bounds p (fun _ : ι => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X (u j)) ^ e j) 1
  have val_151 : (1 : ℕ) ≤ k' := by omega
  have h_loc_9858 : ∀ Q : MvPolynomial (Fin 6) (PrimeLocalAnalysis.padic_matrix_set_transform p), Q.totalDegree ≤ 2 * G + 3 * k →
      padic_polynomial_hom p n Ω * aeval g Q ∈ weight_filtration_1 p (fun _ : ι => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 k' := fun Q hQ =>
    mem_weight_filtration_of_le_6 (by push_cast; exact_mod_cast (show k₁ + (2 * G + 3 * k) ≤ k' by omega))
      (mul_mem_weight_filtration_add_2 h_mem_2487.1 (aeval_mem_weight_filtration_1 g hg1 Q hQ))
  have exists_square_parameter_configuration : ∀ P, P ∈ weight_filtration_1 p (fun _ : ι => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 k' →
      P ∈ weight_filtration_1 p (fun _ : ι => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) τ (γ 1) →
      P ∈ (Submodule.span (PrimeLocalAnalysis.padic_matrix_set_transform p) {g 2 ^ G} ⊔ N₀ ⊔ N₁) * weight_filtration_1 p (fun _ : ι => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 k' →
      P ∈ null (φ := Unit) p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k' (fun i => symbol p n (ρ i)) τ γ
        (fun j _ => disjoint_average_norm_dist_bounds p (fun _ : ι => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X (u j)) ^ e j) 2 := by
    intro P h1 h2 h3
    have hU : disjoint_average_norm_dist_bounds p (fun _ : ι => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X (u 1)) ^ e 1 = g 2 ^ G := by rw [hu, he, hg]
    refine Submodule.mem_sup_right (Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨h1, h2⟩,
      (Submodule.mem_iInf _).2 fun _ => ?_⟩)
    simpa only [hU] using h3
  refine exists_square_parameter_configuration _ ?_ ?_ ?_
  · rw [hX]
    have := aeval_mem_weight_filtration_1 g hg1 (X 2 ^ k * X 5 ^ (G + k) : MvPolynomial (Fin 6) (PrimeLocalAnalysis.padic_matrix_set_transform p))
      (d := k + (G + k)) ((totalDegree_mul _ _).trans (by rw [totalDegree_X_pow, totalDegree_X_pow]))
    exact mem_weight_filtration_of_le_6 (by push_cast; exact_mod_cast (show k₁ + (k + (G + k)) ≤ k' by omega)) (mul_mem_weight_filtration_add_2 h_mem_2487.1 this)
  · have ha := pow_mem_weight_filtration_4 (lifted_variable_mem_weight_filtration_one (p := p) hn τ (x 2)) k
    have hM := pow_mem_weight_filtration_4 (lifted_variable_mem_weight_filtration_one (p := p) hn τ (x 5)) (G + k)
    have := mul_mem_weight_filtration_add_2 (mul_mem_weight_filtration_add_2 h_mem_2487.2 ha) hM
    simp only [padic_polynomial_hom, map_mul, map_pow, map_X] at this ⊢
    refine mem_weight_filtration_of_le_6 ?_ this
    push_cast
    linarith
  · rw [hsplit]
    have h_loc_5334 : N₀ ≤ Submodule.span (PrimeLocalAnalysis.padic_matrix_set_transform p) {g 2 ^ G} ⊔ N₀ ⊔ N₁ := le_sup_right.trans le_sup_left
    have hS₁ : N₁ ≤ Submodule.span (PrimeLocalAnalysis.padic_matrix_set_transform p) {g 2 ^ G} ⊔ N₀ ⊔ N₁ := le_sup_right
    refine add_mem (add_mem (add_mem ?_ ?_) ?_) ?_
    · have hmul : weight_filtration_1 p (fun _ : ι => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 k₁ *
          weight_filtration_1 p (fun _ : ι => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 ((2 * G + 3 * k : ℕ) : ℝ) ≤
          weight_filtration_1 p (fun _ : ι => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 k' :=
        Submodule.mul_le.2 fun a ha b hb =>
          mem_weight_filtration_of_le_6 (by push_cast; exact_mod_cast (show k₁ + (2 * G + 3 * k) ≤ k' by omega)) (mul_mem_weight_filtration_add_2 ha hb)
      have := Submodule.mul_mem_mul hyp (aeval_mem_weight_filtration_1 g hg1 Q₁ hQ₁)
      rw [mul_assoc] at this
      exact (Submodule.mul_le.2 fun a ha b hb => Submodule.mul_mem_mul (sup_le h_loc_5334 hS₁ ha) (hmul hb)) this
    · exact Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.mem_sup_left
        (Submodule.mem_span_singleton_self _))) (h_loc_9858 Q₂ hQ₂)
    · exact Submodule.mul_mem_mul (h_loc_5334 (padic_symbol_transform hn k' val_151 ρ i₀)) (h_loc_9858 Q₃ h_loc_19449)
    · exact Submodule.mul_mem_mul (h_loc_5334 (padic_symbol_transform hn k' val_151 ρ i₁)) (h_loc_9858 Q₄ h_arg_9967)

end w_arith.Flat
