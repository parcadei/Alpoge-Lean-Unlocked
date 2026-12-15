import P.CoordinateRelationTerm_M42161
import P.FiniteLinearImageBound_M80711
import P.TotalDegreePderivLeOfLeSucc_M02608
import P.TsumWeightEqProductGeometric_M30113

section

noncomputable section
namespace ExplicitBounds_1.NumberFieldPolynomials_7.FiltrationBreakpoints
open MvPolynomial MultivariatePolynomial_2 Ari_102.Pri_101.PolynomialElimination_2
open Fintype (card)

section Degrees
variable {σ τ K : Type} [Field K]

private lemma coeff_mul_total_degree_le {P Q : MvPolynomial τ (MvPolynomial σ K)} {a b : ℕ}
    (hP : ∀ c, (P.coeff c).totalDegree ≤ a) (hQ : ∀ c, (Q.coeff c).totalDegree ≤ b) (c : τ →₀ ℕ) :
    ((P * Q).coeff c).totalDegree ≤ a + b := by
  classical
  rw [coeff_mul]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun x _ => ?_)
  exact (totalDegree_mul _ _).trans (Nat.add_le_add (hP _) (hQ _))

private lemma total_degree_coeff_pow_le_1 {P : MvPolynomial τ (MvPolynomial σ K)} {a : ℕ}
    (hP : ∀ c, (P.coeff c).totalDegree ≤ a) (k : ℕ) (c : τ →₀ ℕ) :
    ((P ^ k).coeff c).totalDegree ≤ k * a := by
  classical
  induction k generalizing c with
  | zero =>
    rw [pow_zero, coeff_one]
    split_ifs <;> simp
  | succ k ih =>
    rw [pow_succ, Nat.succ_mul]
    exact coeff_mul_total_degree_le ih hP c

private lemma total_degree_coeff_prod_le {ι : Type} (t : Finset ι)
    (P : ι → MvPolynomial τ (MvPolynomial σ K)) (a : ι → ℕ)
    (hP : ∀ i ∈ t, ∀ c, ((P i).coeff c).totalDegree ≤ a i) (c : τ →₀ ℕ) :
    ((∏ i ∈ t, P i).coeff c).totalDegree ≤ ∑ i ∈ t, a i := by
  classical
  induction t using Finset.induction_on generalizing c with
  | empty =>
    rw [Finset.prod_empty, coeff_one]
    split_ifs <;> simp
  | insert j t hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    exact coeff_mul_total_degree_le (hP j (Finset.mem_insert_self j t))
      (ih fun i hi => hP i (Finset.mem_insert_of_mem hi)) c

end Degrees

private lemma total_degree_pderiv_le_of_le_succ {R : Type} [CommRing R] {n : ℕ} (i : Fin n)
    (P : MvPolynomial (Fin n) R) : (pderiv i P).totalDegree ≤ P.totalDegree := by
  classical
  conv_lhs => rw [P.as_sum, map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs => ?_)
  rw [pderiv_monomial]
  have h1 : ((s - Finsupp.single i 1).sum fun _ => id) ≤ s.sum fun _ e => e := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl)]
    exact Finset.sum_le_sum fun k _ => by simp
  exact (totalDegree_monomial_le _ _).trans (h1.trans (le_totalDegree hs))

private lemma total_degree_map_le_1 {R S ι : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (P : MvPolynomial ι R) : (map f P).totalDegree ≤ P.totalDegree := by
  unfold totalDegree
  exact Finset.sup_mono (support_map_subset f P)

private lemma total_degree_det_le_card_mul_2 {R : Type} [CommRing R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) R)) (d : ℕ)
    (hM : ∀ i j, (M i j).totalDegree ≤ d) :
    M.det.totalDegree ≤ n * d := by
  rw [Matrix.det_apply]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun π _ => ?_)
  have height_bound_prod : (∏ i, M (π i) i).totalDegree ≤ n * d :=
    (totalDegree_finsetProd _ _).trans ((Finset.sum_le_sum fun i _ => hM (π i) i).trans (by simp))
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> rw [h]
  · rwa [one_smul]
  · rwa [Units.neg_smul, one_smul, totalDegree_neg]

private lemma weighted_relation_pow_1 {ι R : Type} [CommRing R] {w : ι → ℕ} {N : ℕ} {P : MvPolynomial ι R}
    (h : weighted_polynomial_relation_1 w N P) (k : ℕ) : weighted_polynomial_relation_1 w (k * N) (P ^ k) := by
  induction k with
  | zero => simpa using weighted_polynomial_relation_1.C (w := w) 0 (1 : R)
  | succ k ih => rw [pow_succ, Nat.succ_mul]; exact ih.mul h

section Spaces
variable (K : Type) [Field K]

private def bounded_monomial_span_1 (n d : ℕ) : Submodule K (MvPolynomial (Fin n) K) :=
  Submodule.span K (Set.range fun k : Fin n → Fin (d + 1) =>
    monomial (Finsupp.equivFunOnFinite.symm fun i => (k i : ℕ)) (1 : K))

private lemma finrank_monomial_span_le_1 (n d : ℕ) : Module.finrank K (bounded_monomial_span_1 K n d) ≤ (d + 1) ^ n :=
  (finrank_range_le_card (R := K) _).trans (by simp)

private lemma finite_bounded_monomial_span (n d : ℕ) : Module.Finite K (bounded_monomial_span_1 K n d) :=
  FiniteDimensional.span_of_finite K (Set.finite_range _)

private lemma mem_monomial_span_of_support_bound {n d : ℕ} {P : MvPolynomial (Fin n) K}
    (h : ∀ c ∈ P.support, ∀ i, c i ≤ d) :
    P ∈ bounded_monomial_span_1 K n d := by
  classical
  rw [P.as_sum]
  refine Submodule.sum_mem _ fun c hc => ?_
  have h_monic_17 : monomial c (P.coeff c) = P.coeff c • monomial c (1 : K) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [h_monic_17]
  refine Submodule.smul_mem _ _
    (Submodule.subset_span ⟨fun i => ⟨c i, Nat.lt_succ_of_le (h c hc i)⟩, ?_⟩)
  ext i
  simp

private lemma support_exponent_le_total_degree_bound {n d : ℕ} {P : MvPolynomial (Fin n) K} (h : P.totalDegree ≤ d) :
    ∀ c ∈ P.support, ∀ i, c i ≤ d := by
  intro c hc i
  refine le_trans ?_ ((le_totalDegree hc).trans h)
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  exact Finset.single_le_sum (f := fun j => c j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

private def coefficient_assembly_linear_map {n m : ℕ} (T : Finset (Fin n × Fin m →₀ ℕ)) (d : ℕ) :
    (T × (Fin n → Fin (d + 1)) → K) →ₗ[K] IntegralPolynomialModel.polynomial_coordinate_ring (MvPolynomial (Fin n) K) n m :=
  Fintype.linearCombination K fun x =>
    monomial x.1.1 (monomial (Finsupp.equivFunOnFinite.symm fun i => (x.2 i : ℕ)) (1 : K))

variable {K}

private lemma sum_selected_monomials {n m : ℕ} (T : Finset (Fin n × Fin m →₀ ℕ)) (d : ℕ)
    (u : T × (Fin n → Fin (d + 1)) → K) (b : Fin n × Fin m →₀ ℕ) :
    (coefficient_assembly_linear_map K T d u).coeff b = ∑ x : T × (Fin n → Fin (d + 1)), if x.1.1 = b then
      u x • monomial (Finsupp.equivFunOnFinite.symm fun i => (x.2 i : ℕ)) (1 : K) else 0 := by
  classical
  simp only [coefficient_assembly_linear_map, Fintype.linearCombination_apply, coeff_sum, coeff_smul, coeff_monomial]
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs <;> simp

private lemma assembly_coeff_mem_restrict_support {n m : ℕ} (T : Finset (Fin n × Fin m →₀ ℕ)) (d : ℕ)
    (u : T × (Fin n → Fin (d + 1)) → K) (b : Fin n × Fin m →₀ ℕ) :
    (coefficient_assembly_linear_map K T d u).coeff b ∈ restrictSupport K {a | ∀ i, a i ≤ d} := by
  classical
  rw [sum_selected_monomials]
  refine Submodule.sum_mem _ fun x _ => ?_
  split_ifs
  · refine Submodule.smul_mem _ _ ((mem_restrictSupport_iff K).2 fun c hc => ?_)
    have hc' := Finset.mem_singleton.1 (support_monomial_subset hc)
    subst hc'
    intro i
    simpa using Nat.lt_succ_iff.1 (x.2 i).isLt
  · exact zero_mem _

private lemma assembly_support_subset {n m : ℕ} (T : Finset (Fin n × Fin m →₀ ℕ)) (d : ℕ)
    (u : T × (Fin n → Fin (d + 1)) → K) {b : Fin n × Fin m →₀ ℕ}
    (hb : b ∈ (coefficient_assembly_linear_map K T d u).support) : b ∈ T := by
  classical
  by_contra hT
  refine (mem_support_iff.1 hb) ?_
  rw [sum_selected_monomials]
  refine Finset.sum_eq_zero fun x _ => ?_
  split_ifs with h
  · exact absurd (h ▸ x.1.2) hT
  · rfl

private lemma assembly_ne_zero {n m : ℕ} (T : Finset (Fin n × Fin m →₀ ℕ)) (d : ℕ)
    {u : T × (Fin n → Fin (d + 1)) → K} (hu : u ≠ 0) : coefficient_assembly_linear_map K T d u ≠ 0 := by
  classical
  obtain ⟨x₀, hx₀⟩ := Function.ne_iff.1 hu
  intro h
  have h1 := congrArg (fun q : IntegralPolynomialModel.polynomial_coordinate_ring (MvPolynomial (Fin n) K) n m =>
    (q.coeff x₀.1.1).coeff (Finsupp.equivFunOnFinite.symm fun i => (x₀.2 i : ℕ))) h
  simp only [sum_selected_monomials, coeff_zero_mem_weight_filtration, coeff_sum] at h1
  rw [Finset.sum_eq_single x₀] at h1
  · simp only [↓reduceIte, coeff_smul, coeff_monomial, smul_eq_mul, mul_one] at h1
    exact hx₀ h1
  · intro x _ hx
    split_ifs with hb
    · rw [coeff_smul, coeff_monomial]
      split_ifs with hk
      · exfalso
        apply hx
        have h2 : ∀ i, (x.2 i : ℕ) = x₀.2 i := fun i => by
          simpa using congrArg (fun f : Fin n →₀ ℕ => f i) hk
        exact Prod.ext (Subtype.ext hb) (funext fun i => Fin.ext (h2 i))
      · simp
    · simp
  · simp

end Spaces

private lemma pole_weight_le_sum {p n m : ℕ} (b : Fin n × Fin m →₀ ℕ) :
    Finsupp.weight (IntegralPolynomialModel.prime_local_pole_data p) b ≤ m * ∑ i, Finsupp.weight (IntegralPolynomialModel.relation_coefficient p i)
        b := by
  simp only [multivariate_polynomial_hypothesis_3.wei_101, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun v _ => ?_
  have hsum : ∑ i : Fin n, m * (b v * IntegralPolynomialModel.relation_coefficient p i v) = m * (b v * p ^ ((v.2 : ℕ) +
      1)) := by
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    simp [IntegralPolynomialModel.relation_coefficient]
  rw [hsum, IntegralPolynomialModel.prime_local_pole_data]
  have wed_100 : (v.2 : ℕ) + 1 ≤ m := v.2.isLt
  calc b v * (((v.2 : ℕ) + 1) * p ^ ((v.2 : ℕ) + 1))
        = ((v.2 : ℕ) + 1) * (b v * p ^ ((v.2 : ℕ) + 1)) := by ring
    _ ≤ m * (b v * p ^ ((v.2 : ℕ) + 1)) := Nat.mul_le_mul_right _ wed_100

private lemma finsupp_weight_eq_sum {p n m : ℕ} (b : Fin n × Fin m →₀ ℕ) :
    Finsupp.weight (IntegralPolynomialModel.prime_local_pole_data p) b = ∑ v ∈ b.support, b v * IntegralPolynomialModel.prime_local_pole_data p v := by
  rw [Finsupp.weight_apply, Finsupp.sum]
  simp only [smul_eq_mul]

private def weighted_polynomial_term (p : ℕ) (K : Type) [Field K] {n m : ℕ} (D w : ℕ) (Δ : MvPolynomial (Fin n) K)
    (η : Fin n × Fin m → IntegralPolynomialModel.polynomial_coordinate_ring (MvPolynomial (Fin n) K) n m) (b : Fin n × Fin m →₀
        ℕ) :
    IntegralPolynomialModel.polynomial_coordinate_ring (MvPolynomial (Fin n) K) n m :=
  C ((∏ i, X i ^ (D * p ^ m - Finsupp.weight (IntegralPolynomialModel.relation_coefficient p i) b)) *
    Δ ^ (2 * w - 2 * Finsupp.weight (IntegralPolynomialModel.prime_local_pole_data p) b)) * ∏ v ∈ b.support, η v ^ b v

private lemma graded_vanishing_estimate (p : ℕ) (K : Type) [Field K] {n m : ℕ} (D w : ℕ)
    (Δ : MvPolynomial (Fin n) K)
    (η : Fin n × Fin m → IntegralPolynomialModel.polynomial_coordinate_ring (MvPolynomial (Fin n) K) n m) (T : Finset (Fin n ×
        Fin m →₀ ℕ))
    (q : IntegralPolynomialModel.polynomial_coordinate_ring (MvPolynomial (Fin n) K) n m) (hq : ∀ b ∈ q.support, b ∈ T) :
    weighted_coordinate_substitution p K D w Δ η q = ∑ b ∈ T, q.coeff b • weighted_polynomial_term p K D w Δ η b := by
  unfold weighted_coordinate_substitution
  rw [Finset.sum_subset (fun b hb => hq b hb) (fun b _ hb => by rw [notMem_support_iff.1 hb]; simp)]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [weighted_polynomial_term, smul_eq_C_mul, map_mul, mul_assoc]

private lemma degree_product_estimate {n g m D A P : ℕ} (hn : 0 < n) (hg : n ≤ g) (hm : 0 < m) (hD : 0 < D) :
    n * P + (n * (D * P) + 2 * (g * m * D * P) * (n * A) +
      4 * (n + 1) * (A + 1) * (g * m * D * P)) <
      7 * (g + 1) * (A + 1) * (g * m * D) * (P + 1) := by
  have polynomial_condition_6 : n ≤ g * m * D := by
    calc n = n * 1 * 1 := by ring
      _ ≤ g * m * D := Nat.mul_le_mul (Nat.mul_le_mul hg hm) hD
  have polynomial_compatibility_6 : n * D ≤ g * m * D := Nat.mul_le_mul_right _ (by nlinarith)
  have hB : n * A ≤ (g + 1) * (A + 1) := Nat.mul_le_mul (by omega) (by omega)
  have submodule_independence : 2 ≤ (g + 1) * (A + 1) := by nlinarith
  have e1 : n * P ≤ g * m * D * P := Nat.mul_le_mul_right _ polynomial_condition_6
  have e2 : n * (D * P) ≤ g * m * D * P := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ polynomial_compatibility_6
  have spe_100 : 2 * (g * m * D * P) * (n * A) ≤ 2 * (g * m * D * P) * ((g + 1) * (A + 1)) :=
    Nat.mul_le_mul_left _ hB
  have finite_prime_condition_of_max_valuation_diff : 4 * (n + 1) * (A + 1) * (g * m * D * P) ≤ 4 * (g + 1) * (A + 1) * (g * m * D * P) := by
    gcongr
  have integral_polynomial_hypothesis_of_aux_conditions : 2 * (g * m * D * P) ≤ (g + 1) * (A + 1) * (g * m * D * P) := Nat.mul_le_mul_right _ submodule_independence
  have eval_zero_combination_eq_sq : 0 < (g + 1) * (A + 1) * (g * m * D) :=
    Nat.mul_pos (by positivity) (Nat.mul_pos (Nat.mul_pos (by omega) hm) hD)
  nlinarith

private lemma witt_polynomial_condition_holds_1 : witt_polynomial_condition := by
  intro g δ l y n hn hy
  have h2 : ∀ k : ℕ, k + 1 ≤ 2 ^ k := fun k => Nat.lt_two_pow_self
  have a3 : l + 10 * g + 10 ≤ 2 ^ l * 2 ^ (4 * g + 4) := by
    have blm_100 : 10 * g + 10 ≤ 2 ^ (4 * g + 4) := by
      calc 10 * g + 10 ≤ (4 * g + 1) * 2 ^ 4 := by omega
        _ ≤ 2 ^ (4 * g) * 2 ^ 4 := Nat.mul_le_mul_right _ (h2 _)
        _ = 2 ^ (4 * g + 4) := (pow_add _ _ _).symm
    calc l + 10 * g + 10 ≤ (l + 1) * (10 * g + 10) := by nlinarith
      _ ≤ 2 ^ l * 2 ^ (4 * g + 4) := Nat.mul_le_mul (h2 l) blm_100
  have hF : 7 * (g + 1) * (2 ^ δ + 1) * (g * 2 ^ l * (l + 10 * g + 10)) ≤
      2 ^ (2 * l + δ + 6 * g + 8) := by
    have a1 : g + 1 ≤ 2 ^ g := h2 g
    have a2 : 2 ^ δ + 1 ≤ 2 ^ (δ + 1) := by
      rw [pow_succ]
      have := Nat.one_le_two_pow (n := δ)
      omega
    calc 7 * (g + 1) * (2 ^ δ + 1) * (g * 2 ^ l * (l + 10 * g + 10)) ≤
        2 ^ 3 * 2 ^ g * 2 ^ (δ + 1) * (2 ^ g * 2 ^ l * (2 ^ l * 2 ^ (4 * g + 4))) := by
          gcongr
          · norm_num
          · omega
      _ = 2 ^ (2 * l + δ + 6 * g + 8) := by ring
  have hn2 : n ≤ 2 ^ n := (Nat.le_succ n).trans (h2 n)
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : 6 + n + (2 * l + δ + 6 * g + 8) * n ≤ 2 ^ y := by
    have := Nat.mul_le_mul_left (2 * l + δ + 6 * g + 8) hn
    nlinarith
  calc 64 * n * (7 * (g + 1) * (2 ^ δ + 1) * (g * 2 ^ l * (l + 10 * g + 10))) ^ n ≤
      2 ^ 6 * 2 ^ n * (2 ^ (2 * l + δ + 6 * g + 8)) ^ n := by
        gcongr
        norm_num
    _ = 2 ^ (6 + n + (2 * l + δ + 6 * g + 8) * n) := by rw [← pow_mul]; ring
    _ ≤ 2 ^ 2 ^ y := Nat.pow_le_pow_right (by norm_num) parabolic_lie_automorphism_exp_of_nilpotent_ad

private lemma graded_coefficient_degree_bound (p : ℕ) (K : Type) [Field K] {n m : ℕ} (D w d A B : ℕ)
    (Δ : MvPolynomial (Fin n) K) (η : Fin n × Fin m → IntegralPolynomialModel.polynomial_coordinate_ring (MvPolynomial (Fin n)
        K) n m)
    (q : IntegralPolynomialModel.polynomial_coordinate_ring (MvPolynomial (Fin n) K) n m) (hq : ∀ b, (q.coeff b).totalDegree ≤
        d)
    (hΔ : Δ.totalDegree ≤ A) (hη : ∀ v c, ((η v).coeff c).totalDegree ≤ B * IntegralPolynomialModel.prime_local_pole_data p v)
    (hwt : ∀ b ∈ q.support, Finsupp.weight (IntegralPolynomialModel.prime_local_pole_data p) b ≤ w) (c : Fin n × Fin m →₀ ℕ) :
    ((weighted_coordinate_substitution p K D w Δ η q).coeff c).totalDegree ≤
      d + (n * (D * p ^ m) + 2 * w * A + B * w) := by
  classical
  rw [graded_vanishing_estimate p K D w Δ η q.support q (fun b hb => hb), coeff_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun b hb => ?_)
  rw [coeff_smul, smul_eq_mul]
  refine (totalDegree_mul _ _).trans (Nat.add_le_add (hq b) ?_)
  rw [weighted_polynomial_term, coeff_C_mul]
  refine (totalDegree_mul _ _).trans (Nat.add_le_add ?_ ?_)
  · refine (totalDegree_mul _ _).trans (Nat.add_le_add ?_ ?_)
    · refine (totalDegree_finsetProd _ _).trans ?_
      exact (Finset.sum_le_sum (g := fun _ => D * p ^ m) fun i _ =>
        (totalDegree_X_pow _ _).le.trans (Nat.sub_le _ _)).trans (by simp)
    · exact (totalDegree_pow _ _).trans (Nat.mul_le_mul (Nat.sub_le _ _) hΔ)
  · refine (total_degree_coeff_prod_le _ _ (fun v => b v * (B * IntegralPolynomialModel.prime_local_pole_data p v))
      (fun v _ c' => total_degree_coeff_pow_le_1 (hη v) _ c') c).trans ?_
    calc ∑ v ∈ b.support, b v * (B * IntegralPolynomialModel.prime_local_pole_data p v) = B * Finsupp.weight
          (IntegralPolynomialModel.prime_local_pole_data p) b := by
          rw [finsupp_weight_eq_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun v _ => by ring
      _ ≤ B * w := Nat.mul_le_mul_left _ (hwt b hb)

private lemma weighted_substitution_bound_2 (p : ℕ) (K : Type) [Field K] {n m : ℕ} (D w N : ℕ)
    (Δ : MvPolynomial (Fin n) K) (η : Fin n × Fin m → IntegralPolynomialModel.polynomial_coordinate_ring (MvPolynomial (Fin n)
        K) n m)
    (q : IntegralPolynomialModel.polynomial_coordinate_ring (MvPolynomial (Fin n) K) n m) (hη : ∀ v, weighted_polynomial_relation_1 (IntegralPolynomialModel.prime_local_pole_data
        p) (IntegralPolynomialModel.prime_local_pole_data p v) (η v))
    (hwt : ∀ b ∈ q.support, Finsupp.weight (IntegralPolynomialModel.prime_local_pole_data p) b ≤ N) :
    weighted_polynomial_relation_1 (IntegralPolynomialModel.prime_local_pole_data p) N (weighted_coordinate_substitution p K D w Δ η q) := by
  unfold weighted_coordinate_substitution
  refine weighted_polynomial_relation_1.pol_100 fun b hb => ?_
  refine ((weighted_polynomial_relation_1.C 0 _).mul (weighted_polynomial_relation_1.witt_filtration_finset_prod fun v _ => weighted_relation_pow_1 (hη v) (b v))).mono ?_
  rw [zero_add, ← finsupp_weight_eq_sum]
  exact hwt b hb

private lemma weighted_relation_all (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p]
    (hCS : prime_characteristic_field_condition p K)
    (h_lt_1099 : number_field_differential_condition_4) (n l y g A : ℕ) (Δ : MvPolynomial (Fin n) K)
    (η : Fin n × Fin (2 ^ l) → IntegralPolynomialModel.polynomial_coordinate_ring (MvPolynomial (Fin n) K) n (2 ^ l))
    (hη : ∀ v, weighted_polynomial_relation_1 (IntegralPolynomialModel.prime_local_pole_data p) (IntegralPolynomialModel.prime_local_pole_data p v) (η v) ∧
      ∀ b, ((η v).coeff b).totalDegree ≤ 4 * (n + 1) * (A + 1) * IntegralPolynomialModel.prime_local_pole_data p v)
    (hΔ : Δ.totalDegree ≤ n * A) (hn : 0 < n) (hg : n ≤ g) (hp : 2 * 2 ^ l ≤ p)
    (h_loc_2028 : 64 * n * (7 * (g + 1) * (A + 1) * (g * 2 ^ l * (l + 10 * g + 10))) ^ n ≤ 2 ^ 2 ^ y) :
    ∃ q : IntegralPolynomialModel.polynomial_coordinate_ring (MvPolynomial (Fin n) K) n (2 ^ l), q ≠ 0 ∧
      (∀ b, q.coeff b ∈ bounded_monomial_subspace p K n (2 ^ l)) ∧
      (∀ b ∈ q.support, ∀ i, Finsupp.weight (IntegralPolynomialModel.relation_coefficient p i) b ≤ (l + 10 * n + 10) * p ^
          2 ^ l) ∧
      weighted_polynomial_relation_1 (IntegralPolynomialModel.prime_local_pole_data p) (g * 2 ^ l * (l + 10 * g + 10) * p ^ 2 ^ l) q ∧
      (∀ (e' : Fin n → ℤ) i₀, weighted_polynomial_relation_1 (IntegralPolynomialModel.relation_coefficient p i₀) ((l + 10 * n + 10 + ∑ i, (e'
          i).natAbs) * p ^ 2 ^ l)
        (IntegralPolynomialModel.variable_substitution p _ (2 ^ l) e' i₀ q)) ∧
      ∀ b, (∃ i, Finsupp.weight (IntegralPolynomialModel.relation_coefficient p i) b + (y + 4) * p ^ 2 ^ l < l * p ^ 2 ^ l)
          →
        (weighted_coordinate_substitution p K (l + 10 * g + 10) (g * 2 ^ l * (l + 10 * g + 10) * p ^ 2 ^ l) Δ η
          q).coeff b = 0 := by
  classical
  obtain ⟨w₀, hw⟩ := h_lt_1099 p n l y _ hn hp h_loc_2028
  set P := p ^ 2 ^ l with hP
  set D := l + 10 * g + 10 with hD
  set W := g * 2 ^ l * D with hW
  set c := l + 10 * n + 10 with hc
  set T := 7 * (g + 1) * (A + 1) * W * (P + 1) with hT
  have hP0 : 0 < P := pow_pos (Fact.out : p.Prime).pos _
  have hm0 : 0 < 2 ^ l := by positivity
  have h_ne_zero_699 : 0 < W := Nat.mul_pos (Nat.mul_pos (by omega) hm0) (by omega)
  have adj_101 : 0 < T := Nat.mul_pos (Nat.mul_pos (by positivity) h_ne_zero_699) (by omega)
  let G : Finset (Fin n × Fin (2 ^ l) →₀ ℕ) := (multivariate_polynomial_hypothesis_3.finite_weight_le (p := p) n (2 ^
      l) w₀).toFinset
  have hG : ∀ b, b ∈ G ↔ Finsupp.weight (IntegralPolynomialModel.prime_local_pole_data p) b ≤ w₀ :=
      fun b => Set.Finite.mem_toFinset _
  have h_loc_15751 : ∀ (Q : (Fin n × Fin (2 ^ l) →₀ ℕ) → Prop) [DecidablePred Q],
      (∀ b, Q b → Finsupp.weight (IntegralPolynomialModel.prime_local_pole_data p) b ≤ w₀) → {b | Q b}.ncard = (G.filter
          Q).card := by
    intro Q _ hQ
    rw [← Set.ncard_coe_finset]
    congr 1
    ext b
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, hG]
    exact ⟨fun h => ⟨hQ b h, h⟩, fun h => h.2⟩
  let Typ := G.filter
      fun b => Finsupp.weight (IntegralPolynomialModel.prime_local_pole_data p) b ≤ w₀ ∧ ∀ i,
          Finsupp.weight (IntegralPolynomialModel.relation_coefficient p i) b ≤ c * P
  let box : Finset (Fin n → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-(w₀ : ℤ)) w₀
  let paired_coordinate_locus_1 : (Fin n → ℤ) × Fin n → Finset (Fin n × Fin (2 ^ l) →₀ ℕ) := fun embed_doubled_index => G.filter fun b =>
    Finsupp.weight (IntegralPolynomialModel.prime_local_pole_data p) b ≤ w₀ ∧ (c + ∑ i, (embed_doubled_index.1 i).natAbs) * P < Finsupp.weight
        (IntegralPolynomialModel.relation_coefficient p embed_doubled_index.2) b
  let two_mul_I_ne_zero := (box ×ˢ (Finset.univ : Finset (Fin n))).sigma paired_coordinate_locus_1
  let modular_matrix_family := G.filter fun b => Finsupp.weight (IntegralPolynomialModel.prime_local_pole_data p) b ≤ w₀ ∧
    ∃ i, Finsupp.weight (IntegralPolynomialModel.relation_coefficient p i) b + (y + 4) * P < l * P
  have height_bound_scaled_monomial : ∀ (e : Fin n → ℤ) (i₀ : Fin n) (b : Fin n × Fin (2 ^ l) →₀ ℕ),
      Finsupp.weight (IntegralPolynomialModel.prime_local_pole_data p) b ≤ w₀ →
      (c + ∑ i, (e i).natAbs) * P < Finsupp.weight (IntegralPolynomialModel.relation_coefficient p i₀) b → e ∈ box := by
    intro e i₀ b hb hlt
    have h1 : Finsupp.weight (IntegralPolynomialModel.relation_coefficient p i₀) b ≤ w₀ :=
        (multivariate_polynomial_hypothesis_3.finsupp_weight_mono_1 (multivariate_polynomial_hypothesis_3.relation_coefficient_le_pole p i₀) b).trans hb
    have h2 : ∑ i, (e i).natAbs ≤ (c + ∑ i, (e i).natAbs) * P :=
      (Nat.le_mul_of_pos_right _ hP0).trans (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))
    refine Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 ?_
    have h3 : (e i).natAbs ≤ w₀ :=
      (Finset.single_le_sum (fun j _ => Nat.zero_le ((e j).natAbs)) (Finset.mem_univ i)).trans
        (by omega)
    rcases Int.natAbs_eq (e i) with h4 | h4 <;> constructor <;> omega
  have h_loc_16987 : (∑ᶠ (e : Fin n → ℤ) (i₀ : Fin n),
      {b : Fin n × Fin (2 ^ l) →₀ ℕ | Finsupp.weight (IntegralPolynomialModel.prime_local_pole_data p) b ≤ w₀ ∧
        (c + ∑ i, (e i).natAbs) * P < Finsupp.weight (IntegralPolynomialModel.relation_coefficient p i₀) b}.ncard) =
            two_mul_I_ne_zero.card := by
    rw [Finset.card_sigma]
    simp_rw [finsum_eq_sum_of_fintype]
    rw [finsum_eq_sum_of_support_subset _ (s := box) ?_, Finset.sum_product]
    · exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun i₀ _ => h_loc_15751 _ fun b h => h.1
    · intro e he
      obtain ⟨i₀, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Function.mem_support.1 he)
      obtain ⟨b, hb⟩ := Set.nonempty_of_ncard_ne_zero hi
      exact Finset.mem_coe.2 (height_bound_scaled_monomial e i₀ b hb.1 hb.2)
  have h_loc_14700 : {b : Fin n × Fin (2 ^ l) →₀ ℕ | Finsupp.weight (IntegralPolynomialModel.prime_local_pole_data p) b ≤ w₀ ∧
      ∀ i, Finsupp.weight (IntegralPolynomialModel.relation_coefficient p i) b ≤ c * P}.ncard = Typ.card := h_loc_15751 _
          fun b h => h.1
  have imaginary_unit_cube : {b : Fin n × Fin (2 ^ l) →₀ ℕ | Finsupp.weight (IntegralPolynomialModel.prime_local_pole_data p) b ≤ w₀ ∧
      ∃ i, Finsupp.weight (IntegralPolynomialModel.relation_coefficient p i) b + (y + 4) * P < l * P}.ncard = modular_matrix_family.card :=
    h_loc_15751 _ fun b h => h.1
  rw [h_loc_16987, h_loc_14700, imaginary_unit_cube] at hw
  let h_loc_11109 := coefficient_assembly_linear_map K Typ P
  have hQs : ∀ u b, b ∈ (h_loc_11109 u).support → b ∈ Typ :=
    fun u b hb => assembly_support_subset Typ P u hb
  have one_sub_commutes_ad : ∀ u b, (h_loc_11109 u).coeff b ∈ bounded_monomial_subspace p K n (2 ^ l) :=
    fun u b => assembly_coeff_mem_restrict_support Typ P u b
  have h_le_3407 : ∀ u b, ((h_loc_11109 u).coeff b).totalDegree ≤ n * P := by
    intro u b
    have hmem := (mem_restrictSupport_iff K).1 (one_sub_commutes_ad u b)
    unfold totalDegree
    refine Finset.sup_le fun a ha => ?_
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    exact (Finset.sum_le_sum (g := fun _ => P) fun i _ => hmem ha i).trans (by simp)
  have h_le_302 : ∀ b ∈ Typ, Finsupp.weight (IntegralPolynomialModel.prime_local_pole_data p) b ≤ W * P := by
    intro b hb
    have h := (Finset.mem_filter.1 hb).2.2
    calc Finsupp.weight (IntegralPolynomialModel.prime_local_pole_data p) b ≤ 2 ^ l * ∑ i, Finsupp.weight
          (IntegralPolynomialModel.relation_coefficient p i) b := pole_weight_le_sum b
      _ ≤ 2 ^ l * ∑ _i : Fin n, c * P := Nat.mul_le_mul_left _ (Finset.sum_le_sum fun i _ => h i)
      _ = n * 2 ^ l * c * P := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
          ring
      _ ≤ g * 2 ^ l * D * P := Nat.mul_le_mul_right _
          (Nat.mul_le_mul (Nat.mul_le_mul_right _ hg) (by simp only [hc, hD]; omega))
  have h_le_772 : ∀ u, ∀ b ∈ (h_loc_11109 u).support, Finsupp.weight (IntegralPolynomialModel.prime_local_pole_data p) b ≤ w₀ :=
    fun u b hb => (hG b).1 (Finset.mem_filter.1 (hQs u b hb)).1
  let Z := weighted_polynomial_term p K D (W * P) Δ η
  let ParameterIdentities : IntegralPolynomialModel.polynomial_coordinate_ring (MvPolynomial (Fin n) K) n (2 ^ l) →ₗ[K] IntegralPolynomialModel.polynomial_coordinate_ring
      (MvPolynomial (Fin n) K) n (2 ^ l) :=
    ∑ a ∈ Typ, ((lcoeff (MvPolynomial (Fin n) K) a).smulRight (Z a)).restrictScalars K
  have h_loc_3778 : ∀ q, ParameterIdentities q = ∑ a ∈ Typ, q.coeff a • Z a := fun q => by
    simp [ParameterIdentities]
  let ι := {x // x ∈ two_mul_I_ne_zero} ⊕ {x // x ∈ modular_matrix_family}
  let f : ι → (Typ × (Fin n → Fin (P + 1)) → K) →ₗ[K] MvPolynomial (Fin n) K := Sum.elim
    (fun x => ((lcoeff (MvPolynomial (Fin n) K) x.1.2).comp
      (IntegralPolynomialModel.variable_substitution p (MvPolynomial (Fin n) K) (2 ^ l) x.1.1.1
          x.1.1.2).toLinearMap).restrictScalars K ∘ₗ
        h_loc_11109)
    (fun x => (lcoeff (MvPolynomial (Fin n) K) x.1).restrictScalars K ∘ₗ ParameterIdentities ∘ₗ h_loc_11109)
  let h_loc_21512 : ι → Submodule K (MvPolynomial (Fin n) K) :=
    Sum.elim (fun _ => bounded_monomial_span_1 K n P) (fun _ => bounded_monomial_span_1 K n (T - 1))
  have hf1 : ∀ x u, f (Sum.inl x) u = (IntegralPolynomialModel.variable_substitution p _ (2 ^ l) x.1.1.1 x.1.1.2 (h_loc_11109
      u)).coeff x.1.2 :=
    fun _ _ => rfl
  have hf2 : ∀ x u, f (Sum.inr x) u = (weighted_coordinate_substitution p K D (W * P) Δ η (h_loc_11109 u)).coeff x.1 := by
    intro x u
    change (ParameterIdentities (h_loc_11109 u)).coeff x.1 = _
    rw [h_loc_3778, graded_vanishing_estimate p K D (W * P) Δ η Typ (h_loc_11109 u) (hQs u)]
  have h_mem_1151 : ∀ k u, f k u ∈ h_loc_21512 k := by
    rintro (x | x) u
    · rw [hf1]
      refine mem_monomial_span_of_support_bound K fun c' hc' i => ?_
      have h := (hCS n (2 ^ l) (MvPolynomial (Fin n) K) x.1.1.1 x.1.1.2 (h_loc_11109 u)).2.1
        (bounded_monomial_subspace p K n (2 ^ l)) (one_sub_commutes_ad u) x.1.2
      exact (mem_restrictSupport_iff K).1 h hc' i
    · rw [hf2]
      refine mem_monomial_span_of_support_bound K (support_exponent_le_total_degree_bound K ?_)
      have h := graded_coefficient_degree_bound p K D (W * P) (n * P) (n * A)
        (4 * (n + 1) * (A + 1)) Δ η
        (h_loc_11109 u) (h_le_3407 u) hΔ (fun v c' => (hη v).2 c') (fun b hb => h_le_302 b (hQs u b hb)) x.1
      have h2 := degree_product_estimate (A := A) (P := P) hn hg hm0 (show 0 < D by omega)
      exact Nat.le_sub_one_of_lt (lt_of_le_of_lt h h2)
  have h_finite_114 : ∀ k, Module.Finite K (h_loc_21512 k) := by
    rintro (x | x) <;> exact finite_bounded_monomial_span K n _
  have hcard : Module.finrank K (Typ × (Fin n → Fin (P + 1)) → K) = Typ.card * (P + 1) ^ n := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_coe, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin]
  have pol_110 : T - 1 + 1 = T := Nat.sub_add_cancel adj_101
  have h_loc_18314 : ∑ k, Module.finrank K (h_loc_21512 k) <
      Module.finrank K (Typ × (Fin n → Fin (P + 1)) → K) := by
    rw [hcard, Fintype.sum_sum_type]
    calc _ ≤ two_mul_I_ne_zero.card * (P + 1) ^ n + modular_matrix_family.card * (T - 1 + 1) ^ n := by
          refine Nat.add_le_add ?_ ?_
          · refine (Finset.sum_le_sum (g := fun _ => (P + 1) ^ n) fun x _ =>
              finrank_monomial_span_le_1 K n P).trans ?_
            simp
          · refine (Finset.sum_le_sum (g := fun _ => (T - 1 + 1) ^ n) fun x _ =>
              finrank_monomial_span_le_1 K n (T - 1)).trans ?_
            simp
      _ = (two_mul_I_ne_zero.card + (7 * (g + 1) * (A + 1) * W) ^ n * modular_matrix_family.card) * (P + 1) ^ n := by
          rw [pol_110, hT, mul_pow]
          ring
      _ < Typ.card * (P + 1) ^ n := Nat.mul_lt_mul_of_pos_right hw (by positivity)
  obtain ⟨u, hu0, hu⟩ := finite_submodule_dimension_estimate (K := K) (ι := ι)
      (fun _ => 0) f h_loc_21512 h_finite_114 (fun k u _ => h_mem_1151 k u)
    h_loc_18314
  refine ⟨h_loc_11109 u, assembly_ne_zero Typ P hu0, one_sub_commutes_ad u,
    fun b hb i => (Finset.mem_filter.1 (hQs u b hb)).2.2 i, fun b hb => h_le_302 b (hQs u b hb),
    fun e i₀ b hb => ?_, fun b h_loc_18716 => ?_⟩
  · by_contra hlt
    rw [not_le] at hlt
    have hwb : Finsupp.weight (IntegralPolynomialModel.prime_local_pole_data p) b ≤ w₀ := (hCS n (2 ^ l) _ e i₀ (h_loc_11109 u)).1 w₀
        (h_le_772 u) b hb
    have hmem : (⟨(e, i₀), b⟩ : (_ : (Fin n → ℤ) × Fin n) × (Fin n × Fin (2 ^ l) →₀ ℕ)) ∈ two_mul_I_ne_zero :=
      Finset.mem_sigma.2 ⟨Finset.mem_product.2 ⟨height_bound_scaled_monomial e i₀ b hwb hlt, Finset.mem_univ _⟩,
        Finset.mem_filter.2 ⟨(hG b).2 hwb, hwb, hlt⟩⟩
    have h0 := hu (Sum.inl ⟨_, hmem⟩)
    rw [hf1] at h0
    exact (mem_support_iff.1 hb) h0
  · by_cases hwb : Finsupp.weight (IntegralPolynomialModel.prime_local_pole_data p) b ≤ w₀
    · have hmem : b ∈ modular_matrix_family := Finset.mem_filter.2 ⟨(hG b).2 hwb, hwb, h_loc_18716⟩
      have h0 := hu (Sum.inr ⟨b, hmem⟩)
      rwa [hf2] at h0
    · by_contra h0
      exact hwb (weighted_substitution_bound_2 p K D (W * P) w₀ Δ η (h_loc_11109 u) (fun v => (hη v).1) (h_le_772 u) b
        (mem_support_iff.2 h0))

theorem multivariate_polynomial_condition_holds_6 : multivariate_polynomial_condition_28 := by
  intro p _ K σ ν _ _ _ _ _ _ ρ g δ l y e hCS h_lt_1099 η hη hν hg hρ hp hy
  have hf : ∀ i, (reindex_witt_polynomial e ρ i).totalDegree ≤ 2 ^ δ := by
    intro i
    unfold reindex_witt_polynomial
    rcases e.symm i with s | k
    · simp only [Sum.elim_inl, totalDegree_X]
      exact Nat.one_le_two_pow
    · simp only [Sum.elim_inr]
      exact (totalDegree_rename_le _ _).trans (hρ k)
  have hΔ : (witt_system_polynomial (p := p) (reindex_witt_polynomial e ρ)).totalDegree ≤ card (σ ⊕ ν) * 2 ^ δ := by
    unfold witt_system_polynomial
    refine (total_degree_map_le_1 _ _).trans (total_degree_det_le_card_mul_2 _ _ fun i j => ?_)
    exact (total_degree_pderiv_le_of_le_succ _ _).trans (hf i)
  have hn : 0 < card (σ ⊕ ν) := by
    rw [Fintype.card_sum]
    omega
  exact weighted_relation_all p K hCS h_lt_1099 (card (σ ⊕ ν)) l y g (2 ^ δ) _ η hη hΔ hn hg hp
    (witt_polynomial_condition_holds_1 g δ l y _ hg hy)

end ExplicitBounds_1.NumberFieldPolynomials_7.FiltrationBreakpoints
