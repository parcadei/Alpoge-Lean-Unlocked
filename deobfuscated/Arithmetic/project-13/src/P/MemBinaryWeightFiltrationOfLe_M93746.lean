import P.ValuativeRankOneBounds_M81933
import P.CoreCriterion_M61350
import P.WittInverseCoeffClearingCondition_M62833

noncomputable section

namespace w_arith.FixedDegree_1
open MvPolynomial MultivariatePolynomial_2 Ari_102.Pri_101.PolynomialElimination_2 w_arith.exists_symplectic_action_with_shift.WittAuxiliaryPolynomial w_arith.V.CoprimeSumHypotheses
open w_arith.exists_symplectic_action_with_shift.cartier_image_condition (AnalyticCoordinateData witt_vector_mv_polynomial_eval wronskian_bounds_of_group_data)
open Fintype (card)

private lemma witt_eval_rename_1 {p : ℕ} [Fact p.Prime] {K S α β : Type} [Field K] [CommRing S]
    [Algebra K S] (f : α → β) (x : β → WittVector p S) (P : MvPolynomial α (WittVector p K)) :
    witt_vector_mv_polynomial_eval p K x (rename f P) = witt_vector_mv_polynomial_eval p K (x ∘ f) P := by
  simp only [witt_vector_mv_polynomial_eval, coe_eval₂Hom, eval₂_rename]

private lemma aeval_witt_constant_coeff {p : ℕ} [Fact p.Prime] {K S α : Type} [Field K]
    [CommRing S] [Algebra K S] (x : α → WittVector p S) (P : MvPolynomial α (WittVector p K)) :
    aeval (fun l => (x l).coeff 0) (P.map (WittVector.constantCoeff (p := p) (R := K))) =
      (witt_vector_mv_polynomial_eval p K x P).coeff 0 := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [witt_vector_mv_polynomial_eval, WittVector.map_coeff]
  | add P Q hP hQ => simp only [map_add, hP, hQ, WittVector.add_coeff_zero]
  | mul_X P i h => simp only [map_X, map_mul, aeval_X, h,
      WittVector.mul_coeff_zero, witt_vector_mv_polynomial_eval, coe_eval₂Hom, eval₂_X]

private lemma jacobian_det_reindex_witt {p : ℕ} [Fact p.Prime] {K σ ν : Type} [Field K] [Fintype ν]
    [DecidableEq ν] {n : ℕ} (e : σ ⊕ ν ≃ Fin n)
    (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) :
    (Matrix.of fun i j => pderiv j (reindex_witt_polynomial e ρ i)).det = rename e (complement_jacobian ρ) := by
  classical
  have : Fintype σ := Fintype.ofInjective (fun s => e (.inl s)) fun _ _ h =>
    Sum.inl_injective (e.injective h)
  rw [← Matrix.det_submatrix_equiv_self e]
  have h : (Matrix.of fun i j => pderiv j (reindex_witt_polynomial e ρ i)).submatrix e e =
      Matrix.fromBlocks 1 0 (Matrix.of fun (k : ν) (s : σ) => rename e (pderiv (.inl s) (ρ k)))
        ((Matrix.of fun i j => pderiv (.inr j) (ρ i)).map (rename e)) := by
    ext a b
    rcases a with s | k <;> rcases b with t | k' <;>
      simp [reindex_witt_polynomial, Matrix.one_apply, pderiv_X, Pi.single_apply, pderiv_rename e.injective]
  rw [h, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul, complement_jacobian, AlgHom.map_det]
  rfl

private lemma universal_polynomial_coeff_zero_1 {p : ℕ} {K ι : Type} [Field K] (m : ℕ) (a : ι) :
    (exists_universal_support_polynomial p (fun _ : ι => m + 1) K a).coeff 0 = X (coordinate_relation_term_3 m a) := by
  simp only [Ari_102.Pri_101.PolynomialElimination_2.exists_universal_support_polynomial, WittVector.coeff_mk, Nat.succ_pos, ↓reduceDIte]
  rfl

private lemma universal_polynomial_coeff_succ {p : ℕ} {K ι : Type} [Field K] (m : ℕ) (a : ι) (j : Fin m) :
    (exists_universal_support_polynomial p (fun _ : ι => m + 1) K a).coeff ((j : ℕ) + 1) = X (coordinate_relation_term_1 m (a, j)) := by
  have h : (j : ℕ) + 1 < m + 1 := by omega
  simp only [Ari_102.Pri_101.PolynomialElimination_2.exists_universal_support_polynomial, WittVector.coeff_mk, h, ↓reduceDIte]
  rfl

private lemma graded_vanishing_estimate_1 {p : ℕ} {K A : Type} [Field K] [CommRing A]
    [Algebra K A] {n M : ℕ} (D w : ℕ) (Δ : MvPolynomial (Fin n) K)
    (η : Fin n × Fin M → GradedVanishingFiltration (MvPolynomial (Fin n) K) n M) (q : GradedVanishingFiltration (MvPolynomial (Fin n) K) n M)
    (x₀ : Fin n → A) (g y : Fin n × Fin M → A)
    (hη : ∀ v, aeval x₀ Δ ^ (2 * siegel_family_bound p v) * y v = eval₂ (aeval x₀).toRingHom g (η v))
    (hw : MultivariatePolynomial_2.weighted_polynomial_relation_1 (siegel_family_bound p) w q) :
    eval₂ (aeval x₀).toRingHom g (weighted_coordinate_substitution p K D w Δ η q) = aeval x₀ Δ ^ (2 * w) *
      ∑ b ∈ q.support, aeval x₀ (q.coeff b) *
        (∏ i, x₀ i ^ (D * p ^ M - Finsupp.weight (block_coordinate_index p i) b)) * ∏ v ∈ b.support, y v ^ b v := by
  unfold weighted_coordinate_substitution
  rw [eval₂_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b hb => ?_
  have complex_coordinates : ∀ v, eval₂ ((aeval x₀ : MvPolynomial (Fin n) K →ₐ[K] A) : _ →+* A) g (η v) =
      aeval x₀ Δ ^ (2 * siegel_family_bound p v) * y v := fun v => (hη v).symm
  simp only [eval₂_mul, eval₂_C, eval₂_prod, eval₂_pow, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, map_mul, map_prod, map_pow, aeval_X, complex_coordinates]
  have height_bound_prod : ∏ v ∈ b.support, (aeval x₀ Δ ^ (2 * siegel_family_bound p v) * y v) ^ b v =
      aeval x₀ Δ ^ (2 * Finsupp.weight (siegel_family_bound p) b) * ∏ v ∈ b.support, y v ^ b v := by
    rw [Finset.prod_congr rfl fun v _ => by rw [mul_pow, ← pow_mul], Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum]
    congr 2
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [smul_eq_mul]
    ring
  have ten_101 : aeval x₀ Δ ^ (2 * w - 2 * Finsupp.weight (siegel_family_bound p) b) *
      aeval x₀ Δ ^ (2 * Finsupp.weight (siegel_family_bound p) b) = aeval x₀ Δ ^ (2 * w) := by
    rw [← pow_add, Nat.sub_add_cancel (by have := hw b hb; omega)]
  rw [height_bound_prod, ← ten_101]
  ring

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

private lemma finsupp_weight_eq_sum {p n m : ℕ} (b : Fin n × Fin m →₀ ℕ) :
    Finsupp.weight (siegel_family_bound p) b = ∑ v ∈ b.support, b v * siegel_family_bound p v := by
  rw [Finsupp.weight_apply, Finsupp.sum]
  simp only [smul_eq_mul]

private def weighted_polynomial_term (p : ℕ) (K : Type) [Field K] {n m : ℕ} (D w : ℕ) (Δ : MvPolynomial (Fin n) K)
    (η : Fin n × Fin m → GradedVanishingFiltration (MvPolynomial (Fin n) K) n m) (b : Fin n × Fin m →₀ ℕ) :
    GradedVanishingFiltration (MvPolynomial (Fin n) K) n m :=
  C ((∏ i, X i ^ (D * p ^ m - Finsupp.weight (block_coordinate_index p i) b)) *
    Δ ^ (2 * w - 2 * Finsupp.weight (siegel_family_bound p) b)) * ∏ v ∈ b.support, η v ^ b v

private lemma graded_vanishing_estimate (p : ℕ) (K : Type) [Field K] {n m : ℕ} (D w : ℕ)
    (Δ : MvPolynomial (Fin n) K)
    (η : Fin n × Fin m → GradedVanishingFiltration (MvPolynomial (Fin n) K) n m) (T : Finset (Fin n × Fin m →₀ ℕ))
    (q : GradedVanishingFiltration (MvPolynomial (Fin n) K) n m) (hq : ∀ b ∈ q.support, b ∈ T) :
    weighted_coordinate_substitution p K D w Δ η q = ∑ b ∈ T, q.coeff b • weighted_polynomial_term p K D w Δ η b := by
  unfold weighted_coordinate_substitution
  rw [Finset.sum_subset (fun b hb => hq b hb) (fun b _ hb => by rw [notMem_support_iff.1 hb]; simp)]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [weighted_polynomial_term, smul_eq_C_mul, map_mul, mul_assoc]

private lemma graded_coefficient_degree_bound (p : ℕ) (K : Type) [Field K] {n m : ℕ} (D w d A B : ℕ)
    (Δ : MvPolynomial (Fin n) K) (η : Fin n × Fin m → GradedVanishingFiltration (MvPolynomial (Fin n) K) n m)
    (q : GradedVanishingFiltration (MvPolynomial (Fin n) K) n m) (hq : ∀ b, (q.coeff b).totalDegree ≤ d)
    (hΔ : Δ.totalDegree ≤ A) (hη : ∀ v c, ((η v).coeff c).totalDegree ≤ B * siegel_family_bound p v)
    (hwt : ∀ b ∈ q.support, Finsupp.weight (siegel_family_bound p) b ≤ w) (c : Fin n × Fin m →₀ ℕ) :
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
  · refine (total_degree_coeff_prod_le _ _ (fun v => b v * (B * siegel_family_bound p v))
      (fun v _ c' => total_degree_coeff_pow_le_1 (hη v) _ c') c).trans ?_
    calc ∑ v ∈ b.support, b v * (B * siegel_family_bound p v) = B * Finsupp.weight (siegel_family_bound p) b := by
          rw [finsupp_weight_eq_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun v _ => by ring
      _ ≤ B * w := Nat.mul_le_mul_left _ (hwt b hb)

private lemma weighted_substitution_bound_2 (p : ℕ) (K : Type) [Field K] {n m : ℕ} (D w N : ℕ)
    (Δ : MvPolynomial (Fin n) K) (η : Fin n × Fin m → GradedVanishingFiltration (MvPolynomial (Fin n) K) n m)
    (q : GradedVanishingFiltration (MvPolynomial (Fin n) K) n m) (hη : ∀ v, weighted_polynomial_relation_1 (siegel_family_bound p) (siegel_family_bound p v) (η v))
    (hwt : ∀ b ∈ q.support, Finsupp.weight (siegel_family_bound p) b ≤ N) :
    weighted_polynomial_relation_1 (siegel_family_bound p) N (weighted_coordinate_substitution p K D w Δ η q) := by
  unfold weighted_coordinate_substitution
  refine weighted_polynomial_relation_1.pol_100 fun b hb => ?_
  refine ((weighted_polynomial_relation_1.C 0 _).mul (weighted_polynomial_relation_1.witt_filtration_finset_prod fun v _ => weighted_relation_pow_1 (hη v) (b v))).mono ?_
  rw [zero_add, ← finsupp_weight_eq_sum]
  exact hwt b hb

private lemma relation_weight_eq_sum_2 {p : ℕ} {n M : ℕ} (b : Fin n × Fin M →₀ ℕ) (i : Fin n) :
    Finsupp.weight (block_coordinate_index p i) b = ∑ j : Fin M, b (i, j) * p ^ ((j : ℕ) + 1) := by
  classical
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fintype.sum_prod_type,
    Fintype.sum_eq_single i fun i' hi' => by simp [block_coordinate_index, hi']]
  simp [block_coordinate_index]

private lemma block_weight_le_siegel_weight_1 {p n M : ℕ} (b : Fin n × Fin M →₀ ℕ) :
    ∑ i, Finsupp.weight (block_coordinate_index p i) b ≤ Finsupp.weight (siegel_family_bound p) b := by
  classical
  simp only [relation_weight_eq_sum_2]
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  simp only [siegel_family_bound, smul_eq_mul]
  calc b (i, j) * p ^ ((j : ℕ) + 1) = b (i, j) * (1 * p ^ ((j : ℕ) + 1)) := by ring
    _ ≤ b (i, j) * (((j : ℕ) + 1) * p ^ ((j : ℕ) + 1)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))

section h_arg_860

variable {p : ℕ} [Fact p.Prime] {K ι : Type} [Field K] {dep : ι → ℕ} {ω : ι → ℝ}

private lemma meb_100 {γ γ' : ℝ} (h : γ ≤ γ') {Q : Pol_101 K dep} (hQ : Q ∈ weight_filtration_1 p dep K ω γ) :
    Q ∈ weight_filtration_1 p dep K ω γ' :=
  mem_iff_support_weight_le.2 fun a ha => (mem_iff_support_weight_le.1 hQ a ha).trans h

private lemma weighted_polynomial_submodule_antitone {γ γ' : ℝ} (h : γ' ≤ γ) {Q : Pol_101 K dep} (hQ : Q ∈ weighted_polynomial_submodule_1 p dep K ω γ) :
    Q ∈ weighted_polynomial_submodule_1 p dep K ω γ' :=
  mem_filtration_iff_support.2 fun a ha => h.trans (mem_filtration_iff_support.1 hQ a ha)

private lemma eq_zero_of_mem_support_const {r : K} {a : Mat_100 dep} (ha : a ∈ (C r : Pol_101 K dep).support) :
    a = 0 := by
  classical
  rw [support_C] at ha
  split_ifs at ha <;> simp_all

private lemma constant_mem_unit_weight_filtration (r : K) : (C r : Pol_101 K dep) ∈ weight_filtration_1 p dep K ω 0 :=
  mem_iff_support_weight_le.2 fun _ ha => by rw [eq_zero_of_mem_support_const ha, finrank_adjoin_le_card_of_galois_labels, map_zero]

private lemma prod_mem_both_filtrations {α : Type} (s : Finset α) (f : α → Pol_101 K dep) (γ : α → ℝ)
    (h : ∀ i ∈ s, f i ∈ weight_filtration_1 p dep K ω (γ i) ∧ f i ∈ weighted_polynomial_submodule_1 p dep K ω (γ i)) :
    ∏ i ∈ s, f i ∈ weight_filtration_1 p dep K ω (∑ i ∈ s, γ i) ∧ ∏ i ∈ s, f i ∈ weighted_polynomial_submodule_1 p dep K ω (∑ i ∈ s, γ i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty, ← C_1]
    exact ⟨constant_mem_unit_weight_filtration 1, mem_filtration_iff_support.2 fun _ ha => by rw [eq_zero_of_mem_support_const ha, finrank_adjoin_le_card_of_galois_labels, map_zero]⟩
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    obtain ⟨h1, h2⟩ := ih fun j hj => h j (by simp [hj])
    exact ⟨mul_mem_weight_filtration_add_2 (h i (by simp)).1 h1, mul_mem_weighted_submodule (h i (by simp)).2 h2⟩

private lemma var_pow_mem_weight_filtration (v : RelationTerm dep) (c : ℕ) :
    (X v ^ c : Pol_101 K dep) ∈ weight_filtration_1 p dep K ω (c * (ω v.1.1 * exists_monic_division_degree_bound p v)) ∧
      (X v ^ c : Pol_101 K dep) ∈ weighted_polynomial_submodule_1 p dep K ω (c * (ω v.1.1 * exists_monic_division_degree_bound p v)) := by
  classical
  have h : ∀ a ∈ (X v ^ c : Pol_101 K dep).support, finrank_adjoin_le_card_of_galois_labels p ω a = c * (ω v.1.1 * exists_monic_division_degree_bound p v) := by
    intro a ha
    rw [X_pow_eq_monomial, support_monomial] at ha
    simp only [one_ne_zero, ↓reduceIte, Finset.mem_singleton] at ha
    subst ha
    simp [finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_apply, Finsupp.sum_single_index]
  exact ⟨mem_iff_support_weight_le.2 fun a ha => (h a ha).le, mem_filtration_iff_support.2 fun a ha => (h a ha).ge⟩

end h_arg_860

private lemma siegel_weight_coordinate {p : ℕ} [Fact p.Prime] {τ : Type} {M : ℕ} (a : τ) (j : Fin M) :
    exists_monic_division_degree_bound p (coordinate_relation_term_1 M (a, j)) = (p : ℝ) ^ ((j : ℕ) + 1) / (p : ℝ) ^ M := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  change (p : ℝ) ^ ((j : ℕ) + 1 + 1) / (p : ℝ) ^ (M + 1) = _
  rw [pow_succ _ ((j : ℕ) + 1), pow_succ _ M, mul_div_mul_right _ _ hp.ne']

private lemma coordinate_weight_eq_inv_pow {p : ℕ} [Fact p.Prime] {τ : Type} {M : ℕ} (a : τ) :
    exists_monic_division_degree_bound p (coordinate_relation_term_3 M a) = 1 / (p : ℝ) ^ M := by
  change (p : ℝ) ^ (0 + 1) / (p : ℝ) ^ (M + 1) = _
  rw [zero_add, pow_one, pow_succ, div_mul_cancel_right₀ (by exact_mod_cast
    (Fact.out : p.Prime).ne_zero), one_div]

private lemma block_element_mem_weight_filtration {p : ℕ} [Fact p.Prime] {K τ α : Type} [Field K] [Fintype α]
    (M : ℕ) (t : α → τ) (c : α → Fin M → ℕ) :
    (∏ a, ∏ j : Fin M, X (coordinate_relation_term_1 M (t a, j)) ^ c a j : Pol_101 K (fun _ : τ => M + 1)) ∈
        weight_filtration_1 p (fun _ : τ => M + 1) K 1
          (((∑ a, ∑ j : Fin M, c a j * p ^ ((j : ℕ) + 1) : ℕ) : ℝ) / (p : ℝ) ^ M) ∧
      (∏ a, ∏ j : Fin M, X (coordinate_relation_term_1 M (t a, j)) ^ c a j : Pol_101 K (fun _ : τ => M + 1)) ∈
        weighted_polynomial_submodule_1 p (fun _ : τ => M + 1) K 1
          (((∑ a, ∑ j : Fin M, c a j * p ^ ((j : ℕ) + 1) : ℕ) : ℝ) / (p : ℝ) ^ M) := by
  have hγ : (((∑ a, ∑ j : Fin M, c a j * p ^ ((j : ℕ) + 1) : ℕ) : ℝ) / (p : ℝ) ^ M) =
      ∑ a, ∑ j : Fin M, (c a j : ℝ) * ((1 : τ → ℝ) (coordinate_relation_term_1 M (t a, j)).1.1 *
      exists_monic_division_degree_bound p (coordinate_relation_term_1 M (t a, j))) := by
    simp only [Pi.one_apply, one_mul, siegel_weight_coordinate]
    push_cast
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hγ]
  exact prod_mem_both_filtrations _ _ _ fun a _ => prod_mem_both_filtrations _ _ _ fun j _ => var_pow_mem_weight_filtration _ _

private lemma mem_weight_filtration_total_degree {p : ℕ} [Fact p.Prime] {K τ : Type} [Field K] {n : ℕ}
    (M : ℕ) (φ : Fin n → τ) (c : MvPolynomial (Fin n) K) :
    rename (fun i => coordinate_relation_term_3 M (φ i)) c ∈
      weight_filtration_1 p (fun _ : τ => M + 1) K 1 ((c.totalDegree : ℝ) / (p : ℝ) ^ M) := by
  classical
  have hp : (0 : ℝ) < (p : ℝ) ^ M := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) M
  rw [show rename (fun i => coordinate_relation_term_3 M (φ i)) c = ∑ a ∈ c.support,
      rename (fun i => coordinate_relation_term_3 M (φ i)) (monomial a (c.coeff a)) by
    rw [← map_sum, ← c.as_sum]]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [rename_monomial, monomial_eq]
  refine meb_100 ?_ (mul_mem_weight_filtration_add_2 (constant_mem_unit_weight_filtration _) (prod_mem_both_filtrations
    (a.mapDomain fun i => coordinate_relation_term_3 M (φ i)).support _ _ fun v _ => var_pow_mem_weight_filtration v _).1)
  rw [zero_add]
  change ∑ v ∈ (a.mapDomain fun i => coordinate_relation_term_3 M (φ i)).support,
      ((a.mapDomain fun i => coordinate_relation_term_3 M (φ i)) v : ℝ) * ((1 : τ → ℝ) v.1.1 * exists_monic_division_degree_bound p v) ≤ _
  have hsum : ∑ v ∈ (a.mapDomain fun i => coordinate_relation_term_3 M (φ i)).support,
      ((a.mapDomain fun i => coordinate_relation_term_3 M (φ i)) v : ℝ) * ((1 : τ → ℝ) v.1.1 * exists_monic_division_degree_bound p v) =
      (a.mapDomain fun i => coordinate_relation_term_3 M (φ i)).sum
        (fun v e => (e : ℝ) * ((1 : τ → ℝ) v.1.1 * exists_monic_division_degree_bound p v)) := rfl
  rw [hsum, Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => by push_cast; ring)]
  simp only [Pi.one_apply, one_mul, coordinate_weight_eq_inv_pow]
  rw [Finsupp.sum, ← Finset.sum_mul, ← div_eq_mul_one_div]
  refine div_le_div_of_nonneg_right ?_ hp.le
  have h2 := le_totalDegree ha
  rw [Finsupp.sum] at h2
  exact_mod_cast h2

private lemma weighted_sum_le_of_n_le_g {n g l δ : ℕ} (hg : n ≤ g) (P : ℕ) :
    n * P + (n * ((l + 10 * g + 10) * P) + 2 * (g * 2 ^ l * (l + 10 * g + 10) * P) * (n * 2 ^ δ) +
      4 * (n + 1) * (2 ^ δ + 1) * (g * 2 ^ l * (l + 10 * g + 10) * P)) +
      g * 2 ^ l * (l + 10 * g + 10) * P ≤
    10 * (g + 1) * (2 ^ δ + 1) * (g * 2 ^ l * (l + 10 * g + 10)) * P := by
  set D := l + 10 * g + 10 with hD
  set W := g * 2 ^ l * D with hW
  set A := 2 ^ δ with hA
  have hm : 1 ≤ 2 ^ l := Nat.one_le_two_pow
  have hD1 : 1 ≤ D := by omega
  have a1 : n + n * D ≤ 2 * W := by
    calc n + n * D = n * (1 + D) := by ring
      _ ≤ g * (2 * D) := Nat.mul_le_mul hg (by omega)
      _ = 2 * (g * 1 * D) := by ring
      _ ≤ 2 * W := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hm))
  have hB : n * A ≤ (g + 1) * (A + 1) := Nat.mul_le_mul (by omega) (by omega)
  have a2 : 2 * W * (n * A) ≤ 2 * W * ((g + 1) * (A + 1)) := Nat.mul_le_mul_left _ hB
  have a3 : 4 * (n + 1) * (A + 1) * W ≤ 4 * (g + 1) * (A + 1) * W := by gcongr
  have hB1 : 1 ≤ (g + 1) * (A + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
  have le_one_sub_inv_mul : W ≤ (g + 1) * (A + 1) * W := Nat.le_mul_of_pos_left _ hB1
  have inner : n + n * D + 2 * W * (n * A) + 4 * (n + 1) * (A + 1) * W + W ≤
      10 * (g + 1) * (A + 1) * W := by nlinarith
  calc n * P + (n * (D * P) + 2 * (W * P) * (n * A) + 4 * (n + 1) * (A + 1) * (W * P)) + W * P
        = (n + n * D + 2 * W * (n * A) + 4 * (n + 1) * (A + 1) * W + W) * P := by ring
    _ ≤ 10 * (g + 1) * (A + 1) * W * P := Nat.mul_le_mul_right _ inner

private lemma weight_bound_of_ring_hom {p : ℕ} [Fact p.Prime] {K σ ν : Type} [Field K]
    [Finite σ] [Fintype ν] {n M : ℕ} (e : σ ⊕ ν ≃ Fin n) (R : WittCoordinateLift p ν (AnalyticCoordinateData K (M + 1) (σ ⊕ ν)))
    (f : MvPolynomial (Fin n) K →+* AnalyticCoordinateData K (M + 1) (σ ⊕ ν))
    (hf : ∀ c, f c ∈ weight_filtration_1 p (fun _ : σ ⊕ ν => M + 1) K 1 ((c.totalDegree : ℝ) / (p : ℝ) ^ M))
    (g : Fin n × Fin M → AnalyticCoordinateData K (M + 1) (σ ⊕ ν))
    (hgν : ∀ k (j : Fin M), g (e (.inr k), j) = (R k).coeff ((j : ℕ) + 1))
    (h_loc_12568 : ∀ s (j : Fin M), g (e (.inl s), j) = X (coordinate_relation_term_1 M (.inl s, j)))
    (L V k : ℕ) (b : Fin n × Fin M →₀ ℕ) (c : MvPolynomial (Fin n) K)
    (hL : ∀ i, L * p ^ M ≤ Finsupp.weight (block_coordinate_index p i) b)
    (hV : ∑ i, Finsupp.weight (block_coordinate_index p i) b ≤ V * p ^ M) (h_loc_19596 : V ≤ k)
    (h_loc_24255 : c.totalDegree + V * p ^ M ≤ k * p ^ M) :
    eval₂ f g (monomial b c) ∈ wronskian_bounds_of_group_data p K (M + 1) ((card ν * L : ℕ) : ℝ) k R *
      weight_filtration_1 p (fun _ : σ ⊕ ν => M + 1) K 1 k := by
  classical
  have := Fintype.ofFinite σ
  have hP : (0 : ℝ) < (p : ℝ) ^ M := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) M
  have hsplit : ∑ i, Finsupp.weight (block_coordinate_index p i) b =
      ∑ s : σ, Finsupp.weight (block_coordinate_index p (e (.inl s))) b +
        ∑ k' : ν, Finsupp.weight (block_coordinate_index p (e (.inr k'))) b := by
    rw [← e.sum_comp, Fintype.sum_sum_type]
  have h_loc_17533 : ∑ s : σ, ∑ j : Fin M, b (e (.inl s), j) * p ^ ((j : ℕ) + 1) =
      ∑ s : σ, Finsupp.weight (block_coordinate_index p (e (.inl s))) b := by simp only [relation_weight_eq_sum_2]
  have h_loc_19967 : ∑ k' : ν, ∑ j : Fin M, b (e (.inr k'), j) * p ^ ((j : ℕ) + 1) =
      ∑ k' : ν, Finsupp.weight (block_coordinate_index p (e (.inr k'))) b := by simp only [relation_weight_eq_sum_2]
  have h_le_7994 : card ν * L * p ^ M ≤ ∑ k' : ν, Finsupp.weight (block_coordinate_index p (e (.inr k'))) b := by
    calc card ν * L * p ^ M = ∑ h_arg_11156 : ν, L * p ^ M := by simp [Finset.card_univ]; ring
      _ ≤ _ := Finset.sum_le_sum fun k' _ => hL _
  obtain ⟨h_loc_24643, h_arg_10427⟩ := block_element_mem_weight_filtration (p := p) (K := K) (τ := ν) M (fun k' => k')
    (fun k' j => b (e (.inr k'), j))
  obtain ⟨h_iff_5, -⟩ := block_element_mem_weight_filtration (p := p) (K := K) (τ := σ ⊕ ν) M Sum.inl
    (fun s j => b (e (.inl s), j))
  rw [h_loc_19967] at h_loc_24643 h_arg_10427
  rw [h_loc_17533] at h_iff_5
  rw [eval₂_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fintype.prod_prod_type,
    ← e.prod_comp (fun i => ∏ j : Fin M, g (i, j) ^ b (i, j)), Fintype.prod_sum_type]
  simp only [hgν, h_loc_12568]
  have exi_115 : ∏ k' : ν, ∏ j : Fin M, ((R k').coeff ((j : ℕ) + 1)) ^ b (e (.inr k'), j) =
      ev K (fun _ : ν => M + 1) R
        (∏ k' : ν, ∏ j : Fin M, X (coordinate_relation_term_1 M (k', j)) ^ b (e (.inr k'), j)) := by
    simp only [map_prod, map_pow, Ari_102.Pri_101.PolynomialElimination_2.ev_variable]
    rfl
  rw [exi_115, show ∀ x y z : AnalyticCoordinateData K (M + 1) (σ ⊕ ν), x * (y * z) = z * (x * y) from
    fun x y z => by ring]
  refine Submodule.mul_mem_mul ⟨_, Submodule.mem_inf.2 ⟨weighted_polynomial_submodule_antitone ?_ h_arg_10427, meb_100 ?_ h_loc_24643⟩,
    rfl⟩ (meb_100 ?_ (mul_mem_weight_filtration_add_2 (hf c) h_iff_5))
  · rw [le_div_iff₀ hP]
    exact_mod_cast h_le_7994
  · rw [div_le_iff₀ hP]
    exact_mod_cast (show _ ≤ k * p ^ M by
      have := Nat.mul_le_mul_right (p ^ M) h_loc_19596
      omega)
  · rw [← add_div, div_le_iff₀ hP]
    exact_mod_cast (show c.totalDegree + _ ≤ k * p ^ M by omega)

theorem finite_coordinate_weight_estimate (p : ℕ) [Fact p.Prime] (K σ ν : Type) [Field K]
    [Fintype σ] [Fintype ν] [DecidableEq ν]
    (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (g δ l y : ℕ)
    (e : σ ⊕ ν ≃ Fin (card (σ ⊕ ν)))
    (η : Fin (card (σ ⊕ ν)) × Fin (2 ^ l) →
      GradedVanishingFiltration (MvPolynomial (Fin (card (σ ⊕ ν))) K) (card (σ ⊕ ν)) (2 ^ l))
    (hη : ∀ (A : Type) [CommRing A] [Algebra K A] (x : WittCoordinateLift p (Fin (card (σ ⊕ ν))) A)
      (v : Fin (card (σ ⊕ ν)) × Fin (2 ^ l)),
      (witt_vector_mv_polynomial_eval p K x (Matrix.of fun i j => pderiv j (reindex_witt_polynomial e ρ i)).det).coeff 0 ^
          (2 * siegel_family_bound p v) * (x v.1).coeff (v.2 + 1) = eval₂ (aeval fun l => (x l).coeff 0).toRingHom
        (fun v' => (witt_vector_mv_polynomial_eval p K x (reindex_witt_polynomial e ρ v'.1)).coeff (v'.2 + 1)) (η v))
    (h_loc_9397 : ∀ v, weighted_polynomial_relation_1 (siegel_family_bound p) (siegel_family_bound p v) (η v) ∧
      ∀ b, ((η v).coeff b).totalDegree ≤ 4 * (card (σ ⊕ ν) + 1) * (2 ^ δ + 1) * siegel_family_bound p v)
    (hg : card (σ ⊕ ν) ≤ g) (hρ : ∀ i, (ρ i).totalDegree ≤ 2 ^ δ)
    (q : GradedVanishingFiltration (MvPolynomial (Fin (card (σ ⊕ ν))) K) (card (σ ⊕ ν)) (2 ^ l))
    (hq : ∀ b, q.coeff b ∈ bounded_monomial_subspace p K (card (σ ⊕ ν)) (2 ^ l))
    (hw : weighted_polynomial_relation_1 (siegel_family_bound p) (g * 2 ^ l * (l + 10 * g + 10) * p ^ 2 ^ l) q)
    (h_mem_816 : ∀ b, (∃ i, Finsupp.weight (block_coordinate_index p i) b + (y + 4) * p ^ 2 ^ l < l * p ^ 2 ^ l) →
      (weighted_coordinate_substitution p K (l + 10 * g + 10) (g * 2 ^ l * (l + 10 * g + 10) * p ^ 2 ^ l)
        (witt_system_polynomial (p := p) (reindex_witt_polynomial e ρ)) η q).coeff b = 0) :
    witt_polynomial_coordinate_condition_1 p (2 ^ l) ρ (card ν * (l - y - 4))
      (10 * (g + 1) * (2 ^ δ + 1) * (g * 2 ^ l * (l + 10 * g + 10)))
      (reindex_integral_polynomial_model p K e (2 ^ l) (l + 10 * g + 10) q) := by
  classical
  set U := Ari_102.Pri_101.PolynomialElimination_2.exists_universal_support_polynomial p (fun _ : σ ⊕ ν => 2 ^ l + 1) K with hU
  set x : WittCoordinateLift p (Fin (card (σ ⊕ ν))) (AnalyticCoordinateData K (2 ^ l + 1) (σ ⊕ ν)) := fun i => U (e.symm i) with hx
  have hxe : x ∘ e = U := funext fun a => by simp [hx]
  have hΔ : (witt_vector_mv_polynomial_eval p K x (Matrix.of fun i j => pderiv j (reindex_witt_polynomial e ρ i)).det).coeff 0 =
      (witt_vector_mv_polynomial_eval p K U (complement_jacobian ρ)).coeff 0 := by
    rw [jacobian_det_reindex_witt, witt_eval_rename_1, hxe]
  have h_loc_20836 : aeval (fun l => (x l).coeff 0) (witt_system_polynomial (p := p) (reindex_witt_polynomial e ρ)) =
      (witt_vector_mv_polynomial_eval p K x (Matrix.of fun i j => pderiv j (reindex_witt_polynomial e ρ i)).det).coeff 0 :=
    aeval_witt_constant_coeff x _
  have hlift : (witt_vector_mv_polynomial_eval p K U (complement_jacobian ρ)).coeff 0 ^
        (2 * (g * 2 ^ l * (l + 10 * g + 10) * p ^ 2 ^ l)) *
        reindex_integral_polynomial_model p K e (2 ^ l) (l + 10 * g + 10) q =
      eval₂ (aeval fun l => (x l).coeff 0).toRingHom
        (fun v' => (witt_vector_mv_polynomial_eval p K x (reindex_witt_polynomial e ρ v'.1)).coeff (v'.2 + 1))
        (weighted_coordinate_substitution p K (l + 10 * g + 10) (g * 2 ^ l * (l + 10 * g + 10) * p ^ 2 ^ l)
          (witt_system_polynomial (p := p) (reindex_witt_polynomial e ρ)) η q) := by
    generalize g * 2 ^ l * (l + 10 * g + 10) * p ^ 2 ^ l = w at hw ⊢
    generalize l + 10 * g + 10 = D
    rw [graded_vanishing_estimate_1 _ _ _ η q _ _ (fun v => (x v.1).coeff (v.2 + 1))
      (fun v => by rw [h_loc_20836]; exact hη _ x v) hw, h_loc_20836, hΔ]
    refine congrArg (fun t => _ * t) ?_
    unfold reindex_integral_polynomial_model
    refine Finset.sum_congr rfl fun b _ => ?_
    have h_loc_25116 : (aeval fun i => (X (coordinate_relation_term_3 (2 ^ l) (e.symm i)) :
        AnalyticCoordinateData K (2 ^ l + 1) (σ ⊕ ν))) = rename fun i => coordinate_relation_term_3 (2 ^ l) (e.symm i) :=
      algHom_ext fun i => by simp
    simp only [hx, hU, universal_polynomial_coeff_zero_1, universal_polynomial_coeff_succ, h_loc_25116]
  set R := weighted_coordinate_substitution p K (l + 10 * g + 10) (g * 2 ^ l * (l + 10 * g + 10) * p ^ 2 ^ l)
    (witt_system_polynomial (p := p) (reindex_witt_polynomial e ρ)) η q with hR
  have hf : ∀ i, (reindex_witt_polynomial e ρ i).totalDegree ≤ 2 ^ δ := by
    intro i
    unfold reindex_witt_polynomial
    rcases e.symm i with s | k
    · simp only [Sum.elim_inl, totalDegree_X]
      exact Nat.one_le_two_pow
    · simp only [Sum.elim_inr]
      exact (totalDegree_rename_le _ _).trans (hρ k)
  have blo_104 : (witt_system_polynomial (p := p) (reindex_witt_polynomial e ρ)).totalDegree ≤
      card (σ ⊕ ν) * 2 ^ δ := by
    unfold witt_system_polynomial
    refine (total_degree_map_le_1 _ _).trans (total_degree_det_le_card_mul_2 _ _ fun i j => ?_)
    exact (total_degree_pderiv_le_of_le_succ _ _).trans (hf i)
  have h_loc_14663 : ∀ b, (q.coeff b).totalDegree ≤ card (σ ⊕ ν) * p ^ 2 ^ l := by
    intro b
    have hmem := (mem_restrictSupport_iff K).1 (hq b)
    unfold totalDegree
    refine Finset.sup_le fun a ha => ?_
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    exact (Finset.sum_le_sum (g := fun _ => p ^ 2 ^ l) fun i _ => hmem ha i).trans (by simp)
  have h_loc_17074 : weighted_polynomial_relation_1 (siegel_family_bound p) (g * 2 ^ l * (l + 10 * g + 10) * p ^ 2 ^ l) R :=
    weighted_substitution_bound_2 p K _ _ _ _ η q (fun v => (h_loc_9397 v).1) (fun b hb => hw b hb)
  have hfl : ∀ c : MvPolynomial (Fin (card (σ ⊕ ν))) K,
      (aeval fun l => (x l).coeff 0).toRingHom c ∈
        weight_filtration_1 p (fun _ : σ ⊕ ν => 2 ^ l + 1) K 1 ((c.totalDegree : ℝ) / (p : ℝ) ^ 2 ^ l) := by
    intro c
    have h_loc_25116 : (aeval fun i => (x i).coeff 0 :
        MvPolynomial (Fin (card (σ ⊕ ν))) K →ₐ[K] AnalyticCoordinateData K (2 ^ l + 1) (σ ⊕ ν)) =
        rename fun i => coordinate_relation_term_3 (2 ^ l) (e.symm i) :=
      algHom_ext fun i => by simp [hx, hU, universal_polynomial_coeff_zero_1]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, h_loc_25116]
    exact mem_weight_filtration_total_degree (2 ^ l) e.symm c
  have hk : 2 * (g * 2 ^ l * (l + 10 * g + 10)) ≤
      10 * (g + 1) * (2 ^ δ + 1) * (g * 2 ^ l * (l + 10 * g + 10)) := by
    have h1 : 1 ≤ (g + 1) * (2 ^ δ + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
    calc 2 * (g * 2 ^ l * (l + 10 * g + 10)) ≤
        10 * ((g + 1) * (2 ^ δ + 1)) * (g * 2 ^ l * (l + 10 * g + 10)) :=
          Nat.mul_le_mul (by omega) le_rfl
      _ = _ := by ring
  refine ⟨2 * (g * 2 ^ l * (l + 10 * g + 10)), hk, ?_⟩
  rw [show 2 * (g * 2 ^ l * (l + 10 * g + 10)) * p ^ 2 ^ l =
    2 * (g * 2 ^ l * (l + 10 * g + 10) * p ^ 2 ^ l) by ring, hlift]
  rw [show R = ∑ b ∈ R.support, monomial b (R.coeff b) from R.as_sum, eval₂_sum]
  refine Submodule.sum_mem _ fun b hb => ?_
  have szp_100 : ¬ ∃ i, Finsupp.weight (block_coordinate_index p i) b + (y + 4) * p ^ 2 ^ l < l * p ^ 2 ^ l :=
    fun h => (mem_support_iff.1 hb) (h_mem_816 b h)
  simp only [not_exists, not_lt] at szp_100
  have h1 := graded_coefficient_degree_bound p K (l + 10 * g + 10)
    (g * 2 ^ l * (l + 10 * g + 10) * p ^ 2 ^ l) (card (σ ⊕ ν) * p ^ 2 ^ l)
    (card (σ ⊕ ν) * 2 ^ δ) (4 * (card (σ ⊕ ν) + 1) * (2 ^ δ + 1)) _ η q h_loc_14663 blo_104
    (fun v c => (h_loc_9397 v).2 c) (fun b hb => hw b hb) b
  have h2 := weighted_sum_le_of_n_le_g (n := card (σ ⊕ ν)) (g := g) (l := l) (δ := δ) hg (p ^ 2 ^ l)
  refine weight_bound_of_ring_hom e (fun i => witt_vector_mv_polynomial_eval p K U (ρ i)) _ hfl _ (fun k j => ?_)
    (fun s j => ?_) (l - y - 4) (g * 2 ^ l * (l + 10 * g + 10)) _ b (R.coeff b) (fun i => ?_)
    ((block_weight_le_siegel_weight_1 b).trans (h_loc_17074 b hb)) (Nat.le_mul_of_pos_left _ ?_)
    ((Nat.add_le_add_right h1 _).trans h2)
  · simp only [hx]
    rw [show reindex_witt_polynomial e ρ (e (.inr k)) = rename e (ρ k) by simp [reindex_witt_polynomial],
      witt_eval_rename_1, hxe]
  · simp only [hx]
    rw [show reindex_witt_polynomial e ρ (e (.inl s)) = X (e (.inl s)) by simp [reindex_witt_polynomial]]
    simp only [witt_vector_mv_polynomial_eval, coe_eval₂Hom, eval₂_X, Equiv.symm_apply_apply]
    exact universal_polynomial_coeff_succ (2 ^ l) (Sum.inl s) j
  · rw [Nat.sub_sub, Nat.sub_mul]
    exact Nat.sub_le_iff_le_add.2 (szp_100 i)
  · exact Nat.mul_pos (Nat.mul_pos (by omega) (by positivity)) (by positivity)

end w_arith.FixedDegree_1
