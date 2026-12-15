module
public import P.DifferentialGenericPoint_M19796

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith

namespace MultivariatePolynomials_2

variable {ι : Type}

def coordinate_relation_term_3 (l : ι) : RelationTerm (fun _ : ι => 2) := ⟨(l, 0), by norm_num⟩

def binary_relation_term_2 (l : ι) : RelationTerm (fun _ : ι => 2) := ⟨(l, 1), by norm_num⟩

def quadratic_coordinate_map (K : Type) [CommRing K] :
    MvPolynomial ι K →ₐ[K] Pol_101 K (fun _ : ι => 2) :=
  aeval fun l => X (coordinate_relation_term_3 l)

def nested_polynomial_hom (K : Type) [CommRing K] :
    MvPolynomial ι (MvPolynomial ι K) →+* Pol_101 K (fun _ : ι => 2) :=
  eval₂Hom (quadratic_coordinate_map K).toRingHom fun l => X (binary_relation_term_2 l)

def quadratic_monomial (K : Type) [CommRing K] (m : ι →₀ ℕ) : Pol_101 K (fun _ : ι => 2) :=
  m.prod fun l e => X (binary_relation_term_2 l) ^ e

variable (p : ℕ) [Fact p.Prime]

theorem bivariate_total_degree_map_le {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (q : MvPolynomial ι R) : (map f q).totalDegree ≤ q.totalDegree :=
  Finset.sup_mono (support_map_subset _ _)

theorem mem_binary_padic_weight_filtration_of_le {p : ℕ} [Fact p.Prime] {ι : Type} {K : Type} [CommRing K] {γ γ' : ℝ}
    {Q : Pol_101 K (fun _ : ι => 2)} (hQ : Q ∈ weight_filtration_1 p (fun _ : ι => 2) K 1 γ) (h : γ ≤ γ') :
    Q ∈ weight_filtration_1 p (fun _ : ι => 2) K 1 γ' :=
  mem_iff_support_weight_le.2 fun a ha => (mem_iff_support_weight_le.1 hQ a ha).trans h

theorem quadratic_coordinate_map_eq_rename (K : Type) [CommRing K] (f : MvPolynomial ι K) :
    quadratic_coordinate_map K f = rename coordinate_relation_term_3 f := by
  have h : quadratic_coordinate_map K = (rename coordinate_relation_term_3 : MvPolynomial ι K →ₐ[K] _) :=
    algHom_ext fun l => by simp [quadratic_coordinate_map]
  rw [h]

theorem quadratic_relation_index_injective :
    Function.Injective (coordinate_relation_term_3 : ι → RelationTerm (fun _ : ι => 2)) := fun l l' h => by
  simpa [coordinate_relation_term_3] using congrArg (fun v : RelationTerm (fun _ : ι => 2) => v.1.1) h

theorem quadratic_map_mem_filtration (K : Type) [CommRing K] (f : MvPolynomial ι K) :
    quadratic_coordinate_map K f ∈ weight_filtration_1 p (fun _ : ι => 2) K 1 (f.totalDegree / p) := by
  classical
  rw [mem_iff_support_weight_le]
  intro a ha
  rw [quadratic_coordinate_map_eq_rename, support_rename_of_injective quadratic_relation_index_injective] at ha
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 ha
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have exists_weighted_homogeneous_monic_relation : finrank_adjoin_le_card_of_galois_labels p 1 (Finsupp.mapDomain coordinate_relation_term_3 b) = (b.degree : ℝ) / p := by
    simp only [finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_apply]
    rw [Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => by simp [add_smul])]
    simp only [coordinate_relation_term_3, exists_monic_division_degree_bound, Pi.one_apply, one_mul, nsmul_eq_mul]
    rw [Finsupp.degree_apply, Finsupp.sum, Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun l _ => ?_
    field_simp
    ring
  rw [exists_weighted_homogeneous_monic_relation]
  gcongr
  exact_mod_cast le_totalDegree hb

theorem quadratic_coordinate_mem_weight_filtration (K : Type) [CommRing K] (l : ι) :
    (X (binary_relation_term_2 l) : Pol_101 K (fun _ : ι => 2)) ∈ weight_filtration_1 p (fun _ : ι => 2) K 1 1 := by
  rw [mem_iff_support_weight_le]
  intro a ha
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  classical
  rw [X, support_monomial] at ha
  split_ifs at ha with h
  · exact absurd ha (Finset.notMem_empty _)
  · rw [Finset.mem_singleton] at ha
    subst ha
    simp only [finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_apply]
    rw [Finsupp.sum_single_index (by simp)]
    simp [exists_monic_division_degree_bound, binary_relation_term_2, hp0]

theorem one_mem_weight_filtration_zero_1 (K : Type) [CommRing K] :
    (1 : Pol_101 K (fun _ : ι => 2)) ∈ weight_filtration_1 p (fun _ : ι => 2) K 1 0 := by
  rw [mem_iff_support_weight_le]
  intro a ha
  classical
  rw [← C_1, support_C] at ha
  split_ifs at ha
  · exact absurd ha (Finset.notMem_empty _)
  · rw [Finset.mem_singleton] at ha
    subst ha
    simp [finrank_adjoin_le_card_of_galois_labels]

theorem monomial_mem_degree_filtration (K : Type) [CommRing K] (m : ι →₀ ℕ) :
    quadratic_monomial K m ∈ weight_filtration_1 p (fun _ : ι => 2) K 1 m.degree := by
  classical
  have key : ∀ s : Finset ι, ∏ l ∈ s, (X (binary_relation_term_2 l) : Pol_101 K (fun _ : ι => 2)) ^ m l ∈
      weight_filtration_1 p (fun _ : ι => 2) K 1 (∑ l ∈ s, (m l : ℝ)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using one_mem_weight_filtration_zero_1 p K
    | insert l s hl ih =>
      rw [Finset.prod_insert hl, Finset.sum_insert hl]
      have h := pow_mem_weight_filtration_4 (quadratic_coordinate_mem_weight_filtration p K l) (m l)
      rw [mul_one] at h
      exact mul_mem_weight_filtration_add_2 h ih
  have h := key m.support
  rw [Finsupp.degree_apply, Nat.cast_sum]
  exact h

theorem quadratic_map_eq_coeff_sum (K : Type) [CommRing K] (Q : MvPolynomial ι (MvPolynomial ι K)) :
    nested_polynomial_hom K Q = ∑ m ∈ Q.support, quadratic_coordinate_map K (Q.coeff m) * quadratic_monomial K m := by
  rw [nested_polynomial_hom, coe_eval₂Hom, eval₂_eq]
  rfl

variable [Fintype ι] [DecidableEq ι] (V : JacobianSystem ι)

omit [Fintype ι] [DecidableEq ι] in
theorem aeval_pow_eq_aeval_frobenius {R : Type} [CommRing R] [CharP R p] (x : ι → R)
    (G : MvPolynomial ι ℤ) : aeval x G ^ p = aeval (fun l => x l ^ p) G := by
  induction G using MvPolynomial.induction_on with
  | C n =>
    rw [← frobenius_def]
    simp only [eq_intCast, map_intCast]
  | add f g hf hg => rw [map_add, map_add, add_pow_char, hf, hg]
  | mul_X f l hf => rw [map_mul, map_mul, mul_pow, hf, aeval_X, aeval_X]

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem map_eq_aeval_coordinate (K : Type) [CommRing K] (G : MvPolynomial ι ℤ) :
    quadratic_coordinate_map K (map (Int.castRingHom K) G) = aeval (fun l => X (coordinate_relation_term_3 l)) G := by
  rw [quadratic_coordinate_map, ← algebraMap_int_eq, aeval_map_algebraMap]

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem universal_polynomial_coeff_zero (K : Type) [CommRing K] (l : ι) :
    (exists_universal_support_polynomial p (fun _ : ι => 2) K l).coeff 0 = X (coordinate_relation_term_3 l) := by
  simp [exists_universal_support_polynomial, coordinate_relation_term_3]

omit [Fintype ι] in
theorem quadratic_atlas_eq_frobenius :
    V.quadratic_polynomial_atlas p = quadratic_coordinate_map (PrimeLocalAnalysis.padic_matrix_set_transform p) (map (Int.castRingHom _) V.Δ) ^ p := by
  have ten_101 := aeval_pow_eq_aeval_frobenius p (R := Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => 2))
    (fun l => X (coordinate_relation_term_3 l)) V.Δ
  rw [map_eq_aeval_coordinate]
  refine Eq.trans ?_ ten_101.symm
  rw [JacobianSystem.quadratic_polynomial_atlas, disjoint_average_norm_dist_bounds, ← algebraMap_int_eq, aeval_map_algebraMap]
  simp only [universal_polynomial_coeff_zero, Nat.add_one_sub_one, pow_one]
  rfl

omit [Fintype ι] in
theorem mapped_equation_eq (i : V.dependent) :
    (V.witt_constraint_polynomials p i).coeff 0 =
      quadratic_coordinate_map (PrimeLocalAnalysis.padic_matrix_set_transform p) (map (Int.castRingHom _) (V.eqn i)) := by
  rw [map_eq_aeval_coordinate, JacobianSystem.witt_constraint_polynomials, ← WittVector.constantCoeff_apply, map_aeval,
    coe_eval₂Hom, aeval_def]
  congr 1
  exact RingHom.ext_int _ _

def binary_auxiliary_polynomial : MvPolynomial (Fin 2) ℤ :=
  aeval (fun v : Fin 2 × ℕ => if v.2 = 0 then (X v.1 : MvPolynomial (Fin 2) ℤ) else 0)
    (WittVector.wittAdd p 1)

theorem prime_cast_polynomial_ne_zero (τ : Type) : (p : MvPolynomial τ ℤ) ≠ 0 := by
  rw [← map_natCast (C : ℤ →+* MvPolynomial τ ℤ) p]
  exact (map_ne_zero_iff _ (C_injective τ ℤ)).mpr
    (by exact_mod_cast (Fact.out : p.Prime).ne_zero)

theorem frobenius_coordinate_identity :
    (p : MvPolynomial (Fin 2 × ℕ) ℤ) * WittVector.wittAdd p 1 =
      (p : MvPolynomial (Fin 2 × ℕ) ℤ) * X (0, 1) +
        (p : MvPolynomial (Fin 2 × ℕ) ℤ) * X (1, 1) +
        (X (0, 0) : MvPolynomial (Fin 2 × ℕ) ℤ) ^ p +
        (X (1, 0) : MvPolynomial (Fin 2 × ℕ) ℤ) ^ p -
        ((X (0, 0) : MvPolynomial (Fin 2 × ℕ) ℤ) + X (1, 0)) ^ p := by
  have h := wittStructureInt_prop p (X 0 + X 1 : MvPolynomial (Fin 2) ℤ) 1
  simp only [wittPolynomial_one, map_add, map_mul, map_pow, bind₁_X_right, rename_X,
    map_natCast] at h
  have h0 : wittStructureInt p (X 0 + X 1 : MvPolynomial (Fin 2) ℤ) 0 = X (0, 0) + X (1, 0) :=
    WittVector.wittAdd_zero (p := p)
  change (p : MvPolynomial (Fin 2 × ℕ) ℤ) * wittStructureInt p (X 0 + X 1) 1 = _
  rw [h0] at h
  linear_combination h

theorem frobenius_add_correction :
    (p : MvPolynomial (Fin 2) ℤ) * binary_auxiliary_polynomial p =
      (X 0 : MvPolynomial (Fin 2) ℤ) ^ p + (X 1 : MvPolynomial (Fin 2) ℤ) ^ p -
        ((X 0 : MvPolynomial (Fin 2) ℤ) + X 1) ^ p := by
  have h := congrArg
    (aeval (fun v : Fin 2 × ℕ => if v.2 = 0 then (X v.1 : MvPolynomial (Fin 2) ℤ) else 0))
    (frobenius_coordinate_identity p)
  simpa [binary_auxiliary_polynomial] using h

theorem witt_add_first_coeff :
    WittVector.wittAdd p 1 = (X (0, 1) : MvPolynomial (Fin 2 × ℕ) ℤ) + X (1, 1) +
      rename (fun i : Fin 2 => (i, (0 : ℕ))) (binary_auxiliary_polynomial p) := by
  apply mul_left_cancel₀ (prime_cast_polynomial_ne_zero p _)
  have h1 := congrArg (rename (fun i : Fin 2 => (i, (0 : ℕ)))) (frobenius_add_correction p)
  simp only [map_mul, map_natCast, map_add, map_sub, map_pow, rename_X] at h1
  rw [frobenius_coordinate_identity]
  linear_combination -h1

theorem witt_product_coordinate_formula :
    (p : MvPolynomial (Fin 2 × ℕ) ℤ) * WittVector.wittMul p 1 =
      (p : MvPolynomial (Fin 2 × ℕ) ℤ) *
        ((X (0, 0) : MvPolynomial (Fin 2 × ℕ) ℤ) ^ p * X (1, 1) +
        (X (1, 0) : MvPolynomial (Fin 2 × ℕ) ℤ) ^ p * X (0, 1) +
        (p : MvPolynomial (Fin 2 × ℕ) ℤ) * X (0, 1) * X (1, 1)) := by
  have h := wittStructureInt_prop p (X 0 * X 1 : MvPolynomial (Fin 2) ℤ) 1
  simp only [wittPolynomial_one, map_add, map_mul, map_pow, bind₁_X_right, rename_X,
    map_natCast] at h
  have h0 : wittStructureInt p (X 0 * X 1 : MvPolynomial (Fin 2) ℤ) 0 = X (0, 0) * X (1, 0) :=
    WittVector.wittMul_zero (p := p)
  change (p : MvPolynomial (Fin 2 × ℕ) ℤ) * wittStructureInt p (X 0 * X 1) 1 = _
  rw [h0] at h
  linear_combination h

theorem witt_mul_first_coeff :
    WittVector.wittMul p 1 = (X (0, 0) : MvPolynomial (Fin 2 × ℕ) ℤ) ^ p * X (1, 1) +
      (X (1, 0) : MvPolynomial (Fin 2 × ℕ) ℤ) ^ p * X (0, 1) +
      (p : MvPolynomial (Fin 2 × ℕ) ℤ) * X (0, 1) * X (1, 1) :=
  mul_left_cancel₀ (prime_cast_polynomial_ne_zero p _) (witt_product_coordinate_formula p)

theorem witt_constant_coeff_eval {R : Type} [CommRing R] (x y : WittVector p R) :
    (x + y).coeff 1 = x.coeff 1 + y.coeff 1 +
      eval₂Hom (Int.castRingHom R) ![x.coeff 0, y.coeff 0] (binary_auxiliary_polynomial p) := by
  rw [WittVector.add_coeff, witt_add_first_coeff]
  have hf : (Function.uncurry ![x.coeff, y.coeff] ∘ fun i : Fin 2 => (i, (0 : ℕ))) =
      ![x.coeff 0, y.coeff 0] := by
    funext i; fin_cases i <;> rfl
  simp only [WittVector.peval, map_add, aeval_X, aeval_rename, hf]
  rfl

theorem coeff_one_mul_1 {R : Type} [CommRing R] [CharP R p] (x y : WittVector p R) :
    (x * y).coeff 1 = x.coeff 0 ^ p * y.coeff 1 + y.coeff 0 ^ p * x.coeff 1 := by
  rw [WittVector.mul_coeff, witt_mul_first_coeff]
  simp [WittVector.peval, Function.uncurry]

theorem correction_polynomial_degree_le_prime : (binary_auxiliary_polynomial p).totalDegree ≤ p := by
  by_cases h0 : binary_auxiliary_polynomial p = 0
  · rw [h0, totalDegree_zero]; exact Nat.zero_le _
  have h := frobenius_add_correction p
  have hC : (p : MvPolynomial (Fin 2) ℤ) = C (p : ℤ) := by simp
  rw [hC] at h
  have e : (C (p : ℤ) * binary_auxiliary_polynomial p).totalDegree = (binary_auxiliary_polynomial p).totalDegree := by
    rw [totalDegree_mul_of_isDomain (by
      rw [Ne, C_eq_zero]; exact_mod_cast (Fact.out : p.Prime).ne_zero) h0, totalDegree_C,
      zero_add]
  rw [← e, h]
  refine (totalDegree_sub _ _).trans (max_le ((totalDegree_add _ _).trans (max_le ?_ ?_)) ?_)
  · exact (totalDegree_pow _ _).trans (by rw [totalDegree_X]; simp)
  · exact (totalDegree_pow _ _).trans (by rw [totalDegree_X]; simp)
  · refine (totalDegree_pow _ _).trans ?_
    have := totalDegree_add (X 0 : MvPolynomial (Fin 2) ℤ) (X 1)
    rw [totalDegree_X, totalDegree_X] at this
    simpa using Nat.mul_le_mul_left p this

omit [Fintype ι] [DecidableEq ι] in
theorem total_degree_eval_linear_le {σ K : Type} [CommRing K] (q : MvPolynomial σ ℤ)
    (v : σ → MvPolynomial ι K) (D : ℕ) (wed_100 : ∀ s, (v s).totalDegree ≤ D) :
    (eval₂Hom (Int.castRingHom _) v q).totalDegree ≤ q.totalDegree * D := by
  classical
  conv_lhs => rw [q.as_sum, map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
  rw [coe_eval₂Hom, eval₂_monomial]
  refine (totalDegree_mul _ _).trans ?_
  have h1 : ((Int.castRingHom (MvPolynomial ι K)) (q.coeff m)).totalDegree = 0 := by
    rw [eq_intCast, ← map_intCast (C : K →+* MvPolynomial ι K), totalDegree_C]
  rw [h1, zero_add, Finsupp.prod]
  refine (totalDegree_finsetProd _ _).trans ?_
  calc ∑ s ∈ m.support, (v s ^ m s).totalDegree ≤ ∑ s ∈ m.support, m s * D :=
        Finset.sum_le_sum fun s _ => (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (wed_100 s))
    _ = m.degree * D := by rw [← Finset.sum_mul]; rfl
    _ ≤ q.totalDegree * D := Nat.mul_le_mul_right _ (le_totalDegree hm)

omit [Fintype ι] [DecidableEq ι] in
theorem eval_matrix_transform {R : Type} [CommRing R] [Algebra (PrimeLocalAnalysis.padic_matrix_set_transform p) R]
    (g : ι → R) (f : MvPolynomial ι ℤ) :
    aeval g (map (Int.castRingHom (PrimeLocalAnalysis.padic_matrix_set_transform p)) f) = eval₂Hom (Int.castRingHom R) g f := by
  rw [aeval_def, eval₂_map, coe_eval₂Hom]
  congr 1
  exact RingHom.ext_int _ _

omit [Fintype ι] [DecidableEq ι] in
theorem frobenius_polynomial_map (f : MvPolynomial ι ℤ) :
    disjoint_average_norm_dist_bounds p (fun _ : ι => 2) (PrimeLocalAnalysis.padic_matrix_set_transform p) (map (Int.castRingHom _) f) =
      quadratic_coordinate_map (PrimeLocalAnalysis.padic_matrix_set_transform p) (map (Int.castRingHom _) f) ^ p := by
  have hu : ∀ l : ι, (exists_universal_support_polynomial p (fun _ : ι => 2) (PrimeLocalAnalysis.padic_matrix_set_transform p) l).coeff 0 ^ p ^ (2 - 1) =
      (X (coordinate_relation_term_3 l) : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => 2)) ^ p := by
    intro l
    simp [exists_universal_support_polynomial, WittVector.coeff_mk, coordinate_relation_term_3]
  have hf : ∀ y : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => 2),
      y ^ p = frobenius (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => 2)) p y := fun y =>
    (frobenius_def _ _).symm
  rw [disjoint_average_norm_dist_bounds, quadratic_coordinate_map, eval_matrix_transform, eval_matrix_transform, hf, coe_eval₂Hom,
    coe_eval₂Hom, hom_eval₂]
  congr 1
  · exact RingHom.ext_int _ _
  · funext l; rw [hu l]; exact hf _

def integer_polynomial_degree_condition (D : ℕ) (G : MvPolynomial ι ℤ) : Prop :=
  (aeval (exists_universal_support_polynomial p (fun _ : ι => 2) (PrimeLocalAnalysis.padic_matrix_set_transform p)) G).coeff 0 =
      quadratic_coordinate_map (PrimeLocalAnalysis.padic_matrix_set_transform p) (map (Int.castRingHom _) G) ∧
    (map (Int.castRingHom (PrimeLocalAnalysis.padic_matrix_set_transform p)) G).totalDegree ≤ D ∧
    ∃ h : MvPolynomial ι (PrimeLocalAnalysis.padic_matrix_set_transform p), h.totalDegree ≤ p * D ∧
      (aeval (exists_universal_support_polynomial p (fun _ : ι => 2) (PrimeLocalAnalysis.padic_matrix_set_transform p)) G).coeff 1 =
        ∑ j : ι, disjoint_average_norm_dist_bounds p (fun _ : ι => 2) (PrimeLocalAnalysis.padic_matrix_set_transform p) (map (Int.castRingHom _) (pderiv j G)) *
          X (binary_relation_term_2 j) + quadratic_coordinate_map (PrimeLocalAnalysis.padic_matrix_set_transform p) h

omit [DecidableEq ι] in
theorem integer_polynomial_degree_condition.mono {D D' : ℕ} {G : MvPolynomial ι ℤ} (hG : integer_polynomial_degree_condition p D G)
    (h : D ≤ D') : integer_polynomial_degree_condition p D' G := by
  obtain ⟨h0, hd, q, hq, h1⟩ := hG
  exact ⟨h0, hd.trans h, q, hq.trans (Nat.mul_le_mul_left _ h), h1⟩

omit [DecidableEq ι] in
theorem constant_polynomial_condition (c : ℤ) : integer_polynomial_degree_condition p 0 (C c : MvPolynomial ι ℤ) := by
  have e : (aeval (exists_universal_support_polynomial p (fun _ : ι => 2) (PrimeLocalAnalysis.padic_matrix_set_transform p)) (C c : MvPolynomial ι ℤ)) =
      WittVector.map (algebraMap (PrimeLocalAnalysis.padic_matrix_set_transform p) (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => 2)))
        (c : WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)) := by
    rw [aeval_C, map_intCast]; rfl
  refine ⟨?_, ?_, C ((c : WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)).coeff 1), ?_, ?_⟩
  · rw [e, WittVector.map_coeff, map_C, quadratic_coordinate_map, aeval_C]
    congr 1
    rw [← WittVector.constantCoeff_apply, map_intCast]
    simp
  · rw [map_C, totalDegree_C]
  · rw [totalDegree_C]; exact Nat.zero_le _
  · rw [e, WittVector.map_coeff, quadratic_coordinate_map, aeval_C]
    simp

omit [DecidableEq ι] in
theorem variable_has_weight_one (l : ι) : integer_polynomial_degree_condition p 1 (X l) := by
  refine ⟨?_, ?_, 0, by simp, ?_⟩
  · simp [exists_universal_support_polynomial, WittVector.coeff_mk, quadratic_coordinate_map, coordinate_relation_term_3]
  · rw [map_X]; exact (totalDegree_X _).le
  · rw [aeval_X, map_zero, add_zero, Finset.sum_eq_single l]
    · simp [exists_universal_support_polynomial, WittVector.coeff_mk, binary_relation_term_2]
    · intro j _ hj
      rw [pderiv_X_of_ne (Ne.symm hj)]
      simp
    · simp

omit [Fintype ι] [DecidableEq ι] in
theorem quadratic_coordinate_transform_bound {σ : Type} (q : MvPolynomial σ ℤ)
    (v : σ → MvPolynomial ι (PrimeLocalAnalysis.padic_matrix_set_transform p)) :
    quadratic_coordinate_map (PrimeLocalAnalysis.padic_matrix_set_transform p) (eval₂Hom (Int.castRingHom _) v q) =
      eval₂Hom (Int.castRingHom _) (fun s => quadratic_coordinate_map (PrimeLocalAnalysis.padic_matrix_set_transform p) (v s)) q := by
  change (quadratic_coordinate_map (PrimeLocalAnalysis.padic_matrix_set_transform p)).toRingHom (eval₂ _ v q) = eval₂ _ _ q
  rw [hom_eval₂]
  congr 1
  exact RingHom.ext_int _ _

omit [DecidableEq ι] in
theorem integer_polynomial_degree_condition.add {D : ℕ} {G H : MvPolynomial ι ℤ} (hG : integer_polynomial_degree_condition p D G)
    (hH : integer_polynomial_degree_condition p D H) : integer_polynomial_degree_condition p D (G + H) := by
  obtain ⟨hne_106, h_loc_19712, h_le_557, h_mem_205, continuous_matrix_eq⟩ := hG
  obtain ⟨h_ne_zero_173, h_loc_20960, h_le_5971, h_mem_18, hle_101⟩ := hH
  have wed_100 : (fun s => quadratic_coordinate_map (PrimeLocalAnalysis.padic_matrix_set_transform p)
      (![map (Int.castRingHom (PrimeLocalAnalysis.padic_matrix_set_transform p)) G, map (Int.castRingHom (PrimeLocalAnalysis.padic_matrix_set_transform p)) H] s)) =
      ![(aeval (exists_universal_support_polynomial p (fun _ : ι => 2) (PrimeLocalAnalysis.padic_matrix_set_transform p)) G).coeff 0,
        (aeval (exists_universal_support_polynomial p (fun _ : ι => 2) (PrimeLocalAnalysis.padic_matrix_set_transform p)) H).coeff 0] := by
    funext s; fin_cases s
    · exact hne_106.symm
    · exact h_ne_zero_173.symm
  refine ⟨?_, ?_, h_le_557 + h_le_5971 + eval₂Hom (Int.castRingHom _)
    ![map (Int.castRingHom (PrimeLocalAnalysis.padic_matrix_set_transform p)) G, map (Int.castRingHom (PrimeLocalAnalysis.padic_matrix_set_transform p)) H]
    (binary_auxiliary_polynomial p), ?_, ?_⟩
  · rw [map_add, WittVector.add_coeff_zero, hne_106, h_ne_zero_173, map_add, map_add]
  · rw [map_add]; exact (totalDegree_add _ _).trans (max_le h_loc_19712 h_loc_20960)
  · refine (totalDegree_add _ _).trans (max_le ((totalDegree_add _ _).trans
      (max_le h_mem_205 h_mem_18)) ?_)
    refine (total_degree_eval_linear_le _ _ D ?_).trans
      (Nat.mul_le_mul_right _ (correction_polynomial_degree_le_prime p))
    intro s; fin_cases s
    · exact h_loc_19712
    · exact h_loc_20960
  · rw [map_add, witt_constant_coeff_eval, continuous_matrix_eq, hle_101, map_add, map_add, quadratic_coordinate_transform_bound, wed_100]
    simp only [map_add, add_mul, Finset.sum_add_distrib]
    ring

omit [DecidableEq ι] in
theorem integer_polynomial_degree_condition.mul {D E : ℕ} {G H : MvPolynomial ι ℤ} (hG : integer_polynomial_degree_condition p D G)
    (hH : integer_polynomial_degree_condition p E H) : integer_polynomial_degree_condition p (D + E) (G * H) := by
  obtain ⟨hne_106, h_loc_19712, h_le_557, h_mem_205, continuous_matrix_eq⟩ := hG
  obtain ⟨h_ne_zero_173, h_loc_20960, h_le_5971, h_mem_18, hle_101⟩ := hH
  refine ⟨?_, ?_, map (Int.castRingHom (PrimeLocalAnalysis.padic_matrix_set_transform p)) G ^ p * h_le_5971 +
    map (Int.castRingHom (PrimeLocalAnalysis.padic_matrix_set_transform p)) H ^ p * h_le_557, ?_, ?_⟩
  · rw [map_mul, WittVector.mul_coeff_zero, hne_106, h_ne_zero_173, map_mul, map_mul]
  · rw [map_mul]; exact (totalDegree_mul _ _).trans (Nat.add_le_add h_loc_19712 h_loc_20960)
  · refine (totalDegree_add _ _).trans (max_le ?_ ?_)
    · refine (totalDegree_mul _ _).trans ?_
      have := (totalDegree_pow (map (Int.castRingHom (PrimeLocalAnalysis.padic_matrix_set_transform p)) G) p).trans
        (Nat.mul_le_mul_left p h_loc_19712)
      nlinarith
    · refine (totalDegree_mul _ _).trans ?_
      have := (totalDegree_pow (map (Int.castRingHom (PrimeLocalAnalysis.padic_matrix_set_transform p)) H) p).trans
        (Nat.mul_le_mul_left p h_loc_20960)
      nlinarith
  · rw [map_mul, coeff_one_mul_1, hne_106, h_ne_zero_173, continuous_matrix_eq, hle_101, ← frobenius_polynomial_map,
      ← frobenius_polynomial_map]
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, add_mul,
      Finset.sum_add_distrib, frobenius_polynomial_map]
    simp only [Finset.mul_sum, mul_add]
    simp only [mul_assoc, map_pow]
    ring

omit [DecidableEq ι] in
theorem variable_power_has_weight_exponent (l : ι) (e : ℕ) :
    integer_polynomial_degree_condition p e ((X l : MvPolynomial ι ℤ) ^ e) := by
  induction e with
  | zero => rw [pow_zero, ← C_1]; exact constant_polynomial_condition p 1
  | succ e ih => rw [pow_succ]; exact ih.mul p (variable_has_weight_one p l)

omit [DecidableEq ι] in
theorem monomial_has_weight_degree (m : ι →₀ ℕ) (c : ℤ) :
    integer_polynomial_degree_condition p m.degree (monomial m c) := by
  classical
  rw [monomial_eq, Finsupp.prod]
  have height_bound_prod : ∀ s : Finset ι, integer_polynomial_degree_condition p (∑ l ∈ s, m l)
      (∏ l ∈ s, (X l : MvPolynomial ι ℤ) ^ m l) := by
    intro s
    induction s using Finset.induction_on with
    | empty => rw [Finset.prod_empty, Finset.sum_empty, ← C_1]; exact constant_polynomial_condition p 1
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      exact (variable_power_has_weight_exponent p a (m a)).mul p ih
  have := (constant_polynomial_condition p c).mul p (height_bound_prod m.support)
  rw [zero_add] at this
  exact this

omit [DecidableEq ι] in
theorem polynomial_has_weight_total_degree (G : MvPolynomial ι ℤ) :
    integer_polynomial_degree_condition p G.totalDegree G := by
  classical
  conv => enter [3]; rw [G.as_sum]
  have h0 := (constant_polynomial_condition (ι := ι) p 0).mono p (Nat.zero_le G.totalDegree)
  rw [C_0] at h0
  exact Finset.sum_induction _ (integer_polynomial_degree_condition p G.totalDegree) (fun _ _ ha hb => ha.add p hb) h0
    fun m hm => (monomial_has_weight_degree p m _).mono p (le_totalDegree hm)

theorem exists_dependent_partial_relation (i : V.dependent) :
    ∃ h : MvPolynomial ι (PrimeLocalAnalysis.padic_matrix_set_transform p), h.totalDegree ≤ p * (V.eqn i).totalDegree ∧
      (V.witt_constraint_polynomials p i).coeff 1 = ∑ j, disjoint_average_norm_dist_bounds p (fun _ : ι => 2) (PrimeLocalAnalysis.padic_matrix_set_transform p)
        (map (Int.castRingHom _) (pderiv j (V.eqn i))) * X (binary_relation_term_2 j) +
        quadratic_coordinate_map (PrimeLocalAnalysis.padic_matrix_set_transform p) h := by
  obtain ⟨-, -, h, hh, he⟩ := polynomial_has_weight_total_degree p (V.eqn i)
  exact ⟨h, hh, he⟩

end MultivariatePolynomials_2

end w_arith.AbelianHeights_1
