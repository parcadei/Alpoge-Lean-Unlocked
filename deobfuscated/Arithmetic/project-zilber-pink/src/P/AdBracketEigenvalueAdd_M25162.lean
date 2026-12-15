import P.AevalSectionEqInvSmul_M28426

noncomputable section
namespace w_arith.D
open Polynomial

variable {K : Type} [Field K]

private theorem nat_degree_sum_le_of_ne_zero {ι : Type*} (s : Finset ι) (f : ι → K[X]) (b : ℤ)
    (h : ∀ x ∈ s, f x ≠ 0 → ((f x).natDegree : ℤ) ≤ b) :
    ∑ x ∈ s, f x ≠ 0 → ((∑ x ∈ s, f x).natDegree : ℤ) ≤ b := by
  refine Finset.sum_induction f (fun p : K[X] => p ≠ 0 → (p.natDegree : ℤ) ≤ b) ?_ ?_ h
  · intro p q hp hq hpq
    by_cases h1 : p = 0
    · rw [h1, zero_add] at hpq ⊢
      exact hq hpq
    by_cases h2 : q = 0
    · rw [h2, add_zero] at hpq ⊢
      exact hp hpq
    have e1 := hp h1
    have e2 := hq h2
    rcases le_max_iff.mp (natDegree_add_le p q) with h3 | h3
    · have h4 : ((p + q).natDegree : ℤ) ≤ p.natDegree := by exact_mod_cast h3
      linarith
    · have h4 : ((p + q).natDegree : ℤ) ≤ q.natDegree := by exact_mod_cast h3
      linarith
  · intro h0
    exact absurd rfl h0

private theorem weight_zero_1 {a : ℕ} {b : ℤ} : DifferentialHeightData a b (0 : K[X][X]) := by
  intro i hi
  simp at hi

private theorem ad_bracket_eigenvalue_add {a : ℕ} {b : ℤ} {u v : K[X][X]} (hu : DifferentialHeightData a b u) (wed_100 : DifferentialHeightData a b v) :
    DifferentialHeightData a b (u + v) := by
  intro i hi
  rw [coeff_add] at hi ⊢
  by_cases h1 : u.coeff i = 0
  · rw [h1, zero_add] at hi ⊢
    exact wed_100 i hi
  by_cases h2 : v.coeff i = 0
  · rw [h2, add_zero] at hi ⊢
    exact hu i hi
  have e1 := hu i h1
  have e2 := wed_100 i h2
  rcases le_max_iff.mp (natDegree_add_le (u.coeff i) (v.coeff i)) with h3 | h3
  · have h4 : ((u.coeff i + v.coeff i).natDegree : ℤ) ≤ (u.coeff i).natDegree := by
      exact_mod_cast h3
    linarith
  · have h4 : ((u.coeff i + v.coeff i).natDegree : ℤ) ≤ (v.coeff i).natDegree := by
      exact_mod_cast h3
    linarith

private theorem differential_height_neg {a : ℕ} {b : ℤ} {u : K[X][X]} (hu : DifferentialHeightData a b u) : DifferentialHeightData a b (-u) := by
  intro i hi
  rw [coeff_neg] at hi ⊢
  rw [natDegree_neg]
  exact hu i (neg_ne_zero.mp hi)

private theorem differential_height_sub {a : ℕ} {b : ℤ} {u v : K[X][X]} (hu : DifferentialHeightData a b u) (wed_100 : DifferentialHeightData a b v) :
    DifferentialHeightData a b (u - v) := by
  rw [sub_eq_add_neg]
  exact ad_bracket_eigenvalue_add hu (differential_height_neg wed_100)

private theorem differential_height_smul {a : ℕ} {b : ℤ} (s : ℤˣ) {u : K[X][X]} (hu : DifferentialHeightData a b u) :
    DifferentialHeightData a b (s • u) := by
  rcases Int.units_eq_one_or s with rfl | rfl
  · simpa using hu
  · simpa using differential_height_neg hu

private theorem differential_height_mul {a : ℕ} {n m : ℤ} {u v : K[X][X]} (hu : DifferentialHeightData a n u) (wed_100 : DifferentialHeightData a m v) :
    DifferentialHeightData a (n + m) (u * v) := by
  intro k hk
  rw [coeff_mul] at hk ⊢
  have key := nat_degree_sum_le_of_ne_zero (Finset.HasAntidiagonal.antidiagonal k)
    (fun x => u.coeff x.1 * v.coeff x.2) (n + m - a * k) (by
      rintro ⟨i, j⟩ hx eva_108
      have hij : i + j = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
      have h1 : u.coeff i ≠ 0 := left_ne_zero_of_mul eva_108
      have h2 : v.coeff j ≠ 0 := right_ne_zero_of_mul eva_108
      have e1 := hu i h1
      have e2 := wed_100 j h2
      have spe_100 : ((u.coeff i * v.coeff j).natDegree : ℤ) ≤
          (u.coeff i).natDegree + (v.coeff j).natDegree := by
        exact_mod_cast natDegree_mul_le
      subst hij
      push_cast
      linarith) hk
  linarith

private theorem differential_height_block_diagonal {a : ℕ} {b : ℤ} {ι : Type*} (s : Finset ι) (f : ι → K[X][X])
    (h : ∀ i ∈ s, DifferentialHeightData a b (f i)) : DifferentialHeightData a b (∑ i ∈ s, f i) :=
  Finset.sum_induction f (DifferentialHeightData a b) (fun _ _ => ad_bracket_eigenvalue_add) weight_zero_1 h

private theorem differential_height_monomial_1 {a : ℕ} {b : ℤ} {c : K[X]} {k : ℕ}
    (h : c ≠ 0 → (c.natDegree : ℤ) + a * k ≤ b) : DifferentialHeightData a b (C c * X ^ k) := by
  intro i hi
  rw [coeff_C_mul_X_pow] at hi ⊢
  split_ifs at hi ⊢ with h0
  · subst h0
    exact h hi
  · exact absurd rfl hi

private theorem differential_height_constant {a : ℕ} {b : ℤ} {c : K[X]} (h : c ≠ 0 → (c.natDegree : ℤ) ≤ b) :
    DifferentialHeightData a b (C c) := by
  have e : (C c : K[X][X]) = C c * X ^ 0 := by simp
  rw [e]
  exact differential_height_monomial_1 fun hc => by simpa using h hc

private theorem differential_height_finset_prod {a : ℕ} {ι : Type*} (s : Finset ι) (b : ι → ℤ) (f : ι → K[X][X])
    (h : ∀ i ∈ s, DifferentialHeightData a (b i) (f i)) : DifferentialHeightData a (∑ i ∈ s, b i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (differential_height_constant (a := a) (b := 0) (c := (1 : K[X])) fun _ => by simp)
  | @insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    exact differential_height_mul (h j (Finset.mem_insert_self j s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private theorem differential_height_mod_monic {a N : ℕ} {G : K[X][X]} (hG : G.Monic) (hN : G.natDegree = N)
    (hw : DifferentialHeightData a (a * N : ℤ) G) :
    ∀ (k : ℕ) (n : ℤ) (u : K[X][X]), u.natDegree = k → DifferentialHeightData a n u → DifferentialHeightData a n (u %ₘ G) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro n u hk hu
  by_cases hb : u.degree < G.degree
  · rwa [(modByMonic_eq_self_iff hG).2 hb]
  rw [not_lt] at hb
  have hne_106 : G ≠ 0 := hG.ne_zero
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [degree_zero, le_bot_iff, degree_eq_bot] at hb
    exact hne_106 hb
  have h_loc_15795 : N ≤ k := hN ▸ hk ▸ natDegree_le_natDegree hb
  have hlc : u.coeff k ≠ 0 := by
    rw [← hk]
    exact leadingCoeff_ne_zero.mpr hu0
  set w : K[X][X] := C (u.coeff k) * X ^ (k - N) with h_arg_5646
  have h_loc_7434 : DifferentialHeightData a (n - a * N) w := by
    refine differential_height_monomial_1 fun _ => ?_
    have g := hu k hlc
    rw [Nat.cast_sub h_loc_15795]
    linarith
  have hwG : DifferentialHeightData a n (w * G) := by
    have := differential_height_mul h_loc_7434 hw
    rwa [sub_add_cancel] at this
  have orbit_height : u %ₘ G = (u - w * G) %ₘ G := by
    conv_lhs => rw [← sub_add_cancel u (w * G)]
    rw [add_modByMonic, (modByMonic_eq_zero_iff_dvd hG).2 (dvd_mul_left G w), add_zero]
  rw [orbit_height]
  by_cases hu' : u - w * G = 0
  · rw [hu', zero_modByMonic]
    exact weight_zero_1
  have exists_weighted_homogeneous_monic_relation : (w * G).degree = u.degree := by
    rw [hG.degree_mul, h_arg_5646, degree_C_mul_X_pow _ hlc, degree_eq_natDegree hne_106,
      degree_eq_natDegree hu0, hN, hk, ← Nat.cast_add, Nat.sub_add_cancel h_loc_15795]
  have hlead : u.leadingCoeff = (w * G).leadingCoeff := by
    rw [leadingCoeff_mul_monic hG, h_arg_5646, leadingCoeff_C_mul_X_pow, leadingCoeff, hk]
  have hlt : (u - w * G).degree < u.degree := degree_sub_lt exists_weighted_homogeneous_monic_relation.symm hu0 hlead
  have log_height_nat_cast_le_finrank_mul : (u - w * G).natDegree < k := hk ▸ natDegree_lt_natDegree hu' hlt
  exact ih _ log_height_nat_cast_le_finrank_mul n (u - w * G) rfl (differential_height_sub hu hwG)

private theorem left_mul_matrix_eq_remainder_coeff {G : K[X][X]} (hG : G.Monic) (u : K[X][X])
    (i j : Fin (AdjoinRoot.powerBasis' hG).dim) :
    Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hG).basis (AdjoinRoot.mk G u) i j =
      ((u * X ^ (j : ℕ)) %ₘ G).coeff i := by
  rw [Algebra.leftMulMatrix_eq_repr_mul]
  simp only [PowerBasis.coe_basis, AdjoinRoot.powerBasis'_gen]
  rw [← AdjoinRoot.mk_X, ← map_pow, ← map_mul]
  rfl

theorem adjoin_root_left_mul_matrix_bound {a N n : ℕ} {G u : K[X][X]} (hG : G.Monic)
    (hN : G.natDegree = N) (h_loc_2234 : DifferentialHeightData a (a * N : ℤ) G) (hu : DifferentialHeightData a (n : ℤ) u) :
    DifferentialHeightData n ((N * n : ℕ) : ℤ)
      (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hG).basis (AdjoinRoot.mk G u)).charpoly := by
  set M := Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hG).basis (AdjoinRoot.mk G u) with h_arg_5284
  have hM : ∀ i j, M i j ≠ 0 → ((M i j).natDegree : ℤ) + a * (i : ℕ) ≤ n + a * (j : ℕ) := by
    intro i j h
    rw [h_arg_5284, left_mul_matrix_eq_remainder_coeff] at h ⊢
    have hx : (X : K[X][X]) ^ (j : ℕ) = C 1 * X ^ (j : ℕ) := by simp
    have hxw : DifferentialHeightData a ((a : ℤ) * (j : ℕ)) ((X : K[X][X]) ^ (j : ℕ)) := by
      rw [hx]
      exact differential_height_monomial_1 fun _ => by simp
    exact differential_height_mod_monic hG hN h_loc_2234 _ _ _ rfl (differential_height_mul hu hxw) i h
  have hE : ∀ i j : Fin (AdjoinRoot.powerBasis' hG).dim, DifferentialHeightData n ((n : ℤ) + a * (j : ℕ) - a * (i : ℕ)) (M.charmatrix i j) := by
    intro i j
    by_cases hij : i = j
    · subst hij
      have e1 : M.charmatrix i i = X - C (M i i) := by simp
      have e2 : ((n : ℤ) + a * (i : ℕ) - a * (i : ℕ)) = n := by ring
      rw [e1, e2]
      have hX : DifferentialHeightData n (n : ℤ) (X : K[X][X]) := by
        have spe_100 : (X : K[X][X]) = C 1 * X ^ 1 := by simp
        rw [spe_100]
        exact differential_height_monomial_1 fun _ => by simp
      refine differential_height_sub hX (differential_height_constant fun h => ?_)
      have := hM i i h
      linarith
    · have e1 : M.charmatrix i j = -C (M i j) := by simp [hij]
      rw [e1]
      refine differential_height_neg (differential_height_constant fun h => ?_)
      have := hM i j h
      linarith
  rw [Matrix.charpoly, Matrix.det_apply]
  apply differential_height_block_diagonal
  intro σ _
  apply differential_height_smul
  have e := Equiv.sum_comp σ (fun j : Fin (AdjoinRoot.powerBasis' hG).dim => (a : ℤ) * (j : ℕ))
  have hsum : ∑ j : Fin (AdjoinRoot.powerBasis' hG).dim, ((n : ℤ) + a * (j : ℕ) - a * ((σ j : Fin _) : ℕ)) = ((N * n : ℕ) : ℤ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, e, add_sub_cancel_right,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, AdjoinRoot.powerBasis'_dim, hN,
      nsmul_eq_mul]
    push_cast
    ring
  rw [← hsum]
  exact differential_height_finset_prod _ _ _ fun j _ => hE (σ j) j

theorem polynomial_matrix_field_criterion : nat_degree_charpoly_coeff_left_mul_le := by
  intro K _ a N n G u hG hN h_loc_2234 hu i hi
  have h_loc_19697 : DifferentialHeightData a ((a : ℤ) * N) G := by
    rwa [Nat.cast_mul] at h_loc_2234
  have h := adjoin_root_left_mul_matrix_bound hG hN h_loc_19697 hu
  set P := (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hG).basis (AdjoinRoot.mk G u)).charpoly
  by_cases h0 : P.coeff (N - i) = 0
  · rw [h0, natDegree_zero]
    exact Nat.zero_le _
  · have e := h (N - i) h0
    have key : ((P.coeff (N - i)).natDegree : ℤ) ≤ ((i * n : ℕ) : ℤ) := by
      push_cast [Nat.cast_sub hi] at e ⊢
      nlinarith
    exact_mod_cast key

end w_arith.D
