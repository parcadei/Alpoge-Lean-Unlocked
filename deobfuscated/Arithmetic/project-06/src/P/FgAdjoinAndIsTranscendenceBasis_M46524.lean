import P.NatDegreeMonicRemainder_M39943

noncomputable section
namespace w_arith.PlaneModel_1
open NumberField Polynomial IntermediateField Module WithZero D

variable {R : Type} [CommRing R]

private def nested_polynomial_exponent_condition (d : ℕ) (p : R[X][X]) (e : ℤ) : Prop :=
  ∀ b, p.coeff b ≠ 0 → ((p.coeff b).natDegree : ℤ) + d * b ≤ e

private lemma nested_polynomial_exponent_condition.mono {d : ℕ} {p : R[X][X]} {e e' : ℤ} (h : nested_polynomial_exponent_condition d p e) (he : e ≤ e') :
    nested_polynomial_exponent_condition d p e' := fun b hb => (h b hb).trans he

private lemma exponent_condition_zero (d : ℕ) (e : ℤ) : nested_polynomial_exponent_condition d (0 : R[X][X]) e := fun b hb => by
  simp at hb

private lemma nested_polynomial_exponent_condition.add {d : ℕ} {p q : R[X][X]} {e : ℤ} (hp : nested_polynomial_exponent_condition d p e) (hq : nested_polynomial_exponent_condition d q e) :
    nested_polynomial_exponent_condition d (p + q) e := by
  intro b hb
  rw [coeff_add] at hb ⊢
  by_cases h1 : p.coeff b = 0
  · rw [h1, zero_add] at hb ⊢
    exact hq b hb
  by_cases h2 : q.coeff b = 0
  · rw [h2, add_zero] at hb ⊢
    exact hp b hb
  have h_loc_21736 := hp b h1
  have h2' := hq b h2
  rcases le_max_iff.mp (natDegree_add_le (p.coeff b) (q.coeff b)) with h | h
  · have : ((p.coeff b + q.coeff b).natDegree : ℤ) ≤ (p.coeff b).natDegree := by exact_mod_cast h
    linarith
  · have : ((p.coeff b + q.coeff b).natDegree : ℤ) ≤ (q.coeff b).natDegree := by exact_mod_cast h
    linarith

private lemma nested_polynomial_exponent_condition.exi_106 {d : ℕ} {p : R[X][X]} {e : ℤ} (hp : nested_polynomial_exponent_condition d p e) : nested_polynomial_exponent_condition d (-p) e := by
  intro b hb
  rw [coeff_neg, neg_ne_zero] at hb
  rw [coeff_neg, natDegree_neg]
  exact hp b hb

private lemma nested_polynomial_exponent_condition.fg_adjoin_and_is_transcendence_basis {d : ℕ} {p q : R[X][X]} {e : ℤ} (hp : nested_polynomial_exponent_condition d p e) (hq : nested_polynomial_exponent_condition d q e) :
    nested_polynomial_exponent_condition d (p - q) e := by
  rw [sub_eq_add_neg]
  exact hp.add hq.exi_106

private lemma nat_degree_sum_le_int {ι : Type*} (s : Finset ι) (f : ι → R[X]) (n : ℤ) (h0 : 0 ≤ n)
    (h : ∀ i ∈ s, ((f i).natDegree : ℤ) ≤ n) : ((∑ i ∈ s, f i).natDegree : ℤ) ≤ n := by
  have := natDegree_sum_le_of_forall_le s f (n := n.toNat) fun i hi => by
    have := h i hi
    omega
  omega

private lemma nested_polynomial_exponent_condition.mul {d : ℕ} {p q : R[X][X]} {e f : ℤ} (hp : nested_polynomial_exponent_condition d p e) (hq : nested_polynomial_exponent_condition d q f) :
    nested_polynomial_exponent_condition d (p * q) (e + f) := by
  intro b hb
  rw [coeff_mul] at hb ⊢
  obtain ⟨x, hx, eva_108⟩ := Finset.exists_ne_zero_of_sum_ne_zero hb
  have hxb := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  have hx1 := hp _ (left_ne_zero_of_mul eva_108)
  have hx2 := hq _ (right_ne_zero_of_mul eva_108)
  have hdx : (d : ℤ) * b = d * x.1 + d * x.2 := by rw [← hxb]; push_cast; ring
  have hpos : 0 ≤ e + f - d * b := by
    have := (p.coeff x.1).natDegree.cast_nonneg (α := ℤ)
    have := (q.coeff x.2).natDegree.cast_nonneg (α := ℤ)
    linarith
  have key := nat_degree_sum_le_int (Finset.HasAntidiagonal.antidiagonal b)
    (fun y : ℕ × ℕ => p.coeff y.1 * q.coeff y.2) (e + f - d * b) hpos fun y hy => by
    have hyb := Finset.HasAntidiagonal.mem_antidiagonal.mp hy
    by_cases h : p.coeff y.1 * q.coeff y.2 = 0
    · rw [h, natDegree_zero]
      exact_mod_cast hpos
    · have hy1 := hp _ (left_ne_zero_of_mul h)
      have hy2 := hq _ (right_ne_zero_of_mul h)
      have hdy : (d : ℤ) * b = d * y.1 + d * y.2 := by rw [← hyb]; push_cast; ring
      have hm : ((p.coeff y.1 * q.coeff y.2).natDegree : ℤ) ≤
          (p.coeff y.1).natDegree + (q.coeff y.2).natDegree := by
        exact_mod_cast natDegree_mul_le
      linarith
  linarith

private lemma exponent_condition_C (d : ℕ) (c : R[X]) (e : ℤ) (h : c ≠ 0 → (c.natDegree : ℤ) ≤ e) :
    nested_polynomial_exponent_condition d (C c) e := by
  intro b hb
  rw [coeff_C] at hb ⊢
  split_ifs at hb ⊢ with analytic_polynomial_condition_of_special_linear
  · subst analytic_polynomial_condition_of_special_linear
    simpa using h hb
  · exact absurd rfl hb

private lemma exponent_condition_X_pow (d n : ℕ) : nested_polynomial_exponent_condition d ((X : R[X][X]) ^ n) (d * n) := by
  intro b hb
  rw [coeff_X_pow] at hb ⊢
  split_ifs at hb ⊢ with admissible_forms_criterion
  · subst admissible_forms_criterion
    simp
  · exact absurd rfl hb

private lemma exponent_condition_var (d : ℕ) : nested_polynomial_exponent_condition d (X : R[X][X]) d := by
  simpa using exponent_condition_X_pow (R := R) d 1

private lemma exponent_condition_sum {d : ℕ} {ι : Type*} (s : Finset ι) (f : ι → R[X][X]) (e : ℤ)
    (h : ∀ i ∈ s, nested_polynomial_exponent_condition d (f i) e) : nested_polynomial_exponent_condition d (∑ i ∈ s, f i) e := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using exponent_condition_zero d e
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private lemma polynomial_exponent_prod {d : ℕ} {ι : Type*} (s : Finset ι) (f : ι → R[X][X]) (e : ι → ℤ)
    (h : ∀ i ∈ s, nested_polynomial_exponent_condition d (f i) (e i)) : nested_polynomial_exponent_condition d (∏ i ∈ s, f i) (∑ i ∈ s, e i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using exponent_condition_X_pow (R := R) d 0
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private lemma nested_polynomial_exponent_condition.unit_scaling_preserves_height_and_degree {d : ℕ} {p : R[X][X]} {e : ℤ} (hp : nested_polynomial_exponent_condition d p e) (u : ℤˣ) :
    nested_polynomial_exponent_condition d (u • p) e := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simpa using hp
  · simpa using hp.exi_106

private lemma polynomial_exponent_of_coeff_bounds {g : R[X][X]} {δ : ℕ}
    (h_loc_18451 : ∀ i, (g.coeff i).natDegree ≤ δ * (g.natDegree - i)) : nested_polynomial_exponent_condition δ g (δ * g.natDegree) := by
  intro i hi
  have combine_arithmetic_bounds : i ≤ g.natDegree := le_natDegree_of_ne_zero hi
  have h := h_loc_18451 i
  have : ((δ * (g.natDegree - i) : ℕ) : ℤ) = δ * g.natDegree - δ * i := by
    push_cast [Nat.cast_sub combine_arithmetic_bounds]
    ring
  have h' : ((g.coeff i).natDegree : ℤ) ≤ ((δ * (g.natDegree - i) : ℕ) : ℤ) := by exact_mod_cast h
  linarith

private lemma nested_polynomial_exponent_condition.exponent_condition_mod_by_monic {g q : R[X][X]} (hg : g.Monic) {δ : ℕ} {E : ℤ}
    (h_mem_530 : nested_polynomial_exponent_condition δ g (δ * g.natDegree)) (hq : nested_polynomial_exponent_condition δ q E) (h_loc_10654 : q.natDegree ≤ g.natDegree) :
    nested_polynomial_exponent_condition δ (q %ₘ g) E := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · intro b hb
    exact absurd (Subsingleton.elim _ _) hb
  set c := q.coeff g.natDegree
  have exists_weighted_homogeneous_monic_relation : degree (q - C c * g) < degree g := by
    rw [degree_eq_natDegree hg.ne_zero, degree_lt_iff_coeff_zero]
    intro n hn
    have hn' : g.natDegree ≤ n := by exact_mod_cast hn
    rw [coeff_sub, coeff_C_mul]
    rcases hn'.eq_or_lt with h | h
    · subst h
      rw [hg.coeff_natDegree, mul_one, sub_self]
    · rw [coeff_eq_zero_of_natDegree_lt (h_loc_10654.trans_lt h), coeff_eq_zero_of_natDegree_lt h, mul_zero,
        sub_zero]
  have hr : q %ₘ g = q - C c * g := by
    have h1 : (q - C c * g) %ₘ g = q - C c * g := (modByMonic_eq_self_iff hg).2 exists_weighted_homogeneous_monic_relation
    have h2 : (q - C c * g) %ₘ g = q %ₘ g := modByMonic_eq_of_dvd_sub hg ⟨-C c, by ring⟩
    rw [← h2, h1]
  rw [hr]
  by_cases hc : c = 0
  · rw [hc, C_0, zero_mul, sub_zero]
    exact hq
  refine hq.fg_adjoin_and_is_transcendence_basis ?_
  have := hq _ hc
  exact ((exponent_condition_C δ c c.natDegree fun _ => le_rfl).mul h_mem_530).mono (by linarith)

private lemma polynomial_exponent_pow_mod {g : R[X][X]} (hg : g.Monic) {δ : ℕ}
    (h_mem_530 : nested_polynomial_exponent_condition δ g (δ * g.natDegree)) (b : ℕ) : nested_polynomial_exponent_condition δ ((X : R[X][X]) ^ b %ₘ g) (δ * b) := by
  induction b with
  | zero =>
    exact nested_polynomial_exponent_condition.exponent_condition_mod_by_monic hg h_mem_530 (exponent_condition_X_pow δ 0) (by simp)
  | succ b ih =>
    have hdvd : (X : R[X][X]) ^ (b + 1) %ₘ g = (X * (X ^ b %ₘ g)) %ₘ g := by
      refine modByMonic_eq_of_dvd_sub hg ⟨X * (X ^ b /ₘ g), ?_⟩
      linear_combination (-X) * modByMonic_add_div ((X : R[X][X]) ^ b) g
    rw [hdvd]
    have hN : (X * (X ^ b %ₘ g)).natDegree ≤ g.natDegree := by
      by_cases g1 : g = 1
      · simp [g1]
      have hlt := natDegree_modByMonic_lt ((X : R[X][X]) ^ b) hg g1
      have := natDegree_mul_le (p := (X : R[X][X])) (q := X ^ b %ₘ g)
      have := natDegree_X_le (R := R[X])
      omega
    exact nested_polynomial_exponent_condition.exponent_condition_mod_by_monic hg h_mem_530
      (((exponent_condition_var δ).mul ih).mono (by push_cast; ring_nf; rfl)) hN

private lemma nested_polynomial_exponent_condition.submodule_limit_model_mod_by_monic {g p : R[X][X]} (hg : g.Monic) {δ : ℕ} {E : ℤ}
    (h_mem_530 : nested_polynomial_exponent_condition δ g (δ * g.natDegree)) (hp : nested_polynomial_exponent_condition δ p E) : nested_polynomial_exponent_condition δ (p %ₘ g) E := by
  have hsum : p %ₘ g = ∑ i ∈ p.support, C (p.coeff i) * ((X : R[X][X]) ^ i %ₘ g) := by
    change modByMonicHom g p = _
    conv_lhs => rw [← p.sum_C_mul_X_pow_eq]
    rw [Polynomial.sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [C_mul', map_smul, modByMonicHom_apply, ← C_mul']
  rw [hsum]
  refine exponent_condition_sum _ _ _ fun i _ => ?_
  by_cases hc : p.coeff i = 0
  · rw [hc, C_0, zero_mul]
    exact exponent_condition_zero δ E
  have := hp i hc
  exact ((exponent_condition_C δ _ _ fun _ => le_rfl).mul (polynomial_exponent_pow_mod hg h_mem_530 i)).mono this

private lemma polynomial_exponent_charpoly {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n R[X]) (s : ℕ)
    (w : n → ℤ) (hM : ∀ l k, M l k ≠ 0 → ((M l k).natDegree : ℤ) + w l ≤ s + w k) :
    nested_polynomial_exponent_condition s M.charpoly (s * Fintype.card n) := by
  have hentry : ∀ l k, nested_polynomial_exponent_condition s (Matrix.charmatrix M l k) (s + w k - w l) := by
    intro l k
    by_cases hlk : l = k
    · subst hlk
      rw [Matrix.charmatrix_apply_eq]
      refine ((exponent_condition_var s).mono (by simp)).fg_adjoin_and_is_transcendence_basis (exponent_condition_C s _ _ fun h => ?_)
      have := hM l l h
      linarith
    · rw [Matrix.charmatrix_apply_ne _ _ _ hlk]
      refine (exponent_condition_C s _ _ fun h => ?_).exi_106
      have := hM l k h
      linarith
  rw [Matrix.charpoly, Matrix.det_apply]
  refine exponent_condition_sum _ _ _ fun σ _ => ?_
  refine ((polynomial_exponent_prod _ _ _ fun i _ => hentry (σ i) i).mono (le_of_eq ?_)).unit_scaling_preserves_height_and_degree _
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Equiv.sum_comp σ w]
  simp [Finset.card_univ, mul_comm]

theorem nat_degree_remainder_coeff_le (g A : R[X][X]) (hg : g.Monic) (δ m : ℕ)
    (h_loc_18451 : ∀ i, (g.coeff i).natDegree ≤ δ * (g.natDegree - i)) (hA : A.natDegree ≤ m)
    (hA' : ∀ i, (A.coeff i).natDegree ≤ m) (j : ℕ) :
    ((monic_remainder g A hg).coeff j).natDegree ≤ (m + δ * m) * (g.natDegree - j) := by
  have h_mem_530 := polynomial_exponent_of_coeff_bounds h_loc_18451
  have h_le_4083 : nested_polynomial_exponent_condition δ A (m + δ * m) := by
    intro i hi
    have h1 : i ≤ m := (le_natDegree_of_ne_zero hi).trans hA
    have h2 := hA' i
    have : (δ : ℤ) * i ≤ δ * m := by exact_mod_cast Nat.mul_le_mul_left δ h1
    have : ((A.coeff i).natDegree : ℤ) ≤ m := by exact_mod_cast h2
    linarith
  have hentry : ∀ l k : Fin (AdjoinRoot.powerBasis' hg).dim,
      Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hg).basis (AdjoinRoot.mk g A) l k =
        ((A * X ^ (k : ℕ)) %ₘ g).coeff l := by
    intro l k
    rw [Algebra.leftMulMatrix_eq_repr_mul, PowerBasis.coe_basis, AdjoinRoot.powerBasis'_gen,
      ← AdjoinRoot.mk_X]
    beta_reduce
    rw [← map_pow, ← map_mul]
    exact (AdjoinRoot.powerBasisAux'_repr_apply_to_fun hg _ l).trans (by rw [AdjoinRoot.modByMonicHom_mk])
  have hW := polynomial_exponent_charpoly
    (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hg).basis (AdjoinRoot.mk g A)) (m + δ * m)
    (fun l => (δ : ℤ) * (l : ℕ)) fun l k h => by
      rw [hentry] at h ⊢
      have := nested_polynomial_exponent_condition.submodule_limit_model_mod_by_monic hg h_mem_530 (h_le_4083.mul (exponent_condition_X_pow δ k)) l h
      push_cast
      linarith
  rw [Fintype.card_fin] at hW
  replace hW : nested_polynomial_exponent_condition (m + δ * m) (monic_remainder g A hg) ((m + δ * m : ℕ) * g.natDegree) := hW
  by_cases hc : (monic_remainder g A hg).coeff j = 0
  · simp [hc]
  have key := hW j hc
  set wt := m + δ * m
  rcases le_total j g.natDegree with hj | hj
  · have : ((wt * (g.natDegree - j) : ℕ) : ℤ) = wt * g.natDegree - wt * j := by
      push_cast [Nat.cast_sub hj]
      ring
    have : (((monic_remainder g A hg).coeff j).natDegree : ℤ) ≤ ((wt * (g.natDegree - j) : ℕ) : ℤ) := by
      linarith
    exact_mod_cast this
  · rw [Nat.sub_eq_zero_of_le hj, mul_zero]
    have : (wt : ℤ) * g.natDegree ≤ wt * j := by exact_mod_cast Nat.mul_le_mul_left wt hj
    have : (((monic_remainder g A hg).coeff j).natDegree : ℤ) ≤ 0 := by linarith
    exact_mod_cast this

end w_arith.PlaneModel_1
