module
public import P.MaxEntryValuationLtInverseBound_M11831
public import P.PolynomialRootSizeBound_M30111
public import P.MvPolynomialMulBoundedAdd_M50436
public import P.Jump_M35996

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1
namespace finite_place_bound_2
open MvPolynomial w_arith.V.EffectiveForm_1

theorem eq_of_coordinate_data {b : ℕ} : ∀ {n : ℕ} {f g : Fin n → ℕ}, (∀ i, f i < b) → (∀ i, g i < b) →
    ∑ i, f i * b ^ (i : ℕ) = ∑ i, g i * b ^ (i : ℕ) → f = g
  | 0, _, _, _, _, _ => funext fun i => i.elim0
  | n + 1, f, g, hf, hg, h => by
    have e : ∀ u : Fin (n + 1) → ℕ, ∑ i, u i * b ^ (i : ℕ) = u 0 + b * ∑ i : Fin n, u i.succ * b ^ (i : ℕ) := by
      intro u
      rw [Fin.sum_univ_succ, Finset.mul_sum]
      simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ]
      exact congrArg _ (Finset.sum_congr rfl fun i _ => by ring)
    rw [e f, e g] at h
    have hb : 0 < b := (Nat.zero_le _).trans_lt (hf 0)
    have h0 : f 0 = g 0 := by
      have := congrArg (· % b) h
      simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hf 0), Nat.mod_eq_of_lt (hg 0)] using this
    have h1 := eq_of_coordinate_data (f := fun i => f i.succ) (g := fun i => g i.succ) (fun _ => hf _) (fun _ => hg _) (by
      have := congrArg (· / b) h
      simpa [Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt (hf 0), Nat.div_eq_of_lt (hg 0)] using this)
    funext i
    exact Fin.cases h0 (fun j => congrFun h1 j) i

theorem finite_power_sum_bound {b : ℕ} : ∀ {n : ℕ} {f : Fin n → ℕ}, (∀ i, f i < b) → ∑ i, f i * b ^ (i : ℕ) < b ^ n
  | 0, _, _ => by simp
  | n + 1, f, hf => by
    rw [Fin.sum_univ_succ, Finset.sum_congr rfl fun (i : Fin n) _ =>
      show f i.succ * b ^ ((i.succ : Fin (n + 1)) : ℕ) = b * (f i.succ * b ^ (i : ℕ)) by
        rw [Fin.val_succ, pow_succ]; ring, ← Finset.mul_sum]
    have h := finite_power_sum_bound (f := fun i => f i.succ) fun _ => hf _
    have h0 := hf 0
    have := Nat.mul_le_mul_left b (Nat.succ_le_of_lt h)
    rw [pow_succ, mul_comm (b ^ n)]
    simp only [Fin.val_zero, pow_zero, mul_one]
    nlinarith

variable {E σ : Type} [Field E] [Fintype σ] {s : ℕ}

def encoded_exponent_digit (b : ℕ) (e : σ ≃ Fin s) (α : σ →₀ ℕ) (k : ℕ) : ℕ := ∑ j, α j * b ^ (e j : ℕ) + k * b ^ s

def exists_pos_of_local_eval_bounds (b : ℕ) (e : σ ≃ Fin s) : Polynomial (MvPolynomial σ E) →+* Polynomial E :=
  Polynomial.eval₂RingHom (eval₂Hom Polynomial.C fun j => Polynomial.X ^ b ^ (e j : ℕ)) (Polynomial.X ^ b ^ s)

theorem encode_eq_sum_last_cases (b : ℕ) (e : σ ≃ Fin s) (α : σ →₀ ℕ) (k : ℕ) :
    encoded_exponent_digit b e α k = ∑ i : Fin (s + 1), Fin.lastCases k (fun i => α (e.symm i)) i * b ^ (i : ℕ) := by
  rw [Fin.sum_univ_castSucc, encoded_exponent_digit, Fin.lastCases_last, Fin.val_last]
  simp only [Fin.lastCases_castSucc, Fin.val_castSucc]
  congr 1
  rw [← e.sum_comp]
  simp

theorem encoded_digit_injective {b : ℕ} (e : σ ≃ Fin s) {α β : σ →₀ ℕ} {k l : ℕ} (hα : ∀ j, α j < b) (hβ : ∀ j, β j < b)
    (hk : k < b) (hl : l < b) (h : encoded_exponent_digit b e α k = encoded_exponent_digit b e β l) : α = β ∧ k = l := by
  rw [encode_eq_sum_last_cases, encode_eq_sum_last_cases] at h
  have hd := eq_of_coordinate_data (b := b) (f := fun i : Fin (s + 1) => Fin.lastCases k (fun i => α (e.symm i)) i)
    (g := fun i : Fin (s + 1) => Fin.lastCases l (fun i => β (e.symm i)) i)
    (fun i => by refine Fin.lastCases ?_ (fun i => ?_) i <;> simp [hk, hα])
    (fun i => by refine Fin.lastCases ?_ (fun i => ?_) i <;> simp [hl, hβ]) h
  refine ⟨Finsupp.ext fun j => ?_, by simpa using congrFun hd (Fin.last s)⟩
  simpa using congrFun hd (e j).castSucc

theorem encoded_digit_lt {b : ℕ} (e : σ ≃ Fin s) {α : σ →₀ ℕ} (k : ℕ) (hα : ∀ j, α j < b) :
    encoded_exponent_digit b e α k < (k + 1) * b ^ s := by
  have h : ∑ j, α j * b ^ (e j : ℕ) < b ^ s := by
    rw [← e.symm.sum_comp]
    simpa using finite_power_sum_bound (f := fun i => α (e.symm i)) fun i => hα _
  rw [encoded_exponent_digit, add_mul, one_mul]
  omega

theorem encoded_polynomial_eq_sum (b : ℕ) (e : σ ≃ Fin s) (F : Polynomial (MvPolynomial σ E)) :
    exists_pos_of_local_eval_bounds b e F = ∑ k ∈ F.support, ∑ α ∈ (F.coeff k).support,
      Polynomial.C ((F.coeff k).coeff α) * Polynomial.X ^ encoded_exponent_digit b e α k := by
  rw [exists_pos_of_local_eval_bounds, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [coe_eval₂Hom, eval₂_eq', Finset.sum_mul]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [mul_assoc, encoded_exponent_digit, pow_add]
  congr 1
  simp only [← pow_mul, Finset.prod_pow_eq_pow_sum]
  congr 2
  · exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  · exact mul_comm _ _

theorem encoded_exponent_coeff_eq_sum (b : ℕ) (e : σ ≃ Fin s) (F : Polynomial (MvPolynomial σ E)) (n : ℕ) :
    (exists_pos_of_local_eval_bounds b e F).coeff n = ∑ k ∈ F.support, ∑ α ∈ (F.coeff k).support,
      if n = encoded_exponent_digit b e α k then (F.coeff k).coeff α else 0 := by
  simp only [encoded_polynomial_eq_sum, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]

def nat_degree_and_coeff_exponents_lt (b : ℕ) (F : Polynomial (MvPolynomial σ E)) : Prop :=
  F.natDegree < b ∧ ∀ k, ∀ α ∈ (F.coeff k).support, ∀ j, α j < b

theorem coeff_encoded_exponent_1 {b : ℕ} (e : σ ≃ Fin s) {F : Polynomial (MvPolynomial σ E)} (hF : nat_degree_and_coeff_exponents_lt b F)
    {k : ℕ} {α : σ →₀ ℕ} (h : (F.coeff k).coeff α ≠ 0) :
    (exists_pos_of_local_eval_bounds b e F).coeff (encoded_exponent_digit b e α k) = (F.coeff k).coeff α := by
  classical
  have hk : k ∈ F.support := Polynomial.mem_support_iff.2 fun h' => h (by simp [h'])
  have hα : α ∈ (F.coeff k).support := mem_support_iff.2 h
  have hlt : ∀ k' ∈ F.support, k' < b := fun k' hk' => (Polynomial.le_natDegree_of_mem_supp k' hk').trans_lt hF.1
  rw [encoded_exponent_coeff_eq_sum, Finset.sum_eq_single_of_mem k hk, Finset.sum_eq_single_of_mem α hα, ite_eq_left rfl]
  · intro β hβ eva_108
    exact ite_eq_right fun h' => eva_108 (encoded_digit_injective e (hF.2 k α hα) (hF.2 k β hβ) (hlt k hk) (hlt k hk) h').1.symm
  · intro k' hk' eva_108
    refine Finset.sum_eq_zero fun β hβ => ite_eq_right fun h' => eva_108 ?_
    exact (encoded_digit_injective e (hF.2 k α hα) (hF.2 k' β hβ) (hlt k hk) (hlt k' hk') h').2.symm

omit [Fintype σ] in
theorem encoded_coeff_zero_or_coeff {b : ℕ} (e : σ ≃ Fin s) {F : Polynomial (MvPolynomial σ E)} (hF : nat_degree_and_coeff_exponents_lt b F)
    (n : ℕ) :
    (exists_pos_of_local_eval_bounds b e F).coeff n = 0 ∨ ∃ k α, (exists_pos_of_local_eval_bounds b e F).coeff n = (F.coeff k).coeff α := by
  classical
  let : Fintype σ := Fintype.ofEquiv _ e.symm
  by_cases h : ∃ k ∈ F.support, ∃ α ∈ (F.coeff k).support, n = encoded_exponent_digit b e α k
  · obtain ⟨k, -, α, hα, rfl⟩ := h
    exact Or.inr ⟨k, α, coeff_encoded_exponent_1 e hF (mem_support_iff.1 hα)⟩
  · push Not at h
    refine Or.inl ?_
    rw [encoded_exponent_coeff_eq_sum]
    exact Finset.sum_eq_zero fun k hk => Finset.sum_eq_zero fun α hα => ite_eq_right (h k hk α hα)

omit [Fintype σ] in
theorem monic_and_nat_degree_substitution {b : ℕ} (e : σ ≃ Fin s) {F : Polynomial (MvPolynomial σ E)} (hF : F.Monic)
    (hb : nat_degree_and_coeff_exponents_lt b F) : (exists_pos_of_local_eval_bounds b e F).Monic ∧ (exists_pos_of_local_eval_bounds b e F).natDegree = F.natDegree * b ^ s := by
  classical
  let : Fintype σ := Fintype.ofEquiv _ e.symm
  have h0 : encoded_exponent_digit b e 0 F.natDegree = F.natDegree * b ^ s := by simp [encoded_exponent_digit]
  have h1 : (F.coeff F.natDegree).coeff 0 ≠ 0 := by simp [hF.coeff_natDegree]
  have htop : (exists_pos_of_local_eval_bounds b e F).coeff (F.natDegree * b ^ s) = 1 := by
    rw [← h0, coeff_encoded_exponent_1 e hb h1, hF.coeff_natDegree, AddMonoidAlgebra.coeff_one_zero]
  have hle : ∀ k ∈ F.support, ∀ α ∈ (F.coeff k).support, encoded_exponent_digit b e α k ≤ F.natDegree * b ^ s := by
    intro k hk α hα
    rcases (Polynomial.le_natDegree_of_mem_supp k hk).lt_or_eq with entry_bound_and_exists_pullback | rfl
    · exact (encoded_digit_lt e k (hb.2 k α hα)).le.trans (Nat.mul_le_mul_right _ entry_bound_and_exists_pullback)
    · rw [hF.coeff_natDegree, ← C_1, support_C, ite_eq_right one_ne_zero, Finset.mem_singleton] at hα
      rw [hα, h0]
  have exists_weighted_homogeneous_monic_relation : (exists_pos_of_local_eval_bounds b e F).natDegree = F.natDegree * b ^ s := by
    refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero ?_ (by rw [htop]; exact one_ne_zero)
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun n hn => ?_
    rw [encoded_exponent_coeff_eq_sum]
    exact Finset.sum_eq_zero fun k hk => Finset.sum_eq_zero fun α hα =>
      ite_eq_right (by have := hle k hk α hα; omega)
  exact ⟨by rw [Polynomial.Monic, Polynomial.leadingCoeff, exists_weighted_homogeneous_monic_relation, htop], exists_weighted_homogeneous_monic_relation⟩

omit [Fintype σ] in
theorem total_degree_option_equiv_symm_le {F : Polynomial (MvPolynomial σ E)} {D : ℕ}
    (h : ∀ k ∈ F.support, k + (F.coeff k).totalDegree ≤ D) :
    ((optionEquivLeft E σ).symm F).totalDegree ≤ D := by
  conv_lhs => rw [F.as_sum_support_C_mul_X_pow]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun k hk => ?_)
  rw [map_mul, map_pow]
  refine (totalDegree_mul _ _).trans ?_
  have e1 : (optionEquivLeft E σ).symm (Polynomial.C (F.coeff k)) = rename some (F.coeff k) := by
    simp [optionEquivLeft]
  rw [e1, optionEquivLeft_symm_X, totalDegree_X_pow]
  have := totalDegree_rename_le some (F.coeff k)
  have := h k hk
  omega

theorem alg_111 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : Alg_102 g y x) : Alg_102 g' y x := by
  obtain ⟨H, h0, hb, hH⟩ := hx
  exact ⟨H, h0, local_field_condition.effective_form_bound_mono h hb, hH⟩

theorem zero_alg_of_size {τ K : Type} [CommRing K] (y : τ → K) {g : ℕ} (hg : 1 ≤ g) : Alg_102 g y 0 :=
  ⟨X none, X_ne_zero _, local_field_condition.effective_form_bound_mono hg (local_field_condition.degree_coeff_bound_variable _), by simp⟩

theorem bounded_elementary_symmetric (N j : ℕ) : Bounded_1 (N + 2 ^ N) (esymm (Fin N) ℤ j) := by
  have h := number_field_absolute_value_comparison_1.bounded_sum_of_card_le_pow_two (g := N) (Finset.powersetCard j (Finset.univ : Finset (Fin N)))
    (fun t => ∏ i ∈ t, (X i : MvPolynomial (Fin N) ℤ)) fun t _ =>
      local_field_condition.effective_form_bound_mono (by simpa using t.card_le_univ)
        (local_field_condition.bounded_finset_prod t (fun i => (X i : MvPolynomial (Fin N) ℤ)) fun i _ => local_field_condition.degree_coeff_bound_variable i)
  rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin] at h
  exact local_field_condition.effective_form_bound_mono (by have := Nat.choose_le_two_pow N j; omega) h

theorem monic_factor_degree_bound_1 {G : ℕ → ℕ} (hG : Pol_100.EquivariantRadialContraction G) (hG' : Num_100 G) (B : FinitelyIndexedField) {E σ : Type} [Field E] [IsAlgClosed E]
    [Algebra E B.K] [Fintype σ] {m : ℕ} {P Q : Polynomial (MvPolynomial σ E)} (hP : P.Monic) (hQ : Q.Monic)
    (hPQ : P ∣ Q) (hτ : Fintype.card B.τ ≤ m) (hσ : Fintype.card σ ≤ m) (h_loc_7783 : Q.natDegree ≤ m)
    (one_sub_commutes_ad : ∀ k, (Q.coeff k).totalDegree ≤ m)
    (hQs : ∀ k α, Alg_102 m B.y (algebraMap E B.K ((Q.coeff k).coeff α))) :
    P.natDegree ≤ m ∧ (∀ k, (P.coeff k).totalDegree ≤ 2 * m) ∧
      ∀ k α, Alg_102 (growth_index_bound G m) B.y (algebraMap E B.K ((P.coeff k).coeff α)) := by
  classical
  have h_ne_zero_368 : Q ≠ 0 := hQ.ne_zero
  have h_loc_13041 : P.natDegree ≤ m := (Polynomial.natDegree_le_of_dvd hPQ h_ne_zero_368).trans h_loc_7783
  have hPc : ∀ k, (P.coeff k).totalDegree ≤ 2 * m := by
    have h_loc_18107 : ((optionEquivLeft E σ).symm Q).totalDegree ≤ 2 * m :=
      total_degree_option_equiv_symm_le fun k hk => by
        have := Polynomial.le_natDegree_of_mem_supp k hk
        have := one_sub_commutes_ad k
        omega
    have hle := totalDegree_le_of_dvd_of_isDomain (map_dvd (optionEquivLeft E σ).symm hPQ)
      ((map_ne_zero_iff _ (optionEquivLeft E σ).symm.injective).2 h_ne_zero_368)
    intro k
    have := totalDegree_coeff_optionEquivLeft_le E σ ((optionEquivLeft E σ).symm P) k
    rw [AlgEquiv.apply_symm_apply] at this
    omega
  refine ⟨h_loc_13041, hPc, fun k α => ?_⟩
  set m' := (2 * m + 1) ^ (m + 1) with hm'
  have h_le_2904 : 2 * m + 1 ≤ m' := Nat.le_self_pow (by omega) _
  have h_le_4639 : nat_degree_and_coeff_exponents_lt (2 * m + 1) P := ⟨by omega, fun k α hα j =>
    ((monomial_le_degreeOf j hα).trans (degreeOf_le_totalDegree _ _)).trans_lt (by have := hPc k; omega)⟩
  have h_loc_24222 : nat_degree_and_coeff_exponents_lt (2 * m + 1) Q := ⟨by omega, fun k α hα j =>
    ((monomial_le_degreeOf j hα).trans (degreeOf_le_totalDegree _ _)).trans_lt (by have := one_sub_commutes_ad k; omega)⟩
  set e := Fintype.equivFin σ
  obtain ⟨h_loc_542, h_mem_1963⟩ := monic_and_nat_degree_substitution e hP h_le_4639
  obtain ⟨h_monic_31, h_loc_10099⟩ := monic_and_nat_degree_substitution e hQ h_loc_24222
  have ten_101 : ∀ d ≤ m, d * (2 * m + 1) ^ Fintype.card σ ≤ m' := fun d hd =>
    (Nat.mul_le_mul (hd.trans (by omega : m ≤ 2 * m + 1)) (Nat.pow_le_pow_right (by omega) hσ)).trans
      (le_of_eq (pow_succ' _ _).symm)
  have hPN : (exists_pos_of_local_eval_bounds (2 * m + 1) e P).natDegree ≤ m' := h_mem_1963 ▸ ten_101 _ h_loc_13041
  have h_loc_7919 : (exists_pos_of_local_eval_bounds (2 * m + 1) e Q).natDegree ≤ m' := h_loc_10099 ▸ ten_101 _ h_loc_7783
  have hfb : 1 ≤ growth_index_bound G m := Nat.succ_le_of_lt ((Nat.zero_le _).trans_lt (hG'.weight_lt_of_boundary_bound _))
  by_cases h0 : (P.coeff k).coeff α = 0
  · rw [h0, map_zero]
    exact zero_alg_of_size _ hfb
  have scaled_root_bound : ∀ ρ ∈ (exists_pos_of_local_eval_bounds (2 * m + 1) e P).roots,
      Alg_102 (G (2 * m' + 2)) B.y (algebraMap E B.K ρ) := by
    intro ρ hρ
    refine polynomial_root_size_bound hG.2.2.2.2.2.2.2.2.1 B (R := (exists_pos_of_local_eval_bounds (2 * m + 1) e Q).map (algebraMap E B.K))
      (h_monic_31.map _).ne_zero (Polynomial.natDegree_map_le.trans h_loc_7919) (fun i => ?_) ?_
    · rw [Polynomial.coeff_map]
      rcases encoded_coeff_zero_or_coeff e h_loc_24222 i with h | ⟨k', α', h⟩
      · rw [h, map_zero]
        exact zero_alg_of_size _ (by omega)
      · rw [h]
        exact alg_111 (by omega) (hQs k' α')
    · have := ((Polynomial.mem_roots'.1 hρ).2.dvd (map_dvd (exists_pos_of_local_eval_bounds (2 * m + 1) e) hPQ)).eq_zero
      rw [Polynomial.eval_map, Polynomial.eval₂_at_apply, this, map_zero]
  have hn : encoded_exponent_digit (2 * m + 1) e α k ≤ (exists_pos_of_local_eval_bounds (2 * m + 1) e P).natDegree :=
    Polynomial.le_natDegree_of_ne_zero (by rw [coeff_encoded_exponent_1 e h_le_4639 h0]; exact h0)
  rw [← coeff_encoded_exponent_1 e h_le_4639 h0,
    Polynomial.coeff_eq_esymm_roots_of_card IsAlgClosed.card_roots_eq_natDegree hn, h_loc_542.leadingCoeff, one_mul]
  set j := (exists_pos_of_local_eval_bounds (2 * m + 1) e P).natDegree - encoded_exponent_digit (2 * m + 1) e α k
  set l := (exists_pos_of_local_eval_bounds (2 * m + 1) e P).roots.toList with hl
  have hlen : l.length ≤ m' := by rw [hl, Multiset.length_toList, IsAlgClosed.card_roots_eq_natDegree]; exact hPN
  let f : Fin l.length → B.K := fun i => algebraMap E B.K (l.get i)
  have hf : ∀ i, Alg_102 (G (2 * m' + 2) + m') B.y (f i) := fun i =>
    alg_111 (by omega) (scaled_root_bound _ (Multiset.mem_toList.1 (List.get_mem l i)))
  have hx : aeval f (C ((-1) ^ j) * esymm (Fin l.length) ℤ j) =
      algebraMap E B.K ((-1) ^ j * (exists_pos_of_local_eval_bounds (2 * m + 1) e P).roots.esymm j) := by
    have hfl : f = algebraMap E B.K ∘ l.get := rfl
    simp only [map_mul, map_pow, map_neg, map_one]
    congr 1
    rw [hfl, MvPolynomial.aeval_algebraMap_apply, aeval_esymm_eq_multiset_esymm, Fin.univ_val_map,
      List.ofFn_get, hl, Multiset.coe_toList]
  have h2 : 2 ^ l.length ≤ G (2 * m' + 2) :=
    ((Nat.pow_le_pow_right (by norm_num) (by omega : l.length ≤ 2 * m' + 2 + 2)).trans
      (Nat.pow_le_pow_left (by omega) _)).trans (hG'.2 _)
  refine (hG.2.1 B _ (Fin l.length)).1 f _ hf ⟨C ((-1) ^ j) * esymm (Fin l.length) ℤ j, 1, ?_, ?_, by simp, ?_⟩
  · have hr : G (2 * m' + 2) = G (2 * (2 * m + 1) ^ (m + 1) + 2) := rfl
    exact local_field_condition.effective_form_bound_mono (by omega)
      (number_field_absolute_value_comparison_1.mv_polynomial_mul_bounded_add (local_field_condition.bounded_int_const (g := 0) _ (by simp)) (bounded_elementary_symmetric l.length j))
  · simpa using local_field_condition.bounded_int_const (σ := Fin l.length) (g := G (2 * m' + 2) + m') 1
      (by simpa using Nat.one_le_two_pow)
  · rw [map_one, one_mul, hx]

end finite_place_bound_2
end Corollaries_1.LogCotangent_1
