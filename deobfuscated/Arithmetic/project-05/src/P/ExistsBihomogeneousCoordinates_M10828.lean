module

public import P.EtaleCoordinateChart_M09024

@[expose] public section

noncomputable section

namespace w_arith.V.SchemeSetting_1.ExtendedValuation_1

open MvPolynomial Encodable w_arith.V.EffectiveForm_1

section Values

variable {R : Type} [CommRing R]

lemma val_nil (x : ℕ → R) : Sea_100.val x [] = 0 := by simp [Sea_100.val]

lemma val_cons_1 (x : ℕ → R) (m : Bool × List ℕ) (p : Sea_100) :
    Sea_100.val x (m :: p) = (if m.1 then -1 else 1) * (m.2.map x).prod + Sea_100.val x p := by
  simp [Sea_100.val]

lemma val_184 (x : ℕ → R) (p q : Sea_100) :
    Sea_100.val x (p ++ q) = Sea_100.val x p + Sea_100.val x q := by
  simp [Sea_100.val]

lemma map_search_value {S F : Type} [CommRing S] [FunLike F R S] [RingHomClass F R S] (f : F)
    (x : ℕ → R) (p : Sea_100) : f (Sea_100.val x p) = Sea_100.val (fun i => f (x i)) p := by
  induction p with
  | nil => simp [val_nil]
  | cons m p ih =>
    rw [val_cons_1, val_cons_1, map_add, map_mul, ih, map_list_prod, List.map_map]
    split_ifs <;> simp [Function.comp_def]

lemma val_congr_of_eq_on_support {x x' : ℕ → R} {p : Sea_100} (h : ∀ m ∈ p, ∀ i ∈ m.2, x i = x' i) :
    Sea_100.val x p = Sea_100.val x' p := by
  induction p with
  | nil => rfl
  | cons m p ih =>
    rw [val_cons_1, val_cons_1, List.map_congr_left (h m List.mem_cons_self),
      ih fun m' hm' => h m' (List.mem_cons_of_mem _ hm')]

lemma val_174 (x : ℕ → R) (p : Sea_100) :
    Sea_100.val x p = aeval x (Sea_100.val (X : ℕ → MvPolynomial ℕ ℤ) p) := by
  rw [map_search_value]
  simp

lemma exists_bihomogeneous_coordinates (hL : bombieri_lang_height_bound_2) (p q : Sea_100) :
    Sea_100.val (X : ℕ → MvPolynomial ℕ ℤ) (p.fg_adjoin_and_is_transcendence_basis q) = Sea_100.val X p - Sea_100.val X q ∧
    Sea_100.val (X : ℕ → MvPolynomial ℕ ℤ) (p.mul q) = Sea_100.val X p * Sea_100.val X q ∧
    (∀ l, Sea_100.val (X : ℕ → MvPolynomial ℕ ℤ) (p.derivation_complexity_bound l) = pderiv l (Sea_100.val X p)) ∧
    (p.search_accepts = true ↔ Sea_100.val (X : ℕ → MvPolynomial ℕ ℤ) p = 0) :=
  ⟨(hL p q).2.1, (hL p q).2.2.1, (hL p q).2.2.2.1, (hL p q).2.2.2.2.1⟩

lemma val_sub_1 (hL : bombieri_lang_height_bound_2) (x : ℕ → R) (p q : Sea_100) :
    Sea_100.val x (p.fg_adjoin_and_is_transcendence_basis q) = Sea_100.val x p - Sea_100.val x q := by
  rw [val_174, (exists_bihomogeneous_coordinates hL p q).1, map_sub, ← val_174, ← val_174]

lemma residue_congr_mul (hL : bombieri_lang_height_bound_2) (x : ℕ → R) (p q : Sea_100) :
    Sea_100.val x (p.mul q) = Sea_100.val x p * Sea_100.val x q := by
  rw [val_174, (exists_bihomogeneous_coordinates hL p q).2.1, map_mul, ← val_174, ← val_174]

lemma derivation_val_eq_aeval_pderiv (hL : bombieri_lang_height_bound_2) (x : ℕ → R) (p : Sea_100) (l : ℕ) :
    Sea_100.val x (p.derivation_complexity_bound l) = aeval x (pderiv l (Sea_100.val (X : ℕ → MvPolynomial ℕ ℤ) p)) := by
  rw [val_174, (exists_bihomogeneous_coordinates hL p p).2.2.1]

lemma val_eq_zero_of_accepts (hL : bombieri_lang_height_bound_2) (x : ℕ → R) {p : Sea_100}
    (h : p.search_accepts = true) : Sea_100.val x p = 0 := by
  rw [val_174, (exists_bihomogeneous_coordinates hL p p).2.2.2.1 h, map_zero]

lemma val_vars_ne_zero_of_rejected (hL : bombieri_lang_height_bound_2) {p : Sea_100} (h : p.search_accepts = false) :
    Sea_100.val (X : ℕ → MvPolynomial ℕ ℤ) p ≠ 0 := fun h0 => by
  rw [← (exists_bihomogeneous_coordinates hL p p).2.2.2] at h0
  simp [h0] at h

lemma val_dot_eq_sum (hL : bombieri_lang_height_bound_2) (x : ℕ → R) : ∀ p q : List Sea_100,
    Sea_100.val x (Sea_100.dot_singleton_coordinate p q) =
      ∑ l ∈ Finset.range p.length, Sea_100.val x (p.getD l []) * Sea_100.val x (q.getD l [])
  | [], q => by simp [Sea_100.dot_singleton_coordinate, val_nil]
  | a :: p, [] => by simp [Sea_100.dot_singleton_coordinate, val_nil]
  | a :: p, b :: q => by
    rw [show Sea_100.dot_singleton_coordinate (a :: p) (b :: q) = a.mul b ++ Sea_100.dot_singleton_coordinate p q by simp [Sea_100.dot_singleton_coordinate],
      val_184, residue_congr_mul hL, val_dot_eq_sum hL x p q, List.length_cons, Finset.sum_range_succ']
    simp [add_comm]

lemma get_default_mem_or_eq_default {α : Type} (l : List α) (d : α) (k : ℕ) : l.getD k d ∈ l ∨ l.getD k d = d := by
  rcases lt_or_ge k l.length with h | h
  · exact Or.inl (List.getD_eq_getElem _ _ h ▸ List.getElem_mem h)
  · exact Or.inr (List.getD_eq_default _ _ h)

lemma val_dot_eq_zero_of_right (hL : bombieri_lang_height_bound_2) (x : ℕ → R) (p q : List Sea_100)
    (hq : ∀ b ∈ q, Sea_100.val x b = 0) : Sea_100.val x (Sea_100.dot_singleton_coordinate p q) = 0 := by
  rw [val_dot_eq_sum hL]
  refine Finset.sum_eq_zero fun l _ => ?_
  rcases get_default_mem_or_eq_default q [] l with h | h
  · rw [hq _ h, mul_zero]
  · rw [h, val_nil, mul_zero]

lemma val_fold_mul (hL : bombieri_lang_height_bound_2) (x : ℕ → R) (l : List height_data) :
    Sea_100.val x (l.foldr (fun P q => P.1.mul q) [(false, [])]) =
      (l.map fun P => Sea_100.val x P.1).prod := by
  induction l with
  | nil => simp [Sea_100.val]
  | cons P l ih => rw [List.foldr_cons, residue_congr_mul hL, ih, List.map_cons, List.prod_cons]

end Values

open Classical in
def indexed_exponent_polynomial {ι : Type} (e : ι → ℕ) (i : ℕ) : MvPolynomial ι ℤ :=
  if h : ∃ t, e t = i then X h.choose else 0

lemma rename_val_eq_val {ι : Type} (e : ι → ℕ) (p : Sea_100)
    (hp : ∀ m ∈ p, ∀ i ∈ m.2, ∃ t, e t = i) :
    rename e (Sea_100.val (indexed_exponent_polynomial e) p) = Sea_100.val X p := by
  rw [map_search_value]
  exact val_congr_of_eq_on_support fun m hm i hi => by
    rw [indexed_exponent_polynomial, dite_eq_left_of_eq_true (eq_true (hp m hm i hi)), rename_X,
      (hp m hm i hi).choose_spec]

lemma aeval_search_polynomial {ι R : Type} [CommRing R] (e : ι → ℕ) (p : Sea_100)
    (hp : ∀ m ∈ p, ∀ i ∈ m.2, ∃ t, e t = i) (z : ℕ → R) :
    aeval (fun t => z (e t)) (Sea_100.val (indexed_exponent_polynomial e) p) = Sea_100.val z p := by
  rw [show (fun t => z (e t)) = z ∘ e from rfl, ← aeval_rename, rename_val_eq_val e p hp,
    ← val_174]

section CommonModulusApproximation_1

variable {σ : Type}

def integer_polynomial_complexity (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

lemma complexity_eq_sum_of_support_subset {P : MvPolynomial σ ℤ} {s : Finset (σ →₀ ℕ)} (h : P.support ⊆ s) :
    integer_polynomial_complexity P = ∑ a ∈ s, (P.coeff a).natAbs :=
  Finset.sum_subset h fun a _ ha => by
    rw [MvPolynomial.mem_support_iff, not_not] at ha
    simp [ha]

lemma integer_polynomial_complexity_add_le (P Q : MvPolynomial σ ℤ) :
    integer_polynomial_complexity (P + Q) ≤ integer_polynomial_complexity P + integer_polynomial_complexity Q := by
  classical
  rw [complexity_eq_sum_of_support_subset (s := P.support ∪ Q.support) support_add,
    complexity_eq_sum_of_support_subset (s := P.support ∪ Q.support) Finset.subset_union_left,
    complexity_eq_sum_of_support_subset (s := P.support ∪ Q.support) Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by simpa using Int.natAbs_add_le (P.coeff a) (Q.coeff a)

lemma integer_polynomial_complexity_neg (P : MvPolynomial σ ℤ) : integer_polynomial_complexity (-P) = integer_polynomial_complexity P := by
  simp [integer_polynomial_complexity, support_neg]

lemma integer_polynomial_complexity_monomial (d : σ →₀ ℕ) (c : ℤ) : integer_polynomial_complexity (monomial d c) = c.natAbs := by
  classical
  by_cases hc : c = 0
  · simp [integer_polynomial_complexity, hc]
  · simp [integer_polynomial_complexity, support_monomial, hc]

lemma integer_polynomial_complexity_sum_le {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    integer_polynomial_complexity (∑ i ∈ s, f i) ≤ ∑ i ∈ s, integer_polynomial_complexity (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [integer_polynomial_complexity]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (integer_polynomial_complexity_add_le _ _).trans (by omega)

lemma integer_polynomial_complexity_mul_le (P Q : MvPolynomial σ ℤ) :
    integer_polynomial_complexity (P * Q) ≤ integer_polynomial_complexity P * integer_polynomial_complexity Q := by
  have h : P * Q = ∑ a ∈ P.support, ∑ b ∈ Q.support, monomial (a + b) (P.coeff a * Q.coeff b) := by
    conv_lhs => rw [P.as_sum, Q.as_sum]
    rw [Finset.sum_mul_sum]
    simp
  rw [h]
  refine (integer_polynomial_complexity_sum_le _ _).trans ?_
  calc ∑ a ∈ P.support, integer_polynomial_complexity (∑ b ∈ Q.support, monomial (a + b) (P.coeff a * Q.coeff b))
      ≤ ∑ a ∈ P.support, ∑ b ∈ Q.support, (P.coeff a).natAbs * (Q.coeff b).natAbs :=
        Finset.sum_le_sum fun a _ => (integer_polynomial_complexity_sum_le _ _).trans
          (by simp [integer_polynomial_complexity_monomial, Int.natAbs_mul])
    _ = integer_polynomial_complexity P * integer_polynomial_complexity Q := by rw [integer_polynomial_complexity, integer_polynomial_complexity, Finset.sum_mul_sum]

lemma integer_polynomial_complexity_one : integer_polynomial_complexity (1 : MvPolynomial σ ℤ) = 1 := by
  rw [← C_1, ← monomial_zero', integer_polynomial_complexity_monomial]
  rfl

lemma complexity_prod_le {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    integer_polynomial_complexity (∏ i ∈ s, f i) ≤ ∏ i ∈ s, integer_polynomial_complexity (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [integer_polynomial_complexity_one]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (integer_polynomial_complexity_mul_le _ _).trans (Nat.mul_le_mul_left _ ih)

lemma factorial_growth_bound_1 {s : ℕ} (M : Matrix (Fin s) (Fin s) (MvPolynomial σ ℤ)) {D B : ℕ}
    (hD : ∀ i j, (M i j).totalDegree ≤ D) (hB : ∀ i j, integer_polynomial_complexity (M i j) ≤ B) :
    M.det.totalDegree ≤ s * D ∧ integer_polynomial_complexity M.det ≤ s.factorial * B ^ s := by
  have h_loc_25190 : ∀ (σ' : Equiv.Perm (Fin s)) (Q : MvPolynomial σ ℤ),
      (Equiv.Perm.sign σ' • Q).totalDegree = Q.totalDegree ∧
        integer_polynomial_complexity (Equiv.Perm.sign σ' • Q) = integer_polynomial_complexity Q := by
    intro σ' Q
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ') with h | h <;>
      simp [h, Units.smul_def, totalDegree_neg, integer_polynomial_complexity_neg]
  rw [Matrix.det_apply]
  constructor
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun σ' _ => ?_)
    rw [(h_loc_25190 σ' _).1]
    refine (totalDegree_finsetProd _ _).trans ?_
    calc ∑ i, (M (σ' i) i).totalDegree ≤ ∑ _i : Fin s, D := Finset.sum_le_sum fun i _ => hD _ _
      _ = s * D := by simp
  · refine (integer_polynomial_complexity_sum_le _ _).trans ?_
    calc ∑ σ' : Equiv.Perm (Fin s), integer_polynomial_complexity (Equiv.Perm.sign σ' • ∏ i, M (σ' i) i)
        ≤ ∑ h_arg_9762 : Equiv.Perm (Fin s), B ^ s := Finset.sum_le_sum fun σ' _ => by
          rw [(h_loc_25190 σ' _).2]
          refine (complexity_prod_le _ _).trans ?_
          simpa using Finset.prod_le_pow_card Finset.univ _ B fun i _ => hB (σ' i) i
      _ = s.factorial * B ^ s := by simp [Fintype.card_perm]

lemma effective_form_bound_mono {g g' : ℕ} (h : g ≤ g') {P : MvPolynomial σ ℤ} (hP : Bounded_1 g P) :
    Bounded_1 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

lemma degree_and_complexity_prod_vars (e : σ → ℕ) (L : List ℕ) :
    ((L.map (indexed_exponent_polynomial e)).prod).totalDegree ≤ L.length ∧
      integer_polynomial_complexity (L.map (indexed_exponent_polynomial e)).prod ≤ 1 := by
  induction L with
  | nil => simp [integer_polynomial_complexity_one]
  | cons i L ih =>
    rw [List.map_cons, List.prod_cons]
    have hi : (indexed_exponent_polynomial e i).totalDegree ≤ 1 ∧ integer_polynomial_complexity (indexed_exponent_polynomial e i) ≤ 1 := by
      unfold indexed_exponent_polynomial
      split_ifs
      · exact ⟨(totalDegree_X _).le, by rw [X, integer_polynomial_complexity_monomial]; rfl⟩
      · simp [integer_polynomial_complexity]
    refine ⟨(totalDegree_mul _ _).trans ?_, (integer_polynomial_complexity_mul_le _ _).trans ?_⟩
    · simp only [List.length_cons]; omega
    · simpa using Nat.mul_le_mul hi.2 ih.2

lemma degree_and_complexity_le_of_length (e : σ → ℕ) (E : ℕ) : ∀ p : Sea_100, (∀ m ∈ p, m.2.length ≤ E) →
    (Sea_100.val (indexed_exponent_polynomial e) p).totalDegree ≤ E ∧ integer_polynomial_complexity (Sea_100.val (indexed_exponent_polynomial e) p) ≤ p.length
  | [], _ => by simp [val_nil, integer_polynomial_complexity]
  | m :: p, h => by
    obtain ⟨h1, h2⟩ := degree_and_complexity_prod_vars e m.2
    obtain ⟨h3, h4⟩ := degree_and_complexity_le_of_length e E p fun m' hm' => h m' (List.mem_cons_of_mem _ hm')
    have hm := h m List.mem_cons_self
    have hs : ((if m.1 then -1 else 1) * (m.2.map (indexed_exponent_polynomial e)).prod).totalDegree ≤ E ∧
        integer_polynomial_complexity ((if m.1 then -1 else 1) * (m.2.map (indexed_exponent_polynomial e)).prod) ≤ 1 := by
      split_ifs
      · rw [neg_one_mul, totalDegree_neg, integer_polynomial_complexity_neg]; exact ⟨h1.trans hm, h2⟩
      · rw [one_mul]; exact ⟨h1.trans hm, h2⟩
    rw [val_cons_1]
    refine ⟨(totalDegree_add _ _).trans (max_le hs.1 h3), (integer_polynomial_complexity_add_le _ _).trans ?_⟩
    simp only [List.length_cons]; omega

end CommonModulusApproximation_1

lemma encode_le_encode_list_of_mem {α : Type} [Encodable α] {a : α} : ∀ {l : List α}, a ∈ l →
    encode a ≤ encode l
  | b :: l, h => by
    rw [encode_list_cons]
    rcases List.mem_cons.1 h with rfl | h
    · exact (Nat.left_le_pair _ _).trans (Nat.le_succ _)
    · exact (encode_le_encode_list_of_mem h).trans ((Nat.right_le_pair _ _).trans (Nat.le_succ _))

lemma encode_fst_le {α β : Type} [Encodable α] [Encodable β] (p : α × β) :
    encode p.1 ≤ encode p := by
  rw [show p = (p.1, p.2) from rfl, encode_prod_val]; exact Nat.left_le_pair _ _

lemma encode_snd_le {α β : Type} [Encodable α] [Encodable β] (p : α × β) :
    encode p.2 ≤ encode p := by
  rw [show p = (p.1, p.2) from rfl, encode_prod_val]; exact Nat.right_le_pair _ _

lemma search_value_complexity_le {σ : Type} (e : σ → ℕ) {p : Sea_100} {E : ℕ} (h : encode p ≤ E) :
    (Sea_100.val (indexed_exponent_polynomial e) p).totalDegree ≤ E ∧ integer_polynomial_complexity (Sea_100.val (indexed_exponent_polynomial e) p) ≤ E := by
  obtain ⟨h1, h2⟩ := degree_and_complexity_le_of_length e E p fun m hm =>
    (length_le_encode _).trans ((encode_snd_le m).trans ((encode_le_encode_list_of_mem hm).trans h))
  exact ⟨h1, h2.trans ((length_le_encode p).trans h)⟩

lemma bounded_val_of_encode_le {σ : Type} (e : σ → ℕ) {p : Sea_100} {E : ℕ} (h : encode p ≤ E) :
    Bounded_1 E (Sea_100.val (indexed_exponent_polynomial e) p) :=
  ⟨(search_value_complexity_le e h).1, (search_value_complexity_le e h).2.trans Nat.lt_two_pow_self.le⟩

def growth_function_bound (E : ℕ) : ℕ := ((E + 2) ^ (E + 2)) ^ 2

lemma le_growth_bound (E : ℕ) : E ≤ growth_function_bound E := by
  unfold growth_function_bound
  calc E ≤ E + 2 := by omega
    _ ≤ (E + 2) ^ (E + 2) := Nat.le_self_pow (by omega) _
    _ ≤ ((E + 2) ^ (E + 2)) ^ 2 := Nat.le_self_pow (by omega) _

lemma growth_bound_spec {E s : ℕ} (hs : s ≤ E) :
    s * E ≤ growth_function_bound E ∧ s.factorial * E ^ s ≤ 2 ^ growth_function_bound E := by
  have hA : E ≤ (E + 2) ^ (E + 2) :=
    (show E ≤ E + 2 by omega).trans (Nat.le_self_pow (by omega) _)
  have h1 : s.factorial ≤ (E + 2) ^ (E + 2) :=
    (Nat.factorial_le_pow s).trans ((Nat.pow_le_pow_left (by omega) s).trans
      (Nat.pow_le_pow_right (by omega) (by omega)))
  have h2 : E ^ s ≤ (E + 2) ^ (E + 2) :=
    (Nat.pow_le_pow_left (by omega) s).trans (Nat.pow_le_pow_right (by omega) (by omega))
  refine ⟨?_, ?_⟩
  · unfold growth_function_bound; rw [sq]; exact Nat.mul_le_mul (hs.trans hA) hA
  · refine le_trans ?_ Nat.lt_two_pow_self.le
    unfold growth_function_bound; rw [sq]; exact Nat.mul_le_mul h1 h2

lemma quotient_size_mono_1 {τ K : Type} [CommRing K] {g g' : ℕ} (h : g ≤ g') {w : τ → K} {x : K}
    (hx : Quo_100 g w x) : Quo_100 g' w x := by
  obtain ⟨p, q, hp, hq, h1, h2⟩ := hx
  exact ⟨p, q, effective_form_bound_mono h hp, effective_form_bound_mono h hq, h1, h2⟩

lemma search_test_iff {a : ℕ} {L : List ℕ} {p : Sea_100} :
    p.search_test a L = true ↔ ∀ m ∈ p, ∀ i ∈ m.2, i < a ∨ i ∈ L := by
  simp [Sea_100.search_test]

lemma indices_lt_of_search_test {a : ℕ} {p : Sea_100} (h : p.search_test a [] = true) :
    ∀ m ∈ p, ∀ i ∈ m.2, i < a := fun m hm i hi => by
  simpa using search_test_iff.1 h m hm i hi

lemma search_rejection_iff {a : ℕ} {p : Sea_100} :
    p.search_accepts_1 a = true ↔ p.search_test a [] = true ∧ p.search_accepts = false := by
  simp [Sea_100.search_accepts_1]

lemma specialization_bound_of_alg_size (hL : bombieri_lang_height_bound_2) {N : ℕ} {K : Type} [Field K] [CharZero K] {x : ℕ → K}
    (hx : AlgebraicIndependent ℚ fun i : Fin N => x i) {p : Sea_100}
    (hp : ∀ m ∈ p, ∀ i ∈ m.2, i < N) (hz : p.search_accepts = false) : Sea_100.val x p ≠ 0 := by
  have hr : ∀ m ∈ p, ∀ i ∈ m.2, ∃ t : Fin N, (t : ℕ) = i := fun m hm i hi =>
    ⟨⟨i, hp m hm i hi⟩, rfl⟩
  have hQ : Sea_100.val (indexed_exponent_polynomial (Fin.val : Fin N → ℕ)) p ≠ 0 := fun h =>
    val_vars_ne_zero_of_rejected hL hz (by rw [← rename_val_eq_val _ p hr, h, map_zero])
  rw [← aeval_search_polynomial _ p hr x]
  intro h0
  apply hQ
  have hm : MvPolynomial.map (algebraMap ℤ ℚ) (Sea_100.val (indexed_exponent_polynomial (Fin.val : Fin N → ℕ)) p) = 0 :=
    algebraicIndependent_iff.1 hx _ (by rw [aeval_map_algebraMap]; exact h0)
  exact map_injective _ (algebraMap ℤ ℚ).injective_int (by rw [hm, map_zero])

lemma aeval_aeval_mem_subring {K : Type} [Field K] [CharZero K] (S : IntermediateField ℚ K) {x : ℕ → K} {p : Sea_100}
    (h : ∀ m ∈ p, ∀ i ∈ m.2, x i ∈ S) : Sea_100.val x p ∈ S := by
  induction p with
  | nil => rw [val_nil]; exact zero_mem S
  | cons m p ih =>
    rw [val_cons_1]
    refine add_mem (mul_mem ?_ (list_prod_mem ?_))
      (ih fun m' hm' => h m' (List.mem_cons_of_mem _ hm'))
    · split_ifs
      · exact neg_mem (one_mem S)
      · exact one_mem S
    · intro z hz
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hz
      exact h m List.mem_cons_self i hi

lemma valuation_list_prod_le_one {K : Type} [Field K] (O : ValuationSubring K) (x : ℕ → K)
    (L : List ℕ) (h : ∀ i ∈ L, O.valuation (x i) ≤ 1) : O.valuation (L.map x).prod ≤ 1 := by
  induction L with
  | nil => simp
  | cons i L ih =>
    rw [List.map_cons, List.prod_cons, map_mul]
    exact mul_le_one' (h i List.mem_cons_self) (ih fun j hj => h j (List.mem_cons_of_mem _ hj))

lemma valuation_list_prod_lt_one {K : Type} [Field K] (O : ValuationSubring K) (x : ℕ → K)
    (L : List ℕ) (h : ∀ i ∈ L, O.valuation (x i) ≤ 1) (h' : ∃ i ∈ L, O.valuation (x i) < 1) :
    O.valuation (L.map x).prod < 1 := by
  induction L with
  | nil => obtain ⟨i, hi, _⟩ := h'; simp at hi
  | cons i L ih =>
    rw [List.map_cons, List.prod_cons, map_mul]
    have hL' : ∀ j ∈ L, O.valuation (x j) ≤ 1 := fun j hj => h j (List.mem_cons_of_mem _ hj)
    obtain ⟨j, hj, h_lt_447⟩ := h'
    rcases List.mem_cons.1 hj with rfl | hj
    · calc O.valuation (x j) * O.valuation (L.map x).prod ≤ O.valuation (x j) * 1 :=
            mul_le_mul_right (valuation_list_prod_le_one O x L hL') _
        _ < 1 := by rwa [mul_one]
    · calc O.valuation (x i) * O.valuation (L.map x).prod ≤ 1 * O.valuation (L.map x).prod :=
            mul_le_mul_left (h i List.mem_cons_self) _
        _ < 1 := by rw [one_mul]; exact ih hL' ⟨j, hj, h_lt_447⟩

lemma valuation_val_lt_one {K : Type} [Field K] (O : ValuationSubring K) (x : ℕ → K) :
    ∀ p : Sea_100, (∀ m ∈ p, (∀ i ∈ m.2, O.valuation (x i) ≤ 1) ∧ ∃ i ∈ m.2, O.valuation (x i) < 1) →
      O.valuation (Sea_100.val x p) < 1
  | [], _ => by simp [val_nil]
  | m :: p, h => by
    rw [val_cons_1]
    refine Valuation.map_add_lt _ ?_
      (valuation_val_lt_one O x p fun m' hm' => h m' (List.mem_cons_of_mem _ hm'))
    rw [map_mul]
    have h1 : O.valuation (if m.1 then (-1 : K) else 1) = 1 := by split_ifs <;> simp
    rw [h1, one_mul]
    exact valuation_list_prod_lt_one O x m.2 (h m List.mem_cons_self).1 (h m List.mem_cons_self).2

lemma valuation_inverse_lt_one_of_not_mem {K : Type} [Field K] (O : ValuationSubring K) {b c : K}
    (h : b * c = 1) (hb : b ∉ O) : O.valuation c < 1 := by
  have h1 : 1 < O.valuation b := lt_of_not_ge fun h' => hb ((O.valuation_le_one_iff b).1 h')
  by_contra h2'
  have h2 := not_lt.1 h2'
  have h3 : O.valuation b * O.valuation c = 1 := by rw [← map_mul, h, map_one]
  have h4 : O.valuation b ≤ O.valuation b * O.valuation c := le_mul_of_one_le_right' h2
  rw [h3] at h4
  exact absurd h1 (not_lt.2 h4)

lemma exists_section_forall {α : Type} (B : α → Prop) : ∀ L : List (List α),
    (∀ l ∈ L, ∃ t ∈ l, B t) → ∃ ch ∈ L.sections, ∀ t ∈ ch, B t
  | [], _ => ⟨[], by simp, by simp⟩
  | l :: L, h => by
    obtain ⟨t, ht, hB⟩ := h l List.mem_cons_self
    obtain ⟨ch, hch, hB'⟩ := exists_section_forall B L fun l' hl' => h l' (List.mem_cons_of_mem _ hl')
    refine ⟨t :: ch, List.mem_sections.2 (List.Forall₂.cons ht (List.mem_sections.1 hch)), ?_⟩
    intro u hu
    rcases List.mem_cons.1 hu with rfl | hu
    exacts [hB, hB' u hu]

lemma exists_mem_zip_of_mem_right {α β : Type} {l : List α} {l' : List β} (h : l.length = l'.length)
    {b : β} (hb : b ∈ l') : ∃ a, (a, b) ∈ l.zip l' := by
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hb
  exact ⟨l[k]'(h ▸ hk), List.mem_iff_getElem.2 ⟨k, by simp [h, hk], by simp⟩⟩

lemma get_elem_mem_zip_idx {α : Type} {l : List α} {k : ℕ} (hk : k < l.length) :
    (l[k], k) ∈ l.zipIdx :=
  List.mem_zipIdx_iff_getElem?.2 (by simp [hk])

lemma adjacent_coordinates_mul_eq_one {K : Type} [Field K] (C : height_space) {x' : ℕ → K}
    (nonvanishing_on_closed_ball_of_frequently : ∀ q ∈ C.height_search_procedures, Sea_100.val x' q = 0) {t : ℕ} (ht : t ∈ C.exists_finite_bihomogeneous_relations) :
    x' t * x' (t + 1) = 1 := by
  have hm : [(false, [t, t + 1]), (true, [])] ∈ C.height_search_procedures := by
    simp only [height_space.height_search_procedures, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (List.mem_map.2 ⟨t, ht, rfl⟩)))
  have h := nonvanishing_on_closed_ball_of_frequently _ hm
  simp [Sea_100.val] at h
  linear_combination h

end w_arith.V.SchemeSetting_1.ExtendedValuation_1
