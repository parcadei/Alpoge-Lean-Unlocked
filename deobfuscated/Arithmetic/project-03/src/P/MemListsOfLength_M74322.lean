module
public import P.FgAdjoinAndIsTranscendenceBasis_M03602

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

namespace PolynomialEvaluationMap

open MvPolynomial

def lists_of_length {β : Type} (L : List β) (k : ℕ) : List (List β) :=
  Nat.rec (motive := fun _ => List (List β)) [[]]
    (fun _ acc => L.flatMap fun a => acc.map (List.cons a)) k

theorem mem_lists_of_length {β : Type} (L : List β) :
    ∀ l : List β, (∀ x ∈ l, x ∈ L) → l ∈ lists_of_length L l.length
  | [], _ => by simp [lists_of_length]
  | a :: l, h => by
    change a :: l ∈ L.flatMap fun b => (lists_of_length L l.length).map (List.cons b)
    exact List.mem_flatMap.2 ⟨a, h a (by simp), List.mem_map.2
      ⟨l, mem_lists_of_length L l (fun x hx => h x (by simp [hx])), rfl⟩⟩

theorem primrec_list_family {β : Type} [Primcodable β] :
    Primrec₂ (lists_of_length : List β → ℕ → List (List β)) :=
  Primrec.nat_rec' (f := fun p : List β × ℕ => p.2) (g := fun _ => ([[]] : List (List β)))
    (h := fun p q => p.1.flatMap fun a => q.2.map (List.cons a)) Primrec.snd (Primrec.const _)
    (Primrec.list_flatMap (Primrec.fst.comp Primrec.fst)
      (Primrec.list_map (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
        (Primrec.list_cons.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂).to₂)

def integer_coefficient_list (s : ℕ) : List ℤ := (List.range (2 * s + 1)).map (Denumerable.ofNat ℤ)

theorem primrec_integer_coefficient_list : Primrec integer_coefficient_list :=
  Primrec.list_map (Primrec.list_range.comp
      (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id)))
    ((Primrec.ofNat ℤ).comp Primrec.snd).to₂

theorem encode_int_lt_of_abs_le {s : ℕ} {a : ℤ} (h : |a| ≤ s) : Encodable.encode a < 2 * s + 1 := by
  have he : ∀ b : ℤ, Encodable.encode b = Equiv.natSumNatEquivNat (Equiv.intEquivNatSumNat b) :=
    fun _ => rfl
  rw [he]
  rcases a with n | n
  · simp only [Equiv.intEquivNatSumNat, Equiv.coe_fn_mk, Equiv.natSumNatEquivNat_apply,
      Sum.elim_inl]
    have : (n : ℤ) ≤ s := by simpa using h
    omega
  · simp only [Equiv.intEquivNatSumNat, Equiv.coe_fn_mk, Equiv.natSumNatEquivNat_apply,
      Sum.elim_inr]
    have h2 : |Int.negSucc n| = (n : ℤ) + 1 := by
      rw [Int.negSucc_eq, abs_neg, abs_of_nonneg (by positivity)]
    have : (n : ℤ) + 1 ≤ s := h2 ▸ h
    omega

theorem mem_integer_coefficient_list {s : ℕ} {a : ℤ} (h : |a| ≤ s) : a ∈ integer_coefficient_list s :=
  List.mem_map.2
    ⟨Encodable.encode a, List.mem_range.2 (encode_int_lt_of_abs_le h), Denumerable.ofNat_encode a⟩

def bounded_index_lists (n s : ℕ) : List (List ℕ) := lists_of_length (List.range (s + 1)) n

def polynomial_term_list (n s : ℕ) : List (List ℕ × ℤ) :=
  (bounded_index_lists n s).flatMap fun e => (integer_coefficient_list s).map fun a => (e, a)

def enumerate_polynomial_parts (n s : ℕ) : List polynomial_part :=
  (List.range ((bounded_index_lists n s).length + 1)).flatMap (lists_of_length (polynomial_term_list n s))

def indexed_polynomial_parts (s : ℕ) : List (ℕ × List polynomial_part) :=
  (List.range (s + 1)).flatMap fun n =>
    ((List.range (s + 1)).flatMap (lists_of_length (enumerate_polynomial_parts n s))).map fun l => (n, l)

theorem primrec_polynomial_term_list : Primrec₂ bounded_index_lists :=
  primrec_list_family.comp (Primrec.list_range.comp (Primrec.succ.comp Primrec.snd)) Primrec.fst

theorem primrec_polynomial_list : Primrec₂ polynomial_term_list :=
  Primrec.list_flatMap primrec_polynomial_term_list
    (Primrec.list_map (primrec_integer_coefficient_list.comp (Primrec.snd.comp Primrec.fst))
      (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂).to₂

theorem primrec_coefficient_list_pair : Primrec₂ enumerate_polynomial_parts :=
  Primrec.list_flatMap
    (Primrec.list_range.comp (Primrec.succ.comp (Primrec.list_length.comp primrec_polynomial_term_list)))
    (primrec_list_family.comp (primrec_polynomial_list.comp (Primrec.fst.comp Primrec.fst)
      (Primrec.snd.comp Primrec.fst)) Primrec.snd).to₂

theorem list_map_primrec : Primrec indexed_polynomial_parts :=
  Primrec.list_flatMap (Primrec.list_range.comp Primrec.succ)
    (Primrec.list_map
      (Primrec.list_flatMap (Primrec.list_range.comp (Primrec.succ.comp Primrec.fst))
        (primrec_list_family.comp
          (primrec_coefficient_list_pair.comp (Primrec.snd.comp Primrec.fst) (Primrec.fst.comp Primrec.fst))
          Primrec.snd).to₂)
      (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂).to₂

def integer_polynomial_part {n : ℕ} (p : MvPolynomial (Fin n) ℤ) : polynomial_part :=
  p.support.toList.map fun d : Fin n →₀ ℕ => (List.ofFn (d : Fin n → ℕ), p.coeff d)

theorem decode_encode_polynomial {n : ℕ} (p : MvPolynomial (Fin n) ℤ) :
    (integer_polynomial_part p).exists_homogeneous_dot_product n = p := by
  have h_loc_5629 : ∀ d : Fin n →₀ ℕ, C (p.coeff d) * ∏ i : Fin n, X i ^ (List.ofFn d).getD i 0 =
      monomial d (p.coeff d) := by
    intro d
    rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [List.getD_eq_getElem?_getD]
  unfold polynomial_part.exists_homogeneous_dot_product integer_polynomial_part
  rw [List.map_map]
  simp only [Function.comp_def, h_loc_5629]
  rw [Finset.sum_map_toList, support_sum_monomial_coeff]

theorem encoded_polynomial_mem_bounded_list {n s : ℕ} (p : MvPolynomial (Fin n) ℤ)
    (h : ∀ d ∈ p.support, (∀ i, d i ≤ s) ∧ |p.coeff d| ≤ s) : integer_polynomial_part p ∈ enumerate_polynomial_parts n s := by
  classical
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : ∀ d ∈ p.support, List.ofFn (d : Fin n → ℕ) ∈ bounded_index_lists n s := by
    intro d hd
    have := mem_lists_of_length (List.range (s + 1)) (List.ofFn (d : Fin n → ℕ)) (by
      intro x hx
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
      exact List.mem_range.2 (Nat.lt_succ_of_le ((h d hd).1 i)))
    simpa [bounded_index_lists] using this
  have hcard : p.support.card ≤ (bounded_index_lists n s).length := by
    calc p.support.card = (p.support.image fun d : Fin n →₀ ℕ => List.ofFn (d : Fin n → ℕ)).card :=
          (Finset.card_image_of_injective _ fun a b hab =>
            DFunLike.coe_injective (List.ofFn_injective hab)).symm
      _ ≤ (bounded_index_lists n s).toFinset.card :=
          Finset.card_le_card fun x hx => by
            obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hx
            exact List.mem_toFinset.2 (parabolic_lie_automorphism_exp_of_nilpotent_ad d hd)
      _ ≤ _ := List.toFinset_card_le _
  refine List.mem_flatMap.2 ⟨(integer_polynomial_part p).length, ?_, mem_lists_of_length _ _ ?_⟩
  · simpa [integer_polynomial_part, Nat.lt_succ_iff] using hcard
  · intro x hx
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hx
    have hd' := Finset.mem_toList.1 hd
    exact List.mem_flatMap.2 ⟨_, parabolic_lie_automorphism_exp_of_nilpotent_ad d hd', List.mem_map.2 ⟨_, mem_integer_coefficient_list (h d hd').2, rfl⟩⟩

theorem mem_bounded_system_list {s n : ℕ} {l : List polynomial_part} (hn : n ≤ s) (hl : l.length ≤ s)
    (h : ∀ c ∈ l, c ∈ enumerate_polynomial_parts n s) : (n, l) ∈ indexed_polynomial_parts s :=
  List.mem_flatMap.2 ⟨n, List.mem_range.2 (Nat.lt_succ_of_le hn), List.mem_map.2
    ⟨l, List.mem_flatMap.2 ⟨l.length, List.mem_range.2 (Nat.lt_succ_of_le hl),
      mem_lists_of_length _ l h⟩, rfl⟩⟩

end PolynomialEvaluationMap

end w_arith.AbelianHeights_1
