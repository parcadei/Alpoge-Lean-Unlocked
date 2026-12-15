module
public import P.PolynomialConditionOfLocalEstimates_M58536

@[expose] public section

noncomputable section

namespace w_arith.Roth_1.BinaryPolynomialCoordinates
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

section h_arg_11349
variable (p : ℕ) [Fact p.Prime]

def binary_index_map (b : Fin 2) : Fin 2 × ℕ → ℕ := fun x => if x.1 = b then p ^ x.2 else 0

theorem weighted_homogeneous_witt_term_1 {σ : Type} (w : σ → ℕ) (f : MvPolynomial σ ℤ) (e i m : ℕ) (hi : i ≤ m)
    (hf : IsWeightedHomogeneous w f (e * p ^ i)) :
    IsWeightedHomogeneous w (C ((p : ℤ) ^ i) * f ^ p ^ (m - i)) (e * p ^ m) := by
  have h := (isWeightedHomogeneous_C w ((p : ℤ) ^ i)).mul (hf.pow (p ^ (m - i)))
  convert h using 1
  rw [smul_eq_mul, zero_add, ← mul_assoc, mul_comm (p ^ (m - i)) e, mul_assoc, ← pow_add, Nat.sub_add_cancel hi]

theorem weighted_homogeneous_ghost_sum {σ : Type} (w : σ → ℕ) (f : ℕ → MvPolynomial σ ℤ) (e m : ℕ)
    (hf : ∀ i ≤ m, IsWeightedHomogeneous w (f i) (e * p ^ i)) :
    IsWeightedHomogeneous w (∑ i ∈ Finset.range (m + 1), C ((p : ℤ) ^ i) * f i ^ p ^ (m - i)) (e * p ^ m) := by
  apply IsWeightedHomogeneous.sum
  intro i hi
  have hi' : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  exact weighted_homogeneous_witt_term_1 p w (f i) e i m hi' (hf i hi')

theorem weighted_homogeneous_rename_witt (b c : Fin 2) (m : ℕ) :
    IsWeightedHomogeneous (binary_index_map p b) (rename (Prod.mk c) (wittPolynomial p ℤ m))
      ((if c = b then 1 else 0) * p ^ m) := by
  have h := weighted_homogeneous_ghost_sum p (binary_index_map p b) (fun i => X (c, i)) (if c = b then 1 else 0) m
    (fun i _ => by
      convert isWeightedHomogeneous_X ℤ (binary_index_map p b) (c, i) using 1
      simp only [binary_index_map]
      split_ifs <;> simp)
  convert h using 1
  simp [wittPolynomial_eq_sum_C_mul_X_pow, map_sum, map_mul, map_pow]

theorem witt_mul_weighted_homogeneous (b : Fin 2) (m : ℕ) :
    IsWeightedHomogeneous (binary_index_map p b) (WittVector.wittMul p m) (p ^ m) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  have h_loc_758 := wittStructureInt_prop p (X 0 * X 1 : MvPolynomial (Fin 2) ℤ) m
  conv at h_loc_758 => lhs; rw [wittPolynomial_eq_sum_C_mul_X_pow, map_sum, Finset.sum_range_succ]
  simp only [map_mul, bind₁_C_right, bind₁_X_right, map_pow, Nat.sub_self, pow_zero, pow_one] at h_loc_758
  have hA := weighted_homogeneous_rename_witt p b 0 m
  have hB := weighted_homogeneous_rename_witt p b 1 m
  have hAB : IsWeightedHomogeneous (binary_index_map p b)
      (rename (Prod.mk 0) (wittPolynomial p ℤ m) * rename (Prod.mk 1) (wittPolynomial p ℤ m)) (p ^ m) := by
    convert hA.mul hB using 1
    fin_cases b <;> simp
  have hS : IsWeightedHomogeneous (binary_index_map p b)
      (∑ i ∈ Finset.range m, C ((p : ℤ) ^ i) * WittVector.wittMul p i ^ p ^ (m - i)) (p ^ m) := by
    apply IsWeightedHomogeneous.sum
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have := weighted_homogeneous_witt_term_1 p (binary_index_map p b) (WittVector.wittMul p i) 1 i m hi'.le
      (by rw [one_mul]; exact ih i hi')
    rwa [one_mul] at this
  have hT : IsWeightedHomogeneous (binary_index_map p b) (C ((p : ℤ) ^ m) * WittVector.wittMul p m) (p ^ m) := by
    have heq : C ((p : ℤ) ^ m) * WittVector.wittMul p m =
        rename (Prod.mk 0) (wittPolynomial p ℤ m) * rename (Prod.mk 1) (wittPolynomial p ℤ m) -
          ∑ i ∈ Finset.range m, C ((p : ℤ) ^ i) * WittVector.wittMul p i ^ p ^ (m - i) := by
      rw [← h_loc_758]
      simp [WittVector.wittMul]
    rw [heq, ← mem_weightedHomogeneousSubmodule] at *
    exact Submodule.sub_mem _ hAB hS
  intro a ha
  apply hT
  rw [coeff_C_mul]
  exact mul_ne_zero (pow_ne_zero _ (Int.natCast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)) ha

theorem witt_mul_support_weight {j : ℕ} {a : Fin 2 × ℕ →₀ ℕ} (ha : a ∈ (WittVector.wittMul p j).support) :
    ∑ x ∈ a.support, a x * binary_index_map p 0 x = p ^ j := by
  have h := witt_mul_weighted_homogeneous p 0 j (mem_support_iff.mp ha)
  rw [Finsupp.weight_apply, Finsupp.sum] at h
  simpa only [smul_eq_mul] using h

theorem witt_mul_support_weight_le {j : ℕ} {a : Fin 2 × ℕ →₀ ℕ} (ha : a ∈ (WittVector.wittMul p j).support) {i : ℕ}
    (hi : a (0, i) ≠ 0) : a (0, i) * p ^ i ≤ p ^ j := by
  rw [← witt_mul_support_weight p ha]
  have hmem : ((0 : Fin 2), i) ∈ a.support := Finsupp.mem_support_iff.mpr hi
  have := Finset.single_le_sum (f := fun x => a x * binary_index_map p 0 x) (fun _ _ => Nat.zero_le _) hmem
  simpa [binary_index_map] using this

theorem le_of_pow_le_pow_1 {i j : ℕ} (h : p ^ i ≤ p ^ j) : i ≤ j := by
  by_contra hij
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  have h1 : p ^ (j + 1) ≤ p ^ i := Nat.pow_le_pow_right (by omega) (by omega)
  have h3 : 0 < p ^ j := pow_pos (by omega) j
  have h5 : p ^ j < p ^ (j + 1) := by rw [pow_succ]; nlinarith
  omega

end h_arg_11349

section Product
variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]

def prime_exponent_support (p : ℕ) [Fact p.Prime] (j : ℕ) : Finset (Fin 2 × ℕ →₀ ℕ) :=
  (WittVector.wittMul p j).support.filter fun a => a (0, j) = 0

def eval_witt_monomial (l U : WittVector p S) (a : Fin 2 × ℕ →₀ ℕ) (c : ℤ) : S :=
  aeval (Function.uncurry ![l.coeff, U.coeff]) (monomial a c)

theorem eval_witt_monomial_factor {j : ℕ} {a : Fin 2 × ℕ →₀ ℕ} (ha : a ∈ (WittVector.wittMul p j).support)
    (hj : a (0, j) ≠ 0) (c : ℤ) (l l' U : WittVector p S) :
    eval_witt_monomial l U a c = l.coeff j * eval_witt_monomial l' U (a - Finsupp.single (0, j) 1) c := by
  have hp := (Fact.out : p.Prime).two_le
  have hpj : 0 < p ^ j := pow_pos (by omega) j
  have hle := witt_mul_support_weight_le p ha hj
  have h1 : a (0, j) = 1 := by
    have : a (0, j) * p ^ j ≤ 1 * p ^ j := by rw [one_mul]; exact hle
    have := Nat.le_of_mul_le_mul_right this hpj
    omega
  have h0 : ∀ i, i ≠ j → a (0, i) = 0 := by
    intro i hij
    by_contra hi
    have hsub : ({((0 : Fin 2), j), (0, i)} : Finset (Fin 2 × ℕ)) ⊆ a.support := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finsupp.mem_support_iff.mpr hj
      · exact Finsupp.mem_support_iff.mpr hi
    have eva_108 : ((0 : Fin 2), j) ≠ (0, i) := fun h => hij (congrArg Prod.snd h).symm
    have := Finset.sum_le_sum_of_subset (f := fun x => a x * binary_index_map p 0 x) hsub
    rw [Finset.sum_pair eva_108, witt_mul_support_weight p ha] at this
    simp only [binary_index_map, if_true, h1, one_mul] at this
    have : 1 ≤ a (0, i) * p ^ i := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hi (pow_pos (by omega) i).ne')
    omega
  have hsplit : a = Finsupp.single (0, j) 1 + (a - Finsupp.single (0, j) 1) := by
    ext x
    rw [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
    split_ifs with h
    · subst h; omega
    · omega
  have h_monic_17 : monomial a c = X ((0 : Fin 2), j) * monomial (a - Finsupp.single (0, j) 1) c := by
    rw [X, monomial_mul, one_mul, ← hsplit]
  rw [eval_witt_monomial, eval_witt_monomial, h_monic_17, map_mul, aeval_X, aeval_monomial, aeval_monomial]
  congr 1
  refine congrArg _ (Finsupp.prod_congr fun x hx => ?_)
  obtain ⟨b, i⟩ := x
  have hb : b = 0 ∨ b = 1 := by fin_cases b <;> simp
  rcases hb with rfl | rfl
  · exfalso
    rw [Finsupp.mem_support_iff, Finsupp.tsub_apply, Finsupp.single_apply] at hx
    by_cases hij : i = j
    · subst hij; simp [h1] at hx
    · rw [h0 i hij] at hx; simp at hx
  · rfl

theorem eval_witt_monomial_zero {j : ℕ} {a : Fin 2 × ℕ →₀ ℕ} (ha : a ∈ (WittVector.wittMul p j).support)
    (hj : a (0, j) = 0) (c : ℤ) (l U : WittVector p S) (hl : ∀ i < j, l.coeff i = 0) : eval_witt_monomial l U a c = 0 := by
  have hp := (Fact.out : p.Prime).two_le
  obtain ⟨x, hx, hx0⟩ : ∃ x ∈ a.support, x.1 = 0 := by
    by_contra h
    push_neg at h
    have hw := witt_mul_support_weight p ha
    rw [Finset.sum_eq_zero (fun x hx => by simp [binary_index_map, h x hx])] at hw
    exact (pow_pos (by omega : 0 < p) j).ne' hw.symm
  obtain ⟨b, i⟩ := x
  simp only at hx0
  subst hx0
  have hai : a (0, i) ≠ 0 := Finsupp.mem_support_iff.mp hx
  have hpi : p ^ i ≤ a (0, i) * p ^ i := by
    simpa using Nat.mul_le_mul_right (p ^ i) (Nat.one_le_iff_ne_zero.mpr hai)
  have hij : i ≤ j := le_of_pow_le_pow_1 p (le_trans hpi (witt_mul_support_weight_le p ha hai))
  have hij' : i < j := lt_of_le_of_ne hij (fun h => hai (h ▸ hj))
  rw [eval_witt_monomial, aeval_monomial, Finsupp.prod, Finset.prod_eq_zero hx, mul_zero]
  show l.coeff i ^ a (0, i) = 0
  rw [hl i hij', zero_pow hai]

theorem coeff_iterate_verschiebung_one (j i : ℕ) :
    ((⇑(WittVector.verschiebung : WittVector p S →+ WittVector p S))^[j] 1).coeff i = if i = j then 1 else 0 := by
  induction j generalizing i with
  | zero =>
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp
    · have h1 := WittVector.one_coeff_eq_of_pos (p := p) (R := S) i hi
      simp [h1, hi.ne']
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    rcases i with _ | i
    · simp [WittVector.verschiebung_coeff_zero]
    · rw [WittVector.verschiebung_coeff_succ, ih]
      simp

theorem verschiebung_one_mul_coeff [CharP S p] (j : ℕ) (U : WittVector p S) :
    ((⇑(WittVector.verschiebung : WittVector p S →+ WittVector p S))^[j] 1 * U).coeff j = U.coeff 0 ^ p ^ j := by
  induction j generalizing U with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', ← WittVector.verschiebung_mul_frobenius, WittVector.verschiebung_coeff_succ,
      ih, WittVector.coeff_frobenius_charP, ← pow_mul, ← pow_succ']

theorem witt_mul_coeff_expansion [CharP S p] (l U : WittVector p S) (j : ℕ) :
    (l * U).coeff j = l.coeff j * U.coeff 0 ^ p ^ j +
      ∑ a ∈ prime_exponent_support p j, eval_witt_monomial l U a ((WittVector.wittMul p j).coeff a) := by
  classical
  set c : S := ∑ a ∈ (WittVector.wittMul p j).support.filter (fun a => ¬ a (0, j) = 0),
    eval_witt_monomial 0 U (a - Finsupp.single (0, j) 1) ((WittVector.wittMul p j).coeff a) with hc
  have key : ∀ l' : WittVector p S, (l' * U).coeff j = l'.coeff j * c +
      ∑ a ∈ prime_exponent_support p j, eval_witt_monomial l' U a ((WittVector.wittMul p j).coeff a) := by
    intro l'
    rw [WittVector.mul_coeff, WittVector.peval]
    conv_lhs => rw [MvPolynomial.as_sum (WittVector.wittMul p j), map_sum,
      ← Finset.sum_filter_add_sum_filter_not _ (fun a => a (0, j) = 0)]
    rw [add_comm, hc, Finset.mul_sum]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun a ha => ?_) rfl
    rw [Finset.mem_filter] at ha
    exact eval_witt_monomial_factor ha.1 ha.2 _ l' 0 U
  have h0 : ∑ a ∈ prime_exponent_support p j, eval_witt_monomial ((⇑(WittVector.verschiebung : WittVector p S →+ WittVector p S))^[j] 1)
      U a ((WittVector.wittMul p j).coeff a) = 0 := by
    refine Finset.sum_eq_zero fun a ha => ?_
    rw [prime_exponent_support, Finset.mem_filter] at ha
    exact eval_witt_monomial_zero ha.1 ha.2 _ _ U
      (fun i hi => by rw [coeff_iterate_verschiebung_one, if_neg hi.ne])
  have hV := key ((⇑(WittVector.verschiebung : WittVector p S →+ WittVector p S))^[j] 1)
  rw [h0, add_zero, verschiebung_one_mul_coeff, coeff_iterate_verschiebung_one, if_pos rfl, one_mul] at hV
  rw [key l, ← hV]

end Product

section Ideal
variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] {n : ℕ}

def prime_family_weight (p n : ℕ) (a : Mat_100 (fun _ : Unit => n)) : ℕ :=
  Finsupp.weight (fun v : RelationTerm (fun _ : Unit => n) => p ^ v.1.2) a

def witt_coordinate_value (n : ℕ) (f : WittVector p S) (a : Mat_100 (fun _ : Unit => n)) : S := a.prod fun v e => f.coeff v.1.2 ^ e

def witt_coordinate_ideal_1 (n : ℕ) (f : WittVector p S) (w : ℕ) : Ideal S :=
  Submodule.span S {r | ∃ a, w ≤ prime_family_weight p n a ∧ r = witt_coordinate_value n f a}

theorem prime_family_weight_add (a b : Mat_100 (fun _ : Unit => n)) :
    prime_family_weight p n (a + b) = prime_family_weight p n a + prime_family_weight p n b := by
  unfold prime_family_weight; exact map_add _ a b

theorem prime_family_weight_single (v : RelationTerm (fun _ : Unit => n)) (e : ℕ) :
    prime_family_weight p n (Finsupp.single v e) = e * p ^ v.1.2 := by
  unfold prime_family_weight
  rw [Finsupp.weight_apply, Finsupp.sum_single_index (by simp), smul_eq_mul]

theorem witt_coordinate_value_add (f : WittVector p S) (a b : Mat_100 (fun _ : Unit => n)) :
    witt_coordinate_value n f (a + b) = witt_coordinate_value n f a * witt_coordinate_value n f b :=
  Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)

theorem witt_coordinate_value_zero (f : WittVector p S) : witt_coordinate_value n f 0 = 1 := Finsupp.prod_zero_index

theorem witt_coordinate_value_single (f : WittVector p S) (v : RelationTerm (fun _ : Unit => n)) (e : ℕ) :
    witt_coordinate_value n f (Finsupp.single v e) = f.coeff v.1.2 ^ e :=
  Finsupp.prod_single_index (pow_zero _)

theorem mem_witt_coordinate_ideal_1 (f : WittVector p S) (x : S) : x ∈ witt_coordinate_ideal_1 (p := p) n f 0 := by
  have h1 : (1 : S) ∈ witt_coordinate_ideal_1 (p := p) n f 0 := Submodule.subset_span ⟨0, Nat.zero_le _, (witt_coordinate_value_zero f).symm⟩
  simpa using Ideal.mul_mem_left _ x h1

theorem witt_coordinate_ideal_antitone_1 (f : WittVector p S) {w w' : ℕ} (h : w ≤ w') :
    witt_coordinate_ideal_1 (p := p) n f w' ≤ witt_coordinate_ideal_1 n f w :=
  Submodule.span_mono fun _ ⟨a, ha, hr⟩ => ⟨a, le_trans h ha, hr⟩

theorem coeff_pow_mem_coordinate_ideal (f : WittVector p S) {j : ℕ} (hj : j < n) (e : ℕ) :
    f.coeff j ^ e ∈ witt_coordinate_ideal_1 (p := p) n f (e * p ^ j) :=
  Submodule.subset_span ⟨Finsupp.single ⟨((), j), hj⟩ e, (prime_family_weight_single (p := p) ⟨((), j), hj⟩ e).ge,
    (witt_coordinate_value_single f ⟨((), j), hj⟩ e).symm⟩

theorem witt_coordinate_ideal_mul (f : WittVector p S) {w w' : ℕ} {x y : S} (hx : x ∈ witt_coordinate_ideal_1 (p := p) n f w)
    (hy : y ∈ witt_coordinate_ideal_1 (p := p) n f w') : x * y ∈ witt_coordinate_ideal_1 (p := p) n f (w + w') := by
  refine Submodule.span_induction (p := fun x _ => x * y ∈ witt_coordinate_ideal_1 (p := p) n f (w + w')) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨a, ha, rfl⟩
    refine Submodule.span_induction (p := fun y _ => witt_coordinate_value n f a * y ∈ witt_coordinate_ideal_1 (p := p) n f (w + w'))
      ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨b, hb, rfl⟩
      exact Submodule.subset_span ⟨a + b, by rw [prime_family_weight_add]; omega, (witt_coordinate_value_add f a b).symm⟩
    · simp
    · intro y z _ _ h1 h2; rw [mul_add]; exact add_mem h1 h2
    · intro r y _ h; rw [smul_eq_mul, mul_left_comm]; exact Ideal.mul_mem_left _ r h
  · simp
  · intro x z _ _ h1 h2; rw [add_mul]; exact add_mem h1 h2
  · intro r x _ h; rw [smul_eq_mul, mul_assoc]; exact Ideal.mul_mem_left _ r h

theorem coordinate_ideal_mem_bound (f : WittVector p S) {w : ℕ} {x : S} (hx : x ∈ witt_coordinate_ideal_1 (p := p) n f w) (k : ℕ) :
    x ^ k ∈ witt_coordinate_ideal_1 (p := p) n f (k * w) := by
  induction k with
  | zero => rw [zero_mul]; exact mem_witt_coordinate_ideal_1 f _
  | succ k ih => rw [pow_succ, Nat.succ_mul]; exact witt_coordinate_ideal_mul f ih hx

theorem prod_mem_coordinate_ideal {ι : Type} (f : WittVector p S) (s : Finset ι) (g : ι → S) (w : ι → ℕ)
    (h : ∀ i ∈ s, g i ∈ witt_coordinate_ideal_1 (p := p) n f (w i)) : ∏ i ∈ s, g i ∈ witt_coordinate_ideal_1 (p := p) n f (∑ i ∈ s, w i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using mem_witt_coordinate_ideal_1 (p := p) (n := n) f 1
  | insert c s hc ih =>
    rw [Finset.prod_insert hc, Finset.sum_insert hc]
    exact witt_coordinate_ideal_mul f (h c (Finset.mem_insert_self c s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem scaled_weight_eq_prime_weight (hn : 1 ≤ n) (a : Mat_100 (fun _ : Unit => n)) :
    finrank_adjoin_le_card_of_galois_labels p (1 : Unit → ℝ) a * (p : ℝ) ^ (n - 1) = (prime_family_weight p n a : ℝ) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  unfold finrank_adjoin_le_card_of_galois_labels prime_family_weight
  rw [Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Finset.sum_mul, Nat.cast_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [exists_monic_division_degree_bound, Pi.one_apply, one_mul, nsmul_eq_mul, smul_eq_mul, Nat.cast_mul, Nat.cast_pow, Nat.add_sub_cancel]
  field_simp
  ring

theorem witt_coordinate_ideal_eq {ι : Type} {K : Type} [Field K] {dep : ι → ℕ} (hn : 1 ≤ n) (f : WittVector p (Pol_101 K dep))
    (t : ℕ) : witt_coordinate_ideal p K dep n f t = witt_coordinate_ideal_1 n f (t * p ^ (n - 1)) := by
  classical
  have hpos : (0 : ℝ) < (p : ℝ) ^ (n - 1) :=
    pow_pos (Nat.cast_pos.mpr (Fact.out : p.Prime).pos) _
  have exists_weighted_homogeneous_monic_relation : ∀ a : Mat_100 (fun _ : Unit => n), (t : ℝ) ≤ finrank_adjoin_le_card_of_galois_labels p 1 a ↔ t * p ^ (n - 1) ≤ prime_family_weight p n a := by
    intro a
    have h := scaled_weight_eq_prime_weight (p := p) hn a
    constructor
    · intro ht
      have := mul_le_mul_of_nonneg_right ht hpos.le
      rw [h] at this
      exact_mod_cast this
    · intro hw
      by_contra hlt
      push_neg at hlt
      have := mul_lt_mul_of_pos_right hlt hpos
      rw [h] at this
      have hw' : ((t * p ^ (n - 1) : ℕ) : ℝ) ≤ prime_family_weight p n a := by exact_mod_cast hw
      push_cast at hw'
      linarith
  have exi_115 : ∀ a : Mat_100 (fun _ : Unit => n), ev K (fun _ : Unit => n) (fun _ => f) (monomial a 1) = witt_coordinate_value n f a := by
    intro a
    rw [ev, aeval_monomial, map_one, one_mul]
    rfl
  apply le_antisymm
  · refine Ideal.span_le.mpr ?_
    intro r hr
    obtain ⟨P, hP, rfl⟩ := Submodule.mem_map.mp hr
    rw [AlgHom.toLinearMap_apply]
    have hP' : P ∈ Submodule.span K ((fun a => monomial a (1 : K)) '' {a | (t : ℝ) ≤ finrank_adjoin_le_card_of_galois_labels p 1 a}) := by
      rw [← restrictSupport_eq_span]; exact hP
    refine Submodule.span_induction (p := fun P _ => ev K (fun _ : Unit => n) (fun _ => f) P ∈ witt_coordinate_ideal_1 n f
      (t * p ^ (n - 1))) ?_ ?_ ?_ ?_ hP'
    · rintro _ ⟨a, ha, rfl⟩
      rw [exi_115]
      exact Submodule.subset_span ⟨a, (exists_weighted_homogeneous_monic_relation a).mp ha, rfl⟩
    · simp
    · intro x y _ _ h1 h2; rw [map_add]; exact add_mem h1 h2
    · intro c x _ h; rw [map_smul]; exact Submodule.smul_of_tower_mem _ c h
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨a, ha, rfl⟩
    refine Ideal.subset_span (Submodule.mem_map.mpr ⟨monomial a 1, ?_, ?_⟩)
    · show monomial a 1 ∈ restrictSupport K {a | (t : ℝ) ≤ finrank_adjoin_le_card_of_galois_labels p 1 a}
      rw [restrictSupport_eq_span]
      exact Submodule.subset_span ⟨a, (exists_weighted_homogeneous_monic_relation a).mpr ha, rfl⟩
    · rw [AlgHom.toLinearMap_apply, exi_115]

end Ideal

section Transfer
variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] [CharP S p] {n : ℕ}

theorem scaled_coeff_mem_product_ideal (l U : WittVector p S) {j : ℕ} (hj : j < n) :
    U.coeff 0 ^ ((j + 1) * p ^ j) * l.coeff j ∈ witt_coordinate_ideal_1 n (l * U) (p ^ j) := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  have hF : (l * U).coeff j ∈ witt_coordinate_ideal_1 n (l * U) (p ^ j) := by
    simpa using coeff_pow_mem_coordinate_ideal (l * U) hj 1
  have hei_109 : ∀ a ∈ prime_exponent_support p j, U.coeff 0 ^ (j * p ^ j) *
      eval_witt_monomial l U a ((WittVector.wittMul p j).coeff a) ∈ witt_coordinate_ideal_1 n (l * U) (p ^ j) := by
    intro a ha
    rw [prime_exponent_support, Finset.mem_filter] at ha
    have hw := witt_mul_support_weight p ha.1
    have hu : U.coeff 0 ^ (j * p ^ j) = ∏ x ∈ a.support, (U.coeff 0 ^ (j * binary_index_map p 0 x)) ^ a x := by
      rw [← hw, Finset.mul_sum, ← Finset.prod_pow_eq_pow_sum]
      refine Finset.prod_congr rfl fun x _ => ?_
      rw [← pow_mul]
      congr 1
      ring
    rw [eval_witt_monomial, aeval_monomial, Finsupp.prod, hu, mul_left_comm, ← Finset.prod_mul_distrib]
    refine Ideal.mul_mem_left _ _ ?_
    have hmem := prod_mem_coordinate_ideal (n := n) (l * U) a.support
      (fun x => (U.coeff 0 ^ (j * binary_index_map p 0 x)) ^ a x * Function.uncurry ![l.coeff, U.coeff] x ^ a x)
      (fun x => a x * binary_index_map p 0 x) fun x hx => ?_
    · rwa [hw] at hmem
    rw [← mul_pow]
    refine coordinate_ideal_mem_bound _ ?_ (a x)
    obtain ⟨b, i⟩ := x
    have hb : b = 0 ∨ b = 1 := by fin_cases b <;> simp
    rcases hb with rfl | rfl
    · have hai : a (0, i) ≠ 0 := Finsupp.mem_support_iff.mp hx
      have hpi : p ^ i ≤ a (0, i) * p ^ i := by
        simpa using Nat.mul_le_mul_right (p ^ i) (Nat.one_le_iff_ne_zero.mpr hai)
      have hij : i ≤ j := le_of_pow_le_pow_1 p (le_trans hpi (witt_mul_support_weight_le p ha.1 hai))
      have hij' : i < j := lt_of_le_of_ne hij (fun h => hai (h ▸ ha.2))
      have twisted_real_part_cosine_bound : U.coeff 0 ^ (j * binary_index_map p 0 (0, i)) * Function.uncurry ![l.coeff, U.coeff] (0, i) =
          U.coeff 0 ^ ((j - (i + 1)) * p ^ i) * (U.coeff 0 ^ ((i + 1) * p ^ i) * l.coeff i) := by
        rw [← mul_assoc, ← pow_add, ← add_mul, Nat.sub_add_cancel hij']
        simp [binary_index_map]
      rw [twisted_real_part_cosine_bound, show binary_index_map p 0 (0, i) = p ^ i by simp [binary_index_map]]
      exact Ideal.mul_mem_left _ _ (ih i hij' (lt_trans hij' hj))
    · exact mem_witt_coordinate_ideal_1 _ _
  have heq : U.coeff 0 ^ ((j + 1) * p ^ j) * l.coeff j = U.coeff 0 ^ (j * p ^ j) * (l * U).coeff j -
      ∑ a ∈ prime_exponent_support p j, U.coeff 0 ^ (j * p ^ j) * eval_witt_monomial l U a ((WittVector.wittMul p j).coeff a) := by
    rw [witt_mul_coeff_expansion l U j, ← Finset.mul_sum, add_one_mul, pow_add]
    ring
  rw [heq]
  exact sub_mem (Ideal.mul_mem_left _ _ hF) (Ideal.sum_mem _ hei_109)

theorem exists_bounded_subweight (hn : 1 ≤ n) (w : ℕ) :
    ∀ k (a : Mat_100 (fun _ : Unit => n)), prime_family_weight p n a = k → w ≤ k →
      ∃ b ≤ a, w ≤ prime_family_weight p n b ∧ prime_family_weight p n b < w + p ^ (n - 1) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro a hk hw
  by_cases hlt : k < w + p ^ (n - 1)
  · exact ⟨a, le_rfl, hk ▸ hw, hk ▸ hlt⟩
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hN : 0 < p ^ (n - 1) := pow_pos hp _
  have ha : a ≠ 0 := by
    rintro rfl
    have : prime_family_weight p n (0 : Mat_100 (fun _ : Unit => n)) = 0 := by unfold prime_family_weight; exact map_zero _
    omega
  obtain ⟨v, wed_100⟩ := Finsupp.support_nonempty_iff.mpr ha
  have hle : Finsupp.single v 1 ≤ a := Finsupp.single_le_iff.mpr
    (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp wed_100))
  have hsplit : prime_family_weight p n a = prime_family_weight p n (a - Finsupp.single v 1) + p ^ v.1.2 := by
    conv_lhs => rw [← tsub_add_cancel_of_le hle]
    rw [prime_family_weight_add, prime_family_weight_single, one_mul]
  have hv1 : p ^ v.1.2 ≤ p ^ (n - 1) := Nat.pow_le_pow_right hp (by have h := v.2; change v.1.2 < n at h; omega)
  have height_cons_one_le_sum : 0 < p ^ v.1.2 := pow_pos hp _
  obtain ⟨b, hb, hb1, hb2⟩ := ih _ (by omega) (a - Finsupp.single v 1) rfl (by omega)
  exact ⟨b, le_trans hb tsub_le_self, hb1, hb2⟩

theorem mul_mem_witt_product_ideal (hn : 1 ≤ n) (l U : WittVector p S) (t : ℕ) {Q : S}
    (hQ : Q ∈ witt_coordinate_ideal_1 n l (t * p ^ (n - 1))) :
    U.coeff 0 ^ (n * p ^ (n - 1) * (t + 1)) * Q ∈ witt_coordinate_ideal_1 n (l * U) (t * p ^ (n - 1)) := by
  have h_loc_18213 : ∀ i, i < n → U.coeff 0 ^ (n * p ^ i) * l.coeff i ∈ witt_coordinate_ideal_1 n (l * U) (p ^ i) := by
    intro i hi
    have h := scaled_coeff_mem_product_ideal l U hi
    have : U.coeff 0 ^ (n * p ^ i) * l.coeff i =
        U.coeff 0 ^ ((n - (i + 1)) * p ^ i) * (U.coeff 0 ^ ((i + 1) * p ^ i) * l.coeff i) := by
      rw [← mul_assoc, ← pow_add, ← add_mul, Nat.sub_add_cancel (by omega : i + 1 ≤ n)]
    rw [this]
    exact Ideal.mul_mem_left _ _ h
  have h_monic_17 : ∀ b : Mat_100 (fun _ : Unit => n),
      U.coeff 0 ^ (n * prime_family_weight p n b) * witt_coordinate_value n l b ∈ witt_coordinate_ideal_1 n (l * U) (prime_family_weight p n b) := by
    intro b
    have hw : prime_family_weight p n b = ∑ v ∈ b.support, b v * p ^ v.1.2 := by
      unfold prime_family_weight
      rw [Finsupp.weight_apply, Finsupp.sum]
      simp only [smul_eq_mul]
    have hm := prod_mem_coordinate_ideal (n := n) (l * U) b.support
      (fun v => (U.coeff 0 ^ (n * p ^ v.1.2) * l.coeff v.1.2) ^ b v) (fun v => b v * p ^ v.1.2)
      fun v _ => coordinate_ideal_mem_bound _ (h_loc_18213 v.1.2 v.2) (b v)
    rw [← hw] at hm
    convert hm using 1
    rw [witt_coordinate_value, Finsupp.prod, hw, Finset.mul_sum, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [mul_pow, ← pow_mul]
    congr 2
    ring
  refine Submodule.span_induction
    (p := fun x _ => U.coeff 0 ^ (n * p ^ (n - 1) * (t + 1)) * x ∈ witt_coordinate_ideal_1 n (l * U) (t * p ^ (n - 1)))
    ?_ ?_ ?_ ?_ hQ
  · rintro _ ⟨a, ha, rfl⟩
    obtain ⟨b, hb, hb1, hb2⟩ := exists_bounded_subweight (p := p) hn _ _ a rfl ha
    have hab : witt_coordinate_value n l a = witt_coordinate_value n l b * witt_coordinate_value n l (a - b) := by
      rw [← witt_coordinate_value_add, add_tsub_cancel_of_le hb]
    have h_mem_2364 : prime_family_weight p n b ≤ p ^ (n - 1) * (t + 1) := by
      have : p ^ (n - 1) * (t + 1) = t * p ^ (n - 1) + p ^ (n - 1) := by ring
      rw [this]; exact hb2.le
    have parabolic_lie_automorphism_exp_of_nilpotent_ad : n * prime_family_weight p n b ≤ n * p ^ (n - 1) * (t + 1) := by
      rw [mul_assoc]; exact Nat.mul_le_mul_left n h_mem_2364
    have : U.coeff 0 ^ (n * p ^ (n - 1) * (t + 1)) * witt_coordinate_value n l a =
        (U.coeff 0 ^ (n * p ^ (n - 1) * (t + 1) - n * prime_family_weight p n b) * witt_coordinate_value n l (a - b)) *
          (U.coeff 0 ^ (n * prime_family_weight p n b) * witt_coordinate_value n l b) := by
      rw [hab]
      calc _ = U.coeff 0 ^ (n * p ^ (n - 1) * (t + 1) - n * prime_family_weight p n b + n * prime_family_weight p n b) *
            (witt_coordinate_value n l b * witt_coordinate_value n l (a - b)) := by rw [Nat.sub_add_cancel parabolic_lie_automorphism_exp_of_nilpotent_ad]
        _ = _ := by rw [pow_add]; ring
    rw [this]
    exact Ideal.mul_mem_left _ _ (witt_coordinate_ideal_antitone_1 _ hb1 (h_monic_17 b))
  · simp
  · intro x y _ _ h1 h2; rw [mul_add]; exact add_mem h1 h2
  · intro r x _ h; rw [smul_eq_mul, mul_left_comm]; exact Ideal.mul_mem_left _ r h

end Transfer

end w_arith.Roth_1.BinaryPolynomialCoordinates
