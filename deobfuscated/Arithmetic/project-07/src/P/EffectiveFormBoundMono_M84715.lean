module
public import P.InvariantSiegelFamily_M34407

@[expose] public section

noncomputable section
namespace w_arith.V.EffectiveForm_1
namespace Pol_100
open MvPolynomial

variable {G : ℕ → ℕ}

private lemma effective_form_bound_mono {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : Bounded_1 g P) :
    Bounded_1 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private lemma alg_111 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : Alg_102 g y x) : Alg_102 g' y x := by
  obtain ⟨H, hH, hb, he⟩ := hx
  exact ⟨H, hH, effective_form_bound_mono h hb, he⟩

private lemma alg_of_size_one_of_nat_abs_le {τ K : Type} [CommRing K] (y : τ → K) {k : ℕ} (m : ℤ) (hk : 1 ≤ k)
    (hm : m.natAbs + 1 ≤ 2 ^ k) : Alg_102 k y (m : K) := by
  classical
  refine ⟨X none - C m, ?_, ⟨?_, ?_⟩, by simp⟩
  · intro h
    have := congrArg (fun p : MvPolynomial (Option τ) ℤ => p.coeff (Finsupp.single none 1)) h
    simp only [coeff_sub, coeff_X, coeff_C] at this
    simp [(Finsupp.single_ne_zero.mpr one_ne_zero).symm] at this
  · exact (totalDegree_sub _ _).trans (max_le (by rw [totalDegree_X]; exact hk) (by rw [totalDegree_C]; omega))
  · have hs0 : (Finsupp.single none 1 : Option τ →₀ ℕ) ≠ 0 := Finsupp.single_ne_zero.mpr one_ne_zero
    have hs : (X none - C m : MvPolynomial (Option τ) ℤ).support ⊆ {Finsupp.single none 1, 0} := by
      intro a ha
      rw [mem_support_iff, coeff_sub, coeff_X, coeff_C] at ha
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_contra hc
      simp only [not_or] at hc
      exact ha (by simp [Ne.symm hc.1, Ne.symm hc.2])
    refine (Finset.sum_le_sum_of_subset hs).trans ?_
    rw [Finset.sum_pair hs0]
    simp only [coeff_sub, coeff_X, coeff_C]
    simpa [hs0, hs0.symm, add_comm] using hm

private lemma add_two_le_majorant_1 (hG : Num_100 G) (b : ℕ) : b + 2 ≤ G b :=
  (Nat.le_self_pow (by omega) _).trans (hG.2 b)

private lemma iterate_mono_of_prime_power_window (hG : Num_100 G) {k k' : ℕ} (h : k ≤ k') (g : ℕ) : G^[k] g ≤ G^[k'] g :=
  hG.1.monotone_iterate_of_le_map ((Nat.le_add_right g 2).trans (add_two_le_majorant_1 hG g)) h

private lemma iterate_upper_bound_mono {E : FinitelyIndexedField} (hG : Num_100 G) {g k k' : ℕ} {x : E.K} (h : k ≤ k')
    (hx : Alg_102 (G^[k] g) E.y x) : Alg_102 (G^[k'] g) E.y x :=
  alg_111 (iterate_mono_of_prime_power_window hG h g) hx

private lemma alg_of_size_add (hA : integral_subfield_condition_1 G) {E : FinitelyIndexedField} {g k : ℕ} {a b : E.K} (ha : Alg_102 (G^[k] g) E.y a)
    (hb : Alg_102 (G^[k] g) E.y b) : Alg_102 (G^[k + 1] g) E.y (a + b) := by
  rw [Function.iterate_succ_apply']
  exact (hA E _ a b ha hb).1

private lemma alg_of_size_mul_1 (hA : integral_subfield_condition_1 G) {E : FinitelyIndexedField} {g k : ℕ} {a b : E.K} (ha : Alg_102 (G^[k] g) E.y a)
    (hb : Alg_102 (G^[k] g) E.y b) : Alg_102 (G^[k + 1] g) E.y (a * b) := by
  rw [Function.iterate_succ_apply']
  exact (hA E _ a b ha hb).2.1

private lemma algebraic_size_inv (hA : integral_subfield_condition_1 G) {E : FinitelyIndexedField} {g k : ℕ} {a : E.K} (ha : Alg_102 (G^[k] g) E.y a) :
    Alg_102 (G^[k + 1] g) E.y a⁻¹ := by
  rw [Function.iterate_succ_apply']
  exact (hA E _ a a ha ha).2.2.2.1

private lemma algebraic_size_int_cast (hG : Num_100 G) (E : FinitelyIndexedField) {g : ℕ} (m : ℤ) (hm : m.natAbs ≤ 2 ^ g) :
    Alg_102 (G^[1] g) E.y (m : E.K) := by
  have h := add_two_le_majorant_1 hG g
  refine alg_of_size_one_of_nat_abs_le E.y m (by simp; omega) ?_
  have : 2 ^ (g + 2) ≤ 2 ^ G g := Nat.pow_le_pow_right (by norm_num) h
  simp only [Function.iterate_one]
  rw [pow_add] at this
  have := Nat.one_le_two_pow (n := g)
  omega

private lemma algebraic_size_multiset_product (hA : integral_subfield_condition_1 G) (hG : Num_100 G) {E : FinitelyIndexedField} {g : ℕ} {ι : Type} (w : ι → E.K)
    (hw : ∀ l, Alg_102 g E.y (w l)) (S : Multiset ι) :
    Alg_102 (G^[Multiset.card S + 1] g) E.y (S.map w).prod := by
  induction S using Multiset.induction_on with
  | empty => simpa using algebraic_size_int_cast hG E (g := g) 1 Nat.one_le_two_pow
  | cons a S ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons]
    exact alg_of_size_mul_1 hA (iterate_upper_bound_mono hG (k := 0) (by omega) (hw a)) ih

private lemma algebraic_size_finset_sum (hA : integral_subfield_condition_1 G) (hG : Num_100 G) {E : FinitelyIndexedField} {g T : ℕ} (hT : 1 ≤ T) {α : Type}
    (s : Finset α) (f : α → E.K) (hf : ∀ a ∈ s, Alg_102 (G^[T] g) E.y (f a)) :
    Alg_102 (G^[T + s.card] g) E.y (∑ a ∈ s, f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using iterate_upper_bound_mono hG hT (algebraic_size_int_cast hG E (g := g) 0 (by simp))
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, ← add_assoc]
    exact alg_of_size_add hA (iterate_upper_bound_mono hG (by omega) (hf a (by simp)))
      (ih fun b hb => hf b (by simp [hb]))

private lemma algebraic_size_polynomial_eval (hA : integral_subfield_condition_1 G) (hG : Num_100 G) {E : FinitelyIndexedField} {g : ℕ} {ι : Type} (w : ι → E.K)
    (hw : ∀ l, Alg_102 g E.y (w l)) (P : MvPolynomial ι ℤ) (hP : Bounded_1 g P) :
    Alg_102 (G^[g + 2 + 2 ^ g] g) E.y (aeval w P) := by
  classical
  have hcard : P.support.card ≤ 2 ^ g := by
    have := Finset.card_nsmul_le_sum P.support (fun a => (P.coeff a).natAbs) 1
      (fun a ha => Int.natAbs_pos.mpr (mem_support_iff.mp ha))
    simp only [smul_eq_mul, mul_one] at this
    exact this.trans hP.2
  rw [aeval_def, eval₂_eq]
  refine iterate_upper_bound_mono hG (by omega) (algebraic_size_finset_sum hA hG (T := g + 2) (by omega) _ _ fun d hd => ?_)
  have height_bound_prod : ∏ i ∈ d.support, w i ^ d i = (d.toMultiset.map w).prod := by
    rw [Finset.prod_multiset_map_count, Finsupp.toFinset_toMultiset]
    simp [Finsupp.count_toMultiset]
  have exists_weighted_homogeneous_monic_relation : Multiset.card d.toMultiset ≤ g := by
    rw [Finsupp.card_toMultiset]
    exact (le_totalDegree hd).trans hP.1
  have hc : (P.coeff d).natAbs ≤ 2 ^ g :=
    (Finset.single_le_sum (f := fun a => (P.coeff a).natAbs) (fun _ _ => Nat.zero_le _) hd).trans hP.2
  rw [height_bound_prod, eq_intCast]
  exact alg_of_size_mul_1 hA (k := g + 1) (iterate_upper_bound_mono hG (by omega) (algebraic_size_int_cast hG E _ hc))
    (iterate_upper_bound_mono hG (by omega) (algebraic_size_multiset_product hA hG w hw _))

private lemma algebraic_size_det (hA : integral_subfield_condition_1 G) (hG : Num_100 G) {E : FinitelyIndexedField} {g : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι E.K) (hcard : Fintype.card ι ≤ g) (hM : ∀ i j, Alg_102 g E.y (M i j)) :
    Alg_102 (G^[g + 2 + g.factorial] g) E.y M.det := by
  rw [Matrix.det_apply']
  refine iterate_upper_bound_mono hG ?_ (algebraic_size_finset_sum hA hG (T := g + 2) (by omega) _ _ fun σ _ => ?_)
  · rw [Finset.card_univ, Fintype.card_perm]
    exact Nat.add_le_add_left (Nat.factorial_le hcard) _
  · have hs : ((Equiv.Perm.sign σ : ℤ)).natAbs ≤ 2 ^ g := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h, Nat.one_le_two_pow]
    rw [Finset.prod_eq_multiset_prod]
    refine alg_of_size_mul_1 hA (k := g + 1) (iterate_upper_bound_mono hG (by omega) (algebraic_size_int_cast hG E _ hs))
      (iterate_upper_bound_mono hG ?_ (algebraic_size_multiset_product hA hG (fun i => M (σ i) i) (fun i => hM _ _) _))
    show Finset.univ.card + 1 ≤ g + 1
    rw [Finset.card_univ]
    omega

private lemma period_series_relation (hG : Num_100 G) (g : ℕ) : g + 4 + 2 ^ g ≤ G^[99] g ∧ g + 2 + g.factorial ≤ G^[99] g := by
  have h2 : G (G g) ≤ G^[99] g := iterate_mono_of_prime_power_window hG (k := 2) (by norm_num) g
  have h1 := add_two_le_majorant_1 hG (G g)
  have h0 := hG.2 g
  have hq : (g + 2) ^ (g + 2) = (g + 2) ^ g * (g + 2) ^ 2 := pow_add _ _ _
  have hp : 2 ^ g ≤ (g + 2) ^ g := Nat.pow_le_pow_left (by omega) _
  have hf : g.factorial ≤ (g + 2) ^ g := (Nat.factorial_le_pow g).trans (Nat.pow_le_pow_left (by omega) _)
  have hg := Nat.lt_two_pow_self (n := g)
  have hB : 1 ≤ (g + 2) ^ g := Nat.one_le_pow _ _ (by omega)
  have val_151 : (g + 2) ^ 2 ≤ (g + 2) ^ g * (g + 2) ^ 2 := Nat.le_mul_of_pos_left _ hB
  have valuation_condition_of_analytic_hypotheses : (g + 2) ^ g * 4 ≤ (g + 2) ^ g * (g + 2) ^ 2 := Nat.mul_le_mul_left _ (by nlinarith)
  generalize (g + 2) ^ g * (g + 2) ^ 2 = U at *
  generalize (g + 2) ^ g = B at *
  generalize 2 ^ g = T at *
  constructor <;> nlinarith

theorem integral_extension_property_3 : intermediate_field_integrality_condition_1 := by
  intro G G' blo_104 hA
  have hG : Num_100 G := blo_104.1
  have hfin : ∀ {E : FinitelyIndexedField} {g k : ℕ} {x : E.K}, k ≤ G^[99] g → Alg_102 (G^[k] g) E.y x →
      Alg_102 (G' g) E.y x :=
    fun hk hx => alg_111 ((iterate_mono_of_prime_power_window hG hk _).trans (blo_104.2 _)) hx
  intro E g ι
  constructor
  · rintro w x hw ⟨a, b, ha, hb, analytic_polynomial_condition_of_special_linear, hab⟩
    have hx : x = aeval w a * (aeval w b)⁻¹ := by
      rw [← hab, mul_comm, ← mul_assoc, inv_mul_cancel₀ analytic_polynomial_condition_of_special_linear, one_mul]
    rw [hx]
    refine hfin (k := g + 2 + 2 ^ g + 2) (by have := (period_series_relation hG g).1; omega) ?_
    exact alg_of_size_mul_1 hA (iterate_upper_bound_mono hG (by omega) (algebraic_size_polynomial_eval hA hG w hw a ha))
      (algebraic_size_inv hA (algebraic_size_polynomial_eval hA hG w hw b hb))
  · intro _ _ M hcard hM
    exact hfin (period_series_relation hG g).2 (algebraic_size_det hA hG M hcard hM)

end Pol_100
end w_arith.V.EffectiveForm_1
