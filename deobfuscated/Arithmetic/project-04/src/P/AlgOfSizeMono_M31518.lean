module
public import P.InvariantSiegelFamily_M34407

@[expose] public section

namespace w_arith.V.EffectiveForm_1.Pol_100
open MvPolynomial

variable {E : FinitelyIndexedField} {G : ℕ → ℕ}

private theorem alg_111 {g g' : ℕ} {x : E.K} (h : g ≤ g') (hx : Alg_102 g E.y x) :
    Alg_102 g' E.y x := by
  obtain ⟨H, hH, hb, hx⟩ := hx
  exact ⟨H, hH, ⟨hb.1.trans h, hb.2.trans (Nat.pow_le_pow_right two_pos h)⟩, hx⟩

private theorem alg_of_size_one_of_nat_abs_le {g : ℕ} {m : ℤ} (hm : m.natAbs ≤ 2 ^ g) :
    Alg_102 (g + 1) E.y (m : E.K) := by
  classical
  set H : MvPolynomial (Option E.τ) ℤ := X none - C m
  refine ⟨H, fun h => ?_, ⟨?_, ?_⟩, by simp [H]⟩
  · have := congrArg (fun p => p.coeff (Finsupp.single none 1)) h
    rw [coeff_sub, coeff_X, coeff_C] at this
    simp [(Finsupp.single_ne_zero.mpr one_ne_zero).symm] at this
  · exact (totalDegree_sub _ _).trans (by rw [totalDegree_X, totalDegree_C]; omega)
  · calc ∑ a ∈ H.support, (H.coeff a).natAbs
        ≤ ∑ a ∈ {Finsupp.single none 1, 0}, (H.coeff a).natAbs := by
          refine Finset.sum_le_sum_of_subset ((support_sub _ _ _).trans ?_)
          rw [support_X, C_apply]
          exact Finset.union_subset (by simp) (support_monomial_subset.trans (by simp))
      _ = 1 + m.natAbs := by
          rw [Finset.sum_pair (Finsupp.single_ne_zero.mpr one_ne_zero)]
          rw [coeff_sub, coeff_sub, coeff_X, coeff_X, coeff_C, coeff_C]
          simp [(Finsupp.single_ne_zero.mpr one_ne_zero).symm]
      _ ≤ 2 ^ (g + 1) := by rw [pow_succ]; have := Nat.one_le_two_pow (n := g); omega

section ArithmeticHypotheses

variable (hG : ∀ b, b ≤ G b) (hA : integral_subfield_condition_1 G) (h : ℕ)
include hG

private theorem algebraic_size_iterate {n m : ℕ} {x : E.K} (hnm : n ≤ m)
    (hx : Alg_102 (G^[n] h) E.y x) : Alg_102 (G^[m] h) E.y x :=
  alg_111 (Function.monotone_iterate_of_id_le hG hnm h) hx

include hA

private theorem alg_of_size_add_mul {n n' m : ℕ} {a b : E.K} (hn : n ≤ m) (hn' : n' ≤ m)
    (ha : Alg_102 (G^[n] h) E.y a) (hb : Alg_102 (G^[n'] h) E.y b) :
    Alg_102 (G^[m + 1] h) E.y (a + b) ∧ Alg_102 (G^[m + 1] h) E.y (a * b) := by
  have := hA E _ a b (algebraic_size_iterate hG h hn ha) (algebraic_size_iterate hG h hn' hb)
  rw [Function.iterate_succ_apply']
  exact ⟨this.1, this.2.1⟩

private theorem algebraic_size_sum {ι : Type} (s : Finset ι) (f : ι → E.K) {k : ℕ}
    (h0 : Alg_102 h E.y 0) (hf : ∀ i ∈ s, Alg_102 (G^[k] h) E.y (f i)) :
    Alg_102 (G^[k + s.card] h) E.y (∑ i ∈ s, f i) := by
  induction s using Finset.cons_induction with
  | empty => exact algebraic_size_iterate hG h (Nat.zero_le _) h0
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.card_cons, ← add_assoc]
    exact (alg_of_size_add_mul hG hA h (Nat.le_add_right _ _) le_rfl (hf a (by simp))
      (ih fun i hi => hf i (by simp [hi]))).1

private theorem alg_of_size_finset_prod {ι : Type} (s : Finset ι) (f : ι → E.K) {k : ℕ}
    (h1 : Alg_102 h E.y 1) (hf : ∀ i ∈ s, Alg_102 (G^[k] h) E.y (f i)) :
    Alg_102 (G^[k + s.card] h) E.y (∏ i ∈ s, f i) := by
  induction s using Finset.cons_induction with
  | empty => exact algebraic_size_iterate hG h (Nat.zero_le _) h1
  | cons a s ha ih =>
    rw [Finset.prod_cons, Finset.card_cons, ← add_assoc]
    exact (alg_of_size_add_mul hG hA h (Nat.le_add_right _ _) le_rfl (hf a (by simp))
      (ih fun i hi => hf i (by simp [hi]))).2

private theorem alg_of_size_normalized_eval {ι : Type} {g : ℕ} (w : ι → E.K) {P : MvPolynomial ι ℤ}
    (hP : Bounded_1 g P) (hw : ∀ l, Alg_102 h E.y (w l))
    (hc : ∀ m : ℤ, m.natAbs ≤ 2 ^ g → Alg_102 h E.y (m : E.K)) :
    Alg_102 (G^[2 * g + 1 + 2 ^ g] h) E.y (aeval w P) := by
  have h1 : Alg_102 h E.y 1 := by exact_mod_cast hc 1 (by simp [Nat.one_le_two_pow])
  have hcard : P.support.card ≤ 2 ^ g := by
    refine le_trans ?_ hP.2
    rw [Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum fun d hd => Int.natAbs_pos.mpr (mem_support_iff.mp hd)
  rw [aeval_def, eval₂_eq]
  refine algebraic_size_iterate hG h (n := 2 * g + 1 + P.support.card) (by omega)
    (algebraic_size_sum hG hA h _ _ (by exact_mod_cast hc 0 (by simp)) fun d hd => ?_)
  have exists_weighted_homogeneous_monic_relation : (d.sum fun _ e => e) ≤ g := (le_totalDegree hd).trans hP.1
  have hsupp : d.support.card ≤ g := by
    refine le_trans ?_ exists_weighted_homogeneous_monic_relation
    rw [Finset.card_eq_sum_ones, Finsupp.sum]
    exact Finset.sum_le_sum fun l hl => Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hl)
  have ten_101 : ∀ l ∈ d.support, Alg_102 (G^[g] h) E.y (w l ^ d l) := fun l hl => by
    have hl : d l ≤ g := (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hl).trans exists_weighted_homogeneous_monic_relation
    simpa using algebraic_size_iterate hG h (by simpa using hl)
      (alg_of_size_finset_prod hG hA h (Finset.range (d l)) (fun _ => w l) (k := 0) h1
        fun _ _ => by simpa using hw l)
  have hcoeff : Alg_102 (G^[0] h) E.y (algebraMap ℤ E.K (P.coeff d)) := by
    simpa using hc _
      ((Finset.single_le_sum (fun a _ => Nat.zero_le (P.coeff a).natAbs) hd).trans hP.2)
  exact (alg_of_size_add_mul hG hA h (m := 2 * g) (Nat.zero_le _) (by omega) hcoeff
    (alg_of_size_finset_prod hG hA h _ _ h1 ten_101)).2

end ArithmeticHypotheses

private theorem iterate_le_majorant {G' : ℕ → ℕ} (blo_104 : theta_locus_at 1 G G') {g n : ℕ}
    (hn : n ≤ (g + 2) ^ (g + 2) + 1) : G^[n] g ≤ G' g := by
  have hlt : ∀ b, b + 2 ≤ G b := fun b => (Nat.le_self_pow (by omega) (b + 2)).trans (blo_104.1.2 b)
  have hG : id ≤ G := fun b => by have := hlt b; simp only [id]; omega
  have h_loc_21002 : n ≤ G^[99] g := calc
    n ≤ G g + 1 := hn.trans (by have := blo_104.1.2 g; omega)
    _ ≤ G^[2] g := by have := hlt (G g); simp only [Function.iterate_succ_apply',
        Function.iterate_zero_apply]; omega
    _ ≤ G^[99] g := Function.monotone_iterate_of_id_le hG (by norm_num) g
  exact (Function.monotone_iterate_of_id_le hG h_loc_21002 g).trans (blo_104.2 g)

private theorem genus_power_bound {g n : ℕ} (hn : n ≤ (g + 2) ^ g) :
    2 * g + 3 + n ≤ (g + 2) ^ (g + 2) := by
  have h1 : 1 ≤ (g + 2) ^ g := Nat.one_le_pow _ _ (by omega)
  have h2 : (g + 2) ^ g * (2 * g + 4) ≤ (g + 2) ^ g * (g + 2) ^ 2 :=
    Nat.mul_le_mul_left _ (by nlinarith)
  rw [pow_add]
  nlinarith

theorem integral_extension_property_3 : intermediate_field_integrality_condition_1 := by
  intro G G' blo_104 hA E g ι
  have hlt : ∀ b, b + 2 ≤ G b := fun b => (Nat.le_self_pow (by omega) (b + 2)).trans (blo_104.1.2 b)
  have hG : ∀ b, b ≤ G b := fun b => by have := hlt b; omega
  have hc : ∀ m : ℤ, m.natAbs ≤ 2 ^ g → Alg_102 (G g) E.y (m : E.K) := fun m hm =>
    alg_111 (by have := hlt g; omega) (alg_of_size_one_of_nat_abs_le hm)
  have hlift : ∀ x : E.K, Alg_102 g E.y x → Alg_102 (G^[0] (G g)) E.y x :=
    fun x hx => alg_111 (hG g) hx
  have hfin : ∀ (n : ℕ) (x : E.K), n + 1 ≤ (g + 2) ^ (g + 2) + 1 →
      Alg_102 (G^[n] (G g)) E.y x → Alg_102 (G' g) E.y x := fun n x hn hx =>
    alg_111 (by rw [← Function.iterate_succ_apply]; exact iterate_le_majorant blo_104 hn) hx
  have hp : 1 ≤ 2 ^ g := Nat.one_le_two_pow
  refine ⟨fun w x hw ⟨a, b, ha, hb, analytic_polynomial_condition_of_special_linear, hx⟩ => ?_, fun M hcard hM => ?_⟩
  · have hva := alg_of_size_normalized_eval hG hA (G g) w ha (fun l => hlift _ (hw l)) hc
    have hvb := alg_of_size_normalized_eval hG hA (G g) w hb (fun l => hlift _ (hw l)) hc
    have hinv : Alg_102 (G^[2 * g + 1 + 2 ^ g + 1] (G g)) E.y (aeval w b)⁻¹ := by
      rw [Function.iterate_succ_apply']
      exact (hA E _ _ _ hvb hvb).2.2.2.1
    have hx' : x = aeval w a * (aeval w b)⁻¹ := by
      rw [← div_eq_mul_inv]
      exact eq_div_of_mul_eq analytic_polynomial_condition_of_special_linear (by rw [mul_comm, hx])
    rw [hx']
    refine hfin _ _ ?_ (alg_of_size_add_mul hG hA (G g) (Nat.le_succ _) le_rfl hva hinv).2
    have := genus_power_bound (Nat.pow_le_pow_left (show 2 ≤ g + 2 by omega) g)
    omega
  · have height_bound_prod : ∀ σ : Equiv.Perm ι, Alg_102 (G^[g] (G g)) E.y (∏ i, M (σ i) i) := fun σ =>
      algebraic_size_iterate hG (G g) (by simpa using hcard)
        (alg_of_size_finset_prod hG hA (G g) _ _ (k := 0) (by exact_mod_cast hc 1 (by simp [hp]))
          fun i _ => hlift _ (hM _ _))
    have h_loc_25190 : ∀ σ : Equiv.Perm ι, Alg_102 (G^[0] (G g)) E.y ((σ.sign : ℤ) : E.K) :=
      fun σ => hc _ (by simp [hp])
    rw [Matrix.det_apply']
    have hfac : (Fintype.card ι).factorial ≤ (g + 2) ^ g :=
      (Nat.factorial_le hcard).trans
        ((Nat.factorial_le_pow g).trans (Nat.pow_le_pow_left (by omega) g))
    refine hfin (g + 1 + (Fintype.card ι).factorial) _ ?_ ?_
    · have := genus_power_bound hfac
      omega
    · simpa [Fintype.card_perm] using algebraic_size_sum hG hA (G g) Finset.univ _
        (by exact_mod_cast hc 0 (by simp)) fun σ _ =>
          (alg_of_size_add_mul hG hA (G g) (Nat.zero_le g) le_rfl (h_loc_25190 σ) (height_bound_prod σ)).2

end w_arith.V.EffectiveForm_1.Pol_100
