module
public import P.DifferentialPointConfiguration_M63776
import P.Jump_M35996
import P.EffectiveFormBoundMono_M06258

@[expose] public section

noncomputable section
namespace w_arith.V.EffectiveHeightBounds.HeightTransfer_1
open MvPolynomial w_arith.V.EffectiveForm_1
open Fintype (card)

private theorem alg_111 {g g' : ℕ} {τ K : Type} [CommRing K] {y : τ → K} {x : K} (h : g ≤ g')
    (hx : Alg_102 g y x) : Alg_102 g' y x := by
  obtain ⟨H, hH, hb, he⟩ := hx
  exact ⟨H, hH, bombieri_lang_height_conjecture_1.effective_form_bound_mono h hb, he⟩

private theorem zero_alg_of_size {τ K : Type} [CommRing K] (y : τ → K) : Alg_102 1 y 0 :=
  ⟨X none, X_ne_zero _, bombieri_lang_height_conjecture_1.degree_coeff_bound_variable _, by simp⟩

private theorem exists_approximate_root {K : Type} [Field K] [CharZero K] {P : Polynomial K} {x : K} (hP : P ≠ 0)
    (hx : P.eval x = 0) : ∃ n, (Polynomial.derivative^[n] P).eval x = 0 ∧
      (Polynomial.derivative (Polynomial.derivative^[n] P)).eval x ≠ 0 := by
  have hm : 0 < P.rootMultiplicity x := (Polynomial.rootMultiplicity_pos hP).2 hx
  obtain ⟨n, hn⟩ : ∃ n, P.rootMultiplicity x = n + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hm).symm⟩
  refine ⟨n, Polynomial.isRoot_iterate_derivative_of_lt_rootMultiplicity (by omega), ?_⟩
  have h := Polynomial.eval_iterate_derivative_rootMultiplicity (p := P) (t := x)
  have h0 := Polynomial.eval_divByMonic_pow_rootMultiplicity_ne_zero x hP
  rw [hn, Function.iterate_succ_apply'] at h
  rw [hn] at h0
  rw [h, nsmul_eq_mul]
  exact mul_ne_zero (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)) h0

private theorem size_iterated_derivative_coeff {G : ℕ → ℕ} (hG : Num_100 G) (hA : Pol_100.integral_subfield_condition_1 G) (E : FinitelyIndexedField) {g : ℕ}
    {P : Polynomial E.K} (hd : P.natDegree ≤ g) (hc : ∀ j, Alg_102 g E.y (P.coeff j)) (n k : ℕ) :
    Alg_102 (G^[3] g) E.y ((Polynomial.derivative^[n] P).coeff k) := by
  rw [Polynomial.coeff_iterate_derivative, nsmul_eq_mul]
  by_cases hk : k + n ≤ g
  · have hc₁ : Alg_102 (G g) E.y (P.coeff (k + n)) := alg_111 (hG.le_iterate_of_growth 1 g) (hc _)
    have hc₂ : Alg_102 (G (G g)) E.y (P.coeff (k + n)) := alg_111 (hG.le_iterate_of_growth 2 g) (hc _)
    have hb : (((k + n).descFactorial n : ℕ) : ℤ).natAbs ≤ 2 ^ G g := by
      rw [Int.natAbs_natCast]
      calc (k + n).descFactorial n ≤ (k + n) ^ n := Nat.descFactorial_le_pow _ _
        _ ≤ (g + 2) ^ (g + 2) :=
          (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
        _ ≤ G g := hG.2 g
        _ ≤ 2 ^ G g := Nat.lt_two_pow_self.le
    have h₁ := (hA E (G g) _ _ hc₁ hc₁).2.2.2.2.2 _ hb
    have h₂ := (hA E (G (G g)) _ _ h₁ hc₂).2.1
    rw [Int.cast_natCast] at h₂
    exact h₂
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
    exact alg_111 (by have := hG.add_le_iterate_succ_of_le_iterate_2 3 g; omega) (zero_alg_of_size _)

private abbrev pointed_extension_family (τ : Type) (g : ℕ) : Type := τ ⊕ (Fin (g + 1) ⊕ Unit)

private def bidegree_relation_polynomial {τ : Type} {g : ℕ} (k : Fin (g + 1)) (o : Option τ) : pointed_extension_family τ g :=
  o.elim (Sum.inr (Sum.inl k)) Sum.inl

private def equations {τ : Type} (g : ℕ) (R : Fin (g + 1) → MvPolynomial (Option τ) ℤ) :
    pointed_extension_family τ g → MvPolynomial (pointed_extension_family τ g) ℤ :=
  Sum.elim (fun _ => 0) (Sum.elim (fun k => rename (bidegree_relation_polynomial k) (R k))
    fun _ => ∑ k : Fin (g + 1), X (Sum.inr (Sum.inl k)) * X (Sum.inr (Sum.inr ())) ^ (k : ℕ))

private theorem pderiv_rename_eq_zero_1 {σ ι : Type} (f : σ → ι) (p : MvPolynomial σ ℤ) {l : ι}
    (hl : ∀ s, f s ≠ l) : pderiv l (rename f p) = 0 := by
  classical
  refine pderiv_eq_zero_of_notMem_vars fun h => ?_
  obtain ⟨s, -, hs⟩ := Finset.mem_image.1 (vars_rename f p h)
  exact hl s hs

private theorem pointed_extension_size_bound {K : Type} [Field K] [CharZero K] {τ : Type} [Fintype τ] {g : ℕ} (y : τ → K)
    (R : Fin (g + 1) → MvPolynomial (Option τ) ℤ) (Q : Polynomial K) (x : K) (pt : pointed_extension_family τ g → K)
    (hpy : ∀ t, pt (Sum.inl t) = y t) (hpq : ∀ k, pt (Sum.inr (Sum.inl k)) = Q.coeff k)
    (hpx : pt (Sum.inr (Sum.inr ())) = x) (h_loc_7783 : Q.natDegree < g + 1) (hQ : Q.eval x = 0)
    (hQ' : (Polynomial.derivative Q).eval x ≠ 0)
    (hlo_118 : ∀ k : Fin (g + 1), aeval (fun o : Option τ => o.elim (Q.coeff k) y) (R k) = 0)
    (hR1 : ∀ k : Fin (g + 1), aeval (fun o : Option τ => o.elim (Q.coeff k) y) (pderiv none (R k)) ≠ 0) :
    polynomial_coordinate_family_condition (Finset.univ.map Function.Embedding.inl) (equations g R) pt := by
  classical
  have hcomp : ∀ k, pt ∘ bidegree_relation_polynomial k = fun o : Option τ => o.elim (Q.coeff k) y := fun k => by
    funext o; cases o <;> simp [bidegree_relation_polynomial, hpq, hpy]
  have hinj : ∀ k : Fin (g + 1), Function.Injective (bidegree_relation_polynomial (τ := τ) k) := fun k a b h => by
    cases a <;> cases b <;> simp_all [bidegree_relation_polynomial]
  have hsum : aeval pt (∑ k : Fin (g + 1), X (Sum.inr (Sum.inl k)) * X (Sum.inr (Sum.inr ())) ^ (k : ℕ) :
      MvPolynomial (pointed_extension_family τ g) ℤ) = Q.eval x := by
    rw [Polynomial.eval_eq_sum_range' h_loc_7783, ← Fin.sum_univ_eq_sum_range]
    simp [hpq, hpx]
  have has_deriv_at_radial_eval : aeval pt (pderiv (Sum.inr (Sum.inr ())) (∑ k : Fin (g + 1), X (Sum.inr (Sum.inl k)) *
      X (Sum.inr (Sum.inr ())) ^ (k : ℕ) : MvPolynomial (pointed_extension_family τ g) ℤ)) = (Polynomial.derivative Q).eval x := by
    rw [Polynomial.derivative_eval, Polynomial.sum_over_range' _ (by simp) _ h_loc_7783, ← Fin.sum_univ_eq_sum_range]
    simp [Derivation.leibniz, Derivation.leibniz_pow, hpq, hpx]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  refine ⟨fun i hi => ?_, fun v wed_100 hd => ?_⟩
  · rcases i with t | k | u
    · exact absurd (by simp) hi
    · simp only [equations, Sum.elim_inr, Sum.elim_inl, aeval_rename, hcomp]
      exact hlo_118 k
    · simp only [equations, Sum.elim_inr]
      rw [hsum]
      exact hQ
  · have hT : ∀ t, v (Sum.inl t) = 0 := fun t => wed_100 _ (by simp)
    have hc : ∀ k, v (Sum.inr (Sum.inl k)) = 0 := by
      intro k
      have h := hd (Sum.inr (Sum.inl k)) (by simp)
      rw [Finset.sum_eq_single (Sum.inr (Sum.inl k))] at h
      · simp only [equations, Sum.elim_inr, Sum.elim_inl] at h
        rw [show (Sum.inr (Sum.inl k) : pointed_extension_family τ g) = bidegree_relation_polynomial k none from rfl, pderiv_rename (hinj k),
          aeval_rename, hcomp] at h
        exact (mul_eq_zero.1 h).resolve_right (hR1 k)
      · intro l _ hl
        rcases l with t | k' | u
        · simp [hT t]
        · have hk : k' ≠ k := fun h => hl (by rw [h])
          simp only [equations, Sum.elim_inr, Sum.elim_inl]
          rw [pderiv_rename_eq_zero_1 _ _ fun s => by cases s <;> simp [bidegree_relation_polynomial, Ne.symm hk], map_zero, mul_zero]
        · simp only [equations, Sum.elim_inr, Sum.elim_inl]
          rw [pderiv_rename_eq_zero_1 _ _ fun s => by cases s <;> simp [bidegree_relation_polynomial], map_zero, mul_zero]
      · simp
    have hx : v (Sum.inr (Sum.inr ())) = 0 := by
      have h := hd (Sum.inr (Sum.inr ())) (by simp)
      rw [Finset.sum_eq_single (Sum.inr (Sum.inr ()))] at h
      · simp only [equations, Sum.elim_inr] at h
        rw [has_deriv_at_radial_eval] at h
        exact (mul_eq_zero.1 h).resolve_right hQ'
      · intro l _ hl
        rcases l with t | k | u
        · simp [hT t]
        · simp [hc k]
        · exact absurd rfl hl
      · simp
    funext l
    rcases l with t | k | u
    · exact hT t
    · exact hc k
    · exact hx

private theorem alg_of_size_reindex_inl {K τ β : Type} [CommRing K] [Fintype τ] {a : ℕ} (p : τ ⊕ β → K) (x : K)
    (h : Alg_102 a (fun t : (Finset.univ.map Function.Embedding.inl : Finset (τ ⊕ β)) => p t) x) :
    Alg_102 a (p ∘ Sum.inl) x := by
  classical
  obtain ⟨H, hH, hb, he⟩ := h
  let e : τ ≃ (Finset.univ.map Function.Embedding.inl : Finset (τ ⊕ β)) :=
    Equiv.ofBijective (fun t => ⟨Sum.inl t, by simp⟩) ⟨fun a b h => by simpa using h, fun ⟨i, hi⟩ => by
      obtain ⟨t, -, rfl⟩ := Finset.mem_map.1 hi
      exact ⟨t, rfl⟩⟩
  refine ⟨rename (Option.map e.symm) H, fun h0 => hH ?_, bombieri_lang_height_conjecture_1.bounded_rename_of_le hb _, ?_⟩
  · exact rename_injective _ (Option.map_injective e.symm.injective) (h0.trans (map_zero _).symm)
  · rw [aeval_rename]
    have hf : ((fun o : Option τ => o.elim x (p ∘ Sum.inl)) ∘ Option.map e.symm) =
        fun o => o.elim x fun t => p t := by
      funext o
      cases o with
      | none => rfl
      | some t => exact congrArg p (congrArg Subtype.val (e.apply_symm_apply t))
    rw [hf]
    exact he

theorem absolute_value_comparison_of_theta_locus : number_field_absolute_value_comparison_1 := by
  intro G G' hL hS E g P x hτ hP hd hc hx
  classical
  obtain ⟨hA, -, -, -, -, -, h_loc_23357, -, -, h_mem_1411, -, -⟩ := hS
  have hG : Num_100 G := hL.1
  obtain ⟨n, hQ, hQ'⟩ := exists_approximate_root hP hx
  have h_loc_7783 : (Polynomial.derivative^[n] P).natDegree < g + 1 := by
    have := Polynomial.natDegree_iterate_derivative P n
    omega
  have hq := size_iterated_derivative_coeff hG hA E hd hc n
  generalize Polynomial.derivative^[n] P = Q at hQ hQ' h_loc_7783 hq
  choose R hRb hlo_118 hR1 using fun k : Fin (g + 1) => h_loc_23357 E _ _ (hq k)
  have h4 : ∀ b, G (G^[3] b) = G^[4] b := fun b => (Function.iterate_succ_apply' G 3 b).symm
  have hcard : card (pointed_extension_family E.τ g) ≤ G^[4] g := by
    have h1 : g + 1 ≤ G^[1] g := hG.add_le_iterate_succ_of_le_iterate_2 1 g
    have h2 := hG.up (hG.lev_100 h1 h1) (show 2 ≤ 4 by norm_num)
    simp only [pointed_extension_family, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
    omega
  have noe_100 : ∀ i ∉ (Finset.univ.map Function.Embedding.inl : Finset (pointed_extension_family E.τ g)),
      Bounded_1 (G^[4] g) (equations g R i) := by
    intro i hi
    rcases i with t | k | u
    · exact absurd (by simp) hi
    · exact bombieri_lang_height_conjecture_1.bounded_rename_of_le (bombieri_lang_height_conjecture_1.effective_form_bound_mono (h4 g).le (hRb k)) _
    · have h_loc_5629 : ∀ k ∈ (Finset.univ : Finset (Fin (g + 1))), Bounded_1 (g + 1)
          (X (Sum.inr (Sum.inl k)) * X (Sum.inr (Sum.inr ())) ^ (k : ℕ) : MvPolynomial (pointed_extension_family E.τ g) ℤ) :=
        fun k _ => bombieri_lang_height_conjecture_1.effective_form_bound_mono (by have := k.2; omega)
          (bombieri_lang_height_conjecture_1.mv_polynomial_mul_bounded_add (bombieri_lang_height_conjecture_1.degree_coeff_bound_variable _) (bombieri_lang_height_conjecture_1.bounded_pow_1 (bombieri_lang_height_conjecture_1.degree_coeff_bound_variable _) k))
      have hs := bombieri_lang_height_conjecture_1.bounded_sum_of_card_le_pow_two _ _ h_loc_5629
      rw [Finset.card_univ, Fintype.card_fin] at hs
      refine bombieri_lang_height_conjecture_1.effective_form_bound_mono ?_ hs
      have h1 : g + 1 ≤ G^[1] g := hG.add_le_iterate_succ_of_le_iterate_2 1 g
      exact hG.up (hG.lev_100 h1 h1) (show 2 ≤ 4 by norm_num)
  have hE := h_mem_1411 (G^[4] g) (pointed_extension_family E.τ g) E.K (Finset.univ.map Function.Embedding.inl) (equations g R)
    (Sum.elim E.y (Sum.elim (fun k : Fin (g + 1) => Q.coeff k) fun _ => x)) hcard noe_100
    (pointed_extension_size_bound E.y R Q x _ (fun _ => rfl) (fun _ => rfl) rfl h_loc_7783 hQ hQ' hlo_118 hR1) (Sum.inr (Sum.inr ()))
  have hy := alg_of_size_reindex_inl _ x hE
  refine alg_111 ?_ hy
  exact hL.le (Function.iterate_succ_apply' G 4 g).ge (by norm_num)

end w_arith.V.EffectiveHeightBounds.HeightTransfer_1
