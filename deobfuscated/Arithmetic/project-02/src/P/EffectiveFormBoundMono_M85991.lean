module
public import P.ExistsSectionDerivativeMatrix_M93135
public import P.BombieriLangHeightConjectureHolds_M88644
public import P.Jump_M35996

@[expose] public section

noncomputable section

namespace w_arith.scalar_extension_condition_1.EffectiveForm_1
open MvPolynomial w_arith.V.EffectiveForm_1
open Fintype (card)

section Laws
variable {σ τ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ}

private theorem effective_form_bound_mono (h : g ≤ g') (hP : Bounded_1 g P) : Bounded_1 g' P :=
  (bombieri_lang_height_conjecture_holds_1 σ σ g g' P P).1 h hP

private theorem bounded_zero_1 : Bounded_1 g (0 : MvPolynomial σ ℤ) :=
  (bombieri_lang_height_conjecture_holds_1 σ σ g g 0 0).2.1

private theorem bounded_of_variable_or_constant : Bounded_1 g (1 : MvPolynomial σ ℤ) := by
  simpa using (bombieri_lang_height_conjecture_holds_1 σ σ g g 0 0).2.2.2.1 1 Nat.one_le_two_pow

private theorem degree_coeff_bound_variable (hg : 1 ≤ g) (i : σ) : Bounded_1 g (X i : MvPolynomial σ ℤ) :=
  effective_form_bound_mono hg ((bombieri_lang_height_conjecture_holds_1 σ σ g g 0 0).2.2.1 i)

private theorem bounded_neg (hP : Bounded_1 g P) : Bounded_1 g (-P) :=
  (bombieri_lang_height_conjecture_holds_1 σ σ g g P P).2.2.2.2.1 hP

private theorem mv_polynomial_mul_bounded_add (hP : Bounded_1 g P) (hQ : Bounded_1 g' Q) : Bounded_1 (g + g') (P * Q) :=
  (bombieri_lang_height_conjecture_holds_1 σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

private theorem bounded_pow_1 (hP : Bounded_1 g P) (k : ℕ) : Bounded_1 (k * g) (P ^ k) :=
  (bombieri_lang_height_conjecture_holds_1 σ σ g g P P).2.2.2.2.2.2.2.1 hP k

private theorem bounded_rename_of_le (f : σ → τ) (hP : Bounded_1 g P) : Bounded_1 g (rename f P) :=
  (bombieri_lang_height_conjecture_holds_1 σ τ g g P P).2.2.2.2.2.2.2.2.2.1 hP f

private theorem degree_height_aeval_le (hP : Bounded_1 g P) (f : σ → MvPolynomial τ ℤ)
    (hf : ∀ i, Bounded_1 g' (f i)) : Bounded_1 (g + g * g') (aeval f P) :=
  (bombieri_lang_height_conjecture_holds_1 σ τ g g' P P).2.2.2.2.2.2.2.2.2.2.2.1 hP f hf

private theorem bounded_sum_of_card_le_pow_two (s : Finset τ) (f : τ → MvPolynomial σ ℤ)
    (hf : ∀ i ∈ s, Bounded_1 g (f i)) : Bounded_1 (g + s.card) (∑ i ∈ s, f i) :=
  ((bombieri_lang_height_conjecture_holds_1 σ τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 s f hf).1

private theorem bounded_finset_prod (s : Finset τ) (f : τ → MvPolynomial σ ℤ)
    (hf : ∀ i ∈ s, Bounded_1 g (f i)) : Bounded_1 (s.card * g) (∏ i ∈ s, f i) :=
  ((bombieri_lang_height_conjecture_holds_1 σ τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 s f hf).2

end Laws

section h_arg_3523
variable {σ τ : Type}

private theorem height_polynomial_bound_derivative {b : ℕ} {ν : Polynomial (MvPolynomial σ ℤ)}
    (h : height_polynomial_bound b ν) : height_polynomial_bound (2 * b) (Polynomial.derivative ν) := by
  refine ⟨(Polynomial.natDegree_derivative_le ν).trans (by have := h.1; omega), fun k => ?_⟩
  rw [Polynomial.coeff_derivative]
  by_cases hk : k + 1 ≤ ν.natDegree
  · have hC : Bounded_1 b (C ((k + 1 : ℕ) : ℤ) : MvPolynomial σ ℤ) :=
      (bombieri_lang_height_conjecture_holds_1 σ σ b b 0 0).2.2.2.1 _ (by
        rw [Int.natAbs_natCast]; exact (hk.trans h.1).trans Nat.lt_two_pow_self.le)
    simpa [two_mul] using mv_polynomial_mul_bounded_add (h.2 (k + 1)) hC
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
    exact bounded_zero_1

private theorem height_bound_x_sub_constant {b : ℕ} {r : MvPolynomial σ ℤ} (hb : 1 ≤ b) (hr : Bounded_1 b r) :
    height_polynomial_bound b (Polynomial.X - Polynomial.C r) := by
  refine ⟨(Polynomial.natDegree_X_sub_C_le r).trans hb, fun k => ?_⟩
  rcases k with _ | _ | k
  · simpa using bounded_neg hr
  · simpa using (bounded_of_variable_or_constant : Bounded_1 b (1 : MvPolynomial σ ℤ))
  · simpa [Polynomial.coeff_X, Polynomial.coeff_C] using
      (bounded_zero_1 : Bounded_1 b (0 : MvPolynomial σ ℤ))

private theorem nested_polynomial_eval_bound {ι : Type} {b : ℕ} {ν : Polynomial (MvPolynomial τ ℤ)}
    (hν : height_polynomial_bound b ν) {a : τ → MvPolynomial ι ℤ} (ha : ∀ i, Bounded_1 b (a i))
    {y : MvPolynomial ι ℤ} (hy : Bounded_1 b y) : Bounded_1 ((b + 2) ^ 3) (eval_nested_polynomial a y ν) := by
  unfold eval_nested_polynomial
  rw [Polynomial.eval₂_eq_sum_range]
  refine effective_form_bound_mono ?_ (bounded_sum_of_card_le_pow_two _ _ fun k hk =>
    effective_form_bound_mono (g' := b + b * b + b * b) ?_ (mv_polynomial_mul_bounded_add (degree_height_aeval_le (hν.2 k) a ha)
      (bounded_pow_1 hy k)))
  · have := hν.1
    simp only [Finset.card_range]
    nlinarith
  · have := (Finset.mem_range.1 hk).trans_le (Nat.succ_le_succ hν.1)
    have : k * b ≤ b * b := Nat.mul_le_mul_right b (by omega)
    omega

private theorem eval_adjoined_variable_eq_map_eval {ι R : Type} [CommRing R] (x : ι → R) (a : τ → MvPolynomial ι ℤ)
    (y : MvPolynomial ι ℤ) (ν : Polynomial (MvPolynomial τ ℤ)) :
    aeval x (eval_nested_polynomial a y ν) = eval_nested_polynomial (fun i => aeval x (a i)) (aeval x y) ν := by
  unfold eval_nested_polynomial
  rw [← AlgHom.coe_toRingHom, Polynomial.hom_eval₂]
  congr 1
  ext <;> simp

private theorem eval_nested_x_pow_mul {R : Type} [CommRing R] (w : τ → R) (z : R) (r : ℕ)
    (χ : Polynomial (MvPolynomial τ ℤ)) :
    eval_nested_polynomial w z (Polynomial.X ^ r * χ) = z ^ r * eval_nested_polynomial w z χ := by
  simp [eval_nested_polynomial]

private theorem exists_factor_lowest_power {R : Type} [CommRing R] [IsDomain R] (p : Polynomial R)
    (hp : p ≠ 0) :
    ∃ p' : Polynomial R, p = Polynomial.X ^ p.natTrailingDegree * p' ∧ p'.coeff 0 ≠ 0 ∧
      p'.natDegree ≤ p.natDegree ∧ ∀ k, p'.coeff k = p.coeff (k + p.natTrailingDegree) := by
  set r := p.natTrailingDegree
  obtain ⟨p', hp'⟩ := Polynomial.X_pow_dvd_iff.2 fun d hd =>
    Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (p := p) hd
  have hc : ∀ k, p'.coeff k = p.coeff (k + r) := fun k => by
    rw [hp', Polynomial.coeff_X_pow_mul]
  have h0 : p' ≠ 0 := by rintro rfl; exact hp (by simpa using hp')
  refine ⟨p', hp', ?_, ?_, hc⟩
  · rw [hc, zero_add]
    exact Polynomial.trailingCoeff_nonzero_iff_nonzero.2 hp
  · conv_rhs => rw [hp']
    rw [Polynomial.natDegree_mul (pow_ne_zero _ Polynomial.X_ne_zero) h0]
    omega

end h_arg_3523

theorem fixed_degree_polynomial_transfer_holds : fixed_degree_polynomial_transfer := by
  intro G G' hG h_loc_11122 h_loc_23042 h_loc_15553 ι F _ _ _ _ g S D t T hι hS hD hSt h_loc_9617 scaled_root_bound
  classical
  set w : T → F := fun i => t i
  choose ν h_loc_16993 h_mem_1821 h_loc_23017 h_loc_23605 h_arg_1389 using fun l : {l // l ∉ T} => h_loc_23042 T F g w (t l) (scaled_root_bound l.1 l.2)
  have hlc : ∀ l, (ν l).leadingCoeff ≠ 0 := fun l h => h_loc_23017 l (by rw [h, map_zero])
  obtain ⟨s, hs, hsS⟩ := h_loc_15553 ι g hι
  set Q := s.filter (· ∈ S)
  have h_lt_508 : ∀ q, q ∈ S → q ∈ Q := fun q h => Finset.mem_filter.2 ⟨hsS q (hS q h), h⟩
  let split : ι → {l // l ∉ T} ⊕ T := fun l => if h : l ∈ T then .inr ⟨l, h⟩ else .inl ⟨l, h⟩
  have hsplit : ∀ {R : Type} (x : ι → R),
      Sum.elim (fun l : {l // l ∉ T} => x l) (fun i : T => x i) ∘ split = x := by
    intro R x; funext l; simp only [Function.comp, split]; split_ifs <;> rfl
  have h_le_7478 : g ≤ G g := (hG.1.weight_lt_of_boundary_bound g).le
  have hβ : card {l // l ∉ T} ≤ g := (Fintype.card_subtype_le _).trans hι
  choose χ e h_le_6613 h_arg_8333 h_loc_18004 using fun q : Q => h_loc_11122 T {l // l ∉ T} (G g) ν
    (Polynomial.X - Polynomial.C (rename split q.1)) (hβ.trans h_le_7478) (fun l => ⟨h_loc_16993 l, h_mem_1821 l⟩)
    (height_bound_x_sub_constant (by have := hG.1.weight_lt_of_boundary_bound g; omega)
      (effective_form_bound_mono h_le_7478 (bounded_rename_of_le split (hS q.1 (Finset.mem_filter.1 q.2).2))))
    (Polynomial.monic_X_sub_C _)
  have h_le_4882 : ∀ q, χ q ≠ 0 := fun q h => by
    have := h_arg_8333 q
    rw [h, Polynomial.leadingCoeff_zero] at this
    exact pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun l _ => hlc l) this.symm
  choose χ' h_loc_19576 h_le_2990 h_arg_10850 h_arg_14409 using fun q => exists_factor_lowest_power (χ q) (h_le_4882 q)
  by_cases hex : ∃ q, aeval w ((χ' q).coeff 0) = 0
  · obtain ⟨q, hq⟩ := hex
    refine .inr ⟨_, h_le_2990 q, effective_form_bound_mono (hG.le (i := 2) le_rfl (by norm_num)) ?_, hq⟩
    rw [h_arg_14409]
    exact (h_le_6613 q).2 _
  simp only [not_exists] at hex
  have hrel : ∀ {R : Type} [CommRing R] (x : ι → R) (l : {l // l ∉ T}),
      aeval x (eval_nested_polynomial (fun i : T => X i.1) (X l.1) (ν l)) =
        eval_nested_polynomial (fun i : T => x i) (x l) (ν l) :=
    fun x l => by rw [eval_adjoined_variable_eq_map_eval]; simp only [aeval_X]
  let f : Q → MvPolynomial ι ℤ := fun q => eval_nested_polynomial (fun i : T => X i.1) q.1 (χ' q)
  let h_loc_18361 : PolynomialEliminationData ι := ⟨T, ν, 0⟩
  refine .inl ⟨⟨T, ν, D * h_loc_18361.lead * h_loc_18361.exists_section_derivative_matrix * ∏ q, f q⟩, ?_, ?_⟩
  · have h_le_5658 : G g ≤ G' g := hG.le (i := 1) le_rfl (by norm_num)
    refine ⟨hG.le (i := 0) hι (by norm_num), fun l => ⟨(h_loc_16993 l).1.trans h_le_5658,
      fun k => effective_form_bound_mono h_le_5658 ((h_loc_16993 l).2 k)⟩, h_mem_1821, ?_, (dvd_mul_left _ _).mul_right _,
      ((dvd_mul_left _ _).mul_right _).mul_right _⟩
    have h1 : 1 ≤ 2 * G g := by have := hG.1.weight_lt_of_boundary_bound g; omega
    have h2 : g ≤ G (G g) := h_le_7478.trans (hG.1.weight_lt_of_boundary_bound _).le
    have hlead : Bounded_1 (card {l // l ∉ T} * G g) h_loc_18361.lead := by
      have := bounded_finset_prod Finset.univ _ fun l _ =>
        bounded_rename_of_le Subtype.val ((h_loc_16993 l).2 (ν l).natDegree)
      rwa [Finset.card_univ] at this
    have h_loc_2086 : Bounded_1 (card {l // l ∉ T} * (2 * G g + 2) ^ 3) h_loc_18361.exists_section_derivative_matrix := by
      have := bounded_finset_prod Finset.univ _ fun l _ =>
        nested_polynomial_eval_bound (height_polynomial_bound_derivative (h_loc_16993 l)) (fun i => degree_coeff_bound_variable (σ := ι) h1 i.1)
          (degree_coeff_bound_variable h1 l.1)
      rwa [Finset.card_univ] at this
    have height_bound_prod : Bounded_1 (Q.card * (G (G g) + 2) ^ 3) (∏ q, f q) := by
      have := bounded_finset_prod Finset.univ f fun q _ => nested_polynomial_eval_bound
        ⟨(h_arg_10850 q).trans (h_le_6613 q).1, fun k => by rw [h_arg_14409]; exact (h_le_6613 q).2 _⟩
        (fun i => degree_coeff_bound_variable (σ := ι) (by have := hG.1.weight_lt_of_boundary_bound (G g); omega) i.1)
        (effective_form_bound_mono h2 (hS q.1 (Finset.mem_filter.1 q.2).2))
      rwa [Finset.card_univ, Fintype.card_coe] at this
    refine effective_form_bound_mono (hG.le (i := 5) ?_ (by norm_num))
      (mv_polynomial_mul_bounded_add (mv_polynomial_mul_bounded_add (mv_polynomial_mul_bounded_add hD hlead) h_loc_2086) height_bound_prod)
    set K := G^[3] g
    have h_loc_21473 := hG.1.thousand_le_majorant g
    have hA : (2 * G g + 2) ^ 3 ≤ K := hG.1.pow_le_iterate_succ_of_prime_power_window (i := 2)
      (by have : G g + G g ≤ G^[2] g := hG.1.lev_100 (i := 1) le_rfl le_rfl; omega)
      (by omega)
    have hB : (G (G g) + 2) ^ 3 ≤ K := hG.1.pow_le_iterate_succ_of_prime_power_window (i := 2) le_rfl (by omega)
    have h_loc_8429 : g ≤ K := hG.1.le_iterate_of_growth 3 g
    have hGK : G g ≤ K := hG.1.iterate_le_size_add_mul (i := 1) (by norm_num) le_rfl
    have h_ne_zero_467 : Q.card ≤ K := (Finset.card_filter_le _ _).trans (hs.trans hGK)
    have h_le_7632 : 4 * (K * K) ≤ G^[5] g :=
      hG.1.mat_101 (hG.1.up (le_trans (by norm_num) h_loc_21473) (by norm_num)) (hG.1.mat_101 le_rfl le_rfl)
    have := Nat.le_mul_self K
    have := Nat.mul_le_mul (hβ.trans h_loc_8429) hGK
    have := Nat.mul_le_mul (hβ.trans h_loc_8429) hA
    have := Nat.mul_le_mul h_ne_zero_467 hB
    omega
  · refine ⟨?_, ?_, ((dvd_mul_right D _).mul_right _).mul_right _, ?_⟩
    · rintro _ ⟨l, rfl⟩
      exact (hrel t l).trans (h_loc_23605 l)
    · simp only [map_mul]
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero h_loc_9617 ?_) ?_) ?_
      · change aeval t (∏ l, rename Subtype.val (ν l).leadingCoeff) ≠ 0
        rw [map_prod]
        exact Finset.prod_ne_zero_iff.2 fun l _ => by rw [aeval_rename]; exact h_loc_23017 l
      · change aeval t (∏ l, eval_nested_polynomial (fun i : T => X i.1) (X l.1)
          (Polynomial.derivative (ν l))) ≠ 0
        rw [map_prod]
        exact Finset.prod_ne_zero_iff.2 fun l _ => by
          rw [eval_adjoined_variable_eq_map_eval]; simpa only [aeval_X] using h_arg_1389 l
      · rw [map_prod]
        refine Finset.prod_ne_zero_iff.2 fun q _ => ?_
        change aeval t (eval_nested_polynomial _ q.1 (χ' q)) ≠ 0
        rw [eval_adjoined_variable_eq_map_eval, hSt q.1 (Finset.mem_filter.1 q.2).2]
        simp only [aeval_X]
        rw [eval_nested_polynomial, Polynomial.eval₂_at_zero]
        exact hex q
    · intro R _ _ x hx hE q hq
      let q' : Q := ⟨q, h_lt_508 q hq⟩
      rw [map_mul, map_prod] at hE
      have hf := Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul hE) q' (Finset.mem_univ _)
      have hz := h_loc_18004 q' R (fun i : T => x i) (fun l => x l) (aeval x q)
        (fun l => (hrel x l).symm.trans (hx _ ⟨l, rfl⟩)) (by
          simp only [eval_nested_polynomial, AlgHom.toRingHom_eq_coe, Polynomial.eval₂_sub, Polynomial.eval₂_X,
            Polynomial.eval₂_C, RingHom.coe_coe, aeval_rename, hsplit]
          exact sub_self _)
      rw [h_loc_19576 q', eval_nested_x_pow_mul] at hz
      rw [eval_adjoined_variable_eq_map_eval] at hf
      simp only [aeval_X] at hf
      exact eq_zero_of_pow_eq_zero ((mul_eq_zero.1 hz).resolve_right hf)

end w_arith.scalar_extension_condition_1.EffectiveForm_1
