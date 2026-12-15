module
public import P.NatAbsCoeffLe_M64009
public import P.ExistsMonicPolynomialFactor_M27436
public import P.AlgOfSizeMono_M19482
public import P.Jump_M35996

@[expose] public section

noncomputable section

namespace w_arith.number_field_absolute_value_condition_33
open MvPolynomial w_arith.V.EffectiveForm_1

section CommonModulusApproximation_1
variable {σ : Type}

theorem effective_form_bounded_mono_1 {g g' : ℕ} (h : g ≤ g') {P : MvPolynomial σ ℤ} (hP : Bounded_1 g P) :
    Bounded_1 g' P :=
  (bombieri_lang_height_conjecture_holds_1 σ σ g g' P 0).1 h hP

theorem bounded_constant_polynomial_1 {g : ℕ} (m : ℤ) (hm : m.natAbs ≤ 2 ^ g) : Bounded_1 g (C m : MvPolynomial σ ℤ) :=
  (bombieri_lang_height_conjecture_holds_1 σ σ g g 0 0).2.2.2.1 m hm

theorem bounded_mul_of_bounded_1 {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded_1 g P) (hQ : Bounded_1 g' Q) :
    Bounded_1 (g + g') (P * Q) :=
  (bombieri_lang_height_conjecture_holds_1 σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

theorem mv_polynomial_bounded_pow {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded_1 g P) (k : ℕ) :
    Bounded_1 (k * g) (P ^ k) :=
  (bombieri_lang_height_conjecture_holds_1 σ σ g g P P).2.2.2.2.2.2.2.1 hP k

theorem bounded_sum_and_prod_1 {τ : Type} {g : ℕ} (s : Finset τ) (f : τ → MvPolynomial σ ℤ)
    (hf : ∀ i ∈ s, Bounded_1 g (f i)) :
    Bounded_1 (g + s.card) (∑ i ∈ s, f i) ∧ Bounded_1 (s.card * g) (∏ i ∈ s, f i) :=
  (bombieri_lang_height_conjecture_holds_1 σ τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 s f hf

theorem height_bound_mono_2 {g g' : ℕ} (h : g ≤ g') {q : Polynomial (MvPolynomial σ ℤ)}
    (hq : height_polynomial_bound g q) : height_polynomial_bound g' q :=
  ⟨hq.1.trans h, fun k => effective_form_bounded_mono_1 h (hq.2 k)⟩

end CommonModulusApproximation_1

theorem FinitelyIndexedField.Inv_100.mono' {E : FinitelyIndexedField} {g g' : ℕ} {ι : Type} [Fintype ι] {w : ι → E.K}
    (hw : E.Inv_100 g w) (h : g ≤ g') : E.Inv_100 g' w :=
  ⟨hw.1.trans h, hw.2.1.trans h, fun l => alg_111 h (hw.2.2 l)⟩

theorem siegel_family_bound_of_prime_window {G : ℕ → ℕ} (hG : Num_100 G) (hInt : Pol_100.Integral G)
    (har_101 : Pol_100.Quot G) (E : FinitelyIndexedField) (s r : ℕ) (u : Fin r → E.K) (hu : E.Inv_100 s u) {κ : Type}
    [Fintype κ] (x : κ → E.K) (hκ : Fintype.card κ ≤ s) (hx : ∀ l, Alg_102 s E.y (x l))
    (hxi : ∀ l, IsIntegral (Algebra.adjoin (gen (Empty.elim : Empty → E.K)) (Set.range u)) (x l)) :
    ∃ (N : ℕ) (P : κ → Polynomial (MvPolynomial (Fin r) ℤ)), 0 < N ∧ N ≤ G^[9] s ∧
      ∀ l, (P l).Monic ∧ height_polynomial_bound (G^[9] s) (P l) ∧
        (P l).eval₂ (aeval u).toRingHom ((N : E.K) * x l) = 0 := by
  classical
  have hr : r ≤ s := by simpa using hu.2.1
  have hc : ∀ s', s ≤ s' → E.Inv_100 s' (Empty.elim : Empty → E.K) :=
    fun s' h => ⟨hu.1.trans h, by simp, fun e => e.elim⟩
  have hW := fun l => hInt E s Empty (Fin r) Empty.elim u (x l) (hc s le_rfl) hu (hx l) (hxi l)
  choose W h_loc_23711 h_loc_999 h_cont_42 hWr using hW
  have hs1 : s ≤ G s := (Num_100.weight_lt_of_boundary_bound hG s).le
  have hq : ∀ t : κ × ℕ × (Fin r →₀ ℕ), ∃ a b : ℤ, b ≠ 0 ∧
      (b : E.K) * (((W t.1).coeff t.2.1).coeff t.2.2 : E.K) = a ∧
      a.natAbs ≤ 2 ^ G (G s) ∧ b.natAbs ≤ 2 ^ G (G s) := fun t =>
    exists_bounded_rational_representation_2 (har_101 E (G s) Empty Empty.elim _ (hc _ hs1)
      ((h_cont_42 t.1 t.2.1).2 t.2.2) (((W t.1).coeff t.2.1).coeff t.2.2).2)
  choose skew_adjoint_of_hermitian_contraction rational_matrix_bound_of_similitude h_arg_14787 h_loc_6355 hqa hqb using hq
  set S : Finset (κ × ℕ × (Fin r →₀ ℕ)) :=
    Finset.univ ×ˢ (Finset.range (G s + 1) ×ˢ bounded_monomial_indices r (G s)) with hS
  obtain ⟨N, lie_103, h_le_6503, h_loc_25007⟩ := exists_common_denominator_of_log_height S
    (fun t => (((W t.1).coeff t.2.1).coeff t.2.2 : E.K)) skew_adjoint_of_hermitian_contraction rational_matrix_bound_of_similitude (G (G s))
    (fun t _ => h_arg_14787 t) (fun t _ => h_loc_6355 t) (fun t _ => hqa t) (fun t _ => hqb t)
  set B := G (G s) * S.card with hB
  have hz : ∀ l k a, ∃ z : ℤ, (z : E.K) = N * algebraMap (gen (Empty.elim : Empty → E.K)) E.K
      (((W l).coeff k).coeff a) ∧ z.natAbs ≤ 2 ^ B := by
    intro l k a
    by_cases h : (l, k, a) ∈ S
    · exact h_loc_25007 _ h
    · have h0 : ((W l).coeff k).coeff a = 0 := by
        simp only [S, Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_range,
          not_and_or] at h
        rcases h with hk | ha
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by have := h_loc_999 l; omega)]
          simp
        · exact MvPolynomial.notMem_support_iff.mp fun hm =>
            ha (support_subset_bounded_exponents (h_cont_42 l k).1 hm)
      exact ⟨0, by simp [h0], by simp⟩
  have hP := fun l => bounded_lift_of_weighted_monic_relation u (W l) (h_loc_23711 l) (x l) (hWr l) N (G s) B h_le_6503
    (h_loc_999 l) (fun k => (h_cont_42 l k).1) (hz l)
  choose P h_loc_542 h_arg_12949 hPb h_le_7967 using hP
  have map_one_intertwine_iff : 1 ≤ G^[1] s := by
    rw [Function.iterate_one]; have := Num_100.add_two_le_majorant_1 hG s; omega
  have h_le_4382 : G s + 1 ≤ G^[2] s := Num_100.lev_100 hG (i := 1) le_rfl map_one_intertwine_iff
  have hcard : S.card ≤ G^[5] s := by
    have e2 : (G s + 1) ^ r ≤ G^[3] s := Num_100.pow_le_span_bounded_monomials hG h_le_4382 (hr.trans (Num_100.le_iterate_of_growth hG 2 s))
    have spe_100 : (G s + 1) * (bounded_monomial_indices r (G s)).card ≤ G^[4] s :=
      Num_100.mat_101 hG (Num_100.up hG h_le_4382 (by norm_num)) ((card_exponents_le_pow r (G s)).trans e2)
    have finite_prime_condition_of_max_valuation_diff : Fintype.card κ * ((G s + 1) * (bounded_monomial_indices r (G s)).card) ≤ G^[5] s :=
      Num_100.mat_101 hG (hκ.trans (Num_100.le_iterate_of_growth hG 4 s)) spe_100
    simpa [S, Finset.card_product] using finite_prime_condition_of_max_valuation_diff
  have matrix_submodule_bound : B ≤ G^[6] s := Num_100.mat_101 hG (Num_100.iterate_le_size_add_mul hG (i := 2) (by norm_num) le_rfl) hcard
  have polynomial_data_11 : 2 ^ B ≤ G^[7] s := Num_100.two_pow_succ_le_of_scale_separation hG matrix_submodule_bound
  have noe_100 : (r + B + 1) * (G s + 1) ≤ G^[9] s := by
    have e1 : r + B ≤ G^[7] s := Num_100.lev_100 hG (hr.trans (Num_100.le_iterate_of_growth hG 6 s)) matrix_submodule_bound
    have e2 : r + B + 1 ≤ G^[8] s := Num_100.lev_100 hG e1 ((Nat.one_le_two_pow).trans polynomial_data_11)
    have spe_100 : G s + 1 ≤ G^[8] s := Num_100.up hG h_le_4382 (by norm_num)
    exact Num_100.mat_101 hG e2 spe_100
  refine ⟨N, P, lie_103, (h_le_6503.trans polynomial_data_11).trans (Num_100.iterate_le_size_add_mul hG (by norm_num) le_rfl), fun l =>
    ⟨h_loc_542 l, height_bound_mono_2 noe_100 (hPb l), h_le_7967 l⟩⟩

theorem exists_residue_approximation {G : ℕ → ℕ} (hG : Num_100 G) (h_arg_14177 : Pol_100.Span G) (har_101 : Pol_100.Quot G)
    (E : FinitelyIndexedField) (s m : ℕ) (θ x : E.K) (hθ : E.Inv_100 s fun j : Fin m => θ ^ (j : ℕ))
    (hy : E.Inv_100 s E.y) (hx : Alg_102 s E.y x)
    (hmem : x ∈ Submodule.span (gen E.y) (Set.range fun j : Fin m => θ ^ (j : ℕ))) :
    ∃ (a : Fin m → E.K) (p q : Fin m → MvPolynomial E.τ ℤ), x = ∑ j, a j * θ ^ (j : ℕ) ∧
      ∀ j, Alg_102 (G s) E.y (a j) ∧ Bounded_1 (G (G s)) (p j) ∧ Bounded_1 (G (G s)) (q j) ∧
        aeval E.y (q j) ≠ 0 ∧ aeval E.y (q j) * a j = aeval E.y (p j) := by
  obtain ⟨a, ha, hxa⟩ := h_arg_14177 E s E.τ (Fin m) E.y _ x hy hθ hx hmem
  have hq : ∀ j, Quo_100 (G (G s)) E.y (a j) := fun j =>
    har_101 E (G s) E.τ E.y (a j) (FinitelyIndexedField.Inv_100.mono' hy (Num_100.weight_lt_of_boundary_bound hG s).le) (ha j).2 (ha j).1
  choose p q hp hq' tan_101 hpq using hq
  exact ⟨a, p, q, hxa, fun j => ⟨(ha j).2, hp j, hq' j, tan_101 j, hpq j⟩⟩

theorem defined_over_subfield_1 : is_defined_over_subfield := by
  intro G G' hL hS h_le_7064 hPL h_loc_14536 E g ι _ w hw
  classical
  obtain ⟨⟨h_mem_1466, h_loc_22492, hlo_138, -, har_101, h_arg_14177, -, -, -, -, hInt, -⟩, -⟩ := hS
  have hG : Num_100 G := hL.1
  have it : ∀ k, G (G^[k] g) = G^[k + 1] g := fun k => (Function.iterate_succ_apply' G k g).symm
  have le_iterate_bounded_step : ∀ {i j : ℕ}, i ≤ j → G^[i] g ≤ G^[j] g := fun h => Num_100.iterate_le_size_add_mul hG h le_rfl
  have standard_growth_le : ∀ k, g ≤ G^[k] g := fun k => Num_100.le_iterate_of_growth hG k g
  have pos : ∀ k, 1 ≤ G^[k + 1] g := fun k => by
    rw [← it]; have := Num_100.add_two_le_majorant_1 hG (G^[k] g); omega
  have hc : ∀ s, g ≤ s → E.Inv_100 s (Empty.elim : Empty → E.K) :=
    fun s h => ⟨hw.1.trans h, by simp, fun e => e.elim⟩
  obtain ⟨r, ℓ, hℓ, h_mem_1520, hind, h_arg_14819⟩ := h_le_7064 E g Empty ι Empty.elim w (hc g le_rfl) hw
  set u : Fin r → E.K := fun k => ∑ i, (ℓ k i : E.K) * w i with h_arg_6372
  have hu : AlgebraicIndependent ℚ u := algebraic_independent_rat_of_empty_gen hind
  have hr : r ≤ G g := by simpa using h_mem_1520.2.1
  have h_le_5414 : ∀ k, 1 ≤ k → E.Inv_100 (G^[k] g) u := fun k hk =>
    FinitelyIndexedField.Inv_100.mono' h_mem_1520 (by simpa using le_iterate_bounded_step (i := 1) hk)
  have hw' : ∀ k, E.Inv_100 (G^[k] g) w := fun k => FinitelyIndexedField.Inv_100.mono' hw (standard_growth_le k)
  obtain ⟨N, P, lie_103, h_le_6503, hP⟩ := siegel_family_bound_of_prime_window hG hInt har_101 E (G g) r u h_mem_1520 w
    (hw.2.1.trans (Num_100.weight_lt_of_boundary_bound hG g).le) (fun l => alg_111 (Num_100.weight_lt_of_boundary_bound hG g).le (hw.2.2 l)) h_arg_14819
  have h_le_2625 : N ≤ G^[10] g := h_le_6503
  obtain ⟨n, hn, hprim⟩ := hPL E (G g) (Fin r) ι u w h_mem_1520 (FinitelyIndexedField.Inv_100.mono' hw (Num_100.weight_lt_of_boundary_bound hG g).le)
    fun l => is_algebraic_gen_of_adjoin (h_arg_14819 l)
  set ϑ : E.K := ∑ i, (n i : E.K) * w i with theta_pos_1
  set θ : E.K := ∑ l, (n l : E.K) * ((N : E.K) * w l) with h_arg_5842
  have hθ : θ = (N : E.K) * ϑ := by
    rw [h_arg_5842, theta_pos_1, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring
  set prim : MvPolynomial ι ℤ := ∑ l, C ((N : ℤ) * n l) * X l with h_arg_5166
  have h_loc_8360 : aeval w prim = θ := by
    simp only [h_arg_5166, h_arg_5842, map_sum, map_mul, aeval_X, eq_intCast, map_natCast, map_intCast]
    exact Finset.sum_congr rfl fun l _ => by ring
  have h_loc_4343 : Bounded_1 (G^[13] g) prim := by
    have h1 : ∀ l, ((N : ℤ) * n l).natAbs ≤ 2 ^ G^[11] g := fun l => by
      rw [Int.natAbs_mul, Int.natAbs_natCast]
      refine (Num_100.mat_101 hG h_le_2625 ((hn l).trans (le_iterate_bounded_step (i := 2) (by norm_num)))).trans
        (Nat.lt_two_pow_self).le
    refine effective_form_bounded_mono_1 ?_ (linear_polynomial_bound _ _ h1)
    have e1 : G^[11] g + 1 ≤ G^[12] g := Num_100.lev_100 hG le_rfl (pos 10)
    exact Num_100.lev_100 hG e1 ((hw.2.1.trans (standard_growth_le 12)))
  obtain ⟨M, h_monic_27, hM⟩ := exists_monic_polynomial_factor hu (fun l => (N : E.K) * w l) n P (fun l => (hP l).1)
    fun l => (hP l).2.2
  change ∀ q : Polynomial (MvPolynomial (Fin r) ℤ), q.eval₂ (aeval u).toRingHom θ = 0 ↔ M ∣ q
    at hM
  have h_loc_4760 : M.eval₂ (aeval u).toRingHom θ = 0 := (hM M).2 dvd_rfl
  have h_loc_7575 : IsIntegral (Algebra.adjoin (gen (Empty.elim : Empty → E.K)) (Set.range u)) θ := by
    refine IsIntegral.sum _ fun l _ => ?_
    refine IsIntegral.mul ?_ (IsIntegral.mul ?_ (h_arg_14819 l))
    · simpa using isIntegral_algebraMap
        (R := Algebra.adjoin (gen (Empty.elim : Empty → E.K)) (Set.range u)) (A := E.K)
        (x := ((n l : ℤ) : Algebra.adjoin (gen (Empty.elim : Empty → E.K)) (Set.range u)))
    · simpa using isIntegral_algebraMap
        (R := Algebra.adjoin (gen (Empty.elim : Empty → E.K)) (Set.range u)) (A := E.K)
        (x := ((N : ℕ) : Algebra.adjoin (gen (Empty.elim : Empty → E.K)) (Set.range u)))
  have h_le_2277 : ∀ j, j ≤ G^[23] g → Alg_102 (G^[25] g) E.y (θ ^ j) := fun j hj => by
    have hb : Bounded_1 (G^[24] g) (prim ^ j) :=
      effective_form_bounded_mono_1 (Num_100.mat_101 hG hj (le_iterate_bounded_step (i := 13) (j := 23) (by norm_num)))
        (mv_polynomial_bounded_pow h_loc_4343 j)
    rw [← it]
    refine (h_loc_22492 E (G^[24] g) ι).1 w _ (fun l => (hw' 24).2.2 l) ⟨prim ^ j, 1, hb, ?_, by simp, ?_⟩
    · simpa using bounded_constant_polynomial_1 (σ := ι) (g := G^[24] g) 1 (by simp [Nat.one_le_two_pow])
    · simp [h_loc_8360]
  have h_loc_9721 : Alg_102 (G^[14] g) E.y θ := by
    rw [← it]
    refine (h_loc_22492 E (G^[13] g) ι).1 w θ (fun l => (hw' 13).2.2 l) ⟨prim, 1, h_loc_4343, ?_, by simp, ?_⟩
    · simpa using bounded_constant_polynomial_1 (σ := ι) (g := G^[13] g) 1 (by simp [Nat.one_le_two_pow])
    · simp [h_loc_8360]
  obtain ⟨h_arg_784, h_loc_3166, h_arg_14137, -, h_loc_736⟩ := siegel_family_bound_of_prime_window hG hInt har_101 E (G^[14] g) r u
    (h_le_5414 14 (by norm_num)) (fun _ : Unit => θ) (by simpa using pos 13)
    (fun _ => h_loc_9721) fun _ => h_loc_7575
  have hm : M.natDegree ≤ G^[23] g := by
    refine (minimal_polynomial_divisibility_reduction u M θ hM (h_loc_3166 ()) (h_loc_736 ()).1 h_arg_784 h_arg_14137.ne' (h_loc_736 ()).2.2).trans ?_
    have := (h_loc_736 ()).2.1.1
    rw [← Function.iterate_add_apply] at this
    simpa using this
  have h_linIndep_45 : ∀ x : E.K, Alg_102 (G^[25] g) E.y x →
      IsIntegral (Algebra.adjoin (gen (Empty.elim : Empty → E.K)) (Set.range u)) x →
      Alg_102 (G^[26] g) u x := fun x hx hxi => by
    rw [← it]
    refine hlo_138 E (G^[25] g) (Option (Fin r)) (fun o => o.elim x u) ⟨(hw' 25).1, ?_, ?_⟩
      (not_algebraic_independent_option hxi)
    · simpa using Num_100.lev_100 hG (hr.trans (le_iterate_bounded_step (i := 1) (j := 24) (by norm_num))) (pos 23)
    · rintro (_ | k)
      · exact hx
      · exact (h_le_5414 25 (by norm_num)).2.2 k
  let E' : FinitelyIndexedField := { K := E.K, τ := Fin r, y := u, indep := hu }
  have h_le_8251 : Fintype.card E'.τ ≤ G^[26] g := by
    simp only [E', Fintype.card_fin]; exact hr.trans (le_iterate_bounded_step (i := 1) (j := 26) (by norm_num))
  have h_loc_22655 : E'.Inv_100 (G^[26] g) E'.y :=
    ⟨h_le_8251, h_le_8251, fun k => alg_111 (pos 25) (alg_106 u k)⟩
  have h_loc_20333 : E'.Inv_100 (G^[26] g) fun j : Fin M.natDegree => θ ^ (j : ℕ) :=
    ⟨h_loc_22655.1, by simpa using hm.trans (le_iterate_bounded_step (i := 23) (j := 26) (by norm_num)), fun j =>
      h_linIndep_45 _ (h_le_2277 j (by have := j.2; omega)) (h_loc_7575.pow _)⟩
  have h_mem_1542 : ∀ x ∈ IntermediateField.adjoin (gen u) {ϑ},
      x ∈ Submodule.span (gen u) (Set.range fun j : Fin M.natDegree => θ ^ (j : ℕ)) :=
    fun x hx => integral_relation_of_scaled_root u M h_monic_27 θ h_loc_4760 N lie_103.ne' ϑ hθ x hx
  have h_loc_1755 : θ ^ M.natDegree ∈ IntermediateField.adjoin (gen u) {ϑ} := by
    rw [hθ]
    exact pow_mem (mul_mem (natCast_mem _ _) (IntermediateField.mem_adjoin_simple_self _ _)) _
  obtain ⟨a, p, q, h_loc_1157, h_arg_817⟩ := exists_residue_approximation hG h_arg_14177 har_101 E' (G^[26] g) M.natDegree θ
    (θ ^ M.natDegree) h_loc_20333 h_loc_22655
    (h_linIndep_45 _ (h_le_2277 M.natDegree hm) (h_loc_7575.pow _)) (h_mem_1542 _ h_loc_1755)
  have ha : ∀ j, a j = -aeval u (M.coeff j) := by
    have h0 := monic_relation_power_basis u M h_monic_27 θ hM (fun j => a j + aeval u (M.coeff j))
      (fun j => p j + q j * M.coeff j) q (fun j => (h_arg_817 j).2.2.2.1)
      (fun j => by
        have h := (h_arg_817 j).2.2.2.2
        change aeval u (q j) * a j = aeval u (p j) at h
        rw [map_add, map_mul, ← h]; ring) (by
        simp only [add_mul, Finset.sum_add_distrib]
        rw [← h_loc_1157, root_power_eq_neg_lower_sum u M h_monic_27 θ h_loc_4760]
        ring)
    exact fun j => eq_neg_of_add_eq_zero_left (h0 j)
  have h_loc_10337 : ∀ j : Fin M.natDegree, Bounded_1 (G^[29] g) (M.coeff j) := fun j => by
    have h1 : Alg_102 (G^[28] g) E'.y (-a j) := by
      rw [← it]; exact (h_mem_1466 E' (G^[27] g) (a j) (a j) (by rw [← it]; exact (h_arg_817 j).1)
        (by rw [← it]; exact (h_arg_817 j).1)).2.2.1
    rw [← it]
    refine h_loc_14536 E' (G^[28] g) (M.coeff j) (h_le_8251.trans (le_iterate_bounded_step (by norm_num))) ?_
    simpa [E', ha] using h1
  have h_loc_8932 : ∀ l, ∃ (a : Fin M.natDegree → E.K) (p q : Fin M.natDegree → MvPolynomial (Fin r) ℤ),
      w l = ∑ j, a j * θ ^ (j : ℕ) ∧ ∀ j, Bounded_1 (G^[28] g) (p j) ∧ Bounded_1 (G^[28] g) (q j) ∧
        aeval u (q j) ≠ 0 ∧ aeval u (q j) * a j = aeval u (p j) := fun l => by
    obtain ⟨a, p, q, hx, h⟩ := exists_residue_approximation hG h_arg_14177 har_101 E' (G^[26] g) M.natDegree θ (w l) h_loc_20333
      h_loc_22655 (h_linIndep_45 _ (alg_111 (standard_growth_le 25) (hw.2.2 l)) (h_arg_14819 l)) (h_mem_1542 _ (hprim l))
    refine ⟨a, p, q, hx, fun j => ⟨?_, ?_, (h j).2.2.2.1, (h j).2.2.2.2⟩⟩
    · rw [← it, ← it]; exact (h j).2.1
    · rw [← it, ← it]; exact (h j).2.2.1
  choose a' p' q' h_loc_7563 hpq' using h_loc_8932
  set den : MvPolynomial (Fin r) ℤ := ∏ t : ι × Fin M.natDegree, q' t.1 t.2 with h_arg_9923
  set num : ι → Polynomial (MvPolynomial (Fin r) ℤ) := fun l => ∑ j : Fin M.natDegree,
    Polynomial.C (p' l j * ∏ t ∈ Finset.univ.erase (l, j), q' t.1 t.2) * Polynomial.X ^ (j : ℕ)
    with h_arg_8810
  set base : Fin r → MvPolynomial ι ℤ := fun k => ∑ i, C (ℓ k i) * X i with h_arg_13446
  have h_loc_11039 : (aeval w).comp (aeval base) = (aeval u : MvPolynomial (Fin r) ℤ →ₐ[ℤ] E.K) :=
    MvPolynomial.algHom_ext fun k => by
      simp [h_arg_13446, h_arg_6372, map_sum, map_mul, aeval_X]
  have hcomp : ∀ p, aeval w (aeval base p) = aeval u p := fun p => AlgHom.congr_fun h_loc_11039 p
  have key : ∀ (P₀ : Polynomial (MvPolynomial (Fin r) ℤ)) (x : MvPolynomial ι ℤ),
      aeval w (P₀.eval₂ (aeval base).toRingHom x) = P₀.eval₂ (aeval u).toRingHom (aeval w x) := by
    intro P₀ x
    have h := Polynomial.hom_eval₂ P₀ (aeval base).toRingHom (aeval w).toRingHom x
    have h2 : (aeval w).toRingHom.comp (aeval base).toRingHom = (aeval u).toRingHom :=
      RingHom.ext hcomp
    rw [h2] at h
    exact h
  have h_loc_25005 : Fintype.card (ι × Fin M.natDegree) ≤ G^[24] g := by
    rw [Fintype.card_prod, Fintype.card_fin]
    exact Num_100.mat_101 hG (hw.2.1.trans (standard_growth_le 23)) hm
  have hden : Bounded_1 (G^[29] g) den :=
    effective_form_bounded_mono_1 (Num_100.mat_101 hG (Num_100.up hG h_loc_25005 (by norm_num)) le_rfl)
      (bounded_sum_and_prod_1 Finset.univ _ fun t _ => (hpq' t.1 t.2).2.1).2
  have h_mem_1039 : ∀ l j, Bounded_1 (G^[30] g) (p' l j * ∏ t ∈ Finset.univ.erase (l, j), q' t.1 t.2) :=
    fun l j => by
      have h1 := (bounded_sum_and_prod_1 (Finset.univ.erase (l, j)) (fun t => q' t.1 t.2)
        fun t _ => (hpq' t.1 t.2).2.1).2
      have h2 : (Finset.univ.erase (l, j)).card * G^[28] g ≤ G^[29] g :=
        Num_100.mat_101 hG (((Finset.card_erase_le).trans (by simp)).trans
          (Num_100.up hG h_loc_25005 (by norm_num))) le_rfl
      exact effective_form_bounded_mono_1 (Num_100.lev_100 hG (le_iterate_bounded_step (by norm_num)) h2)
        (bounded_mul_of_bounded_1 (hpq' l j).1 h1)
  have hnum : ∀ l, height_polynomial_bound (G^[31] g) (num l) := fun l => by
    refine ⟨?_, fun k => ?_⟩
    · refine (Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ =>
        (Polynomial.natDegree_C_mul_X_pow_le _ _).trans j.2.le).trans
        (hm.trans (le_iterate_bounded_step (by norm_num)))
    · simp only [h_arg_8810, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
      have h := (bounded_sum_and_prod_1 (σ := Fin r) (g := G^[30] g) Finset.univ
        (fun j : Fin M.natDegree => if k = (j : ℕ) then
          p' l j * ∏ t ∈ Finset.univ.erase (l, j), q' t.1 t.2 else 0) fun j _ => by
            split_ifs
            · exact h_mem_1039 l j
            · exact (bombieri_lang_height_conjecture_holds_1 (Fin r) (Fin r) (G^[30] g) 0 0 0).2.1).1
      refine effective_form_bounded_mono_1 ?_ h
      rw [Finset.card_univ, Fintype.card_fin]
      exact Num_100.lev_100 hG le_rfl (hm.trans (le_iterate_bounded_step (by norm_num)))
  have hMb : height_polynomial_bound (G^[29] g) M := by
    refine ⟨hm.trans (le_iterate_bounded_step (by norm_num)), fun k => ?_⟩
    rcases lt_trichotomy k M.natDegree with hk | hk | hk
    · exact h_loc_10337 ⟨k, hk⟩
    · rw [hk, h_monic_27.coeff_natDegree]
      exact bounded_constant_polynomial_1 1 (Nat.one_le_two_pow)
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hk]
      exact (bombieri_lang_height_conjecture_holds_1 (Fin r) (Fin r) (G^[29] g) 0 0 0).2.1
  have hbase : ∀ k, Bounded_1 (G^[3] g) (base k) := fun k => by
    refine effective_form_bounded_mono_1 ?_
      (linear_polynomial_bound (ℓ k) (G g) fun i => (hℓ k i).trans Nat.lt_two_pow_self.le)
    exact Num_100.lev_100 hG (Num_100.lev_100 hG (i := 1) le_rfl (pos 0)) (hw.2.1.trans (standard_growth_le 2))
  have h_loc_14321 : ∀ {x i : ℕ}, x ≤ G^[i] g → i ≤ 99 → x ≤ G' g := fun hx hi => Lift.le hL hx hi
  refine ⟨⟨r, base, prim, N, P, M, den, num,
    ⟨h_loc_14321 (i := 1) hr (by norm_num), h_loc_14321 h_le_2625 (by norm_num),
      fun k => effective_form_bounded_mono_1 (h_loc_14321 le_rfl (by norm_num)) (hbase k),
      effective_form_bounded_mono_1 (h_loc_14321 le_rfl (by norm_num)) h_loc_4343,
      fun l => ⟨height_bound_mono_2 (h_loc_14321 (i := 10) le_rfl (by norm_num)) (hP l).2.1,
        height_bound_mono_2 (h_loc_14321 le_rfl (by norm_num)) (hnum l)⟩,
      height_bound_mono_2 (h_loc_14321 le_rfl (by norm_num)) hMb,
      effective_form_bounded_mono_1 (h_loc_14321 le_rfl (by norm_num)) hden⟩,
    ?_, lie_103, fun l => (hP l).1, ?_, h_monic_27, ?_, ?_, ?_⟩⟩
  · convert hu using 1
    funext k
    simp [h_arg_13446, h_arg_6372, map_sum, map_mul, aeval_X]
  · intro l
    rw [RingHom.mem_ker, key]
    have h : aeval w (N • (X l : MvPolynomial ι ℤ)) = (N : E.K) * w l := by
      simp [nsmul_eq_mul]
    rw [h]
    exact (hP l).2.2
  · intro q₀
    rw [RingHom.mem_ker, key, h_loc_8360]
    exact hM q₀
  · intro h
    have h1 := congrArg (aeval u) h
    rw [h_arg_9923, map_prod, map_zero] at h1
    exact (Finset.prod_ne_zero_iff.mpr fun t _ => (hpq' t.1 t.2).2.2.1) h1
  · intro l
    rw [RingHom.mem_ker, map_sub, map_mul, hcomp, aeval_X, key, h_loc_8360, sub_eq_zero,
      h_loc_7563 l, Finset.mul_sum]
    simp only [h_arg_8810, Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul, Polynomial.eval₂_C,
      Polynomial.eval₂_X_pow]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hd : aeval u den =
        aeval u (q' l j) * aeval u (∏ t ∈ Finset.univ.erase (l, j), q' t.1 t.2) := by
      rw [← map_mul, h_arg_9923]
      exact congrArg _ (Finset.mul_prod_erase Finset.univ
        (fun t : ι × Fin M.natDegree => q' t.1 t.2)
        (Finset.mem_univ (l, j))).symm
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at *
    rw [hd, map_mul]
    linear_combination (aeval u (∏ t ∈ Finset.univ.erase (l, j), q' t.1 t.2)) * θ ^ (j : ℕ) *
      (hpq' l j).2.2.2

end w_arith.number_field_absolute_value_condition_33
