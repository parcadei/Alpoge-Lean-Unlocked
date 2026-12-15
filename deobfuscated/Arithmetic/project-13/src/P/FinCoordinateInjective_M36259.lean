import P.TrivialPolynomialReduction_M00775

section

open MvPolynomial Finsupp
noncomputable section
namespace w_arith.MultivariatePolynomialCoefficients
open Ari_102.Pri_101.PolynomialElimination_2

section
variable {d n : ℕ}

private theorem fin_coordinate_injective (l : Fin d) : Function.Injective (tower_relation_index (n := n) l) := by
  rintro ⟨⟨i, j⟩, hu⟩ ⟨⟨i', j'⟩, wed_100⟩ h
  have hj : j = j' := congrArg (fun v : RelationTerm (exponent_vector d n) => v.1.2) h
  have hi : i = i' := Subsingleton.elim _ _
  subst hi hj
  rfl

private theorem tower_exponent_translation (l : Fin d) (b : Mat_100 (exponent_vector d n)) :
    Function.Injective fun I : Mat_100 (exponent_vector 1 n) => b + mapDomain (tower_relation_index l) I :=
  (add_right_injective b).comp (mapDomain_injective (fin_coordinate_injective l))

private theorem map_domain_zero_off_fiber {l : Fin d} (I : Mat_100 (exponent_vector 1 n)) {v : RelationTerm (exponent_vector d n)}
    (wed_100 : v.1.1 ≠ l) :
    mapDomain (tower_relation_index l) I v = 0 :=
  mapDomain_of_notMem_range _ _ fun ⟨_, hu⟩ => wed_100 (hu ▸ rfl)

private theorem map_domain_add_eq_iff {l : Fin d} {e b : Mat_100 (exponent_vector d n)}
    (he : ∀ v ∈ e.support, v.1.1 ≠ l)
    (hb : ∀ v ∈ b.support, v.1.1 ≠ l) {I J : Mat_100 (exponent_vector 1 n)} :
    e + mapDomain (tower_relation_index l) J = b + mapDomain (tower_relation_index l) I ↔ e = b ∧ J = I := by
  refine ⟨fun h => ?_, fun ⟨h₁, h₂⟩ => h₁ ▸ h₂ ▸ rfl⟩
  have off : ∀ {a : Mat_100 (exponent_vector d n)}, (∀ v ∈ a.support, v.1.1 ≠ l) → ∀ u, a (tower_relation_index l u) = 0 :=
    fun {a} ha u => notMem_support_iff.1 fun hu => ha _ hu rfl
  have blo_104 : J = I := by
    ext u
    have := DFunLike.congr_fun h (tower_relation_index l u)
    simpa [off he u, off hb u, mapDomain_apply_of_injective (fin_coordinate_injective l)] using this
  subst blo_104
  exact ⟨add_right_cancel h, rfl⟩

end

section
variable {d n : ℕ}

private theorem monomial_mul_rename_coeff {K : Type} [Field K] {l : Fin d} {e b : Mat_100 (exponent_vector d n)}
    (he : ∀ v ∈ e.support, v.1.1 ≠ l) (hb : ∀ v ∈ b.support, v.1.1 ≠ l) (r : K) (R : Pol_101 K (exponent_vector 1 n))
    (I : Mat_100 (exponent_vector 1 n)) :
    (monomial e r * rename (tower_relation_index l) R).coeff (b + mapDomain (tower_relation_index l) I) =
      if e = b then r * R.coeff I else 0 := by
  conv_lhs => rw [R.as_sum]
  simp only [map_sum, rename_monomial, Finset.mul_sum, monomial_mul_monomial, coeff_sum,
      coeff_monomial,
    map_domain_add_eq_iff he hb]
  by_cases h_loc_19195 : e = b
  · simp only [h_loc_19195, true_and, ite_true]
    rw [Finset.sum_ite_eq']
    split_ifs with hI
    · rfl
    · rw [MvPolynomial.notMem_support_iff.1 hI, mul_zero]
  · simp [h_loc_19195]

private theorem map_domain_comap_domain (l : Fin d) (a : Mat_100 (exponent_vector d n)) :
    a = a.filter (fun v => v.1.1 ≠ l) +
      mapDomain (tower_relation_index l) (comapDomain (tower_relation_index l) a (fin_coordinate_injective l).injOn) := by
  ext v
  rw [Finsupp.add_apply, filter_apply]
  by_cases wed_100 : v.1.1 = l
  · let u : RelationTerm (exponent_vector 1 n) := ⟨(0, v.1.2), v.2⟩
    have hvu : tower_relation_index l u = v := by
      obtain ⟨⟨i, j⟩, h⟩ := v
      dsimp only at wed_100
      subst wed_100
      rfl
    simp only [wed_100, ne_eq, not_true_eq_false, ↓reduceIte, zero_add]
    rw [← hvu, mapDomain_apply_of_injective (fin_coordinate_injective l), comapDomain_apply]
  · simp only [wed_100, ne_eq, not_false_eq_true, ↓reduceIte]
    rw [map_domain_zero_off_fiber _ wed_100, add_zero]

end

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {d n : ℕ}

private theorem witt_shift_fixes_variable {l : Fin d} (z : ℤ) {v : RelationTerm (exponent_vector d n)} (wed_100 : v.1.1 ≠ l) :
    trdeg_of_independent_coordinate_polynomials _ K (integer_witt_lift p K (Pi.single l z)) (X v) = X v := by
  rw [trdeg_of_independent_coordinate_polynomials, ev_variable, Pi.add_apply, WittCoordinateLift.map_integer_witt_lift, integer_witt_lift, Pi.single_eq_of_ne wed_100, Int.cast_zero, zero_add, exists_universal_support_polynomial,
    WittVector.coeff_mk]
  split_ifs with h
  · rfl
  · exact absurd v.2 h

private theorem witt_shift_fixes_monomial {l : Fin d} (z : ℤ) {e : Mat_100 (exponent_vector d n)}
    (he : ∀ v ∈ e.support, v.1.1 ≠ l)
    (r : K) : trdeg_of_independent_coordinate_polynomials _ K (integer_witt_lift p K (Pi.single l z)) (monomial e r) = monomial e r := by
  rw [monomial_eq, map_mul, ← algebraMap_eq, AlgHom.commutes, map_finsuppProd]
  congr 1
  exact Finsupp.prod_congr fun v wed_100 => by rw [map_pow, witt_shift_fixes_variable z (he v wed_100)]

private theorem witt_shift_rename (l : Fin d) (z : ℤ) (R : Pol_101 K (exponent_vector 1 n)) :
    trdeg_of_independent_coordinate_polynomials _ K (integer_witt_lift p K (Pi.single l z)) (rename (tower_relation_index l) R) =
      rename (tower_relation_index l) (trdeg_of_independent_coordinate_polynomials _ K (integer_witt_lift p K fun _ => z) R) := by
  have key : (trdeg_of_independent_coordinate_polynomials (exponent_vector d n) K (integer_witt_lift p K (Pi.single l z))).comp (rename (tower_relation_index (n := n) l)) =
      (rename (tower_relation_index (n := n) l)).comp (trdeg_of_independent_coordinate_polynomials (exponent_vector 1 n) K (integer_witt_lift p K fun _ => z)) := by
    refine algHom_ext fun u => ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, rename_X, trdeg_of_independent_coordinate_polynomials, trdeg_of_independent_coordinate_polynomials, ev_variable, ev_variable]
    have hw : WittVector.map (rename (tower_relation_index (n := n) l) :
        Pol_101 K (exponent_vector 1 n) →ₐ[K] Pol_101 K (exponent_vector d n)).toRingHom
        ((WittCoordinateLift.map (C : K →+* Pol_101 K (exponent_vector 1 n)) (integer_witt_lift p K fun _ => z) + exists_universal_support_polynomial p (exponent_vector 1 n) K :
            WittCoordinateLift p (Fin 1) _) u.1.1) =
        (WittCoordinateLift.map (C : K →+* Pol_101 K (exponent_vector d n)) (integer_witt_lift p K (Pi.single l z)) + exists_universal_support_polynomial p (exponent_vector d n) K :
            WittCoordinateLift p (Fin d) _) l := by
      rw [Pi.add_apply, Pi.add_apply, map_add, WittCoordinateLift.map_integer_witt_lift, WittCoordinateLift.map_integer_witt_lift, integer_witt_lift, integer_witt_lift, map_intCast,
          Pi.single_eq_same]
      congr 1
      refine WittVector.ext fun j => ?_
      rw [WittVector.map_coeff, exists_universal_support_polynomial, exists_universal_support_polynomial, WittVector.coeff_mk, WittVector.coeff_mk]
      split_ifs with h
      · exact rename_X (tower_relation_index l) _
      · exact map_zero (rename (tower_relation_index (n := n) l))
    exact (congrArg (fun w => WittVector.coeff w u.1.2) hw).symm.trans (WittVector.map_coeff _ _ _)
  exact DFunLike.congr_fun key R

end

theorem prime_finsupp_condition_holds : trivial_reduction_specialization_condition := by
  intro p _ K _ d n l b hb
  let c : Pol_101 K (exponent_vector d n) →ₗ[K] Pol_101 K (exponent_vector 1 n) :=
    (AddMonoidAlgebra.coeffLinearEquiv K).symm.toLinearMap ∘ₗ
      Finsupp.lcomapDomain (fun I : Mat_100 (exponent_vector 1 n) => b + mapDomain (tower_relation_index l) I)
          (tower_exponent_translation l b) ∘ₗ
        (AddMonoidAlgebra.coeffLinearEquiv K).toLinearMap
  refine ⟨c, fun Q I => rfl, fun Q z => ?_⟩
  have hc : ∀ (e : Mat_100 (exponent_vector d n)), (∀ v ∈ e.support, v.1.1 ≠ l) → ∀ (r : K) (R : Pol_101 K (exponent_vector 1 n)),
      c (monomial e r * rename (tower_relation_index l) R) =
        if e = b then r • R else 0 := by
    intro e he r R
    refine MvPolynomial.ext _ _ fun I => ?_
    change (monomial e r * rename (tower_relation_index l) R).coeff (b + mapDomain (tower_relation_index l) I) = _
    rw [monomial_mul_rename_coeff he hb]
    split_ifs
    · rw [coeff_smul, smul_eq_mul]
    · rfl
  induction Q using MvPolynomial.induction_on' with
  | monomial a r =>
    have ha := map_domain_comap_domain l a
    have hoff : ∀ v ∈ (a.filter fun v => v.1.1 ≠ l).support, v.1.1 ≠ l := by
      intro v wed_100
      rw [support_filter, Finset.mem_filter] at wed_100
      exact wed_100.2
    have h_monic_17 : monomial a r = monomial (a.filter fun v => v.1.1 ≠ l) r *
        rename (tower_relation_index l) (monomial (comapDomain (tower_relation_index l) a (fin_coordinate_injective l).injOn)
            1) := by
      rw [rename_monomial, monomial_mul_monomial, mul_one, ← ha]
    rw [h_monic_17, map_mul, witt_shift_fixes_monomial z hoff, witt_shift_rename, hc _ hoff, hc _ hoff]
    split_ifs
    · rw [map_smul]
    · rw [map_zero]
  | add Q R hQ hR => rw [map_add, map_add, hQ, hR, map_add, map_add]

end w_arith.MultivariatePolynomialCoefficients

end

end

section

open MvPolynomial Finsupp
noncomputable section
namespace w_arith.MultivariatePolynomialCoefficients
open Ari_102.Pri_101.PolynomialElimination_2

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ}

private theorem eq_zero_of_positive_weight_gap {Q : Pol_101 K (exponent_vector 1 n)} {y : WittCoordinateLift p (Fin 1) K} {θ : ℝ}
    (hθ : 0 < θ)
    (hQ : Q ∈ weight_filtration_1 p _ K 1 0) (hy : Q ∈ weight_filtration_submodule _ K y 1 θ) : Q = 0 := by
  have hC : Q = C (Q.coeff 0) := by
    refine totalDegree_eq_zero_iff_eq_C.1 ((totalDegree_eq_zero_iff _ _).2 fun a ha v => ?_)
    by_contra wed_100
    have h1 := mem_iff_support_weight_le.1 hQ a ha
    have h2 : (a v : ℝ) * exists_monic_division_degree_bound p v ≤ finrank_adjoin_le_card_of_galois_labels p 1 a := by
      rw [finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_apply, Finsupp.sum]
      have hmem : v ∈ a.support := Finsupp.mem_support_iff.2 wed_100
      refine le_trans (le_of_eq ?_) (Finset.single_le_sum
        (f := fun i => a i • ((1 : Fin 1 → ℝ) i.1.1 * exists_monic_division_degree_bound p i)) (fun i _ => ?_) hmem)
      · simp [nsmul_eq_mul]
      · exact nsmul_nonneg (by simpa using (monic_division_degree_bound_pos (p := p) i).le) _
    have h3 : 0 < (a v : ℝ) * exists_monic_division_degree_bound p v :=
      mul_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero wed_100)) (monic_division_degree_bound_pos v)
    linarith
  have h0 := (eval_derivative_eq_zero.1 hy) 0 (by simpa [finrank_adjoin_le_card_of_galois_labels] using hθ.le)
  rw [degree_zero_1, Module.End.one_apply, hC, ev, aeval_C, Algebra.algebraMap_self,
      RingHom.id_apply] at h0
  rw [hC, h0, C_0]

private theorem pow_mem_weight_filtration_2 {ι : Type} {dep : ι → ℕ} {Q : Pol_101 K dep} {γ : ℝ}
    (h : Q ∈ weight_filtration_1 p dep K 1 γ) {k : ℕ}
    (hk : 1 ≤ k) : Q ^ k ∈ weight_filtration_1 p dep K 1 (k * γ) := by
  induction k, hk using Nat.le_induction with
  | base => simpa using h
  | succ k _ ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact mul_mem_weight_filtration_add_2 ih h

private theorem pow_mem_weighted_space {ι : Type} {dep : ι → ℕ} {Q : Pol_101 K dep} {θ : ℝ}
    (h : Q ∈ weighted_polynomial_space p dep K 1 θ) {k : ℕ}
    (hk : 1 ≤ k) : Q ^ k ∈ weighted_polynomial_space p dep K 1 (k * θ) := by
  induction k, hk using Nat.le_induction with
  | base => simpa using h
  | succ k _ ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact mul_mem_weighted_polynomial_space ih (mem_filtration_iff_support.2 fun a ha => (mem_weight_submodule_iff.1 h a ha).le)

theorem polynomial_evaluation_condition_holds_6 : degree_condition_one_of_elimination := by
  intro int_109 hI hL n M p _ hB K _ _ _ θ Q hθ hQ h_lt_654
  have hg0 : ∀ i, (0 : ℤ) ≤ (0 : Fin 1 → ℤ) i ∧ (0 : Fin 1 → ℤ) i ≤ four_parameter_polynomial_complexity_bound 1 n M := fun _ =>
    ⟨le_rfl, Nat.cast_nonneg _⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : IsEmpty (RelationTerm (exponent_vector 1 0)) := ⟨fun v => Nat.not_lt_zero _ v.2⟩
    refine eq_zero_of_positive_weight_gap hθ (mem_iff_support_weight_le.2 fun a _ => ?_) (h_lt_654 0 hg0)
    rw [Subsingleton.elim a 0]
    simp [finrank_adjoin_le_card_of_galois_labels]
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · exact eq_zero_of_positive_weight_gap hθ (by simpa using hQ) (h_lt_654 0 hg0)
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  by_contra h_ne_zero_368
  set N : ℝ := 2 * ((m : ℝ) + 1) with hN
  have lie_103 : 0 < N := by positivity
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  obtain ⟨i, hi⟩ : ∃ i : ℕ, N * M + 3 ≤ i * θ / N := by
    refine ⟨⌈(N * M + 3) * N / θ⌉₊, ?_⟩
    rw [le_div_iff₀ lie_103, ← div_le_iff₀ hθ]
    exact Nat.le_ceil _
  set x : ℝ := i * θ / N with hx
  have h_le_3333 : N * x = i * θ := by rw [hx]; field_simp
  have hx0 : 0 ≤ x := by linarith [show (0 : ℝ) ≤ N * M by positivity]
  have hi1 : 1 ≤ i := by
    by_contra h
    have : i = 0 := by omega
    rw [hx, this] at hi
    simp at hi
    linarith [show (0 : ℝ) ≤ N * M by positivity]
  set δ := ⌊x⌋₊ with hδ
  set γ := ⌈(M : ℝ) * (i * θ)⌉₊ with hγ
  obtain ⟨e, he⟩ : ∃ e, e = 2 * (m + 1) * M + 1 := ⟨_, rfl⟩
  have heR : (e : ℝ) = N * M + 1 := by rw [he, hN]; push_cast; ring
  have h_loc_5722 : (δ : ℝ) ≤ x := Nat.floor_le hx0
  have h_lt_401 : x - 1 < δ := Nat.sub_one_lt_floor x
  have h_loc_14981 : (M : ℝ) * (i * θ) ≤ γ := Nat.le_ceil _
  have h_loc_22332 : (γ : ℝ) < M * (i * θ) + 1 := Nat.ceil_lt_add_one (by positivity)
  have hδ1 : 0 < δ := Nat.le_floor (by push_cast; linarith [show (0 : ℝ) ≤ N * M by positivity])
  have h_le_5759 : δ ≤ γ := by
    have h1 : x ≤ N * x := le_mul_of_one_le_left hx0
        (by rw [hN]; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])
    have h2 : i * θ ≤ (M : ℝ) * (i * θ) := le_mul_of_one_le_left (by positivity) hM1
    exact_mod_cast h_loc_5722.trans (h1.trans (h_le_3333.le.trans (h2.trans h_loc_14981)))
  have h_loc_15429 : γ + 1 ≤ e * δ := by
    have h1 : (e : ℝ) * (x - 1) < e * δ := mul_lt_mul_of_pos_left h_lt_401 (by rw [heR]; positivity)
    have h2 : (e : ℝ) * (x - 1) = M * (i * θ) + x - (N * M + 1) := by rw [heR, ← h_le_3333]; ring
    have : ((γ + 1 : ℕ) : ℝ) < (e * δ : ℕ) := by push_cast; linarith
    exact_mod_cast this.le
  have hBe : four_parameter_polynomial_complexity_bound 1 (m + 1) M = m.factorial * e ^ (m + 1) := by simp [four_parameter_polynomial_complexity_bound, he]
  have hp : (1 * m).factorial * e ^ (1 * m) ≤ p := by
    rw [one_mul]
    refine le_trans ?_ (hBe ▸ hB).le
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
  have hQi : Q ^ i ∈ weight_filtration_1 p _ K 1 (γ : ℝ) := by
    refine mem_iff_support_weight_le.2 fun a ha => (mem_iff_support_weight_le.1 (pow_mem_weight_filtration_2 hQ hi1) a ha).trans ?_
    calc (i : ℝ) * (M * θ) = M * (i * θ) := by ring
      _ ≤ γ := h_loc_14981
  obtain ⟨ρ, R, hρ, hlo_118, hRs, h_mem_1190, h_loc_23105⟩ :=
    int_109 p K 1 m (Q ^ i) γ δ e (pow_ne_zero _ h_ne_zero_368) hQi hδ1 h_le_5759 h_loc_15429 hp
  refine hlo_118 (hL p K m (four_parameter_polynomial_complexity_bound 1 (m + 1) M) (ρ * δ) R hB (by positivity) hRs ?_ fun ω hω => ?_)
  · refine mem_iff_support_weight_le.2 fun a ha => (mem_iff_support_weight_le.1 h_loc_23105 a ha).trans ?_
    have h_le_6792 : γ ≤ e * δ := by omega
    have : γ * (1 * m).factorial * e ^ (1 * m) * ρ ≤ four_parameter_polynomial_complexity_bound 1 (m + 1) M * (ρ * δ) := by
      rw [hBe, one_mul]
      calc γ * m.factorial * e ^ m * ρ ≤ e * δ * m.factorial * e ^ m * ρ := by gcongr
        _ = m.factorial * e ^ (m + 1) * (ρ * δ) := by ring
    exact_mod_cast this
  ·
    set q := RingHom.ker (ev K (exponent_vector 1 (m + 1)) (integer_witt_lift p K ω)) with hq
    have h_mem_1267 : Q ^ i ∈ weight_filtration_submodule _ K (integer_witt_lift p K ω) 1 (i * θ) := by
      refine Submodule.mem_comap.2 ?_
      rw [AlgHom.toLinearMap_apply, map_pow]
      exact pow_mem_weighted_space (Submodule.mem_comap.1 (h_lt_654 ω hω)) hi1
    have h_loc_11879 : ∀ c : ℝ, c ≤ i * θ → polynomial_threshold_ideal p c (Q ^ i) ≤ q := by
      intro c hc
      refine Ideal.span_le.2 ?_
      rintro _ ⟨I, hI, rfl⟩
      exact RingHom.mem_ker.2 ((eval_derivative_eq_zero.1 h_mem_1267) I (hI.trans hc))
    have hc : ((2 * (((1 : ℕ) : ℝ) * m) + 1) * δ : ℝ) + δ ≤ i * θ := by
      have h1 := mul_le_mul_of_nonneg_left h_loc_5722 lie_103.le
      calc _ = N * δ := by rw [hN]; push_cast; ring
        _ ≤ N * x := h1
        _ = i * θ := h_le_3333
    have hix := hI p K 1 (m + 1) q (Q ^ i) R _ δ ρ hρ (h_loc_11879 _ hc) h_mem_1190
    exact eval_derivative_eq_zero.2 fun I hI' => RingHom.mem_ker.1 (hix I hI')

end w_arith.MultivariatePolynomialCoefficients

end

end
