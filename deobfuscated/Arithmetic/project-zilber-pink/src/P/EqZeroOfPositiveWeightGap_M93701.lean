import P.TrivialPolynomialReduction_M00775

open MvPolynomial Finsupp
noncomputable section
namespace w_arith.MultivariatePolynomialCoefficients
open Ari_102.Pri_101.PolynomialElimination_2

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ}

private theorem eq_zero_of_positive_weight_gap {Q : Pol_101 K (exponent_vector 1 n)} {y : WittCoordinateLift p (Fin 1) K} {θ : ℝ} (hθ : 0 < θ)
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
  rw [degree_zero_1, Module.End.one_apply, hC, ev, aeval_C, Algebra.algebraMap_self, RingHom.id_apply] at h0
  rw [hC, h0, C_0]

private theorem pow_mem_weight_filtration_2 {ι : Type} {dep : ι → ℕ} {Q : Pol_101 K dep} {γ : ℝ} (h : Q ∈ weight_filtration_1 p dep K 1 γ) {k : ℕ}
    (hk : 1 ≤ k) : Q ^ k ∈ weight_filtration_1 p dep K 1 (k * γ) := by
  induction k, hk using Nat.le_induction with
  | base => simpa using h
  | succ k _ ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact mul_mem_weight_filtration_add_2 ih h

private theorem pow_mem_weighted_space {ι : Type} {dep : ι → ℕ} {Q : Pol_101 K dep} {θ : ℝ} (h : Q ∈ weighted_polynomial_space p dep K 1 θ) {k : ℕ}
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
    have h1 : x ≤ N * x := le_mul_of_one_le_left hx0 (by rw [hN]; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])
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
