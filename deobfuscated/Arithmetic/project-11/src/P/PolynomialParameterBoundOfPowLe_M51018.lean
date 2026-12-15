import P.AbsoluteValueOfGaloisModel_M25305
import P.FiniteSupportTransfer_M43541
import P.ValuationEqOneIffExponentZero_M30502
import P.PrimeExponentEqRamificationIndex_M71140
import P.FramedExponentData_M59768

section

noncomputable section
namespace ExplicitBounds_1.NumberFieldPolynomials_7.bounded_directional_polynomial_tests
open NumberField IsDedekindDomain NumberFieldPolynomials_7.dedekind_domain_field_condition_2
  NumberFieldPolynomials_7.MarkedSubalgebraFamily

namespace number_ring_arithmetic_condition_1

open DedekindArithmetic_5

theorem prime_extension_unique {F : Type} [Field F] [NumberField F] {P : IntegralPolynomialModel.number_field_prime_space F} {q q' : ℕ} (h
    : IntegralPolynomialModel.height_one_prime_extension_condition P q)
    (h' : IntegralPolynomialModel.height_one_prime_extension_condition P q') :
    q = q' := by
  by_contra eva_108
  have hc : IsCoprime (q : ℤ) (q' : ℤ) :=
      Nat.isCoprime_iff_coprime.2 ((Nat.coprime_primes h.1 h'.1).2 eva_108)
  obtain ⟨u, u', h_ne_zero_489⟩ := hc.map (Int.castRingHom (𝓞 F))
  have h1 : (1 : 𝓞 F) ∈ P.asIdeal := by
    rw [← h_ne_zero_489]
    exact P.asIdeal.add_mem (P.asIdeal.mul_mem_left _ (by simpa using h.2))
      (P.asIdeal.mul_mem_left _ (by simpa using h'.2))
  exact P.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h1)

theorem finite_places_ge_two (F : Type) [Field F] [NumberField F] :
    {q : Nat.Primes | ∃ P : IntegralPolynomialModel.number_field_prime_space F, IntegralPolynomialModel.height_one_prime_extension_condition P q ∧ IntegralPolynomialModel.submodule_exponent P
        ((q : ℕ) : F) ≠ 1}.Finite := by
  have hD : differentIdeal ℤ (𝓞 F) ≠ 0 := differentIdeal_ne_bot
  refine ((Ideal.finite_factors hD).biUnion fun P _ =>
    (?_ : {q : Nat.Primes | IntegralPolynomialModel.height_one_prime_extension_condition P q}.Subsingleton).finite).subset ?_
  · exact fun q hq q' hq' => Subtype.ext (prime_extension_unique hq hq')
  · rintro q ⟨P, hP, eva_108⟩
    refine Set.mem_biUnion (x := P) ?_ hP
    change P.asIdeal ∣ differentIdeal ℤ (𝓞 F)
    rw [dvd_differentIdeal_iff]
    intro h_loc_23147
    apply eva_108
    rw [MarkedSubalgebraFamily.MarkedSubalgebra.prime_exponent_eq_ramification_index P hP.1 hP.2,
        Ideal.ramificationIdx_eq_one_of_isUnramifiedAt]
    rfl

theorem valuation_conjugate_eq_one_off_exceptional {L : Type} [Field L] [NumberField L] {y : L} {w :
    IntegralPolynomialModel.number_field_prime_space L}
    {q : Nat.Primes}
    (hw : IntegralPolynomialModel.height_one_prime_extension_condition w q) (hq : q ∉ MarkedSubalgebraFamily.DedekindExtensions.tuple_exceptional_places y) (g : L ≃ₐ[ℚ] L) :
        w.valuation L (g y) = 1 := by
  rw [← MarkedSubalgebraFamily.DedekindExtensions.valuation_transform_finite_place]
  by_contra h
  exact hq ⟨MarkedSubalgebraFamily.DedekindExtensions.transform_finite_place g w, MarkedSubalgebraFamily.DedekindExtensions.prime_extension_transform g hw,
      h⟩

theorem det_embedding_matrix_comp {F L : Type} [Field F] [NumberField F] [Field L] [CharZero L] {d s : ℕ}
    (x₀ : F)
    (ψ : Fin s → (F →ₐ[ℚ] L)) (u : Fin s → Fin d → ℚ) (g : L ≃ₐ[ℚ] L) :
    (embedding_evaluation_matrix x₀ (fun a => (g : L →ₐ[ℚ] L).comp (ψ a)) u).det = g (embedding_evaluation_matrix x₀ ψ u).det := by
  rw [AlgEquiv.map_det]
  rfl

theorem submodule_exponent_local_factor {F : Type} [Field F] [NumberField F] (P : IntegralPolynomialModel.number_field_prime_space F) (q : ℕ) (x₀ :
    F) :
    finite_place_element_weight P q x₀ = if P.valuation F x₀ = 1 ∧ P.valuation F (x₀ - 1) =
        1 then 1 - 1 / (IntegralPolynomialModel.submodule_exponent P (q : F) : ℝ) else 1 := by
  unfold finite_place_element_weight
  split_ifs <;> rfl

theorem frame_bound_mono {G : Type} [Fintype G] [Nonempty G] (f : G → ℝ) {c : ℝ} (h : ∀ g, f g ≤ c) :
    (∑ g, f g) / Nat.card G ≤ c := by
  have hn : (0 : ℝ) < Nat.card G := by exact_mod_cast Nat.card_pos
  rw [div_le_iff₀ hn, Nat.card_eq_fintype_card]
  calc ∑ g, f g ≤ ∑ _g : G, c := Finset.sum_le_sum fun g _ => h g
    _ = c * Fintype.card G := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

theorem log_four_mul_pow_le {d : ℕ} (hd : 1 ≤ d) : Real.log (4 * d * 4 ^ d) ≤ 5 * d := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h4 : Real.log 4 ≤ 2 := by
    have : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    rw [this]
    linarith [Real.log_two_lt_d9]
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
      Real.log_pow]
  have := Real.log_le_self (Nat.cast_nonneg d : (0 : ℝ) ≤ d)
  have h_loc_2751 : (d : ℝ) * Real.log 4 ≤ d * 2 := mul_le_mul_of_nonneg_left h4 (by positivity)
  linarith

theorem padic_val_nat_factorial_le {q : ℕ} (hq : q.Prime) (d : ℕ) :
    padicValNat q d.factorial ≤ d := by
  have := Fact.mk hq
  have h := sub_one_mul_padicValNat_factorial (p := q) d
  have h1 : 1 ≤ q - 1 := by have := hq.two_le; omega
  calc padicValNat q d.factorial ≤ (q - 1) * padicValNat q d.factorial :=
        Nat.le_mul_of_pos_left _ h1
    _ ≤ d := by rw [h]; exact Nat.sub_le _ _

theorem power_error_bound {d s q : ℕ} (hd : 1 ≤ d) (hs : s ≤ d) (hq : q.Prime) (h_loc_3709 : q ≤ d) :
    (s * (1 + d * (padicValNat q d.factorial + Real.logb q (4 * d * 4 ^ d))) : ℝ) * Real.log q ≤
        7 * d ^ 4 := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hs' : (s : ℝ) ≤ d := by exact_mod_cast hs
  have hlq : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq.one_lt)
  have h_loc_16624 : Real.logb q (4 * d * 4 ^ d) * Real.log q = Real.log (4 * d * 4 ^ d) := by
    rw [Real.logb, div_mul_cancel₀ _ hlq.ne']
  have h_le_931 : Real.log q ≤ d := by
    have := Real.log_le_sub_one_of_pos (by exact_mod_cast hq.pos : (0 : ℝ) < q)
    have : (q : ℝ) ≤ d := by exact_mod_cast h_loc_3709
    linarith
  have wed_100 : (padicValNat q d.factorial : ℝ) ≤ d := by exact_mod_cast padic_val_nat_factorial_le hq d
  have hK := log_four_mul_pow_le hd
  have hK0 : 0 ≤ Real.log (4 * d * 4 ^ d) := Real.log_nonneg (by
    have : (1 : ℝ) ≤ 4 ^ d := one_le_pow₀ (by norm_num)
    nlinarith)
  have e : (s * (1 + d * (padicValNat q d.factorial + Real.logb q (4 * d * 4 ^ d))) : ℝ) *
      Real.log q = s * Real.log q + s * d *
          (padicValNat q d.factorial * Real.log q) + s * d * Real.log (4 * d * 4 ^ d) := by
    rw [← h_loc_16624]; ring
  have h0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have height_cons_one_le_sum : (0 : ℝ) ≤ padicValNat q d.factorial := Nat.cast_nonneg _
  have t1 : (s : ℝ) * Real.log q ≤ d * d := mul_le_mul hs' h_le_931 hlq.le (by linarith)
  have t2 : (padicValNat q d.factorial : ℝ) * Real.log q ≤ d * d :=
      mul_le_mul wed_100 h_le_931 hlq.le (by linarith)
  have matrix_submodule_bound_combined : (s : ℝ) * d ≤ d * d := mul_le_mul_of_nonneg_right hs' (by linarith)
  have integral_base_of_positive_level : (s : ℝ) * d * (padicValNat q d.factorial * Real.log q) ≤ d * d * (d * d) :=
    mul_le_mul matrix_submodule_bound_combined t2 (mul_nonneg height_cons_one_le_sum hlq.le) (by positivity)
  have valuation_of_lie_reduction_1 : (s : ℝ) * d * Real.log (4 * d * 4 ^ d) ≤ d * d * (5 * d) :=
      mul_le_mul matrix_submodule_bound_combined hK hK0 (by positivity)
  have h_diff_20 : (1 : ℝ) ≤ d * d := by nlinarith
  have has_deriv_at_linear_mul_difference : (d : ℝ) * d ≤ d ^ 4 := by
    calc (d : ℝ) * d = d * d * 1 := by ring
      _ ≤ d * d * (d * d) := mul_le_mul_of_nonneg_left h_diff_20 (by positivity)
      _ = d ^ 4 := by ring
  have hlo_173 : (d : ℝ) * d * (5 * d) ≤ 5 * d ^ 4 := by
    have : (d : ℝ) ^ 3 ≤ d ^ 4 := pow_le_pow_right₀ hd' (by norm_num)
    nlinarith
  rw [e]
  nlinarith

theorem pol_103 {d s : ℕ} (hd : 1 ≤ d) (hs : s ≤ d) :
    s * Real.log 2 + (d + 1) * (7 * d ^ 4) +
        (s * (d * Real.log (4 * d * 4 ^ d) + 2 * Real.log 2) + Real.log s.factorial) ≤
            (degree_cutoff d : ℝ) := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hs' : (s : ℝ) ≤ d := by exact_mod_cast hs
  have h0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have exc_100 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have h_le_6659 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  have hK := log_four_mul_pow_le hd
  have hfac : Real.log s.factorial ≤ d.factorial := by
    refine (Real.log_le_self (Nat.cast_nonneg _)).trans ?_
    exact_mod_cast Nat.factorial_le hs
  have a1 : (s : ℝ) * Real.log 2 ≤ d := by nlinarith
  have a2 : (s : ℝ) * (d * Real.log (4 * d * 4 ^ d) + 2 * Real.log 2) ≤ d * (d * (5 * d) + 2) := by
    have : (d : ℝ) * Real.log (4 * d * 4 ^ d) + 2 * Real.log 2 ≤ d * (5 * d) + 2 := by
      have := mul_le_mul_of_nonneg_left hK (by linarith : (0 : ℝ) ≤ d)
      linarith
    have hp : 0 ≤ (d : ℝ) * Real.log (4 * d * 4 ^ d) + 2 * Real.log 2 := by
      have hK0 : 0 ≤ Real.log (4 * d * 4 ^ d) := Real.log_nonneg (by
        have : (1 : ℝ) ≤ 4 ^ d := one_le_pow₀ (by norm_num)
        nlinarith)
      positivity
    exact mul_le_mul hs' this hp (by linarith)
  have h_loc_17422 : s * Real.log 2 + (d + 1) * (7 * d ^ 4) +
      (s * (d * Real.log (4 * d * 4 ^ d) + 2 * Real.log 2) + Real.log s.factorial) ≤
      ((22 * d ^ 5 + d.factorial : ℕ) : ℝ) := by
    push_cast
    have p1 : (d : ℝ) ≤ d ^ 5 := by
      calc (d : ℝ) = d ^ 1 := (pow_one _).symm
        _ ≤ d ^ 5 := pow_le_pow_right₀ hd' (by norm_num)
    have projection_eq_of_bracket_eq_zero : (d : ℝ) ^ 3 ≤ d ^ 5 := pow_le_pow_right₀ hd' (by norm_num)
    have transpose_mul_form_eq_form_mul : (d : ℝ) ^ 4 ≤ d ^ 5 := pow_le_pow_right₀ hd' (by norm_num)
    have e2 : (d : ℝ) * (d * (5 * d) + 2) = 5 * d ^ 3 + 2 * d := by ring
    have spe_100 : ((d : ℝ) + 1) * (7 * d ^ 4) = 7 * d ^ 5 + 7 * d ^ 4 := by ring
    nlinarith
  refine h_loc_17422.trans ?_
  have hN : 24 ≤ (d + 3).factorial := by
    have := Nat.factorial_le (show 4 ≤ d + 3 by omega)
    simpa [Nat.factorial] using this
  have h_le_4383 : d ≤ (d + 3).factorial := (by omega : d ≤ d + 3).trans (Nat.self_le_factorial _)
  have hfN : d.factorial ≤ (d + 3).factorial := Nat.factorial_le (by omega)
  have key : 22 * d ^ 5 + d.factorial ≤ (d + 3).factorial ^ 6 := by
    set N := (d + 3).factorial
    have bracket_quadratic_form_le : d ^ 5 ≤ N ^ 5 := Nat.pow_le_pow_left h_le_4383 5
    have definable_formula_exists_arrays : N ≤ N ^ 5 := Nat.le_self_pow (by norm_num) N
    have eva_104 : 23 * N ^ 5 ≤ N ^ 6 := by
      calc 23 * N ^ 5 ≤ N * N ^ 5 := Nat.mul_le_mul_right _ (by omega)
        _ = N ^ 6 := by ring
    omega
  unfold degree_cutoff
  exact_mod_cast key

end number_ring_arithmetic_condition_1

open number_ring_arithmetic_condition_1 DedekindArithmetic_5 in
theorem number_ring_condition_holds : number_ring_arithmetic_condition_1 := by
  intro h_loc_23403 hSM h_loc_10984 h_loc_10339 h_loc_6968 h_subset_71 hCA h_loc_6647 h_loc_13446 h_le_1577 F ι _ _ d s e x₀ v x V hd hx0 hx1 hli h_exists_154 hsym
  have h_mem_328 : rational_matrix_approximation d s e x₀ v x V := ⟨hd, hx0, hx1, hli, h_exists_154, hsym⟩
  have exists_normalized_moment_derivative : 1 ≤ d := hd ▸ Module.finrank_pos
  have module_condition_of_valuation_and_aut : s ≤ d := by
    have := hli.fintype_card_le_finrank
    simpa using this
  obtain ⟨L, _, _, _, ⟨σ⟩⟩ := h_loc_23403 F d hd
  obtain ⟨A, hA⟩ := hSM F L d s x₀ σ v hd hli fun b => by
    obtain ⟨γ, hγ⟩ := h_exists_154 (Pi.single b 1)
    refine ⟨γ, ?_⟩
    have hu : (fun l => ∑ b', (Pi.single b (1 : ℚ) : Fin s → ℚ) b' * v b' l) = v b := by
      funext l
      simp [Pi.single_apply]
    rwa [hu] at hγ
  set M := (embedding_evaluation_matrix x₀ (fun a => σ (A a)) v).det
  have first_period_eq : M ≠ 0 := hA
  set ψ : (L ≃ₐ[ℚ] L) → Fin s → (F →ₐ[ℚ] L) := fun g a => (g : L →ₐ[ℚ] L).comp (σ (A a))
  have h_loc_14991 : ∀ g (C : Matrix (Fin s) (Fin s) ℚ), (embedding_evaluation_matrix x₀ (ψ g) (C * v)).det =
      (C.det : L) * g M := fun g C => by
    rw [h_loc_10984 F L d s x₀ (ψ g) C v]
    exact congrArg _ (det_embedding_matrix_comp x₀ (fun a => σ (A a)) v g)
  have hψ : ∀ g a y, ψ g a y = g (σ (A a) y) := fun _ _ _ => rfl
  have h_le_8841 : ∀ g : L ≃ₐ[ℚ] L, g M ≠ 0 := fun g => (map_ne_zero g).2 first_period_eq
  have h_ne_zero_10 : ∀ g, (embedding_evaluation_matrix x₀ (ψ g) v).det ≠ 0 := fun g => by
    rw [show (embedding_evaluation_matrix x₀ (ψ g) v).det = g M from det_embedding_matrix_comp x₀ (fun a => σ (A a)) v g]
    exact h_le_8841 g
  have h_loc_2435 : ∀ q : Nat.Primes, ∃ w : IntegralPolynomialModel.number_field_prime_space L, IntegralPolynomialModel.height_one_prime_extension_condition w q :=
      fun q => MarkedSubalgebraFamily.DedekindExtensions.specialization_comparison q.2
  choose w hw using h_loc_2435
  obtain ⟨τ⟩ : Nonempty (L →+* ℂ) := inferInstance
  have h_exists_172 :=
      fun (q : Nat.Primes) (g : L ≃ₐ[ℚ] L) (a : Fin s) =>
          MarkedSubalgebraFamily.DedekindExtensions.exists_uniform_section_delta (ψ g a) (hw q)
  choose P hP using h_exists_172
  have h_le_6533 : ∀ a, σ (A a) x₀ ≠ 0 := fun a => (map_ne_zero (σ (A a))).2 hx0
  have hσ1 : ∀ a, 1 - σ (A a) x₀ ≠ 0 := fun a => by
    rw [← map_one (σ (A a)), ← map_sub]
    exact (map_ne_zero (σ (A a))).2 (sub_ne_zero.2 hx1.symm)
  have hfin : ((⋃ a : Fin s, MarkedSubalgebraFamily.DedekindExtensions.tuple_exceptional_places (σ (A a) x₀) ∪
      MarkedSubalgebraFamily.DedekindExtensions.tuple_exceptional_places
          (1 - σ (A a) x₀)) ∪ MarkedSubalgebraFamily.DedekindExtensions.tuple_exceptional_places M ∪
      {q : Nat.Primes | ∃ Q : IntegralPolynomialModel.number_field_prime_space F, IntegralPolynomialModel.height_one_prime_extension_condition Q q ∧ IntegralPolynomialModel.submodule_exponent
          Q ((q : ℕ) : F) ≠ 1}).Finite :=
    ((Set.finite_iUnion
        fun a => (MarkedSubalgebraFamily.DedekindExtensions.exceptional_places_finite (h_le_6533 a)).union
            (MarkedSubalgebraFamily.DedekindExtensions.exceptional_places_finite (hσ1 a))).union
      (MarkedSubalgebraFamily.DedekindExtensions.exceptional_places_finite first_period_eq)).union (finite_places_ge_two F)
  obtain ⟨S, h_loc_17124⟩ : ∃ S : Finset Nat.Primes, S = (Finset.range (d + 1)).preimage
      (fun q : Nat.Primes => (q : ℕ)) (fun _ _ _ _ h => Subtype.ext h) ∪ hfin.toFinset :=
    ⟨_, rfl⟩
  have hoff : ∀ q ∉ S, d < (q : ℕ) ∧ (∀ a, q ∉ MarkedSubalgebraFamily.DedekindExtensions.tuple_exceptional_places (σ (A a) x₀) ∧
      q ∉ MarkedSubalgebraFamily.DedekindExtensions.tuple_exceptional_places (1 - σ (A a) x₀)) ∧ q ∉
          MarkedSubalgebraFamily.DedekindExtensions.tuple_exceptional_places M ∧ ∀ Q : IntegralPolynomialModel.number_field_prime_space F,
              IntegralPolynomialModel.height_one_prime_extension_condition Q q →
          IntegralPolynomialModel.submodule_exponent Q ((q : ℕ) : F) = 1 := by
    intro q hq
    have h1 : q ∉ (Finset.range (d + 1)).preimage (fun q : Nat.Primes => (q : ℕ))
        (fun _ _ _ _ h => Subtype.ext h) := fun h => hq (h_loc_17124 ▸ Finset.mem_union_left _ h)
    have h2 : q ∉ hfin.toFinset := fun h => hq (h_loc_17124 ▸ Finset.mem_union_right _ h)
    replace h1 : ¬ (q : ℕ) < d + 1 := fun h => h1 (Finset.mem_preimage.2 (Finset.mem_range.2 h))
    rw [Set.Finite.mem_toFinset] at h2
    simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, not_or, not_exists, not_and,
        not_not] at h2
    exact ⟨by omega, h2.1.1, h2.1.2, h2.2⟩
  have hn : (0 : ℝ) < Nat.card (L ≃ₐ[ℚ] L) := by exact_mod_cast Nat.card_pos
  have h_loc_17684 := fun q : Nat.Primes => NumberFieldPolynomials_7.ideal_growth_bound.differential_exactness_over_number_field L (w q) q (hw q)
  have hunit : ∀ q ∉ S, ∀ (g : L ≃ₐ[ℚ] L) a, (w q).valuation L (g (σ (A a) x₀)) = 1 ∧
      (w q).valuation L (1 - g (σ (A a) x₀)) = 1 := by
    intro q hq g a
    refine ⟨valuation_conjugate_eq_one_off_exceptional (hw q) ((hoff q hq).2.1 a).1 g, ?_⟩
    rw [show 1 - g (σ (A a) x₀) = g (1 - σ (A a) x₀) by simp]
    exact valuation_conjugate_eq_one_off_exceptional (hw q) ((hoff q hq).2.1 a).2 g
  let filtered_independent_frame : Nat.Primes → (L ≃ₐ[ℚ] L) → ℝ :=
      fun q g => ∑ a, IntegralPolynomialModel.local_value (IntegralPolynomialModel.local_valuation_weight (w q) q) (g (σ (A a) x₀))
  let local_log_height : Nat.Primes → (L ≃ₐ[ℚ] L) → ℝ :=
      fun q g => if d < (q : ℕ) then ∑ a, finite_place_element_weight (P q g a) q x₀ else
    s * (1 + d * (padicValNat q d.factorial + Real.logb q (4 * d * 4 ^ d)))
  let local_congruence_of_intertwining : Nat.Primes → (L ≃ₐ[ℚ] L) → ℝ := fun q g => IntegralPolynomialModel.local_valuation_weight (w q) q (g M)
  let subspace_sup : (L ≃ₐ[ℚ] L) → ℝ :=
      fun g => ∑ a, IntegralPolynomialModel.local_value (fun y => -Real.log ‖τ y‖) (g (σ (A a) x₀))
  let m768693 : (L ≃ₐ[ℚ] L) → ℝ := fun g => -Real.log ‖τ (g M)‖
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = s * (d * Real.log (4 * d * 4 ^ d) + 2 * Real.log 2) + Real.log
      s.factorial :=
    ⟨_, rfl⟩
  have hloc : ∀ (q : Nat.Primes) g (C : Matrix (Fin s) (Fin s) ℚ), C.det ≠ 0 →
      (∀ a, finite_place_vector_condition q x ((C * V) a)) → filtered_independent_frame q g - local_log_height q g - local_congruence_of_intertwining q g ≤ padicValRat q C.det := by
    intro q g C hC h_loc_3002
    have hb : filtered_independent_frame q g - local_log_height q g ≤ IntegralPolynomialModel.local_valuation_weight (w q) q (embedding_evaluation_matrix x₀ (ψ g) (C *
        v)).det := by
      by_cases hq : d < (q : ℕ)
      · have := h_loc_10339 F L ι d s e x₀ v x V (ψ g) (P q g) (w q) q C h_mem_328 (hw q) hq (hP q g)
            (h_ne_zero_10 g) hC h_loc_3002
        simp only [local_log_height, ite_eq_left hq, filtered_independent_frame, ← Finset.sum_sub_distrib]
        exact this
      · have := h_loc_6968 F L ι d s e x₀ v x V (ψ g) (w q) q C h_mem_328 (hw q) (h_ne_zero_10 g) hC h_loc_3002
        simp only [local_log_height, ite_eq_right hq, filtered_independent_frame]
        exact this
    have hC' : ((C.det : ℚ) : L) ≠ 0 := by exact_mod_cast hC
    rw [h_loc_14991, (h_loc_17684 q).2.1 _ _ hC' (h_le_8841 g), (h_loc_17684 q).1 _ hC] at hb
    simp only [local_congruence_of_intertwining]
    linarith
  have hinf : ∀ g (C : Matrix (Fin s) (Fin s) ℚ), C.det ≠ 0 → (∀ a l, |(C * V) a l / x l| ≤ 1) →
      subspace_sup g - K - m768693 g ≤ -Real.log |(C.det : ℝ)| := by
    intro g C hC eval2_smul_of_is_homogeneous
    have := h_subset_71 F L ι d s e x₀ v x V (ψ g) τ C h_mem_328 (h_ne_zero_10 g) hC eval2_smul_of_is_homogeneous
    have h1 : |((C.det : ℚ) : ℝ)| ≠ 0 := abs_ne_zero.2 (by exact_mod_cast hC)
    have h2 : ‖τ (g M)‖ ≠ 0 := norm_ne_zero_iff.2 ((map_ne_zero τ).2 (h_le_8841 g))
    rw [h_loc_14991, map_mul, map_ratCast, norm_mul, Complex.norm_ratCast, Real.log_mul h1 h2,
        ← hK] at this
    simp only [hψ] at this
    simp only [subspace_sup, m768693]
    linarith
  let o : Nat.Primes → ℝ := fun q =>
    if q ∈ S then (∑ g, (filtered_independent_frame q g - local_log_height q g - local_congruence_of_intertwining q g)) / Nat.card (L ≃ₐ[ℚ] L) else 0
  let o' : ℝ := (∑ g, (subspace_sup g - K - m768693 g)) / Nat.card (L ≃ₐ[ℚ] L)
  refine ⟨S, o, o', fun q hq => by simp [o, hq], ?_, fun C hC => ⟨fun q h_loc_3002 => ?_, fun eval2_smul_of_is_homogeneous => ?_⟩⟩
  rotate_left
  · by_cases h_mem_1460 : q ∈ S
    · simp only [o, ite_eq_left h_mem_1460]
      exact frame_bound_mono _ fun g => hloc q g C hC h_loc_3002
    · simp only [o, ite_eq_right h_mem_1460]
      have h := hloc q 1 C hC h_loc_3002
      obtain ⟨h_loc_3709, -, hMq, h_loc_2301⟩ := hoff q h_mem_1460
      have hc : filtered_independent_frame q 1 = 0 := by
        refine Finset.sum_eq_zero fun a _ => ?_
        have hu := hunit q h_mem_1460 1 a
        have h0 := ((h_loc_17684 q).2.2 _ ((map_ne_zero _).2 (h_le_6533 a))).2.1 hu.1
        have h1 := ((h_loc_17684 q).2.2 _ (by simpa using hσ1 a)).2.1 hu.2
        simp only [IntegralPolynomialModel.local_value, h0, h1, max_self, neg_zero, add_zero, sub_zero]
      have hl : local_log_height q 1 = 0 := by
        simp only [local_log_height, ite_eq_left h_loc_3709]
        refine Finset.sum_eq_zero fun a _ => ?_
        have hPa := hP q 1 a
        have over_object : IntegralPolynomialModel.height_one_prime_extension_condition (P q 1 a) q := ⟨q.2,
            (MarkedSubalgebraFamily.DedekindExtensions.valuation_nat_lt_one_iff_mem_prime _ q).1 ((hPa q).2 (by
          rw [map_natCast]
          exact (MarkedSubalgebraFamily.DedekindExtensions.valuation_nat_lt_one_iff_mem_prime _ q).2 (hw q).2))⟩
        have height_cons_one_le_sum : (P q 1 a).valuation F x₀ = 1 :=
            (MarkedSubalgebraFamily.DedekindExtensions.valuation_eq_one_iff_2 hPa hx0).2 (hunit q h_mem_1460 1 a).1
        have hv1 : (P q 1 a).valuation F (x₀ - 1) = 1 := by
          refine (MarkedSubalgebraFamily.DedekindExtensions.valuation_eq_one_iff_2 hPa (sub_ne_zero.2 hx1)).2
              ?_
          rw [map_sub, map_one, Valuation.map_sub_swap]
          exact (hunit q h_mem_1460 1 a).2
        rw [submodule_exponent_local_factor, ite_eq_left ⟨height_cons_one_le_sum, hv1⟩, h_loc_2301 _ over_object]
        simp
      have hm : local_congruence_of_intertwining q 1 = 0 := by
        simp only [local_congruence_of_intertwining, AlgEquiv.one_apply]
        exact MarkedSubalgebraFamily.DedekindExtensions.local_weight_eq_zero_off_exceptional (hw q) hMq
      rw [hc, hl, hm] at h
      linarith
  · exact frame_bound_mono _ fun g => hinf g C hC eval2_smul_of_is_homogeneous
  · have hT : ∑ q ∈ S, o q * Real.log (q : ℕ) + o' =
        MarkedSubalgebraFamily.DedekindArithmetic_5.lie_word_functional_of_graph_condition S
            (fun q g => filtered_independent_frame q g - local_log_height q g - local_congruence_of_intertwining q g) (fun g => subspace_sup g - K - m768693 g) / Nat.card
            (L ≃ₐ[ℚ] L) := by
      simp only [MarkedSubalgebraFamily.DedekindArithmetic_5.lie_word_functional_of_graph_condition, o, o']
      rw [add_div, Finset.sum_div S]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun q hq => ?_) rfl
      rw [ite_eq_left hq, div_mul_eq_mul_div, Finset.sum_mul]
    have hsplit : MarkedSubalgebraFamily.DedekindArithmetic_5.lie_word_functional_of_graph_condition S
        (fun q g => filtered_independent_frame q g - local_log_height q g - local_congruence_of_intertwining q g) (fun g => subspace_sup g - K - m768693 g) =
        MarkedSubalgebraFamily.DedekindArithmetic_5.lie_word_functional_of_graph_condition S filtered_independent_frame subspace_sup - ∑ q ∈ S, ∑ g, local_log_height q g * Real.log (q : ℕ) -
            Nat.card (L ≃ₐ[ℚ] L) * K -
          MarkedSubalgebraFamily.DedekindArithmetic_5.lie_word_functional_of_graph_condition S local_congruence_of_intertwining m768693 := by
      simp only [MarkedSubalgebraFamily.DedekindArithmetic_5.lie_word_functional_of_graph_condition, sub_mul, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_univ,
        nsmul_eq_mul, Nat.card_eq_fintype_card]
      ring
    have h1 : (s : ℝ) * ((AbcStatement_1.ht x₀ - Real.log 2) * Nat.card (L ≃ₐ[ℚ] L)) ≤
        MarkedSubalgebraFamily.DedekindArithmetic_5.lie_word_functional_of_graph_condition S filtered_independent_frame subspace_sup := by
      have he : MarkedSubalgebraFamily.DedekindArithmetic_5.lie_word_functional_of_graph_condition S filtered_independent_frame subspace_sup = ∑ a,
          MarkedSubalgebraFamily.DedekindArithmetic_5.lie_word_functional_of_graph_condition S
              (fun q g => IntegralPolynomialModel.local_value (IntegralPolynomialModel.local_valuation_weight (w q) q) (g (σ (A a) x₀)))
          (fun g => IntegralPolynomialModel.local_value (fun y => -Real.log ‖τ y‖) (g (σ (A a) x₀))) := by
        rw [← MarkedSubalgebraFamily.DedekindArithmetic_5.conditional_complexity_sum S Finset.univ
            (fun a q g => IntegralPolynomialModel.local_value (IntegralPolynomialModel.local_valuation_weight (w q) q) (g (σ (A a) x₀)))
          (fun a g => IntegralPolynomialModel.local_value (fun y => -Real.log ‖τ y‖) (g (σ (A a) x₀)))]
        congr 1
        · funext q g
          simp [filtered_independent_frame, Finset.sum_apply]
        · funext g
          simp [subspace_sup, Finset.sum_apply]
      rw [he]
      have hper : ∀ a, (AbcStatement_1.ht x₀ - Real.log 2) * Nat.card (L ≃ₐ[ℚ] L) ≤
          MarkedSubalgebraFamily.DedekindArithmetic_5.lie_word_functional_of_graph_condition S
              (fun q g => IntegralPolynomialModel.local_value (IntegralPolynomialModel.local_valuation_weight (w q) q) (g (σ (A a) x₀)))
            (fun g => IntegralPolynomialModel.local_value (fun y => -Real.log ‖τ y‖) (g (σ (A a) x₀))) := by
        intro a
        have := hCA L F (σ (A a)) w τ x₀ S hw hx0 hx1 (fun q hq g => hunit q hq g a)
        simp only [finsum_eq_sum_of_fintype] at this
        rw [le_div_iff₀ hn] at this
        exact this
      calc (s : ℝ) * ((AbcStatement_1.ht x₀ - Real.log 2) * Nat.card (L ≃ₐ[ℚ] L)) =
            ∑ _a : Fin s, (AbcStatement_1.ht x₀ - Real.log 2) * Nat.card (L ≃ₐ[ℚ] L) := by simp
        _ ≤ _ := Finset.sum_le_sum fun a _ => hper a
    have h2 : ∑ q ∈ S, ∑ g, local_log_height q g * Real.log (q : ℕ) ≤
        Nat.card (L ≃ₐ[ℚ] L) * (s * (AbcStatement_1.logarithmicRadical_1 x₀ + Real.log |(discr F : ℝ)| / d)) +
          Nat.card (L ≃ₐ[ℚ] L) * ((d + 1) * (7 * d ^ 4)) := by
      rw [← Finset.sum_filter_add_sum_filter_not S (fun q : Nat.Primes => d < (q : ℕ))]
      refine add_le_add ?_ ?_
      · have hr : ∀ a, ∑ q ∈ S.filter (fun q : Nat.Primes => d < (q : ℕ)), ∑ g,
            finite_place_element_weight (P q g a) q x₀ * Real.log (q : ℕ) ≤
              Nat.card (L ≃ₐ[ℚ] L) * (AbcStatement_1.logarithmicRadical_1 x₀ + Real.log |(discr F : ℝ)| / d) := by
          intro a
          have := h_le_1577 h_loc_13446 L F (σ (A a)) w x₀ (fun q g => P q g a)
              (S.filter fun q : Nat.Primes => d < (q : ℕ))
            hw hx0 hx1 (fun q g y => hP q g a y)
          simp only [finsum_eq_sum_of_fintype, hd] at this
          rw [div_le_iff₀ hn] at this
          simp only [submodule_exponent_local_factor]
          linarith
        calc ∑ q ∈ S.filter (fun q : Nat.Primes => d < (q : ℕ)), ∑ g, local_log_height q g * Real.log (q : ℕ) =
              ∑ q ∈ S.filter (fun q : Nat.Primes => d < (q : ℕ)), ∑ g, ∑ a,
                finite_place_element_weight (P q g a) q x₀ * Real.log (q : ℕ) :=
            Finset.sum_congr rfl fun q hq => Finset.sum_congr rfl fun g _ => by
              simp only [local_log_height, ite_eq_left (Finset.mem_filter.1 hq).2, Finset.sum_mul]
          _ = ∑ q ∈ S.filter (fun q : Nat.Primes => d < (q : ℕ)), ∑ a, ∑ g,
                finite_place_element_weight (P q g a) q x₀ * Real.log (q : ℕ) :=
            Finset.sum_congr rfl fun q _ => Finset.sum_comm
          _ = ∑ a, ∑ q ∈ S.filter (fun q : Nat.Primes => d < (q : ℕ)), ∑ g,
                finite_place_element_weight (P q g a) q x₀ * Real.log (q : ℕ) := Finset.sum_comm
          _ ≤ ∑ _a : Fin s, Nat.card (L ≃ₐ[ℚ] L) *
              (AbcStatement_1.logarithmicRadical_1 x₀ + Real.log |(discr F : ℝ)| / d) :=
            Finset.sum_le_sum fun a _ => hr a
          _ = _ := by simp; ring
      · have hcard : (S.filter fun q : Nat.Primes => ¬ d < (q : ℕ)).card ≤ d + 1 := by
          have := Finset.card_le_card_of_injOn (s := S.filter fun q : Nat.Primes => ¬ d < (q : ℕ))
            (t := Finset.range (d + 1)) (fun q : Nat.Primes => (q : ℕ))
            (fun q hq => by
              rw [Finset.mem_coe, Finset.mem_filter] at hq
              rw [Finset.mem_coe, Finset.mem_range]
              show (q : ℕ) < d + 1
              omega)
            (fun a _ b _ hab => Subtype.ext hab)
          simpa using this
        calc ∑ q ∈ S.filter (fun q : Nat.Primes => ¬ d < (q : ℕ)), ∑ g, local_log_height q g * Real.log (q : ℕ)
            ≤ ∑ q ∈ S.filter (fun q : Nat.Primes => ¬ d < (q : ℕ)),
                (Nat.card (L ≃ₐ[ℚ] L) : ℝ) * (7 * d ^ 4) := by
              refine Finset.sum_le_sum fun q hq => ?_
              have h_loc_3709 := (Finset.mem_filter.1 hq).2
              simp only [local_log_height, ite_eq_right h_loc_3709, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
                ← Nat.card_eq_fintype_card]
              exact mul_le_mul_of_nonneg_left (power_error_bound exists_normalized_moment_derivative module_condition_of_valuation_and_aut q.2 (by omega)) hn.le
          _ = (S.filter fun q : Nat.Primes => ¬ d < (q : ℕ)).card *
              (Nat.card (L ≃ₐ[ℚ] L) * (7 * d ^ 4)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (d + 1) * (Nat.card (L ≃ₐ[ℚ] L) * (7 * d ^ 4)) := by
              refine mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
          _ = _ := by ring
    have h3 : MarkedSubalgebraFamily.DedekindArithmetic_5.lie_word_functional_of_graph_condition S local_congruence_of_intertwining m768693 = 0 := by
      have := MarkedSubalgebraFamily.DedekindArithmetic_5.prime_value_mul_automorphism_card w τ id M S fun q hq g => by
        rw [id, ← MarkedSubalgebraFamily.DedekindExtensions.conjugate_place_weight]
        exact MarkedSubalgebraFamily.DedekindExtensions.local_weight_eq_zero_off_exceptional
            (MarkedSubalgebraFamily.DedekindExtensions.prime_extension_transform g (hw q)) (hoff q hq).2.2.1
      rw [h_loc_6647 L w τ M hw first_period_eq, zero_mul] at this
      exact this.symm
    have hc := mul_le_mul_of_nonneg_left (pol_103 exists_normalized_moment_derivative module_condition_of_valuation_and_aut) hn.le
    rw [← hK] at hc
    rw [hT, le_div_iff₀ hn, hsplit, h3]
    nlinarith

end ExplicitBounds_1.NumberFieldPolynomials_7.bounded_directional_polynomial_tests
