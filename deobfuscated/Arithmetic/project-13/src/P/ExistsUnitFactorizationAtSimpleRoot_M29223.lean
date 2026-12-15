import P.DominatedFunctional_M50448
import P.ValuationSumBound_M27158

noncomputable section
namespace w_arith.RelativeForm_1
open NumberField IsDedekindDomain NNReal

namespace finite_place_restriction

private lemma valuation_to_nnreal_eq_pow {e e' : ℝ≥0} (he : e ≠ 0) (lie_bracket_eq_zero_of_ne : e' ≠ 0) {f : ℕ} (hf : f ≠ 0)
    (hee : e' = e ^ f) (x : WithZero (Multiplicative ℤ)) :
    WithZeroMulInt.toNNReal lie_bracket_eq_zero_of_ne x = WithZeroMulInt.toNNReal he x ^ f := by
  subst hee
  by_cases hx : x = 0
  · rw [WithZeroMulInt.toNNReal_pos_apply _ hx, WithZeroMulInt.toNNReal_pos_apply _ hx, zero_pow hf]
  · rw [WithZeroMulInt.toNNReal_neg_apply _ hx, WithZeroMulInt.toNNReal_neg_apply _ hx,
        ← zpow_natCast,
      ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm]

variable {A B : Type} [Field A] [NumberField A] [Field B] [NumberField B] [Algebra A B]

private def contract_prime (Q : HeightOneSpectrum (𝓞 B)) : HeightOneSpectrum (𝓞 A) where
  asIdeal := Q.asIdeal.comap (algebraMap (𝓞 A) (𝓞 B))
  isPrime := Ideal.comap_isPrime _ _
  ne_bot := Ideal.IsMaximal.ne_bot_of_isIntegral_int _

private lemma exists_unit_factorization_at_simple_root (Q : HeightOneSpectrum (𝓞 B)) :
    ∃ m : ℕ, 0 < m ∧ ∀ z : A, FinitePlace.mk Q (algebraMap A B z) =
        FinitePlace.mk (contract_prime Q) z ^ m := by
  have : Q.asIdeal.LiesOver (contract_prime (A := A) Q).asIdeal := ⟨rfl⟩
  have hf := Ideal.absNorm_pow_inertiaDeg (contract_prime (A := A) Q).asIdeal Q.asIdeal
  set f := Q.asIdeal.inertiaDeg (𝓞 A)
  have eq_zero_of_rat_mul_integral : f ≠ 0 := by
    rintro h0
    have := HeightOneSpectrum.one_lt_absNorm Q
    rw [← hf, h0, pow_zero] at this
    exact lt_irrefl _ this
  refine ⟨(contract_prime (A := A) Q).asIdeal.ramificationIdx' Q.asIdeal * f,
    Nat.mul_pos (Nat.pos_of_ne_zero (Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver
        Q.asIdeal
      (contract_prime (A := A) Q).ne_bot)) (Nat.pos_of_ne_zero eq_zero_of_rat_mul_integral), fun z => ?_⟩
  rw [FinitePlace.mk_apply, FinitePlace.mk_apply, FinitePlace.norm_embedding',
      FinitePlace.norm_embedding',
    ← HeightOneSpectrum.valuation_liesOver (K := A) B (contract_prime (A := A) Q) Q z, map_pow,
    valuation_to_nnreal_eq_pow (HeightOneSpectrum.absNorm_ne_zero (contract_prime (A := A) Q)) _ eq_zero_of_rat_mul_integral
        (by exact_mod_cast hf.symm)]
  push_cast
  ring

private lemma finite_place_eq_of_pow_eq (w w' : FinitePlace A) {m m' : ℕ} (hm : 0 < m) (hm' : 0 < m')
    (h : ∀ z, w z ^ m = w' z ^ m') : w = w' := by
  rw [← FinitePlace.maximalIdeal_inj]
  ext x
  have key (v : FinitePlace A) {n : ℕ} (hn : 0 < n) : x ∈ v.maximalIdeal.asIdeal ↔ v x ^ n < 1 := by
    rw [← FinitePlace.norm_lt_one_iff_mem A, FinitePlace.norm_embedding_eq,
      pow_lt_one_iff_of_nonneg (apply_nonneg v _) hn.ne']
  rw [key w hm, key w' hm', h]

end finite_place_restriction

open finite_place_restriction in
theorem place_of_absolute_value : finite_place_restriction := by
  intro A B _ _ _ _ ι
  let : Algebra A B := ι.toAlgebra
  refine ⟨fun W => ?_, fun W w w' ⟨m, hm, h⟩ ⟨m', hm', h'⟩ => finite_place_eq_of_pow_eq w w' hm hm' fun z => ?_,
    fun w => ?_⟩
  · obtain ⟨m, hm, h⟩ := exists_unit_factorization_at_simple_root (A := A) W.maximalIdeal
    refine ⟨FinitePlace.mk (contract_prime W.maximalIdeal), m, hm, fun z => ?_⟩
    rw [← h, FinitePlace.mk_maximalIdeal]
    rfl
  · rw [← h, ← h']
  · obtain ⟨π, hπ⟩ := w.maximalIdeal.valuation_exists_uniformizer A
    exact ⟨π, by simp [order, hπ]⟩

end w_arith.RelativeForm_1

end

namespace w_arith.RelativeForm_1

open NumberField IsDedekindDomain

namespace residue_prime_bound

theorem place_nat_cast_eq_padic_pow {F : Type} [Field F] [NumberField F] (P : FinitePlace F) (m : ℕ) :
    P (m : F) = ‖FinitePlace.embedding P.maximalIdeal (algebraMap (𝓞 F) F (m : 𝓞 F))‖ := by
  rw [FinitePlace.norm_embedding_eq, map_natCast (algebraMap (𝓞 F) F)]

theorem exists_galois_stable_coefficients {F : Type} [Field F] [NumberField F] (P : FinitePlace F) :
    ∃ q : ℕ, q.Prime ∧ ((q : 𝓞 F) ∈ P.maximalIdeal.asIdeal) ∧
      (∀ m : ℕ, ¬ q ∣ m → (m : 𝓞 F) ∉ P.maximalIdeal.asIdeal) ∧
      q ≤ Ideal.absNorm P.maximalIdeal.asIdeal := by
  set v := P.maximalIdeal
  have : v.asIdeal.IsMaximal := v.isMaximal
  let _ : Field (𝓞 F ⧸ v.asIdeal) := Ideal.Quotient.field _
  let _ := Fintype.ofFinite (𝓞 F ⧸ v.asIdeal)
  obtain ⟨q, hchar, n, hq, hcard⟩ := FiniteField.card' (𝓞 F ⧸ v.asIdeal)
  refine ⟨q, hq, ?_, fun m hm hmem => ?_, ?_⟩
  · rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
    exact CharP.cast_eq_zero _ q
  · have h0 := Ideal.Quotient.eq_zero_iff_mem.mpr hmem
    rw [map_natCast, CharP.cast_eq_zero_iff _ q] at h0
    exact hm h0
  · rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card, hcard]
    exact Nat.le_self_pow n.ne_zero q

end residue_prime_bound

open residue_prime_bound in
theorem residue_prime_bound_holds : residue_prime_bound := by
  intro F _ _ P
  obtain ⟨q, hq, h_mem_1694, hmem, hle⟩ := exists_galois_stable_coefficients P
  refine ⟨q, hq, ?_, fun m hm => ?_, by exact_mod_cast hle⟩
  · rw [place_nat_cast_eq_padic_pow]
    exact (FinitePlace.norm_lt_one_iff_mem _ _ _).mpr h_mem_1694
  · rw [place_nat_cast_eq_padic_pow]
    exact (FinitePlace.norm_eq_one_iff_notMem _ _ _).mpr (hmem m hm)

end w_arith.RelativeForm_1

noncomputable section
namespace w_arith.RelativeForm_1
open NumberField Module w_arith.One w_arith.AllDegreesForm_1
open AbcStatement_1 (ht logarithmicRadical_1)

namespace local_polynomial_reduction

theorem nat_cast_le_one_of_nonarchimedean_2 {F : Type} [Field F] [NumberField F] (P : FinitePlace F) (n : ℕ) :
    P (n : F) ≤ 1 := by
  have hna : IsNonarchimedean (fun x : F => P x) := fun x y => FinitePlace.add_le P x y
  exact IsNonarchimedean.apply_natCast_le_one (by simp) (by simp) hna

theorem valuation_mul_exp_order {F : Type} [Field F] [NumberField F] (h_loc_12620 : finite_place_order_formula_and_gap)
    (P : FinitePlace F) {z : F}
    (hz : z ≠ 0) (hN : 0 < (Ideal.absNorm P.maximalIdeal.asIdeal : ℝ)) :
    P z * Real.exp (order P z * Real.log (Ideal.absNorm P.maximalIdeal.asIdeal)) = 1 := by
  rw [(h_loc_12620 F P).1 z hz, mul_comm (order P z : ℝ), ← Real.rpow_def_of_pos hN, Real.rpow_intCast,
      zpow_neg]
  exact inv_mul_cancel₀ (zpow_ne_zero _ hN.ne')

theorem prime_matrix_derivation_condition {k F : Type} [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F]
    (h_loc_12620 : finite_place_order_formula_and_gap) (h_inj_100 : residue_prime_bound) (d : ℕ) (x₀ y : F) (e : FinitePlace F → ℤ)
    (P : FinitePlace F) (π : k)
    (hπ : algebraMap k F π ≠ 0) (he : order P (algebraMap k F π) = e P)
    (hA : P y * P (algebraMap k F π) ≤
      (4 * d * 4 ^ d * max 1 (P (d.factorial : F))⁻¹) ^ d * min (P x₀) (P (1 - x₀)))
    (hB : ∀ q : ℕ, q.Prime → d < q → P q < 1 →
      P y * P (algebraMap k F π) ≤ min (P x₀) (P (1 - x₀)) ∧
          (P x₀ = 1 → P y * P (algebraMap k F π) < 1)) :
    P y ≤ Real.exp (finite_place_contribution d x₀ e P) * min (P x₀) (P (1 - x₀)) := by
  obtain ⟨q, hq, h_loc_3991, -, h_loc_10654⟩ := h_inj_100 F P
  set N : ℝ := (Ideal.absNorm P.maximalIdeal.asIdeal : ℝ) with h_loc_22791
  have hN : 0 < N := lt_of_lt_of_le (by exact_mod_cast hq.pos) h_loc_10654
  set E : ℝ := Real.exp (e P * Real.log N) with h_loc_18443
  have h_loc_16184 : P (algebraMap k F π) * E = 1 := by
    rw [h_loc_18443, ← he]; exact valuation_mul_exp_order h_loc_12620 P hπ hN
  have hE : 0 < E := Real.exp_pos _
  have hy : P y = P y * P (algebraMap k F π) * E := by rw [mul_assoc, h_loc_16184, mul_one]
  by_cases h : P (d.factorial : F) = 1
  · have hdi_100 : d < q := by
      by_contra h'
      obtain ⟨m, hm⟩ := Nat.dvd_factorial hq.pos (not_lt.1 h')
      have height_bound_prod : P (d.factorial : F) = P q * P m := by rw [hm]; push_cast; exact map_mul P _ _
      have := mul_le_of_le_one_right (apply_nonneg P (q : F)) (nat_cast_le_one_of_nonarchimedean_2 P m)
      linarith
    obtain ⟨h1, h2⟩ := hB q hq hdi_100 h_loc_3991
    by_cases hc : P x₀ = 1 ∧ P (1 - x₀) = 1
    · have hlt := h2 hc.1
      have exists_square_parameter_configuration : P (y * algebraMap k F π) * N ≤ P 1 :=
        (h_loc_12620 F P).2 _ 1 one_ne_zero (by rw [map_mul, map_one]; exact hlt)
      rw [map_mul, map_one] at exists_square_parameter_configuration
      have h_le_3117 : Real.exp (finite_place_contribution d x₀ e P) = E * N⁻¹ := by
        simp only [finite_place_contribution, h, hc, and_self, ite_true]
        rw [← h_loc_22791, h_loc_18443, ← Real.exp_log (inv_pos.2 hN), ← Real.exp_add, Real.log_inv]
        ring_nf
      rw [h_le_3117, hc.1, hc.2, min_self, mul_one]
      calc P y = (P y * P (algebraMap k F π) * N) * (E * N⁻¹) := by
              rw [show P y * P (algebraMap k F π) * N * (E * N⁻¹) =
                  P y * P (algebraMap k F π) * E * (N * N⁻¹)
                by ring, mul_inv_cancel₀ hN.ne', mul_one, ← hy]
        _ ≤ 1 * (E * N⁻¹) := mul_le_mul_of_nonneg_right exists_square_parameter_configuration (by positivity)
        _ = E * N⁻¹ := one_mul _
    · have h_le_3117 : finite_place_contribution d x₀ e P = e P * Real.log N := by
        simp only [finite_place_contribution, h, hc, ite_true, ite_false]; ring
      rw [h_le_3117, ← h_loc_18443, hy, mul_comm E]
      exact mul_le_mul_of_nonneg_right h1 hE.le
  · have hpos : 0 < P (d.factorial : F) :=
      FinitePlace.pos_iff.2 (Nat.cast_ne_zero.2 d.factorial_ne_zero)
    have hlt : P (d.factorial : F) < 1 := lt_of_le_of_ne (nat_cast_le_one_of_nonarchimedean_2 P _) h
    have hd : 0 < d := by
      rcases Nat.eq_zero_or_pos d with h0 | h0
      · exact absurd (by simp [h0]) h
      · exact h0
    have hmax : max 1 (P (d.factorial : F))⁻¹ = (P (d.factorial : F))⁻¹ :=
      max_eq_right ((one_le_inv₀ hpos).2 hlt.le)
    have h_ne_zero_1198 : (0 : ℝ) < 4 * d * 4 ^ d := by positivity
    have h_le_3117 : Real.exp (finite_place_contribution d x₀ e P) =
        E * ((4 * d * 4 ^ d) * (P (d.factorial : F))⁻¹) ^ d := by
      simp only [finite_place_contribution, h, ite_false]
      rw [Real.exp_sub, Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log h_ne_zero_1198,
        Real.exp_log hpos, ← h_loc_22791, h_loc_18443]
      ring
    rw [hmax] at hA
    rw [h_le_3117, hy, mul_comm E, mul_assoc _ E, mul_comm E, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hA hE.le

end local_polynomial_reduction

open local_polynomial_reduction in
theorem polynomial_local_reduction : local_polynomial_reduction := by
  intro h_loc_24806 h_loc_12620 h_inj_100 h_arg_11599 h_loc_8291 hTS h_loc_3728 k F _ _ _ _ _ d x₀ hd hx0 hx1
  choose w hw using (h_loc_24806 k F (algebraMap k F)).1
  choose π hπ using (h_loc_24806 k F (algebraMap k F)).2.2
  set e : FinitePlace F → ℤ := fun P => order P (algebraMap k F (π (w P)))
  have hU : finite_place_exponent_condition k e := fun P => ⟨w P, π (w P), hw P, hπ (w P), rfl⟩
  have hfin := h_loc_3728 k F d x₀ e hx0 hx1 hU
  refine ⟨hfin.toFinset, finite_place_contribution d x₀ e, ?_, ?_, ?_⟩
  · intro P hP
    simpa using hP
  · have h1 := hTS k F d x₀ e hfin.toFinset hx0 hx1 hU
    have h2 := h_loc_8291 k F d x₀ e hfin.toFinset hU
    rw [← Finset.sum_filter_add_sum_filter_not _ (fun P => P (d.factorial : F) = 1)]
    have hsplit : (finrank ℚ F : ℝ) * (logarithmicRadical_1 x₀ + log_discriminant F + 10 * ((d : ℝ) + 1) ^ 3) =
        finrank ℚ F * (logarithmicRadical_1 x₀ + log_discriminant F) + finrank ℚ F * (10 * ((d : ℝ) + 1) ^ 3) := by ring
    rw [hsplit]
    exact add_le_add h1 h2
  · intro P w' u c e' h_loc_20689 h_exists_154 hc hsym
    have hw' : w' = w P := (h_loc_24806 k F (algebraMap k F)).2.1 P w' (w P) h_loc_20689 (hw P)
    subst hw'
    have uniformizer_ne_zero_1 : π (w P) ≠ 0 := by
      intro h0
      have := hπ (w P)
      rw [h0] at this
      simp [order] at this
    obtain ⟨hA, hB⟩ := h_arg_11599 k F d x₀ P (w P) (π (w P)) u c e' hd hx0 hx1 (hw P)
        (hπ (w P)) h_exists_154 hc hsym
    exact prime_matrix_derivation_condition h_loc_12620 h_inj_100 d x₀ (finsum_over_fiber_eq_base_add_ite x₀ u) e P (π (w P)) ((map_ne_zero _).2 uniformizer_ne_zero_1) rfl hA hB

end w_arith.RelativeForm_1

end

noncomputable section
namespace w_arith.RelativeForm_1
open Polynomial NumberField Module w_arith.One

private theorem fiber_sum_scalar_mul {k F : Type} [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F] {d : ℕ}
    (x₀ : F) (π : k) (u : Fin d → k) : finsum_over_fiber_eq_base_add_ite x₀ (π • u) = algebraMap k F π * finsum_over_fiber_eq_base_add_ite x₀ u := by
  have hsum : (∑ i, C ((π • u) i) * X ^ (i : ℕ)) = π • ∑ i, C (u i) * X ^ (i : ℕ) := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Pi.smul_apply, smul_eq_mul, C_mul, smul_eq_C_mul, mul_assoc]
  simp only [finsum_over_fiber_eq_base_add_ite]
  rw [hsum, map_smul, map_smul, Algebra.smul_def]
  ring

private theorem extended_substitution_smul {k : Type} [Field k] [NumberField k] {d : ℕ} (t u : Fin d → k) (π : k)
    (f : MvPolynomial (Fin d) ℚ) :
    extended_substitution t (π • u) f = π * extended_substitution t u f := by
  simp only [extended_substitution, Pi.smul_apply, smul_eq_mul]
  rw [mul_div_assoc', Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun l _ => by ring

private theorem extended_substitution_vanishes {k : Type} [Field k] [NumberField k] {d : ℕ} (t u : Fin d → k)
    (f : MvPolynomial (Fin d) ℚ)
    (h : MvPolynomial.aeval t f = 0) : extended_substitution t u f = 0 := by
  simp only [extended_substitution, h, div_zero]

private theorem finite_place_is_nonarchimedean_1 {K : Type} [Field K] [NumberField K]
    (v : FinitePlace K) :
    IsNonarchimedean v.1 :=
  fun x y => v.add_le x y

private theorem finite_place_int_cast_le_one_2 {K : Type} [Field K] [NumberField K] (v : FinitePlace K)
    (n : ℤ) :
    v (n : K) ≤ 1 :=
  IsNonarchimedean.apply_intCast_le_one (f := v.1) (by simp) (by simp) (fun a => by simp)
    (finite_place_is_nonarchimedean_1 v)

theorem finite_place_height_bound_of_place_bounds : absolute_value_condition_16 := by
  intro hSB h_loc_12620 k F _ _ _ _ _ d x₀ P w π u c e hd hx0 hx1 h_loc_24063 hπ h_exists_154 hc hint
  obtain ⟨m, hm, h_loc_2631⟩ := h_loc_24063
  have hN1 : (1 : ℝ) < Ideal.absNorm w.maximalIdeal.asIdeal := by
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal
  set N : ℝ := ((Ideal.absNorm w.maximalIdeal.asIdeal : ℕ) : ℝ)
  have lie_103 : 0 < N := zero_lt_one.trans hN1
  have h_le_522 : ∀ z : F, 0 ≤ P z := fun z => P.1.nonneg z
  have h_loc_9626 : ∀ z : k, 0 ≤ w z := fun z => w.1.nonneg z
  have exists_bounded_automorphy_factor_1 : P (finsum_over_fiber_eq_base_add_ite x₀ u) * P (algebraMap k F π) = P (finsum_over_fiber_eq_base_add_ite x₀ (π • u)) := by
    rw [fiber_sum_scalar_mul, map_mul, mul_comm]
  by_cases uniformizer_ne_zero_1 : π = 0
  · have h0 : P (algebraMap k F π) = 0 := by simp [uniformizer_ne_zero_1]
    simp only [h0, mul_zero]
    have hb : 0 ≤ min (P x₀) (P (1 - x₀)) := le_min (h_le_522 _) (h_le_522 _)
    exact ⟨mul_nonneg (pow_nonneg (by positivity) _) hb, fun _ _ _ _ => ⟨hb, fun _ => zero_lt_one⟩⟩
  have h_ne_zero_994 : w π = N⁻¹ := by
    rw [(h_loc_12620 k w).1 π uniformizer_ne_zero_1, hπ, zpow_neg_one]
  obtain ⟨γ, hγ⟩ := h_exists_154 π
  have hbound : ∀ f ∈ tuple_to_list (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ),
      P.1 (algebraMap k F (extended_substitution (projective_coefficient_polynomial k d x₀) (π • u) f)) ≤ 1 := by
    intro f hf
    change P _ ≤ 1
    rw [extended_substitution_smul, h_loc_2631]
    refine pow_le_one₀ (h_loc_9626 _) ?_
    by_cases ha : MvPolynomial.aeval (projective_coefficient_polynomial k d x₀) f = 0
    · simp [extended_substitution_vanishes _ _ _ ha]
    have h := hint f hf ha
    set L := extended_substitution (projective_coefficient_polynomial k d x₀) u f
    set o : ℤ := order w ((d.factorial : k) ^ e * MvPolynomial.aeval (projective_coefficient_polynomial k d x₀) f)
    have hL : w L ≤ N := by
      calc w L = w ((L - c * o) + c * o) := by rw [sub_add_cancel]
        _ ≤ max (w (L - c * o)) (w (c * o)) := w.add_le _ _
        _ ≤ N := by
          refine max_le (h.trans hN1.le) ?_
          rw [map_mul]
          calc w c * w (o : k) ≤ N * 1 :=
                mul_le_mul hc (finite_place_int_cast_le_one_2          w o) (h_loc_9626 _) lie_103.le
            _ = N := mul_one N
    rw [map_mul, h_ne_zero_994]
    calc N⁻¹ * w L ≤ N⁻¹ * N := mul_le_mul_of_nonneg_left hL (inv_nonneg.2 lie_103.le)
      _ = 1 := inv_mul_cancel₀ lie_103.ne'
  obtain ⟨h1, h2⟩ := hSB k F P.1 d x₀ (π • u) γ hd hx0 hx1 hγ
      (Or.inl (finite_place_is_nonarchimedean_1 P)) hbound
  refine ⟨by rw [exists_bounded_automorphy_factor_1]; exact h1, fun q hq hdi_100 h_loc_3991 => ?_⟩
  obtain ⟨h_loc_13632, h2b⟩ := h2 q hq hdi_100 h_loc_3991
  refine ⟨by rw [exists_bounded_automorphy_factor_1]; exact h_loc_13632, fun hx => ?_⟩
  rw [exists_bounded_automorphy_factor_1]
  have h_loc_12649 : P (d.factorial : F) = 1 :=
    w_arith.RelativeForm_1.polynomial_absolute_value_condition_holds_1 F P.1 q d.factorial hq (finite_place_is_nonarchimedean_1 P) h_loc_3991
      (by rw [hq.dvd_factorial, not_le]; exact hdi_100)
  have h_loc_24908 : w (d.factorial : k) = 1 := by
    have h := h_loc_2631 (d.factorial : k)
    rw [map_natCast, h_loc_12649] at h
    exact (pow_eq_one_iff_of_nonneg (h_loc_9626 _) hm.ne').1 h.symm
  refine h2b (N ^ m) (π * c) (one_lt_pow₀ hN1 hm.ne') ?_ ?_ hx
  · change P _ ≤ 1
    rw [h_loc_2631, map_mul, h_ne_zero_994]
    refine pow_le_one₀ (mul_nonneg (inv_nonneg.2 lie_103.le) (h_loc_9626 _)) ?_
    calc N⁻¹ * w c ≤ N⁻¹ * N := mul_le_mul_of_nonneg_left hc (inv_nonneg.2 lie_103.le)
      _ = 1 := inv_mul_cancel₀ lie_103.ne'
  intro f hf ha
  have h_loc_11950 : order w ((d.factorial : k) ^ e * MvPolynomial.aeval (projective_coefficient_polynomial k d x₀) f) =
      order w (MvPolynomial.aeval (projective_coefficient_polynomial k d x₀) f) := by
    have eva_108 : (d.factorial : k) ^ e * MvPolynomial.aeval (projective_coefficient_polynomial k d x₀) f ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 d.factorial_ne_zero)) ha
    have wed_100 := (h_loc_12620 k w).1 _ eva_108
    rw [map_mul, map_pow, h_loc_24908, one_pow, one_mul, (h_loc_12620 k w).1 _ ha] at wed_100
    have := zpow_right_injective₀ lie_103 hN1.ne' wed_100
    omega
  refine ⟨order w (MvPolynomial.aeval (projective_coefficient_polynomial k d x₀) f), ?_, ?_⟩
  · change P _ = _
    rw [h_loc_2631, (h_loc_12620 k w).1 _ ha, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm]
  · change P _ < 1
    have h := hint f hf ha
    rw [extended_substitution_smul, h_loc_2631, show π * extended_substitution (projective_coefficient_polynomial k d x₀) u f -
        π * c * (order w (MvPolynomial.aeval (projective_coefficient_polynomial k d x₀) f) : k) =
            π * (extended_substitution (projective_coefficient_polynomial k d x₀) u f -
        c * (order w ((d.factorial : k) ^ e * MvPolynomial.aeval (projective_coefficient_polynomial k d x₀) f) : k)) by
          rw [h_loc_11950]; ring,
      map_mul, h_ne_zero_994]
    refine pow_lt_one₀ (mul_nonneg (inv_nonneg.2 lie_103.le) (h_loc_9626 _)) ?_ hm.ne'
    calc N⁻¹ * w _ ≤ N⁻¹ * 1 := mul_le_mul_of_nonneg_left h (inv_nonneg.2 lie_103.le)
      _ = N⁻¹ := mul_one _
      _ < 1 := inv_lt_one_of_one_lt₀ hN1

end w_arith.RelativeForm_1

end
