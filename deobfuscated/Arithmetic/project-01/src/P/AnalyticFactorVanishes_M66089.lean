module
public import P.AnalyticMatrixBoundTransfer_M01925

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open MvPolynomial MeasureTheory Filter Topology

variable {g M : ℕ} {L F : Type} [Field L] [Field F] [Algebra L F] {i : L →+* ℂ}
  {τ : Matrix (Fin g) (Fin g) ℂ} {ρ : MvPolynomial (Der_100 g M) L →ₐ[L] F}

private def eval_period_polynomial (i : L →+* ℂ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (P : MvPolynomial (Der_100 g M) L) (z : Fin g → ℂ) : ℂ :=
  MvPolynomial.eval₂ i (fun c => the_102 M τ z c) P

private theorem twisted_theta_evaluation_refl (P : MvPolynomial (Der_100 g M) L)
    (z : Fin g → ℂ) :
    twisted_theta_evaluation i τ (Equiv.refl _) (fun _ => 1) P z = eval_period_polynomial i τ P z := by
  simp [twisted_theta_evaluation, eval_period_polynomial]

private theorem eval_period_relation_eq_zero {P : MvPolynomial (Der_100 g M) L}
    (hP : P ∈ period_relation_ideal L i τ M) (z : Fin g → ℂ) : eval_period_polynomial i τ P z = 0 := by
  have key : ∀ Q : MvPolynomial (Der_100 g M) L,
      (MvPolynomial.eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp i)
        (fun c z => the_102 M τ z c) Q) z = eval_period_polynomial i τ Q z := by
    intro Q
    induction Q using MvPolynomial.induction_on with
    | C a => simp [eval_period_polynomial]
    | add p q hp hq => simp_all [eval_period_polynomial]
    | mul_X p c hp => simp_all [eval_period_polynomial]
  rw [period_relation_ideal, RingHom.mem_ker] at hP
  rw [← key, hP]
  rfl

private theorem period_eval_ae_ne_zero (h_loc_2886 : analytic_number_field_transfer_condition) (hτ : Siegel_1 τ)
    (hρ : period_evaluation_compatible L i τ M F ρ) {Q : MvPolynomial (Der_100 g M) L} (hQ : ρ Q ≠ 0) :
    ∀ᵐ z, eval_period_polynomial i τ Q z ≠ 0 := by
  have hQ' : Q ∉ period_relation_ideal L i τ M := by
    rw [← hρ, RingHom.mem_ker]
    exact hQ
  exact h_loc_2886 g M τ hτ L i Q hQ'

private theorem period_evaluation_division (h_loc_2886 : analytic_number_field_transfer_condition) (hτ : Siegel_1 τ)
    (hρ : period_evaluation_compatible L i τ M F ρ) {P Q : MvPolynomial (Der_100 g M) L} (hQ : ρ Q ≠ 0) :
    ∀ᵐ z, twisted_period_evaluation i τ (Equiv.refl _) (fun _ => 1) ρ (ρ P / ρ Q) z =
      eval_period_polynomial i τ P z / eval_period_polynomial i τ Q z := by
  have hex : ∃ PQ : MvPolynomial (Der_100 g M) L × MvPolynomial (Der_100 g M) L,
      ρ PQ.2 ≠ 0 ∧ ρ P / ρ Q = ρ PQ.1 / ρ PQ.2 := ⟨(P, Q), hQ, rfl⟩
  have h_loc_20176 : ∀ z, twisted_period_evaluation i τ (Equiv.refl _) (fun _ => 1) ρ (ρ P / ρ Q) z =
      eval_period_polynomial i τ hex.choose.1 z / eval_period_polynomial i τ hex.choose.2 z := by
    intro z
    rw [twisted_period_evaluation]
    split_ifs
    rw [twisted_theta_evaluation_refl, twisted_theta_evaluation_refl]
  obtain ⟨hQ', hx⟩ := hex.choose_spec
  have hrel : hex.choose.1 * Q - P * hex.choose.2 ∈ period_relation_ideal L i τ M := by
    rw [← hρ, RingHom.mem_ker, map_sub, map_mul, map_mul, sub_eq_zero]
    rw [div_eq_div_iff hQ hQ'] at hx
    exact hx.symm
  filter_upwards [period_eval_ae_ne_zero h_loc_2886 hτ hρ hQ,
    period_eval_ae_ne_zero h_loc_2886 hτ hρ hQ'] with z hz hz'
  have h0 := eval_period_relation_eq_zero hrel z
  rw [h_loc_20176, div_eq_div_iff hz' hz]
  simp only [eval_period_polynomial, eval₂_sub, eval₂_mul] at h0 ⊢
  linear_combination h0

private theorem exists_polynomial_fraction (hM : 0 < M) {x : F} (hx : x ∈ evaluation_field hM ρ) :
    ∃ P Q : MvPolynomial (Der_100 g M) L, ρ Q ≠ 0 ∧ x = ρ P / ρ Q := by
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain ⟨c, rfl⟩ := hx
    by_cases h0 : ρ (X (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩)) = 0
    · exact ⟨0, 1, by simp, by simp [h0]⟩
    · exact ⟨X c, _, h0, rfl⟩
  | algebraMap a => exact ⟨C a, 1, by simp, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨P, Q, hQ, rfl⟩ := hx
    obtain ⟨R, S, hS, rfl⟩ := hy
    refine ⟨P * S + R * Q, Q * S, by simp [hQ, hS], ?_⟩
    rw [div_add_div _ _ hQ hS]
    simp only [map_add, map_mul]
    ring
  | inv x _ hx =>
    obtain ⟨P, Q, hQ, rfl⟩ := hx
    by_cases hP : ρ P = 0
    · exact ⟨0, 1, by simp, by simp [hP]⟩
    · exact ⟨Q, P, hP, by rw [inv_div]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨P, Q, hQ, rfl⟩ := hx
    obtain ⟨R, S, hS, rfl⟩ := hy
    exact ⟨P * R, Q * S, by simp [hQ, hS], by rw [div_mul_div_comm]; simp⟩

private theorem ae_fraction_add (h_loc_2886 : analytic_number_field_transfer_condition) (hτ : Siegel_1 τ)
    (hρ : period_evaluation_compatible L i τ M F ρ) {x y : F}
    (hx : ∃ P Q : MvPolynomial (Der_100 g M) L, ρ Q ≠ 0 ∧ x = ρ P / ρ Q)
    (hy : ∃ P Q : MvPolynomial (Der_100 g M) L, ρ Q ≠ 0 ∧ y = ρ P / ρ Q) :
    ∀ᵐ z, twisted_period_evaluation i τ (Equiv.refl _) (fun _ => 1) ρ (x * y) z =
      twisted_period_evaluation i τ (Equiv.refl _) (fun _ => 1) ρ x z *
        twisted_period_evaluation i τ (Equiv.refl _) (fun _ => 1) ρ y z := by
  obtain ⟨P, Q, hQ, rfl⟩ := hx
  obtain ⟨R, S, hS, rfl⟩ := hy
  have h_lt_508 : ρ (Q * S) ≠ 0 := by rw [map_mul]; exact mul_ne_zero hQ hS
  have e : ρ P / ρ Q * (ρ R / ρ S) = ρ (P * R) / ρ (Q * S) := by
    rw [map_mul, map_mul, div_mul_div_comm]
  filter_upwards [period_evaluation_division (P := P) h_loc_2886 hτ hρ hQ, period_evaluation_division (P := R) h_loc_2886 hτ hρ hS,
    period_evaluation_division (P := P * R) h_loc_2886 hτ hρ h_lt_508] with z h1 h2 h3
  rw [e, h1, h2, h3]
  simp only [eval_period_polynomial, eval₂_mul]
  rw [div_mul_div_comm]

private theorem ae_fraction_mul (h_loc_2886 : analytic_number_field_transfer_condition) (hτ : Siegel_1 τ)
    (hρ : period_evaluation_compatible L i τ M F ρ) {x y : F}
    (hx : ∃ P Q : MvPolynomial (Der_100 g M) L, ρ Q ≠ 0 ∧ x = ρ P / ρ Q)
    (hy : ∃ P Q : MvPolynomial (Der_100 g M) L, ρ Q ≠ 0 ∧ y = ρ P / ρ Q) :
    ∀ᵐ z, twisted_period_evaluation i τ (Equiv.refl _) (fun _ => 1) ρ (x + y) z =
      twisted_period_evaluation i τ (Equiv.refl _) (fun _ => 1) ρ x z +
        twisted_period_evaluation i τ (Equiv.refl _) (fun _ => 1) ρ y z := by
  obtain ⟨P, Q, hQ, rfl⟩ := hx
  obtain ⟨R, S, hS, rfl⟩ := hy
  have h_lt_508 : ρ (Q * S) ≠ 0 := by rw [map_mul]; exact mul_ne_zero hQ hS
  have e : ρ P / ρ Q + ρ R / ρ S = ρ (P * S + R * Q) / ρ (Q * S) := by
    rw [div_add_div _ _ hQ hS]; simp only [map_add, map_mul]; ring
  filter_upwards [period_evaluation_division (P := P) h_loc_2886 hτ hρ hQ, period_evaluation_division (P := R) h_loc_2886 hτ hρ hS,
    period_evaluation_division (P := P * S + R * Q) h_loc_2886 hτ hρ h_lt_508, period_eval_ae_ne_zero h_loc_2886 hτ hρ hQ,
    period_eval_ae_ne_zero h_loc_2886 hτ hρ hS] with z h1 h2 h3 hq hs
  rw [e, h1, h2, h3, div_add_div _ _ hq hs]
  simp only [eval_period_polynomial, eval₂_mul, eval₂_add]
  ring

private theorem twisted_period_ae_identity (h_loc_2886 : analytic_number_field_transfer_condition) (hτ : Siegel_1 τ)
    (hρ : period_evaluation_compatible L i τ M F ρ) (a : L) :
    ∀ᵐ z, twisted_period_evaluation i τ (Equiv.refl _) (fun _ => 1) ρ (algebraMap L F a) z = i a := by
  have h : algebraMap L F a = ρ (C a) / ρ 1 := by simp
  filter_upwards [period_evaluation_division (P := C a) (Q := 1) h_loc_2886 hτ hρ (by simp)] with z hz
  rw [h, hz]
  simp [eval_period_polynomial]

private theorem analytic_on_eval_period_polynomial (hAn : matrix_function_bound_1) (hτ : Siegel_1 τ)
    (P : MvPolynomial (Der_100 g M) L) :
    AnalyticOnNhd ℂ (eval_period_polynomial i τ P) Set.univ := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    have e : eval_period_polynomial i τ (C a : MvPolynomial (Der_100 g M) L) = fun _ => i a := by
      funext z; simp [eval_period_polynomial]
    rw [e]; exact analyticOnNhd_const
  | add p q hp hq =>
    have e : eval_period_polynomial i τ (p + q) = fun z => eval_period_polynomial i τ p z +
        eval_period_polynomial i τ q z := by
      funext z; simp [eval_period_polynomial]
    rw [e]; exact hp.add hq
  | mul_X p c hp =>
    have e : eval_period_polynomial i τ (p * X c) = fun z => eval_period_polynomial i τ p z *
        the_102 M τ z c := by
      funext z; simp [eval_period_polynomial]
    rw [e]; exact hp.mul (hAn g M τ hτ c)

private theorem analytic_factor_vanishes {f h : (Fin g → ℂ) → ℂ}
    (hf : AnalyticOnNhd ℂ f Set.univ) (hh : AnalyticOnNhd ℂ h Set.univ)
    (hfh : ∀ z, f z * h z = 0) (z₀ : Fin g → ℂ) (hz₀ : f z₀ ≠ 0) : ∀ z, h z = 0 := by
  have exi_115 : h =ᶠ[𝓝 z₀] 0 := by
    filter_upwards [(hf z₀ (Set.mem_univ _)).continuousAt.eventually_ne hz₀] with z hz
    exact (mul_eq_zero.1 (hfh z)).resolve_left hz
  intro z
  exact hh.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (Set.mem_univ z₀)
    exi_115 (Set.mem_univ z)

private theorem exists_identically_zero_factor {ι : Type} (S : Finset ι)
    (u : ι → (Fin g → ℂ) → ℂ) (hu : ∀ r, AnalyticOnNhd ℂ (u r) Set.univ)
    (h : ∀ z, ∏ r ∈ S, u r z = 0) : ∃ r ∈ S, ∀ z, u r z = 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => exact absurd (h 0) (by simp)
  | @insert a s ha ih =>
    by_cases h0 : ∀ z, u a z = 0
    · exact ⟨a, Finset.mem_insert_self a s, h0⟩
    push Not at h0
    obtain ⟨z₀, hz₀⟩ := h0
    have height_bound_prod : AnalyticOnNhd ℂ (fun z => ∏ r ∈ s, u r z) Set.univ := by
      have := Finset.analyticOnNhd_prod (𝕜 := ℂ) s (fun r _ => hu r)
      convert this using 1
      funext z
      simp [Finset.prod_apply]
    obtain ⟨r, hr, hr0⟩ := ih (analytic_factor_vanishes (hu a) height_bound_prod
      (fun z => by rw [← Finset.prod_insert (f := fun r => u r z) ha]; exact h z) z₀ hz₀)
    exact ⟨r, Finset.mem_insert_of_mem hr, hr0⟩

private theorem ae_constant_of_algebraic_fraction (hAn : matrix_function_bound_1) (h_loc_2886 : analytic_number_field_transfer_condition)
    (hτ : Siegel_1 τ) (hρ : period_evaluation_compatible L i τ M F ρ) {x : F}
    (hx : ∃ P Q : MvPolynomial (Der_100 g M) L, ρ Q ≠ 0 ∧ x = ρ P / ρ Q)
    (halg : IsAlgebraic L x) :
    ∃ r : ℂ, ∀ᵐ z, twisted_period_evaluation i τ (Equiv.refl _) (fun _ => 1) ρ x z = r := by
  obtain ⟨P, Q, hQ, rfl⟩ := hx
  obtain ⟨p, hp0, hpx⟩ := halg
  set d := p.natDegree
  set R : MvPolynomial (Der_100 g M) L :=
    ∑ n ∈ Finset.range (d + 1), C (p.coeff n) * P ^ n * Q ^ (d - n) with hR
  have h_loc_8405 : ρ R = 0 := by
    have key : ρ R = ρ Q ^ d * Polynomial.aeval (ρ P / ρ Q) p := by
      rw [Polynomial.aeval_eq_sum_range, Finset.mul_sum, hR, map_sum]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn' : n ≤ d := Nat.lt_succ_iff.1 (Finset.mem_range.1 hn)
      rw [map_mul, map_mul, map_pow, map_pow, MvPolynomial.algHom_C, Algebra.smul_def, div_pow,
        ← pow_mul_pow_sub (ρ Q) hn']
      field_simp
    rw [key, hpx, mul_zero]
  have hmem : R ∈ period_relation_ideal L i τ M := by
    rw [← hρ, RingHom.mem_ker]
    exact h_loc_8405
  have szp_100 : ∀ z, ∑ n ∈ Finset.range (d + 1), i (p.coeff n) * eval_period_polynomial i τ P z ^ n *
      eval_period_polynomial i τ Q z ^ (d - n) = 0 := by
    intro z
    have h0 := eval_period_relation_eq_zero hmem z
    simpa [hR, eval_period_polynomial, MvPolynomial.eval₂_sum] using h0
  have hp' : p.map i ≠ 0 := Polynomial.map_ne_zero hp0
  have scaled_root_bound : ∀ z, eval_period_polynomial i τ Q z ≠ 0 →
      (p.map i).eval (eval_period_polynomial i τ P z / eval_period_polynomial i τ Q z) = 0 := by
    intro z hz
    rw [Polynomial.eval_eq_sum_range, Polynomial.natDegree_map_eq_of_injective i.injective]
    have e : ∑ n ∈ Finset.range (d + 1), (p.map i).coeff n *
        (eval_period_polynomial i τ P z / eval_period_polynomial i τ Q z) ^ n =
        (eval_period_polynomial i τ Q z ^ d)⁻¹ * ∑ n ∈ Finset.range (d + 1), i (p.coeff n) *
          eval_period_polynomial i τ P z ^ n * eval_period_polynomial i τ Q z ^ (d - n) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn' : n ≤ d := Nat.lt_succ_iff.1 (Finset.mem_range.1 hn)
      rw [Polynomial.coeff_map, div_pow, ← pow_mul_pow_sub (eval_period_polynomial i τ Q z) hn']
      field_simp
    rw [e, szp_100 z, mul_zero]
  have hPa := analytic_on_eval_period_polynomial (i := i) hAn hτ P
  have hQa := analytic_on_eval_period_polynomial (i := i) hAn hτ Q
  have hPc : Continuous (eval_period_polynomial i τ P) := continuousOn_univ.1 hPa.continuousOn
  have one_sub_commutes_ad : Continuous (eval_period_polynomial i τ Q) := continuousOn_univ.1 hQa.continuousOn
  set S := (p.map i).roots.toFinset
  have hG : ∀ z, ∏ r ∈ S, (eval_period_polynomial i τ P z - r * eval_period_polynomial i τ Q z) = 0 := by
    have hcont : Continuous fun z =>
        ∏ r ∈ S, (eval_period_polynomial i τ P z - r * eval_period_polynomial i τ Q z) :=
      continuous_finsetProd _ fun r _ => hPc.sub (continuous_const.mul one_sub_commutes_ad)
    have hae : (fun z => ∏ r ∈ S, (eval_period_polynomial i τ P z - r * eval_period_polynomial i τ Q z))
        =ᵐ[volume] fun _ => 0 := by
      filter_upwards [period_eval_ae_ne_zero h_loc_2886 hτ hρ hQ] with z hz
      apply Finset.prod_eq_zero (i := eval_period_polynomial i τ P z / eval_period_polynomial i τ Q z)
      · rw [Multiset.mem_toFinset, Polynomial.mem_roots hp']
        exact scaled_root_bound z hz
      · rw [div_mul_cancel₀ _ hz, sub_self]
    intro z
    exact congrFun ((Continuous.ae_eq_iff_eq (μ := volume) hcont continuous_const).1 hae) z
  obtain ⟨r, -, hr⟩ := exists_identically_zero_factor S
    (fun r z => eval_period_polynomial i τ P z - r * eval_period_polynomial i τ Q z)
    (fun r => hPa.sub (analyticOnNhd_const.mul hQa)) hG
  refine ⟨r, ?_⟩
  filter_upwards [period_evaluation_division (P := P) h_loc_2886 hτ hρ hQ,
    period_eval_ae_ne_zero h_loc_2886 hτ hρ hQ] with z h1 hz
  rw [h1, div_eq_iff hz]
  linear_combination hr z

private theorem exists_algebraic_period_representative (hAn : matrix_function_bound_1) (h_loc_2886 : analytic_number_field_transfer_condition)
    (hτ : Siegel_1 τ) (hρ : period_evaluation_compatible L i τ M F ρ) (hM : 0 < M) :
    ∃ ψ : algebraicClosure L (evaluation_field hM ρ) →+* ℂ,
      (∀ x : algebraicClosure L (evaluation_field hM ρ), ∀ᵐ z,
        twisted_period_evaluation i τ (Equiv.refl _) (fun _ => 1) ρ
          (((x : evaluation_field hM ρ)) : F) z = ψ x) ∧
      ∀ a : L, ψ (algebraMap L _ a) = i a := by
  have hrep : ∀ x : evaluation_field hM ρ, ∃ P Q : MvPolynomial (Der_100 g M) L,
      ρ Q ≠ 0 ∧ (x : F) = ρ P / ρ Q := fun x => exists_polynomial_fraction hM x.2
  have hconst : ∀ x : algebraicClosure L (evaluation_field hM ρ), ∃ r : ℂ, ∀ᵐ z,
      twisted_period_evaluation i τ (Equiv.refl _) (fun _ => 1) ρ (((x : evaluation_field hM ρ)) : F) z =
        r := by
    intro x
    have h1 : IsAlgebraic L (x : evaluation_field hM ρ) := mem_algebraicClosure_iff.1 x.2
    have h2 : IsAlgebraic L ((x : evaluation_field hM ρ) : F) :=
      IntermediateField.isAlgebraic_iff.1 h1
    exact ae_constant_of_algebraic_fraction hAn h_loc_2886 hτ hρ (hrep x) h2
  choose h_loc_18120 h_loc_4232 using hconst
  have eva_108 : (ae (volume : Measure (Fin g → ℂ))).NeBot :=
    ae_neBot.2 (NeZero.ne _)
  have eqc : ∀ r s : ℂ, (∀ᵐ _z : Fin g → ℂ, r = s) → r = s := fun r s h => h.exists.choose_spec
  refine ⟨{ toFun := h_loc_18120, map_one' := ?_, map_mul' := ?_, map_zero' := ?_, map_add' := ?_ },
    h_loc_4232, ?_⟩
  · apply eqc
    filter_upwards [h_loc_4232 1, twisted_period_ae_identity h_loc_2886 hτ hρ (1 : L)] with z h1 h2
    rw [← h1, show (((1 : algebraicClosure L (evaluation_field hM ρ)) :
      evaluation_field hM ρ) : F) = algebraMap L F 1 by simp, h2, map_one]
  · intro x y
    show h_loc_18120 (x * y) = h_loc_18120 x * h_loc_18120 y
    apply eqc
    filter_upwards [h_loc_4232 (x * y), h_loc_4232 x, h_loc_4232 y, ae_fraction_add h_loc_2886 hτ hρ (hrep x) (hrep y)]
      with z h1 h2 h3 h4
    rw [← h1, ← h2, ← h3, ← h4]
    rfl
  · show h_loc_18120 0 = 0
    apply eqc
    filter_upwards [h_loc_4232 0, twisted_period_ae_identity h_loc_2886 hτ hρ (0 : L)] with z h1 h2
    rw [← h1, show (((0 : algebraicClosure L (evaluation_field hM ρ)) :
      evaluation_field hM ρ) : F) = algebraMap L F 0 by simp, h2, map_zero]
  · intro x y
    show h_loc_18120 (x + y) = h_loc_18120 x + h_loc_18120 y
    apply eqc
    filter_upwards [h_loc_4232 (x + y), h_loc_4232 x, h_loc_4232 y, ae_fraction_mul h_loc_2886 hτ hρ (hrep x) (hrep y)]
      with z h1 h2 h3 h4
    rw [← h1, ← h2, ← h3, ← h4]
    rfl
  · intro a
    show h_loc_18120 (algebraMap L _ a) = i a
    apply eqc
    filter_upwards [h_loc_4232 (algebraMap L _ a), twisted_period_ae_identity h_loc_2886 hτ hρ a] with z h1 h2
    rw [← h1, ← h2]
    rfl

private theorem exists_complex_extension_killing_ideal {C A : Type} [Field C] [CommRing A] [Algebra C A]
    [Algebra.FiniteType C A] (m : Ideal A) [m.IsMaximal] (ψ : C →+* ℂ) :
    ∃ φ : A →+* ℂ, (∀ x, φ (algebraMap C A x) = ψ x) ∧ ∀ k ∈ m, φ k = 0 := by
  let _ : Field (A ⧸ m) := Ideal.Quotient.field m
  have : Algebra.FiniteType C (A ⧸ m) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ C m)
      (Ideal.Quotient.mkₐ_surjective C m)
  have : Module.Finite C (A ⧸ m) := finite_of_finite_type_of_isJacobsonRing _ _
  let _ : Algebra C ℂ := ψ.toAlgebra
  let lift : (A ⧸ m) →ₐ[C] ℂ := IsAlgClosed.lift
  refine ⟨lift.toRingHom.comp (Ideal.Quotient.mk m), fun x => ?_, fun k hk => ?_⟩
  · show lift (Ideal.Quotient.mk m (algebraMap C A x)) = ψ x
    rw [← Ideal.Quotient.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
    exact lift.commutes x
  · show lift (Ideal.Quotient.mk m k) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.2 hk, map_zero]

private theorem exists_chart_hom_extending_embedding (hAn : matrix_function_bound_1) (h_loc_2886 : analytic_number_field_transfer_condition)
    (hτ : Siegel_1 τ) (hρ : period_evaluation_compatible L i τ M F ρ) (hM : 0 < M) (b : Der_100 g M)
    (m : Ideal (affine_chart_to_sections hM ρ b)) [m.IsMaximal] :
    ∃ φ : affine_chart_to_sections hM ρ b →+* ℂ, (∀ a : L, φ (algebraMap L (affine_chart_to_sections hM ρ b) a) = i a) ∧
      (∀ k : affine_chart_to_sections hM ρ b, IsAlgebraic L (k : evaluation_field hM ρ) →
        ∀ᵐ z, twisted_period_evaluation i τ (Equiv.refl _) (fun _ => 1) ρ
          (((k : evaluation_field hM ρ)) : F) z = φ k) ∧
      ∀ k ∈ m, φ k = 0 := by
  classical
  obtain ⟨ψ, hψ, h_loc_5786⟩ := exists_algebraic_period_representative hAn h_loc_2886 hτ hρ hM
  have hCA : ∀ x : algebraicClosure L (evaluation_field hM ρ),
      (x : evaluation_field hM ρ) ∈ affine_chart_to_sections hM ρ b := fun x =>
    Algebra.subset_adjoin (Set.mem_union_left _ (mem_algebraicClosure_iff.1 x.2))
  let ι : algebraicClosure L (evaluation_field hM ρ) →+* affine_chart_to_sections hM ρ b :=
    { toFun := fun x => ⟨x, hCA x⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
      map_zero' := rfl, map_add' := fun _ _ => rfl }
  let _ : Algebra (algebraicClosure L (evaluation_field hM ρ)) (affine_chart_to_sections hM ρ b) :=
    ι.toAlgebra
  have : Algebra.FiniteType (algebraicClosure L (evaluation_field hM ρ))
      (affine_chart_to_sections hM ρ b) := by
    refine ⟨⟨Finset.univ.image fun c =>
      (⟨_, Algebra.subset_adjoin (Set.mem_union_right _ ⟨c, rfl⟩)⟩ : affine_chart_to_sections hM ρ b), ?_⟩⟩
    rw [eq_top_iff]
    rintro ⟨x, hx⟩ -
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with hx | ⟨c, rfl⟩
      · change algebraMap (algebraicClosure L (evaluation_field hM ρ)) _
          ⟨x, mem_algebraicClosure_iff.2 hx⟩ ∈ _
        exact Subalgebra.algebraMap_mem _ _
      · exact Algebra.subset_adjoin
          (Finset.mem_coe.2 (Finset.mem_image.2 ⟨c, Finset.mem_univ _, rfl⟩))
    | algebraMap a =>
      change algebraMap (algebraicClosure L (evaluation_field hM ρ)) _
        ⟨_, mem_algebraicClosure_iff.2 (isAlgebraic_algebraMap a)⟩ ∈ _
      exact Subalgebra.algebraMap_mem _ _
    | add x y hx hy ihx ihy =>
      change (⟨x, hx⟩ + ⟨y, hy⟩ : affine_chart_to_sections hM ρ b) ∈ _
      exact add_mem ihx ihy
    | mul x y hx hy ihx ihy =>
      change (⟨x, hx⟩ * ⟨y, hy⟩ : affine_chart_to_sections hM ρ b) ∈ _
      exact mul_mem ihx ihy
  obtain ⟨φ, h_loc_704, h_measurable_34⟩ := exists_complex_extension_killing_ideal m ψ
  refine ⟨φ, fun a => (h_loc_704 _).trans (h_loc_5786 a), fun k hk => ?_, h_measurable_34⟩
  filter_upwards [hψ ⟨(k : evaluation_field hM ρ), mem_algebraicClosure_iff.2 hk⟩] with z hz
  rw [hz]
  exact (h_loc_704 _).symm

private theorem ae_twisted_eval_of_algebraic (hAn : matrix_function_bound_1) (h_loc_2886 : analytic_number_field_transfer_condition)
    (hτ : Siegel_1 τ) (hρ : period_evaluation_compatible L i τ M F ρ) (hM : 0 < M) {b : Der_100 g M}
    (φ : affine_chart_to_sections hM ρ b →+* ℂ)
    (h_arg_2040 : ∀ k : affine_chart_to_sections hM ρ b, IsAlgebraic L (k : evaluation_field hM ρ) →
      ∀ᵐ z, twisted_period_evaluation i τ (Equiv.refl _) (fun _ => 1) ρ
        (((k : evaluation_field hM ρ)) : F) z = φ k)
    {z₀ : Fin g → ℂ} (hz₀ : the_102 M τ z₀ b ≠ 0)
    (h_loc_21117 : ∀ c, φ ⟨evaluation_coordinate hM ρ c / evaluation_coordinate hM ρ b,
      Algebra.subset_adjoin (Set.mem_union_right _ ⟨c, rfl⟩)⟩ =
        the_102 M τ z₀ c / the_102 M τ z₀ b)
    (k : affine_chart_to_sections hM ρ b) :
    ∃ G : (Fin g → ℂ) → ℂ, ContinuousOn G {z | the_102 M τ z b ≠ 0} ∧ G z₀ = φ k ∧
      ∀ᵐ z, twisted_period_evaluation i τ (Equiv.refl _) (fun _ => 1) ρ
        (((k : evaluation_field hM ρ)) : F) z = G z := by
  have hrep : ∀ x : evaluation_field hM ρ, ∃ P Q : MvPolynomial (Der_100 g M) L,
      ρ Q ≠ 0 ∧ (x : F) = ρ P / ρ Q := fun x => exists_polynomial_fraction hM x.2
  have hθ : ∀ c, Continuous fun z => the_102 M τ z c := fun c =>
    continuousOn_univ.1 (hAn g M τ hτ c).continuousOn
  have hb : evaluation_coordinate hM ρ b ≠ 0 := by
    intro h0
    have e : (⟨evaluation_coordinate hM ρ b / evaluation_coordinate hM ρ b,
        Algebra.subset_adjoin (Set.mem_union_right _ ⟨b, rfl⟩)⟩ : affine_chart_to_sections hM ρ b) = 0 :=
      Subtype.ext (by simp [h0])
    have := h_loc_21117 b
    rw [e, map_zero, div_self hz₀] at this
    exact zero_ne_one this
  have hbF : ρ (X b) / ρ (X (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩)) ≠ 0 := by
    intro h0
    apply hb
    exact Subtype.ext h0
  obtain ⟨h_le_6741, h_loc_24386⟩ := div_ne_zero_iff.1 hbF
  obtain ⟨x, hx⟩ := k
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | ⟨c, rfl⟩
    · exact ⟨fun _ => φ ⟨x, Algebra.subset_adjoin (Set.mem_union_left _ hx)⟩,
        continuousOn_const, rfl, h_arg_2040 ⟨x, Algebra.subset_adjoin (Set.mem_union_left _ hx)⟩ hx⟩
    · refine ⟨fun z => the_102 M τ z c / the_102 M τ z b,
        (hθ c).continuousOn.div (hθ b).continuousOn fun z hz => hz, (h_loc_21117 c).symm, ?_⟩
      have e : (((evaluation_coordinate hM ρ c / evaluation_coordinate hM ρ b : evaluation_field hM ρ)) :
          F) = ρ (X c) / ρ (X b) := by
        rw [IntermediateField.coe_div]
        exact div_div_div_cancel_right₀ h_loc_24386 _ _
      filter_upwards [period_evaluation_division (P := X c) h_loc_2886 hτ hρ h_le_6741] with z hz
      rw [e, hz]
      simp [eval_period_polynomial]
  | algebraMap a =>
    exact ⟨fun _ => φ ⟨_, Subalgebra.algebraMap_mem _ a⟩, continuousOn_const, rfl,
      h_arg_2040 _ (isAlgebraic_algebraMap a)⟩
  | add x y hx hy ihx ihy =>
    obtain ⟨G₁, hc₁, hz₁, ha₁⟩ := ihx
    obtain ⟨G₂, hc₂, hz₂, ha₂⟩ := ihy
    refine ⟨fun z => G₁ z + G₂ z, hc₁.add hc₂, ?_, ?_⟩
    · show G₁ z₀ + G₂ z₀ = φ (⟨x, hx⟩ + ⟨y, hy⟩)
      rw [map_add, hz₁, hz₂]
    · filter_upwards [ha₁, ha₂, ae_fraction_mul h_loc_2886 hτ hρ (hrep x) (hrep y)]
        with z h₁ h₂ h₃
      rw [← h₁, ← h₂, ← h₃]
      rfl
  | mul x y hx hy ihx ihy =>
    obtain ⟨G₁, hc₁, hz₁, ha₁⟩ := ihx
    obtain ⟨G₂, hc₂, hz₂, ha₂⟩ := ihy
    refine ⟨fun z => G₁ z * G₂ z, hc₁.mul hc₂, ?_, ?_⟩
    · show G₁ z₀ * G₂ z₀ = φ (⟨x, hx⟩ * ⟨y, hy⟩)
      rw [map_mul, hz₁, hz₂]
    · filter_upwards [ha₁, ha₂, ae_fraction_add h_loc_2886 hτ hρ (hrep x) (hrep y)]
        with z h₁ h₂ h₃
      rw [← h₁, ← h₂, ← h₃]
      rfl

private theorem theta_ratio_jacobian_regularity (hAn : matrix_function_bound_1) (hτ : Siegel_1 τ)
    (b : Der_100 g M) (I : Fin g → Der_100 g M) :
    ContinuousOn (fun z => (Matrix.of fun j k : Fin g =>
      fderiv ℂ (fun z => the_102 M τ z (I j) / the_102 M τ z b) z
        (Pi.single k 1)).det) {z | the_102 M τ z b ≠ 0} := by
  have h_loc_12721 : ∀ j, AnalyticOnNhd ℂ
      (fun z => the_102 M τ z (I j) / the_102 M τ z b)
      {z | the_102 M τ z b ≠ 0} := fun j =>
    ((hAn g M τ hτ (I j)).mono (Set.subset_univ _)).div
      ((hAn g M τ hτ b).mono (Set.subset_univ _)) fun z hz => hz
  rw [continuousOn_iff_continuous_domRestrict]
  refine Continuous.matrix_det (continuous_matrix fun j k => ?_)
  exact continuousOn_iff_continuous_domRestrict.1
    (((h_loc_12721 j).fderiv.continuousOn).clm_apply continuousOn_const)

theorem analytic_family_bound_holds : analytic_family_bound := by
  intro hAn h_loc_2886 h_loc_392 h_loc_5826 h_exists_166 g
  obtain ⟨M₁, hM₁, h_arg_2207⟩ := h_loc_392 g
  obtain ⟨M₂, hM₂, h_arg_14336⟩ := h_loc_5826 g
  obtain ⟨M₃, h_loc_4806, h_arg_4948⟩ := h_exists_166 g
  refine ⟨M₁ * M₂ * M₃, by positivity, ?_⟩
  intro M hM height_ratio_le τ hτ L _ _ i y hy F _ _ ρ hρ m hm b
  have d₁ : M₁ ∣ M := (dvd_mul_of_dvd_left (dvd_mul_right M₁ M₂) M₃).trans height_ratio_le
  have d₂ : M₂ ∣ M := (dvd_mul_of_dvd_left (dvd_mul_left M₂ M₁) M₃).trans height_ratio_le
  have d₃ : M₃ ∣ M := (dvd_mul_left M₃ _).trans height_ratio_le
  obtain ⟨c, hc0, h_loc_13515⟩ := h_arg_4948 M hM d₃ τ hτ L i y hy F ρ hρ m hm
  choose lift_period_matrix hme_112 h_lt_806 h_arg_9452 using h_loc_13515 b
  let lift_paired_indices : (Fin g → Der_100 g M) → affine_chart_to_sections hM ρ b := fun I => ⟨lift_period_matrix I, hme_112 I⟩
  have hunit : Ideal.span (Set.range lift_paired_indices) = ⊤ := by
    by_contra eva_108
    obtain ⟨m', hm', hle⟩ := Ideal.exists_le_maximal _ eva_108
    obtain ⟨φ, h_loc_8339, h_arg_2040, h_measurable_34⟩ := exists_chart_hom_extending_embedding hAn h_loc_2886 hτ hρ hM b m'
    obtain ⟨z₀, hz₀, h_loc_21117⟩ := h_arg_14336 M hM d₂ τ hτ L i y hy F ρ hρ b φ h_loc_8339 h_arg_2040
    obtain ⟨I, dif_105⟩ := h_arg_2207 M hM d₁ τ hτ b z₀ hz₀
    obtain ⟨G, hco_100, h_loc_3456, h_loc_1857⟩ :=
      ae_twisted_eval_of_algebraic hAn h_loc_2886 hτ hρ hM φ h_arg_2040 hz₀ h_loc_21117 (lift_paired_indices I)
    have hU : IsOpen {z | the_102 M τ z b ≠ 0} :=
      isOpen_ne_fun (continuousOn_univ.1 (hAn g M τ hτ b).continuousOn) continuous_const
    have hae : (fun z => c * G z) =ᵐ[volume.restrict {z | the_102 M τ z b ≠ 0}]
        fun z => (Matrix.of fun j k : Fin g =>
          fderiv ℂ (fun z => the_102 M τ z (I j) / the_102 M τ z b) z
            (Pi.single k 1)).det := by
      refine ae_restrict_of_ae ?_
      filter_upwards [h_loc_1857, h_arg_9452 I] with z h₁ h₂
      rw [← h₁]
      exact h₂
    have combine_polynomial_atlases : ContinuousOn (fun z => c * G z) {z | the_102 M τ z b ≠ 0} :=
      continuousOn_const.mul hco_100
    have heq : c * G z₀ = _ := Measure.eqOn_open_of_ae_eq hae hU combine_polynomial_atlases
      (theta_ratio_jacobian_regularity hAn hτ b I) hz₀
    have house_zero_2 : φ (lift_paired_indices I) = 0 := h_measurable_34 _ (hle (Ideal.subset_span ⟨I, rfl⟩))
    rw [h_loc_3456, house_zero_2, mul_zero] at heq
    exact dif_105 heq.symm
  rw [Ideal.eq_top_iff_one, Ideal.mem_span_range_iff_exists_fun] at hunit
  obtain ⟨a, ha⟩ := hunit
  let e := Fintype.equivFin (Fin g → Der_100 g M)
  refine ⟨Fintype.card (Fin g → Der_100 g M), fun k => (a (e.symm k) : _),
    fun k => lift_period_matrix (e.symm k), fun k => e.symm k, fun k => ⟨(a (e.symm k)).2, hme_112 _, h_lt_806 _⟩, ?_⟩
  have h1 := congrArg (fun x : affine_chart_to_sections hM ρ b => (x : evaluation_field hM ρ)) ha
  simp only [AddSubmonoidClass.coe_finsetSum, Subalgebra.coe_mul, OneMemClass.coe_one] at h1
  rw [← h1]
  exact Equiv.sum_comp e.symm (fun I => (a I : evaluation_field hM ρ) * lift_period_matrix I)

end w_arith.AbelianHeights_1
