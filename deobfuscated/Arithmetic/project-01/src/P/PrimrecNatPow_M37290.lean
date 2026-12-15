module
public import P.UniformIdealGrowth_M87805
public import P.LogHeightIntLeOfAbsLe_M52286

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open NumberField Height MvPolynomial IsDedekindDomain Module

private lemma coeff_prod_one_sub_pow {ι : Type} (M : ℕ) (hM : 1 ≤ M) (T : Finset ι) :
    (∀ m, |(((∏ j ∈ T, (1 - X j ^ M : MvPolynomial ι ℤ)).coeff m : ℤ) : ℝ)| ≤ 1) ∧
      ∀ m j, j ∉ T → m j ≠ 0 → (∏ j ∈ T, (1 - X j ^ M : MvPolynomial ι ℤ)).coeff m = 0 := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    refine ⟨fun m => ?_, fun m j _ hm => ?_⟩
    · simp only [Finset.prod_empty, coeff_one]
      split_ifs <;> simp
    · simp only [Finset.prod_empty, coeff_one]
      rw [ite_eq_right_iff]
      rintro rfl
      exact absurd rfl hm
  | insert a T h_loc_10277 ih =>
    obtain ⟨hb, hs⟩ := ih
    rw [Finset.prod_insert h_loc_10277]
    set p := ∏ j ∈ T, (1 - X j ^ M : MvPolynomial ι ℤ)
    have key : ∀ m, ((1 - X a ^ M) * p).coeff m =
        p.coeff m - if Finsupp.single a M ≤ m then p.coeff (m - Finsupp.single a M) else 0 := by
      intro m
      rw [sub_mul, one_mul, coeff_sub, mul_comm, X_pow_eq_monomial, coeff_mul_monomial']
      simp
    refine ⟨fun m => ?_, fun m j hj hm => ?_⟩
    · rw [key]
      split_ifs with h
      · have parabolic_automorphism_of_scale : m a ≠ 0 := by
          have := h a
          simp only [Finsupp.single_eq_same] at this
          omega
        rw [hs m a h_loc_10277 parabolic_automorphism_of_scale, zero_sub]
        push_cast
        rw [abs_neg]
        exact hb _
      · simpa using hb m
    · rw [key]
      have h_ne_28 : j ≠ a := fun h => hj (h ▸ Finset.mem_insert_self _ _)
      have h_loc_10535 : j ∉ T := fun h => hj (Finset.mem_insert_of_mem h)
      rw [hs m j h_loc_10535 hm]
      split_ifs with h
      · rw [hs _ j h_loc_10535]
        · simp
        · simpa [Finsupp.single_apply, Ne.symm h_ne_28] using hm
      · simp

private lemma prime_avoidance_of_local_data (d g : ℕ) (ι : Type) [Fintype ι] (L : Type)
    [Field L] [NumberField L] (hL : finrank ℚ L ≤ d) (ω : ι → 𝓞 L) (q : ℕ) (hq : q.Prime)
    (h_loc_3709 : q ≤ d)
    (hω : ∀ w : HeightOneSpectrum (𝓞 L), (q : 𝓞 L) ∈ w.asIdeal → ∃ f, ω f ∉ w.asIdeal) :
    ∃ Φ : ι → MvPolynomial ι ℤ,
      (∀ f, (Φ f).totalDegree ≤ (Fintype.card ι + 1) * ((g + 1) * (d ^ d).factorial)) ∧
        (∀ f m, |(((Φ f).coeff m : ℤ) : ℝ)| ≤ 1) ∧
        ∀ w : HeightOneSpectrum (𝓞 L), (q : 𝓞 L) ∈ w.asIdeal →
          ∑ f, aeval ω (Φ f) * ω f ^ g ∉ w.asIdeal := by
  classical
  set M := (g + 1) * (d ^ d).factorial with hM
  have hM1 : 1 ≤ M := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have h_le_8841 : g ≤ M := le_trans (Nat.le_succ g) (Nat.le_mul_of_pos_right _ (Nat.factorial_pos _))
  set σ := Fintype.equivFin ι
  let Φ : ι → MvPolynomial ι ℤ := fun f =>
    X f ^ (M - g) * ∏ j ∈ Finset.univ.filter (fun j => σ j < σ f), (1 - X j ^ M)
  refine ⟨Φ, fun f => ?_, fun f m => ?_, fun w hw => ?_⟩
  ·
    have h1 : ∀ j, (1 - X j ^ M : MvPolynomial ι ℤ).totalDegree ≤ M := fun j =>
      (totalDegree_sub _ _).trans (by simp)
    calc (Φ f).totalDegree
        ≤ (X f ^ (M - g) : MvPolynomial ι ℤ).totalDegree +
            (∏ j ∈ Finset.univ.filter (fun j => σ j < σ f), (1 - X j ^ M :
              MvPolynomial ι ℤ)).totalDegree := totalDegree_mul _ _
      _ ≤ M + Fintype.card ι * M := by
          gcongr
          · rw [totalDegree_X_pow]
            omega
          · refine (totalDegree_finsetProd _ _).trans ?_
            refine (Finset.sum_le_card_nsmul _ _ M fun j _ => h1 j).trans ?_
            rw [smul_eq_mul]
            gcongr
            exact Finset.card_filter_le _ _
      _ = (Fintype.card ι + 1) * M := by ring
  ·
    obtain ⟨hb, -⟩ :=
      coeff_prod_one_sub_pow M hM1 (Finset.univ.filter (fun j => σ j < σ f))
    change |(((X f ^ (M - g) * ∏ j ∈ Finset.univ.filter (fun j => σ j < σ f),
      (1 - X j ^ M : MvPolynomial ι ℤ)).coeff m : ℤ) : ℝ)| ≤ 1
    rw [mul_comm, X_pow_eq_monomial, coeff_mul_monomial']
    split_ifs
    · simpa using hb _
    · simp
  ·
    intro hmem
    set F := 𝓞 L ⧸ w.asIdeal
    let _ : Field F := Ideal.Quotient.field w.asIdeal
    let _ : Fintype F := Fintype.ofFinite F
    set π := Ideal.Quotient.mk w.asIdeal
    have hcard : Fintype.card F ≤ d ^ d := by
      have hdvd : ((Ideal.absNorm w.asIdeal : ℕ) : ℤ) ∣ Algebra.norm ℤ (q : 𝓞 L) :=
        Ideal.absNorm_dvd_norm_of_mem hw
      rw [show (q : 𝓞 L) = algebraMap ℤ (𝓞 L) (q : ℤ) by simp, Algebra.norm_algebraMap,
        RingOfIntegers.rank] at hdvd
      have h_loc_24136 : Ideal.absNorm w.asIdeal ∣ q ^ finrank ℚ L := by exact_mod_cast hdvd
      have hpos : 0 < q ^ finrank ℚ L := pow_pos hq.pos _
      have habs : Ideal.absNorm w.asIdeal = Fintype.card F := by
        rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card]
      rw [← habs]
      calc Ideal.absNorm w.asIdeal ≤ q ^ finrank ℚ L := Nat.le_of_dvd hpos h_loc_24136
        _ ≤ q ^ d := Nat.pow_le_pow_right hq.pos hL
        _ ≤ d ^ d := Nat.pow_le_pow_left h_loc_3709 d
    have h_loc_11692 : ∀ a : F, a ≠ 0 → a ^ M = 1 := by
      intro a ha
      have h1 : a ^ (Fintype.card F - 1) = 1 := FiniteField.pow_card_sub_one_eq_one a ha
      have h2 : 1 < Fintype.card F := Fintype.one_lt_card
      have h_loc_17015 : Fintype.card F - 1 ∣ M :=
        (Nat.dvd_factorial (by omega) (by omega)).trans (Dvd.intro_left _ rfl)
      obtain ⟨k, hk⟩ := h_loc_17015
      rw [hk, pow_mul, h1, one_pow]
    obtain ⟨f₀, hf₀, stable_subspace_of_commuting_span⟩ :=
      (Finset.univ.filter (fun f => ω f ∉ w.asIdeal)).exists_min_image σ
        (by obtain ⟨f, hf⟩ := hω w hw; exact ⟨f, by simp [hf]⟩)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf₀ stable_subspace_of_commuting_span
    have hbelow : ∀ j, σ j < σ f₀ → π (ω j) = 0 := by
      intro j hj
      rw [Ideal.Quotient.eq_zero_iff_mem]
      by_contra h_loc_11716
      exact absurd (stable_subspace_of_commuting_span j h_loc_11716) (not_le.mpr hj)
    have h_loc_7598 : π (ω f₀) ^ M = 1 := h_loc_11692 _ (by rwa [Ne, Ideal.Quotient.eq_zero_iff_mem])
    have hsum : π (∑ f, aeval ω (Φ f) * ω f ^ g) = 1 := by
      have h_loc_5629 : ∀ f, π (aeval ω (Φ f) * ω f ^ g) = π (ω f) ^ M *
          ∏ j ∈ Finset.univ.filter (fun j => σ j < σ f), (1 - π (ω j) ^ M) := by
        intro f
        simp only [Φ, map_mul, map_pow, map_prod, map_sub, map_one, aeval_X]
        rw [mul_right_comm, ← pow_add, Nat.sub_add_cancel h_le_8841]
      rw [map_sum, Finset.sum_eq_single f₀]
      · rw [h_loc_5629, h_loc_7598, one_mul]
        refine Finset.prod_eq_one fun j hj => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        rw [hbelow j hj, zero_pow (by omega), sub_zero]
      · intro f _ hf
        rw [h_loc_5629]
        rcases lt_or_gt_of_ne (σ.injective.ne hf) with h | h
        · rw [hbelow f h, zero_pow (by omega), zero_mul]
        · refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (i := f₀) (by simp [h]) ?_)
          rw [h_loc_7598, sub_self]
      · simp
    rw [(Ideal.Quotient.eq_zero_iff_mem).mpr hmem] at hsum
    exact zero_ne_one hsum

def modular_level_bound (N : ℕ) : ℕ := (N + 1) * ((N + 1) * (N ^ N).factorial)

def generator_bound (N : ℕ) : ℕ :=
  (N + 1) * (modular_level_bound N + 1) ^ N *
    (N * (modular_level_bound N + 1) + N + 3 + modular_level_bound N) + N

private lemma factorial_bound_mono {N d g k : ℕ} (hd : d ≤ N) (hg : g ≤ N)
    (hk : k ≤ N) : (k + 1) * ((g + 1) * (d ^ d).factorial) ≤ modular_level_bound N := by
  have h1 : d ^ d ≤ N ^ N := by
    rcases Nat.eq_zero_or_pos d with rfl | has_matrix_derivative_at_ratio
    · rcases Nat.eq_zero_or_pos N with rfl | lie_103
      · simp
      · simpa using Nat.one_le_pow N N lie_103
    · calc d ^ d ≤ N ^ d := Nat.pow_le_pow_left hd d
        _ ≤ N ^ N := Nat.pow_le_pow_right (by omega) hd
  have h2 := Nat.factorial_le h1
  unfold modular_level_bound
  exact Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) h2)

private lemma primrec_nat_pow_3 : Primrec₂ fun a n : ℕ => a ^ n := by
  have h : Primrec fun p : ℕ × ℕ => (fun x => p.1 * x)^[p.2] 1 :=
    Primrec.nat_iterate Primrec.snd (Primrec.const 1)
      (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂
  refine h.of_eq fun p => ?_
  obtain ⟨a, n⟩ := p
  dsimp only
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', ih, pow_succ, mul_comm]

private lemma primrec_factorial : Primrec Nat.factorial := by
  have h : Primrec fun n : ℕ => Nat.rec (motive := fun _ => ℕ) 1 (fun y IH => (y + 1) * IH) n :=
    Primrec.nat_rec' Primrec.id (Primrec.const 1)
      (Primrec.nat_mul.comp (Primrec.succ.comp (Primrec.fst.comp Primrec.snd))
        (Primrec.snd.comp Primrec.snd)).to₂
  refine h.of_eq fun n => ?_
  induction n with
  | zero => rfl
  | succ k ih => rw [Nat.factorial_succ, ← ih]

private lemma primrec_factorial_bound : Primrec modular_level_bound := by
  have hsucc : Primrec fun N : ℕ => N + 1 := Primrec.succ
  have h : Primrec fun N : ℕ => (N + 1) * ((N + 1) * (N ^ N).factorial) :=
    Primrec.nat_mul.comp hsucc (Primrec.nat_mul.comp hsucc
      (primrec_factorial.comp (primrec_nat_pow_3.comp Primrec.id Primrec.id)))
  exact h.of_eq fun N => rfl

theorem computable_arithmetic_bound : Computable generator_bound := by
  have hE := primrec_factorial_bound
  have hsucc : Primrec fun N : ℕ => N + 1 := Primrec.succ
  have number_field_polynomial_4 : Primrec fun N : ℕ => modular_level_bound N + 1 := Primrec.succ.comp hE
  have hP : Primrec fun N : ℕ => (modular_level_bound N + 1) ^ N :=
    primrec_nat_pow_3.comp number_field_polynomial_4 Primrec.id
  have hX : Primrec fun N : ℕ =>
      N * (modular_level_bound N + 1) + N + 3 + modular_level_bound N :=
    Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_add.comp
      (Primrec.nat_mul.comp Primrec.id number_field_polynomial_4) Primrec.id) (Primrec.const 3)) hE
  have h : Primrec fun N : ℕ => (N + 1) * (modular_level_bound N + 1) ^ N *
      (N * (modular_level_bound N + 1) + N + 3 + modular_level_bound N) + N :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.nat_mul.comp hsucc hP) hX) Primrec.id
  exact (h.of_eq fun N => rfl).to_comp

private lemma logarithmic_estimate_le_bound {N k g D₀ : ℕ}
    (h_loc_8654 : modular_level_bound N = D₀)
    (hk : k ≤ N) (hg : g ≤ N) :
    (g : ℝ) ≤ generator_bound N ∧
      (k + 1) * ((D₀ : ℝ) + 1) ^ k * (k * Real.log (D₀ + 1) + Real.log ((N : ℝ) + 1)) +
        Real.log k ≤ generator_bound N ∧
      2 * (k + 1) * ((D₀ : ℝ) + 1) ^ k ≤ generator_bound N ∧
      (k + 1) * ((D₀ : ℝ) + 1) ^ k * D₀ + g ≤ generator_bound N := by
  have lie_103 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hD0 : (0 : ℝ) ≤ D₀ := Nat.cast_nonneg D₀
  have h_loc_7360 : (k : ℝ) ≤ N := by exact_mod_cast hk
  have h_loc_3569 : (g : ℝ) ≤ N := by exact_mod_cast hg
  set a : ℝ := ((D₀ : ℝ) + 1) ^ k with ha
  set β : ℝ := k * Real.log (D₀ + 1) + Real.log ((N : ℝ) + 1) with hβ
  set P : ℝ := ((D₀ : ℝ) + 1) ^ N with hP
  have hP0 : 0 ≤ P := by positivity
  have harnack_imaginary_part : 1 ≤ a := one_le_pow₀ (by linarith)
  have h_loc_18871 : a ≤ P := pow_le_pow_right₀ (by linarith) hk
  have h_loc_86 : 0 ≤ ((N : ℝ) + 1) * P := by positivity
  have h_ne_zero_1056 : 0 ≤ β := by
    have : 0 ≤ Real.log ((D₀ : ℝ) + 1) := Real.log_nonneg (by linarith)
    have : 0 ≤ Real.log ((N : ℝ) + 1) := Real.log_nonneg (by linarith)
    positivity
  have hF : (generator_bound N : ℝ) =
      (N + 1) * P * (N * ((D₀ : ℝ) + 1) + N + 3 + D₀) + N := by
    rw [hP, ← h_loc_8654]
    unfold generator_bound
    push_cast
    ring
  have h_le_5552 : β ≤ N * ((D₀ : ℝ) + 1) + (N + 1) := by
    have h1 : Real.log ((D₀ : ℝ) + 1) ≤ (D₀ : ℝ) + 1 := Real.log_le_self (by linarith)
    have h2 : Real.log ((N : ℝ) + 1) ≤ N + 1 := Real.log_le_self (by linarith)
    have h3 : (k : ℝ) * Real.log ((D₀ : ℝ) + 1) ≤ N * ((D₀ : ℝ) + 1) :=
      mul_le_mul h_loc_7360 h1 (Real.log_nonneg (by linarith)) lie_103
    rw [hβ]
    linarith
  have hka : (k + 1) * a ≤ (N + 1) * P := mul_le_mul (by linarith) h_loc_18871 (by linarith) (by linarith)
  rw [hF]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have : 0 ≤ (N + 1) * P * (N * ((D₀ : ℝ) + 1) + N + 3 + D₀) := by positivity
    linarith
  · have h1 : (k + 1) * a * β ≤ (N + 1) * P * (N * ((D₀ : ℝ) + 1) + (N + 1)) :=
      mul_le_mul hka h_le_5552 h_ne_zero_1056 h_loc_86
    have h2 : Real.log k ≤ N := (Real.log_le_self (Nat.cast_nonneg k)).trans h_loc_7360
    have h3 : 0 ≤ (N + 1) * P * (2 + D₀) := by positivity
    have h4 : (N + 1) * P * (N * ((D₀ : ℝ) + 1) + N + 3 + D₀) + N =
        (N + 1) * P * (N * ((D₀ : ℝ) + 1) + (N + 1)) + (N + 1) * P * (2 + D₀) + N := by ring
    linarith
  · have h1 : 2 * (k + 1) * a ≤ (N + 1) * P * 2 := by nlinarith
    have h3 : 0 ≤ (N + 1) * P * (N * ((D₀ : ℝ) + 1) + N + 1 + D₀) := by positivity
    have h4 : (N + 1) * P * (N * ((D₀ : ℝ) + 1) + N + 3 + D₀) + N =
        (N + 1) * P * 2 + (N + 1) * P * (N * ((D₀ : ℝ) + 1) + N + 1 + D₀) + N := by ring
    linarith
  · have h1 : (k + 1) * a * D₀ ≤ (N + 1) * P * D₀ := mul_le_mul_of_nonneg_right hka hD0
    have h3 : 0 ≤ (N + 1) * P * (N * ((D₀ : ℝ) + 1) + N + 3) := by positivity
    have h4 : (N + 1) * P * (N * ((D₀ : ℝ) + 1) + N + 3 + D₀) + N =
        (N + 1) * P * D₀ + (N + 1) * P * (N * ((D₀ : ℝ) + 1) + N + 3) + N := by ring
    linarith

theorem dedekind_comparison_bound : uniform_arithmetic_growth_1 generator_bound := by
  classical
  intro N d g ι _ h_le_4383 h_loc_11898 h_loc_21313 L _ _ hL ω S h_loc_968 hint hprim
  set D₀ : ℕ := modular_level_bound N with h_loc_8654
  set k : ℕ := Fintype.card ι with hk
  have h_le_521 : (k + 1) * ((g + 1) * (d ^ d).factorial) ≤ D₀ :=
    factorial_bound_mono h_le_4383 h_loc_11898 h_loc_21313
  set c : ℝ := N + 1 with hc
  set a : ℝ := ((D₀ : ℝ) + 1) ^ k with ha
  set β : ℝ := k * Real.log (D₀ + 1) + Real.log c with hβ
  have lie_103 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hD0 : (0 : ℝ) ≤ D₀ := Nat.cast_nonneg D₀
  have hc1 : 1 ≤ c := by rw [hc]; linarith
  have harnack_imaginary_part : 1 ≤ a := one_le_pow₀ (by linarith)
  have h_ne_zero_1056 : 0 ≤ β := by
    have : 0 ≤ Real.log ((D₀ : ℝ) + 1) := Real.log_nonneg (by linarith)
    have : 0 ≤ Real.log c := Real.log_nonneg hc1
    positivity
  have h_le_7928 : 0 ≤ Real.log k := Real.log_natCast_nonneg k
  have h_gt_5 := logarithmic_estimate_le_bound (D₀ := D₀) h_loc_8654.symm h_loc_21313 h_loc_11898
  set subgroup_set_condition : ℝ := (generator_bound N : ℝ) with h_loc_16681
  have h_loc_20745 : (g : ℝ) ≤ subgroup_set_condition := h_gt_5.1
  have hA1 : (k + 1) * a * β + Real.log k ≤ subgroup_set_condition := h_gt_5.2.1
  have hA2 : 2 * (k + 1) * a ≤ subgroup_set_condition := h_gt_5.2.2.1
  have complex_derivative_eq : (k + 1) * a * D₀ + g ≤ subgroup_set_condition := h_gt_5.2.2.2
  have analytic_geometry : 0 ≤ subgroup_set_condition := Nat.cast_nonneg _
  clear h_gt_5
  set n : ℝ := (finrank ℚ L : ℝ) with hn
  have form_nonneg_of_mem : 0 ≤ n := Nat.cast_nonneg _
  have hδ : 0 ≤ Real.log |(discr L : ℝ)| := by
    apply Real.log_nonneg
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero L)
  have hswap : ∀ y : L, logHeight ![(1 : L), y] = logHeight₁ y := fun y => by
    rw [logHeight_swap, logHeight₁_eq_logHeight]
  simp only [hswap]
  set T : ℝ := ∑ f, logHeight₁ (ω f) with hT
  have adj_101 : 0 ≤ T := Finset.sum_nonneg fun _ _ => zero_le_logHeight₁ _
  let ω' : ι → 𝓞 L := fun f => ⟨ω f, hint f⟩
  have h_loc_17030 : ∀ f, algebraMap (𝓞 L) L (ω' f) = ω f := fun _ => rfl
  rcases S.eq_empty_or_nonempty with rfl | hS
  ·
    obtain ⟨f₀, hf₀⟩ := Function.ne_iff.mp h_loc_968
    have hf₀' : ω f₀ ≠ 0 := by simpa using hf₀
    let A : ι → L := Pi.single f₀ (ω f₀ ^ g)⁻¹
    refine ⟨A, ?_, by simp, fun f => ?_⟩
    · rw [Fintype.sum_eq_single f₀ (fun f hf => by simp [A, hf])]
      simpa [A] using inv_mul_cancel₀ (pow_ne_zero g hf₀')
    · have hA : logHeight₁ (A f) ≤ g * T := by
        by_cases hf : f = f₀
        · subst hf
          rw [show A f = (ω f ^ g)⁻¹ by simp [A], logHeight₁_inv, logHeight₁_pow]
          exact mul_le_mul_of_nonneg_left
            (Finset.single_le_sum (fun _ _ => zero_le_logHeight₁ _) (Finset.mem_univ _))
            (Nat.cast_nonneg g)
        · rw [show A f = 0 by simp [A, hf], logHeight₁_zero]
          positivity
      simp only [Finset.sum_empty, zero_add, mul_one]
      have h1 : (g : ℝ) * T ≤ subgroup_set_condition * T := mul_le_mul_of_nonneg_right h_loc_20745 adj_101
      have h2 : 0 ≤ subgroup_set_condition * Real.log |(discr L : ℝ)| := mul_nonneg analytic_geometry hδ
      have h3 : 0 ≤ subgroup_set_condition * n := mul_nonneg analytic_geometry form_nonneg_of_mem
      have h4 : subgroup_set_condition * (T + Real.log |(discr L : ℝ)| + n) =
          subgroup_set_condition * T + subgroup_set_condition * Real.log |(discr L : ℝ)| + subgroup_set_condition * n := by ring
      linarith
  have h_mem_684 : ∀ q ∈ S, ∀ w : HeightOneSpectrum (𝓞 L), ((q : ℕ) : 𝓞 L) ∈ w.asIdeal →
      ∃ f, ω' f ∉ w.asIdeal := by
    intro q hq w hw
    obtain ⟨f, hf⟩ := hprim q hq w hw
    refine ⟨f, ?_⟩
    rw [← HeightOneSpectrum.valuation_eq_one_iff_notMem (v := w) (K := L), h_loc_17030]
    exact hf
  have key : ∀ q ∈ S, ∃ Φ : ι → MvPolynomial ι ℤ, (∀ f, (Φ f).totalDegree ≤ D₀) ∧
      (∀ f m, |(((Φ f).coeff m : ℤ) : ℝ)| ≤ c) ∧
      ∀ w : HeightOneSpectrum (𝓞 L), ((q : ℕ) : 𝓞 L) ∈ w.asIdeal →
        ∑ f, aeval ω' (Φ f) * ω' f ^ g ∉ w.asIdeal := by
    intro q hq
    by_cases h_loc_3709 : (q : ℕ) ≤ d
    · obtain ⟨Φ, h1, h2, h3⟩ :=
        prime_avoidance_of_local_data d g ι L hL ω' q q.prop h_loc_3709 (h_mem_684 q hq)
      exact ⟨Φ, fun f => (h1 f).trans h_le_521, fun f m => (h2 f m).trans hc1, h3⟩
    · obtain ⟨l, hl, hw⟩ :=
        exists_simultaneous_prime_avoidance d g ι L hL ω' q q.prop (not_le.mp h_loc_3709) (h_mem_684 q hq)
      refine ⟨fun f => MvPolynomial.C (l f : ℤ),
        fun f => by rw [MvPolynomial.totalDegree_C]; exact Nat.zero_le _, fun f m => ?_,
        fun w hqw => by simpa using hw w hqw⟩
      rw [MvPolynomial.coeff_C]
      split_ifs
      · rw [hc]
        push_cast
        rw [abs_of_nonneg (by positivity)]
        have : (l f : ℝ) ≤ N := by exact_mod_cast (hl f).trans h_le_4383
        linarith
      · simp only [Int.cast_zero, abs_zero]
        linarith
  choose! h_arg_2570 h_le_7668 h_cont_19 h_cont_111 using key
  obtain ⟨e, he1, he0, h_arg_11473⟩ := exists_bounded_crt_coefficients S
  set Φ : ι → MvPolynomial ι ℤ := fun f => ∑ q ∈ S, MvPolynomial.C (e q) * h_arg_2570 q f with hΦ
  set B : ι → 𝓞 L := fun f => aeval ω' (Φ f) with hB
  set x : 𝓞 L := ∑ f, B f * ω' f ^ g with hx
  set X : Nat.Primes → 𝓞 L := fun q => ∑ f, aeval ω' (h_arg_2570 q f) * ω' f ^ g with hX
  have h_loc_23044 : x = ∑ q ∈ S, (e q : 𝓞 L) * X q := by
    simp only [hx, hB, hΦ, hX, map_sum, map_mul, MvPolynomial.aeval_C, Finset.sum_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun f _ => ?_
    simp [mul_assoc]
  have hxw : ∀ q ∈ S, ∀ w : HeightOneSpectrum (𝓞 L), ((q : ℕ) : 𝓞 L) ∈ w.asIdeal →
      x ∉ w.asIdeal := by
    intro q hq w hw h_loc_23743
    apply h_cont_111 q hq w hw
    have hsplit : x = X q + ((e q - 1 : ℤ) : 𝓞 L) * X q +
        ∑ p ∈ S.erase q, (e p : 𝓞 L) * X p := by
      rw [h_loc_23044, ← Finset.add_sum_erase S _ hq]
      push_cast
      ring
    have h_loc_7999 : ∀ z : ℤ, ((q : ℕ) : ℤ) ∣ z → (z : 𝓞 L) ∈ w.asIdeal := by
      rintro z ⟨t, rfl⟩
      push_cast
      exact w.asIdeal.mul_mem_right _ hw
    have h1 : ((e q - 1 : ℤ) : 𝓞 L) * X q ∈ w.asIdeal :=
      w.asIdeal.mul_mem_right _ (h_loc_7999 _ (he1 q hq))
    have h2 : ∑ p ∈ S.erase q, (e p : 𝓞 L) * X p ∈ w.asIdeal :=
      w.asIdeal.sum_mem fun p hp => w.asIdeal.mul_mem_right _
        (h_loc_7999 _ (he0 p (Finset.mem_of_mem_erase hp) q hq (Finset.ne_of_mem_erase hp).symm))
    have h3 : X q = x - ((e q - 1 : ℤ) : 𝓞 L) * X q - ∑ p ∈ S.erase q, (e p : 𝓞 L) * X p := by
      rw [hsplit]
      ring
    change X q ∈ w.asIdeal
    rw [h3]
    exact w.asIdeal.sub_mem (w.asIdeal.sub_mem h_loc_23743 h1) h2
  obtain ⟨q₀, hq₀⟩ := hS
  obtain ⟨w₀, hw₀⟩ := exists_height_one_prime_above_1 L q₀ q₀.prop
  have hx0 : x ≠ 0 := fun h => hxw q₀ hq₀ w₀ hw₀ (h ▸ w₀.asIdeal.zero_mem)
  set shifted_weierstrass_value : L := algebraMap (𝓞 L) L x with hxL
  have h_ne_zero_1180 : shifted_weierstrass_value ≠ 0 := by
    rw [hxL, ← map_zero (algebraMap (𝓞 L) L)]
    exact (FaithfulSMul.algebraMap_injective (𝓞 L) L).ne hx0
  refine ⟨fun f => algebraMap (𝓞 L) L (B f) / shifted_weierstrass_value, ?_, ?_, fun f => ?_⟩
  · have hsum : ∑ f, algebraMap (𝓞 L) L (B f) / shifted_weierstrass_value * ω f ^ g = shifted_weierstrass_value / shifted_weierstrass_value := by
      rw [hxL, hx, map_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [map_mul, map_pow, h_loc_17030]
      ring
    rw [hsum, div_self h_ne_zero_1180]
  · intro f q hq w hw
    have wed_100 : w.valuation L shifted_weierstrass_value = 1 :=
      (HeightOneSpectrum.valuation_eq_one_iff_notMem (v := w) (K := L)).mpr (hxw q hq w hw)
    rw [map_div₀, wed_100, div_one]
    exact w.valuation_le_one _
  set IntegralFieldRealization : ℝ := ∏ p ∈ S, ((p : ℕ) : ℝ) with h_le_7967
  set sq : ℝ := ∑ p ∈ S, Real.log ((p : ℕ) : ℝ) with hsq
  have hp1 : ∀ p : Nat.Primes, (1 : ℝ) ≤ ((p : ℕ) : ℝ) := fun p => by
    exact_mod_cast p.prop.one_lt.le
  have h_loc_22748 : IntegralFieldRealization = ((∏ p ∈ S, (p : ℕ) : ℕ) : ℝ) := by
    rw [h_le_7967]
    push_cast
    rfl
  have h_loc_7281 : 2 ^ S.card ≤ ∏ p ∈ S, (p : ℕ) :=
    Finset.pow_card_le_prod S _ 2 fun p _ => p.prop.two_le
  have h_le_6301 : 1 ≤ IntegralFieldRealization := by
    rw [h_loc_22748]
    exact_mod_cast (Nat.one_le_two_pow).trans h_loc_7281
  have h_loc_24727 : Real.log IntegralFieldRealization = sq := by
    rw [h_le_7967, Real.log_prod]
    exact fun p _ => by linarith [hp1 p]
  have h_le_4414 : 0 ≤ sq := Finset.sum_nonneg fun p _ => Real.log_nonneg (hp1 p)
  have exists_weighted_homogeneous_monic_relation : ∀ f, (Φ f).totalDegree ≤ D₀ := fun f => by
    refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun q hq => ?_)
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    exact h_le_7668 q hq f
  have hcoeff : ∀ f m, |(((Φ f).coeff m : ℤ) : ℝ)| ≤ IntegralFieldRealization * IntegralFieldRealization * c := fun f m => by
    have commute_adjoin_of_commute_pow : (Φ f).coeff m = ∑ q ∈ S, e q * (h_arg_2570 q f).coeff m := by
      simp only [hΦ, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul]
    rw [commute_adjoin_of_commute_pow]
    push_cast
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have h_loc_5629 : ∀ q ∈ S, |(e q : ℝ) * ((h_arg_2570 q f).coeff m : ℝ)| ≤ IntegralFieldRealization * c := fun q hq => by
      rw [abs_mul]
      have he : |(e q : ℝ)| ≤ IntegralFieldRealization := by
        rw [abs_of_nonneg (by exact_mod_cast (h_arg_11473 q hq).1), h_le_7967]
        exact_mod_cast (h_arg_11473 q hq).2
      exact mul_le_mul he (h_cont_19 q hq f m) (abs_nonneg _) (by linarith)
    refine (Finset.sum_le_sum h_loc_5629).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard : (S.card : ℝ) ≤ IntegralFieldRealization := by
      rw [h_loc_22748]
      exact_mod_cast (Nat.lt_two_pow_self).le.trans h_loc_7281
    have : 0 ≤ IntegralFieldRealization * c := by positivity
    nlinarith
  have nor_101 : 1 ≤ IntegralFieldRealization * IntegralFieldRealization * c := by
    have : 1 ≤ IntegralFieldRealization * IntegralFieldRealization := one_le_mul_of_one_le_of_one_le h_le_6301 h_le_6301
    nlinarith
  set R : ℝ := a * (n * (k * Real.log (D₀ + 1) + Real.log (IntegralFieldRealization * IntegralFieldRealization * c)) + D₀ * T) with hR
  have h_ne_zero_85 : ∀ f, logHeight₁ (algebraMap (𝓞 L) L (B f)) ≤ R := fun f => by
    have exi_115 : algebraMap (𝓞 L) L (B f) = aeval ω (Φ f) := by
      rw [hB, ← MvPolynomial.aeval_algebraMap_apply]
      rfl
    rw [exi_115]
    exact log_height_aeval_le_of_total_degree_le ω (Φ f) D₀ (IntegralFieldRealization * IntegralFieldRealization * c) (exists_weighted_homogeneous_monic_relation f) (hcoeff f) nor_101
  have hxh : logHeight₁ shifted_weierstrass_value ≤ n * Real.log k + (k * R + g * T) := by
    have hxs : shifted_weierstrass_value = ∑ f, algebraMap (𝓞 L) L (B f) * ω f ^ g := by
      rw [hxL, hx, map_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [map_mul, map_pow, h_loc_17030]
    rw [hxs]
    refine (logHeight₁_sum_le _ _).trans ?_
    rw [totalWeight_eq_finrank, Finset.card_univ, ← hk, ← hn]
    gcongr
    refine (Finset.sum_le_sum fun f _ => (logHeight₁_mul_le _ _).trans
      (add_le_add (h_ne_zero_85 f) (logHeight₁_pow (ω f) g).le)).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ← hk, nsmul_eq_mul,
      ← Finset.mul_sum]
  have h_loc_8034 : logHeight₁ (algebraMap (𝓞 L) L (B f) / shifted_weierstrass_value) ≤
      R + (n * Real.log k + (k * R + g * T)) := by
    rw [div_eq_mul_inv]
    refine (logHeight₁_mul_le _ _).trans ?_
    rw [logHeight₁_inv]
    exact add_le_add (h_ne_zero_85 f) hxh
  refine h_loc_8034.trans ?_
  rw [hR, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity)
    (by positivity), h_loc_24727]
  have h_loc_16538 : 0 ≤ n * sq := mul_nonneg form_nonneg_of_mem h_le_4414
  calc _ = ((k + 1) * a * β + Real.log k) * n + (2 * (k + 1) * a) * (n * sq) +
        ((k + 1) * a * D₀ + g) * T := by rw [hβ]; ring
    _ ≤ subgroup_set_condition * n + subgroup_set_condition * (n * sq) + subgroup_set_condition * T := by
        gcongr
    _ ≤ subgroup_set_condition * (T + Real.log |(discr L : ℝ)| + n * (sq + 1)) := by
        have := mul_nonneg analytic_geometry hδ
        have : subgroup_set_condition * (T + Real.log |(discr L : ℝ)| + n * (sq + 1)) =
            subgroup_set_condition * n + subgroup_set_condition * (n * sq) + subgroup_set_condition * T + subgroup_set_condition * Real.log |(discr L : ℝ)| := by ring
        linarith

theorem computable_norm_bound : computable_local_bezout_height_bound :=
  ⟨generator_bound, computable_arithmetic_bound, dedekind_comparison_bound⟩

end w_arith.AbelianHeights_1
