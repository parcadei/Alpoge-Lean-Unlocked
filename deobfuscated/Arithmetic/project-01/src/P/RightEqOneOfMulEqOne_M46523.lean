module
public import P.ValuationUnitPolynomialFactorization_M09499
public import P.ValuationSpecializationOfInjective_M10253
public import P.PowerSeriesValuation_M14907

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.Neron_1.dedekind_domain_ideal_bound.arithmetic_dedekind_extension_condition.ideal_class_bound_1
open NumberField IsDedekindDomain
open scoped Polynomial

theorem discrete_value_le_exp_neg_one {x : WithZero (Multiplicative ℤ)} (hx0 : x ≠ 0) (hx : x < 1) :
    x ≤ WithZero.exp (-1) := by
  rw [← WithZero.exp_log hx0] at hx ⊢
  rw [← WithZero.exp_zero, WithZero.exp_lt_exp] at hx
  rw [WithZero.exp_le_exp]
  omega

section Ring
variable {F K : Type} [Field F] [Field K] [Algebra F K] (O : ValuationSubring K)

theorem aeval_mem_of_integral_coeffs {q : F[X]} (hq : ∀ i, O.valuation (algebraMap F K (q.coeff i)) ≤ 1) {x : K}
    (hx : x ∈ O) : Polynomial.aeval x q ∈ O := by
  rw [Polynomial.aeval_eq_sum_range]
  refine sum_mem fun i _ => ?_
  rw [Algebra.smul_def]
  exact mul_mem ((O.valuation_le_one_iff _).1 (hq i)) (pow_mem hx i)

theorem mem_valuation_subring_of_generators {g : F[X]} (hg : g.Monic) (hc : ∀ i, O.valuation (algebraMap F K (g.coeff i)) ≤ 1)
    {θ : K} (hθ : Polynomial.aeval θ g = 0) : θ ∈ O := by
  have hlifts : g.map (algebraMap F K) ∈ Polynomial.lifts (algebraMap O K) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro k
    rw [Polynomial.coeff_map]
    exact ⟨⟨_, (O.valuation_le_one_iff _).1 (hc k)⟩, rfl⟩
  obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_degree_eq_and_monic hlifts (hg.map _)
  have hI : IsIntegral O θ := ⟨q, hqm, by
    rw [← Polynomial.eval_map, hq, Polynomial.eval_map, ← Polynomial.aeval_def, hθ]⟩
  obtain ⟨y, hy⟩ := (IsIntegrallyClosed.isIntegral_iff (R := O) (K := K)).1 hI
  rw [← hy]
  exact y.2

theorem valuation_mul_coeff_le_one {p q : F[X]} (hp : ∀ i, O.valuation (algebraMap F K (p.coeff i)) ≤ 1)
    (hq : ∀ i, O.valuation (algebraMap F K (q.coeff i)) ≤ 1) (i : ℕ) :
    O.valuation (algebraMap F K ((p * q).coeff i)) ≤ 1 := by
  rw [O.valuation_le_one_iff, Polynomial.coeff_mul, map_sum]
  exact sum_mem fun x _ => by
    rw [map_mul]
    exact mul_mem ((O.valuation_le_one_iff _).1 (hp _)) ((O.valuation_le_one_iff _).1 (hq _))

theorem derivative_coeff_valuation_le_one {p : F[X]} (hp : ∀ i, O.valuation (algebraMap F K (p.coeff i)) ≤ 1)
    (i : ℕ) : O.valuation (algebraMap F K ((Polynomial.derivative p).coeff i)) ≤ 1 := by
  rw [O.valuation_le_one_iff, Polynomial.coeff_derivative, map_mul]
  exact mul_mem ((O.valuation_le_one_iff _).1 (hp _)) (by simpa using natCast_mem O (i + 1))

end Ring

theorem right_eq_one_of_mul_eq_one {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {a b : Γ} (ha : a ≤ 1)
    (hb : b ≤ 1) (h : a * b = 1) : b = 1 :=
  le_antisymm hb (h ▸ mul_le_of_le_one_left' ha)

theorem directional_valuation_bound_of_top (hG : aeval_valuation_eq_max_coeff_valuation) (hS : valuation_unit_polynomial_factorization) (hR : exists_polynomial_small_value_unit_derivative) :
    ideal_class_bound_1 := by
  intro L K _ _ _ _ n u θ w f A B D O hadj h_monic_17 scaled_root_bound h_loc_9115 hf hB h_le_3096 h_arg_1365 h_loc_18737 h_mem_1949 hrank
  set F := IntermediateField.adjoin L (Set.range u) with hF
  let mat_105 : Fin n → F := fun i => ⟨u i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩
  let ψ : MvPolynomial (Fin n) L →ₐ[L] F := MvPolynomial.aeval mat_105
  have hψ : ∀ P, algebraMap F K (ψ P) = MvPolynomial.aeval u P := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C a => simp [ψ]
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p i hp => simp only [map_mul, hp, ψ, MvPolynomial.aeval_X]; rfl
  have hcmp : ∀ a b : L, O.valuation (algebraMap L K a) ≤ O.valuation (algebraMap L K b) ↔
      w.valuation L a ≤ w.valuation L b := by
    intro a b
    rcases eq_or_ne b 0 with rfl | hb
    · simp
    have h1 : 0 < O.valuation (algebraMap L K b) := by
      rw [zero_lt_iff, Valuation.ne_zero_iff]; exact (map_ne_zero _).2 hb
    have h2 : 0 < w.valuation L b := by rw [zero_lt_iff, Valuation.ne_zero_iff]; exact hb
    rw [← div_le_one₀ h1, ← div_le_one₀ h2, ← map_div₀, ← map_div₀, ← map_div₀,
      O.valuation_le_one_iff, h_mem_1949]
  have hlt : ∀ c : L, O.valuation (algebraMap L K c) < 1 ↔ w.valuation L c < 1 := by
    intro c
    have h := hcmp 1 c
    simp only [map_one] at h
    exact lt_iff_lt_of_le_iff_le h
  have h_loc_10308 := hG L K n u w O h_loc_18737 h_mem_1949 fun q tan_101 hq x hx hxi => (hrank q tan_101 hq).2 x hx hxi
  have h_loc_17555 : ∀ y : F, ∃ c : L, O.valuation (algebraMap F K y) = O.valuation (algebraMap L K c) := by
    intro y
    obtain ⟨r, hr, s, hs, hy⟩ := IntermediateField.mem_adjoin_iff_div.1 y.2
    rw [Algebra.adjoin_range_eq_range_aeval] at hr hs
    obtain ⟨P, rfl⟩ := hr
    obtain ⟨Q, rfl⟩ := hs
    have hy' : algebraMap F K y = MvPolynomial.aeval u P / MvPolynomial.aeval u Q := hy
    rw [hy']
    rcases eq_or_ne P 0 with rfl | hP
    · exact ⟨0, by simp⟩
    rcases eq_or_ne Q 0 with rfl | hQ
    · exact ⟨0, by simp⟩
    obtain ⟨d, -, -, wed_100⟩ := h_loc_10308 P hP
    obtain ⟨d', -, -, hv'⟩ := h_loc_10308 Q hQ
    exact ⟨P.coeff d / Q.coeff d', by rw [map_div₀, map_div₀, map_div₀, wed_100, hv']⟩
  obtain ⟨π, hπ⟩ := w.valuation_exists_uniformizer L
  have uniformizer_ne_zero_1 : π ≠ 0 := by
    rintro rfl
    exact WithZero.exp_ne_zero (hπ.symm.trans (map_zero _))
  have h_loc_19231 : w.valuation L π < 1 := by
    rw [hπ, ← WithZero.exp_zero, WithZero.exp_lt_exp]; norm_num
  set rat_func_end : F := algebraMap L F π with h_mem_690
  have h_loc_10517 : algebraMap F K rat_func_end = algebraMap L K π := (IsScalarTower.algebraMap_apply L F K π).symm
  have h_ne_zero_355 : rat_func_end ≠ 0 := (map_ne_zero _).2 uniformizer_ne_zero_1
  have h_ne_zero_271 : O.valuation (algebraMap F K rat_func_end) < 1 := by rw [h_loc_10517]; exact (hlt π).2 h_loc_19231
  have h_loc_18649 : O.valuation (algebraMap F K rat_func_end) ≠ 0 := by
    rw [Valuation.ne_zero_iff]; exact (map_ne_zero _).2 h_ne_zero_355
  have h_loc_6169 : ∀ y : F, O.valuation (algebraMap F K y) < 1 →
      O.valuation (algebraMap F K y) ≤ O.valuation (algebraMap F K rat_func_end) := by
    intro y hy
    obtain ⟨c, hc⟩ := h_loc_17555 y
    rw [hc] at hy ⊢
    rw [h_loc_10517, hcmp]
    have hw := (hlt c).1 hy
    rcases eq_or_ne c 0 with rfl | hc0
    · simp
    rw [hπ]
    exact discrete_value_le_exp_neg_one ((Valuation.ne_zero_iff _).2 hc0) hw
  have hrk : ∀ x : K, x ≠ 0 → ∃ m : ℕ, O.valuation (algebraMap F K rat_func_end) ^ m ≤ O.valuation x := by
    intro x hx
    obtain ⟨k, hk⟩ := (hrank π uniformizer_ne_zero_1 h_loc_19231).1 x⁻¹
    refine ⟨k, ?_⟩
    have h := (O.valuation_le_one_iff _).2 hk
    have hx0 : 0 < O.valuation x := by rw [zero_lt_iff, Valuation.ne_zero_iff]; exact hx
    simp only [map_mul, map_pow, map_inv₀] at h
    rw [← div_eq_mul_inv, div_le_one₀ hx0] at h
    rw [h_loc_10517]
    exact h
  set g : F[X] := f.map (ψ : MvPolynomial (Fin n) L →+* F) with hg
  have mem_bot_of_is_algebraic : ∀ i, O.valuation (algebraMap F K (g.coeff i)) ≤ 1 := by
    intro i
    rw [hg, Polynomial.coeff_map]
    show O.valuation (algebraMap F K (ψ (f.coeff i))) ≤ 1
    rw [hψ, O.valuation_le_one_iff]
    exact (h_loc_18737 (f.coeff i)).2 (hf i)
  have hgm : g.Monic := h_monic_17.map _
  have hcomp : (algebraMap F K).comp (ψ : MvPolynomial (Fin n) L →+* F) =
      (MvPolynomial.aeval u).toRingHom := RingHom.ext hψ
  have h_loc_178 : Polynomial.aeval θ g = 0 := by
    rw [Polynomial.aeval_def, hg, Polynomial.eval₂_map, hcomp]
    exact scaled_root_bound
  have h_mem_1882 : θ ∈ O := mem_valuation_subring_of_generators O hgm mem_bot_of_is_algebraic h_loc_178
  have hD0 : D ≠ 0 := by
    obtain ⟨d, hd⟩ := h_arg_1365
    rintro rfl
    simp at hd
  have h_loc_14607 : O.valuation (MvPolynomial.aeval u D) = 1 := by
    obtain ⟨d, -, hmax, wed_100⟩ := h_loc_10308 D hD0
    obtain ⟨d₀, hd₀⟩ := h_arg_1365
    have h_loc_18223 : w.valuation L (D.coeff d) = 1 := le_antisymm (h_le_3096 d) (hd₀ ▸ hmax d₀)
    rw [wed_100]
    refine le_antisymm ?_ ?_
    · have h := (hcmp (D.coeff d) 1).2 (by rw [h_loc_18223, map_one])
      simpa using h
    · have h := (hcmp 1 (D.coeff d)).2 (by rw [h_loc_18223, map_one])
      simpa using h
  set B' : F[X] := B.map (ψ : MvPolynomial (Fin n) L →+* F) with hB'
  have h_le_3040 : ∀ i, O.valuation (algebraMap F K (B'.coeff i)) ≤ 1 := by
    intro i
    rw [hB', Polynomial.coeff_map]
    show O.valuation (algebraMap F K (ψ (B.coeff i))) ≤ 1
    rw [hψ, O.valuation_le_one_iff]
    exact (h_loc_18737 (B.coeff i)).2 (hB i)
  have exi_115 : Polynomial.aeval θ B' * Polynomial.aeval θ (Polynomial.derivative g) = MvPolynomial.aeval u D := by
    have h := congrArg (fun p => Polynomial.aeval θ (p.map (ψ : MvPolynomial (Fin n) L →+* F))) h_loc_9115
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, ← Polynomial.derivative_map,
      map_add, map_mul, Polynomial.aeval_C] at h
    rw [← hg, ← hB', h_loc_178, mul_zero, zero_add] at h
    rw [h]
    exact hψ D
  have hunit : O.valuation (Polynomial.aeval θ (Polynomial.derivative g)) = 1 := by
    refine right_eq_one_of_mul_eq_one ((O.valuation_le_one_iff _).2 (aeval_mem_of_integral_coeffs O h_le_3040 h_mem_1882))
      ((O.valuation_le_one_iff _).2 (aeval_mem_of_integral_coeffs O (derivative_coeff_valuation_le_one O mem_bot_of_is_algebraic) h_mem_1882)) ?_
    rw [← map_mul, exi_115, h_loc_14607]
  have hgen : ∀ x : K, ∃ h : F[X], x = Polynomial.aeval θ h := by
    have h_loc_9351 : IsIntegral F θ := ⟨g, hgm, by rw [← Polynomial.aeval_def]; exact h_loc_178⟩
    have htop : IntermediateField.adjoin F {θ} = ⊤ := by
      rw [← IntermediateField.restrictScalars_eq_top_iff (K := L), hF,
        IntermediateField.adjoin_adjoin_left]
      exact hadj
    intro x
    have hx : x ∈ (IntermediateField.adjoin F {θ}).toSubalgebra := by rw [htop]; trivial
    rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic h_loc_9351.isAlgebraic,
      Algebra.adjoin_singleton_eq_range_aeval] at hx
    obtain ⟨h, hh⟩ := hx
    exact ⟨h, hh.symm⟩
  have exists_square_parameter_configuration := hS F K O rat_func_end θ g h_ne_zero_355 h_loc_6169 hgm mem_bot_of_is_algebraic h_loc_178 hunit
  have h_loc_14555 : ∀ N : ℕ, ∀ h : F[X], (∀ i, O.valuation (algebraMap F K (h.coeff i)) ≤ 1) →
      Polynomial.aeval θ h ≠ 0 → O.valuation (algebraMap F K rat_func_end) ^ N ≤ O.valuation (Polynomial.aeval θ h) →
      ∃ k : ℕ, O.valuation (Polynomial.aeval θ h) = O.valuation (algebraMap F K rat_func_end) ^ k := by
    intro N
    induction N with
    | zero =>
      intro h hI _ hle
      refine ⟨0, ?_⟩
      rw [pow_zero] at hle ⊢
      exact le_antisymm ((O.valuation_le_one_iff _).2 (aeval_mem_of_integral_coeffs O hI h_mem_1882)) hle
    | succ N ih =>
      intro h hI eva_108 hle
      by_cases h1 : O.valuation (Polynomial.aeval θ h) = 1
      · exact ⟨0, by rw [h1, pow_zero]⟩
      have h_lt_299 : O.valuation (Polynomial.aeval θ h) < 1 :=
        lt_of_le_of_ne ((O.valuation_le_one_iff _).2 (aeval_mem_of_integral_coeffs O hI h_mem_1882)) h1
      obtain ⟨t, r, -, hr, htv, h_loc_5482⟩ := exists_square_parameter_configuration h hI h_lt_299
      have h_loc_306 : O.valuation (Polynomial.aeval θ h) = O.valuation (algebraMap F K rat_func_end) * O.valuation (Polynomial.aeval θ r) := by
        have h' := congrArg O.valuation h_loc_5482
        rw [map_mul, map_mul, htv, one_mul] at h'
        exact h'
      have hr0 : Polynomial.aeval θ r ≠ 0 := by
        intro h0
        rw [h0, map_zero, mul_zero] at h_loc_306
        exact eva_108 ((Valuation.zero_iff _).1 h_loc_306)
      have hle' : O.valuation (algebraMap F K rat_func_end) ^ N ≤ O.valuation (Polynomial.aeval θ r) := by
        rw [h_loc_306, pow_succ, mul_comm] at hle
        exact (mul_le_mul_iff_right₀ (zero_lt_iff.2 h_loc_18649)).1 hle
      obtain ⟨k, hk⟩ := ih r hr hr0 hle'
      exact ⟨k + 1, by rw [h_loc_306, hk, pow_succ, mul_comm]⟩
  have hpres : ∀ m : ℕ, ∀ x ∈ O, ∀ h : F[X], (∀ i, O.valuation (algebraMap F K (h.coeff i)) ≤ 1) →
      algebraMap F K (rat_func_end ^ m) * x = Polynomial.aeval θ h →
      ∃ h' t : F[X], (∀ i, O.valuation (algebraMap F K (h'.coeff i)) ≤ 1) ∧
        (∀ i, O.valuation (algebraMap F K (t.coeff i)) ≤ 1) ∧
        O.valuation (Polynomial.aeval θ t) = 1 ∧ x * Polynomial.aeval θ t = Polynomial.aeval θ h' := by
    intro m
    induction m with
    | zero =>
      intro x _ h hI h_loc_5482
      refine ⟨h, 1, hI, fun i => ?_, by simp, by rw [← h_loc_5482]; simp⟩
      rw [Polynomial.coeff_one]
      split_ifs <;> simp
    | succ m ih =>
      intro x hx h hI h_loc_5482
      have ten_101 : O.valuation (algebraMap F K (rat_func_end ^ (m + 1))) < 1 := by
        rw [map_pow, map_pow]
        exact pow_lt_one₀ zero_le' h_ne_zero_271 (Nat.succ_ne_zero m)
      have h_lt_299 : O.valuation (Polynomial.aeval θ h) < 1 := by
        rw [← h_loc_5482, map_mul]
        exact (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 hx)).trans_lt ten_101
      obtain ⟨t₁, r, ht₁, hr, h_arg_12337, h_loc_10694⟩ := exists_square_parameter_configuration h hI h_lt_299
      have h_loc_12275 : algebraMap F K rat_func_end ≠ 0 := (map_ne_zero _).2 h_ne_zero_355
      have h_loc_284 : algebraMap F K (rat_func_end ^ m) * (x * Polynomial.aeval θ t₁) = Polynomial.aeval θ r := by
        apply mul_left_cancel₀ h_loc_12275
        rw [← h_loc_10694, ← h_loc_5482, pow_succ, map_mul]
        ring
      have hx' : x * Polynomial.aeval θ t₁ ∈ O := mul_mem hx (aeval_mem_of_integral_coeffs O ht₁ h_mem_1882)
      obtain ⟨h', t, hh', ht, htv, h_arg_7027⟩ := ih _ hx' r hr h_loc_284
      refine ⟨h', t₁ * t, hh', valuation_mul_coeff_le_one O ht₁ ht, ?_, ?_⟩
      · rw [map_mul, map_mul, h_arg_12337, htv, one_mul]
      · rw [map_mul, ← mul_assoc, h_arg_7027]
  have hden : ∀ y : F, ∃ k : ℕ, O.valuation (algebraMap F K (rat_func_end ^ k * y)) ≤ 1 := by
    intro y
    rcases eq_or_ne y 0 with rfl | hy
    · exact ⟨0, by simp⟩
    have hlo_123 : algebraMap F K y ≠ 0 := (map_ne_zero _).2 hy
    obtain ⟨k, hk⟩ := hrk (algebraMap F K y)⁻¹ (inv_ne_zero hlo_123)
    refine ⟨k, ?_⟩
    have hy0 : O.valuation (algebraMap F K y) ≠ 0 := by rw [Valuation.ne_zero_iff]; exact hlo_123
    rw [map_inv₀] at hk
    rw [map_mul, map_mul, map_pow, map_pow]
    calc O.valuation (algebraMap F K rat_func_end) ^ k * O.valuation (algebraMap F K y)
        ≤ (O.valuation (algebraMap F K y))⁻¹ * O.valuation (algebraMap F K y) :=
          mul_le_mul_of_nonneg_right hk zero_le'
      _ = 1 := inv_mul_cancel₀ hy0
  choose kf hkf using hden
  have h_exists_133 : ∀ x ∈ O, ∃ h t : F[X], (∀ i, O.valuation (algebraMap F K (h.coeff i)) ≤ 1) ∧
      (∀ i, O.valuation (algebraMap F K (t.coeff i)) ≤ 1) ∧
      O.valuation (Polynomial.aeval θ t) = 1 ∧ x * Polynomial.aeval θ t = Polynomial.aeval θ h := by
    intro x hx
    obtain ⟨h₀, hh₀⟩ := hgen x
    set m := h₀.support.sup fun i => kf (h₀.coeff i)
    have hI₀ : ∀ i, O.valuation (algebraMap F K ((Polynomial.C (rat_func_end ^ m) * h₀).coeff i)) ≤ 1 := by
      intro i
      rw [Polynomial.coeff_C_mul]
      by_cases hi : i ∈ h₀.support
      · have hle : kf (h₀.coeff i) ≤ m := Finset.le_sup (f := fun i => kf (h₀.coeff i)) hi
        rw [← Nat.sub_add_cancel hle, pow_add, mul_assoc, map_mul, map_mul]
        refine mul_le_one' ?_ (hkf _)
        rw [map_pow, map_pow]
        exact pow_le_one' h_ne_zero_271.le _
      · rw [Polynomial.notMem_support_iff.1 hi, mul_zero, map_zero, map_zero]
        exact zero_le'
    exact hpres m x hx _ hI₀ (by rw [map_mul, Polynomial.aeval_C, ← hh₀])
  refine ⟨fun x => ?_, fun x hx => ?_⟩
  · rcases eq_or_ne x 0 with rfl | hx0
    · exact ⟨0, by simp⟩
    have key : ∀ y ∈ O, y ≠ 0 → ∃ k : ℕ, O.valuation y = O.valuation (algebraMap F K rat_func_end) ^ k := by
      intro y hy hy0
      obtain ⟨h, t, hI, -, htv, h_loc_5482⟩ := h_exists_133 y hy
      have wed_100 : O.valuation y = O.valuation (Polynomial.aeval θ h) := by rw [← h_loc_5482, map_mul, htv, mul_one]
      have log_height_linear_family : Polynomial.aeval θ h ≠ 0 := by
        rw [← h_loc_5482]
        refine mul_ne_zero hy0 fun h0 => ?_
        rw [h0, map_zero] at htv
        exact zero_ne_one htv
      obtain ⟨N, hN⟩ := hrk _ log_height_linear_family
      obtain ⟨k, hk⟩ := h_loc_14555 N h hI log_height_linear_family hN
      exact ⟨k, wed_100.trans hk⟩
    by_cases h_loc_13692 : x ∈ O
    · obtain ⟨k, hk⟩ := key x h_loc_13692 hx0
      exact ⟨π ^ k, by rw [hk, map_pow, map_pow, h_loc_10517]⟩
    · have hxi : x⁻¹ ∈ O := (O.mem_or_inv_mem x).resolve_left h_loc_13692
      obtain ⟨k, hk⟩ := key x⁻¹ hxi (inv_ne_zero hx0)
      refine ⟨(π ^ k)⁻¹, ?_⟩
      rw [map_inv₀] at hk
      rw [map_inv₀, map_inv₀, map_pow, map_pow, ← h_loc_10517, ← hk, inv_inv]
  · obtain ⟨q, hq, tangent_size_one_of_height_axioms, rat_norm_inv_two_le_one⟩ := hR F K O θ g hgm mem_bot_of_is_algebraic h_loc_178 hunit h_exists_133 x hx
    refine ⟨q.map (algebraMap F K), fun i => ⟨?_, ?_⟩, ?_, ?_⟩
    · rw [Polynomial.coeff_map, ← O.valuation_le_one_iff]
      exact hq i
    · rw [Polynomial.coeff_map]
      exact (q.coeff i).2
    · rw [Polynomial.eval_map, ← Polynomial.aeval_def]
      exact tangent_size_one_of_height_axioms
    · rw [Polynomial.derivative_map, Polynomial.eval_map, ← Polynomial.aeval_def]
      exact rat_norm_inv_two_le_one

end w_arith.AbelianHeights_1.Neron_1.dedekind_domain_ideal_bound.arithmetic_dedekind_extension_condition.ideal_class_bound_1

namespace w_arith.AbelianHeights_1.Neron_1.dedekind_domain_ideal_bound.arithmetic_dedekind_extension_condition

public theorem ideal_class_estimate : ideal_class_bound_1 :=
  ideal_class_bound_1.directional_valuation_bound_of_top ideal_class_bound_1.power_series_valuation ideal_class_bound_1.dedekind_field_condition_holds_6
    ideal_class_bound_1.integral_valuation_polynomial_condition

end w_arith.AbelianHeights_1.Neron_1.dedekind_domain_ideal_bound.arithmetic_dedekind_extension_condition
