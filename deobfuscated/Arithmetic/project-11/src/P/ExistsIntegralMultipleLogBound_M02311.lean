import P.BivariateToIterated_M20549

noncomputable section
namespace ExplicitBounds_1.NumberFieldPlaces_1
open w_arith w_arith.PlaneModel_1
open NumberField Polynomial IntermediateField Module w_arith.D

variable {K : Type} [Field K] [NumberField K]

private lemma log_house_le_log_height (c : K) :
    Real.log (max 1 (house c)) ≤ Height.logHeight₁ c := by
  obtain ⟨φ, -, hφ⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun φ : K →+* ℂ ↦ ‖φ c‖₊)
  have h_loc_2879 : house c = InfinitePlace.mk φ c := by
    rw [house_eq_sup', hφ, InfinitePlace.apply, coe_nnnorm]
  set w := InfinitePlace.mk φ
  have hw : 0 ≤ w c := by rw [h_loc_2879.symm]; exact house_nonneg c
  rw [h_loc_2879, ← Real.posLog_eq_log_max_one hw, NumberField.logHeight₁_eq]
  have h₁ : Real.posLog (w c) ≤ w.mult * Real.posLog (w c) :=
    le_mul_of_one_le_left Real.posLog_nonneg InfinitePlace.one_le_mult
  have h₂ : (w.mult : ℝ) * Real.posLog (w c) ≤ ∑ v : InfinitePlace K, v.mult * Real.posLog (v c) :=
    Finset.single_le_sum (f := fun v : InfinitePlace K ↦ (v.mult : ℝ) * Real.posLog (v c))
      (fun v _ ↦ mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg) (Finset.mem_univ w)
  have h₃ : 0 ≤ ∑ᶠ v : FinitePlace K, Real.posLog (v c) := finsum_nonneg fun _ ↦ Real.posLog_nonneg
  linarith

private lemma log_height_eq_degree_mul_height (c : K) :
    Height.logHeight₁ c = finrank ℚ K * AbcStatement_1.ht c := by
  have hd : (0 : ℝ) < finrank ℚ K := Nat.cast_pos.mpr finrank_pos
  rw [AbcStatement_1.ht, mul_div_cancel₀ _ hd.ne']

private lemma card_support_le_of_homogeneous {R : Type*} [CommSemiring R] (G : MvPolynomial (Fin 2) R) {δ : ℕ}
    (hδ : G.totalDegree ≤ δ) : G.support.card ≤ (δ + 1) ^ 2 := by
  have hle : ∀ local_congruence_of_intertwining ∈ G.support, local_congruence_of_intertwining 0 ≤ δ ∧ local_congruence_of_intertwining 1 ≤ δ := by
    intro local_congruence_of_intertwining hmo
    have h := (MvPolynomial.le_totalDegree hmo).trans hδ
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two] at h
    omega
  calc G.support.card ≤ (Finset.range (δ + 1) ×ˢ Finset.range (δ + 1)).card := by
        refine Finset.card_le_card_of_injOn (fun local_congruence_of_intertwining ↦ (local_congruence_of_intertwining 0, local_congruence_of_intertwining 1)) ?_ ?_
        · intro local_congruence_of_intertwining hmo
          have := hle local_congruence_of_intertwining hmo
          simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range]
          omega
        · intro a _ b _ hab
          simp only [Prod.mk.injEq] at hab
          ext i
          fin_cases i
          exacts [hab.1, hab.2]
    _ = (δ + 1) ^ 2 := by simp [sq]

theorem exists_integral_multiple_log_bound (G : MvPolynomial (Fin 2) K) (δ : ℕ) (H : ℝ)
    (hδ : G.totalDegree ≤ δ)
    (hH : ∀ m, AbcStatement_1.ht (G.coeff m) ≤ H) :
    ∃ (m : ℕ) (G₀ : MvPolynomial (Fin 2) (𝓞 K)), 0 < m ∧ G₀.map (algebraMap (𝓞 K) K) = (m : K) • G ∧
      Real.log m ≤ finrank ℚ K * (δ + 1) ^ 2 * H ∧
      ∀ local_congruence_of_intertwining, Real.log (max 1 (house ((G₀.coeff local_congruence_of_intertwining : 𝓞 K) : K))) ≤
          2 * finrank ℚ K * (δ + 1) ^ 2 * (H + 1) := by
  choose n form_nonneg_of_mem hnle h_loc_15297 using fun c : K ↦ NumberField.exists_nat_le_mulHeight₁ c
  have hd : (0 : ℝ) ≤ finrank ℚ K := Nat.cast_nonneg _
  have h_ne_zero_173 : 0 ≤ H := (div_nonneg (Height.zero_le_logHeight₁ _) hd).trans (hH 0)
  have h_le_6254 : ∀ local_congruence_of_intertwining, Height.logHeight₁ (G.coeff local_congruence_of_intertwining) ≤ finrank ℚ K * H := fun local_congruence_of_intertwining ↦ by
    rw [log_height_eq_degree_mul_height]; exact mul_le_mul_of_nonneg_left (hH local_congruence_of_intertwining) hd
  have h_le_4945 : ∀ c : K, Real.log (n c) ≤ Height.logHeight₁ c := fun c ↦
    Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (form_nonneg_of_mem c))) (hnle c)
  set m := ∏ local_congruence_of_intertwining ∈ G.support, n (G.coeff local_congruence_of_intertwining) with hm
  have hm0 : 0 < m := Finset.prod_pos fun local_congruence_of_intertwining _ ↦ Nat.pos_of_ne_zero (form_nonneg_of_mem _)
  have hint : ∀ local_congruence_of_intertwining, IsIntegral ℤ ((m : K) * G.coeff local_congruence_of_intertwining) := by
    intro local_congruence_of_intertwining
    by_cases hmo : local_congruence_of_intertwining ∈ G.support
    · rw [hm, ← Finset.mul_prod_erase _ _ hmo, Nat.cast_mul, mul_comm ((n (G.coeff local_congruence_of_intertwining) : ℕ) : K),
          mul_assoc]
      exact (isIntegral_natCast _).mul (h_loc_15297 _)
    · rw [MvPolynomial.notMem_support_iff.mp hmo, mul_zero]; exact isIntegral_zero
  let a : (Fin 2 →₀ ℕ) → 𝓞 K := fun local_congruence_of_intertwining ↦ ⟨(m : K) * G.coeff local_congruence_of_intertwining, hint local_congruence_of_intertwining⟩
  have ha : ∀ local_congruence_of_intertwining, ((a local_congruence_of_intertwining : 𝓞 K) : K) = m * G.coeff local_congruence_of_intertwining := fun _ ↦ rfl
  clear_value a
  let G₀ : MvPolynomial (Fin 2) (𝓞 K) := ∑ local_congruence_of_intertwining ∈ G.support, MvPolynomial.monomial local_congruence_of_intertwining (a local_congruence_of_intertwining)
  have hG₀ : ∀ local_congruence_of_intertwining, ((G₀.coeff local_congruence_of_intertwining : 𝓞 K) : K) = m * G.coeff local_congruence_of_intertwining := by
    intro local_congruence_of_intertwining
    rw [MvPolynomial.coeff_sum]
    by_cases hmo : local_congruence_of_intertwining ∈ G.support
    · rw [Finset.sum_eq_single_of_mem local_congruence_of_intertwining hmo fun b _ hb ↦ by simp [MvPolynomial.coeff_monomial, hb]]
      simp [MvPolynomial.coeff_monomial, ha]
    · rw [Finset.sum_eq_zero fun b hb ↦ by
          simp [MvPolynomial.coeff_monomial, ne_of_mem_of_not_mem hb hmo],
        MvPolynomial.notMem_support_iff.mp hmo, mul_zero]
      rfl
  have h_le_3717 : Real.log m ≤ finrank ℚ K * (δ + 1) ^ 2 * H :=
    calc Real.log m = ∑ local_congruence_of_intertwining ∈ G.support, Real.log (n (G.coeff local_congruence_of_intertwining)) := by
          rw [hm, Nat.cast_prod, Real.log_prod]
          exact fun local_congruence_of_intertwining _ ↦ Nat.cast_ne_zero.mpr (form_nonneg_of_mem _)
      _ ≤ ∑ h_arg_14747 ∈ G.support, finrank ℚ K * H :=
          Finset.sum_le_sum fun local_congruence_of_intertwining _ ↦ (h_le_4945 _).trans (h_le_6254 local_congruence_of_intertwining)
      _ = G.support.card * (finrank ℚ K * H) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((δ + 1) ^ 2 : ℕ) * (finrank ℚ K * H) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_support_le_of_homogeneous G hδ)) (mul_nonneg hd h_ne_zero_173)
      _ = finrank ℚ K * (δ + 1) ^ 2 * H := by push_cast; ring
  refine ⟨m, G₀, hm0, ?_, h_le_3717, fun local_congruence_of_intertwining ↦ ?_⟩
  · ext local_congruence_of_intertwining
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_smul, smul_eq_mul]
    exact hG₀ local_congruence_of_intertwining
  · have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm0
    have hh := house_nonneg (G.coeff local_congruence_of_intertwining)
    have hmax : max 1 ((m : ℝ) * house (G.coeff local_congruence_of_intertwining)) ≤ m * max 1 (house (G.coeff local_congruence_of_intertwining)) :=
      max_le (by nlinarith [le_max_left 1 (house (G.coeff local_congruence_of_intertwining))])
        (mul_le_mul_of_nonneg_left (le_max_right _ _) (by linarith))
    have exh_100 : Real.log (max 1 ((m : ℝ) * house (G.coeff local_congruence_of_intertwining))) ≤
        Real.log m + Real.log (max 1 (house (G.coeff local_congruence_of_intertwining))) := by
      rw [← Real.log_mul (by linarith) (by positivity)]
      exact Real.log_le_log (by positivity) hmax
    have hc := (log_house_le_log_height (G.coeff local_congruence_of_intertwining)).trans (h_le_6254 local_congruence_of_intertwining)
    have hδ1 : (1 : ℝ) ≤ (δ + 1) ^ 2 := one_le_pow₀
        (by linarith [(Nat.cast_nonneg δ : (0 : ℝ) ≤ δ)])
    have h_le_6266 : finrank ℚ K * H ≤ finrank ℚ K * (δ + 1) ^ 2 * H := by
      nlinarith [mul_nonneg hd h_ne_zero_173]
    rw [hG₀, house_nat_mul]
    nlinarith [mul_nonneg (mul_nonneg hd (by positivity : (0 : ℝ) ≤ (δ + 1) ^ 2)) zero_le_one]

end ExplicitBounds_1.NumberFieldPlaces_1
