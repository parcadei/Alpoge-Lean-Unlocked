import P.PolynomialLogHeightBound_M33156

noncomputable section
namespace w_arith.FieldPointFunctor
open AbcStatement_1 NumberField Height MvPolynomial Module w_arith.V w_arith.V.CoprimeSumHypotheses w_arith.V.EffectiveForm_1 w_arith.V.EffectiveForm_1.GeometricAuxiliaryHypotheses
open w_arith.AllDegreesForm_1
open w_arith.AllDegreesForm_1.height_bound_with_error
private theorem sum_nat_abs_coeff_pderiv_le {ι : Type} (P : MvPolynomial ι ℤ) (i : ι) :
    ∑ a ∈ (pderiv i P).support, ((pderiv i P).coeff a).natAbs ≤
      P.totalDegree * ∑ a ∈ P.support, (P.coeff a).natAbs := by
  classical
  have hinj : Function.Injective fun a : ι →₀ ℕ => a + Finsupp.single i 1 :=
    add_left_injective _
  have hmem : ∀ a ∈ (pderiv i P).support, a + Finsupp.single i 1 ∈ P.support := by
    intro a ha
    rw [MvPolynomial.mem_support_iff] at ha ⊢
    intro h
    rw [coeff_pderiv, h, zero_mul] at ha
    exact ha rfl
  calc ∑ a ∈ (pderiv i P).support, ((pderiv i P).coeff a).natAbs
      ≤ ∑ a ∈ (pderiv i P).support,
          P.totalDegree * (P.coeff (a + Finsupp.single i 1)).natAbs := by
        refine Finset.sum_le_sum fun a ha => ?_
        have exists_weighted_homogeneous_monic_relation := le_totalDegree (hmem a ha)
        set b : ι →₀ ℕ := a + Finsupp.single i 1 with hb
        have hi : b i ≤ b.sum fun _ e => e := by
          by_cases h : i ∈ b.support
          · exact Finset.single_le_sum (f := fun j => b j) (fun _ _ => Nat.zero_le _) h
          · simp [Finsupp.notMem_support_iff.mp h]
        rw [coeff_pderiv, Int.natAbs_mul, mul_comm]
        gcongr
        have : ((a i : ℤ) + 1).natAbs = b i := by simp [hb]; omega
        rw [this]
        exact hi.trans exists_weighted_homogeneous_monic_relation
    _ = P.totalDegree * ∑ b ∈ (pderiv i P).support.image fun a => a + Finsupp.single i 1,
          (P.coeff b).natAbs := by
        rw [← Finset.mul_sum, Finset.sum_image fun a _ b _ h => hinj h]
    _ ≤ P.totalDegree * ∑ a ∈ P.support, (P.coeff a).natAbs := by
        gcongr
        intro b hb
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
        exact hmem a ha

private theorem bounded_pderiv_3 {ι : Type} {g N : ℕ} {P : MvPolynomial ι ℤ}
    (hP : P.IsHomogeneous N) (hb : Bounded_1 g P) (i : ι) : Bounded_1 (3 * g) (pderiv i P) := by
  have hg : g < 2 ^ g := Nat.lt_two_pow_self
  refine ⟨?_, ?_⟩
  · by_cases h0 : P = 0
    · simp [h0]
    · have := hP.totalDegree h0
      have := hP.pderiv (i := i) |>.totalDegree_le
      have := hb.1
      omega
  · calc _ ≤ P.totalDegree * ∑ a ∈ P.support, (P.coeff a).natAbs :=
          sum_nat_abs_coeff_pderiv_le P i
      _ ≤ 2 ^ g * 2 ^ g := Nat.mul_le_mul (hb.1.trans hg.le) hb.2
      _ ≤ 2 ^ (3 * g) := by
          rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)

private theorem effective_form_bound_mono {σ : Type} {e e' : ℕ} {H : MvPolynomial σ ℤ} (h : e ≤ e')
    (hH : Bounded_1 e H) : Bounded_1 e' H :=
  ⟨hH.1.trans h, hH.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private theorem sixteen_mul_tower_le_succ {k : ℕ} (hk : 1 ≤ k) :
    16 * tower_1 3 k ≤ tower_1 3 (k + 1) := by
  have ht : tower_1 3 k = 2 ^ 2 ^ 2 ^ k := rfl
  have ht' : tower_1 3 (k + 1) = 2 ^ (2 ^ 2 ^ k) ^ 2 := by
    change 2 ^ 2 ^ 2 ^ (k + 1) = _
    rw [pow_succ, pow_mul]
  set t := 2 ^ 2 ^ k with h_arg_10601
  have h4 : 4 ≤ t := by
    have : 2 ≤ 2 ^ k := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ t := Nat.pow_le_pow_right (by norm_num) this
  rw [ht, ht']
  calc 16 * 2 ^ t = 2 ^ (t + 4) := by rw [pow_add]; ring
    _ ≤ 2 ^ t ^ 2 := Nat.pow_le_pow_right (by norm_num) (by nlinarith)

private theorem tower_mono_1 {k l : ℕ} (h : k ≤ l) : tower_1 3 k ≤ tower_1 3 l := by
  change 2 ^ 2 ^ 2 ^ k ≤ 2 ^ 2 ^ 2 ^ l
  exact Nat.pow_le_pow_right (by norm_num)
    (Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) h))

private theorem pow_le_tower_of_le_pow {k y : ℕ} (h : y ≤ 2 ^ k) : 2 ^ y ≤ tower_1 3 k := by
  change 2 ^ y ≤ 2 ^ 2 ^ 2 ^ k
  exact Nat.pow_le_pow_right (by norm_num) (h.trans
    (Nat.pow_le_pow_right (by norm_num) Nat.lt_two_pow_self.le))

private theorem nested_power_le_monomial (u : ℕ) (hu : 1 ≤ u) :
    10 ^ 15 * ((4 * u ^ 2 + 1) ^ 3 + 1) ^ 5 + 1 ≤ 10 ^ 26 * u ^ 30 := by
  have h1 : 4 * u ^ 2 + 1 ≤ 5 * u ^ 2 := by nlinarith [Nat.one_le_pow 2 u hu]
  have abv_100 : 1 ≤ u ^ 6 := Nat.one_le_pow 6 u hu
  have h2 : (4 * u ^ 2 + 1) ^ 3 + 1 ≤ 126 * u ^ 6 := by
    have := Nat.pow_le_pow_left h1 3
    have e : (5 * u ^ 2) ^ 3 = 125 * u ^ 6 := by ring
    omega
  have h3 : ((4 * u ^ 2 + 1) ^ 3 + 1) ^ 5 ≤ 126 ^ 5 * u ^ 30 := by
    have := Nat.pow_le_pow_left h2 5
    have e : (126 * u ^ 6) ^ 5 = 126 ^ 5 * u ^ 30 := by ring
    omega
  have h_le_6153 : 1 ≤ u ^ 30 := Nat.one_le_pow 30 u hu
  nlinarith

private theorem cubic_le_nested_power (u : ℕ) (hu : 1 ≤ u) :
    270 * u ^ 3 + u + 63 ≤ 10 ^ 15 * ((4 * u ^ 2 + 1) ^ 3 + 1) ^ 5 := by
  have hk : u ≤ (4 * u ^ 2 + 1) ^ 3 + 1 := by
    have : u ≤ 4 * u ^ 2 + 1 := by nlinarith
    have : 4 * u ^ 2 + 1 ≤ (4 * u ^ 2 + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
    omega
  have h5 : u ^ 3 ≤ ((4 * u ^ 2 + 1) ^ 3 + 1) ^ 5 :=
    (Nat.pow_le_pow_left hk 3).trans (Nat.pow_le_pow_right (by omega) (by norm_num))
  have h3 : u ≤ u ^ 3 := Nat.le_self_pow (by norm_num) _
  have h1 : 1 ≤ u ^ 3 := Nat.one_le_pow 3 u hu
  nlinarith

private theorem iterate_power_growth_le_1 (h_loc_23921 : siegel_generator_iteration_bounds) {u k : ℕ} (hk : u + 63 ≤ k) :
    (power_growth_bound 0)^[9] u ≤ tower_1 3 k := by
  have h : (power_growth_bound 0)^[9] u ≤ (u + 2) ^ 11 ^ 18 := by
    simpa using (h_loc_23921 0).2.1 9 u
  refine h.trans ?_
  have hu2 : u + 2 ≤ 2 ^ (u + 1) := Nat.lt_two_pow_self
  have h_le_7964 : 11 ^ 18 ≤ 2 ^ 63 := by norm_num
  calc (u + 2) ^ 11 ^ 18 ≤ (2 ^ (u + 1)) ^ 11 ^ 18 := Nat.pow_le_pow_left hu2 _
    _ = 2 ^ ((u + 1) * 11 ^ 18) := by rw [← pow_mul]
    _ ≤ tower_1 3 k := by
        refine pow_le_tower_of_le_pow ?_
        calc (u + 1) * 11 ^ 18 ≤ 2 ^ u * 2 ^ 63 := Nat.mul_le_mul Nat.lt_two_pow_self h_le_7964
          _ = 2 ^ (u + 63) := by rw [pow_add]
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk

private theorem log_parameter_lower_bound (h_loc_23921 : siegel_generator_iteration_bounds) (g : ℕ) :
    2 * (tower_1 3 (10 ^ 15 * ((4 * (g + 1) ^ 2 + 1) ^ 3 + 1) ^ 5) + 1 + (power_growth_bound 0)^[9] (g + 1) + 1 +
      2 ^ (10 * (3 * g + 2) ^ 3)) ≤ tower_1 3 (10 ^ 26 * (g + 1) ^ 30) := by
  have hA1 := nested_power_le_monomial (g + 1) (by omega)
  have hAs := cubic_le_nested_power (g + 1) (by omega)
  have hC : 10 * (3 * g + 2) ^ 3 ≤ 270 * (g + 1) ^ 3 := by
    have := Nat.pow_le_pow_left (by omega : 3 * g + 2 ≤ 3 * (g + 1)) 3
    have e : (3 * (g + 1)) ^ 3 = 27 * (g + 1) ^ 3 := by ring
    omega
  generalize 10 ^ 15 * ((4 * (g + 1) ^ 2 + 1) ^ 3 + 1) ^ 5 = A at hA1 hAs ⊢
  generalize 10 ^ 26 * (g + 1) ^ 30 = B at hA1 ⊢
  generalize 10 * (3 * g + 2) ^ 3 = c at hC ⊢
  have h_loc_17460 : (power_growth_bound 0)^[9] (g + 1) ≤ tower_1 3 A := iterate_power_growth_le_1 h_loc_23921 (by omega)
  have hCE : 2 ^ c ≤ tower_1 3 A :=
    pow_le_tower_of_le_pow ((show c ≤ A by omega).trans Nat.lt_two_pow_self.le)
  have h_loc_9518 : 16 * tower_1 3 A ≤ tower_1 3 B :=
    (sixteen_mul_tower_le_succ (by omega)).trans (tower_mono_1 (by omega))
  have number_field_polynomial_4 : 1 ≤ tower_1 3 A := Nat.one_le_two_pow
  omega

private theorem recursive_bound_double_le (hS : number_field_extension_condition_5) (F : Type) [Field F] [NumberField F]
    {A C T : ℕ} (h : 2 * (A + C) ≤ T) : 2 * (recursive_complexity_bound A F + (C : ℝ)) ≤ recursive_complexity_bound T F := by
  obtain ⟨-, hs⟩ := hS F
  obtain ⟨-, hA, hmono⟩ := hs A
  obtain ⟨h1, hT, -⟩ := hs T
  have h_le_675 : number_field_bound A F ≤ number_field_bound T F := hmono T (by omega)
  rw [hA, hT]
  have hcast : 2 * ((A : ℝ) + C) ≤ T := by exact_mod_cast h
  have h_ne_zero_861 : (0 : ℝ) ≤ A := Nat.cast_nonneg _
  have analytic_geometry : (0 : ℝ) ≤ C := Nat.cast_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left h_le_675 h_ne_zero_861, mul_le_mul_of_nonneg_left h1 analytic_geometry,
    mul_le_mul_of_nonneg_right hcast (zero_le_one.trans h1)]

theorem number_field_polynomial_descent_holds : number_field_polynomial_descent := by
  intro hS h_loc_23921 h_loc_7789 hquot h_loc_14348 h_loc_17562 hframes g n N Φ hN hΦ hb eval2_smul_of_is_homogeneous F _ _ x hx h0
  classical
  have h_loc_3015 : Φ ≠ 0 := by
    rintro rfl
    have := congrFun (eval2_smul_of_is_homogeneous 1 fun i => by simp) none
    simp at this
  have h_loc_19305 : N ≤ g := (hΦ.totalDegree h_loc_3015).symm.le.trans hb.1
  have exists_square_parameter_configuration : SiegelGeneratorStep 0 (power_growth_bound 0) (power_growth_bound 0)^[9] := ⟨(h_loc_23921 0).1, fun _ => le_rfl⟩
  have hG : Monotone (power_growth_bound 0)^[9] := (h_loc_23921 0).1.1.iterate 9
  have hgb := h_loc_14348 hS _ _ hG (h_loc_7789 0 _ _ exists_square_parameter_configuration) (hquot hS _ hframes) g n N Φ (by omega)
    hΦ hb F x hx h0
  have hc := log_parameter_lower_bound h_loc_23921 g
  beta_reduce at hgb ⊢
  generalize tower_1 3 (10 ^ 15 * ((4 * (g + 1) ^ 2 + 1) ^ 3 + 1) ^ 5) = E at hgb hc
  generalize (power_growth_bound 0)^[9] (g + 1) = K at hgb hc
  generalize tower_1 3 (10 ^ 26 * (g + 1) ^ 30) = T at hc ⊢
  rcases hgb with ⟨H, k, h_ne_zero_173, h_loc_2998, h_loc_24104, h_loc_17913⟩ | hgb
  · refine Or.inl ⟨H, k, h_ne_zero_173, h_loc_2998, effective_form_bound_mono ?_ h_loc_24104, h_loc_17913⟩
    exact (Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_left _ two_pos) |>.trans hc
  right
  have hfh := h_loc_17562 (3 * g) (N - 1) (Option (Fin n)) (Option (Fin n)) (fun i => pderiv i Φ)
    (by simp; omega) (fun i => ⟨hΦ.pderiv, bounded_pderiv_3 hΦ hb i⟩) eval2_smul_of_is_homogeneous F x
  beta_reduce at hfh
  have hx0 := logHeight_nonneg x
  have hN1 : (n : ℝ) + 1 ≤ ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : n + 1 ≤ N - 1)
  have hlo_162 := mul_le_mul_of_nonneg_right hN1 hx0
  generalize 2 ^ (10 * (3 * g + 2) ^ 3) = C at hfh hc
  have h_le_2507 := recursive_bound_double_le hS F hc
  have hd : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have hdt := mul_le_mul_of_nonneg_left h_le_2507 hd
  nlinarith

end w_arith.FieldPointFunctor
