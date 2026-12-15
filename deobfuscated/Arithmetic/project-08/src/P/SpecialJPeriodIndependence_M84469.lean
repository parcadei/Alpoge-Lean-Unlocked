module
public import P.LaurentMultipleXTaylorRealization_M73945
public import P.TorsionPeriodNotMemLattice_M72742
public import P.WeierstrassPHomothety_M11029
public import P.SharpSzpiroConjectureHolds_M47446

@[expose] public section

namespace Corollaries_1

open PeriodPair

private lemma exists_matrix_of_norm_congruences (p : ℕ) (hp : p.Prime) (e : ℤ) (τ₀ : ℂ)
    (hτ : τ₀ ^ 2 + e * τ₀ + 1 = 0) (h_loc_20889 : τ₀.im ≠ 0) (β u v : ℤ)
    (hN : u ^ 2 - e * u * v + v ^ 2 = p) (h₁ : (p : ℤ) ∣ u - β * v)
    (h₂ : (p : ℤ) ∣ v + (u - e * v) * β) :
    ∃ a' b' c' d' : ℤ, a' * d' - b' * c' = 1 ∧
      mobius_transform a' b' c' d' ((τ₀ + β) / p) = τ₀ := by
  obtain ⟨d', hd⟩ := h₁
  obtain ⟨q, hq⟩ := h₂
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have h_lt_457 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have wed_100 : v ≠ 0 := by
    rintro rfl
    have hu : u ^ 2 = (p : ℤ) := by linear_combination hN
    have h2 : u.natAbs ^ 2 = p := by
      have := congrArg Int.natAbs hu
      simpa [Int.natAbs_pow] using this
    have hdvd : u.natAbs ∣ p := ⟨u.natAbs, by rw [← h2]; ring⟩
    have h_le_4976 := hp.two_le
    rcases hp.eq_one_or_self_of_dvd _ hdvd with h | h
    · rw [h] at h2
      omega
    · rw [h] at h2
      nlinarith
  refine ⟨u - e * v, -q, v, d', ?_, ?_⟩
  · apply mul_left_cancel₀ hp0
    linear_combination -(u - e * v) * hd - v * hq + hN
  · unfold mobius_transform
    generalize h_arg_1740 : (τ₀ + β) / (p : ℂ) = τ'
    have hτ' : (p : ℂ) * τ' = τ₀ + β := by
      rw [← h_arg_1740]
      field_simp
    have h_loc_9808 : (u : ℂ) - β * v = p * d' := by exact_mod_cast hd
    have h_loc_1915 : (v : ℂ) + (u - e * v) * β = p * q := by exact_mod_cast hq
    have hden : (v : ℂ) * τ' + d' ≠ 0 := by
      intro h0
      have h1 : (v : ℂ) * (τ₀ + β) + p * d' = 0 := by
        linear_combination (p : ℂ) * h0 - (v : ℂ) * hτ'
      have := congrArg Complex.im h1
      simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
        add_zero, Complex.add_re, zero_mul, Complex.natCast_re, mul_zero, Complex.natCast_im,
        Complex.zero_im, mul_eq_zero, Int.cast_eq_zero] at this
      rcases this with h | h
      · exact wed_100 (by exact_mod_cast h)
      · exact h_loc_20889 h
    push_cast
    rw [div_eq_iff hden]
    apply mul_left_cancel₀ h_lt_457
    linear_combination (u - e * v - τ₀ * v) * hτ' + h_loc_1915 + τ₀ * h_loc_9808 - v * hτ

private lemma lattice_fraction_coordinates_vanish_mod_prime (L : PeriodPair) {p : ℕ} (hp : p ≠ 0) (P Q : ℤ)
    (h : ((P : ℂ) * L.ω₁ + Q * L.ω₂) / p ∈ L.lattice) :
    (P : ZMod p) = 0 ∧ (Q : ZMod p) = 0 := by
  obtain ⟨m, n, hmn⟩ := mem_lattice.mp h
  have h_lt_457 : (p : ℂ) ≠ 0 := by exact_mod_cast hp
  rw [eq_div_iff h_lt_457] at hmn
  obtain ⟨h1, h2⟩ := LinearIndependent.pair_iff.mp L.indep ((p * m - P : ℤ) : ℝ)
    ((p * n - Q : ℤ) : ℝ) (by
      simp only [Complex.real_smul]
      push_cast
      linear_combination hmn)
  have h_loc_21736 : (p : ℤ) * m - P = 0 := by exact_mod_cast h1
  have h2' : (p : ℤ) * n - Q = 0 := by exact_mod_cast h2
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr ⟨m, by linarith⟩,
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr ⟨n, by linarith⟩⟩

private lemma quadratic_root_mul_period (e : ℤ) {τ₀ ω₁ ω₂ : ℂ} (hω : ω₁ = τ₀ * ω₂)
    (hτ : τ₀ ^ 2 + e * τ₀ + 1 = 0) (A B : ℤ) :
    τ₀ * (A * ω₁ + B * ω₂) = ((B - e * A : ℤ) : ℂ) * ω₁ + ((-A : ℤ) : ℂ) * ω₂ := by
  subst hω
  push_cast
  linear_combination (A * ω₂) * hτ

private lemma conjugate_root_mul_period (e : ℤ) {τ₀ ω₁ ω₂ : ℂ} (hω : ω₁ = τ₀ * ω₂)
    (hτ : τ₀ ^ 2 + e * τ₀ + 1 = 0) (A B : ℤ) :
    (-e - τ₀) * (A * ω₁ + B * ω₂) = ((-B : ℤ) : ℂ) * ω₁ + ((A - e * B : ℤ) : ℂ) * ω₂ := by
  subst hω
  push_cast
  linear_combination (-A * ω₂) * hτ

private lemma quadratic_root_eq_or_conj {e : ℤ} {τ₀ θ : ℂ} (hτ : τ₀ ^ 2 + e * τ₀ + 1 = 0)
    (hθ : θ ^ 2 + e * θ + 1 = 0) : θ = τ₀ ∨ θ = -e - τ₀ := by
  have : (θ - τ₀) * (θ - (-e - τ₀)) = 0 := by linear_combination hθ - hτ
  rcases mul_eq_zero.mp this with h | h
  · exact Or.inl (sub_eq_zero.mp h)
  · exact Or.inr (sub_eq_zero.mp h)

private lemma mul_mem_lattice (L : PeriodPair) (e : ℤ) {τ₀ ζ : ℂ} (hω : L.ω₁ = τ₀ * L.ω₂)
    (hτ : τ₀ ^ 2 + e * τ₀ + 1 = 0) (hζ : ζ = τ₀ ∨ ζ = -e - τ₀) {v : ℂ}
    (wed_100 : v ∈ L.lattice) : ζ * v ∈ L.lattice := by
  obtain ⟨m, n, rfl⟩ := mem_lattice.mp wed_100
  rcases hζ with rfl | rfl
  · rw [quadratic_root_mul_period e hω hτ]
    exact mem_lattice.mpr ⟨_, _, rfl⟩
  · rw [conjugate_root_mul_period e hω hτ]
    exact mem_lattice.mpr ⟨_, _, rfl⟩

private lemma conj_mem_root_pair {e : ℤ} {τ₀ θ : ℂ} (h_cont_15 : θ = τ₀ ∨ θ = -e - τ₀) :
    -e - θ = τ₀ ∨ -e - θ = -e - τ₀ := by
  rcases h_cont_15 with rfl | rfl
  · exact Or.inr rfl
  · exact Or.inl (by ring)

private lemma mem_lattice_iff_root_mul (L : PeriodPair) (e : ℤ) {τ₀ θ : ℂ} (hω : L.ω₁ = τ₀ * L.ω₂)
    (hτ : τ₀ ^ 2 + e * τ₀ + 1 = 0) (hθ : θ ^ 2 + e * θ + 1 = 0) (w : ℂ) :
    w ∈ L.lattice ↔ ∃ v ∈ L.lattice, w = θ * v := by
  have h_cont_15 := quadratic_root_eq_or_conj hτ hθ
  constructor
  · intro hw
    refine ⟨(-e - θ) * w, mul_mem_lattice L e hω hτ (conj_mem_root_pair h_cont_15) hw, ?_⟩
    linear_combination w * hθ
  · rintro ⟨v, wed_100, rfl⟩
    exact mul_mem_lattice L e hω hτ h_cont_15 wed_100

private lemma torsion_period_congruence (L : PeriodPair) {p : ℕ} (hp : p ≠ 0) (θ : ℂ) (A B A' B' X Y : ℤ)
    (hX : θ * (A * L.ω₁ + B * L.ω₂) = X * L.ω₁ + Y * L.ω₂)
    (h : (A' * L.ω₁ + B' * L.ω₂) / p - θ * ((A * L.ω₁ + B * L.ω₂) / p) ∈ L.lattice ∨
      (A' * L.ω₁ + B' * L.ω₂) / p + θ * ((A * L.ω₁ + B * L.ω₂) / p) ∈ L.lattice) :
    ∃ s : ZMod p, s ^ 2 = 1 ∧ (A' : ZMod p) = s * X ∧ (B' : ZMod p) = s * Y := by
  rw [← mul_div_assoc, hX] at h
  rcases h with h | h
  · have h' : (((A' - X : ℤ) : ℂ) * L.ω₁ + ((B' - Y : ℤ) : ℂ) * L.ω₂) / p ∈ L.lattice := by
      convert h using 1
      push_cast
      ring
    obtain ⟨h1, h2⟩ := lattice_fraction_coordinates_vanish_mod_prime L hp _ _ h'
    push_cast at h1 h2
    exact ⟨1, one_pow _, by linear_combination h1, by linear_combination h2⟩
  · have h' : (((A' + X : ℤ) : ℂ) * L.ω₁ + ((B' + Y : ℤ) : ℂ) * L.ω₂) / p ∈ L.lattice := by
      convert h using 1
      push_cast
      ring
    obtain ⟨h1, h2⟩ := lattice_fraction_coordinates_vanish_mod_prime L hp _ _ h'
    push_cast at h1 h2
    exact ⟨-1, by ring, by linear_combination h1, by linear_combination h2⟩

private lemma torsion_vector_smul_condition (L : PeriodPair) (p : ℕ) [Fact p.Prime] (e : ℤ) (τ₀ θ : ℂ)
    (hω : L.ω₁ = τ₀ * L.ω₂) (hτ : τ₀ ^ 2 + e * τ₀ + 1 = 0) (hθ : θ ^ 2 + e * θ + 1 = 0)
    (l : ℕ) (hl : (l : ZMod p) ≠ 0) {a₀ : Fin 2 → ZMod p} (ha₀ : a₀ ≠ 0)
    (h_le_214 : L.weierstrassP (torsion_period_value L p (l • a₀)) =
      L.weierstrassP (θ * torsion_period_value L p a₀)) :
    a₀ 0 ≠ 0 ∧ (a₀ 1 / a₀ 0) ^ 2 - e * (a₀ 1 / a₀ 0) + 1 = 0 := by
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have height_ratio_le : ∀ c : Fin 2 → ZMod p, torsion_period_value L p c =
      ((((c 0).val : ℤ) : ℂ) * L.ω₁ + (((c 1).val : ℤ) : ℂ) * L.ω₂) / p := by
    intro c
    simp [torsion_period_value]
  have hcast : ∀ u : ZMod p, (((u.val : ℤ)) : ZMod p) = u := by
    intro u
    simp only [Int.cast_natCast, ZMod.natCast_zmod_val]
  have eval2_smul_of_is_homogeneous : ∀ i, (l • a₀) i = (l : ZMod p) * a₀ i := by
    intro i
    simp [nsmul_eq_mul]
  have hnot : ∀ c : Fin 2 → ZMod p, c ≠ 0 → torsion_period_value L p c ∉ L.lattice := by
    intro c hc hmem
    rw [height_ratio_le] at hmem
    obtain ⟨h1, h2⟩ := lattice_fraction_coordinates_vanish_mod_prime L hp0 _ _ hmem
    rw [hcast] at h1 h2
    exact hc (funext fun i ↦ by fin_cases i <;> simp [h1, h2])
  have hla : l • a₀ ≠ 0 := by
    intro h
    apply ha₀
    funext i
    have := congrFun h i
    rw [eval2_smul_of_is_homogeneous] at this
    simpa [hl] using this
  have h_cont_15 := quadratic_root_eq_or_conj hτ hθ
  have h_loc_22105 : θ * torsion_period_value L p a₀ ∉ L.lattice := by
    intro hmem
    apply hnot a₀ ha₀
    have := mul_mem_lattice L e hω hτ (conj_mem_root_pair h_cont_15) hmem
    have hinv : (-(e : ℂ) - θ) * θ = 1 := by linear_combination -hθ
    rwa [← mul_assoc, hinv, one_mul] at this
  have hlo_133 := (sharp_szpiro_conjecture_holds_1 L).2 _ (hnot _ hla) _ h_loc_22105 h_le_214
  rw [height_ratio_le, height_ratio_le] at hlo_133
  have hQ : a₀ 0 ^ 2 - (e : ZMod p) * a₀ 0 * a₀ 1 + a₀ 1 ^ 2 = 0 := by
    rcases h_cont_15 with rfl | rfl
    · obtain ⟨s, hs, h1, h2⟩ := torsion_period_congruence L hp0 _ _ _ _ _ _ _ (quadratic_root_mul_period e hω hτ _ _) hlo_133
      simp only [Int.cast_natCast, ZMod.natCast_zmod_val, Int.cast_sub, Int.cast_mul,
        Int.cast_neg, eval2_smul_of_is_homogeneous] at h1 h2
      linear_combination (-s * a₀ 1) * h1 + (s * a₀ 0) * h2 -
        (a₀ 0 ^ 2 - (e : ZMod p) * a₀ 0 * a₀ 1 + a₀ 1 ^ 2) * hs
    · obtain ⟨s, hs, h1, h2⟩ := torsion_period_congruence L hp0 _ _ _ _ _ _ _ (conjugate_root_mul_period e hω hτ _ _) hlo_133
      simp only [Int.cast_natCast, ZMod.natCast_zmod_val, Int.cast_sub, Int.cast_mul,
        Int.cast_neg, eval2_smul_of_is_homogeneous] at h1 h2
      linear_combination (s * a₀ 1) * h1 - (s * a₀ 0) * h2 -
        (a₀ 0 ^ 2 - (e : ZMod p) * a₀ 0 * a₀ 1 + a₀ 1 ^ 2) * hs
  have hx : a₀ 0 ≠ 0 := by
    intro hx0
    have hy : a₀ 1 = 0 := by
      rw [hx0] at hQ
      simpa using hQ
    apply ha₀
    funext i
    fin_cases i <;> simp [hx0, hy]
  refine ⟨hx, ?_⟩
  generalize hb : a₀ 1 / a₀ 0 = β
  have hy : a₀ 1 = β * a₀ 0 := by rw [← hb, div_mul_cancel₀ _ hx]
  apply mul_left_cancel₀ (pow_ne_zero 2 hx)
  linear_combination hQ - (a₀ 1 + β * a₀ 0 - e * a₀ 0) * hy

private lemma prime_norm_root_congruence (p : ℕ) [hp : Fact p.Prime] (e : ℤ) (τ₀ θ : ℂ)
    (hτ : τ₀ ^ 2 + e * τ₀ + 1 = 0) (h_loc_20889 : τ₀.im ≠ 0) (hθ : θ ^ 2 + e * θ + 1 = 0) (a b : ℤ)
    (l : ℕ) (hN : a ^ 2 - e * a * b + b ^ 2 = p) (hl : (p : ℤ) ∣ (l : ℤ) ^ 2 + e * l + 1)
    (hab : (p : ℤ) ∣ a + b * l) (L : PeriodPair) (hω : L.ω₁ = τ₀ * L.ω₂)
    {a₀ : Fin 2 → ZMod p} (ha₀ : a₀ ≠ 0)
    (h_le_214 : L.weierstrassP (torsion_period_value L p (l • a₀)) =
      L.weierstrassP (θ * torsion_period_value L p a₀)) :
    ∃ a' b' c' d' : ℤ, a' * d' - b' * c' = 1 ∧
      mobius_transform a' b' c' d' (mobius_transform (elliptic_coefficient p (torsion_vector_index a₀))
        (modular_integer_coefficient p (torsion_vector_index a₀)) 0 (integer_coefficient p (torsion_vector_index a₀)) τ₀) = τ₀ := by
  have h_loc_12021 : (l : ZMod p) ^ 2 + e * l + 1 = 0 := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hl
    push_cast at this
    exact this
  have h_loc_12505 : (a : ZMod p) + b * l = 0 := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hab
    push_cast at this
    exact this
  have hlo_200 : (l : ZMod p) ≠ 0 := by
    intro h
    rw [h] at h_loc_12021
    simp at h_loc_12021
  obtain ⟨hx, hβ⟩ := torsion_vector_smul_condition L p e τ₀ θ hω hτ hθ l hlo_200 ha₀ h_le_214
  have hidx : torsion_vector_index a₀ = (a₀ 1 / a₀ 0).val := by simp [torsion_vector_index, hx]
  have hlt : torsion_vector_index a₀ < p := hidx ▸ ZMod.val_lt _
  have h_loc_2849 : mobius_transform (elliptic_coefficient p (torsion_vector_index a₀)) (modular_integer_coefficient p (torsion_vector_index a₀)) 0
      (integer_coefficient p (torsion_vector_index a₀)) τ₀ = (τ₀ + ((torsion_vector_index a₀ : ℤ) : ℂ)) / (p : ℂ) := by
    simp [mobius_transform, elliptic_coefficient, modular_integer_coefficient, integer_coefficient, hlt]
  rw [h_loc_2849]
  have h_loc_25183 : ((torsion_vector_index a₀ : ℕ) : ZMod p) = a₀ 1 / a₀ 0 := by
    rw [hidx]
    exact ZMod.natCast_zmod_val _
  generalize a₀ 1 / a₀ 0 = β at hβ h_loc_25183
  have hfac : (β + l) * (β - e - l) = 0 := by linear_combination hβ - h_loc_12021
  rcases mul_eq_zero.mp hfac with hc | hc
  · refine exists_matrix_of_norm_congruences p hp.out e τ₀ hτ h_loc_20889 _ a b hN ?_ ?_
    · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
      push_cast
      rw [h_loc_25183]
      linear_combination h_loc_12505 - b * hc
    · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
      push_cast
      rw [h_loc_25183]
      linear_combination b * hβ + β * (h_loc_12505 - b * hc)
  · refine exists_matrix_of_norm_congruences p hp.out e τ₀ hτ h_loc_20889 _ (a - e * b) (-b)
      (by linear_combination hN) ?_ ?_
    · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
      push_cast
      rw [h_loc_25183]
      linear_combination h_loc_12505 + b * hc
    · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
      push_cast
      rw [h_loc_25183]
      linear_combination β * h_loc_12505 - b * h_loc_12021 - b * l * hc

private lemma cubic_root_quadratic_identity (ρ : ℂ) (hρ : ρ = Complex.exp (2 * Real.pi * Complex.I / 3)) :
    ρ ^ 2 + (1 : ℤ) * ρ + 1 = 0 := by
  have h := (Complex.isPrimitiveRoot_exp 3 (by norm_num)).geom_sum_eq_zero (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_ofNat] at h
  rw [hρ]
  push_cast
  linear_combination h

private lemma quadratic_root_im_ne_zero {e : ℤ} (he : e = 0 ∨ e = 1) {τ₀ : ℂ}
    (hτ : τ₀ ^ 2 + e * τ₀ + 1 = 0) : τ₀.im ≠ 0 := by
  intro has_fderiv_at_im_of_has_deriv_at
  have twisted_real_part_cosine_bound := congrArg Complex.re hτ
  simp [pow_two, has_fderiv_at_im_of_has_deriv_at] at twisted_real_part_cosine_bound
  rcases he with rfl | rfl
  · simp at twisted_real_part_cosine_bound
    nlinarith [sq_nonneg τ₀.re]
  · simp at twisted_real_part_cosine_bound
    nlinarith [sq_nonneg (τ₀.re + 1 / 2)]

theorem special_j_period_independence (j₀ : ℤ) (hj : j₀ = 0 ∨ j₀ = 1728) (p : ℕ) [Fact p.Prime]
    (a b : ℤ) (l : ℕ) (θ : ℂ) (hab : weierstrass_parameter_condition p j₀ a b l θ) {μ₀ : ℂ}
    (L : PeriodPair) (hL₁ : L.ω₁ = 2 * Real.pi / μ₀ * complex_invariant_value j₀)
    (hL₂ : L.ω₂ = 2 * Real.pi / μ₀) {a₀ : Fin 2 → ZMod p} (ha₀ : a₀ ≠ 0)
    (h_le_214 : L.weierstrassP (torsion_period_value L p (l • a₀)) =
      weierstrass_coordinate_1 j₀ θ (L.weierstrassP (torsion_period_value L p a₀))) :
    ∃ a' b' c' d' : ℤ, a' * d' - b' * c' = 1 ∧
      mobius_transform a' b' c' d' (mobius_transform (elliptic_coefficient p (torsion_vector_index a₀))
        (modular_integer_coefficient p (torsion_vector_index a₀)) 0 (integer_coefficient p (torsion_vector_index a₀)) (complex_invariant_value j₀)) =
        complex_invariant_value j₀ := by
  have hω : L.ω₁ = complex_invariant_value j₀ * L.ω₂ := by
    rw [hL₁, hL₂]
    ring
  obtain ⟨h_mem_2233, h_loc_8588⟩ := hab
  rcases hj with rfl | rfl
  · rcases h_mem_2233 with ⟨h, -⟩ | ⟨-, hθ, hN, hl⟩
    · norm_num at h
    have hτ : complex_invariant_value 0 ^ 2 + (1 : ℤ) * complex_invariant_value 0 + 1 = 0 :=
      cubic_root_quadratic_identity _ (by simp [complex_invariant_value])
    have h_loc_10794 : θ ^ 2 + ((1 : ℤ) : ℂ) * θ + 1 = 0 := by
      push_cast
      linear_combination hθ
    have h_loc_7856 : θ ^ 3 = 1 := by linear_combination (θ - 1) * hθ
    have h_loc_21134 := weierstrass_p_mul_eq_smul L θ h_loc_7856
      (mem_lattice_iff_root_mul L 1 hω hτ h_loc_10794) (torsion_period_value L p a₀)
    refine prime_norm_root_congruence p 1 _ θ hτ (quadratic_root_im_ne_zero (Or.inr rfl) hτ) h_loc_10794 a b l
      (by linear_combination hN) (by simpa using hl) h_loc_8588 L hω ha₀ ?_
    rw [h_le_214, h_loc_21134]
    simp [weierstrass_coordinate_1]
  · rcases h_mem_2233 with ⟨-, hθ, hN, hl⟩ | ⟨h, -⟩
    swap
    · norm_num at h
    have hτ : complex_invariant_value 1728 ^ 2 + (0 : ℤ) * complex_invariant_value 1728 + 1 = 0 := by
      simp [complex_invariant_value]
    have h_loc_10794 : θ ^ 2 + ((0 : ℤ) : ℂ) * θ + 1 = 0 := by
      push_cast
      linear_combination hθ
    have h_loc_6551 : θ ^ 2 = -1 := by linear_combination hθ
    have h_loc_21134 := weierstrass_p_mul_eq_neg L θ h_loc_6551
      (mem_lattice_iff_root_mul L 0 hω hτ h_loc_10794) (torsion_period_value L p a₀)
    refine prime_norm_root_congruence p 0 _ θ hτ (quadratic_root_im_ne_zero (Or.inl rfl) hτ) h_loc_10794 a b l
      (by linear_combination hN) (by simpa using hl) h_loc_8588 L hω ha₀ ?_
    rw [h_le_214, h_loc_21134]
    simp [weierstrass_coordinate_1]

end Corollaries_1
