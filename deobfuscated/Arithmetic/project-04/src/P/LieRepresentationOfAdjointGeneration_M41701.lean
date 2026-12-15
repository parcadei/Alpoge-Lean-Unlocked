module
public import P.ModularTorsionCoordinate_M25666
public import P.MemOfMulVecCover_M63006
public import P.UpperHalfPlaneValueNeZero_M00703

@[expose] public section

namespace Corollaries_1

open UpperHalfPlane Matrix Real
open scoped MatrixGroups

section Reduction

variable {p : ℕ} [Fact p.Prime]

private lemma reduce_mul (g h : SL(2, ℤ)) :
    (g * h).1.map ((↑) : ℤ → ZMod p) = g.1.map ((↑) : ℤ → ZMod p) * h.1.map ((↑) : ℤ → ZMod p) := by
  exact Matrix.map_mul (L := g.1) (M := h.1) (f := Int.castRingHom (ZMod p))

private lemma map_sl_identity : (1 : SL(2, ℤ)).1.map ((↑) : ℤ → ZMod p) = 1 := by simp

private lemma map_inv_mul_map_zmod (g : SL(2, ℤ)) :
    (g⁻¹).1.map ((↑) : ℤ → ZMod p) * g.1.map ((↑) : ℤ → ZMod p) = 1 := by
  rw [← reduce_mul, inv_mul_cancel, map_sl_identity]

private lemma reduction_mul_inverse_eq_one (g : SL(2, ℤ)) :
    g.1.map ((↑) : ℤ → ZMod p) * (g⁻¹).1.map ((↑) : ℤ → ZMod p) = 1 := by
  rw [← reduce_mul, mul_inv_cancel, map_sl_identity]

private lemma modular_mul_vec_injective (g : SL(2, ℤ)) {x y : Fin 2 → ZMod p}
    (h : g.1.map ((↑) : ℤ → ZMod p) *ᵥ x = g.1.map ((↑) : ℤ → ZMod p) *ᵥ y) : x = y := by
  have := congrArg ((g⁻¹).1.map ((↑) : ℤ → ZMod p) *ᵥ ·) h
  simpa only [mulVec_mulVec, map_inv_mul_map_zmod, one_mulVec] using this

private lemma mul_vec_ne_zero_mod_prime (g : SL(2, ℤ)) {v : Fin 2 → ZMod p} (wed_100 : v ≠ 0) :
    g.1.map ((↑) : ℤ → ZMod p) *ᵥ v ≠ 0 :=
  fun h0 => wed_100 (modular_mul_vec_injective g (h0.trans (mulVec_zero _).symm))

private lemma conjugate_mod_mul_vec (h₀ T : SL(2, ℤ)) (w : Fin 2 → ZMod p) :
    (h₀ * T * h₀⁻¹).1.map ((↑) : ℤ → ZMod p) *ᵥ w =
      h₀.1.map ((↑) : ℤ → ZMod p) *ᵥ
        (T.1.map ((↑) : ℤ → ZMod p) *ᵥ ((h₀⁻¹).1.map ((↑) : ℤ → ZMod p) *ᵥ w)) := by
  simp only [reduce_mul, mulVec_mulVec, Matrix.mul_assoc]

private lemma conjugate_transvection_moves_vector (h₀ T : SL(2, ℤ))
    (hT : ∀ u : Fin 2 → ZMod p, u ≠ 0 →
      T.1.map ((↑) : ℤ → ZMod p) *ᵥ u ≠ u ∧ T.1.map ((↑) : ℤ → ZMod p) *ᵥ u ≠ -u)
    {w : Fin 2 → ZMod p} (hw : w ≠ 0) :
    (h₀ * T * h₀⁻¹).1.map ((↑) : ℤ → ZMod p) *ᵥ w ≠ w ∧
      (h₀ * T * h₀⁻¹).1.map ((↑) : ℤ → ZMod p) *ᵥ w ≠ -w := by
  have hu := mul_vec_ne_zero_mod_prime h₀⁻¹ hw
  have hw' : w = h₀.1.map ((↑) : ℤ → ZMod p) *ᵥ ((h₀⁻¹).1.map ((↑) : ℤ → ZMod p) *ᵥ w) := by
    rw [mulVec_mulVec, reduction_mul_inverse_eq_one, one_mulVec]
  rw [conjugate_mod_mul_vec]
  refine ⟨fun h => (hT _ hu).1 (modular_mul_vec_injective h₀ (h.trans hw')), fun h => (hT _ hu).2 ?_⟩
  exact modular_mul_vec_injective h₀ (h.trans (by rw [mulVec_neg, ← hw']))

private lemma cast_ne_zero_of_pos_lt_prime {n : ℕ} (form_nonneg_of_mem : 0 < n) (hnp : n < p) : (n : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact fun h => absurd (Nat.le_of_dvd form_nonneg_of_mem h) (by omega)

end Reduction

section Algebra

private lemma quadratic_eq_zero_of_cube_eq {a b : ℂ} (hab : a ≠ b) (h : b ^ 3 = a ^ 3) :
    a ^ 2 + a * b + b ^ 2 = 0 := by
  have : (a - b) * (a ^ 2 + a * b + b ^ 2) = 0 := by linear_combination -h
  exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hab)

private lemma eq_of_cube_eq_1 {a b c y : ℂ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hb : b ^ 3 = a ^ 3) (hc : c ^ 3 = a ^ 3) (hy : y ^ 3 = a ^ 3) : y = a ∨ y = b ∨ y = c := by
  by_contra eva_108
  push Not at eva_108
  have h1 := quadratic_eq_zero_of_cube_eq hab hb
  have h2 := quadratic_eq_zero_of_cube_eq hac hc
  have h3 := quadratic_eq_zero_of_cube_eq (Ne.symm eva_108.1) hy
  have e1 : (b - c) * (a + b + c) = 0 := by linear_combination h1 - h2
  have e2 : (b - y) * (a + b + y) = 0 := by linear_combination h1 - h3
  have s1 := (mul_eq_zero.1 e1).resolve_left (sub_ne_zero.2 hbc)
  have s2 := (mul_eq_zero.1 e2).resolve_left (sub_ne_zero.2 (Ne.symm eva_108.2.1))
  exact eva_108.2.2 (by linear_combination s2 - s1)

private lemma eq_or_eq_of_sq_eq {a b y : ℂ} (hab : a ≠ b) (hb : b ^ 2 = a ^ 2) (hy : y ^ 2 = a ^ 2) :
    y = a ∨ y = b := by
  have s1 := (mul_eq_zero.1 (show (a - b) * (a + b) = 0 by linear_combination -hb)).resolve_left
    (sub_ne_zero.2 hab)
  rcases mul_eq_zero.1 (show (y - a) * (y + a) = 0 by linear_combination hy) with h | h
  · exact Or.inl (by linear_combination h)
  · exact Or.inr (by linear_combination h - s1)

private lemma cancel_mul_div {c d x y : ℂ} (hc : c ≠ 0) (hd : d ≠ 0) (h : c * x / d = c * y / d) :
    x = y :=
  mul_left_cancel₀ hc ((div_left_inj' hd).1 h)

end Algebra

section Elliptic

private noncomputable def lie_representation_of_adjoint_generation : ℍ :=
  mk ((-1 + ((√3 : ℝ) : ℂ) * Complex.I) / 2) (by
    have : ((-1 + ((√3 : ℝ) : ℂ) * Complex.I) / 2).im = √3 / 2 := by simp
    rw [this]; positivity)

private lemma cubic_root_sq : (lie_representation_of_adjoint_generation : ℂ) ^ 2 = -1 - lie_representation_of_adjoint_generation := by
  have hs : ((√3 : ℝ) : ℂ) ^ 2 = 3 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  change ((-1 + ((√3 : ℝ) : ℂ) * Complex.I) / 2) ^ 2 = -1 - (-1 + ((√3 : ℝ) : ℂ) * Complex.I) / 2
  linear_combination (((√3 : ℝ) : ℂ) ^ 2 / 4) * Complex.I_sq - (1 / 4) * hs

private lemma upper_half_plane_ne_real {z : ℂ} (hz : z.im = 0) : (lie_representation_of_adjoint_generation : ℂ) ≠ z := by
  intro h
  have := lie_representation_of_adjoint_generation.im_pos
  rw [← UpperHalfPlane.coe_im, h, hz] at this
  exact lt_irrefl _ this

private def modular_element : SL(2, ℤ) := ⟨!![0, -1; 1, 1], by norm_num [Matrix.det_fin_two_of]⟩

private lemma modular_element_fixes_elliptic_point : modular_element • lie_representation_of_adjoint_generation = lie_representation_of_adjoint_generation := by
  apply UpperHalfPlane.ext
  rw [coe_specialLinearGroup_apply]
  have eva_108 : (lie_representation_of_adjoint_generation : ℂ) + 1 ≠ 0 := by
    intro h
    exact upper_half_plane_ne_real (z := -1) (by simp) (by linear_combination h)
  simp [modular_element]
  field_simp
  linear_combination -cubic_root_sq

private lemma mul_mem_lattice {L : PeriodPair} {α : ℂ} (h₁ : α * L.ω₁ ∈ L.lattice)
    (h₂ : α * L.ω₂ ∈ L.lattice) {l : ℂ} (hl : l ∈ L.lattice) : α * l ∈ L.lattice := by
  obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.1 hl
  have : α * (m * L.ω₁ + n * L.ω₂) = m • (α * L.ω₁) + n • (α * L.ω₂) := by
    simp only [zsmul_eq_mul]; ring
  rw [this]
  exact add_mem (Submodule.smul_mem _ _ h₁) (Submodule.smul_mem _ _ h₂)

private lemma eisenstein_vanish_of_lattice_symmetry {L : PeriodPair} {α β : ℂ} (n : ℕ) (hαβ : α * β = 1)
    (hα : ∀ l ∈ L.lattice, α * l ∈ L.lattice) (hβ : ∀ l ∈ L.lattice, β * l ∈ L.lattice)
    (hn : α ^ n ≠ 1) : L.G n = 0 := by
  let e : L.lattice ≃ L.lattice :=
    { toFun := fun l => ⟨α * l, hα l l.2⟩
      invFun := fun l => ⟨β * l, hβ l l.2⟩
      left_inv := fun l => Subtype.ext (by
        change β * (α * l) = l; rw [← mul_assoc, mul_comm β, hαβ, one_mul])
      right_inv := fun l => Subtype.ext (by
        change α * (β * l) = l; rw [← mul_assoc, hαβ, one_mul]) }
  have hG : L.G n = (α ^ n)⁻¹ * L.G n := by
    unfold PeriodPair.G
    rw [← tsum_mul_left]
    conv_lhs => rw [← e.tsum_eq]
    refine tsum_congr fun l => ?_
    change ((α * l) ^ n)⁻¹ = _
    rw [mul_pow, mul_inv]
  have h1 : 1 - (α ^ n)⁻¹ ≠ 0 := sub_ne_zero.2 fun h => hn (inv_eq_one.1 h.symm)
  exact (mul_eq_zero.1 (show (1 - (α ^ n)⁻¹) * L.G n = 0 by linear_combination hG)).resolve_left h1

private lemma upper_half_plane_function_zero_at_elliptic : upper_half_plane_function lie_representation_of_adjoint_generation = 0 := by
  have m1 : (1 : ℂ) ∈ (period_pair_of_tau lie_representation_of_adjoint_generation).lattice := (period_pair_of_tau lie_representation_of_adjoint_generation).ω₁_mem_lattice
  have dot_product_singleton_words : (lie_representation_of_adjoint_generation : ℂ) ∈ (period_pair_of_tau lie_representation_of_adjoint_generation).lattice := (period_pair_of_tau lie_representation_of_adjoint_generation).ω₂_mem_lattice
  have hlo_128 : (lie_representation_of_adjoint_generation : ℂ) ^ 3 = 1 := by linear_combination ((lie_representation_of_adjoint_generation : ℂ) - 1) * cubic_root_sq
  have a1 : (lie_representation_of_adjoint_generation : ℂ) * (period_pair_of_tau lie_representation_of_adjoint_generation).ω₁ ∈ (period_pair_of_tau lie_representation_of_adjoint_generation).lattice := by
    change (lie_representation_of_adjoint_generation : ℂ) * 1 ∈ _; rw [mul_one]; exact dot_product_singleton_words
  have a2 : (lie_representation_of_adjoint_generation : ℂ) * (period_pair_of_tau lie_representation_of_adjoint_generation).ω₂ ∈ (period_pair_of_tau lie_representation_of_adjoint_generation).lattice := by
    change (lie_representation_of_adjoint_generation : ℂ) * lie_representation_of_adjoint_generation ∈ _; rw [← sq, cubic_root_sq]; exact sub_mem (neg_mem m1) dot_product_singleton_words
  have evr_100 : (-1 - lie_representation_of_adjoint_generation : ℂ) * (period_pair_of_tau lie_representation_of_adjoint_generation).ω₁ ∈ (period_pair_of_tau lie_representation_of_adjoint_generation).lattice := by
    change (-1 - lie_representation_of_adjoint_generation : ℂ) * 1 ∈ _; rw [mul_one]; exact sub_mem (neg_mem m1) dot_product_singleton_words
  have blm_100 : (-1 - lie_representation_of_adjoint_generation : ℂ) * (period_pair_of_tau lie_representation_of_adjoint_generation).ω₂ ∈ (period_pair_of_tau lie_representation_of_adjoint_generation).lattice := by
    change (-1 - lie_representation_of_adjoint_generation : ℂ) * lie_representation_of_adjoint_generation ∈ _
    rw [show (-1 - lie_representation_of_adjoint_generation : ℂ) * lie_representation_of_adjoint_generation = 1 by linear_combination -cubic_root_sq]; exact m1
  have h4 : (lie_representation_of_adjoint_generation : ℂ) ^ 4 ≠ 1 := by
    rw [show (lie_representation_of_adjoint_generation : ℂ) ^ 4 = lie_representation_of_adjoint_generation by linear_combination (lie_representation_of_adjoint_generation : ℂ) * hlo_128]
    exact upper_half_plane_ne_real (by simp)
  have hG := eisenstein_vanish_of_lattice_symmetry 4 (by linear_combination -cubic_root_sq)
    (fun l hl => mul_mem_lattice a1 a2 hl) (fun l hl => mul_mem_lattice evr_100 blm_100 hl) h4
  simp [upper_half_plane_function, PeriodPair.g₂, hG]

private lemma vanishes_at_i : upper_half_plane_function_1 I = 0 := by
  have m1 : (1 : ℂ) ∈ (period_pair_of_tau I).lattice := (period_pair_of_tau I).ω₁_mem_lattice
  have dot_product_singleton_words : Complex.I ∈ (period_pair_of_tau I).lattice := (period_pair_of_tau I).ω₂_mem_lattice
  have a1 : Complex.I * (period_pair_of_tau I).ω₁ ∈ (period_pair_of_tau I).lattice := by
    change Complex.I * 1 ∈ _; rw [mul_one]; exact dot_product_singleton_words
  have a2 : Complex.I * (period_pair_of_tau I).ω₂ ∈ (period_pair_of_tau I).lattice := by
    change Complex.I * Complex.I ∈ _; rw [Complex.I_mul_I]; exact neg_mem m1
  have evr_100 : -Complex.I * (period_pair_of_tau I).ω₁ ∈ (period_pair_of_tau I).lattice := by
    change -Complex.I * 1 ∈ _; rw [mul_one]; exact neg_mem dot_product_singleton_words
  have blm_100 : -Complex.I * (period_pair_of_tau I).ω₂ ∈ (period_pair_of_tau I).lattice := by
    change -Complex.I * Complex.I ∈ _; rw [neg_mul, Complex.I_mul_I, neg_neg]; exact m1
  have abv_100 : Complex.I ^ 6 ≠ 1 := by
    rw [show Complex.I ^ 6 = -1 by rw [show 6 = 2 * 3 by rfl, pow_mul, Complex.I_sq]; norm_num]
    norm_num
  have hG := eisenstein_vanish_of_lattice_symmetry 6 (by rw [mul_neg, Complex.I_mul_I, neg_neg])
    (fun l hl => mul_mem_lattice a1 a2 hl) (fun l hl => mul_mem_lattice evr_100 blm_100 hl) abv_100
  simp [upper_half_plane_function_1, PeriodPair.g₃, hG]

private lemma modular_value_zero_of_eisenstein_zero {τ : ℍ} (h4 : upper_half_plane_function τ = 0) : modular_value_1 τ = 0 := by
  simp [modular_value_1, h4]

private lemma modular_value_1728_of_eisenstein_zero {τ : ℍ} (hΔ : upper_half_plane_value τ ≠ 0) (abv_100 : upper_half_plane_function_1 τ = 0) :
    modular_value_1 τ = 1728 := by
  have hD : upper_half_plane_value τ = upper_half_plane_function τ ^ 3 / 1728 := by simp [upper_half_plane_value, abv_100]
  have h4 : upper_half_plane_function τ ^ 3 ≠ 0 := fun h => hΔ (by rw [hD, h, zero_div])
  have h_loc_2751 : upper_half_plane_function τ ≠ 0 := fun h => h4 (by rw [h]; ring)
  rw [modular_value_1, hD]
  field_simp

private lemma modular_inversion_fixes_i : ModularGroup.S • I = I := by
  rw [modular_S_smul]
  apply UpperHalfPlane.ext
  simp [Complex.inv_I]

end Elliptic

section Fixed

variable {p : ℕ} [Fact p.Prime]

private lemma modular_element_mul_vec (u : Fin 2 → ZMod p) :
    modular_element.1.map ((↑) : ℤ → ZMod p) *ᵥ u = ![-u 1, u 0 + u 1] := by
  ext i; fin_cases i <;> simp [modular_element, mulVec, dotProduct, Fin.sum_univ_two]

private lemma modular_inversion_mul_vec (u : Fin 2 → ZMod p) :
    ModularGroup.S.1.map ((↑) : ℤ → ZMod p) *ᵥ u = ![-u 1, u 0] := by
  ext i; fin_cases i <;> simp [ModularGroup.S, mulVec, dotProduct, Fin.sum_univ_two]

private lemma fin_pair_eq_zero {u : Fin 2 → ZMod p} (h0 : u 0 = 0) (h1 : u 1 = 0) : u = 0 := by
  ext i; fin_cases i <;> simp [h0, h1]

private lemma modular_element_moves_vector (hp : 5 ≤ p) (u : Fin 2 → ZMod p) (hu : u ≠ 0) :
    modular_element.1.map ((↑) : ℤ → ZMod p) *ᵥ u ≠ u ∧ modular_element.1.map ((↑) : ℤ → ZMod p) *ᵥ u ≠ -u := by
  have h3 : (3 : ZMod p) ≠ 0 := by
    exact_mod_cast cast_ne_zero_of_pos_lt_prime (n := 3) (by norm_num) (by omega)
  rw [modular_element_mul_vec]
  refine ⟨fun h => hu ?_, fun h => hu ?_⟩
  · have h0 : -u 1 = u 0 := congrFun h 0
    have h1 : u 0 + u 1 = u 1 := congrFun h 1
    have hu0 : u 0 = 0 := by linear_combination h1
    exact fin_pair_eq_zero hu0 (by linear_combination -h0 - hu0)
  · have h0 : -u 1 = -u 0 := congrFun h 0
    have h1 : u 0 + u 1 = -u 1 := congrFun h 1
    have hu0 : u 0 = 0 :=
      (mul_eq_zero.1 (show 3 * u 0 = 0 by linear_combination 2 * h0 + h1)).resolve_left h3
    exact fin_pair_eq_zero hu0 (by linear_combination -h0 + hu0)

private lemma modular_square_moves_up_to_sign (hp : 5 ≤ p) (u : Fin 2 → ZMod p) (hu : u ≠ 0) :
    (modular_element * modular_element).1.map ((↑) : ℤ → ZMod p) *ᵥ u ≠ u ∧
      (modular_element * modular_element).1.map ((↑) : ℤ → ZMod p) *ᵥ u ≠ -u := by
  have h3 : (3 : ZMod p) ≠ 0 := by
    exact_mod_cast cast_ne_zero_of_pos_lt_prime (n := 3) (by norm_num) (by omega)
  rw [reduce_mul, ← mulVec_mulVec, modular_element_mul_vec, modular_element_mul_vec]
  refine ⟨fun h => hu ?_, fun h => hu ?_⟩
  · have h0 : -(u 0 + u 1) = u 0 := congrFun h 0
    have h1 : -u 1 + (u 0 + u 1) = u 1 := congrFun h 1
    have hu0 : u 0 = 0 :=
      (mul_eq_zero.1 (show 3 * u 0 = 0 by linear_combination -h0 + h1)).resolve_left h3
    exact fin_pair_eq_zero hu0 (by linear_combination -h1 + hu0)
  · have h0 : -(u 0 + u 1) = -u 0 := congrFun h 0
    have h1 : -u 1 + (u 0 + u 1) = -u 1 := congrFun h 1
    have hu1 : u 1 = 0 := by linear_combination -h0
    exact fin_pair_eq_zero (by linear_combination h1 - hu1) hu1

private lemma inversion_moves_up_to_sign (hp : 5 ≤ p) (u : Fin 2 → ZMod p) (hu : u ≠ 0) :
    ModularGroup.S.1.map ((↑) : ℤ → ZMod p) *ᵥ u ≠ u ∧
      ModularGroup.S.1.map ((↑) : ℤ → ZMod p) *ᵥ u ≠ -u := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    exact_mod_cast cast_ne_zero_of_pos_lt_prime (n := 2) (by norm_num) (by omega)
  rw [modular_inversion_mul_vec]
  refine ⟨fun h => hu ?_, fun h => hu ?_⟩
  · have h0 : -u 1 = u 0 := congrFun h 0
    have h1 : u 0 = u 1 := congrFun h 1
    have hu1 : u 1 = 0 :=
      (mul_eq_zero.1 (show 2 * u 1 = 0 by linear_combination -h0 - h1)).resolve_left h2
    exact fin_pair_eq_zero (by linear_combination h1 + hu1) hu1
  · have h0 : -u 1 = -u 0 := congrFun h 0
    have h1 : u 0 = -u 1 := congrFun h 1
    have hu0 : u 0 = 0 :=
      (mul_eq_zero.1 (show 2 * u 0 = 0 by linear_combination h0 + h1)).resolve_left h2
    exact fin_pair_eq_zero hu0 (by linear_combination h1 - hu0)

private lemma conjugate_fixes_smul {h₀ T : SL(2, ℤ)} {σ τ : ℍ} (hh : h₀ • σ = τ) (hT : T • σ = σ) :
    (h₀ * T * h₀⁻¹) • τ = τ := by
  rw [mul_smul, mul_smul, inv_smul_eq_iff.2 hh.symm, hT, hh]

private lemma exists_symplectic_transport_1 (hp : 1000 ≤ p) (τ : ℍ) (g : SL(2, ℤ))
    (RationalSymplecticTransport : Finset SL(2, ℤ)) (hcard : RationalSymplecticTransport.card ≤ 3) (hfix : ∀ R ∈ RationalSymplecticTransport, R • τ = τ)
    (wed_100 : ∀ v : Fin 2 → ZMod p, v ≠ 0 → ∃ R ∈ RationalSymplecticTransport,
      g.1.map ((↑) : ℤ → ZMod p) *ᵥ v = R.1.map ((↑) : ℤ → ZMod p) *ᵥ v ∨
        g.1.map ((↑) : ℤ → ZMod p) *ᵥ v = -(R.1.map ((↑) : ℤ → ZMod p) *ᵥ v)) :
    ∃ γ : SL(2, ℤ), γ.1.map ((↑) : ℤ → ZMod p) = 1 ∧ γ • τ = g⁻¹ • τ := by
  classical
  set S := RationalSymplecticTransport.image fun R : SL(2, ℤ) => R.1.map ((↑) : ℤ → ZMod p) with hS
  have hSc : S.card ≤ 3 := Finset.card_image_le.trans hcard
  have hc : 2 * S.card * p + ({0} : Finset (Fin 2 → ZMod p)).card < p ^ 2 := by
    rw [Finset.card_singleton]
    have := Nat.mul_le_mul_right p hSc
    nlinarith
  obtain ⟨M, hM, h_le_8841⟩ := mem_of_mul_vec_cover _ S _ hc fun v height_cons_one_le_sum => by
    obtain ⟨R, hR, h⟩ := wed_100 v (by simpa using height_cons_one_le_sum)
    exact ⟨_, Finset.mem_image_of_mem _ hR, h⟩
  obtain ⟨R, hR, rfl⟩ := Finset.mem_image.1 hM
  have eval2_smul_of_is_homogeneous : (g⁻¹ * R) • τ = g⁻¹ • τ := by rw [mul_smul, hfix R hR]
  have hinv := map_inv_mul_map_zmod (p := p) g
  rcases h_le_8841 with hg | hg
  · exact ⟨g⁻¹ * R, by rw [reduce_mul, ← hg, hinv], eval2_smul_of_is_homogeneous⟩
  · refine ⟨-(g⁻¹ * R), ?_, by rw [ModularGroup.SL_neg_smul, eval2_smul_of_is_homogeneous]⟩
    have : (-(g⁻¹ * R)).1.map ((↑) : ℤ → ZMod p) = -((g⁻¹ * R).1.map ((↑) : ℤ → ZMod p)) := by
      ext i j; simp
    rw [this, reduce_mul, show R.1.map _ = -(g.1.map _) by rw [hg, neg_neg], mul_neg, neg_neg, hinv]

end Fixed

private lemma torsion_eq_up_to_sign {p : ℕ} [Fact p.Prime] (h_loc_3615 : torsion_separation_and_pair_fourier_expansions)
    {a b : Fin 2 → ZMod p} (ha : a ≠ 0) (hb : b ≠ 0) {τ : ℍ} (h : modular_torsion_value p a τ = modular_torsion_value p b τ) :
    a = b ∨ a = -b := by
  by_contra eva_108
  push Not at eva_108
  exact (h_loc_3615 p a b ha hb eva_108.1 eva_108.2).1 τ h

private lemma torsion_value_ne_of_ne_sign {p : ℕ} [Fact p.Prime] (h_loc_3615 : torsion_separation_and_pair_fourier_expansions) {a b : Fin 2 → ZMod p}
    (ha : a ≠ 0) (hb : b ≠ 0) (h : b ≠ a ∧ b ≠ -a) (τ : ℍ) : modular_torsion_value p a τ ≠ modular_torsion_value p b τ :=
  (h_loc_3615 p a b ha hb (Ne.symm h.1) fun e => h.2 (by rw [e, neg_neg])).1 τ

private lemma torsion_coordinate_stabilizer {p : ℕ} [Fact p.Prime] (h_loc_19450 : modular_torsion_coordinate_invariance) (k : Fin 3)
    {R : SL(2, ℤ)} {τ : ℍ} (hR : R • τ = τ) (v : Fin 2 → ZMod p) :
    modular_torsion_coordinate k p (R.1.map ((↑) : ℤ → ZMod p) *ᵥ v) τ = modular_torsion_coordinate k p v τ := by
  have := h_loc_19450 k p R v τ
  rwa [hR] at this

theorem torsion_coordinate_stabilizer_1 (h_loc_19450 : modular_torsion_coordinate_invariance) (h_loc_3615 : torsion_separation_and_pair_fourier_expansions) (blo_104 : modular_discriminant_surj_and_orbit_fibers)
    (h_loc_1625 : modular_value_eq_discriminant) (hF : sharp_szpiro_conjecture_3) {p : ℕ} [Fact p.Prime] (hp : 1000 ≤ p) (τ : ℍ)
    (g : SL(2, ℤ))
    (h : ∀ k v, v ≠ 0 →
      modular_torsion_coordinate k p ((g.1.map ((↑) : ℤ → ZMod p)).mulVec v) τ = modular_torsion_coordinate k p v τ) :
    ∃ γ : SL(2, ℤ), γ.1.map ((↑) : ℤ → ZMod p) = 1 ∧ γ • τ = g⁻¹ • τ := by
  classical
  have hΔ := upper_half_plane_value_ne_zero hF τ
  have five_le_prime_1 : 5 ≤ p := by omega
  by_cases h4 : upper_half_plane_function τ = 0
  ·
    have abv_100 : upper_half_plane_function_1 τ ≠ 0 := fun abv_100 => hΔ (by simp [upper_half_plane_value, h4, abv_100])
    obtain ⟨h₀, hh₀⟩ := (blo_104.2 lie_representation_of_adjoint_generation τ).1 (by
      rw [← h_loc_1625, ← h_loc_1625, modular_value_zero_of_eisenstein_zero h4, modular_value_zero_of_eisenstein_zero upper_half_plane_function_zero_at_elliptic])
    obtain ⟨R, h_loc_18331⟩ : ∃ R, R = h₀ * modular_element * h₀⁻¹ := ⟨_, rfl⟩
    obtain ⟨R', h_arg_9986⟩ : ∃ R', R' = h₀ * (modular_element * modular_element) * h₀⁻¹ := ⟨_, rfl⟩
    have hR : R • τ = τ := h_loc_18331 ▸ conjugate_fixes_smul hh₀ modular_element_fixes_elliptic_point
    have hR' : R' • τ = τ :=
      h_arg_9986 ▸ conjugate_fixes_smul hh₀ (by rw [mul_smul, modular_element_fixes_elliptic_point, modular_element_fixes_elliptic_point])
    have h_loc_4634 : R'.1.map ((↑) : ℤ → ZMod p) =
        R.1.map ((↑) : ℤ → ZMod p) * R.1.map ((↑) : ℤ → ZMod p) := by
      rw [← reduce_mul, h_loc_18331, h_arg_9986]; congr 1; group
    refine exists_symplectic_transport_1 hp τ g {1, R, R'} Finset.card_le_three ?_ ?_
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro S (rfl | rfl | rfl)
      exacts [one_smul _ _, hR, hR']
    intro v wed_100
    have hA := conjugate_transvection_moves_vector h₀ modular_element (modular_element_moves_vector five_le_prime_1) wed_100
    have hB := conjugate_transvection_moves_vector h₀ (modular_element * modular_element) (modular_square_moves_up_to_sign five_le_prime_1) wed_100
    rw [← h_loc_18331] at hA
    rw [← h_arg_9986] at hB
    have hAv : R.1.map ((↑) : ℤ → ZMod p) *ᵥ v ≠ 0 := mul_vec_ne_zero_mod_prime R wed_100
    have h_loc_12674 : R'.1.map ((↑) : ℤ → ZMod p) *ᵥ v ≠ 0 := mul_vec_ne_zero_mod_prime R' wed_100
    have hAB := conjugate_transvection_moves_vector h₀ modular_element (modular_element_moves_vector five_le_prime_1) hAv
    rw [← h_loc_18331, mulVec_mulVec, ← h_loc_4634] at hAB
    have mem_of_coordinate_extension : ∀ w : Fin 2 → ZMod p, ∀ T : SL(2, ℤ), T • τ = τ →
        modular_torsion_value p (T.1.map ((↑) : ℤ → ZMod p) *ᵥ w) τ ^ 3 = modular_torsion_value p w τ ^ 3 := fun w T hT =>
      cancel_mul_div abv_100 hΔ (torsion_coordinate_stabilizer h_loc_19450 2 hT w)
    have hx := eq_of_cube_eq_1 (torsion_value_ne_of_ne_sign h_loc_3615 wed_100 hAv hA τ) (torsion_value_ne_of_ne_sign h_loc_3615 wed_100 h_loc_12674 hB τ)
      (torsion_value_ne_of_ne_sign h_loc_3615 hAv h_loc_12674 hAB τ) (mem_of_coordinate_extension v R hR) (mem_of_coordinate_extension v R' hR')
      (cancel_mul_div abv_100 hΔ (h 2 v wed_100))
    have h_loc_6259 := mul_vec_ne_zero_mod_prime g wed_100
    rcases hx with hx | hx | hx
    · refine ⟨1, by simp, ?_⟩
      rw [map_sl_identity, one_mulVec]
      exact torsion_eq_up_to_sign h_loc_3615 h_loc_6259 wed_100 hx
    · exact ⟨R, by simp, torsion_eq_up_to_sign h_loc_3615 h_loc_6259 hAv hx⟩
    · exact ⟨R', by simp, torsion_eq_up_to_sign h_loc_3615 h_loc_6259 h_loc_12674 hx⟩
  by_cases abv_100 : upper_half_plane_function_1 τ = 0
  ·
    obtain ⟨h₀, hh₀⟩ := (blo_104.2 I τ).1 (by
      rw [← h_loc_1625, ← h_loc_1625, modular_value_1728_of_eisenstein_zero hΔ abv_100,
        modular_value_1728_of_eisenstein_zero (upper_half_plane_value_ne_zero hF I) vanishes_at_i])
    obtain ⟨R, h_loc_18331⟩ : ∃ R, R = h₀ * ModularGroup.S * h₀⁻¹ := ⟨_, rfl⟩
    have hR : R • τ = τ := h_loc_18331 ▸ conjugate_fixes_smul hh₀ modular_inversion_fixes_i
    refine exists_symplectic_transport_1 hp τ g {1, R} (Finset.card_le_two.trans (by norm_num)) ?_ ?_
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro S (rfl | rfl)
      exacts [one_smul _ _, hR]
    intro v wed_100
    have hA := conjugate_transvection_moves_vector h₀ ModularGroup.S (inversion_moves_up_to_sign five_le_prime_1) wed_100
    rw [← h_loc_18331] at hA
    have hAv : R.1.map ((↑) : ℤ → ZMod p) *ᵥ v ≠ 0 := mul_vec_ne_zero_mod_prime R wed_100
    have h_loc_2751 : upper_half_plane_function τ ^ 2 ≠ 0 := pow_ne_zero 2 h4
    have hx := eq_or_eq_of_sq_eq (torsion_value_ne_of_ne_sign h_loc_3615 wed_100 hAv hA τ)
      (cancel_mul_div h_loc_2751 hΔ (torsion_coordinate_stabilizer h_loc_19450 1 hR v)) (cancel_mul_div h_loc_2751 hΔ (h 1 v wed_100))
    have h_loc_6259 := mul_vec_ne_zero_mod_prime g wed_100
    rcases hx with hx | hx
    · refine ⟨1, by simp, ?_⟩
      rw [map_sl_identity, one_mulVec]
      exact torsion_eq_up_to_sign h_loc_3615 h_loc_6259 wed_100 hx
    · exact ⟨R, by simp, torsion_eq_up_to_sign h_loc_3615 h_loc_6259 hAv hx⟩
  ·
    refine exists_symplectic_transport_1 hp τ g {1} (by simp) (by simp) fun v wed_100 => ⟨1, by simp, ?_⟩
    rw [map_sl_identity, one_mulVec]
    exact torsion_eq_up_to_sign h_loc_3615 (mul_vec_ne_zero_mod_prime g wed_100) wed_100
      (cancel_mul_div (mul_ne_zero h4 abv_100) hΔ (h 0 v wed_100))

end Corollaries_1
