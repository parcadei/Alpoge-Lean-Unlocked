module
public import P.RepresentationSumOperator_M78556

@[expose] public section

namespace w_arith.Variants_1.is_surjective_mod_prime

open AbcStatement_1 Corollaries_1 IsDedekindDomain NumberField UpperHalfPlane
open scoped MatrixGroups ModularForm Classical

section ideal_growth_bound

variable {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L))

private theorem finite_place_order_mul_2 {x y : L} (hx : x ≠ 0) (hy : y ≠ 0) :
    finite_place_order w (x * y) = finite_place_order w x + finite_place_order w y := by
  simp only [finite_place_order, map_mul]
  rw [WithZero.log_mul ((Valuation.ne_zero_iff _).mpr hx) ((Valuation.ne_zero_iff _).mpr hy)]
  ring

private theorem finite_place_order_pow (x : L) (n : ℕ) : finite_place_order w (x ^ n) = n * finite_place_order w x := by
  simp only [finite_place_order, map_pow, WithZero.log_pow, nsmul_eq_mul]
  ring

private theorem finite_place_order_div_2 {x y : L} (hx : x ≠ 0) (hy : y ≠ 0) :
    finite_place_order w (x / y) = finite_place_order w x - finite_place_order w y := by
  simp only [finite_place_order, map_div₀]
  rw [WithZero.log_div ((Valuation.ne_zero_iff _).mpr hx) ((Valuation.ne_zero_iff _).mpr hy)]
  ring

private theorem finite_place_order_zero : finite_place_order w (0 : L) = 0 := by
  simp [finite_place_order]

private theorem finite_place_order_nat_cast_nonneg (n : ℕ) : 0 ≤ finite_place_order w (n : L) := by
  have h1 : w.valuation L (n : L) ≤ 1 := by
    have := w.valuation_le_one (K := L) (n : 𝓞 L)
    simpa using this
  unfold finite_place_order
  by_cases h0 : w.valuation L (n : L) = 0
  · simp [h0]
  · have := (WithZero.log_le_iff_le_exp h0 (a := (0 : ℤ))).mpr (by simpa using h1)
    omega

private theorem neg_order_le_three_mul_max {y C D : L} (hy : y ≠ 0) (hC : C ≠ 0) (hD : D ≠ 0)
    (h : w.valuation L y ≤ max (w.valuation L C) (w.valuation L D) ^ 3) :
    -finite_place_order w y ≤ 3 * max (-finite_place_order w C) (-finite_place_order w D) := by
  have hy' := (Valuation.ne_zero_iff (w.valuation L)).mpr hy
  have hC' := (Valuation.ne_zero_iff (w.valuation L)).mpr hC
  have hD' := (Valuation.ne_zero_iff (w.valuation L)).mpr hD
  have hmono : Monotone (WithZero.exp : ℤ → WithZero (Multiplicative ℤ)) := fun a b hab => WithZero.exp_le_exp.mpr hab
  simp only [finite_place_order, neg_neg]
  rw [WithZero.log_le_iff_le_exp hy', show (3 : ℤ) * max (WithZero.log (w.valuation L C))
    (WithZero.log (w.valuation L D)) = (3 : ℕ) • max (WithZero.log (w.valuation L C))
    (WithZero.log (w.valuation L D)) by simp, WithZero.exp_nsmul, hmono.map_max,
    WithZero.exp_log hC', WithZero.exp_log hD']
  exact h

end ideal_growth_bound

section Transport

variable {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L))

private theorem valuation_le_max_cube (hb : (1 : NNReal) < 2) {y C D : L}
    (h : w.adicAbv hb y ≤ max (w.adicAbv hb C) (w.adicAbv hb D) ^ 3) :
    w.valuation L y ≤ max (w.valuation L C) (w.valuation L D) ^ 3 := by
  have hm := WithZeroMulInt.toNNReal_strictMono hb
  rw [← hm.le_iff_le, map_pow, hm.monotone.map_max]
  have h' : ((w.adicAbvDef hb y : NNReal) : ℝ) ≤
      ((max (w.adicAbvDef hb C) (w.adicAbvDef hb D) ^ 3 : NNReal) : ℝ) := by
    push_cast
    exact h
  exact_mod_cast h'

private theorem exists_nonarchimedean_field_range (ι : L →+* ℂ) (A : AbsoluteValue L ℝ) (hA : IsNonarchimedean A) :
    ∃ v : AbsoluteValue ι.fieldRange ℝ, IsNonarchimedean v ∧
      ∀ t, v (ι.rangeRestrictFieldEquiv t) = A t := by
  let e := ι.rangeRestrictFieldEquiv
  refine ⟨{ toFun := fun a => A (e.symm a)
            map_mul' := fun a b => by simp
            nonneg' := fun a => A.nonneg _
            eq_zero' := fun a => by simp
            add_le' := fun a b => by simpa using A.add_le (e.symm a) (e.symm b) }, ?_, ?_⟩
  · intro a b
    simpa using hA (e.symm a) (e.symm b)
  · intro t
    simp [e]

omit [NumberField L] in
private theorem exists_integral_lift_of_subring {p : ℕ} [Fact p.Prime] (ι : L →+* ℂ) {ζ : L}
    (hζ : IsPrimitiveRoot ζ p) {c : ℂ} (hc : c ∈ prime_complex_subring p) :
    ∃ r : 𝓞 L, ι (algebraMap (𝓞 L) L r) = c := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hle : prime_complex_subring p ≤ (ι.comp (algebraMap (𝓞 L) L)).range := by
    unfold prime_complex_subring
    rw [Subring.closure_le, Set.singleton_subset_iff]
    have hι := hζ.map_of_injective ι.injective
    have ten_101 : (ZMod.stdAddChar (1 : ZMod p) : ℂ) ^ p = 1 := by
      rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul,
        AddChar.map_zero_eq_one]
    obtain ⟨i, -, hi⟩ := hι.eq_pow_of_pow_eq_one ten_101
    refine ⟨hζ.toInteger ^ i, ?_⟩
    simp only [RingHom.comp_apply, map_pow, ← hi]
    rfl
  obtain ⟨r, hr⟩ := hle hc
  exact ⟨r, hr⟩

end Transport

private theorem representation_sum_torsion_coordinates {p : ℕ} [Fact p.Prime] (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    (S : Finset SL(2, ZMod p)) (κ : (Fin 3 → ℤ) → ℤ) (s : ℕ) (τ : ℍ) (x : Fin 3 → ZMod p) :
    representation_sum_operator ρ S (torsion_coordinate_value κ s τ) x = ModularForm.eta τ ^ s * representation_sum_operator ρ S (period_coordinate_value κ τ) x := by
  simp only [representation_sum_operator, Finset.sum_apply, tensor_action_1, torsion_coordinate_value, Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun y _ => by ring

theorem weierstrass_dedekind_property_2 : weierstrass_height_condition_1 := by
  intro h_loc_15771 h_loc_22416 F _ _ W p n s k _ κ ρ S L _ _ _ z hΔ hp hT hS hW hcyc hz w x
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  obtain ⟨ι, τ, μ, orbit_height, h_loc_9577⟩ := hz
  obtain ⟨g, hg, h_loc_16179⟩ := h_loc_22416 p n s k κ ρ S x hp hT hS hW
  have hk : 2 * k = s + 3 := by rcases hT with ⟨-, -, ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩⟩ <;> rfl
  have h_loc_17728 : algebraMap F L W.Δ ≠ 0 := (map_ne_zero _).mpr hΔ
  have hpL : (p : L) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  by_cases hzx : z x = 0
  · rw [hzx, zero_pow (by norm_num), zero_div, finite_place_order_zero]
    have h1 := finite_place_order_nat_cast_nonneg w p
    have h2 := min_le_left (0 : ℤ) (finite_place_order w (algebraMap F L (jInv_1 W)))
    omega
  have h_loc_24460 : ι (algebraMap F L W.Δ) = μ ^ 12 * ModularForm.discriminant τ := by
    have h1 := congrArg (fun t => ι (algebraMap F L t)) W.c_relation
    simp only [map_mul, map_sub, map_pow, map_ofNat] at h1
    rw [orbit_height.2.1, orbit_height.2.2] at h1
    rw [ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq]
    linear_combination h1 / 1728
  have hy : ι ((p : L) ^ 144 * z x ^ 24 / algebraMap F L W.Δ ^ s) = μ ^ (12 * 3) * g τ := by
    have hd : ModularForm.discriminant τ = ModularForm.eta τ ^ 24 := rfl
    have hden : μ ^ 12 * ModularForm.eta τ ^ 24 ≠ 0 := by
      rw [← hd, ← h_loc_24460]
      exact (map_ne_zero ι).mpr h_loc_17728
    have hμ : (μ ^ k) ^ 24 = (μ ^ 12) ^ s * μ ^ 36 := by
      rw [← pow_mul, ← pow_mul, ← pow_add]
      congr 1
      omega
    rw [map_div₀, map_mul, map_pow, map_pow, map_pow, map_natCast, h_loc_9577, representation_sum_torsion_coordinates, h_loc_24460, hd,
      hg, div_eq_iff (pow_ne_zero _ hden), mul_pow, mul_pow, hμ]
    ring
  have hb : (1 : NNReal) < 2 := by norm_num
  obtain ⟨v, wed_100, h_loc_20351⟩ := exists_nonarchimedean_field_range ι (w.adicAbv hb) (w.isNonarchimedean_adicAbv hb)
  have hcoe : ∀ t, ((ι.rangeRestrictFieldEquiv t : ι.fieldRange) : ℂ) = ι t := fun t => rfl
  obtain ⟨h_arg_287, -⟩ := h_loc_15771 p 3 g ι.fieldRange v τ μ (ι.rangeRestrictFieldEquiv (algebraMap F L W.c₄ ^ 3))
    (ι.rangeRestrictFieldEquiv (algebraMap F L W.Δ)) (Fact.out : p.Prime).one_lt.le wed_100 orbit_height.1
    (by rw [hcoe, map_pow, orbit_height.2.1]; ring) (by rw [hcoe, h_loc_24460]) (by
      intro γ i
      obtain ⟨r, hr⟩ := exists_integral_lift_of_subring ι (IsCyclotomicExtension.zeta_spec p F L) (h_loc_16179 γ i)
      refine ⟨ι.rangeRestrictFieldEquiv (algebraMap _ L r), by rw [hcoe, hr], ?_⟩
      rw [h_loc_20351, HeightOneSpectrum.adicAbv_of_algebraMap]
      exact w.intAdicAbv_le_one hb r)
  have hle := h_arg_287 (ι.rangeRestrictFieldEquiv ((p : L) ^ 144 * z x ^ 24 / algebraMap F L W.Δ ^ s))
    (by rw [hcoe, hy])
  rw [h_loc_20351, h_loc_20351, h_loc_20351] at hle
  have hV := valuation_le_max_cube w hb hle
  have h_loc_21860 : (p : L) ^ 144 * z x ^ 24 / algebraMap F L W.Δ ^ s ≠ 0 :=
    div_ne_zero (mul_ne_zero (pow_ne_zero _ hpL) (pow_ne_zero _ hzx)) (pow_ne_zero _ h_loc_17728)
  have h_le_4711 : finite_place_order w ((p : L) ^ 144 * z x ^ 24 / algebraMap F L W.Δ ^ s) =
      144 * finite_place_order w (p : L) + 24 * finite_place_order w (z x) - s * finite_place_order w (algebraMap F L W.Δ) := by
    rw [finite_place_order_div_2 w (mul_ne_zero (pow_ne_zero _ hpL) (pow_ne_zero _ hzx)) (pow_ne_zero _ h_loc_17728),
      finite_place_order_mul_2 w (pow_ne_zero _ hpL) (pow_ne_zero _ hzx), finite_place_order_pow, finite_place_order_pow, finite_place_order_pow]
    push_cast
    ring
  have h_loc_10754 : finite_place_order w (z x ^ 24 / algebraMap F L W.Δ ^ (2 * k)) =
      24 * finite_place_order w (z x) - (s + 3) * finite_place_order w (algebraMap F L W.Δ) := by
    rw [finite_place_order_div_2 w (pow_ne_zero _ hzx) (pow_ne_zero _ h_loc_17728), finite_place_order_pow, finite_place_order_pow, hk]
    push_cast
    ring
  rw [h_loc_10754]
  by_cases hlo_110 : W.c₄ = 0
  · have hj : finite_place_order w (algebraMap F L (jInv_1 W)) = 0 := by
      simp [jInv_1, hlo_110, finite_place_order_zero]
    have h0 : w.valuation L (algebraMap F L W.c₄ ^ 3) = 0 := by simp [hlo_110]
    rw [h0, max_eq_right zero_le, ← max_self (w.valuation L (algebraMap F L W.Δ))] at hV
    have h := neg_order_le_three_mul_max w h_loc_21860 h_loc_17728 h_loc_17728 hV
    rw [h_le_4711, max_self] at h
    rw [hj, min_self]
    linarith
  · have h_mem_1854 : algebraMap F L W.c₄ ≠ 0 := (map_ne_zero _).mpr hlo_110
    have hj : finite_place_order w (algebraMap F L (jInv_1 W)) =
        3 * finite_place_order w (algebraMap F L W.c₄) - finite_place_order w (algebraMap F L W.Δ) := by
      rw [jInv_1, map_div₀, map_pow, finite_place_order_div_2 w (pow_ne_zero _ h_mem_1854) h_loc_17728, finite_place_order_pow]
      push_cast
      ring
    have h := neg_order_le_three_mul_max w h_loc_21860 (pow_ne_zero _ h_mem_1854) h_loc_17728 hV
    rw [h_le_4711, finite_place_order_pow, max_neg_neg] at h
    rw [hj]
    push_cast at h
    rcases min_cases (3 * finite_place_order w (algebraMap F L W.c₄)) (finite_place_order w (algebraMap F L W.Δ)) with h1 | h1 <;>
      rcases min_cases (0 : ℤ) (3 * finite_place_order w (algebraMap F L W.c₄) - finite_place_order w (algebraMap F L W.Δ))
        with h2 | h2 <;> nlinarith [h1.1, h1.2, h2.1, h2.2]

end w_arith.Variants_1.is_surjective_mod_prime
