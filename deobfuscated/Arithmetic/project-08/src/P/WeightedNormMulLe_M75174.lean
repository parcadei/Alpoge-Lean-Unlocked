module
public import P.ResiduePair_M46644

@[expose] public section

namespace Corollaries_1.zilber_pink_conjecture_1.ResidueLinearAlgebra_1

open AbcStatement_1 Real Module Matrix Complex
open scoped Classical

namespace independence_mod_prime

noncomputable def weierstrass_uniformization_point (Λ : PeriodPair) (v : Fin 2 → ℤ) : ℂ := v 0 * Λ.ω₁ + v 1 * Λ.ω₂

theorem uniformization_vector_ne_zero (Λ : PeriodPair) {v : Fin 2 → ℤ} (wed_100 : v ≠ 0) : weierstrass_uniformization_point Λ v ≠ 0 := by
  intro h
  have h2 := (LinearIndependent.pair_iff.mp Λ.indep) (v 0 : ℝ) (v 1 : ℝ)
    (by simpa [Complex.real_smul, weierstrass_uniformization_point] using h)
  apply wed_100
  funext i
  fin_cases i
  · exact_mod_cast h2.1
  · exact_mod_cast h2.2

noncomputable def lattice_scale_equiv (Λ : PeriodPair) : (Fin 2 → ℤ) ≃ Λ.lattice :=
  Λ.latticeBasis.equivFun.symm.toEquiv

theorem coe_lattice_vector (Λ : PeriodPair) (v : Fin 2 → ℤ) :
    ((lattice_scale_equiv Λ v : Λ.lattice) : ℂ) = weierstrass_uniformization_point Λ v := by
  simp [lattice_scale_equiv, weierstrass_uniformization_point, Basis.equivFun_symm_apply, Fin.sum_univ_two, zsmul_eq_mul]

def integer_residue_lift (p : ℕ) (a : Fin 2 → ZMod p) (m : Fin 2 → ℤ) : Fin 2 → ℤ :=
  fun i => ((a i).val : ℤ) - p * m i

theorem uniformization_point_sub (p : ℕ) [NeZero p] (Λ : PeriodPair) (a : Fin 2 → ZMod p) (m : Fin 2 → ℤ) :
    scaled_period_vector Λ a - weierstrass_uniformization_point Λ m = weierstrass_uniformization_point Λ (integer_residue_lift p a m) / p := by
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  simp only [scaled_period_vector, weierstrass_uniformization_point, integer_residue_lift]
  field_simp
  push_cast
  ring

theorem residue_lift_unique {p : ℕ} [NeZero p] {x y : ZMod p} {m n : ℤ}
    (h : (x.val : ℤ) - p * m = y.val - p * n) : x = y ∧ m = n := by
  have hx : (x.val : ℤ) < p := by exact_mod_cast ZMod.val_lt x
  have hy : (y.val : ℤ) < p := by exact_mod_cast ZMod.val_lt y
  have hp : (0 : ℤ) < p := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
  have hmn : m = n := by
    rcases lt_trichotomy m n with h1 | h1 | h1
    · have : m + 1 ≤ n := h1
      nlinarith
    · exact h1
    · have : n + 1 ≤ m := h1
      nlinarith
  subst hmn
  refine ⟨ZMod.val_injective p ?_, rfl⟩
  have : (x.val : ℤ) = y.val := by linarith
  exact_mod_cast this

theorem residue_lift_ne_zero {p : ℕ} [NeZero p] {a : Fin 2 → ZMod p} (ha : a ≠ 0) (m : Fin 2 → ℤ) :
    integer_residue_lift p a m ≠ 0 := by
  intro h
  apply ha
  funext i
  have hi := congrFun h i
  simp only [integer_residue_lift, Pi.zero_apply] at hi
  exact (residue_lift_unique (p := p) (x := a i) (y := 0) (m := m i) (n := 0) (by
    rw [ZMod.val_zero]; push_cast; linarith)).1

theorem residue_vector_lift_injective (p : ℕ) [NeZero p] :
    Function.Injective fun x : (Fin 2 → ZMod p) × (Fin 2 → ℤ) => integer_residue_lift p x.1 x.2 := by
  rintro ⟨a, m⟩ ⟨b, n⟩ h
  have hi : ∀ i, a i = b i ∧ m i = n i := fun i => residue_lift_unique (congrFun h i)
  simp only [Prod.mk.injEq]
  exact ⟨funext fun i => (hi i).1, funext fun i => (hi i).2⟩

noncomputable def weighted_norm_mul_le (Λ : PeriodPair) (v : Fin 2 → ℤ) : ℝ :=
  if (1 : ℝ) ≤ ‖v‖ then ‖v 0 * Λ.ω₁ + v 1 * Λ.ω₂‖⁻¹ ^ 4 else 0

theorem weight_nonneg_of_depth_bound (Λ : PeriodPair) (v : Fin 2 → ℤ) : 0 ≤ weighted_norm_mul_le Λ v := by
  unfold weighted_norm_mul_le; split_ifs <;> positivity

theorem weighted_norm_eq_inverse_fourth_power (Λ : PeriodPair) {v : Fin 2 → ℤ} (wed_100 : v ≠ 0) :
    weighted_norm_mul_le Λ v = ‖weierstrass_uniformization_point Λ v‖⁻¹ ^ 4 := by
  have h1 : (1 : ℝ) ≤ ‖v‖ := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp wed_100
    have hi' : (1 : ℝ) ≤ |(v i : ℝ)| := by
      have : 1 ≤ |v i| := Int.one_le_abs hi
      exact_mod_cast this
    calc (1 : ℝ) ≤ |(v i : ℝ)| := hi'
      _ = ‖v i‖ := (Int.norm_eq_abs _).symm
      _ ≤ ‖v‖ := norm_le_pi_norm v i
  simp [weighted_norm_mul_le, h1, weierstrass_uniformization_point]

theorem summable_polynomial_mul_gaussian_1 (Λ : PeriodPair) : Summable (weighted_norm_mul_le Λ) := by
  have hL : Summable fun z : Λ.lattice => ‖z‖ ^ (-4 : ℤ) :=
    ZLattice.summable_norm_zpow Λ.lattice (-4) (by simp)
  have hc : Summable fun v : Fin 2 → ℤ => ‖weierstrass_uniformization_point Λ v‖ ^ (-4 : ℤ) := by
    have := (lattice_scale_equiv Λ).summable_iff.mpr hL
    refine this.congr fun v => ?_
    simp [Function.comp, coe_lattice_vector]
  refine Summable.of_nonneg_of_le (weight_nonneg_of_depth_bound Λ) (fun v => ?_) hc
  unfold weighted_norm_mul_le
  split_ifs
  · simp [weierstrass_uniformization_point, _root_.zpow_neg, inv_pow]
  · positivity

theorem residue_vector_map_injective (p : ℕ) [NeZero p] (a : Fin 2 → ZMod p) :
    Function.Injective (integer_residue_lift p a) := fun m n h =>
  congrArg Prod.snd (residue_vector_lift_injective p (a₁ := (a, m)) (a₂ := (a, n)) h)

theorem residue_monomial_bound (hS : relative_degree_bound_3) (p : ℕ) [NeZero p] (Λ : PeriodPair) {a : Fin 2 → ZMod p}
    (ha : a ≠ 0) : ‖6 * Λ.weierstrassP (scaled_period_vector Λ a) ^ 2 - Λ.g₂ / 2‖ ≤
      6 * p ^ 4 * ∑' m, weighted_norm_mul_le Λ (integer_residue_lift p a m) := by
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have hz : scaled_period_vector Λ a ∉ Λ.lattice := by
    intro hz
    obtain ⟨m, hm⟩ := (lattice_scale_equiv Λ).surjective ⟨_, hz⟩
    have h1 : scaled_period_vector Λ a - weierstrass_uniformization_point Λ m = 0 := by
      rw [← coe_lattice_vector, hm, sub_self]
    rw [uniformization_point_sub] at h1
    exact div_ne_zero (uniformization_vector_ne_zero Λ (residue_lift_ne_zero ha m)) hp h1
  have hsum := (lattice_scale_equiv Λ).hasSum_iff.mpr (hS Λ _ hz)
  have h_loc_5629 : ∀ m, ‖((fun ω : Λ.lattice => 6 / (scaled_period_vector Λ a - ω) ^ 4) ∘ lattice_scale_equiv Λ) m‖ =
      6 * p ^ 4 * weighted_norm_mul_le Λ (integer_residue_lift p a m) := by
    intro m
    have hL := uniformization_vector_ne_zero Λ (residue_lift_ne_zero ha m)
    simp only [Function.comp, coe_lattice_vector]
    rw [uniformization_point_sub, weighted_norm_eq_inverse_fourth_power Λ (residue_lift_ne_zero ha m)]
    have hn : ‖weierstrass_uniformization_point Λ (integer_residue_lift p a m)‖ ≠ 0 := norm_ne_zero_iff.mpr hL
    simp only [div_pow, norm_div, norm_pow, Complex.norm_natCast, inv_pow]
    norm_num
    field_simp
  have h_loc_438 : Summable fun m => 6 * (p : ℝ) ^ 4 * weighted_norm_mul_le Λ (integer_residue_lift p a m) :=
    ((summable_polynomial_mul_gaussian_1 Λ).comp_injective (residue_vector_map_injective p a)).mul_left _
  rw [← hsum.tsum_eq, ← tsum_mul_left]
  calc _ ≤ ∑' m, ‖((fun ω : Λ.lattice => 6 / (scaled_period_vector Λ a - ω) ^ 4) ∘ lattice_scale_equiv Λ) m‖ :=
        norm_tsum_le_tsum_norm (h_loc_438.congr fun m => (h_loc_5629 m).symm)
    _ = _ := tsum_congr h_loc_5629

theorem moment_bound_of_distinct (p : ℕ) [NeZero p] (Λ : PeriodPair) (s : Finset (Fin 2 → ZMod p)) :
    ∑ a ∈ s, ∑' m, weighted_norm_mul_le Λ (integer_residue_lift p a m) ≤ ∑' v, weighted_norm_mul_le Λ v := by
  have hinj : Function.Injective fun x : s × (Fin 2 → ℤ) => integer_residue_lift p x.1.1 x.2 := by
    intro x y h
    have := residue_vector_lift_injective p (a₁ := (x.1.1, x.2)) (a₂ := (y.1.1, y.2)) h
    simp only [Prod.mk.injEq] at this
    exact Prod.ext (Subtype.ext this.1) this.2
  have hG : Summable fun x : s × (Fin 2 → ℤ) => weighted_norm_mul_le Λ (integer_residue_lift p x.1.1 x.2) :=
    (summable_polynomial_mul_gaussian_1 Λ).comp_injective hinj
  calc ∑ a ∈ s, ∑' m, weighted_norm_mul_le Λ (integer_residue_lift p a m)
      = ∑' x : s × (Fin 2 → ℤ), weighted_norm_mul_le Λ (integer_residue_lift p x.1.1 x.2) := by
        rw [hG.tsum_prod' (fun b => hG.prod_factor b), tsum_fintype]
        exact (Finset.sum_coe_sort s fun a => ∑' m, weighted_norm_mul_le Λ (integer_residue_lift p a m)).symm
    _ ≤ _ := tsum_comp_le_tsum_of_inj (summable_polynomial_mul_gaussian_1 Λ) (weight_nonneg_of_depth_bound Λ) hinj

end independence_mod_prime

open independence_mod_prime in
theorem prime_linear_independence_property : prime_linear_independence := by
  intro h_arg_1151 h_arg_7605 p _ Λ s hΛ hs
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hw : ∑' v, weighted_norm_mul_le Λ v ≤ 30 / ‖Λ.ω₁‖ ^ 4 :=
    le_of_le_of_eq ((h_arg_1151 Λ hΛ).2 1 le_rfl) (by ring)
  calc ∑ a ∈ s, ‖6 * Λ.weierstrassP (scaled_period_vector Λ a) ^ 2 - Λ.g₂ / 2‖
      ≤ ∑ a ∈ s, 6 * (p : ℝ) ^ 4 * ∑' m, weighted_norm_mul_le Λ (integer_residue_lift p a m) :=
        Finset.sum_le_sum fun a ha => residue_monomial_bound h_arg_7605 p Λ fun h => hs (h ▸ ha)
    _ = 6 * (p : ℝ) ^ 4 * ∑ a ∈ s, ∑' m, weighted_norm_mul_le Λ (integer_residue_lift p a m) := (Finset.mul_sum _ _ _).symm
    _ ≤ 6 * (p : ℝ) ^ 4 * (30 / ‖Λ.ω₁‖ ^ 4) := by
        gcongr
        exact (moment_bound_of_distinct p Λ s).trans hw
    _ = 180 * p ^ 4 / ‖Λ.ω₁‖ ^ 4 := by ring

end Corollaries_1.zilber_pink_conjecture_1.ResidueLinearAlgebra_1
