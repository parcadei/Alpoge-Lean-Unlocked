module
public import P.PermutedDensityOperator_M02563
public import P.ValuationNatEqPowPadicVal_M20082

@[expose] public section

noncomputable section
namespace w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1
open w_arith.exists_symplectic_action_with_shift.Core NumberField IsDedekindDomain WithZero

theorem exists_exp_of_ne_zero {x : ℤᵐ⁰} (hx : x ≠ 0) : ∃ a : ℤ, x = exp a := ⟨log x, (exp_log hx).symm⟩

theorem le_exp_neg_one_of_lt_one_2 {x : ℤᵐ⁰} (h : x < 1) : x ≤ exp (-1) := by
  rcases eq_or_ne x 0 with rfl | hx
  · exact zero_le'
  obtain ⟨a, rfl⟩ := exists_exp_of_ne_zero hx
  have ha : a < 0 := exp_lt_exp.1 (h : exp a < exp 0)
  exact exp_le_exp.2 (by omega)

theorem exp_neg_one_lt_one : (exp (-1 : ℤ) : ℤᵐ⁰) < 1 :=
  (exp_lt_exp.2 (by norm_num : (-1 : ℤ) < 0) : exp (-1 : ℤ) < exp 0)

theorem valuation_add_eq_left {K : Type} [Field K] (v : Valuation K ℤᵐ⁰) {x y : K} (h : v y < v x) :
    v (x + y) = v x := by
  have h1 : v (x + y) ≤ v x := (v.map_add x y).trans (max_le le_rfl h.le)
  have h2 : v x ≤ max (v (x + y)) (v y) := by simpa using v.map_sub (x + y) y
  rcases le_max_iff.1 h2 with h3 | h3
  · exact le_antisymm h1 h3
  · exact absurd h3 (not_le.2 h)

theorem valuation_div_uniformizer_le_one_of_lt_one_2 {K : Type} [Field K] (v : Valuation K ℤᵐ⁰) {x p : K} (hp : v p = exp (-1))
    (hx : v x < 1) : v (x / p) ≤ 1 := by
  rcases eq_or_ne (v x) 0 with h0 | h0
  · rw [map_div₀, h0, zero_div]; exact zero_le'
  obtain ⟨a, ha⟩ := exists_exp_of_ne_zero h0
  have h1 : a < 0 := exp_lt_exp.1 (show exp a < exp 0 by rw [← ha]; exact hx)
  rw [map_div₀, ha, hp, ← exp_sub]
  exact (exp_le_exp.2 (by omega) : exp (a - -1) ≤ exp 0)

section
variable {L : Type} [Field L] [NumberField L] {w : IntegralFieldRealization L}

private theorem valuation_le_one_of_preserves_subring {g : L ≃ₐ[ℚ] L} (hg : preserves_valuation_subring w g) {y : L}
    (hy : w.valuation L y ≤ 1) : w.valuation L (g y) ≤ 1 := by
  have e : g y = (g y - y) + y := by ring
  rw [e]
  exact ((w.valuation L).map_add _ _).trans (max_le (hg y hy).le hy)

private theorem valuation_lt_one_of_preserves_subring {g : L ≃ₐ[ℚ] L} (hg : preserves_valuation_subring w g) {y : L}
    (hy : w.valuation L y < 1) : w.valuation L (g y) < 1 := by
  have e : g y = (g y - y) + y := by ring
  rw [e]
  exact lt_of_le_of_lt ((w.valuation L).map_add _ _) (max_lt (hg y hy.le) hy)

theorem valuation_map_unit {g : L ≃ₐ[ℚ] L} (hg : preserves_valuation_subring w g) {y : L}
    (hy : w.valuation L y = 1) : w.valuation L (g y) = 1 := by
  have e : g y = y + (g y - y) := by ring
  rw [e, valuation_add_eq_left _ (by rw [hy]; exact hg y hy.le), hy]

theorem preserves_valuation_subring_one : preserves_valuation_subring w (1 : L ≃ₐ[ℚ] L) := by
  unfold preserves_valuation_subring
  intro y _
  simp

theorem preserves_valuation_subring_mul {g h : L ≃ₐ[ℚ] L} (hg : preserves_valuation_subring w g) (hh : preserves_valuation_subring w h) : preserves_valuation_subring w (g * h) := by
  unfold preserves_valuation_subring
  intro y hy
  have e : (g * h) y - y = (g (h y) - h y) + (h y - y) := by rw [AlgEquiv.mul_apply]; ring
  rw [e]
  exact lt_of_le_of_lt ((w.valuation L).map_add _ _)
    (max_lt (hg (h y) (valuation_le_one_of_preserves_subring hh hy)) (hh y hy))

theorem preserves_valuation_subring_pow {g : L ≃ₐ[ℚ] L} (hg : preserves_valuation_subring w g) (n : ℕ) : preserves_valuation_subring w (g ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact preserves_valuation_subring_one
  | succ n ih => rw [pow_succ]; exact preserves_valuation_subring_mul ih hg

theorem preserves_valuation_subring_inv {g : L ≃ₐ[ℚ] L} (hg : preserves_valuation_subring w g) : preserves_valuation_subring w g⁻¹ := by
  have h1 : g ^ (orderOf g - 1) * g = 1 := by
    rw [← pow_succ, Nat.sub_add_cancel (orderOf_pos g), pow_orderOf_eq_one]
  rw [← eq_inv_of_mul_eq_one_left h1]
  exact preserves_valuation_subring_pow hg _

variable (w) in
def galois_stabilizer : Subgroup (L ≃ₐ[ℚ] L) where
  carrier := {g | preserves_valuation_subring w g}
  one_mem' := preserves_valuation_subring_one
  mul_mem' ha hb := preserves_valuation_subring_mul ha hb
  inv_mem' ha := preserves_valuation_subring_inv ha

theorem mem_stabilizer_iff_preserves_valuation {g : L ≃ₐ[ℚ] L} : g ∈ galois_stabilizer w ↔ preserves_valuation_subring w g := Iff.rfl

theorem valuation_map_uniformizer {g : L ≃ₐ[ℚ] L} (hg : preserves_valuation_subring w g) {π : L}
    (hπ : w.valuation L π = exp (-1)) : w.valuation L (g π) = exp (-1) := by
  have uniformizer_ne_zero_1 : π ≠ 0 := by
    rintro rfl
    rw [map_zero] at hπ
    exact exp_ne_zero hπ.symm
  have key : ∀ f : L ≃ₐ[ℚ] L, preserves_valuation_subring w f → w.valuation L (f π) ≤ exp (-1) := fun f hf =>
    le_exp_neg_one_of_lt_one_2 (valuation_lt_one_of_preserves_subring hf (by rw [hπ]; exact exp_neg_one_lt_one))
  obtain ⟨a, ha⟩ := exists_exp_of_ne_zero ((Valuation.ne_zero_iff _).2 ((map_ne_zero g).2 uniformizer_ne_zero_1))
  obtain ⟨b, hb⟩ := exists_exp_of_ne_zero ((Valuation.ne_zero_iff _).2 ((map_ne_zero g⁻¹).2 uniformizer_ne_zero_1))
  have h1 : a ≤ -1 := exp_le_exp.1 (ha ▸ key g hg)
  have h2 : b ≤ -1 := exp_le_exp.1 (hb ▸ key g⁻¹ (preserves_valuation_subring_inv hg))
  have hs : g (g⁻¹ π / π) = π / g π := by
    rw [map_div₀, ← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]
  have h3 := valuation_le_one_of_preserves_subring hg (y := g⁻¹ π / π) (by
    rw [map_div₀, hb, hπ, ← exp_sub]
    exact (exp_le_exp.2 (by omega) : exp (b - -1) ≤ exp 0))
  rw [hs, map_div₀, hπ, ha, ← exp_sub] at h3
  have h4 : -1 - a ≤ 0 := exp_le_exp.1 (h3 : exp (-1 - a) ≤ exp 0)
  rw [ha, show a = -1 by omega]

theorem valuation_map_eq {g : L ≃ₐ[ℚ] L} (hg : preserves_valuation_subring w g) (y : L) :
    w.valuation L (g y) = w.valuation L y := by
  obtain ⟨π, hπ⟩ := w.valuation_exists_uniformizer L
  have uniformizer_ne_zero_1 : π ≠ 0 := by
    rintro rfl
    rw [map_zero] at hπ
    exact exp_ne_zero hπ.symm
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  have h_loc_18686 := valuation_map_uniformizer hg hπ
  obtain ⟨j, hj⟩ := exists_exp_of_ne_zero ((Valuation.ne_zero_iff _).2 hy)
  obtain ⟨c, hc⟩ := exists_exp_of_ne_zero ((Valuation.ne_zero_iff _).2 ((map_ne_zero g).2 hy))
  have ten_101 : (exp (-1 : ℤ) : ℤᵐ⁰) ^ j = exp (-j) := by
    have eva_108 : (exp (-1 : ℤ) : ℤᵐ⁰) ^ j ≠ 0 := zpow_ne_zero j exp_ne_zero
    rw [← exp_log eva_108, log_zpow, log_exp, smul_eq_mul, mul_neg_one]
  have hu : w.valuation L (y * π ^ j) = 1 := by
    rw [map_mul, map_zpow₀, hj, hπ, ten_101, ← exp_add]
    exact (congrArg exp (by ring : j + -j = 0) : exp (j + -j) = exp 0)
  have hgu := valuation_map_unit hg hu
  rw [map_mul, map_zpow₀, map_mul, map_zpow₀, hc, h_loc_18686, ten_101, ← exp_add] at hgu
  have h5 : c + -j = 0 := exp_injective (hgu : exp (c + -j) = exp 0)
  rw [hc, hj, show c = j by omega]

variable (w) in
def valuation_integer_ideal : Ideal (w.valuation L).integer where
  carrier := {a | w.valuation L a < 1}
  add_mem' {a b} ha hb := by
    show w.valuation L ((a + b : (w.valuation L).integer) : L) < 1
    rw [AddMemClass.coe_add]
    exact lt_of_le_of_lt ((w.valuation L).map_add _ _) (max_lt ha hb)
  zero_mem' := by
    show w.valuation L ((0 : (w.valuation L).integer) : L) < 1
    simp
  smul_mem' c a ha := by
    show w.valuation L ((c • a : (w.valuation L).integer) : L) < 1
    rw [smul_eq_mul, MulMemClass.coe_mul, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' (((w.valuation L).mem_integer_iff _).1 c.2)) ha

theorem mem_valuation_integer_ideal_iff_valuation_lt_one {a : (w.valuation L).integer} : a ∈ valuation_integer_ideal w ↔ w.valuation L a < 1 := Iff.rfl

instance associated_ideal_is_prime : (valuation_integer_ideal w).IsPrime where
  ne_top' h := by
    have h1 : (1 : (w.valuation L).integer) ∈ valuation_integer_ideal w := by rw [h]; exact Submodule.mem_top
    rw [mem_valuation_integer_ideal_iff_valuation_lt_one] at h1
    simp at h1
  mem_or_mem' {a b} hab := by
    rw [mem_valuation_integer_ideal_iff_valuation_lt_one, MulMemClass.coe_mul, map_mul] at hab
    rw [mem_valuation_integer_ideal_iff_valuation_lt_one, mem_valuation_integer_ideal_iff_valuation_lt_one]
    have ha := ((w.valuation L).mem_integer_iff _).1 a.2
    have hb := ((w.valuation L).mem_integer_iff _).1 b.2
    by_contra hc
    push_neg at hc
    rw [le_antisymm ha hc.1, le_antisymm hb hc.2, one_mul] at hab
    exact lt_irrefl _ hab

def inertia_ratio (π : L) (hπ : π ≠ 0) (g : galois_stabilizer w) : (w.valuation L).integer :=
  ⟨(g : L ≃ₐ[ℚ] L) π / π, ((w.valuation L).mem_integer_iff _).2 (le_of_eq (by
    rw [map_div₀, valuation_map_eq (mem_stabilizer_iff_preserves_valuation.1 g.2),
      div_self ((Valuation.ne_zero_iff _).2 hπ)]))⟩

theorem coe_inertia_ratio (π : L) (hπ : π ≠ 0) (g : galois_stabilizer w) :
    (inertia_ratio π hπ g : L) = (g : L ≃ₐ[ℚ] L) π / π := rfl

theorem valuation_conjugate_div_self (π : L) (hπ : π ≠ 0) (g : galois_stabilizer w) :
    w.valuation L ((g : L ≃ₐ[ℚ] L) π / π) = 1 := by
  rw [map_div₀, valuation_map_eq (mem_stabilizer_iff_preserves_valuation.1 g.2), div_self ((Valuation.ne_zero_iff _).2 hπ)]

variable (w) in
def residue_monoid_hom (π : L) (hπ : π ≠ 0) : galois_stabilizer w →* (w.valuation L).integer ⧸ valuation_integer_ideal w where
  toFun g := Ideal.Quotient.mk _ (inertia_ratio π hπ g)
  map_one' := by
    rw [show inertia_ratio π hπ 1 = 1 from Subtype.ext (by simp [coe_inertia_ratio, hπ]), map_one]
  map_mul' g h := by
    rw [← map_mul, Ideal.Quotient.eq, mem_valuation_integer_ideal_iff_valuation_lt_one, AddSubgroupClass.coe_sub, MulMemClass.coe_mul,
      coe_inertia_ratio, coe_inertia_ratio, coe_inertia_ratio, Subgroup.coe_mul, AlgEquiv.mul_apply]
    have hg := mem_stabilizer_iff_preserves_valuation.1 g.2
    have hh : (h : L ≃ₐ[ℚ] L) π = ((h : L ≃ₐ[ℚ] L) π / π) * π := (div_mul_cancel₀ _ hπ).symm
    have ha := valuation_conjugate_div_self π hπ h
    generalize (h : L ≃ₐ[ℚ] L) π / π = a at hh ha
    rw [hh, map_mul, show (g : L ≃ₐ[ℚ] L) a * (g : L ≃ₐ[ℚ] L) π / π - (g : L ≃ₐ[ℚ] L) π / π * a =
      ((g : L ≃ₐ[ℚ] L) π / π) * ((g : L ≃ₐ[ℚ] L) a - a) by ring, map_mul, valuation_conjugate_div_self π hπ g, one_mul]
    exact hg a ha.le

theorem valuation_ratio_sub_one_lt_one (π : L) (hπ : π ≠ 0) {g : galois_stabilizer w}
    (hg : residue_monoid_hom w π hπ g = 1) : w.valuation L ((g : L ≃ₐ[ℚ] L) π / π - 1) < 1 := by
  change Ideal.Quotient.mk _ (inertia_ratio π hπ g) = 1 at hg
  rw [← map_one (Ideal.Quotient.mk (valuation_integer_ideal w)), Ideal.Quotient.eq, mem_valuation_integer_ideal_iff_valuation_lt_one,
    AddSubgroupClass.coe_sub, coe_inertia_ratio, OneMemClass.coe_one] at hg
  exact hg

def galois_orbit_expression (h : L ≃ₐ[ℚ] L) (m : ℕ) (y : L) : L := (m : L)⁻¹ * ∑ j ∈ Finset.range m, (h ^ j) y

theorem cyclic_average_fixed {h : L ≃ₐ[ℚ] L} {m : ℕ} (hm : h ^ m = 1) (y : L) :
    h (galois_orbit_expression h m y) = galois_orbit_expression h m y := by
  unfold galois_orbit_expression
  rw [map_mul, map_inv₀, map_natCast, map_sum]
  congr 1
  have e1 := Finset.sum_range_succ (fun j => (h ^ j) y) m
  have e2 := Finset.sum_range_succ' (fun j => (h ^ j) y) m
  simp only [hm, pow_zero, AlgEquiv.one_apply] at e1 e2
  have spe_100 : ∀ j : ℕ, h ((h ^ j) y) = (h ^ (j + 1)) y := fun j => by rw [pow_succ', AlgEquiv.mul_apply]
  simp only [spe_100]
  linear_combination e1 - e2

theorem sub_cyclic_average {h : L ≃ₐ[ℚ] L} {m : ℕ} (hm : (m : L) ≠ 0) (y : L) :
    y - galois_orbit_expression h m y = (m : L)⁻¹ * ∑ j ∈ Finset.range m, (y - (h ^ j) y) := by
  unfold galois_orbit_expression
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_sub, ← mul_assoc,
    inv_mul_cancel₀ hm, one_mul]

theorem uniformizer_character_injective {q : ℕ} (hw : Over w q) (hcard : Nat.card (L ≃ₐ[ℚ] L) < q) {π : L}
    (hπ : w.valuation L π = exp (-1)) (uniformizer_ne_zero_1 : π ≠ 0) : Function.Injective (residue_monoid_hom w π uniformizer_ne_zero_1) := by
  rw [injective_iff_map_eq_one]
  intro h hχ
  have h_mem_1325 : preserves_valuation_subring w (h : L ≃ₐ[ℚ] L) := mem_stabilizer_iff_preserves_valuation.1 h.2
  have hm0 : 0 < orderOf (h : L ≃ₐ[ℚ] L) := orderOf_pos _
  have parabolic_lie_automorphism_iff_real : orderOf (h : L ≃ₐ[ℚ] L) < q :=
    lt_of_le_of_lt (Nat.le_of_dvd Nat.card_pos (orderOf_dvd_natCard _)) hcard
  have h_cont_63 : w.valuation L ((orderOf (h : L ≃ₐ[ℚ] L) : L)⁻¹) = 1 := by
    rw [map_inv₀, w_arith.exists_symplectic_action_with_shift.Loc.valuation_nat_eq_one_of_coprime_1 hw
      (Nat.coprime_of_lt_prime hm0.ne' parabolic_lie_automorphism_iff_real hw.1), inv_one]
  have h_loc_22077 : (orderOf (h : L ≃ₐ[ℚ] L) : L) ≠ 0 := Nat.cast_ne_zero.2 hm0.ne'
  have ten_101 : (h : L ≃ₐ[ℚ] L) ^ orderOf (h : L ≃ₐ[ℚ] L) = 1 := pow_orderOf_eq_one _
  have h_loc_8553 : ∀ y, w.valuation L y ≤ 1 →
      w.valuation L (y - galois_orbit_expression (h : L ≃ₐ[ℚ] L) (orderOf (h : L ≃ₐ[ℚ] L)) y) < 1 := by
    intro y hy
    rw [sub_cyclic_average h_loc_22077, map_mul, h_cont_63, one_mul]
    refine (w.valuation L).map_sum_lt one_ne_zero fun j _ => ?_
    rw [Valuation.map_sub_swap]
    exact preserves_valuation_subring_pow h_mem_1325 j y hy
  have h_loc_12721 : ∀ j : ℕ, w.valuation L (((h : L ≃ₐ[ℚ] L) ^ j) π / π - 1) < 1 := by
    intro j
    have := valuation_ratio_sub_one_lt_one π uniformizer_ne_zero_1 (g := h ^ j) (by rw [map_pow, hχ, one_pow])
    simpa using this
  set p := galois_orbit_expression (h : L ≃ₐ[ℚ] L) (orderOf (h : L ≃ₐ[ℚ] L)) π with hp
  have h_le_2424 : w.valuation L (π - p) ≤ exp (-1) * exp (-1) := by
    rw [hp, sub_cyclic_average h_loc_22077, map_mul, h_cont_63, one_mul]
    refine (w.valuation L).map_sum_le fun j _ => ?_
    have e : π - ((h : L ≃ₐ[ℚ] L) ^ j) π = π * -(((h : L ≃ₐ[ℚ] L) ^ j) π / π - 1) := by
      field_simp
      ring
    rw [e, map_mul, Valuation.map_neg, hπ]
    exact mul_le_mul' le_rfl (le_exp_neg_one_of_lt_one_2 (h_loc_12721 j))
  have hlt : w.valuation L (p - π) < w.valuation L π := by
    rw [Valuation.map_sub_swap, hπ]
    exact lt_of_le_of_lt h_le_2424 (show exp (-1) * exp (-1) < exp (-1) from
      (exp_lt_exp.2 (by norm_num) : exp (-1 + -1 : ℤ) < exp (-1)))
  have h_loc_17970 : w.valuation L p = exp (-1) := by
    have e : p = π + (p - π) := by ring
    rw [e, valuation_add_eq_left _ hlt, hπ]
  have hp0 : p ≠ 0 := fun h0 => by
    rw [h0, map_zero] at h_loc_17970
    exact exp_ne_zero h_loc_17970.symm
  have h_loc_10731 : (h : L ≃ₐ[ℚ] L) p = p := cyclic_average_fixed ten_101 π
  have exists_square_parameter_configuration : ∀ n : ℕ, ∀ y, w.valuation L y ≤ 1 →
      w.valuation L ((h : L ≃ₐ[ℚ] L) y - y) ≤ exp (-(n : ℤ)) := by
    intro n
    induction n with
    | zero => intro y hy; simpa using (h_mem_1325 y hy).le
    | succ n ih =>
      intro y hy
      set a := galois_orbit_expression (h : L ≃ₐ[ℚ] L) (orderOf (h : L ≃ₐ[ℚ] L)) y with ha
      have h_loc_22817 : (h : L ≃ₐ[ℚ] L) a = a := cyclic_average_fixed ten_101 y
      have hy1 := valuation_div_uniformizer_le_one_of_lt_one_2 (w.valuation L) h_loc_17970 (h_loc_8553 y hy)
      have e : p * ((y - a) / p) = y - a := by field_simp
      calc w.valuation L ((h : L ≃ₐ[ℚ] L) y - y)
          = w.valuation L (p * ((h : L ≃ₐ[ℚ] L) ((y - a) / p) - (y - a) / p)) := by
            congr 1
            conv_lhs => rw [show y = a + p * ((y - a) / p) by rw [e]; ring]
            rw [map_add, map_mul, h_loc_22817, h_loc_10731]
            ring
        _ = exp (-1) * w.valuation L ((h : L ≃ₐ[ℚ] L) ((y - a) / p) - (y - a) / p) := by
            rw [map_mul, h_loc_17970]
        _ ≤ exp (-1) * exp (-(n : ℤ)) := mul_le_mul' le_rfl (ih _ hy1)
        _ = exp (-((n + 1 : ℕ) : ℤ)) := by
            rw [← exp_add]
            congr 1
            push_cast
            ring
  have h_le_1147 : ∀ y, w.valuation L y ≤ 1 → (h : L ≃ₐ[ℚ] L) y = y := by
    intro y hy
    by_contra eva_108
    obtain ⟨c, hc⟩ := exists_exp_of_ne_zero ((Valuation.ne_zero_iff _).2 (sub_ne_zero.2 eva_108))
    have h1 := exists_square_parameter_configuration ((-c).toNat + 1) y hy
    rw [hc] at h1
    have h2 := exp_le_exp.1 h1
    push_cast at h2
    omega
  have hfix : ∀ y, (h : L ≃ₐ[ℚ] L) y = y := by
    intro y
    by_cases hy : w.valuation L y ≤ 1
    · exact h_le_1147 y hy
    have hy0 : y ≠ 0 := by
      rintro rfl
      simp at hy
    obtain ⟨c, hc⟩ := exists_exp_of_ne_zero ((Valuation.ne_zero_iff _).2 hy0)
    have hc0 : 0 < c := by
      rw [hc] at hy
      push_neg at hy
      exact exp_lt_exp.1 (hy : exp 0 < exp c)
    have hinv : w.valuation L y⁻¹ ≤ 1 := by
      rw [map_inv₀, hc, inv_exp]
      exact (exp_le_exp.2 (by omega) : exp (-c) ≤ exp 0)
    have h1 := h_le_1147 y⁻¹ hinv
    rw [map_inv₀] at h1
    exact inv_injective h1
  exact Subtype.ext (AlgEquiv.ext fun y => by simpa using hfix y)

end

end w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1

open w_arith.exists_symplectic_action_with_shift.Core w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1 WithZero in
theorem w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1.number_field_galois_condition : w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1.dedekind_field_condition_3 := by
  unfold w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1.dedekind_field_condition_3
  intro L _ _ _ w q hw hcard
  obtain ⟨π, hπ⟩ := w.valuation_exists_uniformizer L
  have uniformizer_ne_zero_1 : π ≠ 0 := by
    rintro rfl
    rw [map_zero] at hπ
    exact exp_ne_zero hπ.symm
  haveI : IsCyclic (galois_stabilizer w) :=
    isCyclic_of_injective_ringHom (residue_monoid_hom w π uniformizer_ne_zero_1) (uniformizer_character_injective hw hcard hπ uniformizer_ne_zero_1)
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := galois_stabilizer w)
  refine ⟨g, ?_⟩
  unfold place_automorphism_condition
  refine ⟨mem_stabilizer_iff_preserves_valuation.1 g.2, fun h hh => ?_⟩
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 (hg ⟨h, mem_stabilizer_iff_preserves_valuation.2 hh⟩)
  exact Subgroup.mem_zpowers_iff.2 ⟨k, by simpa using congrArg Subtype.val hk⟩
