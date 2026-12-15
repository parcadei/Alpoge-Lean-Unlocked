module

public import P.MemHeckeRepresentativesIff_M82155
public import P.QParameterIdentity_M26652
public import P.HasFourierExpansion_M21290
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Mathlib.RingTheory.PowerSeries.Expand
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.RingTheory.RootsOfUnity.Minpoly
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section

open UpperHalfPlane Polynomial ModularForm

open scoped MatrixGroups

noncomputable section

namespace PolynomialMinor

variable {l : ℕ}

section Algebra

variable {R S : Type*} [CommRing R] [CommRing S]

def weighted_polynomial_sum_1 (l : ℕ) (x y z : R) (w : ℕ → R) : R :=
  (x ^ (l * (l - 1)) * y - z) * ∏ b ∈ Finset.range l, (y - x ^ (l - 1) * w b) +
    (y ^ l - x ^ (l * (l - 1)) * y) ^ 2

theorem map_finite_product_expression {F : Type*} [FunLike F R S] [RingHomClass F R S] (φ : F) (x y z : R)
    (w : ℕ → R) :
    φ (weighted_polynomial_sum_1 l x y z w) = weighted_polynomial_sum_1 l (φ x) (φ y) (φ z) fun b ↦ φ (w b) := by
  simp [weighted_polynomial_sum_1, map_prod]

def power_series_of_int_coeffs (R : Type*) [CommRing R] (c : ℕ → ℤ) : PowerSeries R :=
  PowerSeries.mk fun n ↦ (c n : R)

def twisted_coefficient_series (c : ℕ → ℤ) (ζ : R) (l b : ℕ) : PowerSeries R :=
  PowerSeries.mk fun n ↦ (c n : R) * ζ ^ (b * (n + l - 1))

theorem map_integral_power_series (φ : R →+* S) (c : ℕ → ℤ) : PowerSeries.map φ (power_series_of_int_coeffs R c) = power_series_of_int_coeffs S c := by
  ext n; simp [power_series_of_int_coeffs]

theorem map_twisted_power_series (φ : R →+* S) (c : ℕ → ℤ) (ζ : R) (l b : ℕ) :
    PowerSeries.map φ (twisted_coefficient_series c ζ l b) = twisted_coefficient_series c (φ ζ) l b := by
  ext n; simp [twisted_coefficient_series]

theorem series_at_one (c : ℕ → ℤ) (l b : ℕ) : twisted_coefficient_series c (1 : R) l b = power_series_of_int_coeffs R c := by
  ext n; simp [twisted_coefficient_series, power_series_of_int_coeffs]

theorem expanded_power_series_relation (hl : l.Prime) (Y : PowerSeries (ZMod l)) :
    weighted_polynomial_sum_1 l PowerSeries.X (PowerSeries.expand l hl.ne_zero Y)
      (PowerSeries.expand l hl.ne_zero (PowerSeries.expand l hl.ne_zero Y)) (fun _ ↦ Y) = 0 := by
  have := Fact.mk hl
  have : ExpChar (ZMod l) l := ExpChar.prime hl
  have frob (f : PowerSeries (ZMod l)) : PowerSeries.expand l hl.ne_zero f = f ^ l := by
    simpa [ZMod.frobenius_zmod] using PowerSeries.map_frobenius_expand l hl.ne_zero (f := f)
  unfold weighted_polynomial_sum_1
  rw [Finset.prod_const, Finset.card_range,
    ← frob (PowerSeries.expand l hl.ne_zero Y - PowerSeries.X ^ (l - 1) * Y),
    ← frob (PowerSeries.expand l hl.ne_zero Y)]
  simp only [map_sub, map_mul, map_pow, PowerSeries.expand_X]
  ring

end Algebra

section Disc

def complex_series_subring : Subring (PowerSeries ℂ) where
  carrier := {f | ∀ r : ℝ, 0 ≤ r → r < 1 → Summable fun n ↦ ‖PowerSeries.coeff n f‖ * r ^ n}
  zero_mem' _ _ _ := by simp
  one_mem' _ _ _ := summable_of_ne_finset_zero (s := {0}) fun n hn ↦ by
    simp [PowerSeries.coeff_one, Finset.mem_singleton.not.mp hn]
  add_mem' {f g} hf hg r h0 h1 := by
    refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_)
      ((hf r h0 h1).add (hg r h0 h1))
    rw [map_add, ← add_mul]
    gcongr
    exact norm_add_le _ _
  neg_mem' {f} hf r h0 h1 := by simpa using hf r h0 h1
  mul_mem' {f g} hf hg r h0 h1 := by
    have key := summable_norm_sum_mul_antidiagonal_of_summable_norm
      (f := fun n ↦ ‖PowerSeries.coeff n f‖ * r ^ n) (g := fun n ↦ ‖PowerSeries.coeff n g‖ * r ^ n)
      (by simpa [abs_of_nonneg h0] using hf r h0 h1) (by simpa [abs_of_nonneg h0] using hg r h0 h1)
    refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_) key
    rw [PowerSeries.coeff_mul]
    calc ‖∑ p ∈ Finset.antidiagonal n, PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 g‖ * r ^ n
        ≤ (∑ p ∈ Finset.antidiagonal n,
            ‖PowerSeries.coeff p.1 f‖ * ‖PowerSeries.coeff p.2 g‖) * r ^ n := by
          gcongr
          exact (norm_sum_le _ _).trans_eq (by simp_rw [norm_mul])
      _ = ∑ p ∈ Finset.antidiagonal n,
            ‖PowerSeries.coeff p.1 f‖ * r ^ p.1 * (‖PowerSeries.coeff p.2 g‖ * r ^ p.2) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun p hp ↦ ?_
          rw [← Finset.mem_antidiagonal.mp hp, pow_add]
          ring
      _ ≤ _ := Real.le_norm_self _

variable {u : ℂ}

theorem summable_norm_coeff_mul_pow_1 {f : PowerSeries ℂ} (hf : f ∈ complex_series_subring)
    (hu : ‖u‖ < 1) : Summable fun n ↦ ‖PowerSeries.coeff n f * u ^ n‖ := by
  simpa [norm_mul, norm_pow] using hf ‖u‖ (norm_nonneg u) hu

def disc_evaluation (u : ℂ) (hu : ‖u‖ < 1) : complex_series_subring →+* ℂ where
  toFun f := ∑' n, PowerSeries.coeff n (f : PowerSeries ℂ) * u ^ n
  map_one' := by
    rw [tsum_eq_single 0 fun n hn ↦ by simp [PowerSeries.coeff_one, hn]]
    simp
  map_mul' f g := by
    rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
      (summable_norm_coeff_mul_pow_1 f.2 hu) (summable_norm_coeff_mul_pow_1 g.2 hu)]
    refine tsum_congr fun n ↦ ?_
    rw [MulMemClass.coe_mul, PowerSeries.coeff_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [← Finset.mem_antidiagonal.mp hp, pow_add]
    ring
  map_zero' := by simp
  map_add' f g := by
    rw [← (summable_norm_coeff_mul_pow_1 f.2 hu).of_norm.tsum_add
      (summable_norm_coeff_mul_pow_1 g.2 hu).of_norm]
    refine tsum_congr fun n ↦ ?_
    simp [add_mul]

theorem has_sum_power_series_eval (hu : ‖u‖ < 1) (f : complex_series_subring) :
    HasSum (fun n ↦ PowerSeries.coeff n (f : PowerSeries ℂ) * u ^ n) (disc_evaluation u hu f) :=
  (summable_norm_coeff_mul_pow_1 f.2 hu).of_norm.hasSum

theorem power_series_variable_mem : (PowerSeries.X : PowerSeries ℂ) ∈ complex_series_subring :=
  fun _ _ _ ↦ summable_of_ne_finset_zero (s := {1}) fun n hn ↦ by
    simp [PowerSeries.coeff_X, Finset.mem_singleton.not.mp hn]

theorem has_sum_single_one :
    HasSum (fun n ↦ PowerSeries.coeff n (PowerSeries.X : PowerSeries ℂ) * u ^ n) u := by
  simpa using hasSum_single
    (f := fun n ↦ PowerSeries.coeff n (PowerSeries.X : PowerSeries ℂ) * u ^ n) 1
    fun n hn ↦ by simp [PowerSeries.coeff_X, hn]

theorem expand_mem_series_subring {k : ℕ} (hk : k ≠ 0) {f : PowerSeries ℂ}
    (hf : f ∈ complex_series_subring) : PowerSeries.expand k hk f ∈ complex_series_subring := by
  intro r h0 h1
  have hinj : Function.Injective (k * ·) := fun a b h ↦
    Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hk) h
  refine (hinj.summable_iff fun m hm ↦ ?_).mp ?_
  · rw [PowerSeries.coeff_expand_of_not_dvd k hk _ fun ⟨a, ha⟩ ↦ hm ⟨a, ha.symm⟩]
    simp
  · simpa [Function.comp_def, PowerSeries.coeff_expand_mul, pow_mul] using
      hf (r ^ k) (by positivity) (pow_lt_one₀ h0 h1 hk)

theorem has_sum_expand {k : ℕ} (hk : k ≠ 0) {f : PowerSeries ℂ} {s : ℂ}
    (h : HasSum (fun n ↦ PowerSeries.coeff n f * (u ^ k) ^ n) s) :
    HasSum (fun n ↦ PowerSeries.coeff n (PowerSeries.expand k hk f) * u ^ n) s := by
  have hinj : Function.Injective (k * ·) := fun a b h ↦
    Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hk) h
  refine (hinj.hasSum_iff fun m hm ↦ ?_).mp ?_
  · rw [PowerSeries.coeff_expand_of_not_dvd k hk _ fun ⟨a, ha⟩ ↦ hm ⟨a, ha.symm⟩]
    simp
  · simpa [Function.comp_def, PowerSeries.coeff_expand_mul, pow_mul] using h

theorem mem_series_of_coeff_le {f g : PowerSeries ℂ} (hf : f ∈ complex_series_subring)
    (h : ∀ n, ‖PowerSeries.coeff n g‖ ≤ ‖PowerSeries.coeff n f‖) : g ∈ complex_series_subring :=
  fun r h0 h1 ↦ (hf r h0 h1).of_nonneg_of_le (fun n ↦ by positivity) fun n ↦ by gcongr; exact h n

theorem mk_mem_of_summable_q {a : ℕ → ℂ}
    (h : ∀ τ : ℍ, Summable fun n ↦ a n * Function.Periodic.qParam 1 τ ^ n) :
    PowerSeries.mk a ∈ complex_series_subring := by
  intro r h0 h1
  obtain ⟨τ, hτ⟩ : ∃ τ : ℍ, r < ‖Function.Periodic.qParam 1 τ‖ := by
    have hy0 : (0 : ℝ) < (1 - r) / 16 := by linarith
    refine ⟨⟨((1 - r) / 16 : ℝ) * Complex.I, by simpa using hy0⟩, ?_⟩
    rw [Function.Periodic.norm_qParam]
    calc r < -2 * Real.pi * ((1 - r) / 16) / 1 + 1 := by nlinarith [Real.pi_le_four]
      _ ≤ Real.exp (-2 * Real.pi * ((1 - r) / 16) / 1) := Real.add_one_le_exp _
      _ = _ := by simp
  set s := ‖Function.Periodic.qParam 1 τ‖
  have hs0 : 0 < s := h0.trans_lt hτ
  have ht := (h τ).tendsto_atTop_zero.norm
  rw [norm_zero] at ht
  refine Summable.of_norm_bounded_eventually_nat (g := fun n ↦ (r / s) ^ n)
    (summable_geometric_of_lt_one (by positivity) ((div_lt_one hs0).mpr hτ)) ?_
  filter_upwards [ht.eventually (gt_mem_nhds one_pos)] with n hn
  rw [norm_mul, norm_pow] at hn
  rw [Real.norm_of_nonneg (by positivity), PowerSeries.coeff_mk]
  calc ‖a n‖ * r ^ n = ‖a n‖ * s ^ n * (r / s) ^ n := by
        rw [div_pow]; field_simp
    _ ≤ 1 * (r / s) ^ n := by gcongr
    _ = (r / s) ^ n := one_mul _

end Disc

section Expansion

theorem prod_prime_representatives (hl : l.Prime) (g : ℕ × ℕ × ℕ → ℂ) :
    ∏ x ∈ hecke_representatives l, g x = g (l, 0, 1) * ∏ b ∈ Finset.range l, g (1, b, l) := by
  have h_loc_4613 : hecke_representatives l = insert (l, 0, 1) ((Finset.range l).image fun b ↦ (1, b, l)) := by
    ext ⟨a, b, d⟩
    simp only [mem_hecke_representatives_iff, Finset.mem_insert, Finset.mem_image, Finset.mem_range,
      Prod.mk.injEq]
    constructor
    · rintro ⟨eventually_det_norm_controls_sum, -, noe_100⟩
      rcases hl.eq_one_or_self_of_dvd a ⟨d, eventually_det_norm_controls_sum.symm⟩ with ha | ha
      · subst ha
        exact Or.inr ⟨b, by omega, rfl, rfl, by omega⟩
      · subst ha
        have hd : d = 1 := Nat.eq_of_mul_eq_mul_left hl.pos (eventually_det_norm_controls_sum.trans (mul_one a).symm)
        exact Or.inl ⟨rfl, by omega, hd⟩
    · rintro (⟨rfl, rfl, rfl⟩ | ⟨b', hb', rfl, rfl, rfl⟩)
      · exact ⟨mul_one _, hl.ne_zero, zero_lt_one⟩
      · exact ⟨one_mul _, hl.ne_zero, hb'⟩
  rw [h_loc_4613, Finset.prod_insert, Finset.prod_image]
  · intro x _ y _ h
    simpa using h
  · rintro h
    obtain ⟨b, -, hb⟩ := Finset.mem_image.mp h
    simp only [Prod.mk.injEq] at hb
    exact hl.one_lt.ne hb.1

theorem has_sum_expanded_power_series (hl : l.Prime) {c : ℕ → ℤ}
    (hc : ∀ τ : ℍ, HasSum (fun n ↦ (c n : ℂ) * Function.Periodic.qParam 1 τ ^ n)
      (Function.Periodic.qParam 1 τ * upper_half_plane_value_2 τ)) (τ : ℍ) :
    HasSum (fun n ↦ PowerSeries.coeff n (weighted_polynomial_sum_1 l PowerSeries.X
        (PowerSeries.expand l hl.ne_zero (power_series_of_int_coeffs ℂ c))
        (PowerSeries.expand l hl.ne_zero (PowerSeries.expand l hl.ne_zero (power_series_of_int_coeffs ℂ c)))
        (fun b ↦ twisted_coefficient_series c (Complex.exp (2 * Real.pi * Complex.I / l)) l b)) *
          Function.Periodic.qParam l τ ^ n)
      (Function.Periodic.qParam l τ ^ (2 * l * l) *
        ((∏ x ∈ hecke_representatives l, (upper_half_plane_value_2 τ - upper_half_plane_value_2 (hecke_action x τ))) +
          (upper_half_plane_value_2 τ ^ l - upper_half_plane_value_2 τ) ^ 2)) := by
  have hlo_200 := hl.ne_zero
  have hprim := Complex.isPrimitiveRoot_exp l hlo_200
  set ζ := Complex.exp (2 * Real.pi * Complex.I / l)
  set T := Function.Periodic.qParam l τ with h_arg_14208
  have h_loc_11375 : (l : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hlo_200
  have hT : ‖T‖ < 1 :=
    Function.Periodic.norm_qParam_lt_one (by exact_mod_cast hl.pos) τ.im_pos
  have blo_104 : power_series_of_int_coeffs ℂ c ∈ complex_series_subring := mk_mem_of_summable_q fun τ ↦ (hc τ).summable
  have hE := expand_mem_series_subring hlo_200 blo_104
  have h_loc_108 := expand_mem_series_subring hlo_200 hE
  have hW (b : ℕ) : twisted_coefficient_series c ζ l b ∈ complex_series_subring :=
    mem_series_of_coeff_le blo_104 fun n ↦ by
      simp [twisted_coefficient_series, power_series_of_int_coeffs, hprim.norm'_eq_one hlo_200]
  let local_section_transform_1 : complex_series_subring := weighted_polynomial_sum_1 l ⟨_, power_series_variable_mem⟩ ⟨_, hE⟩ ⟨_, h_loc_108⟩
    fun b ↦ ⟨_, hW b⟩
  have h_loc_20812 := map_finite_product_expression (l := l) complex_series_subring.subtype ⟨_, power_series_variable_mem⟩
    ⟨_, hE⟩ ⟨_, h_loc_108⟩ fun b ↦ ⟨_, hW b⟩
  simp only [Subring.subtype_apply] at h_loc_20812
  rw [← h_loc_20812]
  convert has_sum_power_series_eval hT local_section_transform_1 using 1
  have h_mem_2201 : ((l, 0, 1) : ℕ × ℕ × ℕ) ∈ hecke_representatives l :=
    mem_hecke_representatives_iff.mpr ⟨mul_one l, hlo_200, zero_lt_one⟩
  have h_loc_15134 {b : ℕ} (hb : b < l) : ((1, b, l) : ℕ × ℕ × ℕ) ∈ hecke_representatives l :=
    mem_hecke_representatives_iff.mpr ⟨one_mul l, hlo_200, hb⟩
  have tangent_size_one_of_height_axioms : Function.Periodic.qParam 1 τ = T ^ l := by
    simp only [h_arg_14208, Function.Periodic.qParam, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    field_simp
  have h_loc_433 : Function.Periodic.qParam 1 (hecke_action (l, 0, 1) τ) = (T ^ l) ^ l := by
    simp only [h_arg_14208, Function.Periodic.qParam, coe_hecke_action h_mem_2201, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    field_simp
    simp
  have h_loc_18040 (b : ℕ) (hb : b < l) :
      Function.Periodic.qParam 1 (hecke_action (1, b, l) τ) = ζ ^ b * T := by
    simp only [h_arg_14208, ζ, Function.Periodic.qParam, coe_hecke_action (h_loc_15134 hb),
      ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    push_cast
    field_simp
    ring
  have six_row_relation_term : disc_evaluation T hT ⟨_, power_series_variable_mem⟩ = T :=
    (has_sum_power_series_eval hT _).unique has_sum_single_one
  have prime_power_residue_family : disc_evaluation T hT ⟨_, hE⟩ = T ^ l * upper_half_plane_value_2 τ :=
    (has_sum_power_series_eval hT _).unique <| has_sum_expand hlo_200 <| by
      simpa [power_series_of_int_coeffs, tangent_size_one_of_height_axioms] using hc τ
  have h_loc_24447 : disc_evaluation T hT ⟨_, h_loc_108⟩ = (T ^ l) ^ l * upper_half_plane_value_2 (hecke_action (l, 0, 1) τ) :=
    (has_sum_power_series_eval hT _).unique <| has_sum_expand hlo_200 <| has_sum_expand hlo_200 <| by
      simpa [power_series_of_int_coeffs, h_loc_433] using hc (hecke_action (l, 0, 1) τ)
  obtain ⟨m, rfl⟩ : ∃ m, l = m + 1 := Nat.exists_eq_add_one.mpr hl.pos
  have parameter_relation_term (b : ℕ) (hb : b < m + 1) :
      disc_evaluation T hT ⟨_, hW b⟩ = T * upper_half_plane_value_2 (hecke_action (1, b, m + 1) τ) := by
    refine (has_sum_power_series_eval hT _).unique ?_
    have := (hc (hecke_action (1, b, m + 1) τ)).mul_left (ζ ^ (b * m))
    rw [h_loc_18040 b hb] at this
    convert this using 1
    · funext n
      have e : n + (m + 1) - 1 = n + m := by omega
      simp only [twisted_coefficient_series, PowerSeries.coeff_mk, e]
      ring
    · rw [show ζ ^ (b * m) * (ζ ^ b * T * upper_half_plane_value_2 (hecke_action (1, b, m + 1) τ)) =
          (ζ ^ (m + 1)) ^ b * (T * upper_half_plane_value_2 (hecke_action (1, b, m + 1) τ)) by ring,
        hprim.pow_eq_one, one_pow, one_mul]
  rw [map_finite_product_expression, six_row_relation_term, prime_power_residue_family, h_loc_24447, prod_prime_representatives hl]
  unfold weighted_polynomial_sum_1
  simp only [Nat.add_sub_cancel]
  have height_bound_prod : ∏ b ∈ Finset.range (m + 1),
      (T ^ (m + 1) * upper_half_plane_value_2 τ - T ^ m * disc_evaluation T hT ⟨_, hW b⟩) =
      (T ^ (m + 1)) ^ (m + 1) *
        ∏ b ∈ Finset.range (m + 1), (upper_half_plane_value_2 τ - upper_half_plane_value_2 (hecke_action (1, b, m + 1) τ)) := by
    calc _ = ∏ b ∈ Finset.range (m + 1),
          T ^ (m + 1) * (upper_half_plane_value_2 τ - upper_half_plane_value_2 (hecke_action (1, b, m + 1) τ)) :=
          Finset.prod_congr rfl fun b hb ↦ by rw [parameter_relation_term b (Finset.mem_range.mp hb)]; ring
      _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  rw [height_bound_prod]
  ring

theorem integral_power_series_specialization (hl : l.Prime) (c : ℕ → ℤ) {ζ : integralClosure ℤ ℂ}
    (hζ : (ζ : ℂ) = Complex.exp (2 * Real.pi * Complex.I / l)) (n : ℕ) :
    PowerSeries.coeff n (weighted_polynomial_sum_1 l PowerSeries.X
        (PowerSeries.expand l hl.ne_zero (power_series_of_int_coeffs _ c))
        (PowerSeries.expand l hl.ne_zero (PowerSeries.expand l hl.ne_zero (power_series_of_int_coeffs _ c)))
        (fun b ↦ twisted_coefficient_series c ζ l b)) ∈ Ideal.span {1 - ζ} := by
  set I := Ideal.span {1 - ζ}
  set π := Ideal.Quotient.mk I
  have h_loc_22146 : π ζ = 1 := by
    rw [← map_one π]
    exact (Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton_self _)).symm
  have h_loc_16046 : (l : integralClosure ℤ ℂ ⧸ I) = 0 := by
    have hsum : ∑ i ∈ Finset.range l, ζ ^ i = 0 := Subtype.ext <| by
      push_cast [hζ]
      exact (Complex.isPrimitiveRoot_exp l hl.ne_zero).geom_sum_eq_zero hl.one_lt
    simpa [π, h_loc_22146] using congrArg π hsum
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← PowerSeries.coeff_map]
  rcases subsingleton_or_nontrivial (integralClosure ℤ ℂ ⧸ I) with hR | hR
  · exact Subsingleton.elim _ _
  have := Fact.mk hl
  have : CharP (integralClosure ℤ ℂ ⧸ I) l := (CharP.charP_iff_prime_eq_zero hl).mpr h_loc_16046
  let ι : ZMod l →+* integralClosure ℤ ℂ ⧸ I := ZMod.castHom (dvd_refl l) _
  have h : PowerSeries.map π (weighted_polynomial_sum_1 l PowerSeries.X
        (PowerSeries.expand l hl.ne_zero (power_series_of_int_coeffs _ c))
        (PowerSeries.expand l hl.ne_zero (PowerSeries.expand l hl.ne_zero (power_series_of_int_coeffs _ c)))
        (fun b ↦ twisted_coefficient_series c ζ l b)) =
      PowerSeries.map ι (weighted_polynomial_sum_1 l PowerSeries.X
        (PowerSeries.expand l hl.ne_zero (power_series_of_int_coeffs _ c))
        (PowerSeries.expand l hl.ne_zero (PowerSeries.expand l hl.ne_zero (power_series_of_int_coeffs _ c)))
        (fun _ ↦ power_series_of_int_coeffs _ c)) := by
    simp only [map_finite_product_expression, PowerSeries.map_expand, PowerSeries.map_X, map_integral_power_series,
      map_twisted_power_series, h_loc_22146, series_at_one]
  rw [h, expanded_power_series_relation hl, map_zero, map_zero]

end Expansion

theorem has_fourier_expansion_hecke_product (hl : l.Prime) :
    ∃ ζ : integralClosure ℤ ℂ, (ζ : ℂ) = Complex.exp (2 * Real.pi * Complex.I / l) ∧
      ∃ c : ℕ → integralClosure ℤ ℂ, (∀ n, c n ∈ Ideal.span {1 - ζ}) ∧
        has_fourier_expansion_1 l (2 * l * l) c fun τ ↦
          (∏ x ∈ hecke_representatives l, (upper_half_plane_value_2 τ - upper_half_plane_value_2 (hecke_action x τ))) +
            (upper_half_plane_value_2 τ ^ l - upper_half_plane_value_2 τ) ^ 2 := by
  obtain ⟨c, -, -, hc⟩ := q_parameter_identity
  have hint : IsIntegral ℤ (Complex.exp (2 * Real.pi * Complex.I / l)) :=
    (Complex.isPrimitiveRoot_exp l hl.ne_zero).isIntegral hl.pos
  let ζ : integralClosure ℤ ℂ := ⟨_, hint⟩
  refine ⟨ζ, rfl, _, integral_power_series_specialization hl c rfl, fun τ ↦ ?_⟩
  convert has_sum_expanded_power_series hl hc τ using 3 with n
  rw [← PowerSeries.coeff_map, map_finite_product_expression]
  simp only [PowerSeries.map_expand, PowerSeries.map_X, map_integral_power_series, map_twisted_power_series]
  rfl

end PolynomialMinor
