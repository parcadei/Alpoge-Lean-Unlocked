import P.SlopeComparisonHypotheses_M58392

noncomputable section

namespace w_arith.SmoothCurve_1

open PolynomialLinearAlgebra_1

namespace absolute_value_field_property_1
open scoped LaurentSeries

variable {F K : Type} [Field F] [Field K] [Algebra F K] {j : K →ₐ[F] F⸨X⸩} {g : ℕ}
  {w : AbsoluteValue F ℝ} {ι : regular_away_from_pole_algebra j →ₐ[F] F⸨X⸩} {μ : F}

theorem smul_eq_cast_mul_vec (c : F) (a : regular_away_from_pole_algebra j) : ι (c • a) = c • ι a := by
  rw [Algebra.smul_def, map_mul, AlgHom.commutes, PolynomialLinearAlgebra_1.Genus_1.laurent_series_smul_eq_mul]

theorem monic_of_monic_specializations (h : local_series_growth g w ι μ) {k : ℕ} (hk : k ∈ Set.Icc (2 * g) (4 * g)) :
    ∃ a : regular_away_from_pole_algebra j, (ι a).order = -(k : ℤ) ∧ (ι a).leadingCoeff = 1 ∧
      ∀ n, w ((ι a).coeff n) ≤ 1 := by
  have key : ∀ f ∈ Submodule.span F (Set.range ι), ∃ a, ι a = f := fun f hf => by
    induction hf using Submodule.span_induction with
    | mem x hx => exact hx
    | zero => exact ⟨0, map_zero ι⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, rfl⟩ := hx
      obtain ⟨b, rfl⟩ := hy
      exact ⟨a + b, map_add ι a b⟩
    | smul c x _ hx =>
      obtain ⟨a, rfl⟩ := hx
      exact ⟨c • a, smul_eq_cast_mul_vec c a⟩
  obtain ⟨f, hf, ord, lead, int⟩ := h.2.2 k hk
  obtain ⟨a, rfl⟩ := key f hf
  exact ⟨a, ord, lead, int⟩

theorem exists_monic_of_pole_order_ge_twice_genus (hg : 0 < g) (h : local_series_growth g w ι μ) {O : ValuationSubring F}
    (B : Subalgebra O.toSubring (regular_away_from_pole_algebra j)) (hB : ∀ f, f ∈ B ↔ ∀ m, w ((ι f).coeff m) ≤ 1) :
    ∀ k : ℕ, 2 * g ≤ k → ∃ a ∈ B, (ι a).order = -(k : ℤ) ∧ (ι a).leadingCoeff = 1 := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    by_cases hk' : k ≤ 4 * g
    · obtain ⟨a, ord, lead, int⟩ := monic_of_monic_specializations h ⟨hk, hk'⟩
      exact ⟨a, (hB a).2 int, ord, lead⟩
    · obtain ⟨a, ha, ord, lead⟩ := ih (k - 2 * g) (by omega) (by omega)
      obtain ⟨b, h_arg_1590, h_arg_6899, int⟩ := monic_of_monic_specializations h (k := 2 * g) ⟨le_rfl, by omega⟩
      refine ⟨a * b, B.mul_mem ha ((hB b).2 int), ?_, ?_⟩
      · rw [map_mul,
          HahnSeries.order_mul_of_ne_zero (by rw [lead, h_arg_6899, one_mul]; exact one_ne_zero),
          ord, h_arg_1590]
        omega
      · rw [map_mul, HahnSeries.leadingCoeff_mul, lead, h_arg_6899, one_mul]

theorem inv_smul_mem_span {O : ValuationSubring F} (B : Subalgebra O.toSubring (regular_away_from_pole_algebra j))
    (hB : ∀ f, f ∈ B ↔ ∀ m, w ((ι f).coeff m) ≤ 1) (c : F) (b : regular_away_from_pole_algebra j)
    (hb : ∀ m, w ((ι b).coeff m) ≤ w c) : c⁻¹ • b ∈ B := by
  rw [hB]
  intro m
  rw [smul_eq_cast_mul_vec, HahnSeries.coeff_smul, smul_eq_mul, map_mul, map_inv₀]
  exact inv_mul_le_one_of_le₀ (hb m) (w.nonneg c)

section
variable {O : ValuationSubring F} {B : Subalgebra O.toSubring (regular_away_from_pole_algebra j)}

def map_abelian_variety_points {R S : Type} [CommRing R] [CommRing S] (ρ : R →+* S) : R⸨X⸩ →+* S⸨X⸩ where
  toFun y := y.map ρ
  map_one' := HahnSeries.map_one ρ.toMonoidWithZeroHom
  map_mul' _ _ := HahnSeries.map_mul ρ.toNonUnitalRingHom
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

theorem map_abelian_points_injective {R S : Type} [CommRing R] [CommRing S] (ρ : R →+* S)
    (h : Function.Injective ρ) : Function.Injective (map_abelian_variety_points ρ) := fun x y e => by
  ext n
  exact h (congrArg (fun z : S⸨X⸩ => z.coeff n) e)

def lift (hO : ∀ a, a ∈ O ↔ w a ≤ 1) (hB : ∀ f, f ∈ B ↔ ∀ m, w ((ι f).coeff m) ≤ 1) (b : B) :
    O⸨X⸩ where
  coeff n := ⟨(ι b.1).coeff n, (hO _).2 ((hB b.1).1 b.2 n)⟩
  isPWO_support' := (ι b.1).isPWO_support.mono fun _ hn h0 => hn (Subtype.ext h0)

variable (hO : ∀ a, a ∈ O ↔ w a ≤ 1) (hB : ∀ f, f ∈ B ↔ ∀ m, w ((ι f).coeff m) ≤ 1)

include hO hB in
theorem map_subtype_lift (b : B) : map_abelian_variety_points O.subtype (lift hO hB b) = ι b.1 := by
  ext n
  rfl

def evaluation_field_hom : B →+* O⸨X⸩ where
  toFun := lift hO hB
  map_one' := map_abelian_points_injective O.subtype Subtype.val_injective (by
    rw [map_subtype_lift, map_one]; exact map_one ι)
  map_mul' a b := map_abelian_points_injective O.subtype Subtype.val_injective (by
    rw [map_mul, map_subtype_lift, map_subtype_lift, map_subtype_lift]; exact map_mul ι a.1 b.1)
  map_zero' := map_abelian_points_injective O.subtype Subtype.val_injective (by
    rw [map_subtype_lift, map_zero]; exact map_zero ι)
  map_add' a b := map_abelian_points_injective O.subtype Subtype.val_injective (by
    rw [map_add, map_subtype_lift, map_subtype_lift, map_subtype_lift]; exact map_add ι a.1 b.1)

def dist_le_of_rare_residue_error : B →+* (IsLocalRing.ResidueField O)⸨X⸩ :=
  (map_abelian_variety_points (IsLocalRing.residue O)).comp (evaluation_field_hom hO hB)

include hO hB in
theorem coeff_residue_series_1 (b : B) (n : ℤ) :
    (dist_le_of_rare_residue_error hO hB b).coeff n = IsLocalRing.residue O ⟨(ι b.1).coeff n, (hO _).2 ((hB b.1).1 b.2 n)⟩ :=
  rfl

end

section
variable {O : ValuationSubring F} {B : Subalgebra O.toSubring (regular_away_from_pole_algebra j)}
  (hO : ∀ a, a ∈ O ↔ w a ≤ 1) (hB : ∀ f, f ∈ B ↔ ∀ m, w ((ι f).coeff m) ≤ 1)

include hO in
theorem mem_maximal_ideal_iff_valuation_lt_one_1 (x : O) : x ∈ IsLocalRing.maximalIdeal O ↔ w x.1 < 1 := by
  have hx : w x.1 ≤ 1 := (hO _).1 x.2
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  constructor
  · intro h
    refine lt_of_le_of_ne hx fun e => h ?_
    have h0 : x.1 ≠ 0 := fun h0 => by rw [h0, map_zero] at e; exact zero_ne_one e
    have hi : x.1⁻¹ ∈ O := (hO _).2 (by rw [map_inv₀, e, inv_one])
    exact IsUnit.of_mul_eq_one (⟨_, hi⟩ : O) (Subtype.ext (mul_inv_cancel₀ h0))
  · rintro h ⟨u, hu⟩
    have e : w (u : O).1 * w (u⁻¹ : Oˣ).1.1 = 1 := by
      rw [← map_mul, ← Subring.coe_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one]
      exact w.map_one
    have h1 : w (u⁻¹ : Oˣ).1.1 ≤ 1 := (hO _).1 (u⁻¹ : Oˣ).1.2
    rw [hu] at e
    have h2 : w x.1 * w (u⁻¹ : Oˣ).1.1 < 1 :=
      lt_of_le_of_lt (mul_le_of_le_one_right (w.nonneg _) h1) h
    exact (ne_of_lt h2) e

include hO hB in
theorem valuation_bound_of_cusp_coeffs (b : B) : dist_le_of_rare_residue_error hO hB b = 0 ↔ ∀ n, w ((ι b.1).coeff n) < 1 := by
  constructor
  · intro h n
    have := congrArg (fun z : (IsLocalRing.ResidueField O)⸨X⸩ => z.coeff n) h
    simp only [coeff_residue_series_1, HahnSeries.coeff_zero] at this
    exact (mem_maximal_ideal_iff_valuation_lt_one_1 hO _).1 ((IsLocalRing.residue_eq_zero_iff _).1 this)
  · intro h
    ext n
    rw [coeff_residue_series_1, HahnSeries.coeff_zero]
    exact (IsLocalRing.residue_eq_zero_iff _).2 ((mem_maximal_ideal_iff_valuation_lt_one_1 hO _).2 (h n))

include hB in
theorem smul_mem_of_projector_data (c : F) (hc : w c ≤ 1) {b : regular_away_from_pole_algebra j} (hb : b ∈ B) : c • b ∈ B := by
  rw [hB] at hb ⊢
  intro m
  rw [smul_eq_cast_mul_vec, HahnSeries.coeff_smul, smul_eq_mul, map_mul]
  exact (mul_le_of_le_one_left (w.nonneg _) hc).trans (hb m)

end

section
variable {O : ValuationSubring F} {B : Subalgebra O.toSubring (regular_away_from_pole_algebra j)}
  (hO : ∀ a, a ∈ O ↔ w a ≤ 1) (hB : ∀ f, f ∈ B ↔ ∀ m, w ((ι f).coeff m) ≤ 1)
  [IsDiscreteValuationRing O] {ϖ : O}

omit [IsDiscreteValuationRing O] in
include hO in
theorem abs_irreducible_lt_one (hϖ : Irreducible ϖ) : w ϖ.1 < 1 :=
  (mem_maximal_ideal_iff_valuation_lt_one_1 hO ϖ).1 ((IsLocalRing.mem_maximalIdeal _).2 hϖ.not_isUnit)

include hO hB in
theorem inv_uniformizer_smul_mem_of_reduction_zero (hϖ : Irreducible ϖ) {b : regular_away_from_pole_algebra j} (hb : b ∈ B)
    (h0 : dist_le_of_rare_residue_error hO hB ⟨b, hb⟩ = 0) : (ϖ.1)⁻¹ • b ∈ B := by
  refine inv_smul_mem_span B hB _ b fun m => ?_
  have hm := (mem_maximal_ideal_iff_valuation_lt_one_1 hO ⟨(ι b).coeff m, (hO _).2 ((hB b).1 hb m)⟩).2
    ((valuation_bound_of_cusp_coeffs hO hB ⟨b, hb⟩).1 h0 m)
  rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).1 hϖ,
    Ideal.mem_span_singleton'] at hm
  obtain ⟨y, hy⟩ := hm
  have e : (ι b).coeff m = y.1 * ϖ.1 := (congrArg Subtype.val hy).symm
  rw [e, map_mul]
  exact mul_le_of_le_one_left (w.nonneg _) ((hO _).1 y.2)

include hO hB in
theorem exists_uniform_clearing_exponent (hϖ : Irreducible ϖ)
    (hlo_136 : Submodule.span F (B : Set (regular_away_from_pole_algebra j)) = ⊤) (a : regular_away_from_pole_algebra j) :
    ∃ m : ℕ, (ϖ.1 ^ m) • a ∈ B := by
  have exists_uniform_valuation_bound_of_is_algebraic : ∀ k : ℕ, w (ϖ.1 ^ k) ≤ 1 := fun k => by
    rw [map_pow]; exact pow_le_one₀ (w.nonneg _) (abs_irreducible_lt_one hO hϖ).le
  have ha : a ∈ Submodule.span F (B : Set (regular_away_from_pole_algebra j)) := hlo_136 ▸ Submodule.mem_top
  induction ha using Submodule.span_induction with
  | mem x hx => exact ⟨0, by rw [pow_zero, one_smul]; exact hx⟩
  | zero => exact ⟨0, by rw [smul_zero]; exact B.zero_mem⟩
  | add x y _ _ hx hy =>
    obtain ⟨m, hm⟩ := hx
    obtain ⟨m', hm'⟩ := hy
    refine ⟨m + m', ?_⟩
    have e : ϖ.1 ^ (m + m') • (x + y) = ϖ.1 ^ m' • (ϖ.1 ^ m • x) + ϖ.1 ^ m • (ϖ.1 ^ m' • y) := by
      rw [smul_add, smul_smul, smul_smul, ← pow_add, ← pow_add, add_comm m' m]
    rw [e]
    exact B.add_mem (smul_mem_of_projector_data hB _ (exists_uniform_valuation_bound_of_is_algebraic _) hm) (smul_mem_of_projector_data hB _ (exists_uniform_valuation_bound_of_is_algebraic _) hm')
  | smul c x _ hx =>
    obtain ⟨m, hm⟩ := hx
    by_cases hc : w c ≤ 1
    · refine ⟨m, ?_⟩
      rw [smul_comm]
      exact smul_mem_of_projector_data hB _ hc hm
    · have c0 : c ≠ 0 := fun e => hc (by rw [e, map_zero]; exact zero_le_one)
      have ci : c⁻¹ ∈ O := (hO _).2 (by
        rw [map_inv₀]; exact inv_le_one_of_one_le₀ (le_of_lt (not_le.1 hc)))
      have h_loc_12627 : (⟨c⁻¹, ci⟩ : O) ≠ 0 := fun e => inv_ne_zero c0 (congrArg Subtype.val e)
      obtain ⟨k, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible h_loc_12627 hϖ
      have hu' : c⁻¹ = (u : O).1 * ϖ.1 ^ k := congrArg Subtype.val hu
      have u0 : (u : O).1 ≠ 0 := fun e => by
        rw [e, zero_mul] at hu'; exact inv_ne_zero c0 hu'
      refine ⟨m + k, ?_⟩
      have e : ϖ.1 ^ (m + k) • (c • x) = ((u : O).1)⁻¹ • (ϖ.1 ^ m • x) := by
        rw [smul_smul, smul_smul]
        congr 1
        have : c = ((u : O).1 * ϖ.1 ^ k)⁻¹ := by rw [← hu', inv_inv]
        have p0 : ϖ.1 ≠ 0 := fun e => hϖ.ne_zero (Subtype.ext e)
        rw [this, pow_add]
        field_simp
      rw [e]
      refine smul_mem_of_projector_data hB _ ?_ hm
      have hu1 : ((u⁻¹ : Oˣ) : O).1 = ((u : O).1)⁻¹ :=
        eq_inv_of_mul_eq_one_left (by
          rw [← Subring.coe_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one]; rfl)
      rw [← hu1]
      exact (hO _).1 ((u⁻¹ : Oˣ) : O).2

include hO hB in
theorem mem_of_mul_mem_residue_ne_zero (hϖ : Irreducible ϖ)
    (hlo_136 : Submodule.span F (B : Set (regular_away_from_pole_algebra j)) = ⊤) {a d : regular_away_from_pole_algebra j} (hd : d ∈ B)
    (has_matrix_derivative_at_ratio : dist_le_of_rare_residue_error hO hB ⟨d, hd⟩ ≠ 0) (eventually_det_norm_controls_sum : a * d ∈ B) : a ∈ B := by
  classical
  have ex := exists_uniform_clearing_exponent hO hB hϖ hlo_136 a
  obtain ⟨m, hm, stable_subspace_of_commuting_span⟩ : ∃ m, ϖ.1 ^ m • a ∈ B ∧ ∀ k < m, ϖ.1 ^ k • a ∉ B :=
    ⟨Nat.find ex, Nat.find_spec ex, fun k hk => Nat.find_min ex hk⟩
  have p0 : ϖ.1 ≠ 0 := fun e => hϖ.ne_zero (Subtype.ext e)
  have exists_uniform_valuation_bound_of_is_algebraic : ∀ k : ℕ, w (ϖ.1 ^ k) ≤ 1 := fun k => by
    rw [map_pow]; exact pow_le_one₀ (w.nonneg _) (abs_irreducible_lt_one hO hϖ).le
  rcases Nat.eq_zero_or_pos m with h | h
  · rw [h, pow_zero, one_smul] at hm
    exact hm
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have analytic_polynomial_condition_of_special_linear : dist_le_of_rare_residue_error hO hB ⟨_, hm⟩ ≠ 0 := by
    intro h0
    have := inv_uniformizer_smul_mem_of_reduction_zero hO hB hϖ hm h0
    rw [smul_smul, pow_succ, mul_comm (ϖ.1 ^ k), ← mul_assoc, inv_mul_cancel₀ p0, one_mul] at this
    exact stable_subspace_of_commuting_span k (by omega) this
  refine absurd ?_ (mul_ne_zero analytic_polynomial_condition_of_special_linear has_matrix_derivative_at_ratio)
  rw [← map_mul]
  have e : (⟨_, hm⟩ * ⟨d, hd⟩ : B) = ⟨ϖ.1 ^ (k + 1) • (a * d), smul_mem_of_projector_data hB _ (exists_uniform_valuation_bound_of_is_algebraic _) eventually_det_norm_controls_sum⟩ :=
    Subtype.ext (smul_mul_assoc _ _ _)
  rw [e, valuation_bound_of_cusp_coeffs]
  intro n
  rw [smul_eq_cast_mul_vec, HahnSeries.coeff_smul, smul_eq_mul, map_mul, map_pow]
  calc w ϖ.1 ^ (k + 1) * w ((ι (a * d)).coeff n) ≤ w ϖ.1 ^ (k + 1) * 1 :=
        mul_le_mul_of_nonneg_left ((hB _).1 eventually_det_norm_controls_sum n) (pow_nonneg (w.nonneg _) _)
    _ < 1 := by
        rw [mul_one]; exact pow_lt_one₀ (w.nonneg _) (abs_irreducible_lt_one hO hϖ) (by omega)

end

section
variable {O : ValuationSubring F} {B : Subalgebra O.toSubring (regular_away_from_pole_algebra j)}
  (hO : ∀ a, a ∈ O ↔ w a ≤ 1) (hB : ∀ f, f ∈ B ↔ ∀ m, w ((ι f).coeff m) ≤ 1)
  [IsDiscreteValuationRing O] {ϖ : O}

omit [IsDiscreteValuationRing O] in
theorem residue_mul_ne_zero {b d : regular_away_from_pole_algebra j} (hb : b ∈ B) (hd : d ∈ B) (analytic_polynomial_condition_of_special_linear : dist_le_of_rare_residue_error hO hB ⟨b, hb⟩ ≠ 0)
    (has_matrix_derivative_at_ratio : dist_le_of_rare_residue_error hO hB ⟨d, hd⟩ ≠ 0) : dist_le_of_rare_residue_error hO hB ⟨b * d, B.mul_mem hb hd⟩ ≠ 0 := by
  change dist_le_of_rare_residue_error hO hB (⟨b, hb⟩ * ⟨d, hd⟩) ≠ 0
  rw [map_mul]
  exact mul_ne_zero analytic_polynomial_condition_of_special_linear has_matrix_derivative_at_ratio

include hO hB in
theorem exists_annihilator_mod_principal (hϖ : Irreducible ϖ) (hι : Function.Injective ι) {b : regular_away_from_pole_algebra j} (hb : b ∈ B)
    (exi_122 : b ≠ 0) : ∃ (k : ℕ) (b' : regular_away_from_pole_algebra j) (hb' : b' ∈ B), dist_le_of_rare_residue_error hO hB ⟨b', hb'⟩ ≠ 0 ∧
      b = ϖ.1 ^ k • b' := by
  classical
  obtain ⟨n, hn⟩ : ∃ n, (ι b).coeff n ≠ 0 := by
    by_contra! h
    exact exi_122 (hι (by rw [map_zero]; ext n; rw [h n, HahnSeries.coeff_zero]))
  have hpos : 0 < w ((ι b).coeff n) := w.pos hn
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hpos (abs_irreducible_lt_one hO hϖ)
  let P : ℕ → Prop := fun k => ∃ b' ∈ B, b = ϖ.1 ^ k • b'
  have bound : ∀ k, P k → k < N := fun k ⟨b', hb', e⟩ => by
    by_contra! hk
    have h1 : w ((ι b).coeff n) ≤ w ϖ.1 ^ k := by
      rw [e, smul_eq_cast_mul_vec, HahnSeries.coeff_smul, smul_eq_mul, map_mul, map_pow]
      exact mul_le_of_le_one_right (pow_nonneg (w.nonneg _) _) ((hB _).1 hb' n)
    have h2 : w ϖ.1 ^ k ≤ w ϖ.1 ^ N :=
      pow_le_pow_of_le_one (w.nonneg _) (abs_irreducible_lt_one hO hϖ).le hk
    exact absurd (h1.trans h2) (not_le.2 hN)
  have P0 : P 0 := ⟨b, hb, by rw [pow_zero, one_smul]⟩
  obtain ⟨b', hb', e⟩ := Nat.findGreatest_spec (P := P) (Nat.zero_le N) P0
  refine ⟨_, b', hb', fun h0 => ?_, e⟩
  have p0 : ϖ.1 ≠ 0 := fun e => hϖ.ne_zero (Subtype.ext e)
  have scaled_corrections_mem_valuation_subring : P (Nat.findGreatest P N + 1) := ⟨_, inv_uniformizer_smul_mem_of_reduction_zero hO hB hϖ hb' h0, by
    rw [smul_smul, pow_succ, mul_assoc, mul_inv_cancel₀ p0, mul_one]; exact e⟩
  have := Nat.le_findGreatest (bound _ scaled_corrections_mem_valuation_subring).le scaled_corrections_mem_valuation_subring
  omega

end

section
variable {O : ValuationSubring F} {B : Subalgebra O.toSubring (regular_away_from_pole_algebra j)}
  (hO : ∀ a, a ∈ O ↔ w a ≤ 1) (hB : ∀ f, f ∈ B ↔ ∀ m, w ((ι f).coeff m) ≤ 1)
  [IsDiscreteValuationRing O] {ϖ : O}

omit [IsDiscreteValuationRing O] in
theorem coe_regular_smul (r : F) (x : regular_away_from_pole_algebra j) :
    ((r • x : regular_away_from_pole_algebra j) : F⸨X⸩) = algebraMap F F⸨X⸩ r * x := by
  rw [Algebra.smul_def]
  rfl

omit [IsDiscreteValuationRing O] in
theorem residue_approximation_one_ne_zero : dist_le_of_rare_residue_error hO hB ⟨1, B.one_mem⟩ ≠ 0 := by
  change dist_le_of_rare_residue_error hO hB 1 ≠ 0
  rw [map_one]
  exact one_ne_zero

def coordinate_vector_and_pair_condition (f : K) : Prop := ∃ (b d : regular_away_from_pole_algebra j) (_ : b ∈ B) (hd : d ∈ B),
  dist_le_of_rare_residue_error hO hB ⟨d, hd⟩ ≠ 0 ∧ j f * d = b

def transported_valuation_subring (hϖ : Irreducible ϖ) (hι : Function.Injective ι)
    (hlo_136 : Submodule.span F (B : Set (regular_away_from_pole_algebra j)) = ⊤)
    (h_loc_19293 : ∀ f : K, ∃ c : K, c ≠ 0 ∧ j c ∈ regular_away_from_pole_algebra j ∧ j (c * f) ∈ regular_away_from_pole_algebra j) :
    ValuationSubring K where
  carrier := {f | coordinate_vector_and_pair_condition hO hB f}
  mul_mem' := by
    rintro f f' ⟨b, d, hb, hd, has_matrix_derivative_at_ratio, e⟩ ⟨b', d', hb', hd', h_le_3240, e'⟩
    refine ⟨b * b', d * d', B.mul_mem hb hb', B.mul_mem hd hd',
      residue_mul_ne_zero hO hB hd hd' has_matrix_derivative_at_ratio h_le_3240, ?_⟩
    simp only [map_mul, MulMemClass.coe_mul]
    rw [← e, ← e']
    ring
  one_mem' := ⟨1, 1, B.one_mem, B.one_mem, residue_approximation_one_ne_zero hO hB, by simp⟩
  add_mem' := by
    rintro f f' ⟨b, d, hb, hd, has_matrix_derivative_at_ratio, e⟩ ⟨b', d', hb', hd', h_le_3240, e'⟩
    refine ⟨b * d' + b' * d, d * d', B.add_mem (B.mul_mem hb hd') (B.mul_mem hb' hd),
      B.mul_mem hd hd', residue_mul_ne_zero hO hB hd hd' has_matrix_derivative_at_ratio h_le_3240, ?_⟩
    simp only [map_add, MulMemClass.coe_mul, AddMemClass.coe_add]
    rw [← e, ← e']
    ring
  zero_mem' := ⟨0, 1, B.zero_mem, B.one_mem, residue_approximation_one_ne_zero hO hB, by simp⟩
  neg_mem' := by
    rintro f ⟨b, d, hb, hd, has_matrix_derivative_at_ratio, e⟩
    refine ⟨-b, d, B.neg_mem hb, hd, has_matrix_derivative_at_ratio, ?_⟩
    simp only [map_neg, NegMemClass.coe_neg]
    rw [← e]
    ring
  mem_or_inv_mem' := by
    intro f
    by_cases pair_eq_code_of_equality : f = 0
    · exact Or.inl ⟨0, 1, B.zero_mem, B.one_mem, residue_approximation_one_ne_zero hO hB, by simp [pair_eq_code_of_equality]⟩
    obtain ⟨c, c0, hc, hcf⟩ := h_loc_19293 f
    have p0 : ϖ.1 ≠ 0 := fun e => hϖ.ne_zero (Subtype.ext e)
    have exists_uniform_valuation_bound_of_is_algebraic : ∀ k : ℕ, w (ϖ.1 ^ k) ≤ 1 := fun k => by
      rw [map_pow]; exact pow_le_one₀ (w.nonneg _) (abs_irreducible_lt_one hO hϖ).le
    have P0 : algebraMap F F⸨X⸩ ϖ.1 ≠ 0 := (map_ne_zero _).2 p0
    have local_automorphy_factor_ne_zero : j f ≠ 0 := (map_ne_zero _).2 pair_eq_code_of_equality
    have h_ne_zero_722 : j c ≠ 0 := (map_ne_zero _).2 c0
    obtain ⟨m₁, h₁⟩ := exists_uniform_clearing_exponent hO hB hϖ hlo_136 ⟨j c, hc⟩
    obtain ⟨m₂, h₂⟩ := exists_uniform_clearing_exponent hO hB hϖ hlo_136 ⟨j (c * f), hcf⟩
    have hd₀ : ϖ.1 ^ (m₂ + m₁) • (⟨j c, hc⟩ : regular_away_from_pole_algebra j) ∈ B := by
      rw [pow_add, ← smul_smul]; exact smul_mem_of_projector_data hB _ (exists_uniform_valuation_bound_of_is_algebraic _) h₁
    have hb₀ : ϖ.1 ^ (m₁ + m₂) • (⟨j (c * f), hcf⟩ : regular_away_from_pole_algebra j) ∈ B := by
      rw [pow_add, ← smul_smul]; exact smul_mem_of_projector_data hB _ (exists_uniform_valuation_bound_of_is_algebraic _) h₂
    have h_loc_21842 : ϖ.1 ^ (m₂ + m₁) • (⟨j c, hc⟩ : regular_away_from_pole_algebra j) ≠ 0 := fun e => by
      have := congrArg Subtype.val e
      rw [coe_regular_smul] at this
      exact mul_ne_zero ((map_ne_zero _).2 (pow_ne_zero _ p0)) h_ne_zero_722 this
    have h_loc_18996 : ϖ.1 ^ (m₁ + m₂) • (⟨j (c * f), hcf⟩ : regular_away_from_pole_algebra j) ≠ 0 := fun e => by
      have := congrArg Subtype.val e
      rw [coe_regular_smul] at this
      exact mul_ne_zero ((map_ne_zero _).2 (pow_ne_zero _ p0))
        ((map_ne_zero _).2 (mul_ne_zero c0 pair_eq_code_of_equality)) this
    obtain ⟨k, d', hd', h_le_4058, exists_valuation_witnesses⟩ := exists_annihilator_mod_principal hO hB hϖ hι hd₀ h_loc_21842
    obtain ⟨l, b', hb', h_ne_zero_1146, antilinear_part_eq⟩ := exists_annihilator_mod_principal hO hB hϖ hι hb₀ h_loc_18996
    have h_loc_8633 := congrArg Subtype.val exists_valuation_witnesses
    have eb' := congrArg Subtype.val antilinear_part_eq
    rw [coe_regular_smul, coe_regular_smul] at h_loc_8633 eb'
    simp only [map_pow] at h_loc_8633 eb'
    have E : j f * ((algebraMap F F⸨X⸩ ϖ.1) ^ k * d') = (algebraMap F F⸨X⸩ ϖ.1) ^ l * b' := by
      rw [← h_loc_8633, ← eb', add_comm m₂ m₁, map_mul]
      ring
    rcases le_or_gt k l with exists_compatible_local_transform | exists_compatible_local_transform
    · obtain ⟨t, rfl⟩ : ∃ t, l = k + t := ⟨l - k, by omega⟩
      refine Or.inl ⟨ϖ.1 ^ t • b', d', smul_mem_of_projector_data hB _ (exists_uniform_valuation_bound_of_is_algebraic _) hb', hd', h_le_4058, ?_⟩
      rw [coe_regular_smul, map_pow]
      apply mul_left_cancel₀ (pow_ne_zero k P0)
      rw [pow_add] at E
      linear_combination E
    · obtain ⟨t, rfl⟩ : ∃ t, k = l + t := ⟨k - l, by omega⟩
      refine Or.inr ⟨ϖ.1 ^ t • d', b', smul_mem_of_projector_data hB _ (exists_uniform_valuation_bound_of_is_algebraic _) hd', hb', h_ne_zero_1146, ?_⟩
      rw [coe_regular_smul, map_pow, map_inv₀, inv_mul_eq_iff_eq_mul₀ local_automorphy_factor_ne_zero]
      apply mul_left_cancel₀ (pow_ne_zero l P0)
      rw [pow_add] at E
      linear_combination -E

include hO hB in
theorem regular_preimage_mem (hϖ : Irreducible ϖ) (hι : Function.Injective ι)
    (hlo_136 : Submodule.span F (B : Set (regular_away_from_pole_algebra j)) = ⊤)
    (h_loc_19293 : ∀ f : K, ∃ c : K, c ≠ 0 ∧ j c ∈ regular_away_from_pole_algebra j ∧ j (c * f) ∈ regular_away_from_pole_algebra j)
    (f : K) (a : regular_away_from_pole_algebra j) (e : j f = a) : a ∈ B ↔ f ∈ transported_valuation_subring hO hB hϖ hι hlo_136 h_loc_19293 := by
  constructor
  · intro ha
    exact ⟨a, 1, ha, B.one_mem, residue_approximation_one_ne_zero hO hB, by simp [e]⟩
  · rintro ⟨b, d, hb, hd, has_matrix_derivative_at_ratio, e'⟩
    refine mem_of_mul_mem_residue_ne_zero hO hB hϖ hlo_136 hd has_matrix_derivative_at_ratio ?_
    have : a * d = b := Subtype.ext (by rw [MulMemClass.coe_mul, ← e, e'])
    rw [this]
    exact hb

omit [IsDiscreteValuationRing O] in
include hB in
theorem algebra_map_mem_iff_valuation_le_one (c : F) : algebraMap F (regular_away_from_pole_algebra j) c ∈ B ↔ w c ≤ 1 := by
  rw [hB, ι.commutes, PolynomialLinearAlgebra_1.Genus_1.algebra_map_eq_single_zero_3]
  constructor
  · intro h
    simpa using h 0
  · intro h m
    by_cases hm : m = 0
    · subst hm; simpa using h
    · rw [HahnSeries.coeff_single_of_ne hm, map_zero]
      exact zero_le_one

include hO hB in
theorem constants_mem_submodule (hϖ : Irreducible ϖ) (hι : Function.Injective ι)
    (hlo_136 : Submodule.span F (B : Set (regular_away_from_pole_algebra j)) = ⊤)
    (h_loc_19293 : ∀ f : K, ∃ c : K, c ≠ 0 ∧ j c ∈ regular_away_from_pole_algebra j ∧ j (c * f) ∈ regular_away_from_pole_algebra j) (c : F) :
    algebraMap F K c ∈ transported_valuation_subring hO hB hϖ hι hlo_136 h_loc_19293 ↔ w c ≤ 1 := by
  rw [← regular_preimage_mem hO hB hϖ hι hlo_136 h_loc_19293 _ (algebraMap F (regular_away_from_pole_algebra j) c)
    (j.commutes c), algebra_map_mem_iff_valuation_le_one hB]

end

section
open IsLocalRing
variable {O : ValuationSubring F} {B : Subalgebra O.toSubring (regular_away_from_pole_algebra j)}
  (hO : ∀ a, a ∈ O ↔ w a ≤ 1) (hB : ∀ f, f ∈ B ↔ ∀ m, w ((ι f).coeff m) ≤ 1)

include hO hB in
theorem residue_expansion_of_constant (c : O) (hc : algebraMap F (regular_away_from_pole_algebra j) c.1 ∈ B) :
    dist_le_of_rare_residue_error hO hB ⟨_, hc⟩ = algebraMap (ResidueField O) (ResidueField O)⸨X⸩ (residue O c) := by
  have e : ∀ n, (ι (algebraMap F (regular_away_from_pole_algebra j) c.1)).coeff n = (HahnSeries.single 0 c.1).coeff n :=
    fun n => by rw [ι.commutes, PolynomialLinearAlgebra_1.Genus_1.algebra_map_eq_single_zero_3]
  rw [PolynomialLinearAlgebra_1.Genus_1.algebra_map_eq_single_zero_3]
  ext n
  rw [coeff_residue_series_1]
  by_cases hn : n = 0
  · subst hn
    rw [HahnSeries.coeff_single_same]
    exact congrArg (residue O) (Subtype.ext (by
      show (ι (algebraMap F _ c.1)).coeff 0 = c.1
      rw [e, HahnSeries.coeff_single_same]))
  · rw [HahnSeries.coeff_single_of_ne hn]
    refine (congrArg (residue O) (Subtype.ext ?_)).trans (map_zero _)
    show (ι (algebraMap F _ c.1)).coeff n = 0
    rw [e, HahnSeries.coeff_single_of_ne hn]

def residue_series_subalgebra : Subalgebra (ResidueField O) (ResidueField O)⸨X⸩ where
  toSubsemiring := (dist_le_of_rare_residue_error hO hB).rangeS
  algebraMap_mem' c := by
    obtain ⟨c, rfl⟩ := residue_surjective c
    exact ⟨⟨_, (algebra_map_mem_iff_valuation_le_one hB c.1).2 ((hO _).1 c.2)⟩, residue_expansion_of_constant hO hB c _⟩

def residue_intermediate_field : IntermediateField (ResidueField O) (ResidueField O)⸨X⸩ :=
  IntermediateField.adjoin (ResidueField O) (Set.range (dist_le_of_rare_residue_error hO hB))

instance residue_field_algebra : Algebra (ResidueField O) (residue_intermediate_field hO hB) :=
  (residue_intermediate_field hO hB).algebra

open Classical in
def residue_laurent_expansion (f : K) : (ResidueField O)⸨X⸩ :=
  if h : coordinate_vector_and_pair_condition hO hB f then
    dist_le_of_rare_residue_error hO hB ⟨h.choose, h.choose_spec.choose_spec.choose⟩ /
      dist_le_of_rare_residue_error hO hB ⟨h.choose_spec.choose, h.choose_spec.choose_spec.choose_spec.choose⟩
  else 0

theorem specialize_of_mul_eq {f : K} {b d : regular_away_from_pole_algebra j} (hb : b ∈ B) (hd : d ∈ B)
    (has_matrix_derivative_at_ratio : dist_le_of_rare_residue_error hO hB ⟨d, hd⟩ ≠ 0) (e : j f * d = b) :
    residue_laurent_expansion hO hB f = dist_le_of_rare_residue_error hO hB ⟨b, hb⟩ / dist_le_of_rare_residue_error hO hB ⟨d, hd⟩ := by
  have h : coordinate_vector_and_pair_condition hO hB f := ⟨b, d, hb, hd, has_matrix_derivative_at_ratio, e⟩
  rw [residue_laurent_expansion, dif_pos h]
  obtain ⟨hb₁, hd₁, h_arg_4363, e₁⟩ := h.choose_spec.choose_spec
  rw [div_eq_div_iff h_arg_4363 has_matrix_derivative_at_ratio, ← map_mul, ← map_mul]
  congr 1
  apply Subtype.ext
  change h.choose * d = b * h.choose_spec.choose
  apply Subtype.ext
  rw [MulMemClass.coe_mul, MulMemClass.coe_mul]
  linear_combination (-(d : F⸨X⸩)) * e₁ + ((h.choose_spec.choose : regular_away_from_pole_algebra j) : F⸨X⸩) * e

theorem residue_series_mul {b d : regular_away_from_pole_algebra j} (hb : b ∈ B) (hd : d ∈ B) :
    dist_le_of_rare_residue_error hO hB ⟨b * d, B.mul_mem hb hd⟩ = dist_le_of_rare_residue_error hO hB ⟨b, hb⟩ * dist_le_of_rare_residue_error hO hB ⟨d, hd⟩ := by
  exact (dist_le_of_rare_residue_error hO hB).map_mul ⟨b, hb⟩ ⟨d, hd⟩

theorem residue_map_add {b d : regular_away_from_pole_algebra j} (hb : b ∈ B) (hd : d ∈ B) :
    dist_le_of_rare_residue_error hO hB ⟨b + d, B.add_mem hb hd⟩ = dist_le_of_rare_residue_error hO hB ⟨b, hb⟩ + dist_le_of_rare_residue_error hO hB ⟨d, hd⟩ := by
  exact (dist_le_of_rare_residue_error hO hB).map_add ⟨b, hb⟩ ⟨d, hd⟩

theorem residue_map_zero : dist_le_of_rare_residue_error hO hB ⟨0, B.zero_mem⟩ = 0 := map_zero _

theorem reduction_one : dist_le_of_rare_residue_error hO hB ⟨1, B.one_mem⟩ = 1 := map_one _

variable [IsDiscreteValuationRing O] {ϖ : O}

def valuation_model_of_spanning_family (hϖ : Irreducible ϖ) (hι : Function.Injective ι)
    (hlo_136 : Submodule.span F (B : Set (regular_away_from_pole_algebra j)) = ⊤)
    (h_loc_19293 : ∀ f : K, ∃ c : K, c ≠ 0 ∧ j c ∈ regular_away_from_pole_algebra j ∧ j (c * f) ∈ regular_away_from_pole_algebra j) :
    transported_valuation_subring hO hB hϖ hι hlo_136 h_loc_19293 →+* residue_intermediate_field hO hB where
  toFun f := ⟨residue_laurent_expansion hO hB f.1, by
    obtain ⟨b, d, hb, hd, has_matrix_derivative_at_ratio, e⟩ := f.2
    rw [specialize_of_mul_eq hO hB hb hd has_matrix_derivative_at_ratio e]
    exact div_mem (IntermediateField.subset_adjoin _ _ ⟨_, rfl⟩)
      (IntermediateField.subset_adjoin _ _ ⟨_, rfl⟩)⟩
  map_one' := Subtype.ext (by
    change residue_laurent_expansion hO hB 1 = 1
    rw [specialize_of_mul_eq hO hB B.one_mem B.one_mem (residue_approximation_one_ne_zero hO hB) (by simp), reduction_one, div_one])
  map_mul' f f' := Subtype.ext (by
    obtain ⟨b, d, hb, hd, has_matrix_derivative_at_ratio, e⟩ := f.2
    obtain ⟨b', d', hb', hd', h_le_3240, e'⟩ := f'.2
    change residue_laurent_expansion hO hB (f.1 * f'.1) = residue_laurent_expansion hO hB f.1 * residue_laurent_expansion hO hB f'.1
    rw [specialize_of_mul_eq hO hB hb hd has_matrix_derivative_at_ratio e, specialize_of_mul_eq hO hB hb' hd' h_le_3240 e',
      specialize_of_mul_eq hO hB (B.mul_mem hb hb') (B.mul_mem hd hd') (residue_mul_ne_zero hO hB hd hd' has_matrix_derivative_at_ratio h_le_3240)
        (by rw [map_mul, MulMemClass.coe_mul, MulMemClass.coe_mul, ← e, ← e']; ring),
      residue_series_mul hO hB hb hb', residue_series_mul hO hB hd hd', div_mul_div_comm])
  map_zero' := Subtype.ext (by
    change residue_laurent_expansion hO hB 0 = 0
    rw [specialize_of_mul_eq hO hB B.zero_mem B.one_mem (residue_approximation_one_ne_zero hO hB) (by simp), residue_map_zero, zero_div])
  map_add' f f' := Subtype.ext (by
    obtain ⟨b, d, hb, hd, has_matrix_derivative_at_ratio, e⟩ := f.2
    obtain ⟨b', d', hb', hd', h_le_3240, e'⟩ := f'.2
    change residue_laurent_expansion hO hB (f.1 + f'.1) = residue_laurent_expansion hO hB f.1 + residue_laurent_expansion hO hB f'.1
    rw [specialize_of_mul_eq hO hB hb hd has_matrix_derivative_at_ratio e, specialize_of_mul_eq hO hB hb' hd' h_le_3240 e',
      specialize_of_mul_eq hO hB (B.add_mem (B.mul_mem hb hd') (B.mul_mem hb' hd)) (B.mul_mem hd hd')
        (residue_mul_ne_zero hO hB hd hd' has_matrix_derivative_at_ratio h_le_3240)
        (by rw [map_add, AddMemClass.coe_add, MulMemClass.coe_mul, MulMemClass.coe_mul,
          MulMemClass.coe_mul, ← e, ← e']; ring),
      residue_map_add hO hB (B.mul_mem hb hd') (B.mul_mem hb' hd), residue_series_mul hO hB hb hd',
      residue_series_mul hO hB hb' hd, residue_series_mul hO hB hd hd', div_add_div _ _ has_matrix_derivative_at_ratio h_le_3240,
      mul_comm (dist_le_of_rare_residue_error hO hB ⟨d, hd⟩) (dist_le_of_rare_residue_error hO hB ⟨b', hb'⟩)])

omit [IsDiscreteValuationRing O] in
include hO hB in
theorem exists_residue_fraction_or_zero (x : (ResidueField O)⸨X⸩) : x ∈ residue_intermediate_field hO hB ↔
    ∃ b d : B, dist_le_of_rare_residue_error hO hB d ≠ 0 ∧ x = dist_le_of_rare_residue_error hO hB b / dist_le_of_rare_residue_error hO hB d ∨ x = 0 := by
  constructor
  · intro hx
    obtain ⟨r, hr, s, hs, e⟩ := IntermediateField.mem_adjoin_iff_div.1 hx
    have le : Algebra.adjoin (ResidueField O) (Set.range (dist_le_of_rare_residue_error hO hB)) ≤ residue_series_subalgebra hO hB :=
      Algebra.adjoin_le fun _ h => h
    obtain ⟨b, rfl⟩ := le hr
    obtain ⟨d, rfl⟩ := le hs
    by_cases hd : dist_le_of_rare_residue_error hO hB d = 0
    · exact ⟨b, d, Or.inr (by rw [e, hd, div_zero])⟩
    · exact ⟨b, d, Or.inl ⟨hd, e⟩⟩
  · rintro ⟨b, d, (⟨-, rfl⟩ | rfl)⟩
    · exact div_mem (IntermediateField.subset_adjoin _ _ ⟨_, rfl⟩)
        (IntermediateField.subset_adjoin _ _ ⟨_, rfl⟩)
    · exact zero_mem _

omit [IsDiscreteValuationRing O] in
include hO hB in
theorem reduction_preserves_order_and_leading_coeff {b : B} (h1 : (ι b.1).leadingCoeff = 1) :
    (dist_le_of_rare_residue_error hO hB b).order = (ι b.1).order ∧ (dist_le_of_rare_residue_error hO hB b).coeff (ι b.1).order = 1 := by
  have c1 : (dist_le_of_rare_residue_error hO hB b).coeff (ι b.1).order = 1 := by
    rw [coeff_residue_series_1]
    have : (⟨(ι b.1).coeff (ι b.1).order, (hO _).2 ((hB b.1).1 b.2 _)⟩ : O) = 1 :=
      Subtype.ext (by rw [HahnSeries.leadingCoeff_eq] at h1; exact h1)
    rw [this, map_one]
  refine ⟨le_antisymm (HahnSeries.order_le_of_coeff_ne_zero (by rw [c1]; exact one_ne_zero)) ?_, c1⟩
  have tendsto_inv_pow_at_top_zero : dist_le_of_rare_residue_error hO hB b ≠ 0 := fun e => by
    rw [e, HahnSeries.coeff_zero] at c1; exact zero_ne_one c1
  apply HahnSeries.order_le_of_coeff_ne_zero
  intro e
  have := mt HahnSeries.coeff_order_eq_zero.1 tendsto_inv_pow_at_top_zero
  rw [coeff_residue_series_1] at this
  apply this
  have : (⟨(ι b.1).coeff (dist_le_of_rare_residue_error hO hB b).order, (hO _).2 ((hB b.1).1 b.2 _)⟩ : O) = 0 :=
    Subtype.ext e
  rw [this, map_zero]

variable (hϖ : Irreducible ϖ) (hι : Function.Injective ι)
  (hlo_136 : Submodule.span F (B : Set (regular_away_from_pole_algebra j)) = ⊤)
  (h_loc_19293 : ∀ f : K, ∃ c : K, c ≠ 0 ∧ j c ∈ regular_away_from_pole_algebra j ∧ j (c * f) ∈ regular_away_from_pole_algebra j)

include hϖ hι hlo_136 h_loc_19293 in
theorem residue_series_coe {f : K} {a : regular_away_from_pole_algebra j} (ha : a ∈ B) (e : j f = a)
    (hf : f ∈ transported_valuation_subring hO hB hϖ hι hlo_136 h_loc_19293) :
    ((valuation_model_of_spanning_family hO hB hϖ hι hlo_136 h_loc_19293 ⟨f, hf⟩ : residue_intermediate_field hO hB) : (ResidueField O)⸨X⸩) =
      dist_le_of_rare_residue_error hO hB ⟨a, ha⟩ := by
  change residue_laurent_expansion hO hB f = _
  rw [specialize_of_mul_eq hO hB ha B.one_mem (residue_approximation_one_ne_zero hO hB) (by simp [e]), reduction_one, div_one]

include hϖ hι hlo_136 h_loc_19293 in
theorem surjective_of_matrix_right_inverse (hreg : ∀ y : regular_away_from_pole_algebra j, ∃ f : K, j f = y) :
    Function.Surjective (valuation_model_of_spanning_family hO hB hϖ hι hlo_136 h_loc_19293) := by
  rintro ⟨x, hx⟩
  obtain ⟨b, d, h | rfl⟩ := (exists_residue_fraction_or_zero hO hB x).1 hx
  · obtain ⟨has_matrix_derivative_at_ratio, rfl⟩ := h
    obtain ⟨fb, antilinear_part_eq⟩ := hreg b.1
    obtain ⟨fd, exists_valuation_witnesses⟩ := hreg d.1
    have d0 : (d.1 : F⸨X⸩) ≠ 0 := fun e0 => has_matrix_derivative_at_ratio (by
      have : d = 0 := Subtype.ext (Subtype.ext e0)
      rw [this, map_zero])
    have e : j (fb / fd) * d.1 = b.1 := by
      rw [map_div₀, antilinear_part_eq, exists_valuation_witnesses, div_mul_cancel₀ _ d0]
    have hf : fb / fd ∈ transported_valuation_subring hO hB hϖ hι hlo_136 h_loc_19293 := ⟨b.1, d.1, b.2, d.2, has_matrix_derivative_at_ratio, e⟩
    refine ⟨⟨_, hf⟩, Subtype.ext ?_⟩
    change residue_laurent_expansion hO hB (fb / fd) = _
    rw [specialize_of_mul_eq hO hB b.2 d.2 has_matrix_derivative_at_ratio e]
  · exact ⟨0, Subtype.ext (by rw [map_zero]; rfl)⟩

include hϖ hι hlo_136 h_loc_19293 in
theorem residue_constants_eq_range :
    valuation_model_of_spanning_family hO hB hϖ hι hlo_136 h_loc_19293 '' {f | f.1 ∈ (algebraMap F K).range} =
      (algebraMap (ResidueField O) (residue_intermediate_field hO hB)).range := by
  ext x
  constructor
  · rintro ⟨⟨f, hf⟩, ⟨c, rfl⟩, rfl⟩
    have hc : w c ≤ 1 := (constants_mem_submodule hO hB hϖ hι hlo_136 h_loc_19293 c).1 hf
    refine ⟨residue O ⟨c, (hO c).2 hc⟩, Subtype.ext ?_⟩
    rw [residue_series_coe hO hB hϖ hι hlo_136 h_loc_19293 ((algebra_map_mem_iff_valuation_le_one hB c).2 hc) (j.commutes c) hf,
      residue_expansion_of_constant hO hB ⟨c, (hO c).2 hc⟩]
    rfl
  · rintro ⟨r, rfl⟩
    obtain ⟨c, rfl⟩ := residue_surjective r
    have hc : w c.1 ≤ 1 := (hO _).1 c.2
    have hf := (constants_mem_submodule hO hB hϖ hι hlo_136 h_loc_19293 c.1).2 hc
    refine ⟨⟨_, hf⟩, ⟨c.1, rfl⟩, Subtype.ext ?_⟩
    rw [residue_series_coe hO hB hϖ hι hlo_136 h_loc_19293 ((algebra_map_mem_iff_valuation_le_one hB c.1).2 hc) (j.commutes _) hf,
      residue_expansion_of_constant hO hB c]
    rfl

omit [IsDiscreteValuationRing O] in
include hO hB in
theorem residue_field_valuation_condition :
    Field.IntegralFieldExtensions_1.laurent_series_embedding_condition (residue_intermediate_field hO hB).val (residue_series_subalgebra hO hB) := by
  refine ⟨fun y hy => ⟨⟨y, IntermediateField.subset_adjoin _ _ hy⟩, rfl⟩, fun f => ?_⟩
  obtain ⟨b, d, h | h⟩ := (exists_residue_fraction_or_zero hO hB f.1).1 f.2
  · obtain ⟨has_matrix_derivative_at_ratio, e⟩ := h
    refine ⟨dist_le_of_rare_residue_error hO hB d, ⟨d, rfl⟩, has_matrix_derivative_at_ratio, ?_⟩
    change dist_le_of_rare_residue_error hO hB d * f.1 ∈ residue_series_subalgebra hO hB
    rw [e, mul_div_cancel₀ _ has_matrix_derivative_at_ratio]
    exact ⟨b, rfl⟩
  · refine ⟨1, (residue_series_subalgebra hO hB).one_mem, one_ne_zero, ?_⟩
    change 1 * f.1 ∈ residue_series_subalgebra hO hB
    rw [h, mul_zero]
    exact (residue_series_subalgebra hO hB).zero_mem

end

section
open IsLocalRing

set_option maxHeartbeats 800000 in
theorem slope_comparison_of_single_place [NumberField F] (before : SlopeComparisonHypotheses) (single : bounded_sum_absolute_value_extension_condition)
    {O : ValuationSubring F}
    {B : Subalgebra O.toSubring (regular_away_from_pole_algebra j)} (hO : ∀ a, a ∈ O ↔ w a ≤ 1)
    (hB : ∀ f, f ∈ B ↔ ∀ m, w ((ι f).coeff m) ≤ 1) [IsDiscreteValuationRing O]
    [Finite (ResidueField O)] (hg : 0 < g) (hgen : rational_bivariate_degree_condition F K g) (ht : ∃ t, (j t).order = 1)
    (h : local_series_growth g w ι μ) (hlo_136 : Submodule.span F (B : Set (regular_away_from_pole_algebra j)) = ⊤)
    (card_mul_error_le : DifferentialExactness.laurent_subalgebra_condition g (residue_series_subalgebra hO hB)) (normal : IsIntegrallyClosed (residue_series_subalgebra hO hB)) :
    ∃ (V : ValuationSubring K) (φ : V), laurent_embedding_bound g w j φ ∧
      ∀ f (a : regular_away_from_pole_algebra j), j f = a.1 → (a ∈ B ↔ f ∈ V) := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have pl := before.absolute_value_extension_laws F K g j hgen ht
  have gp := before.card_mul_error_le F K g j hgen ht
  have hreg : ∀ y : regular_away_from_pole_algebra j, ∃ f : K, j f = y := fun y => by
    obtain ⟨f, -, e⟩ := (pl.1 y).1 y.2
    exact ⟨f, e⟩
  have h_loc_19293 : ∀ f : K, ∃ c : K, c ≠ 0 ∧ j c ∈ regular_away_from_pole_algebra j ∧ j (c * f) ∈ regular_away_from_pole_algebra j :=
    fun f => by
    obtain ⟨c, c0, hc, hcf⟩ := gp.2.2 f
    exact ⟨c, c0, (pl.1 _).2 ⟨c, hc, rfl⟩, (pl.1 _).2 ⟨_, hcf, rfl⟩⟩
  have hι : Function.Injective ι := by
    intro x y e
    by_contra eva_108
    have z : ι (x - y) = 0 := by rw [map_sub, e, sub_self]
    have lead := (h.2.1 (x - y)).2
    rw [z, HahnSeries.leadingCoeff_zero] at lead
    have hxy : (x - y).1 ≠ 0 := fun e0 => eva_108 (sub_eq_zero.1 (Subtype.ext e0))
    exact mul_ne_zero (zpow_ne_zero _ h.1)
      ((map_ne_zero _).2 (HahnSeries.leadingCoeff_ne_zero.2 hxy)) lead.symm
  obtain ⟨a, ha, ord, lead⟩ := exists_monic_of_pole_order_ge_twice_genus hg h B hB (2 * g) le_rfl
  obtain ⟨base_change_morphism, hoff, h_arg_3752⟩ := (pl.1 a.1).1 a.2
  have hφ : base_change_morphism ∈ transported_valuation_subring hO hB hϖ hι hlo_136 h_loc_19293 :=
    (regular_preimage_mem hO hB hϖ hι hlo_136 h_loc_19293 base_change_morphism a h_arg_3752).1 ha
  have h_loc_11920 : (j base_change_morphism).order = -((2 * g : ℕ) : ℤ) := by
    rw [h_arg_3752, ← (h.2.1 a).1, ord]
  refine ⟨transported_valuation_subring hO hB hϖ hι hlo_136 h_loc_19293, ⟨base_change_morphism, hφ⟩, ⟨?_, hoff, by rw [h_loc_11920]; omega⟩,
    fun f a' e => regular_preimage_mem hO hB hϖ hι hlo_136 h_loc_19293 f a' e⟩
  have R := before.integer_matrix_condition_3 (ResidueField O) (residue_intermediate_field hO hB) g (residue_intermediate_field hO hB).val
    (residue_series_subalgebra hO hB) card_mul_error_le normal (residue_field_valuation_condition hO hB)
  have h_loc_24581 := residue_series_coe hO hB hϖ hι hlo_136 h_loc_19293 ha h_arg_3752 hφ
  have h_loc_4510 : ((residue_intermediate_field hO hB).val (valuation_model_of_spanning_family hO hB hϖ hι hlo_136 h_loc_19293 ⟨base_change_morphism, hφ⟩)).order =
      -((2 * g : ℕ) : ℤ) := by
    change ((valuation_model_of_spanning_family hO hB hϖ hι hlo_136 h_loc_19293 ⟨base_change_morphism, hφ⟩ : residue_intermediate_field hO hB) :
      (ResidueField O)⸨X⸩).order = _
    rw [h_loc_24581, (reduction_preserves_order_and_leading_coeff hO hB (b := ⟨a, ha⟩) lead).1, ord]
  have determinant_equations_of_special_linear := before.absolute_value_extension_laws (ResidueField O) (residue_intermediate_field hO hB) g (residue_intermediate_field hO hB).val R.1 R.2.1
  have h_ne_zero_723 : Field.regular_at_laurent_place (residue_intermediate_field hO hB).val (valuation_model_of_spanning_family hO hB hϖ hι hlo_136 h_loc_19293 ⟨base_change_morphism, hφ⟩) := by
    have mem : (residue_intermediate_field hO hB).val (valuation_model_of_spanning_family hO hB hϖ hι hlo_136 h_loc_19293 ⟨base_change_morphism, hφ⟩) ∈
        regular_away_from_pole_algebra (residue_intermediate_field hO hB).val := by
      rw [R.2.2]
      change ((valuation_model_of_spanning_family hO hB hϖ hι hlo_136 h_loc_19293 ⟨base_change_morphism, hφ⟩ : residue_intermediate_field hO hB) :
        (ResidueField O)⸨X⸩) ∈ residue_series_subalgebra hO hB
      rw [h_loc_24581]
      exact ⟨_, rfl⟩
    obtain ⟨f', hf', e'⟩ := (determinant_equations_of_special_linear.1 _).1 mem
    rwa [show f' = valuation_model_of_spanning_family hO hB hϖ hι hlo_136 h_loc_19293 ⟨base_change_morphism, hφ⟩ from Subtype.ext e'] at hf'
  have s1 := single F K g j hgen ht base_change_morphism (2 * g) hoff h_loc_11920 (by omega)
  have s2 := single (ResidueField O) (residue_intermediate_field hO hB) g (residue_intermediate_field hO hB).val R.1 R.2.1 _ (2 * g)
    h_ne_zero_723 h_loc_4510 (by omega)
  refine ⟨ResidueField O, residue_intermediate_field hO hB, inferInstance, inferInstance, inferInstance,
    valuation_model_of_spanning_family hO hB hϖ hι hlo_136 h_loc_19293, fun c => constants_mem_submodule hO hB hϖ hι hlo_136 h_loc_19293 c,
    surjective_of_matrix_right_inverse hO hB hϖ hι hlo_136 h_loc_19293 hreg, residue_constants_eq_range hO hB hϖ hι hlo_136 h_loc_19293, R.1,
    ?_, s2.2.1.trans s1.2.1.symm⟩
  rintro ⟨c, hc⟩
  have e1 := congrArg (fun x : residue_intermediate_field hO hB => (x : (ResidueField O)⸨X⸩).order) hc
  rw [h_loc_24581, (reduction_preserves_order_and_leading_coeff hO hB (b := ⟨a, ha⟩) lead).1, ord] at e1
  change (algebraMap (ResidueField O) (ResidueField O)⸨X⸩ c).order = _ at e1
  rw [PolynomialLinearAlgebra_1.Genus_1.algebra_map_eq_single_zero_3] at e1
  by_cases c0 : c = 0
  · rw [c0, HahnSeries.single_eq_zero, HahnSeries.order_zero] at e1
    omega
  · rw [HahnSeries.order_single c0] at e1
    omega

end

section
open IsLocalRing Genus_1

set_option maxHeartbeats 800000 in
theorem exists_eventual_residue_bound [NumberField F] (before : SlopeComparisonHypotheses) {O : ValuationSubring F}
    {B : Subalgebra O.toSubring (regular_away_from_pole_algebra j)} (hO : ∀ a, a ∈ O ↔ w a ≤ 1)
    (hB : ∀ f, f ∈ B ↔ ∀ m, w ((ι f).coeff m) ≤ 1) [IsDiscreteValuationRing O] (hg : 0 < g)
    (hgen : rational_bivariate_degree_condition F K g) (ht : ∃ t, (j t).order = 1) (h : local_series_growth g w ι μ)
    (hlo_136 : Submodule.span F (B : Set (regular_away_from_pole_algebra j)) = ⊤) :
    ∃ D : FixedPairDecomposition O.toSubring g, D.theta_value_entry_nonvanishing ∧ (D.map (algebraMap O.toSubring F)).ring = ι.range := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have gp := before.card_mul_error_le F K g j hgen ht
  have hA : DifferentialExactness.laurent_subalgebra_condition g ι.range := by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨x, rfl⟩
      change (ι x).order ≤ 0
      rw [(h.2.1 x).1]
      exact gp.1.1 x.1 x.2
    · have : {k : ℕ | ∀ f ∈ ι.range, f.order ≠ -(k : ℤ)} =
          {k : ℕ | ∀ f ∈ regular_away_from_pole_algebra j, f.order ≠ -(k : ℤ)} := by
        ext k
        constructor
        · intro H f hf
          have := H (ι ⟨f, hf⟩) ⟨_, rfl⟩
          rwa [(h.2.1 _).1] at this
        · rintro H _ ⟨x, rfl⟩
          change (ι x).order ≠ _
          rw [(h.2.1 x).1]
          exact H x.1 x.2
      rw [this]
      exact gp.1.2
  obtain ⟨C, hC, -, h_loc_1261⟩ := (before.cells.specializes_to_endomorphism_polynomial.polynomial_linear_independence F g ι.range).1 hA.1 hA.2
  have : IsFractionRing O.toSubring F := (inferInstance : IsFractionRing O F)
  have : IsDiscreteValuationRing O.toSubring := (inferInstance : IsDiscreteValuationRing O)
  obtain ⟨D, hD, h_loc_9630, -⟩ := before.cells.model O.toSubring F g C hg hC (fun k hk => by
      obtain ⟨a, ord, lead, int⟩ := monic_of_monic_specializations h hk
      refine ⟨ι a, h_loc_1261 ▸ ⟨a, rfl⟩, ⟨?_, fun n hn => ?_⟩, fun n => ⟨⟨_, (hO _).2 (int n)⟩, rfl⟩⟩
      · rw [← ord, ← HahnSeries.leadingCoeff_eq, lead]
      · exact HahnSeries.coeff_eq_zero_of_lt_order (by rw [ord]; exact hn))
    (fun k _ => by
      obtain ⟨x, hx⟩ : C.f k ∈ ι.range := h_loc_1261 ▸ Algebra.subset_adjoin ⟨k, rfl⟩
      obtain ⟨m, hm⟩ := exists_uniform_clearing_exponent hO hB hϖ hlo_136 x
      refine ⟨ϖ.1 ^ m, pow_ne_zero _ fun e => hϖ.ne_zero (Subtype.ext e), fun n => ?_⟩
      have := (hB _).1 hm n
      rw [smul_eq_cast_mul_vec] at this
      refine ⟨⟨_, (hO _).2 ?_⟩, rfl⟩
      rw [← hx]
      exact this)
  exact ⟨D, hD, h_loc_9630.trans h_loc_1261⟩

end

section
open IsLocalRing Genus_1
variable {O : ValuationSubring F} {B : Subalgebra O.toSubring (regular_away_from_pole_algebra j)}
  (hO : ∀ a, a ∈ O ↔ w a ≤ 1) (hB : ∀ f, f ∈ B ↔ ∀ m, w ((ι f).coeff m) ≤ 1)

omit [Algebra F K] in
theorem coeff_map_1 {R S : Type} [CommRing R] [CommRing S] (ρ : R →+* S) (y : R⸨X⸩) (n : ℤ) :
    (map_abelian_variety_points ρ y).coeff n = ρ (y.coeff n) := rfl

omit [Algebra F K] in
theorem laurent_map_smul {R S : Type} [CommRing R] [CommRing S] (ρ : R →+* S) (c : R) (y : R⸨X⸩) :
    map_abelian_variety_points ρ (c • y) = ρ c • map_abelian_variety_points ρ y := by
  ext n
  rw [coeff_map_1, HahnSeries.coeff_smul, HahnSeries.coeff_smul, coeff_map_1, smul_eq_mul,
    smul_eq_mul, map_mul]

omit [Algebra F K] in
theorem finite_negative_coeff_support {R : Type} [CommRing R] (y : R⸨X⸩) :
    {l : ℕ | y.coeff (-(l : ℤ)) ≠ 0}.Finite := by
  refine (Set.finite_Iic (-y.order).toNat).subset fun l hl => ?_
  have := HahnSeries.order_le_of_coeff_ne_zero hl
  simp only [Set.mem_Iic]
  omega

set_option maxHeartbeats 800000 in
include hO hB in
theorem mem_ring_iff_exists_lift (before : SlopeComparisonHypotheses) {D : FixedPairDecomposition O.toSubring g}
    (hD : D.theta_value_entry_nonvanishing) (h_loc_9630 : (D.map (algebraMap O.toSubring F)).ring = ι.range) (y : O⸨X⸩) :
    y ∈ D.ring ↔ ∃ b : B, lift hO hB b = y := by
  have block_diagonal_adjoint := before.cells.specializes_to_endomorphism_polynomial.core_identity_2 O.toSubring g D hD
  have bounded_rename_monomial_mul_var := block_diagonal_adjoint.2.2.2.2.2.1 F (algebraMap O.toSubring F)
  have bl' := before.cells.specializes_to_endomorphism_polynomial.core_identity_2 F g _ bounded_rename_monomial_mul_var.1
  constructor
  · intro hy
    have hm : map_abelian_variety_points (algebraMap O.toSubring F) y ∈ ι.range := h_loc_9630 ▸ bounded_rename_monomial_mul_var.2.2.2.1 y hy
    obtain ⟨x, hx⟩ := hm
    have hxB : x ∈ B := (hB x).2 fun n => by
      have e : (ι x).coeff n = (y.coeff n).1 := congrArg (fun z => HahnSeries.coeff z n) hx
      rw [e]
      exact (hO _).1 (y.coeff n).2
    refine ⟨⟨x, hxB⟩, ?_⟩
    ext n
    exact congrArg (fun z => HahnSeries.coeff z n) hx
  · rintro ⟨b, rfl⟩
    rw [block_diagonal_adjoint.1]
    apply map_abelian_points_injective (algebraMap O.toSubring F) (fun x y e => Subtype.ext e)
    have hfin : (Function.support fun l : ℕ => (lift hO hB b).coeff (-(l : ℤ)) • D.f l).Finite :=
      (finite_negative_coeff_support (lift hO hB b)).subset fun l hl h0 => hl (by
        show (lift hO hB b).coeff (-(l : ℤ)) • D.f l = 0
        rw [h0, zero_smul])
    rw [map_finsum _ hfin]
    have hι' : ι b.1 ∈ (D.map (algebraMap O.toSubring F)).ring := h_loc_9630 ▸ ⟨b.1, rfl⟩
    change map_abelian_variety_points O.subtype (lift hO hB b) = _
    rw [map_subtype_lift, (bl'.1 _).1 hι']
    refine finsum_congr fun l => ?_
    rw [laurent_map_smul]
    rfl

end

section
open IsLocalRing Genus_1

omit [Algebra F K] in
theorem integrally_closed_iff_fraction_mem {R L : Type} [CommRing R] [Field L] [Algebra R L]
    {S : Subalgebra R L} : IsIntegrallyClosed S ↔
      ∀ y : L, IsIntegral S y → (∃ a ∈ S, a ≠ 0 ∧ a * y ∈ S) → y ∈ S := by
  let i : FractionRing S →ₐ[S] L := IsFractionRing.liftAlgHom (g := Algebra.ofId S L)
    Subtype.val_injective
  have hi : Function.Injective i := i.toRingHom.injective
  rw [isIntegrallyClosed_iff (FractionRing S)]
  refine ⟨fun H y hy ⟨a, ha, ha0, hay⟩ => ?_, fun H z hz => ?_⟩
  · have e : i (algebraMap S _ ⟨_, hay⟩ / algebraMap S _ ⟨a, ha⟩) = y := by
      rw [map_div₀, i.commutes, i.commutes]
      exact mul_div_cancel_left₀ y ha0
    obtain ⟨c, hc⟩ := H ((isIntegral_algHom_iff i hi).1 (e ▸ hy))
    rw [← e, ← hc, i.commutes]
    exact c.2
  · obtain ⟨b, a, ha, rfl⟩ := IsFractionRing.div_surjective (A := S) z
    have ha0 : a.1 ≠ 0 := fun e => nonZeroDivisors.ne_zero ha (Subtype.ext e)
    refine ⟨⟨_, H _ (hz.map i) ⟨a, a.2, ha0, ?_⟩⟩, hi (i.commutes _)⟩
    rw [map_div₀, i.commutes, i.commutes]
    exact (mul_div_cancel₀ b.1 ha0).symm ▸ b.2

omit [Algebra F K] in
theorem integrally_closed_of_map {k L : Type} [Field k] [Field L] (basis : PolynomialLinearAlgebra_1.Genus_1.absolute_polynomial_bound)
    (ρ : k →+* L)
    {C : FixedPairDecomposition k g} (hC : C.theta_value_entry_nonvanishing) (h : IsIntegrallyClosed (C.map ρ).ring) :
    IsIntegrallyClosed C.ring := by
  obtain ⟨hC', -, -, mem, -⟩ := (basis k g C hC).2.2.2.2.2.1 L ρ
  refine integrally_closed_iff_fraction_mem.2 fun y hy ⟨a, ha, ha0, hay⟩ => ?_
  let φ : C.ring →+* (C.map ρ).ring :=
    ((map_abelian_variety_points ρ).comp C.ring.val.toRingHom).codRestrict _ fun z => mem _ z.2
  have h₁ : map_abelian_variety_points ρ y ∈ (C.map ρ).ring := integrally_closed_iff_fraction_mem.1 h _
    (hy.map_of_comp_eq φ (map_abelian_variety_points ρ) (RingHom.ext fun _ => rfl))
    ⟨map_abelian_variety_points ρ a, mem a ha, (map_ne_zero _).2 ha0, by rw [← map_mul]; exact mem _ hay⟩
  rw [(basis k g C hC).1]
  refine (map_abelian_variety_points ρ).injective ((((basis L g _ hC').1 _).1 h₁).trans (Eq.symm ?_))
  refine ((map_abelian_variety_points ρ).toAddMonoidHom.map_finsum_of_preimage_zero
    (fun x hx => (map_eq_zero (map_abelian_variety_points ρ)).1 hx) _).trans (finsum_congr fun l => ?_)
  ext n
  exact map_mul ρ (y.coeff _) ((C.f l).coeff n)

end

section
open IsLocalRing Genus_1
variable {O : ValuationSubring F} {B : Subalgebra O.toSubring (regular_away_from_pole_algebra j)}
  (hO : ∀ a, a ∈ O ↔ w a ≤ 1) (hB : ∀ f, f ∈ B ↔ ∀ m, w ((ι f).coeff m) ≤ 1)

theorem injective_of_local_series_growth (h : local_series_growth g w ι μ) : Function.Injective ι := by
  intro x y e
  by_contra eva_108
  have z : ι (x - y) = 0 := by rw [map_sub, e, sub_self]
  have lead := (h.2.1 (x - y)).2
  rw [z, HahnSeries.leadingCoeff_zero] at lead
  have hxy : (x - y).1 ≠ 0 := fun e0 => eva_108 (sub_eq_zero.1 (Subtype.ext e0))
  exact mul_ne_zero (zpow_ne_zero _ h.1)
    ((map_ne_zero _).2 (HahnSeries.leadingCoeff_ne_zero.2 hxy)) lead.symm

include hO hB in
theorem map_constant_series (r : O.toSubring) :
    lift hO hB (algebraMap O.toSubring B r) = algebraMap O.toSubring (O.toSubring)⸨X⸩ r := by
  apply map_abelian_points_injective O.subtype Subtype.val_injective
  rw [map_subtype_lift]
  change ι (algebraMap F (regular_away_from_pole_algebra j) r.1) = _
  rw [ι.commutes, PolynomialLinearAlgebra_1.Genus_1.algebra_map_eq_single_zero_3, PolynomialLinearAlgebra_1.Genus_1.algebra_map_eq_single_zero_3]
  ext n
  rw [coeff_map_1]
  by_cases hn : n = 0
  · subst hn
    rw [HahnSeries.coeff_single_same, HahnSeries.coeff_single_same]
    rfl
  · rw [HahnSeries.coeff_single_of_ne hn, HahnSeries.coeff_single_of_ne hn, map_zero]

set_option maxHeartbeats 800000 in
include hO hB in
theorem exists_continuous_linear_equiv_uniformization (before : SlopeComparisonHypotheses) (hι : Function.Injective ι) {D : FixedPairDecomposition O.toSubring g}
    (hD : D.theta_value_entry_nonvanishing) (h_loc_9630 : (D.map (algebraMap O.toSubring F)).ring = ι.range) :
    Nonempty (B ≃ₐ[O.toSubring] D.ring) := by
  have mem : ∀ b : B, lift hO hB b ∈ D.ring := fun b =>
    (mem_ring_iff_exists_lift hO hB before hD h_loc_9630 _).2 ⟨b, rfl⟩
  let f : B →ₐ[O.toSubring] D.ring :=
    { toFun := fun b => ⟨lift hO hB b, mem b⟩
      map_one' := Subtype.ext ((evaluation_field_hom hO hB).map_one)
      map_mul' := fun a b => Subtype.ext ((evaluation_field_hom hO hB).map_mul a b)
      map_zero' := Subtype.ext ((evaluation_field_hom hO hB).map_zero)
      map_add' := fun a b => Subtype.ext ((evaluation_field_hom hO hB).map_add a b)
      commutes' := fun r => Subtype.ext (map_constant_series hO hB r) }
  refine ⟨AlgEquiv.ofBijective f ⟨fun a b e => ?_, fun y => ?_⟩⟩
  · have e' : lift hO hB a = lift hO hB b := congrArg Subtype.val e
    have e'' := congrArg (map_abelian_variety_points O.subtype) e'
    rw [map_subtype_lift, map_subtype_lift] at e''
    exact Subtype.ext (hι e'')
  · obtain ⟨b, hb⟩ := (mem_ring_iff_exists_lift hO hB before hD h_loc_9630 y.1).1 y.2
    exact ⟨b, Subtype.ext hb⟩

end

section
open IsLocalRing Genus_1

set_option maxHeartbeats 800000 in
theorem slope_comparison_of_positive_genus [NumberField F] (before : SlopeComparisonHypotheses) {O : ValuationSubring F}
    {B : Subalgebra O.toSubring (regular_away_from_pole_algebra j)} (hO : ∀ a, a ∈ O ↔ w a ≤ 1)
    (hB : ∀ f, f ∈ B ↔ ∀ m, w ((ι f).coeff m) ≤ 1) [IsDiscreteValuationRing O] (hg : 0 < g)
    (hgen : rational_bivariate_degree_condition F K g) (ht : ∃ t, (j t).order = 1) (h : local_series_growth g w ι μ)
    (hlo_136 : Submodule.span F (B : Set (regular_away_from_pole_algebra j)) = ⊤) [Algebra.Smooth O.toSubring B] :
    DifferentialExactness.laurent_subalgebra_condition g (residue_series_subalgebra hO hB) ∧ IsIntegrallyClosed (residue_series_subalgebra hO hB) := by
  obtain ⟨D, hD, h_loc_9630⟩ := exists_eventual_residue_bound before hO hB hg hgen ht h hlo_136
  have hι := injective_of_local_series_growth h
  have : IsLocalRing O.toSubring := (inferInstance : IsLocalRing O)
  obtain ⟨e⟩ := exists_continuous_linear_equiv_uniformization hO hB before hι hD h_loc_9630
  have cont_diff_at_smul_fderiv_apply : Algebra.Smooth O.toSubring D.ring := Algebra.Smooth.of_equiv e
  have cot := (before.cells.integral_ideal_eq g).2 O.toSubring D hD cont_diff_at_smul_fderiv_apply
    (AlgebraicClosure (ResidueField O.toSubring))
    ((algebraMap _ (AlgebraicClosure (ResidueField O.toSubring))).comp (residue O.toSubring))
  have block_diagonal_adjoint := before.cells.specializes_to_endomorphism_polynomial.core_identity_2 O.toSubring g D hD
  have exists_integral_commutator_expansion := block_diagonal_adjoint.2.2.2.2.2.1 (ResidueField O.toSubring) (residue O.toSubring)
  have h_loc_4020 : IsIntegrallyClosed (D.map (residue O.toSubring)).ring :=
    integrally_closed_of_map before.cells.specializes_to_endomorphism_polynomial.core_identity_2
      (algebraMap _ (AlgebraicClosure (ResidueField O.toSubring))) exists_integral_commutator_expansion.1 cot
  have h_loc_2506 := (before.cells.specializes_to_endomorphism_polynomial.polynomial_linear_independence (ResidueField O.toSubring) g
    (D.map (residue O.toSubring)).ring).2 _ exists_integral_commutator_expansion.1 rfl
  have eq : ((residue_series_subalgebra hO hB : Subalgebra (ResidueField O) (ResidueField O)⸨X⸩) :
      Set (ResidueField O)⸨X⸩) = ((D.map (residue O.toSubring)).ring : Set _) := by
    ext x
    constructor
    · rintro ⟨b, rfl⟩
      exact exists_integral_commutator_expansion.2.2.2.1 (lift hO hB b) ((mem_ring_iff_exists_lift hO hB before hD h_loc_9630 _).2 ⟨b, rfl⟩)
    · intro hx
      change x ∈ Algebra.adjoin _ _ at hx
      induction hx using Algebra.adjoin_induction with
      | mem x hx =>
        obtain ⟨l, rfl⟩ := hx
        obtain ⟨b, hb⟩ := (mem_ring_iff_exists_lift hO hB before hD h_loc_9630 (D.f l)).1
          (Algebra.subset_adjoin ⟨l, rfl⟩)
        refine ⟨b, ?_⟩
        change map_abelian_variety_points (residue O) (lift hO hB b) = _
        rw [hb]
        rfl
      | algebraMap r => exact (residue_series_subalgebra hO hB).algebraMap_mem r
      | add x y _ _ hx hy => exact (residue_series_subalgebra hO hB).add_mem hx hy
      | mul x y _ _ hx hy => exact (residue_series_subalgebra hO hB).mul_mem hx hy
  have shifted_entry_sq : residue_series_subalgebra hO hB = (D.map (residue O.toSubring)).ring := SetLike.coe_injective eq
  rw [shifted_entry_sq]
  exact ⟨⟨h_loc_2506.1, h_loc_2506.2.1⟩, h_loc_4020⟩

end

end absolute_value_field_property_1

theorem absolute_value_field_property_1 : field_comparison_condition_1 := by
  intro before single F K _ _ _ _ g w O j hO hgen ht hg ι μ B h hB hlo_136 eval2_smul_of_is_homogeneous
  obtain ⟨⟨valuation_of_independent_coordinates, fin⟩, -⟩ := before.prime_condition F K w O ∅ g hO
  obtain ⟨card_mul_error_le, normal⟩ :=
    absolute_value_field_property_1.slope_comparison_of_positive_genus (w := w.1) before hO hB hg hgen ht h hlo_136
  exact absolute_value_field_property_1.slope_comparison_of_single_place (w := w.1) before single hO hB hg hgen ht h hlo_136 card_mul_error_le normal

end w_arith.SmoothCurve_1
