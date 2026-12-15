import P.CoreHypotheses_M83913

noncomputable section

open scoped LaurentSeries
open HahnSeries (single)

namespace w_arith.PolynomialLinearAlgebra_1.Genus_1.OppositeUnipotentFactorization

variable {K : Type} [Field K]

private theorem le_order_top_of_coeff_eq_zero_1 {x : K⸨X⸩} {M : ℤ} (h : ∀ m < M, x.coeff m = 0) :
    (M : WithTop ℤ) ≤ x.orderTop :=
  HahnSeries.le_orderTop_iff_forall.2 fun j hj => h j (by exact_mod_cast hj)

private theorem order_top_eq_of_unit_multiplier {μ : Kˣ} {Φ : K⸨X⸩ ≃ₐ[K] K⸨X⸩} (hΦ : has_unit_multiplier μ Φ) (y : K⸨X⸩) :
    (Φ y).orderTop = y.orderTop := by
  by_cases hy : y = 0
  · simp [hy]
  have h := hΦ y.order y fun m hm => HahnSeries.coeff_eq_zero_of_lt_order hm
  have hc : (Φ y).coeff y.order ≠ 0 := by
    rw [h.2]
    refine mul_ne_zero (Units.ne_zero _) ?_
    rw [← HahnSeries.leadingCoeff_eq]
    exact HahnSeries.leadingCoeff_ne_zero.2 hy
  rw [← HahnSeries.order_eq_orderTop_of_ne_zero hy]
  exact le_antisymm (HahnSeries.orderTop_le_of_coeff_ne_zero hc) (le_order_top_of_coeff_eq_zero_1 h.1)

private theorem eq_zero_of_order_top_unbounded {x : K⸨X⸩} (h : ∀ M : ℤ, (M : WithTop ℤ) ≤ x.orderTop) : x = 0 := by
  by_contra hx
  have h' := h (x.order + 1)
  rw [← HahnSeries.order_eq_orderTop_of_ne_zero hx] at h'
  have h'' : x.order + 1 ≤ x.order := by exact_mod_cast h'
  omega

private theorem single_eq_uniformizer_zpow_1 (n : ℤ) : (single n (1 : K) : K⸨X⸩) = single 1 1 ^ n := by
  have hpos : ∀ k : ℕ, (single (k : ℤ) (1 : K) : K⸨X⸩) = single 1 1 ^ k := fun k => by
    rw [HahnSeries.single_pow]
    simp
  rcases Int.eq_nat_or_neg n with ⟨k, rfl | rfl⟩
  · rw [zpow_natCast, hpos]
  · rw [zpow_neg, zpow_natCast, ← hpos]
    refine eq_inv_of_mul_eq_one_left ?_
    rw [HahnSeries.single_mul_single]
    simp

private theorem laurent_order_and_leading_coeff {k : ℕ} {y : K⸨X⸩} (hy : laurent_series_condition k y) :
    y ≠ 0 ∧ y.order = -(k : ℤ) ∧ y.leadingCoeff = 1 := by
  have hc : y.coeff (-(k : ℤ)) ≠ 0 := by
    rw [hy.1]
    exact one_ne_zero
  have hy0 : y ≠ 0 := fun h => hc (by simp [h])
  have ho : y.order = -(k : ℤ) :=
    le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hc) ((HahnSeries.le_order_iff_forall hy0).2 hy.2)
  refine ⟨hy0, ho, ?_⟩
  rw [HahnSeries.leadingCoeff_eq, ho, hy.1]

private theorem coeff_of_order_one {u : K⸨X⸩} {c : K} (h1 : u.order = 1) (h2 : u.leadingCoeff = c) :
    u.coeff 1 = c ∧ ∀ n < 1, u.coeff n = 0 := by
  refine ⟨?_, fun n hn => HahnSeries.coeff_eq_zero_of_lt_order (by rw [h1]; exact hn)⟩
  have h := HahnSeries.leadingCoeff_eq (x := u)
  rw [h1] at h
  rw [← h, h2]

private theorem witt_matrix_estimate {Θ : K⸨X⸩ ≃ₐ[K] K⸨X⸩} (hΘ : has_unit_multiplier (1 : Kˣ) Θ) (z : K⸨X⸩) (M : ℤ) :
    ∃ (s : Finset ℤ) (c : ℤ → K), (M : WithTop ℤ) ≤ (z - ∑ n ∈ s, c n • Θ (single 1 1) ^ n).orderTop := by
  obtain ⟨y, rfl⟩ : ∃ y, z = Θ y := ⟨Θ.symm z, by simp⟩
  refine ⟨Finset.Ico y.order M, fun n => y.coeff n, ?_⟩
  have e : Θ y - ∑ n ∈ Finset.Ico y.order M, y.coeff n • Θ (single 1 1) ^ n =
      Θ (y - ∑ n ∈ Finset.Ico y.order M, single n (y.coeff n)) := by
    rw [map_sub, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [← map_zpow₀, ← single_eq_uniformizer_zpow_1, ← series_equiv_map_smul]
    congr 1
    ext m
    simp only [HahnSeries.coeff_smul, HahnSeries.coeff_single]
    split_ifs <;> simp
  rw [e]
  refine le_order_top_of_coeff_eq_zero_1 (hΘ M _ fun m hm => ?_).1
  rw [HahnSeries.coeff_sub, HahnSeries.coeff_sum]
  simp only [HahnSeries.coeff_single]
  by_cases hmem : m ∈ Finset.Ico y.order M
  · rw [Finset.sum_eq_single_of_mem m hmem]
    · simp
    · intro n _ hn
      simp only [ite_eq_right_iff]
      exact fun h => absurd h.symm hn
  · rw [Finset.sum_eq_zero, sub_zero]
    · apply HahnSeries.coeff_eq_zero_of_lt_order
      simp only [Finset.mem_Ico, not_and, not_lt] at hmem
      by_contra hle
      exact absurd (hmem (not_lt.1 hle)) (not_le.2 hm)
    · intro n hn
      simp only [ite_eq_right_iff]
      intro h
      exact absurd (h ▸ hn) hmem

private theorem clear_laurent_sum_denominators (x y q : K⸨X⸩) (hx : x ≠ 0) (hy : y ≠ 0) (s : Finset ℤ) (c : ℤ → K) (E E' : ℕ)
    (hs : ∀ n ∈ s, -(E' : ℤ) ≤ n ∧ n ≤ E) :
    x ^ E' * y ^ E * q - ∑ n ∈ s, c n • (x ^ (n + E').toNat * y ^ ((E : ℤ) - n).toNat) =
      x ^ E' * y ^ E * (q - ∑ n ∈ s, c n • (x * y⁻¹) ^ n) := by
  rw [mul_sub, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun n hn => ?_
  obtain ⟨h1, h2⟩ := hs n hn
  have e1 : x ^ (n + E').toNat = x ^ (n + E') := by
    rw [← zpow_natCast, Int.toNat_of_nonneg (by omega)]
  have e2 : y ^ ((E : ℤ) - n).toNat = y ^ ((E : ℤ) - n) := by
    rw [← zpow_natCast, Int.toNat_of_nonneg (by omega)]
  rw [laurent_series_smul_eq_mul, laurent_series_smul_eq_mul, e1, e2, zpow_add₀ hx, zpow_sub₀ hy, mul_zpow, inv_zpow,
    zpow_natCast, zpow_natCast, div_eq_mul_inv]
  ring

private theorem laurent_embeddings_agree_of_cross_product (A : Subalgebra K K⸨X⸩) (ψ₁ ψ₂ : A →ₐ[K] K⸨X⸩)
    (h₁ : ∀ z, (ψ₁ z).orderTop = (z : K⸨X⸩).orderTop) (h₂ : ∀ z, (ψ₂ z).orderTop = (z : K⸨X⸩).orderTop)
    (a b : A) (ha : (a : K⸨X⸩) ≠ 0) (hb : (b : K⸨X⸩) ≠ 0) (hab : ψ₁ a * ψ₂ b = ψ₂ a * ψ₁ b)
    (h_loc_466 : ∀ (z : K⸨X⸩) (M : ℤ), ∃ (s : Finset ℤ) (c : ℤ → K),
      (M : WithTop ℤ) ≤ (z - ∑ n ∈ s, c n • ((a : K⸨X⸩) * (b : K⸨X⸩)⁻¹) ^ n).orderTop) :
    ψ₁ = ψ₂ := by
  have eva_108 : ∀ ψ : A →ₐ[K] K⸨X⸩, (∀ z, (ψ z).orderTop = (z : K⸨X⸩).orderTop) →
      ∀ z : A, (z : K⸨X⸩) ≠ 0 → ψ z ≠ 0 := fun ψ hψ z hz h0 => by
    have h := hψ z
    rw [h0, HahnSeries.orderTop_zero] at h
    exact hz (HahnSeries.orderTop_eq_top.1 h.symm)
  have key : ∀ ψ : A →ₐ[K] K⸨X⸩, (∀ z, (ψ z).orderTop = (z : K⸨X⸩).orderTop) →
      ∀ (z : A) (s : Finset ℤ) (c : ℤ → K) (M : ℤ),
      (M : WithTop ℤ) ≤ ((z : K⸨X⸩) - ∑ n ∈ s, c n • ((a : K⸨X⸩) * (b : K⸨X⸩)⁻¹) ^ n).orderTop →
      (M : WithTop ℤ) ≤ (ψ z - ∑ n ∈ s, c n • (ψ a * (ψ b)⁻¹) ^ n).orderTop := by
    intro ψ hψ z s c M hM
    set E : ℕ := s.sup fun n => n.toNat
    set E' : ℕ := s.sup fun n => (-n).toNat
    have hs : ∀ n ∈ s, -(E' : ℤ) ≤ n ∧ n ≤ E := fun n hn => by
      have h1 : (-n).toNat ≤ E' := Finset.le_sup (f := fun n : ℤ => (-n).toNat) hn
      have h2 : n.toNat ≤ E := Finset.le_sup (f := fun n : ℤ => n.toNat) hn
      omega
    set w : A := a ^ E' * b ^ E * z - ∑ n ∈ s, c n • (a ^ (n + E').toNat * b ^ ((E : ℤ) - n).toNat) with h_arg_5646
    have h_loc_7442 := eva_108 ψ hψ a ha
    have h_loc_554 := eva_108 ψ hψ b hb
    have e1 : (w : K⸨X⸩) = (a : K⸨X⸩) ^ E' * (b : K⸨X⸩) ^ E *
        ((z : K⸨X⸩) - ∑ n ∈ s, c n • ((a : K⸨X⸩) * (b : K⸨X⸩)⁻¹) ^ n) := by
      rw [← clear_laurent_sum_denominators _ _ _ ha hb s c E E' hs, h_arg_5646]
      simp only [Subalgebra.coe_sub, Subalgebra.coe_mul, Subalgebra.coe_pow]
      congr 1
      rw [AddSubmonoidClass.coe_finsetSum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [Subalgebra.coe_smul, Subalgebra.coe_mul, Subalgebra.coe_pow, Subalgebra.coe_pow]
      rw [Algebra.smul_def, laurent_series_smul_eq_mul]
    have e2 : ψ w = ψ a ^ E' * ψ b ^ E * (ψ z - ∑ n ∈ s, c n • (ψ a * (ψ b)⁻¹) ^ n) := by
      rw [← clear_laurent_sum_denominators _ _ _ h_loc_7442 h_loc_554 s c E E' hs, h_arg_5646]
      simp only [map_sub, map_mul, map_pow, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [Algebra.smul_def, map_mul, AlgHom.commutes, map_mul, map_pow, map_pow, laurent_series_smul_eq_mul]
    set r := (z : K⸨X⸩) - ∑ n ∈ s, c n • ((a : K⸨X⸩) * (b : K⸨X⸩)⁻¹) ^ n
    set r' := ψ z - ∑ n ∈ s, c n • (ψ a * (ψ b)⁻¹) ^ n
    by_cases hr' : r' = 0
    · rw [hr', HahnSeries.orderTop_zero]
      exact le_top
    have hD : (a : K⸨X⸩) ^ E' * (b : K⸨X⸩) ^ E ≠ 0 := mul_ne_zero (pow_ne_zero _ ha) (pow_ne_zero _ hb)
    have hD' : ψ a ^ E' * ψ b ^ E ≠ 0 := mul_ne_zero (pow_ne_zero _ h_loc_7442) (pow_ne_zero _ h_loc_554)
    have hw' : ψ w ≠ 0 := by
      rw [e2]
      exact mul_ne_zero hD' hr'
    have hw0 : (w : K⸨X⸩) ≠ 0 := by
      intro h
      apply hw'
      have h_loc_754 : w = 0 := Subtype.ext h
      rw [h_loc_754, map_zero]
    have hr : r ≠ 0 := by
      intro h
      apply hw0
      rw [e1, h, mul_zero]
    have hwo : (ψ w).order = (w : K⸨X⸩).order := by
      have h := hψ w
      rw [← HahnSeries.order_eq_orderTop_of_ne_zero hw', ← HahnSeries.order_eq_orderTop_of_ne_zero hw0] at h
      exact_mod_cast h
    have h_loc_19411 : (ψ a ^ E' * ψ b ^ E).order = ((a : K⸨X⸩) ^ E' * (b : K⸨X⸩) ^ E).order := by
      have h := hψ (a ^ E' * b ^ E)
      simp only [map_mul, map_pow, Subalgebra.coe_mul, Subalgebra.coe_pow] at h
      rw [← HahnSeries.order_eq_orderTop_of_ne_zero hD', ← HahnSeries.order_eq_orderTop_of_ne_zero hD] at h
      exact_mod_cast h
    rw [e2, e1, HahnSeries.order_mul hD' hr', HahnSeries.order_mul hD hr, h_loc_19411] at hwo
    have hro : r'.order = r.order := by omega
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero hr'] 
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero hr] at hM
    rw [hro]
    exact hM
  refine AlgHom.ext fun z => ?_
  have h_loc_6876 := eva_108 ψ₁ h₁ b hb
  have h_loc_19543 := eva_108 ψ₂ h₂ b hb
  have hτ : ψ₁ a * (ψ₁ b)⁻¹ = ψ₂ a * (ψ₂ b)⁻¹ := by
    field_simp
    linear_combination hab
  apply sub_eq_zero.1
  apply eq_zero_of_order_top_unbounded
  intro M
  obtain ⟨s, c, hM⟩ := h_loc_466 z M
  have shifted_commutator_sandwich_eq_zero := key ψ₁ h₁ z s c M hM
  have mul_106 := key ψ₂ h₂ z s c M hM
  rw [hτ] at shifted_commutator_sandwich_eq_zero
  have h := (HahnSeries.addVal ℤ K).map_sub (ψ₁ z - ∑ n ∈ s, c n • (ψ₂ a * (ψ₂ b)⁻¹) ^ n)
    (ψ₂ z - ∑ n ∈ s, c n • (ψ₂ a * (ψ₂ b)⁻¹) ^ n)
  simp only [HahnSeries.addVal_apply, sub_sub_sub_cancel_right] at h
  exact le_trans (le_min shifted_commutator_sandwich_eq_zero mul_106) h

private theorem mem_map_iff_linear_tests {A : Subalgebra K K⸨X⸩} {Φ : K⸨X⸩ ≃ₐ[K] K⸨X⸩} {x : K⸨X⸩} :
    x ∈ A.map (Φ : K⸨X⸩ →ₐ[K] K⸨X⸩) ↔ Φ.symm x ∈ A := by
  rw [Subalgebra.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa using hy
  · intro h
    exact ⟨_, h, by simp⟩

private theorem unit_multiplier_symm (hS : BoundedPolynomialPresentation) {μ : Kˣ} {Φ : K⸨X⸩ ≃ₐ[K] K⸨X⸩} (hΦ : has_unit_multiplier μ Φ) :
    has_unit_multiplier μ⁻¹ Φ.symm :=
  (((hS.submodule_eq_2 K).2 μ).2 Φ hΦ).1

private theorem has_unit_multiplier_trans (hS : BoundedPolynomialPresentation) {μ ν : Kˣ} {Φ Ψ : K⸨X⸩ ≃ₐ[K] K⸨X⸩} (hΦ : has_unit_multiplier μ Φ)
    (hΨ : has_unit_multiplier ν Ψ) : has_unit_multiplier (μ * ν) (Φ.trans Ψ) :=
  (((hS.submodule_eq_2 K).2 μ).2 Φ hΦ).2.1 ν Ψ hΨ

private theorem exists_normalized_ordered_family (hS : BoundedPolynomialPresentation) {g : ℕ} {C : FixedPairDecomposition K g} (hC : C.theta_value_entry_nonvanishing) {μ : Kˣ}
    {Φ : K⸨X⸩ ≃ₐ[K] K⸨X⸩} (hΦ : has_unit_multiplier μ Φ) : ∃ C' : FixedPairDecomposition K g, C'.theta_value_entry_nonvanishing ∧ C'.BlockNormalForm ∧ C.OrderedFamilyIso C' μ Φ := by
  obtain ⟨hneg, h_loc_11985, -⟩ := (hS.polynomial_linear_independence K g C.ring).2 C hC rfl
  have h_loc_11950 : ∀ f : K⸨X⸩, (Φ f).order = f.order := fun f => by
    by_cases hf : f = 0
    · simp [hf]
    · have h := order_top_eq_of_unit_multiplier hΦ f
      have hf' : Φ f ≠ 0 := by simpa using hf
      rw [← HahnSeries.order_eq_orderTop_of_ne_zero hf', ← HahnSeries.order_eq_orderTop_of_ne_zero hf] at h
      exact_mod_cast h
  have hmem : ∀ y, y ∈ C.ring.map (Φ : K⸨X⸩ →ₐ[K] K⸨X⸩) ↔ Φ.symm y ∈ C.ring := fun y => mem_map_iff_linear_tests
  have h1 : ∀ f ∈ C.ring.map (Φ : K⸨X⸩ →ₐ[K] K⸨X⸩), f.order ≤ 0 := by
    intro f hf
    have h := hneg _ ((hmem f).1 hf)
    rwa [← h_loc_11950, AlgEquiv.apply_symm_apply] at h
  have h2 : {k : ℕ | ∀ f ∈ C.ring.map (Φ : K⸨X⸩ →ₐ[K] K⸨X⸩), f.order ≠ -k}.encard = g := by
    convert h_loc_11985 using 2
    ext k
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro h f hf
      have h' := h (Φ f) ((hmem _).2 (by simpa using hf))
      rwa [h_loc_11950] at h'
    · intro h f hf
      have h' := h _ ((hmem f).1 hf)
      rwa [← h_loc_11950, AlgEquiv.apply_symm_apply] at h'
  obtain ⟨C', wed_100, he, hr⟩ := (hS.polynomial_linear_independence K g (C.ring.map (Φ : K⸨X⸩ →ₐ[K] K⸨X⸩))).1 h1 h2
  exact ⟨C', wed_100, he, hΦ, hr.symm⟩

private theorem ordered_family_iso_unique (hS : BoundedPolynomialPresentation) (hN : BoundedIntegralPolynomialData) {g : ℕ} {C : FixedPairDecomposition K g} (hC : C.theta_value_entry_nonvanishing) {μ : Kˣ}
    (hg : 0 < g) (h_loc_18716 : (small g : K) ≠ 0) {C' : FixedPairDecomposition K g} {Φ Ψ : K⸨X⸩ ≃ₐ[K] K⸨X⸩}
    (hΦ : C.OrderedFamilyIso C' μ Φ) (hΨ : C.OrderedFamilyIso C' μ Ψ) : Φ = Ψ := by
  have hu : IsUnit (small g : K) := h_loc_18716.isUnit
  obtain ⟨D, h_loc_17076, h_loc_18705, -, hD⟩ := exists_normalized_ordered_family hS hC (hS.submodule_eq_2 K).1
  obtain ⟨-, ⟨b, D', ⟨⟨-, h_loc_15962, -, Θ, hΘ, -⟩, h_loc_12341, -⟩, h_loc_22370⟩, -⟩ := hN K g D hg hu h_loc_17076 h_loc_18705
  have h_iff_51 : ∀ x, x ∈ D'.ring ↔ Θ.symm x ∈ C.ring := fun x => by
    rw [← hΘ.2, mem_map_iff_linear_tests, ← hD, mem_map_iff_linear_tests]
    rfl
  have h_iff_39 : ∀ y, Φ y ∈ C'.ring ↔ y ∈ C.ring := fun y => by
    rw [← hΦ.2, mem_map_iff_linear_tests, AlgEquiv.symm_apply_apply]
  have h_iff_35 : ∀ y, Ψ y ∈ C'.ring ↔ y ∈ C.ring := fun y => by
    rw [← hΨ.2, mem_map_iff_linear_tests, AlgEquiv.symm_apply_apply]
  set χ := Θ.symm.trans ((Φ.trans Ψ.symm).trans Θ) with h_arg_2246
  have hχ : has_unit_multiplier 1 χ := by
    have h := has_unit_multiplier_trans hS (unit_multiplier_symm hS hΘ.1)
      (has_unit_multiplier_trans hS (has_unit_multiplier_trans hS hΦ.1 (unit_multiplier_symm hS hΨ.1)) hΘ.1)
    simpa using h
  have h_loc_18004 : D'.ring.map (χ : K⸨X⸩ →ₐ[K] K⸨X⸩) = D'.ring := by
    ext x
    rw [mem_map_iff_linear_tests, h_iff_51, h_iff_51]
    have h := h_iff_39 (Φ.symm (Ψ (Θ.symm x)))
    rw [AlgEquiv.apply_symm_apply, h_iff_35] at h
    simpa [h_arg_2246] using h.symm
  obtain ⟨-, h_loc_9316⟩ := (hN K g D' hg hu h_loc_15962 h_loc_22370).2.2 D' χ h_loc_12341 h_loc_15962 h_loc_12341 rfl ⟨hχ, h_loc_18004⟩
  refine AlgEquiv.ext fun y => ?_
  have h := DFunLike.congr_fun h_loc_9316 (Θ y)
  simp only [h_arg_2246, AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply, AlgEquiv.coe_refl, id_eq] at h
  have h' := Θ.injective h
  rw [AlgEquiv.symm_apply_eq] at h'
  exact h'

private theorem exists_laurent_extension_with_unit_multiplier (hS : BoundedPolynomialPresentation) {g : ℕ} {C : FixedPairDecomposition K g} (hC : C.theta_value_entry_nonvanishing) {μ : Kˣ}
    (ι : C.ring →ₐ[K] K⸨X⸩)
    (hι : ∀ f, (ι f).order = f.1.order ∧ (ι f).leadingCoeff = (μ : K) ^ f.1.order * f.1.leadingCoeff) :
    ∃ Φ, has_unit_multiplier μ Φ ∧ ∀ f, ι f = Φ f.1 := by
  have h_monic_17 := (hS.core_identity_2 K g C hC).2.1
  have hmem : ∀ j, C.f j ∈ C.ring := fun j => Algebra.subset_adjoin ⟨j, rfl⟩
  set a : C.ring := ⟨C.f (2 * g), hmem _⟩ with ha
  set b : C.ring := ⟨C.f (2 * g + 1), hmem _⟩ with hb
  obtain ⟨ha0, hao, dependent_of_height_axioms⟩ := laurent_order_and_leading_coeff (h_monic_17 (2 * g) le_rfl)
  obtain ⟨analytic_polynomial_condition_of_special_linear, hbo, hbl⟩ := laurent_order_and_leading_coeff (h_monic_17 (2 * g + 1) (by omega))
  have h_loc_1133 : ∀ f : C.ring, f.1 ≠ 0 → ι f ≠ 0 := fun f hf h0 => by
    have h := (hι f).2
    rw [h0, HahnSeries.leadingCoeff_zero] at h
    exact mul_ne_zero (zpow_ne_zero _ μ.ne_zero) (HahnSeries.leadingCoeff_ne_zero.2 hf) h.symm
  have h_loc_21852 : ∀ f : C.ring, (ι f).orderTop = f.1.orderTop := fun f => by
    by_cases hf : f.1 = 0
    · have : f = 0 := Subtype.ext hf
      simp [this]
    · rw [← HahnSeries.order_eq_orderTop_of_ne_zero hf, ← HahnSeries.order_eq_orderTop_of_ne_zero (h_loc_1133 f hf),
        (hι f).1]
  have h_le_3730 := h_loc_1133 a ha0
  have h_ne_zero_569 := h_loc_1133 b analytic_polynomial_condition_of_special_linear
  set t := (a : K⸨X⸩) * (b : K⸨X⸩)⁻¹ with ht
  set t' := ι a * (ι b)⁻¹ with ht'
  have exc_101 : t ≠ 0 := mul_ne_zero ha0 (inv_ne_zero analytic_polynomial_condition_of_special_linear)
  have h_ne_zero_978 : t' ≠ 0 := mul_ne_zero h_le_3730 (inv_ne_zero h_ne_zero_569)
  have denominator_mul_height_le_prod : t * b = a := inv_mul_cancel_right₀ analytic_polynomial_condition_of_special_linear _
  have h_loc_11448 : t' * ι b = ι a := inv_mul_cancel_right₀ h_ne_zero_569 _
  have hto : t.order = 1 := by
    have h := HahnSeries.order_mul exc_101 analytic_polynomial_condition_of_special_linear
    rw [denominator_mul_height_le_prod, hao, hbo] at h
    push_cast at h
    omega
  have core_of_structural_hypotheses : t.leadingCoeff = 1 := by
    have h := HahnSeries.leadingCoeff_mul t (b : K⸨X⸩)
    rw [denominator_mul_height_le_prod, dependent_of_height_axioms, hbl, mul_one] at h
    exact h.symm
  have h_loc_780 : t'.order = 1 := by
    have h := HahnSeries.order_mul h_ne_zero_978 h_ne_zero_569
    rw [h_loc_11448, (hι a).1, (hι b).1, hao, hbo] at h
    push_cast at h
    omega
  have h_loc_16970 : t'.leadingCoeff = μ := by
    have h := HahnSeries.leadingCoeff_mul t' (ι b)
    rw [h_loc_11448, (hι a).2, (hι b).2, hao, hbo, dependent_of_height_axioms, hbl, mul_one, mul_one] at h
    have hμ : (μ : K) ^ (-((2 * g + 1 : ℕ) : ℤ)) ≠ 0 := zpow_ne_zero _ μ.ne_zero
    have e : (μ : K) ^ (-((2 * g : ℕ) : ℤ)) = (μ : K) * (μ : K) ^ (-((2 * g + 1 : ℕ) : ℤ)) := by
      rw [← zpow_one_add₀ μ.ne_zero]
      congr 1
      push_cast
      ring
    rw [e] at h
    exact (mul_right_cancel₀ hμ h).symm
  obtain ⟨mem_base_of_mem_dvr_localizations, height_pair_one⟩ := coeff_of_order_one hto core_of_structural_hypotheses
  obtain ⟨h_loc_20956, h_arg_12122⟩ := coeff_of_order_one h_loc_780 h_loc_16970
  obtain ⟨Θ, hΘ, h_le_8218⟩ := (hS.ring_law K 1 t (by simpa using mem_base_of_mem_dvr_localizations) height_pair_one).exists
  obtain ⟨Ψ, hΨ, h_arg_9125⟩ := (hS.ring_law K μ t' h_loc_20956 h_arg_12122).exists
  have hΦ : has_unit_multiplier μ (Θ.symm.trans Ψ) := by
    simpa using has_unit_multiplier_trans hS (unit_multiplier_symm hS hΘ) hΨ
  refine ⟨Θ.symm.trans Ψ, hΦ, ?_⟩
  have h_loc_19379 : (Θ.symm.trans Ψ) t = t' := by
    rw [AlgEquiv.trans_apply, ← h_le_8218, AlgEquiv.symm_apply_apply, h_arg_9125]
  have hlo_115 : (Θ.symm.trans Ψ) (b : K⸨X⸩) ≠ 0 := (map_ne_zero_iff _ (AlgEquiv.injective _)).2 analytic_polynomial_condition_of_special_linear
  have hab : ι a * (Θ.symm.trans Ψ) b = (Θ.symm.trans Ψ) a * ι b := by
    rw [ht, map_mul, map_inv₀, ht'] at h_loc_19379
    field_simp at h_loc_19379
    linear_combination -h_loc_19379
  have h := laurent_embeddings_agree_of_cross_product C.ring ι (((Θ.symm.trans Ψ : K⸨X⸩ ≃ₐ[K] K⸨X⸩) : K⸨X⸩ →ₐ[K] K⸨X⸩).comp C.ring.val)
    h_loc_21852 (fun z => by simpa using order_top_eq_of_unit_multiplier hΦ z) a b ha0 analytic_polynomial_condition_of_special_linear (by simpa using hab)
    (fun z M => by simpa [h_le_8218] using witt_matrix_estimate hΘ z M)
  intro f
  simpa using DFunLike.congr_fun h f

theorem finite_integer_condition_1 : normalization_condition := by
  intro hS hN K _ g C μ hC
  exact ⟨fun C' Φ Ψ hg hs hΦ hΨ => ordered_family_iso_unique hS hN hC hg hs hΦ hΨ,
    fun Φ hΦ => exists_normalized_ordered_family hS hC hΦ, fun ι hι => exists_laurent_extension_with_unit_multiplier hS hC ι hι⟩

end w_arith.PolynomialLinearAlgebra_1.Genus_1.OppositeUnipotentFactorization
