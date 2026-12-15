import P.ModelLiftingPrinciples_M30599

noncomputable section

open scoped LaurentSeries
open HahnSeries (single)

namespace w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility.DerivationEmbeddingInvariance
open Genus_1 OppositeUnipotentFactorization

variable {R : Type} [CommRing R] {g n : ℕ}

private lemma value_smul_of_weighted_homogeneous (p : ℕ → R) (a : R) (y : R⸨X⸩) : value_1 p (a • y) = a * value_1 p y := by
  have hfin : (Function.support fun l : ℕ => y.coeff (-(l : ℤ)) * p l).Finite := by
    refine (Finset.range ((-y.order).toNat + 1)).finite_toSet.subset fun l hl => ?_
    simp only [Function.mem_support, Finset.coe_range, Set.mem_Iio] at hl ⊢
    by_contra hlt
    apply hl
    rw [HahnSeries.coeff_eq_zero_of_lt_order, zero_mul]
    omega
  simp only [value_1, HahnSeries.coeff_smul, smul_eq_mul, mul_assoc]
  exact (mul_finsum' _ _ hfin).symm

private lemma value_eq_of_coeff_twist {μ : Rˣ} {σ : R⸨X⸩ ≃ₐ[R] R⸨X⸩}
    (hσ : ∀ y k, (σ y).coeff k = (μ ^ k : Rˣ) * y.coeff k) (p : ℕ → R) (y : R⸨X⸩) :
    value_1 (fun j => (μ : R) ^ j * p j) (σ y) = value_1 p y := by
  simp only [value_1, hσ]
  refine finsum_congr fun l => ?_
  have h : ((μ ^ (-(l : ℤ)) : Rˣ) : R) * (μ : R) ^ l = 1 := by
    rw [zpow_neg, zpow_natCast, ← Units.val_pow_eq_pow_val, Units.inv_mul]
  linear_combination (y.coeff (-(l : ℤ)) * p l) * h

private lemma FixedPairDecomposition.ScaleHierarchy.decomposition_coeff_scale {C C' : FixedPairDecomposition R g} {μ : Rˣ} {σ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (h : C.ScaleHierarchy μ C')
    (hσ : ∀ y k, (σ y).coeff k = (μ ^ k : Rˣ) * y.coeff k) (j : ℕ) : C'.f j = (μ : R) ^ j • σ (C.f j) := by
  ext k
  have h := h.2 j (k + j)
  simp only [FixedPairDecomposition.c, add_sub_cancel_right] at h
  rw [h, HahnSeries.coeff_smul, hσ, smul_eq_mul, zpow_add, zpow_natCast, Units.val_mul,
    Units.val_pow_eq_pow_val]
  ring

private lemma differential_generic_point_scale {C C' : FixedPairDecomposition R g} {μ : Rˣ} {σ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (h : C.ScaleHierarchy μ C')
    (hσ : ∀ y k, (σ y).coeff k = (μ ^ k : Rˣ) * y.coeff k) {p : ℕ → R} (hp : DifferentialGenericPoint C p) :
    DifferentialGenericPoint C' (fun j => (μ : R) ^ j * p j) := by
  refine ⟨by simp [hp.1], fun j hj => by show (μ : R) ^ j * p j = 0; rw [hp.2.1 j (h.1 ▸ hj), mul_zero], fun a b => ?_⟩
  rw [FixedPairDecomposition.ScaleHierarchy.decomposition_coeff_scale h hσ a, FixedPairDecomposition.ScaleHierarchy.decomposition_coeff_scale h hσ b, ← HahnSeries.C_mul_eq_smul,
    ← HahnSeries.C_mul_eq_smul]
  have hm : HahnSeries.C ((μ : R) ^ a) * σ (C.f a) * (HahnSeries.C ((μ : R) ^ b) * σ (C.f b)) =
      HahnSeries.C ((μ : R) ^ a * (μ : R) ^ b) * σ (C.f a * C.f b) := by
    rw [map_mul, map_mul]
    ring
  rw [hm, HahnSeries.C_mul_eq_smul, value_smul_of_weighted_homogeneous, value_eq_of_coeff_twist hσ, ← hp.2.2 a b]
  ring

private lemma CyclicInvariantDivisor.exists_scaled_hierarchy {M M' : CyclicInvariantDivisor R g n} {μ : Rˣ} :
    M.ScaleHierarchy μ M' ↔ M.toFixedPairDecomposition.ScaleHierarchy μ M'.toFixedPairDecomposition ∧ ∀ i j, M'.val i j = (μ : R) ^ j * M.val i j := by
  constructor
  · rintro ⟨hg, he⟩
    refine ⟨⟨hg, fun j w => he (Sum.inl (j, w))⟩, fun i j => ?_⟩
    simpa [CyclicInvariantDivisor.eval2_pderiv_sum_smul_map, sta_100.weighted_norm_mul_le] using he (Sum.inr (i, j))
  · rintro ⟨⟨hg, hc⟩, wed_100⟩
    refine ⟨hg, ?_⟩
    rintro (⟨j, w⟩ | ⟨i, j⟩)
    · exact hc j w
    · simpa [CyclicInvariantDivisor.eval2_pderiv_sum_smul_map, sta_100.weighted_norm_mul_le] using wed_100 i j

private lemma FixedPairDecomposition.ScaleHierarchy.plane_interpolation_bound {C C' C'' : FixedPairDecomposition R g} {μ : Rˣ} (h' : C.ScaleHierarchy μ C')
    (h'' : C.ScaleHierarchy μ C'') : C' = C'' := by
  obtain ⟨G', f'⟩ := C'
  obtain ⟨G'', f''⟩ := C''
  obtain ⟨hg', hc'⟩ := h'
  obtain ⟨h_loc_24954, combined_constant_le⟩ := h''
  have hf : f' = f'' := by
    funext j
    ext k
    have h1 := hc' j (k + j)
    have h2 := combined_constant_le j (k + j)
    simp only [FixedPairDecomposition.c, add_sub_cancel_right] at h1 h2
    rw [h1, h2]
  simp only at hg' h_loc_24954
  subst hf
  rw [hg', h_loc_24954]

private lemma CyclicInvariantDivisor.ScaleHierarchy.plane_interpolation_bound {M M' M'' : CyclicInvariantDivisor R g n} {μ : Rˣ} (h' : M.ScaleHierarchy μ M')
    (h'' : M.ScaleHierarchy μ M'') : M' = M'' := by
  obtain ⟨C', v'⟩ := M'
  obtain ⟨C'', v''⟩ := M''
  rw [CyclicInvariantDivisor.exists_scaled_hierarchy] at h' h''
  have hc : C' = C'' := FixedPairDecomposition.ScaleHierarchy.plane_interpolation_bound h'.1 h''.1
  subst hc
  have wed_100 : v' = v'' := by
    funext i j
    exact (h'.2 i j).trans (h''.2 i j).symm
  subst wed_100
  rfl

private lemma laurent_smul_pow (a : R) (x : R⸨X⸩) (j : ℕ) : (a • x) ^ j = a ^ j • x ^ j := by
  rw [← HahnSeries.C_mul_eq_smul, ← HahnSeries.C_mul_eq_smul, mul_pow, map_pow]

private lemma smul_mem_laurent_subalgebra (A : Subalgebra R R⸨X⸩) (a : R) {x : R⸨X⸩} (hx : x ∈ A) : a • x ∈ A := by
  rw [← HahnSeries.C_mul_eq_smul]
  refine A.mul_mem ?_ hx
  have h : (algebraMap R R⸨X⸩ a) = HahnSeries.C a := by
    rw [HahnSeries.algebraMap_apply']
    simp
  exact h ▸ A.algebraMap_mem a

private lemma CyclicInvariantDivisor.ordered_family_iso_refl_1 (pl : ResidueMetricCompatibility) (cells : CoreHypotheses) {M : CyclicInvariantDivisor R g n} (hM : M.theta_value_entry_nonvanishing) :
    M.OrderedFamilyIso M 1 AlgEquiv.refl := by
  refine ⟨⟨(cells.specializes_to_endomorphism_polynomial.submodule_eq_2 R).1, ?_⟩, fun i j => ?_⟩
  · ext y
    simp
  · exact (((pl R g M.toFixedPairDecomposition hM.1).2 (M.val i) (hM.2 i)).2.1 j).symm

private lemma CyclicInvariantDivisor.exists_period_endomorphism (pl : ResidueMetricCompatibility) (cells : CoreHypotheses) {M : CyclicInvariantDivisor R g n} (hM : M.theta_value_entry_nonvanishing) (μ : Rˣ) :
    ∃ M' Φ, M'.theta_value_entry_nonvanishing ∧ M.ScaleHierarchy μ M' ∧ M.OrderedFamilyIso M' μ Φ ∧ ∀ S, M.IsForm_1 S → M'.IsForm_1 S := by
  obtain ⟨C', Φ, hC', aev_102, hiso, hΦ, -, hN, hE⟩ := (cells.specializes_to_endomorphism_polynomial.core_identity_2 R g M.toFixedPairDecomposition hM.1).2.2.2.2.1 μ
  have wed_100 : (⟨C', fun i j => (μ : R) ^ j * M.val i j⟩ : CyclicInvariantDivisor R g n).theta_value_entry_nonvanishing :=
    ⟨hC', fun i => differential_generic_point_scale aev_102 hΦ (hM.2 i)⟩
  refine ⟨⟨C', fun i j => (μ : R) ^ j * M.val i j⟩, Φ, wed_100, CyclicInvariantDivisor.exists_scaled_hierarchy.2 ⟨aev_102, fun _ _ => rfl⟩,
    ⟨hiso, fun i j => ?_⟩, fun S hS => ⟨⟨hC', hE hS.1.2.1, hN hS.1.2.2.1, aev_102.1.trans hS.1.2.2.2⟩, wed_100⟩⟩
  change M.val i j = value_1 (fun j => (μ : R) ^ j * M.val i j) (Φ (M.f j))
  rw [value_eq_of_coeff_twist hΦ]
  exact (((pl R g _ hM.1).2 _ (hM.2 i)).2.1 j).symm

private lemma CyclicInvariantDivisor.OrderedFamilyIso.symm (pl : ResidueMetricCompatibility) (cells : CoreHypotheses) {M D : CyclicInvariantDivisor R g n} (hM : M.theta_value_entry_nonvanishing)
    (hD : D.theta_value_entry_nonvanishing) {μ : Rˣ} {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (h : M.OrderedFamilyIso D μ Φ) : D.OrderedFamilyIso M μ⁻¹ Φ.symm := by
  refine ⟨⟨(((cells.specializes_to_endomorphism_polynomial.submodule_eq_2 R).2 μ).2 Φ h.1.1).1, ?_⟩, fun i j => ?_⟩
  · rw [← h.1.2, Subalgebra.map_map]
    ext y
    simp
  · have hy : Φ.symm (D.f j) ∈ M.ring := by
      have hf : D.f j ∈ D.ring := Algebra.subset_adjoin ⟨j, rfl⟩
      rw [← h.1.2] at hf
      obtain ⟨x, hx, hxe⟩ := Subalgebra.mem_map.1 hf
      have : x = Φ.symm (D.f j) := by
        rw [← hxe]
        simp
      exact this ▸ hx
    have hF := (((pl R g M.toFixedPairDecomposition hM.1).2 (M.val i) (hM.2 i)).2.2.2.2.2 D.toFixedPairDecomposition μ Φ hD.1 h.1).2
      (D.val i) (hD.2 i) (h.2 i) _ hy
    rw [hF, AlgEquiv.apply_symm_apply, ((pl R g D.toFixedPairDecomposition hD.1).2 (D.val i) (hD.2 i)).2.1 j]

private lemma CyclicInvariantDivisor.OrderedFamilyIso.point_transfer_of_ordered_family_iso (pl : ResidueMetricCompatibility) (cells : CoreHypotheses) {M D : CyclicInvariantDivisor R g n} (hM : M.theta_value_entry_nonvanishing)
    (hD : D.theta_value_entry_nonvanishing) {μ : Rˣ} {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (h : M.OrderedFamilyIso D μ Φ) (hg : M.PointTransferHypotheses) : D.PointTransferHypotheses := by
  intro L _ _ ρ
  refine ⟨fun _ => ⟨?_, ?_⟩, fun _ => ⟨(), by simp⟩⟩
  · obtain ⟨Φ', h_analytic_55, hcomm⟩ := (((cells.specializes_to_endomorphism_polynomial.submodule_eq_2 R).2 μ).2 Φ h.1.1).2.2.1 L ρ
    have h_loc_19058 := ((cells.specializes_to_endomorphism_polynomial.core_identity_2 R g M.toFixedPairDecomposition hM.1).2.2.2.2.2.1 L ρ).2.2.2.2 D.toFixedPairDecomposition μ Φ Φ'
      hD.1 h.1 h_analytic_55 hcomm
    have hic : IsIntegrallyClosed (M.toFixedPairDecomposition.map ρ).ring := ((hg L ρ).1 ⟨(), by simp⟩).1
    change IsIntegrallyClosed (D.toFixedPairDecomposition.map ρ).ring
    rw [← h_loc_19058.2]
    exact IsIntegrallyClosed.of_equiv (AlgEquiv.subalgebraMap Φ' (M.toFixedPairDecomposition.map ρ).ring).toRingEquiv
  · intro i j hij
    have hinj : Function.Injective (M.map ρ).val := ((hg L ρ).1 ⟨(), by simp⟩).2
    apply hinj
    change ρ ∘ M.val i = ρ ∘ M.val j
    change ρ ∘ D.val i = ρ ∘ D.val j at hij
    funext k
    simp only [Function.comp_apply, h.2 i k, h.2 j k]
    rw [← ((pl R g D.toFixedPairDecomposition hD.1).2 (D.val i) (hD.2 i)).2.2.2.2.1 L ρ |>.2,
      ← ((pl R g D.toFixedPairDecomposition hD.1).2 (D.val j) (hD.2 j)).2.2.2.2.1 L ρ |>.2, hij]

private lemma CyclicInvariantDivisor.OrderedFamilyIso.reduction_of_canonical_height_hypotheses (pl : ResidueMetricCompatibility) {M D : CyclicInvariantDivisor R g n} (hM : M.theta_value_entry_nonvanishing)
    (hD : D.theta_value_entry_nonvanishing) {μ : Rˣ} {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (h : M.OrderedFamilyIso D μ Φ) (hb : M.CoprimeTripleSequence) : D.CoprimeTripleSequence := by
  obtain ⟨T, hT, h_loc_547⟩ := hb
  have hc := h.1.1 (-1) T (fun m hm => hT.2 m (by simpa using hm))
  refine ⟨(μ : R) • Φ T, ⟨?_, fun m hm => ?_⟩, fun j hj => ⟨?_, fun i => ?_⟩⟩
  · have h1 : (-((1 : ℕ) : ℤ)) = -1 := by simp
    rw [HahnSeries.coeff_smul, h1, hc.2, smul_eq_mul, show T.coeff (-1) = 1 by simpa using hT.1, mul_one,
      ← Units.val_mul, zpow_neg_one, mul_inv_cancel, Units.val_one]
  · rw [HahnSeries.coeff_smul, hc.1 m (by simpa using hm), smul_zero]
  · rw [laurent_smul_pow, ← map_pow]
    refine smul_mem_laurent_subalgebra _ _ ?_
    rw [← h.1.2]
    exact Subalgebra.mem_map.2 ⟨_, (h_loc_547 j hj).1, rfl⟩
  · rw [laurent_smul_pow, ← map_pow, value_smul_of_weighted_homogeneous,
      ← (((pl R g M.toFixedPairDecomposition hM.1).2 (M.val i) (hM.2 i)).2.2.2.2.2 D.toFixedPairDecomposition μ Φ hD.1 h.1).2
        (D.val i) (hD.2 i) (h.2 i) _ (h_loc_547 j hj).1, (h_loc_547 j hj).2 i, mul_zero]

private lemma CyclicInvariantDivisor.OrderedFamilyIso.trans (pl : ResidueMetricCompatibility) (cells : CoreHypotheses) {M D D' : CyclicInvariantDivisor R g n}
    (hD : D.theta_value_entry_nonvanishing) (hD' : D'.theta_value_entry_nonvanishing) {μ ν : Rˣ} {Φ Ψ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (h : M.OrderedFamilyIso D μ Φ) (h' : D.OrderedFamilyIso D' ν Ψ) :
    M.OrderedFamilyIso D' (μ * ν) (Φ.trans Ψ) := by
  refine ⟨⟨(((cells.specializes_to_endomorphism_polynomial.submodule_eq_2 R).2 μ).2 Φ h.1.1).2.1 ν Ψ h'.1.1, ?_⟩, fun i j => ?_⟩
  · rw [← h'.1.2, ← h.1.2, Subalgebra.map_map]
    congr 1
  · have hy : Φ (M.f j) ∈ D.ring := by
      rw [← h.1.2]
      exact Subalgebra.mem_map.2 ⟨_, Algebra.subset_adjoin ⟨j, rfl⟩, rfl⟩
    rw [h.2 i j, AlgEquiv.trans_apply]
    exact (((pl R g D.toFixedPairDecomposition hD.1).2 (D.val i) (hD.2 i)).2.2.2.2.2 D'.toFixedPairDecomposition ν Ψ hD'.1 h'.1).2
      (D'.val i) (hD'.2 i) (h'.2 i) _ hy

private lemma series_equiv_map_smul (Ψ : R⸨X⸩ ≃ₐ[R] R⸨X⸩) (r : R) (y : R⸨X⸩) : Ψ (r • y) = r • Ψ y := by
  rw [← HahnSeries.C_mul_eq_smul, ← HahnSeries.C_mul_eq_smul, map_mul]
  congr 1
  have h : (algebraMap R R⸨X⸩ r) = HahnSeries.C r := by
    rw [HahnSeries.algebraMap_apply']
    simp
  rw [← h]
  exact Ψ.commutes r

private lemma CyclicInvariantDivisor.pair_decomposition_compatible_1.eval_weighted_homogeneous_scale (cells : CoreHypotheses) {M M' D D' : CyclicInvariantDivisor R g n} (hM : M.theta_value_entry_nonvanishing)
    {μ : Rˣ} {S : Finset ℕ} {b : Fin (2 * g) → R} (hM' : M.ScaleHierarchy μ M') (hD' : D.ScaleHierarchy μ D')
    (hs : M.pair_decomposition_compatible_1 S b D) : ∃ b', M'.pair_decomposition_compatible_1 S b' D' := by
  obtain ⟨⟨⟨analytic_polynomial_condition_of_special_linear, -, h_mem_2232, -⟩, hN, h_loc_2086⟩, h_loc_17076, Φ, ⟨hiso, com_102⟩, pairing_neg_left⟩ := hs
  rw [CyclicInvariantDivisor.exists_scaled_hierarchy] at hM' hD'
  obtain ⟨C₁, witt_lift_equation, -, hC₁, h_loc_4714, h_cont_19, -, -, -⟩ := (cells.specializes_to_endomorphism_polynomial.core_identity_2 R g M.toFixedPairDecomposition hM.1).2.2.2.2.1 μ
  obtain ⟨D₁, h_loc_6094, h_arg_5347, h_le_6526, h_arg_6042, h_cont_57, h_arg_9232, h_loc_9999, -⟩ :=
    (cells.specializes_to_endomorphism_polynomial.core_identity_2 R g D.toFixedPairDecomposition h_loc_17076.1).2.2.2.2.1 μ
  obtain rfl := FixedPairDecomposition.ScaleHierarchy.plane_interpolation_bound hM'.1 hC₁
  obtain rfl := FixedPairDecomposition.ScaleHierarchy.plane_interpolation_bound hD'.1 h_le_6526
  have h_loc_23921 := cells.specializes_to_endomorphism_polynomial.submodule_eq_2 R
  have hsymm := ((h_loc_23921.2 μ).2 witt_lift_equation h_loc_4714.1).1
  have h1 := ((h_loc_23921.2 1).2 Φ hiso.1).2.1 μ h_loc_6094 h_arg_6042.1
  have h2 := ((h_loc_23921.2 μ⁻¹).2 witt_lift_equation.symm hsymm).2.1 _ _ h1
  rw [one_mul, inv_mul_cancel] at h2
  have hf := FixedPairDecomposition.ScaleHierarchy.decomposition_coeff_scale hM'.1 h_cont_19
  have h_loc_18413 : ∀ i, D'.val i = fun j => (μ : R) ^ j * D.val i j := fun i => funext (hD'.2 i)
  have weighted_product_neg_right : M'.fif_100 (fun h : Fin (2 * g) => (μ : R) ^ (2 * g - h.1) * b h) =
      (μ : R) ^ (2 * g) • witt_lift_equation (M.fif_100 b) := by
    simp only [FixedPairDecomposition.fif_100, hf, map_add, map_sum, series_equiv_map_smul, smul_add, Finset.smul_sum, smul_smul]
    congr 1
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [mul_right_comm, ← pow_add, Nat.sub_add_cancel h.2.le]
  have h_loc_16034 : M'.ring.map (witt_lift_equation.symm.trans (Φ.trans h_loc_6094) : R⸨X⸩ →ₐ[R] R⸨X⸩) = D'.ring := by
    rw [← h_arg_6042.2, ← hiso.2, ← h_loc_4714.2, Subalgebra.map_map, Subalgebra.map_map]
    congr 1
    ext y
    simp
  have h_loc_7725 : (witt_lift_equation.symm.trans (Φ.trans h_loc_6094)) (M'.fif_100 fun h : Fin (2 * g) => (μ : R) ^ (2 * g - h.1) * b h) =
      single (-(2 * g : ℕ) : ℤ) 1 := by
    rw [weighted_product_neg_right, AlgEquiv.trans_apply, AlgEquiv.trans_apply, series_equiv_map_smul, AlgEquiv.symm_apply_apply,
      series_equiv_map_smul, pairing_neg_left, series_equiv_map_smul]
    ext k
    rw [HahnSeries.coeff_smul, h_cont_57, smul_eq_mul, HahnSeries.coeff_single]
    split_ifs with hk
    · subst hk
      rw [mul_one, ← Units.val_pow_eq_pow_val, ← Units.val_mul, zpow_neg, zpow_natCast,
        mul_inv_cancel, Units.val_one]
    · simp
  have h_loc_15962 : D'.theta_value_entry_nonvanishing := ⟨h_arg_5347, fun i => by rw [h_loc_18413 i]; exact differential_generic_point_scale hD'.1 h_cont_57 (h_loc_17076.2 i)⟩
  refine ⟨fun h => (μ : R) ^ (2 * g - h.1) * b h,
    ⟨⟨fun h hh => ?_, h_arg_5347, by rw [hD'.1.1, h_mem_2232], witt_lift_equation.symm.trans (Φ.trans h_loc_6094), ⟨h2, h_loc_16034⟩, h_loc_7725⟩, h_loc_9999 hN,
      by rw [h_arg_9232]; exact h_loc_2086⟩, h_loc_15962, witt_lift_equation.symm.trans (Φ.trans h_loc_6094), ⟨⟨h2, h_loc_16034⟩, fun i j => ?_⟩, h_loc_7725⟩
  · simp [analytic_polynomial_condition_of_special_linear h (hM'.1.1 ▸ hh)]
  · rw [hM'.2 i j, hf j, AlgEquiv.trans_apply, AlgEquiv.trans_apply, series_equiv_map_smul, AlgEquiv.symm_apply_apply,
      series_equiv_map_smul, series_equiv_map_smul, h_loc_18413 i, value_smul_of_weighted_homogeneous, value_eq_of_coeff_twist h_cont_57, ← com_102 i j]

private lemma CyclicInvariantDivisor.exists_unique_compatible_pair (pl : ResidueMetricCompatibility) (cells : CoreHypotheses) {M : CyclicInvariantDivisor R g n} (hg : 0 < g)
    (hM : M.theta_value_entry_nonvanishing) (hs : IsUnit (small g : R)) {S : Finset ℕ} {b : Fin (2 * g) → R} {C' : FixedPairDecomposition R g}
    (hC : M.toFixedPairDecomposition.pair_decomposition_compatible_1 S b C') : ∃! p, M.pair_decomposition_compatible_1 S b ⟨C', p⟩ := by
  obtain ⟨h_loc_10337, hMp⟩ := hM
  have hC' := hC
  obtain ⟨⟨-, h_loc_14091, -, h_loc_6272, h_arg_7388, h_ne_zero_830⟩, -, -⟩ := hC'
  have h2g : IsUnit ((2 * g : ℕ) : R) := by
    refine isUnit_of_dvd_unit (Nat.cast_dvd_cast (Nat.dvd_factorial (by omega) ?_)) hs
    calc 2 * g ≤ 4 * g + 2 := by omega
      _ ≤ (4 * g + 2) ^ 4 := Nat.le_self_pow (by norm_num) _
  have h_loc_23921 := cells.specializes_to_endomorphism_polynomial.submodule_eq_2 R
  have hsymm := (((h_loc_23921.2 1).2 h_loc_6272 h_arg_7388.1).1)
  have hmonic : laurent_series_condition (2 * g) (M.fif_100 b) := by
    have hy : M.fif_100 b = h_loc_6272.symm (single (-(2 * g : ℕ) : ℤ) 1) := by
      rw [← h_ne_zero_830, AlgEquiv.symm_apply_apply]
    have hz : ∀ m < (-(2 * g : ℕ) : ℤ), (single (-(2 * g : ℕ) : ℤ) (1 : R)).coeff m = 0 := fun m hm => by
      simp only [HahnSeries.coeff_single]
      split_ifs with h
      · omega
      · rfl
    have h1 := hsymm _ _ hz
    refine ⟨?_, fun m hm => ?_⟩
    · rw [hy, h1.2]
      simp
    · rw [hy]
      exact h1.1 m hm
  obtain ⟨h_loc_2802, -, huniq⟩ := cells.specializes_to_endomorphism_polynomial.root R (2 * g) (M.fif_100 b) (by omega) h2g hmonic
  have exists_ad_nilpotent_eigenvector_of_row_pairings := fun i => ((pl R g M.toFixedPairDecomposition h_loc_10337).2 (M.val i) (hMp i)).2.2.2.2.2 C' 1 h_loc_6272 h_loc_14091 h_arg_7388
  choose p hp hpu using fun i => (exists_ad_nilpotent_eigenvector_of_row_pairings i).1
  refine ⟨p, ⟨hC, ⟨h_loc_14091, fun i => (hp i).1⟩, h_loc_6272, ⟨h_arg_7388, fun i j => (hp i).2 j⟩, h_ne_zero_830⟩, ?_⟩
  rintro q ⟨-, hqv, h_mem_619, h_arg_2594, h_arg_8605⟩
  have e1 := huniq h_mem_619 ⟨h_arg_2594.1.1, h_arg_8605⟩
  have e0 := huniq h_loc_6272 ⟨h_arg_7388.1, h_ne_zero_830⟩
  have e : h_mem_619 = h_loc_6272 := e1.trans e0.symm
  subst e
  funext i
  exact hpu i (q i) ⟨hqv.2 i, h_arg_2594.2 i⟩

private lemma CyclicInvariantDivisor.OrderedFamilyIso.map (pl : ResidueMetricCompatibility) (cells : CoreHypotheses) {M D : CyclicInvariantDivisor R g n} (hM : M.theta_value_entry_nonvanishing)
    (hD : D.theta_value_entry_nonvanishing) {μ : Rˣ} {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (h : M.OrderedFamilyIso D μ Φ) {R' : Type} [CommRing R'] (ρ : R →+* R') :
    ∃ Φ' : R'⸨X⸩ ≃ₐ[R'] R'⸨X⸩, (M.map ρ).OrderedFamilyIso (D.map ρ) (Units.map (ρ : R →* R') μ) Φ' ∧
      ∀ y : R⸨X⸩, Φ' (y.map ρ) = (Φ y).map ρ := by
  obtain ⟨h_loc_10337, -⟩ := hM
  obtain ⟨h_loc_1476, h_loc_6066⟩ := hD
  obtain ⟨Φ', h_analytic_55, hcomm⟩ := (((cells.specializes_to_endomorphism_polynomial.submodule_eq_2 R).2 μ).2 Φ h.1.1).2.2.1 R' ρ
  have h_loc_19058 := ((cells.specializes_to_endomorphism_polynomial.core_identity_2 R g M.toFixedPairDecomposition h_loc_10337).2.2.2.2.2.1 R' ρ).2.2.2.2 D.toFixedPairDecomposition μ Φ Φ' h_loc_1476
    h.1 h_analytic_55 hcomm
  refine ⟨Φ', ⟨h_loc_19058, fun i j => ?_⟩, hcomm⟩
  show ρ (M.val i j) = value_1 (ρ ∘ D.val i) (Φ' ((M.f j).map ρ))
  rw [hcomm, (((pl R g D.toFixedPairDecomposition h_loc_1476).2 (D.val i) (h_loc_6066 i)).2.2.2.2.1 R' ρ).2, h.2 i j]

private lemma CyclicInvariantDivisor.normalized_gap_basis_map (pl : ResidueMetricCompatibility) (cells : CoreHypotheses) {M : CyclicInvariantDivisor R g n} (hM : M.theta_value_entry_nonvanishing)
    {R' : Type} [CommRing R'] (ρ : R →+* R') : (M.map ρ).theta_value_entry_nonvanishing := by
  obtain ⟨hC, hp⟩ := hM
  exact ⟨((cells.specializes_to_endomorphism_polynomial.core_identity_2 R g M.toFixedPairDecomposition hC).2.2.2.2.2.1 R' ρ).1,
    fun i => (((pl R g M.toFixedPairDecomposition hC).2 (M.val i) (hp i)).2.2.2.2.1 R' ρ).1⟩

private lemma FixedPairDecomposition.binary_polynomial_value_map (C : FixedPairDecomposition R g) {a : ℕ} (b : Fin a → R) {R' : Type} [CommRing R'] (ρ : R →+* R') :
    (C.map ρ).fif_100 (ρ ∘ b) = (C.fif_100 b).map ρ := by
  ext k
  simp [FixedPairDecomposition.fif_100, FixedPairDecomposition.map, HahnSeries.map]

private lemma CyclicInvariantDivisor.pair_decomposition_compatible_1.map (pl : ResidueMetricCompatibility) (cells : CoreHypotheses) {M D : CyclicInvariantDivisor R g n} (hM : M.theta_value_entry_nonvanishing)
    {S : Finset ℕ} {b : Fin (2 * g) → R} (hs : M.pair_decomposition_compatible_1 S b D) {R' : Type} [CommRing R'] (ρ : R →+* R') :
    (M.map ρ).pair_decomposition_compatible_1 S (ρ ∘ b) (D.map ρ) := by
  obtain ⟨⟨⟨analytic_polynomial_condition_of_special_linear, h_loc_17076, h_mem_2232, -⟩, hN, h_loc_2086⟩, h_loc_18413, Φ, hiso, pairing_neg_left⟩ := hs
  obtain ⟨Φ', h_loc_19058, hcomm⟩ := CyclicInvariantDivisor.OrderedFamilyIso.map pl cells hM h_loc_18413 hiso ρ
  rw [map_one] at h_loc_19058
  have hD := (cells.specializes_to_endomorphism_polynomial.core_identity_2 R g D.toFixedPairDecomposition h_loc_17076).2.2.2.2.2.1 R' ρ
  have weighted_product_neg_right : Φ' ((M.map ρ).toFixedPairDecomposition.fif_100 (ρ ∘ b)) = single (-(2 * g : ℕ) : ℤ) 1 := by
    rw [show (M.map ρ).toFixedPairDecomposition = M.toFixedPairDecomposition.map ρ from rfl, FixedPairDecomposition.binary_polynomial_value_map, hcomm, pairing_neg_left]
    ext k
    simp [HahnSeries.map, HahnSeries.coeff_single]
  refine ⟨⟨⟨fun h hh => ?_, hD.1, h_mem_2232, Φ', h_loc_19058.1, weighted_product_neg_right⟩, hD.2.2.1 hN, ?_⟩,
    CyclicInvariantDivisor.normalized_gap_basis_map pl cells h_loc_18413 ρ, Φ', h_loc_19058, weighted_product_neg_right⟩
  · show ρ (b h) = 0
    rw [analytic_polynomial_condition_of_special_linear h hh, map_zero]
  · show IsUnit (D.toFixedPairDecomposition.map ρ).exists_section_derivative_matrix
    rw [hD.2.1]
    exact h_loc_2086.map ρ

theorem finite_integrality_criterion : abstract_criterion := by
  intro finite_condition_of_radial_contraction pl R _ g n M hg hM
  have cells := finite_condition_of_radial_contraction.cells
  refine ⟨CyclicInvariantDivisor.ordered_family_iso_refl_1 pl cells hM, CyclicInvariantDivisor.exists_period_endomorphism pl cells hM, fun _ _ _ => CyclicInvariantDivisor.ScaleHierarchy.plane_interpolation_bound,
    fun D μ Φ hD h => ⟨CyclicInvariantDivisor.OrderedFamilyIso.symm pl cells hM hD h, CyclicInvariantDivisor.OrderedFamilyIso.point_transfer_of_ordered_family_iso pl cells hM hD h,
      CyclicInvariantDivisor.OrderedFamilyIso.reduction_of_canonical_height_hypotheses pl hM hD h, fun D' ν Ψ hD' h' => CyclicInvariantDivisor.OrderedFamilyIso.trans pl cells hD hD' h h'⟩,
    fun _ _ _ _ _ _ hM' hD' hs => CyclicInvariantDivisor.pair_decomposition_compatible_1.eval_weighted_homogeneous_scale cells hM hM' hD' hs,
    fun hs _ _ _ hC => CyclicInvariantDivisor.exists_unique_compatible_pair pl cells hg hM hs hC,
    fun R' _ ρ => ⟨CyclicInvariantDivisor.normalized_gap_basis_map pl cells hM ρ, fun _ _ _ hs => CyclicInvariantDivisor.pair_decomposition_compatible_1.map pl cells hM hs ρ,
      fun D μ Φ hD h => (CyclicInvariantDivisor.OrderedFamilyIso.map pl cells hM hD h ρ).imp fun _ h => h.1⟩⟩

end w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility.DerivationEmbeddingInvariance
