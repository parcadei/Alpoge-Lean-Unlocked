import Mathlib
import P.CubicSplittingHeightData_M33870
import P.FrobeniusScalingOfPowMemSubring_M96595
import P.MulNeBotAndCoprime_M51015
import P.IsCyclicOfInjectiveCharacter_M75715
import P.GaloisTowerPrimitiveRoot_M78813
import P.MaximalIdealSubgroupCondition_M34496
import P.PrimeBoundOfDirichletSeries_M52242
import P.ComplexExtensionIdealBound_M50327
import P.ComplexOfPrimitiveRoot_M54518
import P.GaloisCharacterOnIdealMul_M43736

namespace Deduction_1

namespace two_operator_vanishing_principle

open NumberField NumberField.InfinitePlace

noncomputable section

private lemma primitive_pow_eq_iff_zmod_eq {L' : Type} [Field L'] [NumberField L'] {Q : ℕ} {ζ : 𝓞 L'}
    (hζ : IsPrimitiveRoot ζ Q) (hQ : 0 < Q) (a b : ℕ) : ζ ^ a = ζ ^ b ↔ ((a : ZMod Q) = b) := by
  have hfin : IsOfFinOrder ζ := isOfFinOrder_iff_pow_eq_one.mpr ⟨Q, hQ, hζ.pow_eq_one⟩
  rw [ZMod.natCast_eq_natCast_iff, hζ.eq_orderOf]
  exact hfin.pow_eq_pow_iff_modEq

private lemma is_coprime_of_not_le_maximal {R : Type} [CommRing R] (P A : Ideal R) (hP : P.IsMaximal)
    (h : ¬ A ≤ P) : IsCoprime P A := by
  rw [Ideal.isCoprime_iff_sup_eq]
  by_contra eva_108
  exact h (le_sup_right.trans (hP.eq_of_le eva_108 le_sup_left).ge)

private lemma ideal_mul_ne_bot_1 {R : Type} [CommRing R] [IsDomain R] (I J : Ideal R) (hI : I ≠ ⊥)
    (blo_104 : J ≠ ⊥) : I * J ≠ ⊥ := by
  rw [← Ideal.zero_eq_bot] at hI blo_104 ⊢
  exact mul_ne_zero hI blo_104

private lemma ideal_pow_ne_bot {R : Type} [CommRing R] [IsDomain R] (I : Ideal R) (n : ℕ)
    (hI : I ≠ ⊥) : I ^ n ≠ ⊥ := by
  rw [← Ideal.zero_eq_bot] at hI ⊢
  exact pow_ne_zero n hI

theorem galois_tower_restriction (hH : ideal_character_series_continuation) (h₁ : galois_measure_principle) (h₂ : galois_coefficient_condition)
    {K L L' : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Field L'] [NumberField L'] [Algebra K L] [Algebra L L'] [Algebra K L'] [IsScalarTower K L L']
    [IsGalois K L] [IsGalois K L'] (ψ : Gal(L/K) →* ℂˣ) (hψ : Function.Injective ψ) {Q : ℕ}
    (hQ : Q.Prime) (h_le_3344 : 2 < Q) {ζ : 𝓞 L'} (hζ : IsPrimitiveRoot ζ Q)
    (h_loc_9240 : ∀ g : Gal(L'/K), (∀ x : L, g (algebraMap L L' x) = algebraMap L L' x) → g • ζ = ζ →
      g = 1)
    (hunr : ∀ p : Ideal (𝓞 K), p.IsMaximal → (Q : 𝓞 K) ∉ p → ¬ ideal_galois_condition K L p →
      ¬ ideal_galois_condition K L' p)
    (m : Ideal (𝓞 K)) (hm : m ≠ ⊥) (h_loc_23217 : ∀ p : Ideal (𝓞 K), p.IsMaximal → ideal_galois_condition K L p → m ≤ p)
    {x y : Ideal (𝓞 K)} (hx : x.IsMaximal) (hy : y.IsMaximal) (hxm : IsCoprime x m)
    (h_loc_22616 : IsCoprime y m) (hxQ : (Q : 𝓞 K) ∉ x) (h_loc_22216 : (Q : 𝓞 K) ∉ y) (c : ℕ)
    (hσ : frobenius_scaling_of_pow_mem_subring K L x = frobenius_scaling_of_pow_mem_subring K L y ^ c)
    (ht : ((Ideal.absNorm x : ℕ) : ZMod Q) = ((Ideal.absNorm y : ℕ) : ZMod Q) ^ c)
    (h_loc_11950 : orderOf (frobenius_scaling_of_pow_mem_subring K L y) ∣ orderOf ((Ideal.absNorm y : ℕ) : ZMod Q)) :
    ideal_congruent K L m x (y ^ c) := by
  classical
  have hab : ∀ a b : Gal(L/K), a * b = b * a := fun a b => hψ (by rw [map_mul, map_mul, mul_comm])
  have h_ne_zero_368 : 0 < Q := hQ.pos
  have : NeZero Q := ⟨hQ.ne_zero⟩
  have h_loc_7915 : ∀ g : Gal(L'/K), ∃ a : ℕ, g • ζ = ζ ^ a := by
    intro g
    have h1 : (g • ζ) ^ Q = 1 := by rw [← smul_pow', hζ.pow_eq_one, smul_one]
    obtain ⟨i, -, hi⟩ := hζ.eq_pow_of_pow_eq_one h1
    exact ⟨i, hi.symm⟩
  have hab' : ∀ a b : Gal(L'/K), a * b = b * a := by
    intro a b
    obtain ⟨i, hi⟩ := h_loc_7915 a
    obtain ⟨j, hj⟩ := h_loc_7915 b
    refine galois_tower_primitive_root hζ h_loc_9240 ?_ ?_
    · change AlgEquiv.restrictNormalHom L (a * b) = AlgEquiv.restrictNormalHom L (b * a)
      rw [map_mul, map_mul, hab]
    · rw [mul_smul, mul_smul, hi, hj, smul_pow', smul_pow', hi, hj, ← pow_mul, ← pow_mul, mul_comm]
  have hnr : ∀ p : Ideal (𝓞 K), p.IsMaximal → IsCoprime p m → ¬ ideal_galois_condition K L p := by
    intro p hp projection_intertwines_matrix hr
    have hle := h_loc_23217 p hp hr
    rw [Ideal.isCoprime_iff_sup_eq, sup_eq_left.mpr hle] at projection_intertwines_matrix
    exact hp.ne_top projection_intertwines_matrix
  have hxL := hnr x hx hxm
  have hyL := hnr y hy h_loc_22616
  have h_le_8222 := hunr x hx hxQ hxL
  have h_loc_17034 := hunr y hy h_loc_22216 hyL
  obtain ⟨hxr, hxz⟩ := galois_primitive_root_action hζ h_loc_9240 hab hab' hx hxQ hxL h_le_8222
  obtain ⟨hyr, hyz⟩ := galois_primitive_root_action hζ h_loc_9240 hab hab' hy h_loc_22216 hyL h_loc_17034
  have h_loc_22937 : ∀ k : ℕ, frobenius_scaling_of_pow_mem_subring K L' y ^ k • ζ = ζ ^ (Ideal.absNorm y) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, mul_smul, hyz, smul_pow', ih, ← pow_mul, ← pow_succ]
  have hres : ∀ k : ℕ, (frobenius_scaling_of_pow_mem_subring K L' y ^ k).restrictNormal L = frobenius_scaling_of_pow_mem_subring K L y ^ k := by
    intro k
    change AlgEquiv.restrictNormalHom L (frobenius_scaling_of_pow_mem_subring K L' y ^ k) = _
    rw [map_pow]
    exact congrArg (· ^ k) hyr
  have hxy : frobenius_scaling_of_pow_mem_subring K L' x = frobenius_scaling_of_pow_mem_subring K L' y ^ c := by
    refine galois_tower_primitive_root hζ h_loc_9240 ?_ ?_
    · rw [hxr, hres, hσ]
    · rw [hxz, h_loc_22937, primitive_pow_eq_iff_zmod_eq hζ h_ne_zero_368, ht, Nat.cast_pow]
  set H : Subgroup Gal(L'/K) := Subgroup.zpowers (frobenius_scaling_of_pow_mem_subring K L' y) with h_arg_11003
  set E := IntermediateField.fixedField H with h_loc_18443
  have hfix : IntermediateField.fixingSubgroup E = H := IntermediateField.fixingSubgroup_fixedField H
  have h_mem_1577 : ∀ g : Gal(L'/E), g.restrictScalars K ∈ H := by
    intro g
    rw [← hfix, IntermediateField.mem_fixingSubgroup_iff]
    intro z hz
    exact g.commutes ⟨z, hz⟩
  have h_loc_22900 : ∀ (g : Gal(L'/E)) (n : ℕ), (g ^ n).restrictScalars K = (g.restrictScalars K) ^ n :=
    fun g n => map_pow (AlgEquiv.restrictScalarsHom K : Gal(L'/E) →* Gal(L'/K)) g n
  have h_loc_1701 : ∀ g : Gal(L'/E), g • ζ = (g.restrictScalars K) • ζ := fun g => rfl
  have h_mem_598 : frobenius_scaling_of_pow_mem_subring K L' x ∈ H := by rw [hxy]; exact Subgroup.pow_mem _ (Subgroup.mem_zpowers _) c
  have h_mem_926 : frobenius_scaling_of_pow_mem_subring K L' y ∈ H := Subgroup.mem_zpowers _
  obtain ⟨LocalScaleSystem, hPx, h_arg_1762⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L') x
  obtain ⟨complex_coordinate_families_condition, h_loc_15097, h_arg_3473⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L') y
  have h_loc_18407 : LocalScaleSystem.under (𝓞 K) = x := ((Ideal.liesOver_iff _ _).mp h_arg_1762).symm
  have h_loc_13779 : complex_coordinate_families_condition.under (𝓞 K) = y := ((Ideal.liesOver_iff _ _).mp h_arg_3473).symm
  obtain ⟨h_loc_22134, h_loc_24704, h_loc_16121⟩ := maximal_ideal_subgroup_condition hab' H hx h_le_8222 h_mem_598 LocalScaleSystem h_loc_18407
  obtain ⟨h_loc_13118, h_loc_23723, h_finite_23⟩ := maximal_ideal_subgroup_condition hab' H hy h_loc_17034 h_mem_926 complex_coordinate_families_condition h_loc_13779
  have h_loc_8057 : ∀ g : Gal(L'/E), ∃ n : ℕ, g = frobenius_scaling_of_pow_mem_subring E L' (complex_coordinate_families_condition.under (𝓞 E)) ^ n := by
    intro g
    obtain ⟨n, hn⟩ := (mem_powers_iff_mem_zpowers).mpr (h_mem_1577 g)
    refine ⟨n, AlgEquiv.restrictScalars_injective K ?_⟩
    rw [h_loc_22900, h_finite_23]
    exact hn.symm
  have h_loc_17587 : ∀ g : Gal(L'/E), g • ζ = ζ → g = 1 := by
    intro g hg
    obtain ⟨n, rfl⟩ := h_loc_8057 g
    rw [h_loc_1701, h_loc_22900, h_finite_23] at hg
    have h2 : ζ ^ (Ideal.absNorm y) ^ n = ζ ^ 1 := by rw [pow_one, ← h_loc_22937]; exact hg
    have h3 := (primitive_pow_eq_iff_zmod_eq hζ h_ne_zero_368 _ _).mp h2
    rw [Nat.cast_pow, Nat.cast_one] at h3
    have h5 : frobenius_scaling_of_pow_mem_subring K L y ^ n = 1 := orderOf_dvd_iff_pow_eq_one.mp (h_loc_11950.trans (orderOf_dvd_of_pow_eq_one h3))
    have abv_100 : frobenius_scaling_of_pow_mem_subring K L' y ^ n = 1 := by
      refine galois_tower_primitive_root hζ h_loc_9240 ?_ ?_
      · rw [hres, h5]
        change (1 : Gal(L/K)) = AlgEquiv.restrictNormalHom L 1
        rw [map_one]
      · rw [hg, one_smul]
    refine AlgEquiv.restrictScalars_injective K ?_
    rw [h_loc_22900, h_finite_23, abv_100]
    rfl
  have : IsCyclic Gal(L'/E) := ⟨⟨frobenius_scaling_of_pow_mem_subring E L' (complex_coordinate_families_condition.under (𝓞 E)), fun g => by
    obtain ⟨n, rfl⟩ := h_loc_8057 g
    exact ⟨n, by simp⟩⟩⟩
  obtain ⟨h_loc_10922, h_arg_595⟩ := exists_injective_complex_character (G := Gal(L'/E))
  obtain ⟨m₀, hm₀, h_arg_3522, exists_det_difference_representation⟩ :=
    prime_bound_of_dirichlet_series hH h₁ h₂ h_loc_10922 h_arg_595 hQ h_le_3344 hζ h_loc_17587
  set X := LocalScaleSystem.under (𝓞 E) with h_loc_21112
  set Y := complex_coordinate_families_condition.under (𝓞 E) with h_loc_21456
  have h_loc_8452 : X.IsMaximal := Ideal.IsMaximal.under _ _
  have h_loc_20673 : Y.IsMaximal := Ideal.IsMaximal.under _ _
  have hx0 : x ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField hx (NumberField.RingOfIntegers.not_isField K)
  have hy0 : y ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField hy (NumberField.RingOfIntegers.not_isField K)
  have h_loc_24386 : X ≠ ⊥ := fun h => hx0 (by rw [← h_loc_22134, h, Ideal.relNorm_bot])
  have h_mem_1528 : Y ≠ ⊥ := fun h => hy0 (by rw [← h_loc_13118, h, Ideal.relNorm_bot])
  have h_loc_20584 : X.under (𝓞 K) = x := by rw [h_loc_21112, Ideal.under_under]; exact h_loc_18407
  have h_mem_1021 : Y.under (𝓞 K) = y := by rw [h_loc_21456, Ideal.under_under]; exact h_loc_13779
  set analytic_condition_on_extension : Ideal (𝓞 E) := m₀ * Ideal.span {(Q : 𝓞 E)} * m.map (algebraMap (𝓞 K) (𝓞 E)) with h_arg_6656
  have h_loc_379 : (Q : 𝓞 E) ≠ 0 := Nat.cast_ne_zero.mpr hQ.ne_zero
  have h_ne_166 : analytic_condition_on_extension ≠ ⊥ := ideal_mul_ne_bot_1 _ _ (ideal_mul_ne_bot_1 _ _ hm₀ (by rwa [Ne, Ideal.span_singleton_eq_bot]))
    (Ideal.map_ne_bot_of_ne_bot hm)
  have h_le_7470 : analytic_condition_on_extension ≤ m₀ := Ideal.mul_le_left.trans Ideal.mul_le_left
  have h_le_7943 : analytic_condition_on_extension ≤ Ideal.span {(Q : 𝓞 E)} := Ideal.mul_le_left.trans Ideal.mul_le_right
  have h_le_181 : analytic_condition_on_extension ≤ m.map (algebraMap (𝓞 K) (𝓞 E)) := Ideal.mul_le_right
  have h_loc_7556 : ∀ (P : Ideal (𝓞 E)) (p : Ideal (𝓞 K)), P.IsMaximal → p.IsMaximal →
      P.under (𝓞 K) = p → (Q : 𝓞 K) ∉ p → IsCoprime p m → ¬ ideal_galois_condition E L' P →
      IsCoprime P analytic_condition_on_extension := by
    intro P p hP hp hPp hpQ projection_intertwines_matrix h_le_7967
    refine IsCoprime.mul_right (IsCoprime.mul_right ?_ ?_) ?_
    · exact is_coprime_of_not_le_maximal P _ hP (fun h => h_le_7967 ((h_arg_3522 P hP).mp h))
    · refine is_coprime_of_not_le_maximal P _ hP (fun h => hpQ ?_)
      rw [← hPp]
      show algebraMap (𝓞 K) (𝓞 E) (Q : 𝓞 K) ∈ P
      rw [map_natCast]
      exact h (Ideal.mem_span_singleton_self _)
    · refine is_coprime_of_not_le_maximal P _ hP (fun h => ?_)
      have hle : m ≤ p := by rw [← hPp]; exact Ideal.map_le_iff_le_comap.mp h
      rw [Ideal.isCoprime_iff_sup_eq, sup_eq_left.mpr hle] at projection_intertwines_matrix
      exact hp.ne_top projection_intertwines_matrix
  have h_loc_8274 : IsCoprime X analytic_condition_on_extension := h_loc_7556 X x h_loc_8452 hx h_loc_20584 hxQ hxm h_loc_24704
  have h_exists_169 : IsCoprime Y analytic_condition_on_extension := h_loc_7556 Y y h_loc_20673 hy h_mem_1021 h_loc_22216 h_loc_22616 h_loc_23723
  have h_loc_4355 : frobenius_scaling_of_pow_mem_subring E L' X = frobenius_scaling_of_pow_mem_subring E L' Y ^ c :=
    AlgEquiv.restrictScalars_injective K (by rw [h_loc_16121, h_loc_22900, h_finite_23, hxy])
  have h_loc_13103 : frobenius_scaling_of_pow_mem_subring E L' Y ^ orderOf (frobenius_scaling_of_pow_mem_subring K L' y) = 1 :=
    AlgEquiv.restrictScalars_injective K (by rw [h_loc_22900, h_finite_23, pow_orderOf_eq_one]; rfl)
  have h_loc_14666 : ∀ n : ℕ, galois_character_on_ideal E L' h_loc_10922 (Y ^ n) = ((h_loc_10922 (frobenius_scaling_of_pow_mem_subring E L' Y ^ n) : ℂˣ) : ℂ) := by
    intro n
    induction n with
    | zero => rw [pow_zero, pow_zero, map_one, Units.val_one, Ideal.one_eq_top, galois_character_top]
    | succ n ih =>
      rw [pow_succ, galois_character_on_ideal_mul h_loc_10922 (ideal_pow_ne_bot _ _ h_mem_1528) h_mem_1528, ih,
        ideal_character_eq_frobenius h_loc_10922 h_loc_20673 h_mem_1528, pow_succ, map_mul, Units.val_mul]
  have hr : 0 < orderOf (frobenius_scaling_of_pow_mem_subring K L' y) := orderOf_pos _
  have h_loc_16502 : c + c * (orderOf (frobenius_scaling_of_pow_mem_subring K L' y) - 1) = orderOf (frobenius_scaling_of_pow_mem_subring K L' y) * c := by
    obtain ⟨s, hs⟩ : ∃ s, orderOf (frobenius_scaling_of_pow_mem_subring K L' y) = s + 1 := ⟨orderOf (frobenius_scaling_of_pow_mem_subring K L' y) - 1, by omega⟩
    rw [hs, Nat.add_sub_cancel]
    ring
  have hlo_102 : ∀ I : Ideal (𝓞 E), I ≠ ⊥ → IsCoprime I analytic_condition_on_extension →
      galois_character_on_ideal E L' h_loc_10922 I = ((h_loc_10922 (frobenius_scaling_of_pow_mem_subring E L' Y ^ c) : ℂˣ) : ℂ) →
      ideal_congruent E L' analytic_condition_on_extension (I * Y ^ (c * (orderOf (frobenius_scaling_of_pow_mem_subring K L' y) - 1))) ⊤ := by
    intro I hI hIc h_arg_14214
    refine (exists_det_difference_representation analytic_condition_on_extension h_ne_166 h_le_7470 h_le_7943 _ (ideal_mul_ne_bot_1 _ _ hI (ideal_pow_ne_bot _ _ h_mem_1528))
      (IsCoprime.mul_left hIc (IsCoprime.pow_left h_exists_169))).mp ?_
    rw [galois_character_on_ideal_mul h_loc_10922 hI (ideal_pow_ne_bot _ _ h_mem_1528), h_arg_14214, h_loc_14666, ← Units.val_mul, ← map_mul,
      ← pow_add, h_loc_16502, pow_mul, h_loc_13103, one_pow, map_one, Units.val_one]
  have hN1 := hlo_102 X h_loc_24386 h_loc_8274 (by rw [ideal_character_eq_frobenius h_loc_10922 h_loc_8452 h_loc_24386, h_loc_4355])
  have hN2 := hlo_102 (Y ^ c) (ideal_pow_ne_bot _ _ h_mem_1528) (IsCoprime.pow_left h_exists_169) (h_loc_14666 c)
  have hXY : ideal_congruent E L' analytic_condition_on_extension X (Y ^ c) :=
    valuation_matches_extension.ideal_congruent_mul_cancel (ideal_pow_ne_bot _ _ h_mem_1528)
      (valuation_matches_extension.ideal_congruent_trans hN1 (valuation_matches_extension.ideal_congruent_symm hN2))
  have hfin := algebra_tower_extension (K := K) (E := E) (L := L) (L' := L')
    (complex_of_primitive_root h_le_3344 hζ) m h_le_181 hXY
  rwa [map_pow, h_loc_22134, h_loc_13118] at hfin

end

end two_operator_vanishing_principle

end Deduction_1
