import Mathlib
import P.CubicSplittingHeightData_M33870
import P.FrobeniusScalingOfPowMemSubring_M96595
import P.GaloisCharacterOnIdealMul_M43736
import P.FrobeniusRootOfUnity_M68724
import P.InertiaEqBot_M46765
import P.InertiaEqBotIffRamificationIdxEqOne_M90195

namespace Deduction_1

namespace two_operator_vanishing_principle

open NumberField NumberField.InfinitePlace

noncomputable section

private theorem galois_character_prime_pow {K L : Type} [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] [IsGalois K L] (ψ : Gal(L/K) →* ℂˣ) {p : Ideal (𝓞 K)}
    (hp : p.IsMaximal) (hp0 : p ≠ ⊥) (n : ℕ) :
    galois_character_on_ideal K L ψ (p ^ n) = (ψ (frobenius_scaling_of_pow_mem_subring K L p) : ℂ) ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, Ideal.one_eq_top, galois_character_top]
  | succ n ih =>
    have hpn : p ^ n ≠ ⊥ := pow_ne_zero n hp0
    rw [pow_succ, galois_character_on_ideal_mul ψ hpn hp0, ih, ideal_character_eq_frobenius ψ hp hp0, pow_succ]

private theorem rel_norm_maximal_eq_pow_inertia_deg {K E : Type} [Field K] [NumberField K] [Field E]
    [NumberField E] [Algebra K E] (P : Ideal (𝓞 E)) [P.IsMaximal] :
    Ideal.relNorm (𝓞 K) P = (P.under (𝓞 K)) ^ P.inertiaDeg (𝓞 K) := by
  have : PerfectField (FractionRing (𝓞 K)) := inferInstance
  exact Ideal.relNorm_eq_pow_of_isMaximal P (P.under (𝓞 K))

private theorem galois_character_tower_compatibility {K E L L' : Type} [Field K] [NumberField K]
    [Field E] [NumberField E] [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra K E]
    [Algebra E L'] [Algebra K L'] [Algebra K L] [Algebra L L'] [IsScalarTower K E L']
    [IsScalarTower K L L'] [IsGalois K L] [IsGalois K L'] [IsGalois E L']
    (hab : ∀ a b : Gal(L'/K), a * b = b * a) (ψ : Gal(L/K) →* ℂˣ) {Q : ℕ} {ζ : 𝓞 L'}
    (hζ : ζ ^ Q = 1) (P : Ideal (𝓞 E)) (h_loc_542 : P.IsMaximal) (hPQ : ((Q : ℕ) : 𝓞 E) ∉ P)
    (h_loc_2301 : ¬ ideal_galois_condition K L' (P.under (𝓞 K))) :
    ∃ g : Gal(L'/E), galois_character_on_ideal K L ψ (Ideal.relNorm (𝓞 K) P) =
      ψ ((g.restrictScalars K).restrictNormal L) ∧ g • ζ = ζ ^ Ideal.absNorm P := by
  set p := P.under (𝓞 K) with h_loc_5588
  have projection_intertwines_matrix : p.IsMaximal := Ideal.IsMaximal.under (𝓞 K) P
  have hp0 : p ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField projection_intertwines_matrix (RingOfIntegers.not_isField K)
  obtain ⟨P', h_monic_46, h_arg_1999⟩ : ∃ P' : Ideal (𝓞 L'), P'.IsMaximal ∧ P'.LiesOver P :=
    Ideal.exists_maximal_ideal_liesOver_of_isIntegral P
  have h_loc_15560 : P'.under (𝓞 E) = P := (Ideal.LiesOver.over (P := P') (p := P)).symm
  have h_loc_9184 : P'.under (𝓞 K) = p := by rw [h_loc_5588, ← h_loc_15560, Ideal.under_under]
  have h_loc_9610 : P'.inertia Gal(L'/K) = ⊥ := inertia_eq_bot_1 h_loc_2301 P' h_loc_9184
  have h_loc_16215 : ¬ ideal_galois_condition E L' P := by
    rintro ⟨entry_condition, h_arg_5271, h_loc_1338, h_ne_zero_368⟩
    apply h_ne_zero_368
    have := h_arg_5271
    have hK : entry_condition.inertia Gal(L'/K) = ⊥ :=
      inertia_eq_bot_1 h_loc_2301 entry_condition (by rw [h_loc_5588, ← h_loc_1338, Ideal.under_under])
    rw [eq_bot_iff]
    intro σ hσ
    have h1 : σ.restrictScalars K ∈ entry_condition.inertia Gal(L'/K) := by
      rw [Ideal.mem_inertia] at hσ ⊢
      exact hσ
    rw [hK, Subgroup.mem_bot] at h1
    rw [Subgroup.mem_bot]
    exact AlgEquiv.restrictScalars_injective K (h1.trans rfl)
  have h_loc_20494 : ∀ a b : Gal(L'/E), a * b = b * a := fun a b =>
    AlgEquiv.restrictScalars_injective K (hab (a.restrictScalars K) (b.restrictScalars K))
  set g := frobenius_scaling_of_pow_mem_subring E L' P with h_arg_11927
  have hg : IsArithFrobAt (𝓞 E) g P' := exists_prime_above h_loc_20494 h_loc_542 h_loc_16215 P' h_loc_15560
  set F := frobenius_scaling_of_pow_mem_subring K L' p with h_loc_13165
  have hF : IsArithFrobAt (𝓞 K) F P' := exists_prime_above hab projection_intertwines_matrix h_loc_2301 P' h_loc_9184
  have constantH_1 : g.restrictScalars K = F ^ P.inertiaDeg (𝓞 K) := by
    have h := galois_tower_prime_relation (K := K) P' g hg F hF
    rw [h_loc_9610, Subgroup.mem_bot, h_loc_15560, mul_inv_eq_one] at h
    exact h
  set P'' := P'.under (𝓞 L) with h_arg_6251
  have h_loc_14004 : P''.under (𝓞 K) = p := by rw [Ideal.under_under, h_loc_9184]
  have local_measure_eq : IsArithFrobAt (𝓞 K) (F.restrictNormal L) P'' :=
    galois_tower_prime_comparison P' F hF
  have h_loc_13733 : ∀ a b : Gal(L/K), a * b = b * a := by
    intro a b
    obtain ⟨a', rfl⟩ := AlgEquiv.restrictNormalHom_surjective (F := K) (K₁ := L) L' a
    obtain ⟨b', rfl⟩ := AlgEquiv.restrictNormalHom_surjective (F := K) (K₁ := L) L' b
    rw [← map_mul, ← map_mul, hab]
  have h_mem_793 : P''.inertia Gal(L/K) = ⊥ := by
    rw [is_admissible_shift.inertia_eq_bot_iff_ramification_idx_eq_one]
    have h1 : P'.ramificationIdx (𝓞 K) = 1 := is_admissible_shift.inertia_eq_bot_iff_ramification_idx_eq_one.mp h_loc_9610
    have h2 := Ideal.ramificationIdx_tower (R := 𝓞 K) (q := P'') (r := P')
    rw [h1] at h2
    exact Nat.eq_one_of_mul_eq_one_right h2.symm
  have h_loc_3966 : frobenius_scaling_of_pow_mem_subring K L p = F.restrictNormal L := by
    rw [← h_loc_14004]
    exact galois_eq_of_trivial_inertia h_loc_13733 P'' h_mem_793 _ local_measure_eq
  refine ⟨g, ?_, ?_⟩
  · rw [rel_norm_maximal_eq_pow_inertia_deg P, galois_character_prime_pow ψ projection_intertwines_matrix hp0, h_loc_3966, constantH_1]
    have h3 : (F ^ P.inertiaDeg (𝓞 K)).restrictNormal L =
        (F.restrictNormal L) ^ P.inertiaDeg (𝓞 K) :=
      map_pow (AlgEquiv.restrictNormalHom (F := K) (K₁ := L') L) F _
    rw [h3, map_pow, Units.val_pow_eq_pow_val]
  · have h_loc_22153 : ((Q : ℕ) : 𝓞 L') ∉ P' := by
      intro h
      apply hPQ
      rw [← h_loc_15560, Ideal.under, Ideal.mem_comap, map_natCast]
      exact h
    rw [frobenius_root_of_unity g P' hg hζ h_loc_22153, h_loc_15560]

theorem galois_tower_place_comparison {K E L L' : Type} [Field K] [NumberField K] [Field E]
    [NumberField E] [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra K E]
    [Algebra E L'] [Algebra K L'] [Algebra K L] [Algebra L L'] [IsScalarTower K E L']
    [IsScalarTower K L L'] [IsGalois K L] [IsGalois K L'] [IsGalois E L']
    (hab : ∀ a b : Gal(L'/K), a * b = b * a) (ψ : Gal(L/K) →* ℂˣ) {Q : ℕ} {ζ : 𝓞 L'}
    (hζ : ζ ^ Q = 1) {J : Ideal (𝓞 E)} (blo_104 : J ≠ ⊥)
    (h_loc_10616 : IsCoprime J (Ideal.span {(Q : 𝓞 E)}))
    (h_loc_296 : ∀ P : Ideal (𝓞 E), P.IsMaximal → J ≤ P → ¬ ideal_galois_condition K L' (P.under (𝓞 K))) :
    ∃ g : Gal(L'/E), galois_character_on_ideal K L ψ (Ideal.relNorm (𝓞 K) J) =
      ψ ((g.restrictScalars K).restrictNormal L) ∧ g • ζ = ζ ^ Ideal.absNorm J := by
  revert blo_104 h_loc_10616 h_loc_296
  refine UniqueFactorizationMonoid.induction_on_prime J ?_ ?_ ?_
  · intro blo_104
    exact absurd Ideal.zero_eq_bot blo_104
  · intro x hx _ _ _
    rw [Ideal.isUnit_iff.mp hx]
    refine ⟨1, ?_, ?_⟩
    · rw [Ideal.relNorm_top, galois_character_top]
      have h1 : ((1 : Gal(L'/E)).restrictScalars K).restrictNormal L = 1 :=
        map_one ((AlgEquiv.restrictNormalHom (F := K) (K₁ := L') L).comp
          (AlgEquiv.restrictScalarsHom (S := E) (A := L') K))
      rw [h1, map_one, Units.val_one]
    · rw [← Ideal.one_eq_top, map_one, pow_one, one_smul]
  · intro B P hB hP ih blo_104 h_loc_10616 h_loc_296
    have hP0 : P ≠ ⊥ := hP.ne_zero
    have h_loc_542 : P.IsMaximal := ((Ideal.prime_iff_isPrime hP0).mp hP).isMaximal hP0
    have hB0 : B ≠ ⊥ := hB
    have hPQ' : IsCoprime P (Ideal.span {(Q : 𝓞 E)}) := h_loc_10616.of_mul_left_left
    have h_loc_22689 : IsCoprime B (Ideal.span {(Q : 𝓞 E)}) := h_loc_10616.of_mul_left_right
    have hPQ : ((Q : ℕ) : 𝓞 E) ∉ P := by
      intro h
      have h3 : P ⊔ Ideal.span {(Q : 𝓞 E)} = ⊤ := Ideal.isCoprime_iff_sup_eq.mp hPQ'
      exact h_loc_542.ne_top (top_le_iff.mp
        (h3 ▸ sup_le le_rfl ((Ideal.span_singleton_le_iff_mem P).mpr h)))
    have h_loc_21304 : ¬ ideal_galois_condition K L' (P.under (𝓞 K)) := h_loc_296 P h_loc_542 Ideal.mul_le_left
    have h_loc_10222 : ∀ R : Ideal (𝓞 E), R.IsMaximal → B ≤ R →
        ¬ ideal_galois_condition K L' (R.under (𝓞 K)) :=
      fun R hR h_loc_22355 => h_loc_296 R hR (le_trans Ideal.mul_le_right h_loc_22355)
    obtain ⟨g1, h1, h_loc_21736⟩ := galois_character_tower_compatibility hab ψ hζ P h_loc_542 hPQ h_loc_21304
    obtain ⟨g2, h2, h2'⟩ := ih hB0 h_loc_22689 h_loc_10222
    refine ⟨g1 * g2, ?_, ?_⟩
    · have h_le_6114 : Ideal.relNorm (𝓞 K) P ≠ ⊥ := fun h => hP0 (Ideal.relNorm_eq_bot_iff.mp h)
      have hnB : Ideal.relNorm (𝓞 K) B ≠ ⊥ := fun h => hB0 (Ideal.relNorm_eq_bot_iff.mp h)
      rw [map_mul, galois_character_on_ideal_mul ψ h_le_6114 hnB, h1, h2]
      have h4 : ((g1 * g2).restrictScalars K).restrictNormal L =
          (g1.restrictScalars K).restrictNormal L * (g2.restrictScalars K).restrictNormal L :=
        map_mul ((AlgEquiv.restrictNormalHom (F := K) (K₁ := L') L).comp
          (AlgEquiv.restrictScalarsHom (S := E) (A := L') K)) g1 g2
      rw [h4, map_mul, Units.val_mul]
    · rw [mul_smul, h2', smul_pow', h_loc_21736, map_mul, pow_mul]

end

end two_operator_vanishing_principle

end Deduction_1
