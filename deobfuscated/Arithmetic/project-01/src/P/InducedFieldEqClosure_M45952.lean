module
public import P.IntermediateValuationConditionHolds_M50325

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1.IntermediateFieldValuation_1

open Topology Filter

section Closure

variable {L' M Γ : Type} [Field L'] [Field M] [Algebra L' M]
  [LinearOrderedCommGroupWithZero Γ] [wed_100 : Valued M Γ]

theorem valuation_ball_mem_nhds_zero {z : M} (hz : z ≠ 0) :
    {y : M | Valued.v y < Valued.v z} ∈ 𝓝 (0 : M) := by
  rw [Valued.mem_nhds_zero]
  refine ⟨Units.mk0 ((Valued.v : Valuation M Γ).restrict z) (by simp [hz]), fun y hy => ?_⟩
  simp only [Set.mem_ofPred_eq, Units.val_mk0] at hy
  exact (Valued.v : Valuation M Γ).restrict_lt_iff.mp hy

theorem exists_valuation_ball_subset {s : Set M} (hs : s ∈ 𝓝 (0 : M)) :
    ∃ z : M, z ≠ 0 ∧ {y : M | Valued.v y < Valued.v z} ⊆ s := by
  obtain ⟨γ, hγ⟩ := Valued.mem_nhds_zero.mp hs
  obtain ⟨z, hz⟩ :=
    MonoidWithZeroHom.ValueGroup₀.restrict₀_surjective
      (.ofClass (Valued.v : Valuation M Γ)) γ.1
  refine ⟨z, ?_, fun y hy => hγ ?_⟩
  · rintro rfl
    exact γ.ne_zero (by rw [← hz]; simp)
  · show (Valued.v : Valuation M Γ).restrict y < γ.1
    rw [← hz, ← Valuation.restrict_def]
    exact (Valued.v : Valuation M Γ).restrict_lt_iff.mpr hy

theorem exists_same_valuation_of_mem_closure {S : Set M} {e : M} (he : e ∈ closure S)
    (he0 : e ≠ 0) : ∃ a ∈ S, Valued.v a = Valued.v e := by
  have h := Valued.locally_const (R := M) (x := e) (by simpa using he0)
  obtain ⟨a, ha, haS⟩ := mem_closure_iff_nhds.mp he _ h
  exact ⟨a, haS, ha⟩

include wed_100 in
def induced_intermediate_field (A : IntermediateField L' M) : IntermediateField L' M where
  toSubsemiring := A.toSubfield.toSubring.topologicalClosure.toSubsemiring
  algebraMap_mem' c := subset_closure (A.algebraMap_mem c)
  inv_mem' x hx := by
    change x⁻¹ ∈ closure (A : Set M)
    change x ∈ closure (A : Set M) at hx
    rcases eq_or_ne x 0 with rfl | hx0
    · rw [inv_zero]
      exact subset_closure A.zero_mem
    · have h := mem_closure_image (continuousAt_inv₀ hx0) hx
      refine closure_mono ?_ h
      rintro _ ⟨a, ha, rfl⟩
      exact A.inv_mem ha

include wed_100 in
theorem induced_field_eq_closure (A : IntermediateField L' M) :
    (induced_intermediate_field A : Set M) = closure (A : Set M) := rfl

include wed_100 in
theorem le_induced_intermediate_field (A : IntermediateField L' M) : A ≤ induced_intermediate_field A := by
  intro x hx
  rw [← SetLike.mem_coe, induced_field_eq_closure]
  exact subset_closure hx

theorem discrete_value_in_induced_field (A : IntermediateField L' M) {π : M}
    (uniformizer_ne_zero_1 : π ≠ 0) (h_loc_6046 : Valued.v π < 1)
    (com_102 : ∀ a ∈ A, a ≠ 0 → ∃ n : ℤ, Valued.v a = Valued.v π ^ n) {x : M}
    (hx : x ∈ induced_intermediate_field A) (hx0 : x ≠ 0) (hx1 : Valued.v x ≤ 1) :
    ∃ n : ℕ, Valued.v x = Valued.v π ^ n := by
  rw [← SetLike.mem_coe, induced_field_eq_closure] at hx
  obtain ⟨a, h_le_6884, ha⟩ := exists_same_valuation_of_mem_closure hx hx0
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [map_zero, eq_comm, Valuation.zero_iff] at ha
    exact hx0 ha
  obtain ⟨n, hn⟩ := com_102 a h_le_6884 ha0
  have h_lt_175 : 0 < Valued.v π := by
    rw [zero_lt_iff]
    exact (Valuation.ne_zero_iff _).2 uniformizer_ne_zero_1
  have form_nonneg_of_mem : 0 ≤ n := by
    by_contra h
    have h1 := one_lt_zpow_of_neg₀ h_lt_175 h_loc_6046 (not_le.1 h)
    rw [← hn, ha] at h1
    exact absurd hx1 (not_le.2 h1)
  refine ⟨n.toNat, ?_⟩
  rw [← ha, hn, ← zpow_natCast, Int.toNat_of_nonneg form_nonneg_of_mem]

theorem is_dvr_of_valuation_zpowers (A : IntermediateField L' M) {π : M}
    (h_mem_2018 : π ∈ A) (uniformizer_ne_zero_1 : π ≠ 0) (h_loc_6046 : Valued.v π < 1)
    (com_102 : ∀ a ∈ A, a ≠ 0 → ∃ n : ℤ, Valued.v a = Valued.v π ^ n) :
    IsDiscreteValuationRing
      ((Valued.v : Valuation M Γ).valuationSubring.comap (algebraMap (induced_intermediate_field A) M)) := by
  set R := (Valued.v : Valuation M Γ).valuationSubring.comap (algebraMap (induced_intermediate_field A) M)
  have hcoe : ∀ r s : R, (((r * s : R) : induced_intermediate_field A) : M) =
      ((r : induced_intermediate_field A) : M) * ((s : induced_intermediate_field A) : M) := fun _ _ => rfl
  have hle : ∀ r : R, Valued.v ((r : induced_intermediate_field A) : M) ≤ 1 := fun r => r.2
  have hunit : ∀ r : R, Valued.v ((r : induced_intermediate_field A) : M) = 1 → IsUnit r := by
    intro r hr
    have h_loc_13075 : (r : induced_intermediate_field A) ≠ 0 := by
      intro h
      rw [h, ZeroMemClass.coe_zero, map_zero] at hr
      exact zero_ne_one hr
    let s : R := ⟨(r : induced_intermediate_field A)⁻¹, by
      show Valued.v (((r : induced_intermediate_field A)⁻¹ : induced_intermediate_field A) : M) ≤ 1
      rw [IntermediateField.coe_inv, map_inv₀, hr, inv_one]⟩
    refine IsUnit.of_mul_eq_one s ?_
    apply Subtype.ext
    exact mul_inv_cancel₀ h_loc_13075
  have h_loc_11524 : ∀ r : R, IsUnit r → Valued.v ((r : induced_intermediate_field A) : M) = 1 := by
    rintro r ⟨u, rfl⟩
    have h1 := congrArg (fun t : R => Valued.v ((t : induced_intermediate_field A) : M)) u.mul_inv
    simp only [hcoe, map_mul] at h1
    have h2 : Valued.v (((1 : R) : induced_intermediate_field A) : M) = 1 := by
      show Valued.v (1 : M) = 1
      exact map_one _
    rw [h2] at h1
    refine le_antisymm (hle _) ?_
    by_contra h
    have h3 := mul_lt_one_of_lt_of_le (not_le.1 h) (hle ((u⁻¹ : Rˣ) : R))
    rw [h1] at h3
    exact lt_irrefl _ h3
  have h_lt_175 : 0 < Valued.v π := by
    rw [zero_lt_iff]
    exact (Valuation.ne_zero_iff _).2 uniformizer_ne_zero_1
  have ten_101 : ∀ r : R, r ≠ 0 →
      ∃ n : ℕ, Valued.v ((r : induced_intermediate_field A) : M) = Valued.v π ^ n := by
    intro r hr
    refine discrete_value_in_induced_field A uniformizer_ne_zero_1 h_loc_6046 com_102 (r : induced_intermediate_field A).2 ?_ (hle r)
    intro h
    exact hr (Subtype.ext (Subtype.ext h))
  let ϖ : R := ⟨⟨π, le_induced_intermediate_field A h_mem_2018⟩, le_of_lt h_loc_6046⟩
  have hϖ : Irreducible ϖ := by
    refine ⟨fun h => ?_, fun a b hab => ?_⟩
    · have := h_loc_11524 ϖ h
      exact (ne_of_lt h_loc_6046) this
    · have wed_100 := congrArg (fun t : R => Valued.v ((t : induced_intermediate_field A) : M)) hab
      simp only [hcoe, map_mul] at wed_100
      have ha0 : a ≠ 0 := by
        rintro rfl
        rw [zero_mul] at hab
        exact uniformizer_ne_zero_1 (congrArg (fun t : R => ((t : induced_intermediate_field A) : M)) hab)
      have analytic_polynomial_condition_of_special_linear : b ≠ 0 := by
        rintro rfl
        rw [mul_zero] at hab
        exact uniformizer_ne_zero_1 (congrArg (fun t : R => ((t : induced_intermediate_field A) : M)) hab)
      obtain ⟨i, hi⟩ := ten_101 a ha0
      obtain ⟨j, hj⟩ := ten_101 b analytic_polynomial_condition_of_special_linear
      rw [hi, hj, ← pow_add] at wed_100
      have hij : 1 = i + j := (pow_right_strictAnti₀ h_lt_175 h_loc_6046).injective (by simpa using wed_100)
      rcases Nat.eq_zero_or_pos i with mul_vec_mem_kernel | mul_vec_mem_kernel
      · left
        exact hunit a (by rw [hi, mul_vec_mem_kernel, pow_zero])
      · right
        exact hunit b (by rw [hj, show j = 0 by omega, pow_zero])
  refine IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization ⟨ϖ, hϖ, ?_⟩
  intro x hx
  obtain ⟨n, hn⟩ := ten_101 x hx
  have h_ne_zero_936 : π ^ n ≠ 0 := pow_ne_zero _ uniformizer_ne_zero_1
  let successor_subspace : induced_intermediate_field A := (x : induced_intermediate_field A) * (⟨π, le_induced_intermediate_field A h_mem_2018⟩ ^ n)⁻¹
  have h_mem_758 : ((successor_subspace : induced_intermediate_field A) : M) = ((x : induced_intermediate_field A) : M) * (π ^ n)⁻¹ := rfl
  have hvu : Valued.v ((successor_subspace : induced_intermediate_field A) : M) = 1 := by
    rw [h_mem_758, map_mul, map_inv₀, map_pow, hn, mul_inv_cancel₀]
    exact pow_ne_zero _ ((Valuation.ne_zero_iff _).2 uniformizer_ne_zero_1)
  let u : R := ⟨successor_subspace, le_of_eq hvu⟩
  obtain ⟨U, hU⟩ := hunit u hvu
  refine ⟨n, U, ?_⟩
  apply Subtype.ext
  apply Subtype.ext
  show π ^ n * ((U : R) : induced_intermediate_field A) = ((x : induced_intermediate_field A) : M)
  rw [hU]
  show π ^ n * (((x : induced_intermediate_field A) : M) * (π ^ n)⁻¹) = _
  rw [mul_comm, mul_assoc, inv_mul_cancel₀ h_ne_zero_936, mul_one]

theorem complete_field_uniformizer_criterion [CompleteSpace M] (A : IntermediateField L' M)
    {π : M} (h_mem_2018 : π ∈ A) (uniformizer_ne_zero_1 : π ≠ 0) (h_loc_6046 : Valued.v π < 1)
    (com_102 : ∀ a ∈ A, a ≠ 0 → ∃ n : ℤ, Valued.v a = Valued.v π ^ n)
    (h_loc_11972 : ∀ z : M, z ≠ 0 → ∃ n : ℕ, Valued.v π ^ n < Valued.v z) :
    HenselianLocalRing
      ((Valued.v : Valuation M Γ).valuationSubring.comap (algebraMap (induced_intermediate_field A) M)) := by
  set E := induced_intermediate_field A with hE
  set R := (Valued.v : Valuation M Γ).valuationSubring.comap (algebraMap E M) with hR
  have h_loc_3608 : ∀ e : E, e ∈ R ↔ Valued.v (e : M) ≤ 1 := fun e => Iff.rfl
  have h_mem_914 : π ∈ E := le_induced_intermediate_field A h_mem_2018
  have h_loc_18649 : (0 : Γ) < Valued.v π := by
    rw [zero_lt_iff, ne_eq, Valuation.zero_iff]; exact uniformizer_ne_zero_1
  have hdisc : ∀ e : E, Valued.v (e : M) < 1 → Valued.v (e : M) ≤ Valued.v π := by
    intro e he
    by_cases h0 : (e : M) = 0
    · rw [h0, map_zero]; exact zero_le
    have nonvanishing_on_closed_ball_of_frequently : (e : M) ∈ closure (A : Set M) := by rw [← induced_field_eq_closure]; exact e.2
    obtain ⟨a, h_le_6884, ha⟩ := exists_same_valuation_of_mem_closure nonvanishing_on_closed_ball_of_frequently h0
    have ha0 : a ≠ 0 := by
      rintro rfl
      rw [map_zero, eq_comm, Valuation.zero_iff] at ha
      exact h0 ha
    obtain ⟨n, hn⟩ := com_102 a h_le_6884 ha0
    rw [← ha, hn] at he ⊢
    rcases n with k | k
    · rcases k with _ | k
      · simp at he
      · rw [Int.ofNat_eq_natCast, zpow_natCast]
        exact pow_le_pow_right_of_le_one' h_loc_6046.le (by omega) |>.trans_eq (pow_one _)
    · exfalso
      rw [zpow_negSucc] at he
      have hp : 0 < Valued.v π ^ (k + 1) := pow_pos h_loc_18649 _
      exact absurd he (not_lt.2 ((one_le_inv₀ hp).2 (pow_le_one₀ h_loc_18649.le h_loc_6046.le)))
  have hunit : ∀ x : R, IsUnit x ↔ Valued.v ((x : E) : M) = 1 := by
    intro x
    constructor
    · rintro ⟨u, rfl⟩
      have h1 : Valued.v (((u : R) : E) : M) * Valued.v ((((u⁻¹ : Rˣ) : R) : E) : M) = 1 := by
        rw [← map_mul]
        have : ((u : R) : E) * (((u⁻¹ : Rˣ) : R) : E) = 1 := by
          rw [← Subring.coe_mul, u.mul_inv]; rfl
        rw [← IntermediateField.coe_mul, this, IntermediateField.coe_one, map_one]
      have ha : Valued.v (((u : R) : E) : M) ≤ 1 := ((h_loc_3608 _).1 (u : R).2)
      have hb : Valued.v ((((u⁻¹ : Rˣ) : R) : E) : M) ≤ 1 :=
        ((h_loc_3608 _).1 ((u⁻¹ : Rˣ) : R).2)
      by_contra eva_108
      have hlt := lt_of_le_of_ne ha eva_108
      have := mul_lt_one_of_lt_of_le hlt hb
      rw [h1] at this
      exact lt_irrefl _ this
    · intro h1
      have hx0 : (x : E) ≠ 0 := by
        intro h; rw [h, IntermediateField.coe_zero, map_zero] at h1; exact zero_ne_one h1
      have hinv : ((x : E)⁻¹) ∈ R := by
        rw [h_loc_3608, IntermediateField.coe_inv, map_inv₀, h1, inv_one]
      exact IsUnit.of_mul_eq_one (⟨_, hinv⟩ : R) (Subtype.ext (mul_inv_cancel₀ hx0))
  let h_loc_3931 : R := ⟨⟨π, h_mem_914⟩, (h_loc_3608 _).2 h_loc_6046.le⟩
  have hdvd : ∀ (n : ℕ) (x : R),
      h_loc_3931 ^ n ∣ x ↔ Valued.v ((x : E) : M) ≤ Valued.v π ^ n := by
    intro n x
    constructor
    · rintro ⟨c, rfl⟩
      have hc : Valued.v ((c : E) : M) ≤ 1 := (h_loc_3608 _).1 c.2
      have : (((h_loc_3931 ^ n * c : R) : E) : M) = π ^ n * ((c : E) : M) := rfl
      rw [this, map_mul, map_pow]
      exact mul_le_of_le_one_right' hc
    · intro hx
      have h_loc_10858 : (π ^ n : M) ≠ 0 := pow_ne_zero _ uniformizer_ne_zero_1
      have h_loc_2773 : ((h_loc_3931 ^ n : R) : E) ≠ 0 := by
        intro h; apply h_loc_10858; exact congrArg (fun e : E => (e : M)) h
      have hc : ((x : E) / ((h_loc_3931 ^ n : R) : E)) ∈ R := by
        rw [h_loc_3608]
        have : (((x : E) / ((h_loc_3931 ^ n : R) : E) : E) : M) = ((x : E) : M) / π ^ n := rfl
        rw [this, map_div₀, map_pow]
        exact div_le_one_of_le₀ hx zero_le
      refine ⟨⟨_, hc⟩, ?_⟩
      apply Subtype.ext
      show (x : E) = ((h_loc_3931 ^ n : R) : E) * ((x : E) / ((h_loc_3931 ^ n : R) : E))
      rw [mul_div_cancel₀ _ h_loc_2773]
  set I : Ideal R := Ideal.span {h_loc_3931} with hI
  have hIn : ∀ (n : ℕ) (x : R), x ∈ (I ^ n • ⊤ : Submodule R R) ↔
      Valued.v ((x : E) : M) ≤ Valued.v π ^ n := by
    intro n x
    rw [smul_eq_mul, Ideal.mul_top, hI, Ideal.span_singleton_pow, Ideal.mem_span_singleton,
      hdvd]
  have h_loc_23801 : IsLocalRing.maximalIdeal R = I := by
    ext x
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, hunit, hI, Ideal.mem_span_singleton,
      ← pow_one h_loc_3931, hdvd, pow_one]
    have hx1 : Valued.v ((x : E) : M) ≤ 1 := (h_loc_3608 _).1 x.2
    constructor
    · intro h; exact hdisc _ (lt_of_le_of_ne hx1 h)
    · intro h heq; rw [heq] at h; exact absurd h_loc_6046 (not_lt.2 h)
  have hclosed : ∀ c r : M, IsClosed {y : M | Valued.v (c - y) ≤ Valued.v r} := by
    intro c r
    have h := Valued.isClosed_closedBall M ((Valued.v : Valuation M Γ).restrict r)
    have heq : {y : M | Valued.v (c - y) ≤ Valued.v r} =
        (fun y => c - y) ⁻¹' {x | (Valued.v : Valuation M Γ).restrict x ≤
          (Valued.v : Valuation M Γ).restrict r} := by
      ext y; simp [Valuation.restrict_le_iff]
    rw [heq]
    exact h.preimage (continuous_const.sub continuous_id)
  have hcomplete : IsAdicComplete I R :=
    { toIsHausdorff := ⟨fun x hx => by
        have h : ∀ n : ℕ, Valued.v ((x : E) : M) ≤ Valued.v π ^ n := fun n =>
          (hIn n x).1 (by simpa using SModEq.sub_mem.1 (hx n))
        by_contra eva_108
        have hx0 : ((x : E) : M) ≠ 0 := by
          intro h0; apply eva_108; apply Subtype.ext; apply Subtype.ext; exact h0
        obtain ⟨n, hn⟩ := h_loc_11972 _ hx0
        exact absurd (h n) (not_le.2 hn)⟩
      toIsPrecomplete := ⟨fun f hf => by
        have hf' : ∀ m n, m ≤ n →
            Valued.v (((f m : E) : M) - ((f n : E) : M)) ≤ Valued.v π ^ m := by
          intro m n hmn
          exact (hIn m (f m - f n)).1 (SModEq.sub_mem.1 (hf hmn))
        set g : ℕ → M := fun n => ((f n : E) : M) with hg
        have h_loc_22550 : CauchySeq g := by
          rw [(Valued.hasBasis_uniformity M Γ).cauchySeq_iff]
          intro γ _
          obtain ⟨z, hz⟩ := MonoidWithZeroHom.ValueGroup₀.restrict₀_surjective
            (.ofClass (Valued.v : Valuation M Γ)) γ.1
          have h_loc_8439 : z ≠ 0 := by
            rintro rfl
            rw [map_zero] at hz
            exact γ.ne_zero hz.symm
          obtain ⟨N, hN⟩ := h_loc_11972 z h_loc_8439
          refine ⟨N, fun m hm n hn => ?_⟩
          show (Valued.v : Valuation M Γ).restrict (g n - g m) < γ.1
          rw [← hz, ← Valuation.restrict_def, Valuation.restrict_lt_iff]
          rcases le_total m n with hmn | hnm
          · rw [← neg_sub, Valuation.map_neg]
            exact (hf' m n hmn).trans_lt
              ((pow_le_pow_right_of_le_one' h_loc_6046.le hm).trans_lt hN)
          · exact (hf' n m hnm).trans_lt
              ((pow_le_pow_right_of_le_one' h_loc_6046.le hn).trans_lt hN)
        obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete h_loc_22550
        have hLE : L ∈ E := by
          rw [← SetLike.mem_coe, induced_field_eq_closure]
          refine isClosed_closure.mem_of_tendsto hL (Eventually.of_forall fun n => ?_)
          rw [← induced_field_eq_closure]
          exact (f n : E).2
        have hball : ∀ n, Valued.v (g n - L) ≤ Valued.v π ^ n := by
          intro n
          have := (hclosed (g n) (π ^ n)).mem_of_tendsto hL
            (eventually_atTop.2 ⟨n, fun m hm => by
              simp only [Set.mem_ofPred_eq, map_pow]
              exact hf' n m hm⟩)
          simpa [map_pow] using this
        have h_loc_16342 : (⟨L, hLE⟩ : E) ∈ R := by
          rw [h_loc_3608]
          show Valued.v L ≤ 1
          have h0 := hball 0
          rw [pow_zero] at h0
          have hg0 : Valued.v (g 0) ≤ 1 := (h_loc_3608 _).1 (f 0).2
          calc Valued.v L = Valued.v (g 0 - (g 0 - L)) := by rw [sub_sub_cancel]
            _ ≤ max (Valued.v (g 0)) (Valued.v (g 0 - L)) := Valuation.map_sub _ _ _
            _ ≤ 1 := max_le hg0 h0
        refine ⟨⟨⟨L, hLE⟩, h_loc_16342⟩, fun n => ?_⟩
        rw [SModEq.sub_mem, hIn]
        exact hball n⟩ }
  have h_loc_20326 : HenselianRing R I := IsAdicComplete.henselianRing R I
  refine { is_henselian := fun p hp a₀ h₁ h₂ => ?_ }
  rw [h_loc_23801] at h₁ ⊢
  exact HenselianRing.is_henselian p hp a₀ h₁ (h₂.map _)

theorem is_closed_valuation_le {X : Type} [TopologicalSpace X] {f g : X → M}
    (hf : Continuous f) (hg : Continuous g) :
    IsClosed {x | Valued.v (f x) ≤ Valued.v (g x)} := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hx
  have hfx : f x ≠ 0 := by
    intro h
    rw [h, map_zero] at hx
    exact not_lt_zero hx
  have h1 : {y : M | Valued.v y = Valued.v (f x)} ∈ 𝓝 (f x) :=
    Valued.locally_const (by simpa using hfx)
  have h2 : {y : M | Valued.v (y - g x) < Valued.v (f x)} ∈ 𝓝 (g x) :=
    ((continuous_id.sub continuous_const).tendsto' (g x) 0 (sub_self _))
      (valuation_ball_mem_nhds_zero hfx)
  filter_upwards [hf.continuousAt h1, hg.continuousAt h2] with y hy1 hy2
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, Set.mem_preimage] at hy1 hy2 ⊢
  rw [hy1]
  have : g y = (g y - g x) + g x := by ring
  rw [this]
  exact Valuation.map_add_lt _ hy2 hx

theorem extend_derivation_to_completion [CompleteSpace M] (A : IntermediateField L' M)
    (d : M → M) (h_le_1245 : ∀ a ∈ A, d a ∈ A)
    (log_height_add_le_of_finrank_le : ∀ a ∈ A, ∀ b ∈ A, d (a + b) = d a + d b)
    (hmul : ∀ a ∈ A, ∀ b ∈ A, d (a * b) = a * d b + b * d a)
    (aeval_smul_of_homogeneous_2 : ∀ (c : L'), ∀ a ∈ A, d (algebraMap L' M c * a) = algebraMap L' M c * d a)
    (hbound : ∀ a ∈ A, Valued.v (d a) ≤ Valued.v a) :
    ∃ h_le_8336 : Derivation L' (induced_intermediate_field A) (induced_intermediate_field A),
      (∀ a ∈ A, ∀ h : a ∈ induced_intermediate_field A, ((h_le_8336 ⟨a, h⟩ : induced_intermediate_field A) : M) = d a) ∧
      ∀ e : induced_intermediate_field A, Valued.v ((h_le_8336 e : induced_intermediate_field A) : M) ≤ Valued.v (e : M) := by
  set E := induced_intermediate_field A with hE
  have h_loc_3018 : ∀ a ∈ A, a ∈ E := fun a ha => le_induced_intermediate_field A ha
  have has_matrix_derivative_at_ratio : d 0 = 0 := by
    have := log_height_add_le_of_finrank_le 0 A.zero_mem 0 A.zero_mem
    rw [add_zero] at this
    exact left_eq_add.mp this
  have h_mem_1239 : ∀ a ∈ A, ∀ b ∈ A, d (a - b) = d a - d b := by
    intro a ha b hb
    have := log_height_add_le_of_finrank_le (a - b) (A.sub_mem ha hb) b hb
    rw [sub_add_cancel] at this
    rw [this, add_sub_cancel_right]
  have hlo_107 : IsClosed (E : Set M) := by rw [hE, induced_field_eq_closure]; exact isClosed_closure
  have : CompleteSpace E := hlo_107.completeSpace_coe
  let e : A → E := fun a => ⟨a, h_loc_3018 a a.2⟩
  let f : A → E := fun a => ⟨d a, h_loc_3018 _ (h_le_1245 a a.2)⟩
  have h_loc_4695 : IsUniformInducing (Subtype.val : E → M) := isUniformInducing_val (E : Set M)
  have h_exists_177 : IsUniformInducing (Subtype.val : A → M) := isUniformInducing_val (A : Set M)
  have he : IsUniformInducing e := (h_loc_4695.of_comp_iff (f := e)).1 h_exists_177
  have h_loc_17519 : DenseRange e := by
    intro x
    have hind : Topology.IsInducing (Subtype.val : E → M) := h_loc_4695.isInducing
    rw [hind.closure_eq_preimage_closure_image, Set.mem_preimage]
    have : Subtype.val '' Set.range e = (A : Set M) := by
      ext y
      constructor
      · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
        exact a.2
      · intro hy
        exact ⟨e ⟨y, hy⟩, ⟨⟨y, hy⟩, rfl⟩, rfl⟩
    rw [this, ← induced_field_eq_closure]
    exact x.2
  have hfu : UniformContinuous f := by
    rw [h_loc_4695.uniformContinuous_iff]
    show UniformContinuous fun a : A => d (a : M)
    change Tendsto _ _ _
    rw [uniformity_eq_comap_nhds_zero M, Filter.tendsto_comap_iff]
    intro s hs
    obtain ⟨z, hz, hzs⟩ := exists_valuation_ball_subset hs
    have hU : {p : A × A | Valued.v ((p.2 : M) - p.1) < Valued.v z} ∈ uniformity A := by
      rw [uniformity_subtype, uniformity_eq_comap_nhds_zero M, Filter.comap_comap]
      exact Filter.preimage_mem_comap (valuation_ball_mem_nhds_zero hz)
    refine Filter.mem_map.2 (Filter.mem_of_superset hU fun p hp => hzs ?_)
    simp only [Set.mem_ofPred_eq] at hp
    show Valued.v (d (p.2 : M) - d p.1) < Valued.v z
    rw [← h_mem_1239 _ p.2.2 _ p.1.2]
    exact lt_of_le_of_lt (hbound _ (A.sub_mem p.2.2 p.1.2)) hp
  let ψ : E → E := (he.isDenseInducing h_loc_17519).extend f
  have h_loc_7902 : ∀ a, ψ (e a) = f a := uniformly_extend_of_ind he h_loc_17519 hfu
  have h_loc_9247 : Continuous ψ := (uniformContinuous_uniformly_extend he h_loc_17519 hfu).continuous
  have h_le_1258 : Continuous fun x : E => (x : M) := continuous_subtype_val
  have h_loc_4675 : ∀ x y : E, ψ (x + y) = ψ x + ψ y := by
    refine isClosed_property2 h_loc_17519 (isClosed_eq ?_ ?_) ?_
    · exact h_loc_9247.comp (continuous_induced_rng.2
        ((h_le_1258.comp continuous_fst).add (h_le_1258.comp continuous_snd)))
    · exact continuous_induced_rng.2 ((h_le_1258.comp (h_loc_9247.comp continuous_fst)).add
        (h_le_1258.comp (h_loc_9247.comp continuous_snd)))
    · intro a b
      have : e a + e b = e (a + b) := rfl
      rw [this, h_loc_7902, h_loc_7902, h_loc_7902]
      exact Subtype.ext (log_height_add_le_of_finrank_le _ a.2 _ b.2)
  have hmul' : ∀ x y : E, ψ (x * y) = x * ψ y + y * ψ x := by
    refine isClosed_property2 h_loc_17519 (isClosed_eq ?_ ?_) ?_
    · exact h_loc_9247.comp (continuous_induced_rng.2
        ((h_le_1258.comp continuous_fst).mul (h_le_1258.comp continuous_snd)))
    · exact continuous_induced_rng.2
        (((h_le_1258.comp continuous_fst).mul (h_le_1258.comp (h_loc_9247.comp continuous_snd))).add
          ((h_le_1258.comp continuous_snd).mul (h_le_1258.comp (h_loc_9247.comp continuous_fst))))
    · intro a b
      have : e a * e b = e (a * b) := rfl
      rw [this, h_loc_7902, h_loc_7902, h_loc_7902]
      exact Subtype.ext (hmul _ a.2 _ b.2)
  have h_loc_13619 : ∀ (c : L') (x : E), ψ (c • x) = c • ψ x := by
    intro c
    have eval2_smul_of_is_homogeneous : ∀ x : E, ((c • x : E) : M) = algebraMap L' M c * x :=
      fun x => Algebra.smul_def c (x : M)
    refine isClosed_property h_loc_17519 (isClosed_eq ?_ ?_) ?_
    · exact h_loc_9247.comp (continuous_induced_rng.2 (by
        simp only [Function.comp_def, eval2_smul_of_is_homogeneous]
        exact continuous_const.mul h_le_1258))
    · exact continuous_induced_rng.2 (by
        simp only [Function.comp_def, eval2_smul_of_is_homogeneous]
        exact continuous_const.mul (h_le_1258.comp h_loc_9247))
    · intro a
      have : c • e a = e (c • a) := rfl
      rw [this, h_loc_7902, h_loc_7902]
      apply Subtype.ext
      rw [eval2_smul_of_is_homogeneous]
      exact (congrArg d (Algebra.smul_def c (a : M))).trans (aeval_smul_of_homogeneous_2 c _ a.2)
  have noe_100 : ∀ x : E, Valued.v ((ψ x : E) : M) ≤ Valued.v (x : M) := by
    refine isClosed_property h_loc_17519 (is_closed_valuation_le (h_le_1258.comp h_loc_9247) h_le_1258) ?_
    intro a
    rw [h_loc_7902]
    exact hbound _ a.2
  let ℓ : E →ₗ[L'] E :=
    { toFun := ψ
      map_add' := h_loc_4675
      map_smul' := h_loc_13619 }
  refine ⟨Derivation.mk' ℓ fun x y => ?_, fun a ha h => ?_, fun x => noe_100 x⟩
  · simp only [ℓ, LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul]
    exact hmul' x y
  · have : (⟨a, h⟩ : E) = e ⟨a, ha⟩ := rfl
    change ((ψ (⟨a, h⟩ : E) : E) : M) = d a
    rw [this, h_loc_7902]

end Closure

end w_arith.AbelianHeights_1.IntermediateFieldValuation_1
