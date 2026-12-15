module
public import P.SumEqZeroOfMomentsEqZero_M24467

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.SignedPairingIdentities.ModularMeasure

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.Filter ExtendedRiemannHypothesis_1.SignedPairingIdentities

private theorem card_carry_pairs_le {n : ℕ} [NeZero n] (a : ZMod n) (w : ℕ) :
    (Finset.univ.filter fun c : ZMod n => n ≤ (a + c).val + w).card ≤ w := by
  classical
  have h1 : (Finset.univ.filter fun c : ZMod n => n ≤ (a + c).val + w).card =
      (Finset.univ.filter fun b : ZMod n => n ≤ b.val + w).card := by
    apply Finset.card_nbij' (fun c => a + c) (fun b => b - a)
    · intro c hc
      simpa using hc
    · intro b hb
      simpa using hb
    · intro c _
      simp
    · intro b _
      simp
  rw [h1]
  calc (Finset.univ.filter fun b : ZMod n => n ≤ b.val + w).card
      ≤ (Finset.Ico (n - w) n).card := by
        apply Finset.card_le_card_of_injOn (fun b => b.val)
        · intro b hb
          simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hb
          simp only [Finset.coe_Ico, Set.mem_Ico]
          exact ⟨by omega, ZMod.val_lt b⟩
        · intro b₁ _ b₂ _ h
          exact ZMod.val_injective n h
    _ ≤ w := by
        rw [Nat.card_Ico]
        omega

private theorem invariant_weight_card_bound {X : Type*} [Fintype X] {n : ℕ} [NeZero n] (e : ZMod n → X ≃ X)
    (φ : X → ZMod n) (v : X → ℕ) (V : ℕ) (hφ : ∀ c x, φ (e c x) = φ x + c)
    (wed_100 : ∀ c x, v (e c x) = v x) (hV : ∀ x, v x ≤ V) :
    n * (Finset.univ.filter fun x => n ≤ (φ x).val + v x).card ≤ V * Fintype.card X := by
  classical
  have hc : ∀ c : ZMod n, (Finset.univ.filter fun x => n ≤ (φ (e c x)).val + v (e c x)).card =
      (Finset.univ.filter fun x => n ≤ (φ x).val + v x).card := by
    intro c
    apply Finset.card_nbij' (fun x => e c x) (fun x => (e c).symm x)
    · intro x hx
      simpa using hx
    · intro x hx
      simpa using hx
    · intro x _
      simp
    · intro x _
      simp
  calc n * (Finset.univ.filter fun x => n ≤ (φ x).val + v x).card
      = ∑ c : ZMod n, (Finset.univ.filter fun x => n ≤ (φ (e c x)).val + v (e c x)).card := by
        rw [Finset.sum_congr rfl (fun c _ => hc c), Finset.sum_const, Finset.card_univ, ZMod.card,
          smul_eq_mul]
    _ = ∑ x : X, (Finset.univ.filter fun c : ZMod n => n ≤ (φ x + c).val + v x).card := by
        simp only [Finset.card_filter, hφ, wed_100]
        exact Finset.sum_comm
    _ ≤ ∑ _x : X, V := Finset.sum_le_sum fun x _ => (card_carry_pairs_le (φ x) (v x)).trans (hV x)
    _ = V * Fintype.card X := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]

private theorem normalized_weight_add_no_carry {κ m k N MonotoneOrbitBounds N₁ : ℕ} [NeZero MonotoneOrbitBounds] (𝓔 : Finset (NormalizedWeightCoordinates κ m → ℤ))
    (h_arg_8394 : Finset (NormalizedWeightCoordinates κ k → ℤ)) (x : EquivariantDomainMap 𝓔 N) (γ : EquivariantDomainMap h_arg_8394 MonotoneOrbitBounds) (D : NormalizedWeightCoordinates κ k → ZMod N₁)
    (h : ∀ β, (γ.2 β).val + (D β).val < MonotoneOrbitBounds) :
    transform_equivariant_map 𝓔 N h_arg_8394 MonotoneOrbitBounds (marked_fiber_weight (k := k) 𝓔 N x D) γ =
      transform_equivariant_map 𝓔 N h_arg_8394 MonotoneOrbitBounds x (twist_equivariant_map (𝓔 := h_arg_8394) (N₁ := N₁) γ D) := by
  refine Prod.ext rfl (funext fun α => ?_)
  simp only [transform_equivariant_map, marked_fiber_weight, twist_equivariant_map, combine_residue_families_1, lift_weight_function, domain_weight_vector]
  split_ifs with hα
  · have hβ := h (α.1, ⟨α.2, Nat.lt_succ_of_le hα⟩)
    have wed_100 : (γ.2 (α.1, ⟨α.2, Nat.lt_succ_of_le hα⟩) +
        ((D (α.1, ⟨α.2, Nat.lt_succ_of_le hα⟩)).val : ZMod MonotoneOrbitBounds)).val =
        (γ.2 (α.1, ⟨α.2, Nat.lt_succ_of_le hα⟩)).val + (D (α.1, ⟨α.2, Nat.lt_succ_of_le hα⟩)).val := by
      rw [ZMod.val_add, ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.le_add_left _ _) hβ),
        Nat.mod_eq_of_lt hβ]
    rw [wed_100]
    push_cast
    ring
  · simp

open Classical in
theorem card_filtered_pairs_bound {κ m k N MonotoneOrbitBounds N₁ : ℕ} [NeZero N] [NeZero MonotoneOrbitBounds] [NeZero N₁] (𝓔 : Finset (NormalizedWeightCoordinates κ m → ℤ))
    (h_arg_8394 : Finset (NormalizedWeightCoordinates κ k → ℤ)) {τ : ℝ} (hτ : ((κ * (k + 1) * N₁ : ℕ) : ℝ) ≤ τ * MonotoneOrbitBounds) :
    ((Finset.univ.filter fun p : EquivariantDomainMap 𝓔 N × EquivariantDomainMap h_arg_8394 MonotoneOrbitBounds × (NormalizedWeightCoordinates κ k → ZMod N₁) =>
        transform_equivariant_map 𝓔 N h_arg_8394 MonotoneOrbitBounds (marked_fiber_weight (k := k) 𝓔 N p.1 p.2.2) p.2.1 ≠
          transform_equivariant_map 𝓔 N h_arg_8394 MonotoneOrbitBounds p.1 (twist_equivariant_map (𝓔 := h_arg_8394) (N₁ := N₁) p.2.1 p.2.2)).card : ℝ) ≤
      τ * (Fintype.card (EquivariantDomainMap 𝓔 N) * Fintype.card (EquivariantDomainMap h_arg_8394 MonotoneOrbitBounds) * Fintype.card (NormalizedWeightCoordinates κ k → ZMod N₁)) := by
  have h_loc_15795 : (0 : ℝ) < MonotoneOrbitBounds := Nat.cast_pos.mpr (NeZero.pos MonotoneOrbitBounds)
  let S : NormalizedWeightCoordinates κ k → Finset (EquivariantDomainMap 𝓔 N × EquivariantDomainMap h_arg_8394 MonotoneOrbitBounds × (NormalizedWeightCoordinates κ k → ZMod N₁)) := fun β =>
    Finset.univ.filter fun p => MonotoneOrbitBounds ≤ (p.2.1.2 β).val + (p.2.2 β).val
  have hS : ∀ β, MonotoneOrbitBounds * (S β).card ≤ N₁ * Fintype.card (EquivariantDomainMap 𝓔 N × EquivariantDomainMap h_arg_8394 MonotoneOrbitBounds × (NormalizedWeightCoordinates κ k → ZMod N₁)) :=
    fun β => invariant_weight_card_bound
      (fun c => Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr
        (Equiv.prodCongr (Equiv.refl _) (Equiv.addRight (Pi.single β c : NormalizedWeightCoordinates κ k → ZMod MonotoneOrbitBounds)))
        (Equiv.refl _)))
      (fun p : EquivariantDomainMap 𝓔 N × EquivariantDomainMap h_arg_8394 MonotoneOrbitBounds × (NormalizedWeightCoordinates κ k → ZMod N₁) => p.2.1.2 β)
      (fun p : EquivariantDomainMap 𝓔 N × EquivariantDomainMap h_arg_8394 MonotoneOrbitBounds × (NormalizedWeightCoordinates κ k → ZMod N₁) => (p.2.2 β).val) N₁ (fun c p => by simp [Equiv.prodCongr_apply])
      (fun c p => by simp [Equiv.prodCongr_apply]) (fun p => (ZMod.val_lt _).le)
  have h_loc_23895 : Fintype.card (NormalizedWeightCoordinates κ k) = κ * (k + 1) := by
    simp [NormalizedWeightCoordinates, Fintype.card_prod, Fintype.card_fin]
  have hP : (Fintype.card (EquivariantDomainMap 𝓔 N) : ℝ) * Fintype.card (EquivariantDomainMap h_arg_8394 MonotoneOrbitBounds) * Fintype.card (NormalizedWeightCoordinates κ k → ZMod N₁) =
      (Fintype.card (EquivariantDomainMap 𝓔 N × EquivariantDomainMap h_arg_8394 MonotoneOrbitBounds × (NormalizedWeightCoordinates κ k → ZMod N₁)) : ℝ) := by
    simp only [Fintype.card_prod]
    push_cast
    ring
  rw [hP]
  have hsum : MonotoneOrbitBounds * ∑ β, (S β).card ≤
      κ * (k + 1) * N₁ * Fintype.card (EquivariantDomainMap 𝓔 N × EquivariantDomainMap h_arg_8394 MonotoneOrbitBounds × (NormalizedWeightCoordinates κ k → ZMod N₁)) := by
    rw [Finset.mul_sum]
    calc ∑ β, MonotoneOrbitBounds * (S β).card
        ≤ ∑ _β : NormalizedWeightCoordinates κ k, N₁ * Fintype.card (EquivariantDomainMap 𝓔 N × EquivariantDomainMap h_arg_8394 MonotoneOrbitBounds × (NormalizedWeightCoordinates κ k → ZMod N₁)) :=
          Finset.sum_le_sum fun β _ => hS β
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, h_loc_23895, smul_eq_mul]
          ring
  have hcard : (Finset.univ.filter fun p : EquivariantDomainMap 𝓔 N × EquivariantDomainMap h_arg_8394 MonotoneOrbitBounds × (NormalizedWeightCoordinates κ k → ZMod N₁) =>
        transform_equivariant_map 𝓔 N h_arg_8394 MonotoneOrbitBounds (marked_fiber_weight (k := k) 𝓔 N p.1 p.2.2) p.2.1 ≠
          transform_equivariant_map 𝓔 N h_arg_8394 MonotoneOrbitBounds p.1 (twist_equivariant_map (𝓔 := h_arg_8394) (N₁ := N₁) p.2.1 p.2.2)).card ≤ ∑ β, (S β).card := by
    refine le_trans (Finset.card_le_card ?_) Finset.card_biUnion_le
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, S, Finset.mem_filter]
    by_contra eva_108
    simp only [not_exists, not_le] at eva_108
    exact hp (normalized_weight_add_no_carry 𝓔 h_arg_8394 p.1 p.2.1 p.2.2 eva_108)
  have h_loc_3471 : (MonotoneOrbitBounds : ℝ) * ((Finset.univ.filter fun p : EquivariantDomainMap 𝓔 N × EquivariantDomainMap h_arg_8394 MonotoneOrbitBounds × (NormalizedWeightCoordinates κ k → ZMod N₁) =>
        transform_equivariant_map 𝓔 N h_arg_8394 MonotoneOrbitBounds (marked_fiber_weight (k := k) 𝓔 N p.1 p.2.2) p.2.1 ≠
          transform_equivariant_map 𝓔 N h_arg_8394 MonotoneOrbitBounds p.1 (twist_equivariant_map (𝓔 := h_arg_8394) (N₁ := N₁) p.2.1 p.2.2)).card : ℝ) ≤
      ((κ * (k + 1) * N₁ : ℕ) : ℝ) * Fintype.card (EquivariantDomainMap 𝓔 N × EquivariantDomainMap h_arg_8394 MonotoneOrbitBounds × (NormalizedWeightCoordinates κ k → ZMod N₁)) := by
    exact_mod_cast (Nat.mul_le_mul_left MonotoneOrbitBounds hcard).trans hsum
  have h_loc_12494 := mul_le_mul_of_nonneg_right hτ
    (Nat.cast_nonneg (α := ℝ) (Fintype.card (EquivariantDomainMap 𝓔 N × EquivariantDomainMap h_arg_8394 MonotoneOrbitBounds × (NormalizedWeightCoordinates κ k → ZMod N₁))))
  refine le_of_mul_le_mul_left ?_ h_loc_15795
  calc _ ≤ _ := h_loc_3471
    _ ≤ _ := h_loc_12494
    _ = _ := by ring

end ExtendedRiemannHypothesis_1.SignedPairingIdentities.ModularMeasure
