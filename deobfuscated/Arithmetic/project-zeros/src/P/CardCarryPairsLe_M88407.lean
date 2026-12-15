module
public import P.LeSuccIterateOfAbsLe_M19124
public import P.SiegelUniformizationFstOfProd_M67785
public import P.SiegelUniformizationFstOfProd_M63204

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.SignedPairingIdentities.ResidueMeasure_1.ResiduePairings

theorem card_lt_residue_pairs_le {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ] {Q q : ℕ}
    [NeZero Q] [NeZero q] (α : σ) (β : τ) (s : Finset ((σ → ZMod Q) × (τ → ZMod q)))
    (hs : ∀ p ∈ s, (p.1 α).val < (p.2 β).val) :
    s.card * Q ≤ q * Fintype.card ((σ → ZMod Q) × (τ → ZMod q)) := by
  classical
  let e : (σ → ZMod Q) × (τ → ZMod q) ≃
      (ZMod Q × ZMod q) × (({j // j ≠ α} → ZMod Q) × ({j // j ≠ β} → ZMod q)) :=
    ((Equiv.piSplitAt α _).prodCongr (Equiv.piSplitAt β _)).trans (Equiv.prodProdProdComm _ _ _ _)
  have he : ∀ p, (e p).1 = (p.1 α, p.2 β) := fun p => rfl
  let A : Finset (ZMod Q × ZMod q) := Finset.univ.filter fun x => x.1.val < x.2.val
  have hA : A.card ≤ q * q := by
    calc A.card ≤ ((Finset.range q) ×ˢ (Finset.range q)).card := by
          refine Finset.card_le_card_of_injOn (fun x : ZMod Q × ZMod q => (x.1.val, x.2.val)) ?_ ?_
          · intro x hx
            have hx' : x.1.val < x.2.val := by simpa [A] using hx
            have h2 : x.2.val < q := ZMod.val_lt x.2
            simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio, Finset.mem_product,
              Finset.mem_range]
            exact ⟨by omega, h2⟩
          · intro x _ y _ hxy
            simp only [Prod.mk.injEq] at hxy
            exact Prod.ext (ZMod.val_injective _ hxy.1) (ZMod.val_injective _ hxy.2)
      _ = q * q := by simp
  have hsub : s.map e.toEmbedding ⊆ A ×ˢ Finset.univ := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_map.1 hx
    refine Finset.mem_product.2 ⟨?_, Finset.mem_univ _⟩
    have hp' : (e p).1 = (p.1 α, p.2 β) := he p
    simp only [Equiv.coe_toEmbedding, hp', A, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hs p hp
  have hcard : s.card ≤ A.card * Fintype.card (({j // j ≠ α} → ZMod Q) × ({j // j ≠ β} → ZMod q)) := by
    have h := Finset.card_le_card hsub
    rwa [Finset.card_map, Finset.card_product, Finset.card_univ] at h
  have hP : Fintype.card ((σ → ZMod Q) × (τ → ZMod q)) =
      Q * q * Fintype.card (({j // j ≠ α} → ZMod Q) × ({j // j ≠ β} → ZMod q)) := by
    rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_prod, ZMod.card, ZMod.card]
  rw [hP]
  calc s.card * Q ≤ A.card * Fintype.card (({j // j ≠ α} → ZMod Q) × ({j // j ≠ β} → ZMod q)) * Q :=
        Nat.mul_le_mul_right _ hcard
    _ ≤ q * q * Fintype.card (({j // j ≠ α} → ZMod Q) × ({j // j ≠ β} → ZMod q)) * Q :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hA)
    _ = q * (Q * q * Fintype.card (({j // j ≠ α} → ZMod Q) × ({j // j ≠ β} → ZMod q))) := by ring

theorem card_split_index_le (κ m k : ℕ) :
    (Finset.univ.filter fun α : Filter.NormalizedWeightCoordinates κ m => (α.2 : ℕ) ≤ k).card ≤ κ * (k + 1) := by
  calc (Finset.univ.filter fun α : Filter.NormalizedWeightCoordinates κ m => (α.2 : ℕ) ≤ k).card
        ≤ ((Finset.univ : Finset (Fin κ)) ×ˢ Finset.range (k + 1)).card := by
          refine Finset.card_le_card_of_injOn (fun α : Filter.NormalizedWeightCoordinates κ m => (α.1, (α.2 : ℕ))) ?_ ?_
          · intro α hα
            have hα' : (α.2 : ℕ) ≤ k := by simpa using hα
            simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio, Finset.mem_product,
              Finset.mem_range, Finset.coe_univ, Set.mem_univ, Finset.mem_univ, true_and]
            omega
          · intro x _ y _ hxy
            simp only [Prod.mk.injEq] at hxy
            exact Prod.ext hxy.1 (Fin.ext hxy.2)
    _ = κ * (k + 1) := by simp

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.Filter

theorem lift_weight_coordinate_estimate {κ m k N Q q' : ℕ} [NeZero Q] {𝓔 : Finset (NormalizedWeightCoordinates κ m → ℤ)} (x : EquivariantDomainMap 𝓔 N)
    (p : (NormalizedWeightCoordinates κ m → ZMod Q) × (NormalizedWeightCoordinates κ k → ZMod q'))
    (hp : ∀ α, SignedPairingIdentities.lift_weight_function (m := m) k (fun β => ((p.2 β).val : ℤ)) α ≤ ((p.1 α).val : ℤ)) :
    SignedPairingIdentities.marked_fiber_weight (k := k) 𝓔 N (twist_equivariant_map (N₁ := Q) x (ResidueMeasure_1.split_weight_coordinates_1 (κ := κ) (m := m) (k := k) Q q' p).1)
      (ResidueMeasure_1.split_weight_coordinates_1 (κ := κ) (m := m) (k := k) Q q' p).2 = twist_equivariant_map (N₁ := Q) x p.1 := by
  refine Prod.ext rfl (funext fun α => ?_)
  have hα := hp α
  simp only [SignedPairingIdentities.marked_fiber_weight, twist_equivariant_map, combine_residue_families_1, ResidueMeasure_1.split_weight_coordinates_1, Equiv.coe_fn_mk]
  unfold SignedPairingIdentities.lift_weight_function at hα ⊢
  split_ifs at hα ⊢ with h
  · beta_reduce at hα ⊢
    generalize (p.2 (α.1, ⟨(α.2 : ℕ), Nat.lt_succ_of_le h⟩)).val = n at hα ⊢
    generalize p.1 α = a at hα ⊢
    have hn : n ≤ a.val := by exact_mod_cast hα
    have h_le_2579 : n < Q := lt_of_le_of_lt hn (ZMod.val_lt a)
    have wed_100 : (n : ZMod Q).val = n := ZMod.val_natCast_of_lt h_le_2579
    have hsub : (a - (n : ZMod Q)).val = a.val - n := by
      rw [ZMod.val_sub (by rw [wed_100]; exact hn), wed_100]
    simp only [Int.cast_natCast]
    rw [hsub, Nat.cast_sub hn]
    ring
  · simp

theorem card_carry_pairs_le {κ m k N Q q' : ℕ} [NeZero N] [NeZero Q] [NeZero q'] {𝓔 : Finset (NormalizedWeightCoordinates κ m → ℤ)}
    (s : Finset (EquivariantDomainMap 𝓔 N × ((NormalizedWeightCoordinates κ m → ZMod Q) × (NormalizedWeightCoordinates κ k → ZMod q'))))
    (hs : ∀ x ∈ s, ∃ α, ((x.2.1 α).val : ℤ) < SignedPairingIdentities.lift_weight_function (m := m) k (fun β => ((x.2.2 β).val : ℤ)) α) :
    s.card * Q ≤ Fintype.card (EquivariantDomainMap 𝓔 N) *
      (κ * (k + 1) * q' * Fintype.card ((NormalizedWeightCoordinates κ m → ZMod Q) × (NormalizedWeightCoordinates κ k → ZMod q'))) := by
  classical
  let F : NormalizedWeightCoordinates κ m → Finset ((NormalizedWeightCoordinates κ m → ZMod Q) × (NormalizedWeightCoordinates κ k → ZMod q')) := fun α =>
    Finset.univ.filter fun p => ((p.1 α).val : ℤ) < SignedPairingIdentities.lift_weight_function (m := m) k (fun β => ((p.2 β).val : ℤ)) α
  have hF : ∀ α, (F α).card * Q ≤
      (if (α.2 : ℕ) ≤ k then q' else 0) * Fintype.card ((NormalizedWeightCoordinates κ m → ZMod Q) × (NormalizedWeightCoordinates κ k → ZMod q')) := by
    intro α
    by_cases h : (α.2 : ℕ) ≤ k
    · rw [if_pos h]
      refine card_lt_residue_pairs_le α (α.1, ⟨(α.2 : ℕ), Nat.lt_succ_of_le h⟩) (F α) fun p hp => ?_
      have hp' := (Finset.mem_filter.1 hp).2
      rw [SignedPairingIdentities.lift_weight_function, dif_pos h] at hp'
      exact_mod_cast hp'
    · rw [if_neg h, zero_mul]
      have hsub : F α ⊆ ∅ := by
        intro p hp
        have hp' := (Finset.mem_filter.1 hp).2
        rw [SignedPairingIdentities.lift_weight_function, dif_neg h] at hp'
        omega
      have h0 := Finset.card_le_card hsub
      rw [Finset.card_empty, Nat.le_zero] at h0
      rw [h0, zero_mul]
  have hB : (Finset.univ.biUnion F).card * Q ≤
      κ * (k + 1) * q' * Fintype.card ((NormalizedWeightCoordinates κ m → ZMod Q) × (NormalizedWeightCoordinates κ k → ZMod q')) := by
    calc (Finset.univ.biUnion F).card * Q ≤ (∑ α, (F α).card) * Q :=
          Nat.mul_le_mul_right _ Finset.card_biUnion_le
      _ = ∑ α, (F α).card * Q := Finset.sum_mul _ _ _
      _ ≤ ∑ α : NormalizedWeightCoordinates κ m, (if (α.2 : ℕ) ≤ k then q' else 0) *
            Fintype.card ((NormalizedWeightCoordinates κ m → ZMod Q) × (NormalizedWeightCoordinates κ k → ZMod q')) :=
          Finset.sum_le_sum fun α _ => hF α
      _ = (Finset.univ.filter fun α : NormalizedWeightCoordinates κ m => (α.2 : ℕ) ≤ k).card * q' *
            Fintype.card ((NormalizedWeightCoordinates κ m → ZMod Q) × (NormalizedWeightCoordinates κ k → ZMod q')) := by
          rw [← Finset.sum_mul, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
      _ ≤ κ * (k + 1) * q' * Fintype.card ((NormalizedWeightCoordinates κ m → ZMod Q) × (NormalizedWeightCoordinates κ k → ZMod q')) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (card_split_index_le κ m k))
  have hs' : s ⊆ Finset.univ ×ˢ Finset.univ.biUnion F := by
    intro x hx
    obtain ⟨α, hα⟩ := hs x hx
    exact Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_biUnion.2 ⟨α, Finset.mem_univ _,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, hα⟩⟩⟩
  have hc := Finset.card_le_card hs'
  rw [Finset.card_product, Finset.card_univ] at hc
  calc s.card * Q ≤ Fintype.card (EquivariantDomainMap 𝓔 N) * (Finset.univ.biUnion F).card * Q := Nat.mul_le_mul_right _ hc
    _ = Fintype.card (EquivariantDomainMap 𝓔 N) * ((Finset.univ.biUnion F).card * Q) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hB

end ExtendedRiemannHypothesis_1.SignedPairingIdentities.ResidueMeasure_1.ResiduePairings

namespace ExtendedRiemannHypothesis_1.SignedPairingIdentities.ResidueMeasure_1

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.Filter

theorem joint_residue_estimate {w : com_125.FlatUltrafilterModel} {κ m k N Q q' : ℕ} [NeZero N] [NeZero Q] [NeZero q']
    {𝓔 : Finset (NormalizedWeightCoordinates κ m → ℤ)} {ξ : Inv_100 w (EquivariantDomainMap 𝓔 N)} {y₁ : Inv_100 w (NormalizedWeightCoordinates κ m → ZMod Q)}
    {y₂ : Inv_100 w (NormalizedWeightCoordinates κ k → ZMod q')} {δ₁ δ₂ S Λ e τ : ℝ}
    (h₁ : Le (twist_equivariant_map (𝓔 := 𝓔) (N₁ := Q)) ξ y₁ δ₁) (h₂ : Le (marked_fiber_weight (k := k) 𝓔 N (N₁ := q')) ξ y₂ δ₂)
    (hM : FiniteIndexData.dist_le_of_observable_family_close ξ S Λ e) (h_loc_6163 : 0 ≤ τ) (hτ₁ : τ ≤ 1) (hτ : ((κ * (k + 1) * q' : ℕ) : ℝ) ≤ τ * Q) :
    Le (twist_equivariant_map (𝓔 := 𝓔) (N₁ := Q)) ξ (normalized_coordinate_family y₁ y₂) (δ₁ + δ₂ + e + Λ * int_to_lex_product τ S) := by
  have H1 : Le (fun (a : EquivariantDomainMap 𝓔 N) (p : (NormalizedWeightCoordinates κ m → ZMod Q) × (NormalizedWeightCoordinates κ k → ZMod q')) => twist_equivariant_map (N₁ := Q) a p.1)
      ξ (pair_weight_coordinates y₁ y₂) δ₁ :=
    FiniteIndexData.le_add_right_1 (FiniteIndexData.action_le_reindex h₁ (FiniteIndexData.fst_satisfies_prime_condition (Φ := NormalizedWeightCoordinates κ k → ZMod q')))
      (FiniteIndexData.exi_108 Prod.snd (FiniteIndexData.snd_projection_condition (Φ := NormalizedWeightCoordinates κ m → ZMod Q)) y₂)
  have H2 : Le (fun (a : EquivariantDomainMap 𝓔 N) (p : (NormalizedWeightCoordinates κ m → ZMod Q) × (NormalizedWeightCoordinates κ k → ZMod q')) =>
      marked_fiber_weight (k := k) 𝓔 N a p.2) ξ (pair_weight_coordinates y₁ y₂) δ₂ := by
    obtain ⟨hb, hd⟩ := FiniteIndexData.le_add_right_1 (FiniteIndexData.action_le_reindex h₂ (FiniteIndexData.snd_projection_condition (Φ := NormalizedWeightCoordinates κ m → ZMod Q)))
      (FiniteIndexData.exi_108 Prod.fst (FiniteIndexData.fst_satisfies_prime_condition (Φ := NormalizedWeightCoordinates κ k → ZMod q')) y₁)
    refine ⟨hb, fun A X hX => ?_⟩
    have hY : (pair_weight_coordinates y₁ y₂).Y X = (FiniteIndexData.add (FiniteIndexData.exi_108 Prod.snd (FiniteIndexData.snd_projection_condition (Φ := NormalizedWeightCoordinates κ m → ZMod Q)) y₂)
        (FiniteIndexData.exi_108 Prod.fst (FiniteIndexData.fst_satisfies_prime_condition (Φ := NormalizedWeightCoordinates κ k → ZMod q')) y₁)).Y X :=
      MetricCone.binary_sum_comm _ _
    rw [hY]
    exact hd A X hX
  have binary_cubic_covariant := FiniteIndexData.action_le_reindex (FiniteIndexData.le_comp_add H1 H2)
    (FiniteIndexData.uniform_fibers_of_equiv (split_weight_coordinates_1 (κ := κ) (m := m) (k := k) Q q'))
  refine FiniteIndexData.le_push_of_le
    (act := fun (a : EquivariantDomainMap 𝓔 N) (p : (NormalizedWeightCoordinates κ m → ZMod Q) × (NormalizedWeightCoordinates κ k → ZMod q')) => twist_equivariant_map (N₁ := Q) a p.1)
    (h_loc_16278 := twist_equivariant_map (𝓔 := 𝓔) (N₁ := Q)) (fun _ _ => rfl)
    (FiniteIndexData.filtered_pair_density_bound binary_cubic_covariant (fun p => h₁.1 p.1) h_loc_6163 hτ₁ ?_ hM)
  have key : ∀ s : Finset (EquivariantDomainMap 𝓔 N × ((NormalizedWeightCoordinates κ m → ZMod Q) × (NormalizedWeightCoordinates κ k → ZMod q'))),
      (∀ x ∈ s, twist_equivariant_map (N₁ := Q) x.1 x.2.1 ≠ marked_fiber_weight (k := k) 𝓔 N
        (twist_equivariant_map (N₁ := Q) x.1 (split_weight_coordinates_1 (κ := κ) (m := m) (k := k) Q q' x.2).1)
        (split_weight_coordinates_1 (κ := κ) (m := m) (k := k) Q q' x.2).2) →
      (s.card : ℝ) ≤ τ * (Fintype.card (EquivariantDomainMap 𝓔 N) * Fintype.card ((NormalizedWeightCoordinates κ m → ZMod Q) × (NormalizedWeightCoordinates κ k → ZMod q'))) := by
    intro s hs
    have hc := ResiduePairings.card_carry_pairs_le s fun x hx => by
      by_contra hno
      push_neg at hno
      exact hs x hx (ResiduePairings.lift_weight_coordinate_estimate x.1 x.2 hno).symm
    have hQ : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
    have hΓ : (0 : ℝ) ≤ Fintype.card (EquivariantDomainMap 𝓔 N) := Nat.cast_nonneg _
    have hP : (0 : ℝ) ≤ Fintype.card ((NormalizedWeightCoordinates κ m → ZMod Q) × (NormalizedWeightCoordinates κ k → ZMod q')) := Nat.cast_nonneg _
    have hc' : (s.card : ℝ) * Q ≤ (Fintype.card (EquivariantDomainMap 𝓔 N) : ℝ) *
        (((κ * (k + 1) * q' : ℕ) : ℝ) * Fintype.card ((NormalizedWeightCoordinates κ m → ZMod Q) × (NormalizedWeightCoordinates κ k → ZMod q'))) := by
      exact_mod_cast hc
    have h1 : (Fintype.card (EquivariantDomainMap 𝓔 N) : ℝ) *
        (((κ * (k + 1) * q' : ℕ) : ℝ) * Fintype.card ((NormalizedWeightCoordinates κ m → ZMod Q) × (NormalizedWeightCoordinates κ k → ZMod q'))) ≤
        Fintype.card (EquivariantDomainMap 𝓔 N) * (τ * Q * Fintype.card ((NormalizedWeightCoordinates κ m → ZMod Q) × (NormalizedWeightCoordinates κ k → ZMod q'))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hτ hP) hΓ
    have h2 : (s.card : ℝ) * Q ≤
        τ * (Fintype.card (EquivariantDomainMap 𝓔 N) * Fintype.card ((NormalizedWeightCoordinates κ m → ZMod Q) × (NormalizedWeightCoordinates κ k → ZMod q'))) * Q := by
      calc (s.card : ℝ) * Q ≤ _ := hc'.trans h1
        _ = _ := by ring
    exact le_of_mul_le_mul_right h2 hQ
  have gen : ∀ {IntegralFieldRealization : EquivariantDomainMap 𝓔 N × ((NormalizedWeightCoordinates κ m → ZMod Q) × (NormalizedWeightCoordinates κ k → ZMod q')) → Prop} {inst : DecidablePred IntegralFieldRealization},
      (∀ x, IntegralFieldRealization x → twist_equivariant_map (N₁ := Q) x.1 x.2.1 ≠ marked_fiber_weight (k := k) 𝓔 N
        (twist_equivariant_map (N₁ := Q) x.1 (split_weight_coordinates_1 (κ := κ) (m := m) (k := k) Q q' x.2).1)
        (split_weight_coordinates_1 (κ := κ) (m := m) (k := k) Q q' x.2).2) →
      ((@Finset.filter _ IntegralFieldRealization inst Finset.univ).card : ℝ) ≤
        τ * (Fintype.card (EquivariantDomainMap 𝓔 N) * Fintype.card ((NormalizedWeightCoordinates κ m → ZMod Q) × (NormalizedWeightCoordinates κ k → ZMod q'))) :=
    fun h_le_7967 => key _ fun x hx => h_le_7967 x (Finset.mem_filter.1 hx).2
  exact gen fun _ h => h

end ExtendedRiemannHypothesis_1.SignedPairingIdentities.ResidueMeasure_1
