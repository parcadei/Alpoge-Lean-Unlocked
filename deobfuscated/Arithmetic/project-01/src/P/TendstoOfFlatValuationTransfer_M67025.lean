import P.NumberFieldCoordinateConditions_M62711
import P.FieldRangeLeOfRatiosGenerate_M87293
set_option autoImplicit false
open MvPolynomial
open Sum (inl inr elim)

theorem CanonicalHeights_1.P.is_subalgebra_orbit_image.tendsto_of_flat_valuation_transfer (eta_100 : CanonicalHeights_1.number_field_absolute_value_bound_1) {σ ι : Type} [Fintype σ] [Fintype ι] (u : ι → σ) (G : σ → ι → MvPolynomial σ CanonicalHeights_1.Q) : ∃ C : ℝ, ∀ p : σ → CanonicalHeights_1.Q, p ∘ u ≠ 0 →
    (∀ k c, c * p k = 1 → ∑ i, eval (c • p) (G k i) * (c • p) (u i) = 1) → CanonicalHeights_1.ht p ≤ C + CanonicalHeights_1.ht (p ∘ u) := by
  classical
  obtain ⟨D, hD⟩ : ∃ D : Finset (σ →₀ ℕ), ∀ k i, (G k i).support ⊆ D :=
    ⟨Finset.univ.biUnion fun x : σ × ι => (G x.1 x.2).support, fun k i => Finset.subset_biUnion_of_mem (fun x : σ × ι => (G x.1 x.2).support) (Finset.mem_univ (k, i))⟩
  refine ⟨Real.log ((Fintype.card (ι × D) + 1 : ℕ) : ℝ) + CanonicalHeights_1.ht (CanonicalHeights_1.tendsto_of_flat_valuation_transfer fun x : σ × ι × D => (G x.1 x.2.1).coeff x.2.2), fun p hp h => ?_⟩
  have := eta_100 σ ι (Option (σ × ι × D)) p (p ∘ u) (CanonicalHeights_1.tendsto_of_flat_valuation_transfer fun x : σ × ι × D => (G x.1 x.2.1).coeff x.2.2) 1 1 1 (Fintype.card (ι × D) + 1) one_ne_zero hp
    (fun h0 => one_ne_zero (congrFun h0 none)) (Nat.succ_pos _) fun v => by
      rw [map_one, one_mul, pow_one, pow_one]
      exact CanonicalHeights_1.P.is_subalgebra_orbit_image.pairing_bound_of_geometric_decay v u G D hD (Real.iSup_nonneg fun _ => v.nonneg _)
        (fun k i m => le_ciSup (f := fun o => v (CanonicalHeights_1.tendsto_of_flat_valuation_transfer (fun x : σ × ι × D => (G x.1 x.2.1).coeff x.2.2) o)) (Finite.bddAbove_range _) (some (k, i, m))) p
        (fun h0 => hp (by rw [h0]; rfl)) h
  rw [Nat.cast_one, one_mul, one_mul] at this
  linarith

theorem CanonicalHeights_1.P.exists_nonzero_specialization_factor (hk : CanonicalHeights_1.siegel_uniformization_of_galois_compatibility) (eta_100 : CanonicalHeights_1.number_field_absolute_value_bound_1) : CanonicalHeights_1.valuative_field_condition_2 := by
  intro ι κ _ _ e S hh h0
  let := e.toAlgebra
  obtain ⟨G, hG⟩ := CanonicalHeights_1.P.is_subalgebra_orbit_image.exists_quartic_duplication_matrix (K := CanonicalHeights_1.Q) S hh h0
  obtain ⟨C1, h1⟩ := CanonicalHeights_1.P.is_subalgebra_orbit_image.tendsto_of_flat_valuation_transfer eta_100 (inl : ι → ι ⊕ κ) fun k i => G k (inl i)
  obtain ⟨card_common_zeros_le_of_not_dvd, h2⟩ := CanonicalHeights_1.P.is_subalgebra_orbit_image.tendsto_of_flat_valuation_transfer eta_100 (inr : κ → ι ⊕ κ) fun k i => G k (inr i)
  refine ⟨max C1 card_common_zeros_le_of_not_dvd, fun a b s t hs hS => ?_⟩
  obtain ⟨l, analytic_at_of_local_condition, a0, exi_122, h⟩ := hG a b s t hs hS
  have a1 : CanonicalHeights_1.ht (elim a (l • b)) ≤ C1 + CanonicalHeights_1.ht a := h1 (elim a (l • b)) a0 fun k c hc => (h k c hc).1
  have a2 : CanonicalHeights_1.ht (elim a (l • b)) ≤ card_common_zeros_le_of_not_dvd + CanonicalHeights_1.ht (l • b) := h2 (elim a (l • b)) (smul_ne_zero analytic_at_of_local_condition exi_122) fun k c hc => (h k c hc).2
  have a3 : CanonicalHeights_1.ht a ≤ CanonicalHeights_1.ht (elim a (l • b)) := (hk _ _ (elim a (l • b)) a).2.2.2.2.2.1 fun j => Or.inr ⟨inl j, 1, IsOfFinOrder.one, (one_mul _).symm⟩
  have le_one_sub_inv_mul : CanonicalHeights_1.ht (l • b) ≤ CanonicalHeights_1.ht (elim a (l • b)) := (hk _ _ (elim a (l • b)) (l • b)).2.2.2.2.2.1 fun j => Or.inr ⟨inr j, 1, IsOfFinOrder.one, (one_mul _).symm⟩
  have iterate_two_pow_le_ack : CanonicalHeights_1.ht (l • b) = CanonicalHeights_1.ht b := (hk _ _ (l • b) b).2.1 b ⟨l, analytic_at_of_local_condition, rfl⟩
  rw [abs_le]
  constructor <;> linarith [le_max_left C1 card_common_zeros_le_of_not_dvd, le_max_right C1 card_common_zeros_le_of_not_dvd]
