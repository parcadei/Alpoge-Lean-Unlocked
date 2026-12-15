import P.ExistsDualCoordinateExpansion_M47906
import P.PrimeIdealOfPrincipalKernel_M45376

noncomputable section

namespace w_arith.ProjectiveHeights_1

section Span

variable {K : Type} [Field K] (O : ValuationSubring K) {α : Type} (φ : α → K)

theorem div_mem_of_reverse_not_mem {x y : K} (h : x / y ∉ O) : y / x ∈ O := by
  simpa [inv_div] using (O.mem_or_inv_mem (x / y)).resolve_left h

theorem exists_normalized_sum_of_powers {m : ℕ} (hm : 0 < m) {a₁ a₂ : K} (h₁ : a₁ ∈ O) (h₂ : a₂ ∈ O) (u₁ finite_index_system_data : α) :
    ∃ a ∈ O, ∃ u, a₁ * φ u₁ ^ m + a₂ * φ finite_index_system_data ^ m = a * φ u ^ m := by
  by_cases h0 : φ u₁ = 0
  · exact ⟨a₂, h₂, finite_index_system_data, by simp [h0, zero_pow hm.ne']⟩
  by_cases h : φ finite_index_system_data / φ u₁ ∈ O
  · refine ⟨a₁ + a₂ * (φ finite_index_system_data / φ u₁) ^ m, add_mem h₁ (mul_mem h₂ (pow_mem h m)), u₁, ?_⟩
    rw [div_pow]
    field_simp
  · have h' := div_mem_of_reverse_not_mem O h
    have h_loc_23187 : φ finite_index_system_data ≠ 0 := fun h2 => h (by simp [h2])
    refine ⟨a₁ * (φ u₁ / φ finite_index_system_data) ^ m + a₂, add_mem (mul_mem h₁ (pow_mem h' m)) h₂, finite_index_system_data, ?_⟩
    rw [div_pow]
    field_simp

theorem exists_normalized_product [Inhabited α] {m : ℕ} (w : Fin m → α) :
    ∃ a ∈ O, ∃ u, ∏ e, φ (w e) = a * φ u ^ m := by
  induction m with
  | zero => exact ⟨1, O.one_mem, default, by simp⟩
  | succ m ih =>
    obtain ⟨a, ha, u, hu⟩ := ih (fun e => w e.succ)
    rw [Fin.prod_univ_succ, hu]
    by_cases h0 : φ (w 0) = 0
    · exact ⟨0, O.zero_mem, u, by simp [h0]⟩
    by_cases h : φ u / φ (w 0) ∈ O
    · refine ⟨a * (φ u / φ (w 0)) ^ m, mul_mem ha (pow_mem h m), w 0, ?_⟩
      rw [div_pow]
      field_simp
      ring
    · have h' := div_mem_of_reverse_not_mem O h
      have hu0 : φ u ≠ 0 := fun hu0 => h (by simp [hu0])
      refine ⟨a * (φ (w 0) / φ u), mul_mem ha h', u, ?_⟩
      field_simp
      ring

theorem theta_polynomial_span [Inhabited α] {m : ℕ} (hm : 0 < m) {c : K} (ψ : α → K) (hψ : ∀ u, ψ u = c * φ u)
    {x : K}
    (hx : x ∈ Submodule.span O {w | ∃ z : Fin m → α, w = ∏ e, ψ (z e)}) :
    ∃ a ∈ O, ∃ u, x = c ^ m * (a * φ u ^ m) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨z, rfl⟩ := hx
    obtain ⟨a, ha, u, hu⟩ := exists_normalized_product O φ z
    exact ⟨a, ha, u, by simp_rw [hψ]; rw [Finset.prod_mul_distrib, hu]; simp⟩
  | zero => exact ⟨0, O.zero_mem, default, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a₁, h₁, u₁, rfl⟩ := hx
    obtain ⟨a₂, h₂, finite_index_system_data, rfl⟩ := hy
    obtain ⟨a, ha, u, hu⟩ := exists_normalized_sum_of_powers O φ hm h₁ h₂ u₁ finite_index_system_data
    exact ⟨a, ha, u, by rw [← mul_add, hu]⟩
  | smul r x _ hx =>
    obtain ⟨a, ha, u, rfl⟩ := hx
    refine ⟨r * a, mul_mem r.2 ha, u, ?_⟩
    rw [Algebra.smul_def]
    simp only [ValuationSubring.algebraMap_apply]
    ring

end Span

section Discrete

variable {K : Type} [Field K]

theorem discrete_valuation_ring_of_uniform_derivation {k : Type} [Field k] [Algebra k K] {e : ℕ}
    {O : ValuationSubring K} {z : Fin e → K} {i₀ : Fin e} (h : AbsoluteValueData.uniform_derivation_property k O z i₀) :
    IsDiscreteValuationRing O := by
  obtain ⟨hz, eva_108, hlt, hgen, -⟩ := h
  have height_cons_one_le_sum : O.valuation (z i₀) ≠ 0 := (Valuation.ne_zero_iff _).2 eva_108
  have key : ∀ x : K, x ∈ O → x ≠ 0 → ∃ j : ℕ, O.valuation x = O.valuation (z i₀) ^ j := by
    intro x hx hx0
    obtain ⟨t, ht⟩ := hgen x hx0
    obtain ⟨j, rfl | rfl⟩ := t.eq_nat_or_neg
    · exact ⟨j, by simpa using ht⟩
    · refine ⟨0, ?_⟩
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · simpa using ht
      have h1 : O.valuation x * O.valuation (z i₀) ^ j = 1 := by
        rw [ht, zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero _ height_cons_one_le_sum)]
      have h2 : O.valuation x * O.valuation (z i₀) ^ j < 1 :=
        lt_of_le_of_lt (mul_le_of_le_one_left' ((O.valuation_le_one_iff x).2 hx))
          ((pow_lt_one_iff hj.ne').2 hlt)
      exact absurd h1 h2.ne
  have hunit : ∀ x : O, IsUnit x ↔ O.valuation (x : K) = 1 := fun x => O.valuation_eq_one_iff x
  refine IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization
    ⟨⟨z i₀, hz i₀⟩, ⟨fun hu => hlt.ne ((hunit _).1 hu), fun a b hab => ?_⟩, fun {x} hx => ?_⟩
  · have ha : (a : K) ≠ 0 := fun h0 => eva_108 (by simpa [h0] using congrArg Subtype.val hab)
    have hb : (b : K) ≠ 0 := fun h0 => eva_108 (by simpa [h0] using congrArg Subtype.val hab)
    obtain ⟨i, hi⟩ := key a a.2 ha
    obtain ⟨j, hj⟩ := key b b.2 hb
    have hab' : O.valuation (z i₀) = O.valuation (z i₀) ^ (i + j) := by
      have := congrArg (fun y : O => O.valuation (y : K)) hab
      simpa [hi, hj, pow_add] using this
    rw [hunit, hunit, hi, hj]
    by_contra hc
    push Not at hc
    have mul_vec_mem_kernel : i ≠ 0 := fun h0 => hc.1 (by simp [h0])
    have hj0 : j ≠ 0 := fun h0 => hc.2 (by simp [h0])
    have h3 : O.valuation (z i₀) ^ (i + j - 1) = 1 := by
      have h4 : O.valuation (z i₀) * O.valuation (z i₀) ^ (i + j - 1) = O.valuation (z i₀) * 1 := by
        rw [mul_one, ← pow_succ', Nat.sub_add_cancel (by omega)]
        exact hab'.symm
      exact mul_left_cancel₀ height_cons_one_le_sum h4
    exact ((pow_lt_one_iff (by omega)).2 hlt).ne h3
  · have hx0 : (x : K) ≠ 0 := fun h0 => hx (Subtype.ext h0)
    obtain ⟨j, hj⟩ := key x x.2 hx0
    have h_loc_114 : z i₀ ^ j ≠ 0 := pow_ne_zero _ eva_108
    have wed_100 : O.valuation ((x : K) / z i₀ ^ j) = 1 := by
      rw [map_div₀, hj, map_pow, div_self (pow_ne_zero _ height_cons_one_le_sum)]
    have hmem : (x : K) / z i₀ ^ j ∈ O := (O.valuation_le_one_iff _).1 wed_100.le
    have hu : IsUnit (⟨_, hmem⟩ : O) := (hunit _).2 wed_100
    refine ⟨j, hu.unit, Subtype.ext ?_⟩
    simp only [IsUnit.unit_spec]
    push_cast
    field_simp

variable {M : ℕ} (X : HeightTransfer_1.EquivariantResidueModel M)

theorem top_intermediate_field_fg : (⊤ : IntermediateField ℚ X.K).FG := by
  classical
  exact ⟨Finset.univ.image X.x, by rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]; exact X.top⟩

theorem discrete_valuation_ring_of_divisorial (hn : 0 < X.n) {O : ValuationSubring X.K}
    (hO : V.SchemeSetting_1.IsDivisorial_1 ℚ X.n O) : IsDiscreteValuationRing O := by
  obtain ⟨z, i₀, h⟩ := AbsoluteValueData.centered_valuation_holds ℚ X.K X.n hn ⟨X.x ∘ X.T, X.basis⟩ (top_intermediate_field_fg X) O hO
  exact discrete_valuation_ring_of_uniform_derivation h

theorem algebraic_mem_valuation_subring_1 {L : Type} [Field L] [CharZero L] (O : ValuationSubring L)
    (hO : ∀ q : ℚ, (q : L) ∈ O) {a : L} (ha : IsAlgebraic ℚ a) : a ∈ O := by
  let : Algebra ℚ O := ((algebraMap ℚ L).codRestrict O (fun q => by simpa using hO q)).toAlgebra
  have : IsScalarTower ℚ O L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 (ha.isIntegral.tower_top (A := O))
  exact hy ▸ y.2

end Discrete

end w_arith.ProjectiveHeights_1
