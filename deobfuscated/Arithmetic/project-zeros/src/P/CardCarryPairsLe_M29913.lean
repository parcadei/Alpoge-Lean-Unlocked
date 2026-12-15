module
public import P.IntervalIndexUnique_M63071
public import P.PowLeRpowInvOfMulLe_M05345
public import P.ExistsUniformPairApproximationBound_M60352
import P.SiegelUniformizationFstOfProd_M67785
import P.SiegelUniformizationFstOfProd_M63204
import P.DisjointOfIndexNe_M04793

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.SignedPairingIdentities.ResidueMeasure_1

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.Filter


private theorem card_carry_pairs_le {n : ℕ} [NeZero n] (a : ZMod n) (v : ℕ) :
    (Finset.univ.filter fun c : ZMod n => n ≤ (a + c).val + v).card ≤ v := by
  classical
  have h1 : (Finset.univ.filter fun c : ZMod n => n ≤ (a + c).val + v).card =
      (Finset.univ.filter fun b : ZMod n => n ≤ b.val + v).card := by
    apply Finset.card_nbij' (fun c => a + c) (fun b => b - a)
    · exact fun c hc => by simpa using hc
    · exact fun b hb => by simpa using hb
    · exact fun c _ => by simp
    · exact fun b _ => by simp
  rw [h1]
  calc (Finset.univ.filter fun b : ZMod n => n ≤ b.val + v).card
      ≤ (Finset.Ico (n - v) n).card := by
        apply Finset.card_le_card_of_injOn (fun b => b.val)
        · intro b hb
          simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hb
          simp only [Finset.coe_Ico, Set.mem_Ico]
          exact ⟨by omega, ZMod.val_lt b⟩
        · intro b₁ _ b₂ _ h
          exact ZMod.val_injective n h
    _ ≤ v := by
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
    · exact fun x hx => by simpa using hx
    · exact fun x hx => by simpa using hx
    · exact fun x _ => by simp
    · exact fun x _ => by simp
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

private theorem twist_bijective {κ m N N₁ : ℕ} {𝓔 : Finset (NormalizedWeightCoordinates κ m → ℤ)} (D : NormalizedWeightCoordinates κ m → ZMod N₁) :
    Function.Bijective fun x : EquivariantDomainMap 𝓔 N => twist_equivariant_map (N₁ := N₁) x D :=
  (Equiv.prodCongr (Equiv.refl _) (Equiv.addRight fun α => (((D α).val : ℕ) : ZMod N))).bijective

private theorem twist_add_of_no_carry {κ m N Q N₁ : ℕ} [NeZero Q] {𝓔 : Finset (NormalizedWeightCoordinates κ m → ℤ)}
    (x : EquivariantDomainMap 𝓔 N) (d : NormalizedWeightCoordinates κ m → ZMod Q) (d₁ : NormalizedWeightCoordinates κ m → ZMod N₁)
    (h : ∀ α, (d α).val + (d₁ α).val < Q) :
    twist_equivariant_map (N₁ := Q) (twist_equivariant_map (N₁ := N₁) x d₁) d =
      twist_equivariant_map (N₁ := Q) x (fun α => prime_power_residue_family_condition.residue_shift_2 Q N₁ (d α) (d₁ α)) := by
  refine Prod.ext rfl (funext fun α => ?_)
  have hα := h α
  have wed_100 : (d α + (((d₁ α).val : ℕ) : ZMod Q)).val = (d α).val + (d₁ α).val := by
    rw [ZMod.val_add, ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.le_add_left _ _) hα),
      Nat.mod_eq_of_lt hα]
  simp only [twist_equivariant_map, combine_residue_families_1, prime_power_residue_family_condition.residue_shift_2]
  rw [wed_100]
  push_cast
  ring

open Classical in
private theorem residue_shift_assoc_exception_card {κ m N Q N₁ : ℕ} [NeZero N] [NeZero Q] [NeZero N₁] (𝓔 : Finset (NormalizedWeightCoordinates κ m → ℤ))
    {τ : ℝ} (hτ : ((κ * (m + 1) * N₁ : ℕ) : ℝ) ≤ τ * Q) :
    ((Finset.univ.filter fun p : EquivariantDomainMap 𝓔 N × (NormalizedWeightCoordinates κ m → ZMod Q) × (NormalizedWeightCoordinates κ m → ZMod N₁) =>
        twist_equivariant_map (N₁ := Q) (twist_equivariant_map (N₁ := N₁) p.1 p.2.2) p.2.1 ≠
          twist_equivariant_map (N₁ := Q) p.1 (fun α => prime_power_residue_family_condition.residue_shift_2 Q N₁ (p.2.1 α) (p.2.2 α))).card : ℝ) ≤
      τ * (Fintype.card (EquivariantDomainMap 𝓔 N) * Fintype.card (NormalizedWeightCoordinates κ m → ZMod Q) *
        Fintype.card (NormalizedWeightCoordinates κ m → ZMod N₁)) := by
  have hQ : (0 : ℝ) < Q := Nat.cast_pos.mpr (NeZero.pos Q)
  let S : NormalizedWeightCoordinates κ m → Finset (EquivariantDomainMap 𝓔 N × (NormalizedWeightCoordinates κ m → ZMod Q) × (NormalizedWeightCoordinates κ m → ZMod N₁)) := fun β =>
    Finset.univ.filter fun p => Q ≤ (p.2.1 β).val + (p.2.2 β).val
  have hS : ∀ β, Q * (S β).card ≤
      N₁ * Fintype.card (EquivariantDomainMap 𝓔 N × (NormalizedWeightCoordinates κ m → ZMod Q) × (NormalizedWeightCoordinates κ m → ZMod N₁)) :=
    fun β => invariant_weight_card_bound
      (fun c => Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr
        (Equiv.addRight (Pi.single β c : NormalizedWeightCoordinates κ m → ZMod Q)) (Equiv.refl _)))
      (fun p : EquivariantDomainMap 𝓔 N × (NormalizedWeightCoordinates κ m → ZMod Q) × (NormalizedWeightCoordinates κ m → ZMod N₁) => p.2.1 β)
      (fun p : EquivariantDomainMap 𝓔 N × (NormalizedWeightCoordinates κ m → ZMod Q) × (NormalizedWeightCoordinates κ m → ZMod N₁) => (p.2.2 β).val) N₁
      (fun c p => by simp [Equiv.prodCongr_apply])
      (fun c p => by simp [Equiv.prodCongr_apply]) (fun p => (ZMod.val_lt _).le)
  have h_loc_23895 : Fintype.card (NormalizedWeightCoordinates κ m) = κ * (m + 1) := by
    simp [NormalizedWeightCoordinates, Fintype.card_prod, Fintype.card_fin]
  have hP : (Fintype.card (EquivariantDomainMap 𝓔 N) : ℝ) * Fintype.card (NormalizedWeightCoordinates κ m → ZMod Q) *
      Fintype.card (NormalizedWeightCoordinates κ m → ZMod N₁) =
      (Fintype.card (EquivariantDomainMap 𝓔 N × (NormalizedWeightCoordinates κ m → ZMod Q) × (NormalizedWeightCoordinates κ m → ZMod N₁)) : ℝ) := by
    push_cast [Fintype.card_prod]
    ring
  rw [hP]
  have hsum : Q * ∑ β, (S β).card ≤
      κ * (m + 1) * N₁ * Fintype.card (EquivariantDomainMap 𝓔 N × (NormalizedWeightCoordinates κ m → ZMod Q) × (NormalizedWeightCoordinates κ m → ZMod N₁)) := by
    rw [Finset.mul_sum]
    calc ∑ β, Q * (S β).card
        ≤ ∑ _β : NormalizedWeightCoordinates κ m, N₁ * Fintype.card (EquivariantDomainMap 𝓔 N × (NormalizedWeightCoordinates κ m → ZMod Q) × (NormalizedWeightCoordinates κ m → ZMod N₁)) :=
          Finset.sum_le_sum fun β _ => hS β
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, h_loc_23895, smul_eq_mul]
          ring
  have hcard : (Finset.univ.filter fun p : EquivariantDomainMap 𝓔 N × (NormalizedWeightCoordinates κ m → ZMod Q) × (NormalizedWeightCoordinates κ m → ZMod N₁) =>
        twist_equivariant_map (N₁ := Q) (twist_equivariant_map (N₁ := N₁) p.1 p.2.2) p.2.1 ≠
          twist_equivariant_map (N₁ := Q) p.1 (fun α => prime_power_residue_family_condition.residue_shift_2 Q N₁ (p.2.1 α) (p.2.2 α))).card ≤
      ∑ β, (S β).card := by
    refine le_trans (Finset.card_le_card ?_) Finset.card_biUnion_le
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, S, Finset.mem_filter]
    by_contra eva_108
    simp only [not_exists, not_le] at eva_108
    exact hp (twist_add_of_no_carry p.1 p.2.1 p.2.2 eva_108)
  have h_loc_3471 : (Q : ℝ) * ((Finset.univ.filter
        fun p : EquivariantDomainMap 𝓔 N × (NormalizedWeightCoordinates κ m → ZMod Q) × (NormalizedWeightCoordinates κ m → ZMod N₁) =>
          twist_equivariant_map (N₁ := Q) (twist_equivariant_map (N₁ := N₁) p.1 p.2.2) p.2.1 ≠
            twist_equivariant_map (N₁ := Q) p.1 (fun α => prime_power_residue_family_condition.residue_shift_2 Q N₁ (p.2.1 α) (p.2.2 α))).card : ℝ) ≤
      ((κ * (m + 1) * N₁ : ℕ) : ℝ) *
        Fintype.card (EquivariantDomainMap 𝓔 N × (NormalizedWeightCoordinates κ m → ZMod Q) × (NormalizedWeightCoordinates κ m → ZMod N₁)) := by
    exact_mod_cast (Nat.mul_le_mul_left Q hcard).trans hsum
  have h_loc_12494 := mul_le_mul_of_nonneg_right hτ
    (Nat.cast_nonneg (α := ℝ) (Fintype.card (EquivariantDomainMap 𝓔 N × (NormalizedWeightCoordinates κ m → ZMod Q) × (NormalizedWeightCoordinates κ m → ZMod N₁))))
  refine le_of_mul_le_mul_left ?_ hQ
  calc _ ≤ _ := h_loc_3471
    _ ≤ _ := h_loc_12494
    _ = _ := by ring

private theorem sum_indicator_eq_of_mem (g : FiniteSetWithZeroAndFinset) (s : Finset ℕ) (c : ℕ → ℝ≥0) {i : ℕ} {μ : ℝ} (hμ : μ ∈ g.tendsto_centered_value_log i) :
    ∑ i' ∈ s, c i' * (g.tendsto_centered_value_log i').indicator 1 μ = if i ∈ s then c i else 0 := by
  have h_loc_5629 : ∀ i', c i' * (g.tendsto_centered_value_log i').indicator 1 μ = if i = i' then c i' else 0 := by
    intro i'
    by_cases h : i = i'
    · subst h
      simp [hμ]
    · have hn : μ ∉ g.tendsto_centered_value_log i' := fun h' => Set.disjoint_left.mp (g.disjoint_of_index_ne h) hμ h'
      simp [h, hn]
  rw [Finset.sum_congr rfl (fun i' _ => h_loc_5629 i'), Finset.sum_ite_eq]

private theorem sum_indicator_zero_outside (g : FiniteSetWithZeroAndFinset) (s : Finset ℕ) (c : ℕ → ℝ≥0) {μ : ℝ}
    (hμ : ∀ i ∈ s, μ ∉ g.tendsto_centered_value_log i) : ∑ i' ∈ s, c i' * (g.tendsto_centered_value_log i').indicator 1 μ = 0 :=
  Finset.sum_eq_zero fun i hi => by simp [hμ i hi]

private theorem exists_mem_of_indicator_sum_ne_zero (g : FiniteSetWithZeroAndFinset) (s : Finset ℕ) (c : ℕ → ℝ≥0) {μ : ℝ}
    (h : ∑ i' ∈ s, c i' * (g.tendsto_centered_value_log i').indicator 1 μ ≠ 0) : ∃ i ∈ s, μ ∈ g.tendsto_centered_value_log i := by
  by_contra eva_108
  push Not at eva_108
  exact h (sum_indicator_zero_outside g s c eva_108)

private theorem exists_truncated_weight_bound (g : FiniteSetWithZeroAndFinset) {κ m : ℕ} (i₀ kl linear_approximation_filter : ℕ) (α : NormalizedWeightCoordinates κ m) (j : ℕ) (μ : ℝ) :
    finite_ball_weight_3 g i₀ kl linear_approximation_filter α j μ = ∑ i ∈ Finset.Ico (i₀ - kl) (i₀ + linear_approximation_filter),
      (fun i => if i₀ ≤ i then ((m - (α.2 : ℕ) - j : ℕ) : ℝ≥0) / (5 * m) else if j < m then 1 else 0) i *
        (g.tendsto_centered_value_log i).indicator 1 μ := rfl

private theorem piecewise_ball_weight_le_one {κ m : ℕ} (i₀ i : ℕ) (α : NormalizedWeightCoordinates κ m) (j : ℕ) :
    (if i₀ ≤ i then ((m - (α.2 : ℕ) - j : ℕ) : ℝ≥0) / (5 * m) else if j < m then 1 else 0) ≤ 1 := by
  split_ifs
  · rcases Nat.eq_zero_or_pos m with h0 | h0
    · simp [h0]
    · have h5 : (0 : ℝ≥0) < 5 * m := by positivity
      rw [div_le_one h5]
      have : ((m - (α.2 : ℕ) - j : ℕ) : ℝ≥0) ≤ (m : ℝ≥0) := by exact_mod_cast (by omega)
      exact this.trans (le_mul_of_one_le_left zero_le (by norm_num))
  · exact le_rfl
  · exact zero_le

private theorem finite_ball_weight_bounds {g : FiniteSetWithZeroAndFinset} {i₀ kl linear_approximation_filter κ m : ℕ} (hK : i₀ + linear_approximation_filter ≤ g.K) (α : NormalizedWeightCoordinates κ m) :
    com_125.nonnegative_function_family_bound m (finite_ball_weight_3 g i₀ kl linear_approximation_filter α) ∧ g.is_ball_bound (finite_ball_weight_3 g i₀ kl linear_approximation_filter α) ∧ (∀ j μ, finite_ball_weight_3 g i₀ kl linear_approximation_filter α j μ ≤ 1) ∧
      (∀ j μ, finite_ball_weight_3 g i₀ kl linear_approximation_filter α j μ ≠ 0 → ∃ i ∈ Finset.Ico (i₀ - kl) (i₀ + linear_approximation_filter), μ ∈ g.tendsto_centered_value_log i) := by
  have hle : ∀ j μ, finite_ball_weight_3 g i₀ kl linear_approximation_filter α j μ ≤ 1 := by
    intro j μ
    rw [exists_truncated_weight_bound]
    by_cases h : ∃ i, μ ∈ g.tendsto_centered_value_log i
    · obtain ⟨i, hi⟩ := h
      rw [sum_indicator_eq_of_mem g _ _ hi]
      by_cases hs : i ∈ Finset.Ico (i₀ - kl) (i₀ + linear_approximation_filter)
      · simp only [hs, ↓reduceIte]
        exact piecewise_ball_weight_le_one i₀ i α j
      · simp only [hs, ↓reduceIte]
        exact zero_le
    · push Not at h
      rw [sum_indicator_zero_outside g _ _ fun i _ => h i]
      exact zero_le
  refine ⟨⟨fun j => ?_, ⟨1, hle⟩, fun j μ => ?_, fun j hj => ?_⟩, ⟨fun j i _ μ hμ μ' hμ' => ?_, fun j μ hμ => ?_⟩,
    hle, fun j μ h => ?_⟩
  · unfold finite_ball_weight_3
    refine Finset.measurable_sum _ fun i _ => ?_
    exact measurable_const.mul (measurable_const.indicator measurableSet_Ioc)
  · rw [exists_truncated_weight_bound, exists_truncated_weight_bound]
    refine Finset.sum_le_sum fun i _ => mul_le_mul_left ?_ _
    dsimp only
    split_ifs <;> first | (gcongr; omega) | exact le_rfl | exact zero_le | omega
  · funext μ
    rw [exists_truncated_weight_bound]
    refine Finset.sum_eq_zero fun i _ => ?_
    have h0 : m - (α.2 : ℕ) - j = 0 := by omega
    simp only [h0, Nat.cast_zero, zero_div]
    split_ifs <;> first | omega | simp
  · rw [exists_truncated_weight_bound, exists_truncated_weight_bound, sum_indicator_eq_of_mem g _ _ hμ, sum_indicator_eq_of_mem g _ _ hμ']
  · rw [exists_truncated_weight_bound]
    refine sum_indicator_zero_outside g _ _ fun i hi => hμ i ?_
    rw [Finset.mem_Ico] at hi
    omega
  · rw [exists_truncated_weight_bound] at h
    exact exists_mem_of_indicator_sum_ne_zero g _ _ h

private theorem iterate_ball_bound_le_one {g : FiniteSetWithZeroAndFinset} {i₀ kl linear_approximation_filter m : ℕ} (hK : i₀ + linear_approximation_filter ≤ g.K) (row : ℕ) :
    com_125.nonnegative_function_family_bound m (iterate_ball_bound g i₀ kl linear_approximation_filter m m row) ∧ g.is_ball_bound (iterate_ball_bound g i₀ kl linear_approximation_filter m m row) ∧
      (∀ j μ, iterate_ball_bound g i₀ kl linear_approximation_filter m m row j μ ≤ 1) ∧
      (∀ j μ, iterate_ball_bound g i₀ kl linear_approximation_filter m m row j μ ≠ 0 → ∃ i ∈ Finset.Ico (i₀ - kl) (i₀ + linear_approximation_filter), μ ∈ g.tendsto_centered_value_log i) := by
  obtain ⟨h1, h2, h3⟩ := row_error_le_profile (kl := kl) (m := m) hK (n := m) le_rfl m row
  obtain ⟨-, -, hei_103⟩ := ball_row_profile_dichotomy (kl := kl) hK (n := m) (k := m) (row := row) le_rfl
  refine ⟨h1, h2, fun j μ => (h3 j μ).trans ?_, fun j μ h => ?_⟩
  · rcases hei_103 j μ with h | h <;> rw [h]
    exact zero_le
  · have hs : ball_row_profile g i₀ kl linear_approximation_filter m row j μ ≠ 0 := by
      intro h0
      exact h (le_antisymm ((h3 j μ).trans h0.le) zero_le)
    unfold ball_row_profile at hs
    obtain ⟨i, hi, eva_108⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
    refine ⟨i, hi, ?_⟩
    by_contra hμ
    apply eva_108
    split_ifs <;> simp [hμ]

private theorem exists_separated_moduli_2 {T : ℝ} (hT : 100 ≤ T)
    (h_loc_2028 : T ^ (1 / 2000 : ℝ) + 21 * Real.log T ≤ T ^ (1 / 1000 : ℝ)) {Q : ℕ} (h_ne_zero_368 : 0 < Q)
    (hQ : Real.log Q ≤ T ^ (1 / 2000 : ℝ)) :
    ∃ Q' Q₂ : ℕ, 0 < Q' ∧ 0 < Q₂ ∧ (Q : ℝ) * T ^ 10 ≤ Q' ∧ (Q' : ℝ) * T ^ 10 ≤ Q₂ ∧
      T ^ (1 / 2000 : ℝ) ≤ Real.log Q' ∧ Real.log Q' ≤ T ^ (1 / 1000 : ℝ) ∧
      T ^ (1 / 2000 : ℝ) ≤ Real.log Q₂ ∧ Real.log Q₂ ≤ T ^ (1 / 1000 : ℝ) := by
  set E := Real.exp (T ^ (1 / 2000 : ℝ)) with h_loc_18443
  have pol_110 : (1 : ℝ) ≤ T := by linarith
  have adj_101 : (0 : ℝ) < T := by linarith
  have number_field_polynomial_4 : 1 ≤ E := Real.one_le_exp (by positivity)
  have h_loc_1940 : 0 < E := Real.exp_pos _
  have h_loc_3903 : 0 ≤ Real.log T := Real.log_nonneg pol_110
  have h_loc_379 : (Q : ℝ) ≤ E := by
    rw [← Real.exp_log (Nat.cast_pos.mpr h_ne_zero_368)]
    exact Real.exp_le_exp.mpr hQ
  have h_ne_zero_1243 : (100 : ℝ) ≤ T ^ 10 := by
    calc (100 : ℝ) ≤ T := hT
      _ = T ^ 1 := (pow_one T).symm
      _ ≤ T ^ 10 := pow_le_pow_right₀ pol_110 (by norm_num)
  have h_loc_19907 : T ^ 20 = T ^ 10 * T ^ 10 := by ring
  have h_loc_24536 : T ^ 21 = T ^ 20 * T := by ring
  have hA : 0 ≤ E * T ^ 10 := by positivity
  have hB1 : 1 ≤ E * T ^ 21 := one_le_mul_of_one_le_of_one_le number_field_polynomial_4 (one_le_pow₀ pol_110)
  set Q' := ⌈E * T ^ 10⌉₊ with h_arg_3443
  set Q₂ := ⌊E * T ^ 21⌋₊ with h_arg_1911
  have h_le_1634 : E * T ^ 10 ≤ Q' := Nat.le_ceil _
  have h_loc_2763 : (Q' : ℝ) < E * T ^ 10 + 1 := Nat.ceil_lt_add_one hA
  have h_lt_1235 : E * T ^ 21 - 1 < Q₂ := Nat.sub_one_lt_floor _
  have h_loc_23761 : (Q₂ : ℝ) ≤ E * T ^ 21 := Nat.floor_le (by linarith)
  have h_lt_518 : (0 : ℝ) < Q' := lt_of_lt_of_le (by positivity) h_le_1634
  have exists_square_parameter_configuration : (Q' : ℝ) * T ^ 10 ≤ Q₂ := by
    have h1 : (Q' : ℝ) * T ^ 10 ≤ (E * T ^ 10 + 1) * T ^ 10 :=
      mul_le_mul_of_nonneg_right h_loc_2763.le (by positivity)
    have h2 : T ^ 10 + 1 ≤ T ^ 20 := by nlinarith
    have h3 : T ^ 20 ≤ E * T ^ 20 * (T - 1) := by
      have : 1 ≤ E * (T - 1) := by nlinarith
      nlinarith [pow_pos adj_101 20]
    have h4 : (E * T ^ 10 + 1) * T ^ 10 ≤ E * T ^ 21 - 1 := by
      rw [h_loc_24536]
      nlinarith
    linarith
  have h_loc_4401 : (0 : ℝ) < Q₂ := by
    have : (0 : ℝ) < (Q' : ℝ) * T ^ 10 := by positivity
    linarith
  have h_loc_20811 : (Q' : ℝ) ≤ Q₂ := by
    have : (Q' : ℝ) ≤ (Q' : ℝ) * T ^ 10 := le_mul_of_one_le_right h_lt_518.le (by linarith)
    linarith
  have h_le_1207 : Real.log E = T ^ (1 / 2000 : ℝ) := Real.log_exp _
  have hlo : T ^ (1 / 2000 : ℝ) ≤ Real.log Q' := by
    calc T ^ (1 / 2000 : ℝ) ≤ T ^ (1 / 2000 : ℝ) + 10 * Real.log T := by linarith
      _ = Real.log (E * T ^ 10) := by
        rw [Real.log_mul h_loc_1940.ne' (by positivity), h_le_1207, Real.log_pow]
        push_cast
        ring
      _ ≤ Real.log Q' := Real.log_le_log (by positivity) h_le_1634
  have hhi : Real.log Q₂ ≤ T ^ (1 / 1000 : ℝ) := by
    calc Real.log Q₂ ≤ Real.log (E * T ^ 21) := Real.log_le_log h_loc_4401 h_loc_23761
      _ = T ^ (1 / 2000 : ℝ) + 21 * Real.log T := by
        rw [Real.log_mul h_loc_1940.ne' (by positivity), h_le_1207, Real.log_pow]
        push_cast
        ring
      _ ≤ _ := h_loc_2028
  have hmono : Real.log Q' ≤ Real.log Q₂ := Real.log_le_log h_lt_518 h_loc_20811
  exact ⟨Q', Q₂, by exact_mod_cast h_lt_518, by exact_mod_cast h_loc_4401,
    (mul_le_mul_of_nonneg_right h_loc_379 (by positivity)).trans h_le_1634, exists_square_parameter_configuration, hlo, hmono.trans hhi, hlo.trans hmono, hhi⟩

theorem exists_domain_map_exponent : ∃ c : ℕ, ∀ {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} {κ m N Q N₁ i₀ kl linear_approximation_filter : ℕ} [NeZero N]
    [NeZero Q] [NeZero N₁] {𝓔 : Finset (NormalizedWeightCoordinates κ m → ℤ)} {ξ : Inv_100 w (EquivariantDomainMap 𝓔 N)} {δ S Λ e τ : ℝ},
    prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc → m ≤ sc.n → i₀ + linear_approximation_filter ≤ g.K →
    sc.T ^ (1 / 2000 : ℝ) + 21 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    finite_ball_condition w sc g i₀ kl linear_approximation_filter m Q →
    (N₁ : ℝ) * sc.T ^ c ≤ Q → Real.log Q ≤ sc.T ^ (1 / 2000 : ℝ) →
    ∀ (ζ₁ : ∀ α : NormalizedWeightCoordinates κ m, ResidueCellEstimate w sc Q (iterate_ball_bound g i₀ kl linear_approximation_filter m m α.2))
      (ζ : ∀ α : NormalizedWeightCoordinates κ m, ResidueCellEstimate w sc N₁ (finite_ball_weight_3 g i₀ kl linear_approximation_filter α)),
    (∀ α, prime_power_residue_family_condition.ResidueMomentBounds (ζ₁ α)) → (∀ α, prime_power_residue_family_condition.ResidueMomentBounds (ζ α)) →
    Le (twist_equivariant_map (𝓔 := 𝓔) (N₁ := Q)) ξ (Inv_100.smul (5 * m : ℝ≥0) (Inv_100.wei_100 fun α => (ζ₁ α).toInv_100)) δ →
    FiniteIndexData.dist_le_of_observable_family_close ξ S Λ e → 0 ≤ τ → τ ≤ 1 → ((κ * (m + 1) * N₁ : ℕ) : ℝ) ≤ τ * Q →
    Le (twist_equivariant_map (𝓔 := 𝓔) (N₁ := N₁)) ξ (Inv_100.smul (5 * m : ℝ≥0) (Inv_100.wei_100 fun α => (ζ α).toInv_100))
      (2 * δ + 2 * (5 * m * (prime_power_residue_family_condition.neg_mul_error_bound sc 2 * √((κ * (m + 1) : ℕ) : ℝ))) + e + Λ * int_to_lex_product τ S) := by
  obtain ⟨c₀, hc₀⟩ := prime_power_residue_family_condition.exists_uniform_pair_approximation_bound
  refine ⟨c₀, ?_⟩
  intro w sc g κ m N Q N₁ i₀ kl linear_approximation_filter _ _ _ 𝓔 ξ δ S Λ e τ h_loc_22471 _ hK h_loc_2028 hsup h_loc_1709 h_loc_2990 ζ₁ ζ hζ₁ hζ h₁ hM
    h_loc_6163 hτ₁ hτ
  obtain ⟨Q', Q₂, h_loc_24509, h_loc_5132, hQQ', h_loc_20811, h_loc_22453, h_loc_4268, h_loc_19705, h_le_1202⟩ :=
    exists_separated_moduli_2 sc.hundred_le_thirtieth_power h_loc_2028 (NeZero.pos Q) h_loc_2990
  have : NeZero Q' := ⟨h_loc_24509.ne'⟩
  have : NeZero Q₂ := ⟨h_loc_5132.ne'⟩
  have hper : ∀ α : NormalizedWeightCoordinates κ m, Le (prime_power_residue_family_condition.residue_shift_2 Q N₁) (ζ₁ α).toInv_100 (ζ α).toInv_100 (prime_power_residue_family_condition.neg_mul_error_bound sc 2) := by
    intro α
    obtain ⟨harnack_imaginary_part, polynomial_differentiation, analytic_germ_condition_holds, ha4⟩ := iterate_ball_bound_le_one (kl := kl) (m := m) hK α.2
    obtain ⟨hb1, hb2, h_mem_2364, h_loc_15306⟩ := finite_ball_weight_bounds (kl := kl) hK α
    have h_lt_1192 := hsup _ harnack_imaginary_part polynomial_differentiation analytic_germ_condition_holds ha4
    have h_le_6888 := hsup _ hb1 hb2 h_mem_2364 h_loc_15306
    exact hc₀ (iterate_le_finite_ball α) (h_lt_1192.1 Q' h_loc_22453 h_loc_4268).some (h_le_6888.1 Q' h_loc_22453 h_loc_4268).some
      (h_lt_1192.1 Q₂ h_loc_19705 h_le_1202).some (hζ₁ α) (hζ α) h_loc_1709 hQQ' h_loc_20811 h_le_1202 h_loc_4268 h_loc_22471
  have hpi : Le (fun (a : NormalizedWeightCoordinates κ m → ZMod Q) (d : NormalizedWeightCoordinates κ m → ZMod N₁) α => prime_power_residue_family_condition.residue_shift_2 Q N₁ (a α) (d α))
      (Inv_100.wei_100 fun α => (ζ₁ α).toInv_100) (Inv_100.wei_100 fun α => (ζ α).toInv_100)
      (Real.sqrt (∑ _α : NormalizedWeightCoordinates κ m, prime_power_residue_family_condition.neg_mul_error_bound sc 2 ^ 2)) :=
    FiniteIndexData.weighted_product_estimate_1 (act := fun _ => prime_power_residue_family_condition.residue_shift_2 Q N₁) hper
  have hch : Le (twist_equivariant_map (𝓔 := 𝓔) (N₁ := N₁)) ξ
      (Inv_100.smul (5 * m : ℝ≥0) (Inv_100.wei_100 fun α => (ζ α).toInv_100))
      (2 * δ + 2 * (((5 * m : ℝ≥0) : ℝ) * Real.sqrt (∑ _α : NormalizedWeightCoordinates κ m, prime_power_residue_family_condition.neg_mul_error_bound sc 2 ^ 2)) + e +
        Λ * int_to_lex_product τ S) :=
    FiniteIndexData.shift_box_relation_comp (act := fun x d => twist_equivariant_map (N₁ := Q) x d)
      (shift_box_pair := fun (a : NormalizedWeightCoordinates κ m → ZMod Q) (d : NormalizedWeightCoordinates κ m → ZMod N₁) α => prime_power_residue_family_condition.residue_shift_2 Q N₁ (a α) (d α))
      (h_arg_9646 := fun x d => twist_equivariant_map (N₁ := N₁) x d) h₁ (FiniteIndexData.le_smul hpi (5 * m : ℝ≥0)) (fun D => twist_bijective (N := N) (𝓔 := 𝓔) D)
      h_loc_6163 hτ₁ (by convert residue_shift_assoc_exception_card (N := N) 𝓔 hτ) hM
  have h_loc_23895 : Fintype.card (NormalizedWeightCoordinates κ m) = κ * (m + 1) := by
    simp [NormalizedWeightCoordinates, Fintype.card_prod, Fintype.card_fin]
  have hlo_101 : ((5 * m : ℝ≥0) : ℝ) * Real.sqrt (∑ _α : NormalizedWeightCoordinates κ m, prime_power_residue_family_condition.neg_mul_error_bound sc 2 ^ 2) =
      5 * m * (prime_power_residue_family_condition.neg_mul_error_bound sc 2 * √((κ * (m + 1) : ℕ) : ℝ)) := by
    have h0 : 0 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 2 := Real.rpow_nonneg (by linarith [sc.hundred_le_thirtieth_power]) _
    rw [Finset.sum_const, Finset.card_univ, h_loc_23895, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _),
      Real.sqrt_sq h0]
    push_cast
    ring
  rw [hlo_101] at hch
  exact hch

end ExtendedRiemannHypothesis_1.SignedPairingIdentities.ResidueMeasure_1
