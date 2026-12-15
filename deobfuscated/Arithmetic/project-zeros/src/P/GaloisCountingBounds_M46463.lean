module

public import P.PrimePowerWindowIterateJump_M88766
public import P.PairedCoordinateIndices_M32793
public import P.IntegralWeightSupportBound_M26729
public import P.GaloisWeightSupportBound_M62675

@[expose] public section

noncomputable section

open scoped BigOperators NNReal

namespace ExtendedRiemannHypothesis_1

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def nonnegative_profile_1 (a₀ : ℝ) (f : ℝ → ℝ) : ℕ → ℝ → ℝ≥0 := fun d μ =>
  if 0 < μ ∧ (d : ℝ) < f (Real.log (a₀ / μ)) then 1 else 0

def galois_weight_of_family (a₀ : ℝ) (f : (L ≃ₐ[ℚ] L) → ℝ → ℝ) : galois_weight_type L := fun τ => nonnegative_profile_1 a₀ (f τ)

namespace BlowupSequenceOpenCover

variable (E : BlowupSequenceOpenCover L)

def flat (a₀ : ℝ) (f : (L ≃ₐ[ℚ] L) → ℝ → ℝ) : PolynomialListBounds L := fun τ j =>
  ⌊sInf ((fun μ => f τ (Real.log (a₀ / μ))) '' E.real_slice j)⌋₊


section Block

variable {E} {κ : Type} [Fintype κ] {a₀ : ℝ} {S : κ → (L ≃ₐ[ℚ] L) → ℝ → ℝ} {n J : ℕ}

structure GaloisCountingBounds (E : BlowupSequenceOpenCover L) (a₀ : ℝ) (S : κ → (L ≃ₐ[ℚ] L) → ℝ → ℝ) (n J : ℕ) : Prop where
  initial_coeff_pos : 0 < a₀
  nonneg : ∀ k τ u, 0 ≤ S k τ u
  nat : ∀ k τ u, ∃ m : ℕ, S k τ u = m
  sum_le : ∀ τ u, ∑ k, S k τ u ≤ n
  disjoint_span_image_1 : ∀ k k' τ u, k ≠ k' → S k τ u = 0 ∨ S k' τ u = 0
  exists_group_factorization : ∀ k, ∃ u₀ : ℝ, ∀ τ u, S k τ u ≠ 0 → u₀ ≤ u ∧ u ≤ u₀ + Real.log 2
  supp : ∀ k τ u, S k τ u ≠ 0 → E.g.β < a₀ * Real.exp (-u) ∧ a₀ * Real.exp (-u) ≤ E.measure_scale_2 (E.preserves_product_and_polynomial - E.m₁)
  exists_uniform_witnesses : ∀ τ, ∃ s : Finset ℝ, s.card ≤ J ∧
    ∀ k u u', (∀ v ∈ s, v < min u u' ∨ max u u' < v) → S k τ u = S k τ u'

theorem flat_le_log_ratio {f : (L ≃ₐ[ℚ] L) → ℝ → ℝ} (hf : ∀ τ u, 0 ≤ f τ u) (τ : L ≃ₐ[ℚ] L) {j : ℕ}
    {μ : ℝ} (hμ : μ ∈ E.real_slice j) : (E.flat a₀ f τ j : ℝ) ≤ f τ (Real.log (a₀ / μ)) :=
  ArithmeticDistributions.slice_lower_bound_le_value hf τ hμ

theorem flat_of_constant_on_slice {f : (L ≃ₐ[ℚ] L) → ℝ → ℝ} (log_height_nat_cast_le_finrank_mul : ∀ τ u, ∃ m : ℕ, f τ u = m) {τ : L ≃ₐ[ℚ] L}
    {j : ℕ} {μ : ℝ} (hμ : μ ∈ E.real_slice j)
    (hc : ∀ μ' ∈ E.real_slice j, f τ (Real.log (a₀ / μ')) = f τ (Real.log (a₀ / μ))) :
    (E.flat a₀ f τ j : ℝ) = f τ (Real.log (a₀ / μ)) :=
  ArithmeticDistributions.slice_indicator_of_constant log_height_nat_cast_le_finrank_mul hμ hc

theorem normalized_action_compare (h : GaloisCountingBounds E a₀ S n J) (k : κ) (τ : L ≃ₐ[ℚ] L) (j : ℕ) : E.flat a₀ (S k) τ j ≤ n := by
  have h1 := flat_le_log_ratio (a₀ := a₀) (h.nonneg k) τ (ArithmeticDistributions.measure_scale_mul_exp_mem_slice E j)
  have h2 : S k τ (Real.log (a₀ / (E.measure_scale_2 j * Real.exp E.arithmetic_measure_constant))) ≤ n :=
    le_trans (Finset.single_le_sum (f := fun k => S k τ (Real.log (a₀ / (E.measure_scale_2 j * Real.exp E.arithmetic_measure_constant))))
      (fun k _ => h.nonneg k τ _) (Finset.mem_univ k)) (h.sum_le τ _)
  exact_mod_cast h1.trans h2

theorem sample_ne_zero_of_flat_ne_zero (h : GaloisCountingBounds E a₀ S n J) {k : κ} {σ : L ≃ₐ[ℚ] L} {i : ℕ}
    (eva_108 : E.flat a₀ (S k) σ i ≠ 0) :
    S k σ (Real.log a₀ - Real.log E.g.β - i * E.N₁ * E.g.η - E.arithmetic_measure_constant) ≠ 0 := by
  have h1 := flat_le_log_ratio (a₀ := a₀) (h.nonneg k) σ (ArithmeticDistributions.measure_scale_mul_exp_mem_slice E i)
  rw [ArithmeticDistributions.log_scaled_ratio_eq_sub E h.initial_coeff_pos] at h1
  have h2 : (1 : ℝ) ≤ E.flat a₀ (S k) σ i := by exact_mod_cast Nat.one_le_iff_ne_zero.2 eva_108
  intro h0
  rw [h0] at h1
  linarith

theorem flat_support_separation (h : GaloisCountingBounds E a₀ S n J) (k : κ) {σ σ' : L ≃ₐ[ℚ] L} {i i' : ℕ}
    (hx : E.flat a₀ (S k) σ i ≠ 0) (hx' : E.flat a₀ (S k) σ' i' ≠ 0) (hii : i' + E.m₁ ≤ i) : False := by
  obtain ⟨u₀, h_mem_1062⟩ := h.exists_group_factorization k
  have A := h_mem_1062 σ _ (sample_ne_zero_of_flat_ne_zero h hx)
  have B := h_mem_1062 σ' _ (sample_ne_zero_of_flat_ne_zero h hx')
  have h_loc_11658 : (5 : ℝ) ≤ E.P := by exact_mod_cast E.five_le_of_matrix_bound
  have hP : Real.log 2 < Real.log E.P := Real.log_lt_log (by norm_num) (by linarith)
  have h_loc_2841 : ((E.N₁ : ℝ) * E.m₁ * E.g.η) = Real.log E.P := E.relation_term_weight
  have hii' : ((i' : ℝ) + E.m₁) ≤ i := by exact_mod_cast hii
  have hN : (0 : ℝ) ≤ E.N₁ * E.g.η := mul_nonneg (Nat.cast_nonneg _) E.g.inv_sq_pos.le
  have : ((i' : ℝ) + E.m₁) * (E.N₁ * E.g.η) ≤ i * (E.N₁ * E.g.η) := mul_le_mul_of_nonneg_right hii' hN
  nlinarith

theorem galois_index_step_inj_on_support (h : GaloisCountingBounds E a₀ S n J) (k : κ) {x x' : (L ≃ₐ[ℚ] L) × ℕ} (hx : E.flat a₀ (S k) x.1 x.2 ≠ 0)
    (hx' : E.flat a₀ (S k) x'.1 x'.2 ≠ 0) (ht : E.galois_index_step x = E.galois_index_step x') : x = x' := by
  obtain ⟨τ, j⟩ := x
  obtain ⟨τ', j'⟩ := x'
  simp only [galois_index_step, Prod.mk.injEq] at ht
  obtain ⟨h1, h2⟩ := ht
  generalize hq : (E.preserves_product_and_polynomial - 1 - j) / E.m₁ = q at h1 h2
  generalize hq' : (E.preserves_product_and_polynomial - 1 - j') / E.m₁ = q' at h1 h2
  rcases lt_trichotomy q q' with hlt | heq | hgt
  · exfalso
    have := Nat.mul_le_mul_right E.m₁ (Nat.succ_le_of_lt hlt)
    rw [Nat.succ_mul] at this
    exact flat_support_separation h k hx hx' (by omega)
  · subst heq
    have hj : j = j' := by omega
    subst hj
    rw [mul_left_cancel h1]
  · exfalso
    have := Nat.mul_le_mul_right E.m₁ (Nat.succ_le_of_lt hgt)
    rw [Nat.succ_mul] at this
    exact flat_support_separation h k hx' hx (by omega)

open Classical in
theorem sum_filtered_fibers_reindex (h : GaloisCountingBounds E a₀ S n J) {M : ℝ}
    (hM : ∀ τ u, ∑ i ∈ Finset.range (E.preserves_product_and_polynomial + 1), ∑ k, S k (E.DifferentialGeneratingSystem ^ i * τ) (u + i * Real.log E.P) ≤ M)
    (t : (L ≃ₐ[ℚ] L) × ℕ) :
    ∑ k, ∑ x ∈ (Finset.univ ×ˢ Finset.range E.preserves_product_and_polynomial).filter (fun x => E.galois_index_step x = t),
      (E.flat a₀ (S k) x.1 x.2 : ℝ) ≤ M := by
  set F := (Finset.univ ×ˢ Finset.range E.preserves_product_and_polynomial).filter (fun x => E.galois_index_step x = t) with hF
  set u := Real.log a₀ - Real.log E.g.β - t.2 * E.N₁ * E.g.η - E.arithmetic_measure_constant with hu
  let q : (L ≃ₐ[ℚ] L) × ℕ → ℕ := fun x => (E.preserves_product_and_polynomial - 1 - x.2) / E.m₁
  have key : ∀ x ∈ F, x.1 = E.DifferentialGeneratingSystem ^ q x * t.1 ∧ x.2 + q x * E.m₁ = t.2 := by
    intro x hx
    have ht := (Finset.mem_filter.1 hx).2
    simp only [galois_index_step, Prod.ext_iff] at ht
    refine ⟨?_, ht.2⟩
    rw [← ht.1, ← mul_assoc, inv_pow, mul_inv_cancel, one_mul]
  have h_loc_2841 : Real.log E.P = (E.N₁ : ℝ) * E.m₁ * E.g.η := E.relation_term_weight.symm
  have hb : ∀ k, ∀ x ∈ F, (E.flat a₀ (S k) x.1 x.2 : ℝ) ≤
      S k (E.DifferentialGeneratingSystem ^ q x * t.1) (u + q x * Real.log E.P) := by
    intro k x hx
    obtain ⟨h1, h2⟩ := key x hx
    have hm := flat_le_log_ratio (a₀ := a₀) (h.nonneg k) x.1 (ArithmeticDistributions.measure_scale_mul_exp_mem_slice E x.2)
    rw [ArithmeticDistributions.log_scaled_ratio_eq_sub E h.initial_coeff_pos] at hm
    convert hm using 2
    · exact h1.symm
    · rw [hu, h_loc_2841, ← h2]; push_cast; ring
  have inj : ∀ x ∈ F, ∀ y ∈ F, q x = q y → x = y := by
    intro x hx y hy hxy
    obtain ⟨hx1, hx2⟩ := key x hx
    obtain ⟨hy1, hy2⟩ := key y hy
    refine Prod.ext ?_ ?_
    · rw [hx1, hy1, hxy]
    · rw [hxy] at hx2; omega
  have sub : F.image q ⊆ Finset.range (E.preserves_product_and_polynomial + 1) := by
    intro i hi
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hi
    exact Finset.mem_range.2 (Nat.lt_succ_of_le (le_trans (Nat.div_le_self _ _) (Nat.sub_le _ _) |>.trans
      (Nat.sub_le _ _)))
  calc ∑ k, ∑ x ∈ F, (E.flat a₀ (S k) x.1 x.2 : ℝ)
      ≤ ∑ k, ∑ x ∈ F, S k (E.DifferentialGeneratingSystem ^ q x * t.1) (u + q x * Real.log E.P) :=
        Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun x hx => hb k x hx
    _ = ∑ x ∈ F, ∑ k, S k (E.DifferentialGeneratingSystem ^ q x * t.1) (u + q x * Real.log E.P) := Finset.sum_comm
    _ = ∑ i ∈ F.image q, ∑ k, S k (E.DifferentialGeneratingSystem ^ i * t.1) (u + i * Real.log E.P) :=
        (Finset.sum_image (f := fun i : ℕ => ∑ k, S k (E.DifferentialGeneratingSystem ^ i * t.1) (u + i * Real.log E.P)) inj).symm
    _ ≤ ∑ i ∈ Finset.range (E.preserves_product_and_polynomial + 1), ∑ k, S k (E.DifferentialGeneratingSystem ^ i * t.1) (u + i * Real.log E.P) :=
        Finset.sum_le_sum_of_subset_of_nonneg sub fun i _ _ => Finset.sum_nonneg fun k _ => h.nonneg _ _ _
    _ ≤ M := hM t.1 u

theorem galois_step_sum_bound (h : GaloisCountingBounds E a₀ S n J) (m : ℕ) :
    ∑ k, galois_weight_pairing_1 m (galois_weight_of_family a₀ (S k)) (E.exists_multiple_of_eigenvalue_mem (E.flat a₀ (S k))) ≤
      Fintype.card (L ≃ₐ[ℚ] L) * n * (E.preserves_product_and_polynomial * E.g.η + J * (E.arithmetic_measure_constant + 2 * E.g.η)) :=
  ArithmeticDistributions.integral_weight_support_bound E h.initial_coeff_pos h.nonneg h.nat h.sum_le h.supp h.exists_uniform_witnesses m

theorem paired_coordinate_error_bound_1 (h : GaloisCountingBounds E a₀ S n J) (Z U : ℝ) :
    a₀ * prime_weighted_average E.P E.DifferentialGeneratingSystem Z U (∑ k, S k) -
        8 * Fintype.card (L ≃ₐ[ℚ] L) * (n : ℝ) ^ 2 * E.measure_scale_2 (E.preserves_product_and_polynomial - E.m₁) / E.P *
          ((J + 1) * E.arithmetic_measure_constant + 1 / ((E.N₁ : ℝ) - 1)) ≤
      E.PairedCoordinateIndices (fun τ j => ∑ k, E.flat a₀ (S k) τ j) := by
  classical
  choose s hs qua_113 using h.exists_uniform_witnesses
  have h_loc_24996 : (∑ k, S k) = fun τ u => ∑ k, S k τ u := by
    funext τ u
    simp only [Finset.sum_apply]
  rw [h_loc_24996]
  refine ArithmeticDistributions.galois_weight_support_bound E h.initial_coeff_pos (s := s) (fun σ u => Finset.sum_nonneg fun k _ => h.nonneg k σ u)
    (fun σ u => h.sum_le σ u) ?_ hs ?_ ?_ Z U
  · intro σ u eva_108
    obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero eva_108
    exact h.supp k σ u hk
  · intro σ u u' wed_100
    exact Finset.sum_congr rfl fun k _ => qua_113 σ k u u' wed_100
  · intro σ j _ wed_100 μ hμ
    have hconst : ∀ k, ∀ μ' ∈ E.real_slice j, S k σ (Real.log (a₀ / μ')) = S k σ (Real.log (a₀ / μ)) :=
      fun k => ArithmeticDistributions.log_slice_dichotomy E h.initial_coeff_pos (qua_113 σ k) wed_100 hμ
    show ∑ k, S k σ (Real.log (a₀ / μ)) = ((∑ k, E.flat a₀ (S k) σ j : ℕ) : ℝ)
    push_cast
    exact Finset.sum_congr rfl fun k _ => (flat_of_constant_on_slice (h.nat k) hμ (hconst k)).symm

end Block

end BlowupSequenceOpenCover

end ExtendedRiemannHypothesis_1
