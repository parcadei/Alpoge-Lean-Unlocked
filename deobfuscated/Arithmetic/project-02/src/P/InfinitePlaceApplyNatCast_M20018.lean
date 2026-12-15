module
public import P.WeightedLatticeBasis_M44847
public import P.DeterminantHeightLe_M64331
public import P.MonicSpecializationBound_M73552

@[expose] public section

noncomputable section

namespace w_arith.scalar_extension_condition_1

open NumberField AbcStatement_1

section
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {m : ℕ} {α : Type}

theorem integral_structure_matrices.mono {e : α → K} {B B' : ℝ} (h : integral_structure_matrices F m e B) (hB : B ≤ B') : integral_structure_matrices F m e B' := by
  obtain ⟨M, b, hb, hT⟩ := h
  exact ⟨M, b, hb, fun τ => (hT τ).imp fun T hT => ⟨fun j => (hT.1 j).trans hB, hT.2⟩⟩

variable (F m) in
theorem exists_integral_structure_bound [Finite α] (e : α → K) : ∃ B, integral_structure_matrices F m e B := by
  classical
  set p : (Fin m → α) → K := fun τ => ∏ i, e (τ i)
  set V := Submodule.span F (Set.range p)
  have : FiniteDimensional F V := FiniteDimensional.span_of_finite F (Set.finite_range p)
  let b := Module.finBasis F V
  have hp : ∀ τ, p τ ∈ V := fun τ => Submodule.subset_span ⟨τ, rfl⟩
  obtain ⟨B, hB⟩ := Finite.exists_le
    (fun x : (Fin m → α) × Fin (Module.finrank F V) => ht (b.repr ⟨p x.1, hp x.1⟩ x.2))
  refine ⟨B, _, fun j => (b j : K), b.linearIndependent.map' V.subtype V.ker_subtype,
    fun τ => ⟨fun j => b.repr ⟨p τ, hp τ⟩ j, fun j => hB (τ, j), ?_⟩⟩
  have := congrArg Subtype.val (b.sum_repr ⟨p τ, hp τ⟩)
  exact this.symm.trans (by rw [Submodule.coe_sum]; simp)

omit [NumberField F] in
private theorem infinite_place_apply_nat_cast (v : InfinitePlace F) (N : ℕ) : v (N : F) = N := by
  rw [← v.norm_embedding_eq, map_natCast, Complex.norm_natCast]

omit [NumberField F] in
private theorem infinite_place_nonneg_1 (v : InfinitePlace F) (x : F) : 0 ≤ v x := by
  rw [← v.norm_embedding_eq]
  exact norm_nonneg _

theorem weighted_lattice_product_bound {n n' : ℕ} {E E' : Submodule F K} {Λ Λ' : Submodule (𝓞 F) K}
    {N N' : InfinitePlace F → K → ℝ} {B : ℝ} (hB : 0 ≤ B) {f : Fin n → K} {lam : Fin n → ℝ} {f' : Fin n' → K}
    {h_loc_24045 : Fin n' → ℝ} (hf : WeightedLatticeBasis E Λ N (Real.exp B) f lam)
    (hf' : WeightedLatticeBasis E' Λ' N' (Real.exp B) f' h_loc_24045)
    (hΛ : ∀ s : Fin m → K, (∀ i, s i ∈ Λ) → ∏ i, s i ∈ Λ') (hN : ∀ v, ∀ s ∈ E, 0 ≤ N v s)
    (hmul : ∀ v (s : Fin m → K), (∀ i, s i ∈ E) → N' v (∏ i, s i) ≤ Real.exp B * ∏ i, N v (s i))
    (homogeneous_pred : ∀ a, lam a ≤ Real.exp B) (h_lt_96 : ∀ a, Real.exp (-B) ≤ h_loc_24045 a) :
    integral_structure_matrices F m f ((2 * m + 8) * B) := by
  obtain ⟨N₀, hN₀, h_arg_5927, hidx⟩ := hf'.index
  refine ⟨n', f', hf'.linearIndependent, fun τ => ?_⟩
  obtain ⟨c, hc⟩ := hidx _ (hΛ _ fun i => hf.mem (τ i))
  have h_loc_11103 : (N₀ : F) ≠ 0 := by exact_mod_cast hN₀.ne'
  have h_loc_23778 : ∏ i, f (τ i) = ∑ j, ((N₀ : F)⁻¹ * c j) • f' j := by
    rw [← one_smul F (∏ i, f (τ i)), ← inv_mul_cancel₀ h_loc_11103, ← smul_smul, hc, Finset.smul_sum]
    simp_rw [smul_smul]
  refine ⟨fun j => (N₀ : F)⁻¹ * c j, fun j => ?_, h_loc_23778⟩
  have hE : ∀ a, f a ∈ E := fun a => hf.span_eq ▸ Submodule.subset_span ⟨a, rfl⟩
  have h_mem_1729 : ∀ v, N' v (∏ i, f (τ i)) ≤ Real.exp B * Real.exp (m * B) := by
    intro v
    refine (hmul v _ fun i => hE _).trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos B).le)
    have := Finset.prod_le_prod₀ (s := Finset.univ) (fun i _ => hN v _ (hE (τ i)))
      fun i _ => (hf.norm_le v (τ i)).trans (homogeneous_pred _)
    rwa [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul] at this
  have h_lt_1271 : ∀ v : InfinitePlace F, v ((N₀ : F)⁻¹ * c j) ≤ Real.exp ((m + 3) * B) := by
    intro v
    have h1 := hf'.coeff_le_valuation_sum v (fun j => (N₀ : F)⁻¹ * c j) j
    rw [← h_loc_23778] at h1
    have h2 : v ((N₀ : F)⁻¹ * c j) * Real.exp (-B) ≤ Real.exp B * (Real.exp B * Real.exp (m * B)) :=
      (mul_le_mul_of_nonneg_left (h_lt_96 j) (infinite_place_nonneg_1 v _)).trans
        (h1.trans (mul_le_mul_of_nonneg_left (h_mem_1729 v) (Real.exp_pos B).le))
    rw [← Real.exp_add, ← Real.exp_add, ← le_div_iff₀ (Real.exp_pos _), ← Real.exp_sub] at h2
    exact h2.trans_eq (by ring_nf)
  have h_le_1258 : ∀ v : InfinitePlace F, v (c j : F) ≤ Real.exp ((m + 4) * B) := by
    intro v
    rw [← mul_inv_cancel_left₀ h_loc_11103 (c j : F), map_mul, infinite_place_apply_nat_cast]
    calc (N₀ : ℝ) * v ((N₀ : F)⁻¹ * c j) ≤ Real.exp B * Real.exp ((m + 3) * B) :=
          mul_le_mul h_arg_5927 (h_lt_1271 v) (infinite_place_nonneg_1 v _) (Real.exp_pos B).le
      _ = Real.exp ((m + 4) * B) := by rw [← Real.exp_add]; ring_nf
  have hc1 := height_le_log_of_infinite_places (c j) (Real.one_le_exp (by positivity)) h_le_1258
  rw [Real.log_exp] at hc1
  have exh_100 : Real.log N₀ ≤ B := by
    rw [Real.log_le_iff_le_exp (by exact_mod_cast hN₀)]
    exact h_arg_5927
  have h3 : 0 ≤ ((m : ℝ) + 3) * B := by positivity
  have := height_mul_le_2 (N₀ : F)⁻¹ (c j : F)
  rw [height_axioms_inv] at this
  linarith [ht_nat_cast_le_log (F := F) N₀]

end

theorem integral_structure_bound_polynomial (m n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (α : Type) (f : Fin n → K)
      (P : α → Fin n → F) (B : ℝ), 0 ≤ B → integral_structure_matrices F m f B → (∀ i a, ht (P i a) ≤ B) →
      integral_structure_matrices F m (fun i => ∑ a, P i a • f a) (C * (B + 1)) := by
  have hl : 0 ≤ Real.log ((n : ℝ) ^ m) := by exact_mod_cast Real.log_natCast_nonneg (n ^ m)
  refine ⟨Real.log ((n : ℝ) ^ m) + (n : ℝ) ^ m * (m + 1), by positivity, ?_⟩
  rintro F K _ _ _ _ α f P B hB ⟨M, b, hb, hT⟩ hP
  choose T h_loc_17789 h_loc_17865 using hT
  refine ⟨M, b, hb, fun τ => ⟨fun j => ∑ σ : Fin m → Fin n, (∏ i, P (τ i) (σ i)) * T σ j, fun j => ?_, ?_⟩⟩
  · refine (hei_108 _ _).trans ?_
    have hσ : ∀ σ : Fin m → Fin n, ht ((∏ i, P (τ i) (σ i)) * T σ j) ≤ (m + 1) * B := by
      intro σ
      have := (hei_105 Finset.univ fun i => P (τ i) (σ i)).trans
        (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hP (τ i) (σ i))
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
      linarith [height_mul_le_2 (∏ i, P (τ i) (σ i)) (T σ j), h_loc_17789 σ j]
    have := Finset.sum_le_sum fun σ (_ : σ ∈ Finset.univ) => hσ σ
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_pow] at this ⊢
    have h0 : 0 ≤ (n : ℝ) ^ m * (m + 1) := by positivity
    nlinarith [mul_nonneg hl hB, mul_nonneg h0 hB]
  · have hs : ∀ σ : Fin m → Fin n,
        ∏ i, P (τ i) (σ i) • f (σ i) = (∏ i, P (τ i) (σ i)) • ∏ i, f (σ i) := by
      intro σ
      simp only [Algebra.smul_def, Finset.prod_mul_distrib, map_prod]
    simp only [Finset.prod_univ_sum, Fintype.piFinset_univ, hs, h_loc_17865, Finset.smul_sum, smul_smul,
      Finset.sum_smul]
    exact Finset.sum_comm

end w_arith.scalar_extension_condition_1
