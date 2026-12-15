module
public import P.FrameCoeffSumSmul_M70934
public import P.ResiduePowerCoeffBound_M23825
public import P.ExistsSubmatrixLeftInverse_M13977
public import P.WeightedLatticeBasis_M44847

@[expose] public section

noncomputable section

open Polynomial IntermediateField Module NumberField IsDedekindDomain
open scoped Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {Φ : Type}

namespace LocalFrameFamily

variable {S : LocalFrameFamily F K Φ} {E : Submodule F K} {l : HeightOneSpectrum (𝓞 F)} {v : InfinitePlace F}
  {n D B k m N₀ : ℕ}
  {f : Fin m → K} {lam : Fin m → ℝ} {Λ : Submodule (𝓞 F) K} {Q : ℝ} {t : Fin m → F} [Finite Φ]

omit [NumberField F] [Finite Φ] in
private theorem one_le_weighted_basis_bound (hf : WeightedLatticeBasis E Λ (S.norm B k) Q f lam) : 1 ≤ Q := by
  obtain ⟨N₀, h0, hN, -⟩ := hf.index
  exact le_trans (Nat.one_le_cast.mpr h0) hN

omit [NumberField F] [Finite Φ] in
private theorem weighted_basis_mem_1 (hf : WeightedLatticeBasis E Λ (S.norm B k) Q f lam) (a : Fin m) : f a ∈ E := by
  rw [← hf.span_eq]
  exact Submodule.subset_span ⟨a, rfl⟩

omit [NumberField F] [Finite Φ] in
theorem norm_inv_smul_le_one (hf : WeightedLatticeBasis E Λ (S.norm B k) Q f lam) (ht : ∀ a, lam a ≤ v (t a)) (a : Fin m) :
    S.norm B k v ((t a)⁻¹ • f a) ≤ 1 := by
  rw [valuation_smul_of_correspondence, map_inv₀]
  rcases eq_or_ne (t a) 0 with h0 | h0
  · simp [h0]
  · have hpos : 0 < v (t a) := v.pos_iff.mpr h0
    rw [inv_mul_le_iff₀ hpos, mul_one]
    exact (hf.norm_le v a).trans (ht a)

theorem exists_vanishing_coefficients (hE : S.BoundedSectionFrames E k n D) (hf : WeightedLatticeBasis E Λ (S.norm B k) Q f lam)
    (exc_101 : ∀ a, t a ≠ 0) (ht : ∀ a, v (t a) ≤ 2 * lam a) {s : K} (hs : s ∈ E)
    (h : ∀ c ∈ S.dedekind_extension_identity v, ∀ γ : Fin m → ℕ, ∑ a, γ a < n → ∀ i ≤ n * D,
      v ((S.frame c).frame_monomial_coefficient k (fun a => (t a)⁻¹ • f a) γ i s) ≤ 1) :
    S.norm B k v s ≤ (n : ℝ) ^ 2 * 2 ^ n * ((n * D + 1) * (2 * (m + 1) * Q) ^ (n - 1)) := by
  classical
  set g : Fin m → K := fun a => (t a)⁻¹ • f a with h_arg_10410
  have hQ := one_le_weighted_basis_bound hf
  obtain ⟨y, hy⟩ : ∃ y : Fin m → F, ∑ a, y a • f a = s := by
    rw [← hf.span_eq, Submodule.mem_span_range_iff_exists_fun] at hs
    exact hs
  set x : Fin m → F := fun a => y a * t a with h_arg_5451
  have hsx : ∑ a, x a • g a = s := by
    rw [← hy]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [x, g, smul_smul, mul_assoc, mul_inv_cancel₀ (exc_101 a), mul_one]
  set N := S.norm B k v s with h_arg_2983
  have lie_103 : 0 ≤ N := S.place_norm_nonneg s
  have hx : ∀ a, v (x a) ≤ 2 * Q * N := by
    intro a
    have h1 := hf.coeff_le_valuation_sum v y a
    rw [hy] at h1
    calc v (x a) = v (y a) * v (t a) := map_mul _ _ _
      _ ≤ v (y a) * (2 * lam a) := mul_le_mul_of_nonneg_left (ht a) (AbsoluteValue.nonneg _ _)
      _ = 2 * (v (y a) * lam a) := by ring
      _ ≤ 2 * (Q * N) := by gcongr
      _ = 2 * Q * N := by ring
  obtain ⟨c, hc, hnorm⟩ := S.exists_frame_realizing_norm (B := B) (k := k) (v := v) s
  have hgb : ∀ a, (S.frame c).local_value_condition D ((S.frame c).triv k (g a)) := fun a =>
    hE.isBounded c _ (E.smul_mem _ (weighted_basis_mem_1 hf a))
  have qua_113 : (S.frame c).local_value_condition D ((S.frame c).triv k s) := hE.isBounded c s hs
  rw [h_arg_2983, hnorm]
  refine (S.frame c).valued_linear_size_le qua_113 (hE.degree_le c) (fun j hj i => ?_)
  rw [← hnorm, ← h_arg_2983]
  have hjn : j < n := lt_of_lt_of_le hj (hE.degree_le c)
  obtain ⟨γ, hγ, co_mul_vec_eq_map_of_real_mul_vec⟩ := (S.frame c).exists_frame_monomial_expansion (fun a => (hgb a).1) qua_113.1 x j i
  rw [hsx] at co_mul_vec_eq_map_of_real_mul_vec
  rw [pow_succ', co_mul_vec_eq_map_of_real_mul_vec]
  have complex_function_pairing : ∀ τ : Fin j → Fin m, v ((S.frame c).frame_monomial_coefficient k g (γ τ) i s) ≤ 1 := by
    intro τ
    have h_lt_128 : ∑ a, γ τ a < n := by rw [hγ τ]; exact hjn
    by_cases hi : i ≤ n * D
    · exact h c hc (γ τ) h_lt_128 i hi
    · rw [Frame.frame_monomial_coeff_eq_zero hgb qua_113 h_lt_128 (by omega)]
      simp
  have h_loc_5629 : ∀ τ : Fin j → Fin m,
      v ((∏ r, x (τ r)) * (S.frame c).frame_monomial_coefficient k g (γ τ) i s) ≤ (2 * Q * N) ^ j := by
    intro τ
    show v.1 _ ≤ _
    rw [map_mul, map_prod]
    calc (∏ r, v.1 (x (τ r))) * v.1 ((S.frame c).frame_monomial_coefficient k g (γ τ) i s)
        ≤ (∏ _r : Fin j, 2 * Q * N) * 1 := by
          refine mul_le_mul (Finset.prod_le_prod₀ (fun r _ => AbsoluteValue.nonneg _ _) fun r _ => hx _)
            (complex_function_pairing τ) (AbsoluteValue.nonneg _ _) (Finset.prod_nonneg fun _ _ => ?_)
          exact mul_nonneg (by linarith) lie_103
      _ = (2 * Q * N) ^ j := by simp
  calc v (∑ τ : Fin j → Fin m, (∏ r, x (τ r)) * (S.frame c).frame_monomial_coefficient k g (γ τ) i s)
      ≤ ∑ τ : Fin j → Fin m, v ((∏ r, x (τ r)) * (S.frame c).frame_monomial_coefficient k g (γ τ) i s) :=
        AbsoluteValue.sum_le v.1 _ _
    _ ≤ ∑ h_arg_5252 : Fin j → Fin m, (2 * Q * N) ^ j := Finset.sum_le_sum fun τ _ => h_loc_5629 τ
    _ = ((m : ℝ) * (2 * Q)) ^ j * N ^ j := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      ring
    _ ≤ (2 * (m + 1) * Q) ^ (n - 1) * N ^ j := by
      gcongr
      calc ((m : ℝ) * (2 * Q)) ^ j ≤ (2 * (m + 1) * Q) ^ j :=
            pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) (by linarith)) (by nlinarith) j
        _ ≤ (2 * (m + 1) * Q) ^ (n - 1) := by
            apply pow_le_pow_right₀ _ (by omega)
            have : (1 : ℝ) ≤ m + 1 := by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
            nlinarith

theorem exists_matrix_with_exponents (hE : S.BoundedSectionFrames E k n D) (hf : WeightedLatticeBasis E Λ (S.norm B k) Q f lam)
    (exc_101 : ∀ a, t a ≠ 0) (ht : ∀ a, v (t a) ≤ 2 * lam a) :
    ∃ (c : Fin m → Φ) (γ : Fin m → Fin m → ℕ) (i : Fin m → ℕ) (M : Matrix (Fin m) (Fin m) F),
      (∀ e, c e ∈ S.dedekind_extension_identity v ∧ ∑ a, γ e a < n ∧ i e ≤ n * D) ∧
      M * (Matrix.of fun e a => (S.frame (c e)).frame_monomial_coefficient k (fun a => (t a)⁻¹ • f a) (γ e) (i e) (f a)) = 1 ∧
      ∀ a e, v (M a e) * lam a ≤
        Q * ((n : ℝ) ^ 2 * 2 ^ n * ((n * D + 1) * (2 * (m + 1) * Q) ^ (n - 1))) := by
  classical
  set g : Fin m → K := fun a => (t a)⁻¹ • f a with h_arg_10410
  have hQ := one_le_weighted_basis_bound hf
  have hgb : ∀ c a, (S.frame c).local_value_condition D ((S.frame c).triv k (g a)) := fun c a =>
    hE.isBounded c _ (E.smul_mem _ (weighted_basis_mem_1 hf a))
  have hfg : ∀ b, f b ∈ Submodule.span F (Set.range g) := fun b => by
    have hb : f b = t b • g b := by simp only [g, smul_smul, mul_inv_cancel₀ (exc_101 b), one_smul]
    rw [hb]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, rfl⟩)
  let A : Matrix (S.dedekind_extension_identity v × Frame.arithmetic_parameter_space m n D) (Fin m) F :=
    Matrix.of fun p b => (S.frame p.1).frame_monomial_coefficient k g p.2.1.1 p.2.1.2 (f b)
  obtain ⟨c0, hc0⟩ := S.fiber_nonempty_1 v
  have hA : LinearIndependent F A.col := by
    have h0 := (S.frame c0).linear_independent_evaluation_matrix (D := D) (hE.degree_le c0) (hgb c0)
      hf.linearIndependent hfg
    exact LinearIndependent.of_comp (LinearMap.funLeft F F (Prod.mk ⟨c0, hc0⟩)) h0
  obtain ⟨I, M, hMI, h_mem_1466⟩ := exists_submatrix_left_inverse v.1 A hA
  refine ⟨fun e => (I e).1, fun e => (I e).2.1.1, fun e => (I e).2.1.2, M,
    fun e => ⟨(I e).1.2, (I e).2.2.1, (I e).2.2.2⟩, hMI, fun a e => ?_⟩
  have h_le_329 : ∑ b, M b e • f b ∈ E :=
    Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ (weighted_basis_mem_1 hf b)
  have h_loc_17562 : ∀ c ∈ S.dedekind_extension_identity v, ∀ γ : Fin m → ℕ, ∑ a, γ a < n → ∀ i ≤ n * D,
      v ((S.frame c).frame_monomial_coefficient k g γ i (∑ b, M b e • f b)) ≤ 1 := by
    intro c hc γ hγ i hi
    rw [Frame.frame_coeff_sum_smul (fun a => (hgb c a).1)
      (fun b => (hE.isBounded c _ (weighted_basis_mem_1 hf b)).1)]
    show v.1 _ ≤ 1
    convert h_mem_1466 (⟨c, hc⟩, ⟨(γ, i), hγ, hi⟩) e using 2
    rw [Matrix.mul_apply]
    exact Finset.sum_congr rfl fun b _ => mul_comm _ _
  calc v (M a e) * lam a ≤ Q * S.norm B k v (∑ b, M b e • f b) := hf.coeff_le_valuation_sum v (fun b => M b e) a
    _ ≤ _ := mul_le_mul_of_nonneg_left (exists_vanishing_coefficients hE hf exc_101 ht h_le_329 h_loc_17562) (by linarith)

end LocalFrameFamily

end w_arith.scalar_extension_condition_1
