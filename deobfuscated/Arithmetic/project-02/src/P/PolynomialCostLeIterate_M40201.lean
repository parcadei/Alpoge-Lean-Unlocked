import P.ExistsChartForParameterFiber_M53953
import P.EffectiveFormBoundMono_M13607

noncomputable section

namespace w_arith.ExtensionMatrices

open AbcStatement_1 NumberField Height MvPolynomial Module Matrix w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.EffectiveForm_1.Field w_arith.V.weighted_order_bound
open w_arith.V.weighted_order_bound.Moc_101 w_arith.V.EffectiveHeightBounds
open Fintype (card)

namespace subfield_condition_1

theorem prime_weight_bound_mono {Φ τ : Type} {E : Finset Nat.Primes} {Λ Λ' : ℝ} {f : Φ → ℚ} {m : Φ → τ → ℚ}
    (h : rational_prime_weight_bound E Λ f m) (hΛ : Λ ≤ Λ') : rational_prime_weight_bound E Λ' f m :=
  ⟨fun φ a => (h.1 φ a).trans (Real.exp_le_exp.2 hΛ), h.2⟩

theorem prime_weight_bound_reindex {Φ τ τ' : Type} {E : Finset Nat.Primes} {Λ : ℝ} {f : Φ → ℚ} {m : Φ → τ → ℚ}
    (h : rational_prime_weight_bound E Λ f m) (σ : τ' → τ) : rational_prime_weight_bound E Λ f fun φ => m φ ∘ σ := by
  refine ⟨fun φ a => h.1 φ (σ a), fun q => ?_⟩
  obtain ⟨ρ, h0, h1, h2⟩ := h.2 q
  exact ⟨ρ ∘ σ, fun hq => by rw [h0 hq]; rfl, fun a => h1 (σ a), fun φ a => h2 φ (σ a)⟩

theorem paired_integrals_nonneg (E : Finset Nat.Primes) : 0 ≤ paired_integrals_eq_diagonal E :=
  Finset.sum_nonneg fun q _ => Real.log_nonneg (by exact_mod_cast q.prop.one_lt.le)

theorem div_add_le_div_of_quadratic_bound {g s : ℕ} {J : ℝ} (hs : s ≤ g) (blo_104 : 2 * ((g : ℝ) + 1) * (g + 1) ≤ J) :
    J / (((4 * g + 2 : ℕ) : ℝ) + 1) + s ≤ J / (g + 1) := by
  have hs' : (s : ℝ) ≤ g := by exact_mod_cast hs
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have h1 : (0 : ℝ) < ((4 * g + 2 : ℕ) : ℝ) + 1 := by positivity
  have h2 : (0 : ℝ) < g + 1 := by positivity
  rw [div_add' _ _ _ h1.ne', div_le_div_iff₀ h1 h2]
  push_cast
  have h3 : (s : ℝ) * (4 * g + 3) * (g + 1) ≤ g * (4 * g + 3) * (g + 1) := by
    have : (0 : ℝ) ≤ (4 * g + 3) * (g + 1) := by positivity
    nlinarith
  have h4 : (g : ℝ) * (4 * g + 3) * (g + 1) ≤ 2 * (g + 1) * (g + 1) * (3 * g + 2) := by
    have e : 2 * ((g : ℝ) + 1) * (g + 1) * (3 * g + 2) - g * (4 * g + 3) * (g + 1) =
        (g + 1) * (2 * g ^ 2 + 7 * g + 4) := by ring
    have : (0 : ℝ) ≤ (g + 1) * (2 * g ^ 2 + 7 * g + 4) := by positivity
    linarith
  have h5 : 2 * ((g : ℝ) + 1) * (g + 1) * (3 * g + 2) ≤ J * (3 * g + 2) :=
    mul_le_mul_of_nonneg_right blo_104 (by positivity)
  nlinarith

theorem polynomial_cost_le_iterate {G : ℕ → ℕ} (hG : Num_100 G) (g : ℕ) : 4 * g + 2 ≤ G^[1] g := by
  have h2 : (g + 2) ^ 2 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h3 := hG.2 g
  simp only [Function.iterate_one]
  nlinarith

theorem quadratic_le_of_wronskian_bounds {G G' : ℕ → ℕ} (hL : Lift G G') {X : AnalyticLocalSection} {g : ℕ} {J : ℝ} (hd : X.Wro_100 G' g J) :
    2 * ((g : ℝ) + 1) * (g + 1) ≤ J := by
  have hG := hL.1
  obtain ⟨g', hg', h_loc_11949, -⟩ := hd.2.2
  have hk := polynomial_cost_le_iterate hG g
  have h1 : 2 * (g + 1) * (g + 1) ≤ G^[1 + 1] g := hG.mat_101 (by omega) (by omega)
  have h2 : G^[1 + 1] g ≤ G' g' := (hG.iterate_le_size_add_mul (by norm_num : 1 + 1 ≤ 99) hg').trans (hL.2 g')
  have h3 : (((2 * (g + 1) * (g + 1) : ℕ)) : ℝ) ≤ J := le_trans (by exact_mod_cast h1.trans h2) h_loc_11949.1
  push_cast at h3
  linarith

theorem reindex_block_mul_vec {m s : ℕ} (t : Fin m → ℚ) (c : Fin m → Fin s → ℚ) (e : Matrix (Fin s) (Fin s) ℚ)
    (r : Fin (m + s) → ℚ) :
    reindex finSumFinEquiv finSumFinEquiv (fromBlocks (diagonal t) (Matrix.of c * e) 0 e) *ᵥ r =
      Sum.elim (fun k => t k * r (Fin.castAdd s k) + ∑ a, c k a * (e *ᵥ fun b => r (Fin.natAdd m b)) a)
        (e *ᵥ fun b => r (Fin.natAdd m b)) ∘ finSumFinEquiv.symm := by
  rw [reindex_apply, submatrix_mulVec_equiv, Equiv.symm_symm, fromBlocks_mulVec]
  congr 1
  have hl : r ∘ finSumFinEquiv ∘ Sum.inl = fun k => r (Fin.castAdd s k) := by
    funext k; simp
  have hr : r ∘ finSumFinEquiv ∘ Sum.inr = fun b => r (Fin.natAdd m b) := by
    funext b; simp
  rw [Function.comp_assoc, Function.comp_assoc, hl, hr]
  congr 1
  · funext k
    simp [← mulVec_mulVec, mulVec, dotProduct, diagonal_apply, ite_mul]
  · simp

theorem det_reindex_block_ne_zero {m s : ℕ} {t : Fin m → ℚ} (ht : ∀ k, t k ≠ 0) (c : Fin m → Fin s → ℚ)
    {e : Matrix (Fin s) (Fin s) ℚ} (he : e.det ≠ 0) :
    (reindex finSumFinEquiv finSumFinEquiv (fromBlocks (diagonal t) (Matrix.of c * e) 0 e)).det ≠ 0 := by
  rw [det_reindex_self, det_fromBlocks_zero₂₁, det_diagonal]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun k _ => ht k) he

theorem dot_product_inv_mul_cancel {s : ℕ} {e : Matrix (Fin s) (Fin s) ℚ} (he : e.det ≠ 0) (c : Fin s → ℚ) (r : Fin s → ℚ) :
    ∑ a, (c ᵥ* e⁻¹) a * (e *ᵥ r) a = ∑ a, c a * r a := by
  have hu : IsUnit e.det := isUnit_iff_ne_zero.2 he
  change dotProduct (c ᵥ* e⁻¹) (e *ᵥ r) = dotProduct c r
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul e hu, Matrix.vecMul_one]

end subfield_condition_1

open subfield_condition_1 in
theorem number_field_extension_property_5 : arithmetic_subfield_condition := by
  intro mono level approx G G' hL values lifts free X A E Φ g J hd hf eva_108
  have hG := hL.1
  have hg₁ : g ≤ 4 * g + 2 := by omega
  have hk := polynomial_cost_le_iterate hG g
  have hlift : ∀ n ≤ 99, ∀ b, G^[n] b ≤ G' b := fun n hn b => (hG.iterate_le_size_add_mul hn le_rfl).trans (hL.2 b)
  have hr : X.ArithmeticScaleConditions (4 * g + 2) (G (4 * g + 2)) J :=
    w_arith.Variants_1.residue_model_polynomial_vector_condition.AlgebraicComputation.AnalyticLocalSection.iterated_growth_comparison X mono values hG hg₁ hk
      (fun b _ => hlift _ (by norm_num) b) hd
  have hd₁ : X.Wro_100 G (4 * g + 2) J := mono G G' X g _ 1 J hG hg₁ hk (fun b _ => hlift _ (by norm_num) b) hd
  obtain ⟨Φ', h_analytic_55, hsub⟩ := level X g Φ hd.1 hf
  have hmem : ∀ f ∈ Φ, f ∈ Φ' := fun f h_mem_2454 => hsub f h_mem_2454 (eva_108 f h_mem_2454)
  choose t ht hc using lifts X A Φ' _ J hr h_analytic_55
  obtain ⟨e, he, hp⟩ := free X E Φ _ J hd₁ (w_arith.Variants_1.residue_model_polynomial_vector_condition.AlgebraicComputation.finset_bound_mono hf hg₁) eva_108
  have h_le_3902 := paired_integrals_nonneg E
  have happ : ∀ (k : Fin X.m) (w : Option Nat.Primes), ∃ c : Fin X.s → ℚ, ∀ φ : Φ,
      rational_place_norm w (t k * X.row A.aev_100 φ (Fin.castAdd X.s k) + ∑ a, c a * (e *ᵥ X.row X.D φ) a) ≤
        bound (paired_integrals_eq_diagonal E + J / (((4 * g + 2 : ℕ) : ℝ) + 1)) w := by
    intro k w
    obtain ⟨c', hc'⟩ := hc k w
    refine ⟨c' ᵥ* e⁻¹, fun φ => ?_⟩
    rw [dot_product_inv_mul_cancel he]
    exact (hc' φ (hmem φ φ.2)).trans
      (w_arith.Variants_1.residue_model_polynomial_vector_condition.AlgebraicComputation.AnalyticLocalSection.discriminant_error_absorption (le_add_of_nonneg_left h_le_3902) w)
  obtain ⟨c, hcp⟩ := approx Φ (Fin X.m) (Fin X.s) E _ (fun f : Φ => X.z.val f)
    (fun f => e *ᵥ X.row X.D f) (fun f k => t k * X.row A.aev_100 f (Fin.castAdd X.s k)) hp happ
  have wed_100 : ∀ f : Φ, (fun b => X.row A.aev_100 f (Fin.natAdd X.m b)) = X.row X.D f := by
    intro f; funext b; simp [AnalyticLocalSection.row, A.vertical]
  refine ⟨_, det_reindex_block_ne_zero ht c he, ?_⟩
  have key : (fun f : Φ => reindex finSumFinEquiv finSumFinEquiv
      (fromBlocks (diagonal t) (Matrix.of c * e) 0 e) *ᵥ X.row A.aev_100 f) =
      fun f : Φ => (Sum.elim (fun k => t k * X.row A.aev_100 f (Fin.castAdd X.s k) +
        ∑ a, c k a * (e *ᵥ X.row X.D f) a) (e *ᵥ X.row X.D f)) ∘ finSumFinEquiv.symm := by
    funext f
    rw [reindex_block_mul_vec, wed_100]
  have hs : X.s ≤ g := by have := hd.1.card_le; omega
  rw [key]
  refine prime_weight_bound_mono (prime_weight_bound_reindex hcp finSumFinEquiv.symm) ?_
  have := div_add_le_div_of_quadratic_bound hs (quadratic_le_of_wronskian_bounds hL hd)
  simp only [Fintype.card_fin]
  linarith

end w_arith.ExtensionMatrices
