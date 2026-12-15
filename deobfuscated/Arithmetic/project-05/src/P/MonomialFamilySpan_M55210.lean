module
public import P.LocalNumberFieldValuationCondition_M62110
public import P.ExistsAnalyticInverseAdd_M62924
public import Mathlib.FieldTheory.FinTrdeg

@[expose] public section

noncomputable section

namespace w_arith.MonotoneChainCompleteness.is_etale_at_place
open Module ProperIntegralVariety Filter

variable {k : Type} [Field k] {V : ProperIntegralVariety k}

private theorem pow_mul_prod_div_eq {n : ℕ} (σ : Fin (n + 1) → V.K) (h₀ : σ 0 ≠ 0) (j : ℕ) (β : Fin n → ℕ)
    (hβ : ∑ l, β l ≤ j) :
    σ 0 ^ j * ∏ l, (σ l.succ / σ 0) ^ β l = σ 0 ^ (j - ∑ l, β l) * ∏ l, σ l.succ ^ β l := by
  have hp : σ 0 ^ (∑ l, β l) ≠ 0 := pow_ne_zero _ h₀
  simp_rw [div_pow]
  rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum]
  conv_lhs => rw [← Nat.sub_add_cancel hβ, pow_add]
  field_simp

private theorem weighted_frame_monomial {n : ℕ} (A : V.CartierDivisor) (m : ℕ) (σ : Fin (n + 1) → V.K)
    (hσ : ∀ l, A.Wei_100 m (σ l)) (j : ℕ) (β : Fin n → ℕ) (hβ : ∑ l, β l ≤ j) :
    A.Wei_100 (j * m) (σ 0 ^ (j - ∑ l, β l) * ∏ l, σ l.succ ^ β l) := by
  intro x
  have key : σ 0 ^ (j - ∑ l, β l) * (∏ l, σ l.succ ^ β l) * A.eqn x ^ (j * m) =
      (σ 0 * A.eqn x ^ m) ^ (j - ∑ l, β l) * ∏ l, (σ l.succ * A.eqn x ^ m) ^ β l := by
    have he : A.eqn x ^ (j * m) = (A.eqn x ^ m) ^ (j - ∑ l, β l) * (A.eqn x ^ m) ^ (∑ l, β l) := by
      rw [← pow_add, Nat.sub_add_cancel hβ, ← pow_mul, mul_comm]
    simp_rw [mul_pow]
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, he]
    ring
  change _ ∈ localRing_1 x
  rw [key]
  exact (localRing_1 x).mul_mem ((localRing_1 x).pow_mem (hσ 0 x) _)
    ((localRing_1 x).prod_mem fun l _ => (localRing_1 x).pow_mem (hσ l.succ x) _)

private theorem monomial_family_span {K : Type} [Field K] [Algebra k K] {n : ℕ}
    {r : Fin n → K} (hr : AlgebraicIndependent k r) (a : ℕ) :
    LinearIndependent k fun β : Fin n → Fin (a + 1) => ∏ l, r l ^ (β l : ℕ) := by
  let d : (Fin n → Fin (a + 1)) → (Fin n →₀ ℕ) :=
    fun β => Finsupp.equivFunOnFinite.symm fun l => (β l : ℕ)
  have hd : Function.Injective d := by
    intro β γ h
    funext l
    exact Fin.ext (congrFun (Finsupp.equivFunOnFinite.symm.injective h) l)
  have hli := ((MvPolynomial.basisMonomials (Fin n) k).linearIndependent.comp d hd).map'
    (MvPolynomial.aeval r).toLinearMap (LinearMap.ker_eq_bot.mpr hr)
  convert hli using 1
  funext β
  simp only [Function.comp_apply, MvPolynomial.coe_basisMonomials, AlgHom.toLinearMap_apply,
    MvPolynomial.aeval_monomial, map_one, one_mul]
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  rfl

end w_arith.MonotoneChainCompleteness.is_etale_at_place

namespace w_arith.MonotoneChainCompleteness.is_etale_at_place
open Module ProperIntegralVariety Filter

variable {k : Type} [Field k] {V : ProperIntegralVariety k}

private theorem weighted_frame_valuation_bound (hC : exists_valuation_center_1) {q : ℕ}
    (U : Fin (q + 1) → V.X.affineOpens) (covers : ∀ x, ∃ i, x ∈ (U i).1) (A : V.CartierDivisor)
    (a : Fin (q + 1) → V.K) (ha : ∀ i, A.regular_on_affine (U i) (a i)) (e : ℕ) (f : V.K)
    (hf : A.Wei_100 e f) :
    bounded_degree_over k (fun i => (a i)⁻¹) e f := by
  intro O hO B hB hb
  obtain ⟨x, hx⟩ := hC k V O hO
  obtain ⟨i, hi⟩ := covers x
  have hu := ha i x hi
  have h_mem_1062 : a i / A.eqn x ≠ 0 := hu.1
  have ha₀ : a i ≠ 0 := left_ne_zero_of_mul (by simpa [div_eq_mul_inv] using h_mem_1062)
  have he₀ : A.eqn x ≠ 0 := CartierDivisor.cartier_eqn_ne_zero A x
  have h₁ : O.valuation (f * A.eqn x ^ e) ≤ 1 := O.valuation_le_one ⟨_, hx _ (hf x)⟩
  have h₂ : O.valuation (a i / A.eqn x) ≤ 1 := O.valuation_le_one ⟨_, hx _ hu.2.1⟩
  have hfe : f = f * A.eqn x ^ e * ((a i)⁻¹ * (a i / A.eqn x)) ^ e := by
    have hr : (a i)⁻¹ * (a i / A.eqn x) = (A.eqn x)⁻¹ := by
      rw [div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ ha₀, one_mul]
    rw [hr, inv_pow, mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero _ he₀), mul_one]
  rw [hfe, map_mul, map_pow, map_mul]
  calc O.valuation (f * A.eqn x ^ e) * (O.valuation (a i)⁻¹ * O.valuation (a i / A.eqn x)) ^ e
      ≤ 1 * (B * 1) ^ e := by gcongr; exact hb i
    _ = B ^ e := by rw [one_mul, mul_one]

private theorem finite_span_of_independent_card_bound {K : Type} [Field K] [Algebra k K] (S : Set K)
    (M : ℕ) (hM : ∀ (N : ℕ) (f : Fin N → K), LinearIndependent k f → (∀ j, f j ∈ S) → N ≤ M) :
    FiniteDimensional k (Submodule.span k S) := by
  obtain ⟨b, h_le_3715, hlo_136, hli⟩ := exists_linearIndependent k S
  have hfin : b.Finite := by
    by_contra hinf
    let emb := Set.Infinite.natEmbedding b hinf
    have := hM (M + 1) (fun j => (emb j : K)) (hli.comp _ (emb.injective.comp Fin.val_injective))
      (fun j => h_le_3715 (emb j).2)
    omega
  rw [← hlo_136]
  exact FiniteDimensional.span_of_finite k hfin

end w_arith.MonotoneChainCompleteness.is_etale_at_place

namespace w_arith.MonotoneChainCompleteness
open Module ProperIntegralVariety Filter is_etale_at_place

public theorem etale_at_place : is_etale_at_place := by
  intro h_loc_24474 h_loc_19222 _ h_loc_11925 k _ _ V A m σ h_loc_15676
  obtain ⟨hm, h₀, hσ, hind⟩ := h_loc_15676
  obtain ⟨q, s, 𝒜, -, heq⟩ := h_loc_19222 k V Unit (fun _ => A)
  choose a ha using heq ()
  have hfg : (⊤ : IntermediateField k V.K).FG := by
    refine IntermediateField.fg_def.mpr ⟨Set.range (𝒜.t 0), Set.finite_range _, ?_⟩
    rw [eq_top_iff]
    intro y _
    have hy : y ∈ IntermediateField.adjoin ℚ (Set.range (𝒜.t 0)) := by
      have hgen := 𝒜.local_ratio_and_ne_zero
      simp only [w_arith.V.EffectiveForm_1.gen] at hgen
      rw [hgen]
      trivial
    have hle : IntermediateField.adjoin ℚ (Set.range (𝒜.t 0)) ≤
        (IntermediateField.adjoin k (Set.range (𝒜.t 0))).restrictScalars ℚ :=
      IntermediateField.adjoin_le_iff.mpr fun z hz => IntermediateField.subset_adjoin k _ hz
    exact hle hy
  have : Algebra.EssFiniteType k V.K := IntermediateField.fg_top_iff.mp hfg
  obtain ⟨T, hT⟩ := exists_finset_isTranscendenceBasis k V.K
  obtain ⟨C, hC⟩ := h_loc_24474 k V.K (Fin (q + 1)) T.card (Subtype.val ∘ T.equivFin.symm)
    (fun i => (a i)⁻¹) (hT.comp_equiv T.equivFin.symm) hfg
  have hfd : ∀ e, FiniteDimensional k (Submodule.span k {f | A.Wei_100 e f}) := fun e =>
    finite_span_of_independent_card_bound _ (C * (e + 1) ^ T.card) fun N f hf hS =>
      hC e N f hf fun j =>
        weighted_frame_valuation_bound h_loc_11925 𝒜.U 𝒜.covers A a ha e (f j) (hS j)
  have hei_109 : ∀ b : ℕ, (b + 1) ^ V.dim ≤
      finrank k (Submodule.span k {f | A.Wei_100 ((V.dim + 1) * b * m) f}) := by
    intro b
    let g : (Fin V.dim → Fin (b + 1)) → V.K :=
      fun β => σ 0 ^ ((V.dim + 1) * b) * ∏ l, (σ l.succ / σ 0) ^ (β l : ℕ)
    have hli : LinearIndependent k g := (monomial_family_span hind b).map'
      (LinearMap.mulLeft k (σ 0 ^ ((V.dim + 1) * b)))
      (LinearMap.ker_eq_bot.mpr (mul_right_injective₀ (pow_ne_zero _ h₀)))
    have hsub : Set.range g ⊆ {f | A.Wei_100 ((V.dim + 1) * b * m) f} := by
      rintro _ ⟨β, rfl⟩
      have hβ : ∑ l, (β l : ℕ) ≤ (V.dim + 1) * b := by
        calc ∑ l, (β l : ℕ) ≤ ∑ _l : Fin V.dim, b :=
              Finset.sum_le_sum fun l _ => Nat.lt_succ_iff.mp (β l).2
          _ = V.dim * b := by simp
          _ ≤ (V.dim + 1) * b := Nat.mul_le_mul_right _ (Nat.le_succ V.dim)
      change A.Wei_100 _ (g β)
      simp only [g]
      rw [pow_mul_prod_div_eq σ h₀ _ (fun l => (β l : ℕ)) hβ]
      exact weighted_frame_monomial A m σ hσ _ _ hβ
    have := hfd ((V.dim + 1) * b * m)
    have hmono := Submodule.finrank_mono (R := k) (Submodule.span_mono hsub)
    rw [finrank_span_eq_card hli, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at hmono
    exact hmono
  have hX : (0 : ℝ) < ((V.dim + 1) * m : ℕ) :=
    Nat.cast_pos.mpr (Nat.mul_pos (Nat.succ_pos V.dim) hm)
  refine ⟨1 / (((V.dim + 1) * m : ℕ) : ℝ) ^ V.dim, by positivity, ?_⟩
  refine Filter.frequently_atTop.mpr fun N => ⟨(V.dim + 1) * N * m, ?_, ?_⟩
  · have : 1 ≤ (V.dim + 1) * m := Nat.mul_pos (Nat.succ_pos V.dim) hm
    nlinarith
  · have hcast : (((V.dim + 1) * N * m : ℕ) : ℝ) = ((V.dim + 1) * m : ℕ) * N := by
      push_cast; ring
    calc 1 / (((V.dim + 1) * m : ℕ) : ℝ) ^ V.dim * (((V.dim + 1) * N * m : ℕ) : ℝ) ^ V.dim
        = (N : ℝ) ^ V.dim := by
          rw [hcast, mul_pow, one_div, inv_mul_cancel_left₀ (pow_ne_zero _ hX.ne')]
      _ ≤ ((N + 1 : ℕ) : ℝ) ^ V.dim := by gcongr; linarith
      _ = (((N + 1) ^ V.dim : ℕ) : ℝ) := by push_cast; ring
      _ ≤ _ := by exact_mod_cast hei_109 N

end w_arith.MonotoneChainCompleteness
