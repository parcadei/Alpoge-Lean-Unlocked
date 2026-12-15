module

public import P.IsEtalePolynomialPresentation_M94985

@[expose] public section

namespace w_arith.AbelianHeights_1.valuation_level_condition

open Finset

section Iterate

variable {R K : Type*} [CommRing R] [CommRing K] [Algebra R K] (D : Derivation R K K)

private theorem iterate_derivation_eq_pow (m : ℕ) (z : K) :
    D^[m] z = ((D : K →ₗ[R] K) ^ m) z := by
  rw [Module.End.pow_apply, Derivation.coeFn_coe]

private theorem iterate_derivation_const_mul {w : K} (hw : D w = 0) (m : ℕ) (z : K) :
    D^[m] (w * z) = w * D^[m] z := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, Derivation.leibniz, hw, smul_zero, add_zero,
      smul_eq_mul, Function.iterate_succ_apply']

private theorem iterate_derivation_mem {A : Subalgebra R K} (hD : ∀ z ∈ A, D z ∈ A) (m : ℕ)
    {z : K} (hz : z ∈ A) : D^[m] z ∈ A := by
  induction m with
  | zero => exact hz
  | succ m ih => rw [Function.iterate_succ_apply']; exact hD _ ih

private theorem iterate_derivation_add (m : ℕ) (x y : K) :
    D^[m] (x + y) = D^[m] x + D^[m] y := by
  simp only [iterate_derivation_eq_pow, map_add]

private theorem derivation_char_pow_eq_zero (p : ℕ) [CharP K p] (x : K) : D (x ^ p) = 0 := by
  simp [Derivation.leibniz_pow]

private theorem iterate_pred_derivation {p : ℕ} [Fact p.Prime] (z : K) :
    D^[p - 1] (D z) = D^[p] z := by
  rw [← Function.iterate_succ_apply, Nat.succ_eq_add_one,
    Nat.sub_add_cancel (Fact.out : p.Prime).one_le]

end Iterate

namespace ApproximateRootTranslations

variable {g n n' : ℕ} {ι B S R K : Type} [CommRing B] [CommRing S] [CommRing R] [CommRing K]
  [Algebra B S] [Algebra R K] (𝒟 : ApproximateRootTranslations g n n' ι B S R K)

private theorem coordinate_mem_origin_chart (ω : 𝒟.filtered_piece_le_homogeneous_image) (c : Fin g) :
    (ω : Fin g → K) c ∈ 𝒟.exists_chart_for_parameter_fiber 𝒟.origin := by
  have := ω.2 c trivial 𝒟.origin
  rwa [𝒟.pole_origin, one_pow, one_mul] at this

private def restricted_derivation_linear_map (p : ℕ) (l : Fin g → K) (hl : ∀ c, l c ∈ 𝒟.exists_chart_for_parameter_fiber 𝒟.origin) (b : Fin g) :
    𝒟.filtered_piece_le_homogeneous_image →ₗ[R] 𝒟.exists_chart_for_parameter_fiber 𝒟.origin where
  toFun ω := ⟨∑ c, l c * (ω : Fin g → K) c -
      ((𝒟.field b : K →ₗ[R] K) ^ (p - 1)) ((ω : Fin g → K) b),
    sub_mem (sum_mem fun c _ => mul_mem (hl c) (𝒟.coordinate_mem_origin_chart ω c)) (by
      rw [← iterate_derivation_eq_pow]
      exact iterate_derivation_mem _ (𝒟.field_mem_fiber b _) _ (𝒟.coordinate_mem_origin_chart ω b))⟩
  map_add' ω ω' := by
    ext
    simp only [Submodule.coe_add, Pi.add_apply, map_add, mul_add, sum_add_distrib,
      Subalgebra.coe_add]
    ring
  map_smul' r ω := by
    ext
    simp only [Submodule.coe_smul, Pi.smul_apply, map_smul, RingHom.id_apply,
      Subalgebra.coe_smul, smul_sub, smul_sum, mul_smul_comm]

private theorem coe_restricted_derivation_map (p : ℕ) (l : Fin g → K) (hl : ∀ c, l c ∈ 𝒟.exists_chart_for_parameter_fiber 𝒟.origin)
    (b : Fin g) (ω : 𝒟.filtered_piece_le_homogeneous_image) : (𝒟.restricted_derivation_linear_map p l hl b ω : K) =
      ∑ c, l c * (ω : Fin g → K) c - (𝒟.field b)^[p - 1] ((ω : Fin g → K) b) := by
  rw [iterate_derivation_eq_pow]; rfl

end ApproximateRootTranslations

theorem polynomial_derivation_property : polynomial_evaluation_condition_3 := by
  intro h_arg_12386 hPow h_arg_14177 p _ g n n' ι B S R K _ _ _ _ _ _ _ 𝒟
  have hl : ∀ b, ∃ l : Fin g → K, (∀ c, l c ∈ 𝒟.exists_chart_for_parameter_fiber 𝒟.origin) ∧
      ∀ z, (𝒟.field b)^[p] z = ∑ c, l c * 𝒟.field c z := by
    intro b
    obtain ⟨E, hE⟩ := h_arg_12386 p R K (𝒟.field b)
    obtain ⟨l, hlm, h_loc_1640⟩ := h_arg_14177 g n n' ι B S R K 𝒟 E 𝒟.origin fun z hz => by
      rw [hE]; exact iterate_derivation_mem _ (𝒟.field_mem_fiber b _) _ hz
    exact ⟨l, hlm, fun z => (hE z).symm.trans (h_loc_1640 z)⟩
  choose l hlm h_loc_1640 using hl
  refine ⟨fun b => 𝒟.restricted_derivation_linear_map p (l b) (hlm b) b, fun b z => ?_, fun ε δ ϖ h a b => ?_⟩
  · ext
    rw [𝒟.coe_restricted_derivation_map]
    change ∑ c, l b c * 𝒟.field c z - (𝒟.field b)^[p - 1] (𝒟.field b z) = 0
    rw [← h_loc_1640, iterate_pred_derivation, sub_self]
  · obtain ⟨δ', -, prime_measure_eq_3⟩ := h
    obtain ⟨m, u, v, -, huv⟩ := 𝒟.dual 𝒟.origin a
    have h_loc_16134 : ∀ a', ∑ i, 𝒟.red (u i) * 𝒟.field a' (𝒟.red (v i)) =
        if a = a' then 1 else 0 := by
      intro a'
      simpa [← 𝒟.action_red, apply_ite] using congrArg 𝒟.red (huv a')
    have hϖ : ∀ c, (ϖ a : Fin g → K) c = ∑ i, 𝒟.red (u i) ^ p *
        (algebraMap R K ε * 𝒟.red (v i) ^ (p - 1) * 𝒟.field c (𝒟.red (v i)) +
          𝒟.field c (δ' (v i))) := by
      intro c
      simp_rw [prime_measure_eq_3, mul_sum, ← mul_assoc, ← mul_pow]
      rw [sum_comm]
      simp_rw [← sum_mul, ← sum_pow_char p, h_loc_16134, ite_pow, one_pow,
        zero_pow (Fact.out : p.Prime).ne_zero, ite_mul, one_mul, zero_mul, Fintype.sum_ite_eq]
    have h1 : ∑ c, l b c * (ϖ a : Fin g → K) c = ∑ i, 𝒟.red (u i) ^ p *
        (algebraMap R K ε * 𝒟.red (v i) ^ (p - 1) * (𝒟.field b)^[p] (𝒟.red (v i)) +
          (𝒟.field b)^[p] (δ' (v i))) := by
      simp only [hϖ, h_loc_1640, mul_sum, ← sum_add_distrib]
      rw [sum_comm]
      exact sum_congr rfl fun i _ => sum_congr rfl fun c _ => by ring
    have h2 : (𝒟.field b)^[p - 1] ((ϖ a : Fin g → K) b) = ∑ i, 𝒟.red (u i) ^ p *
        (algebraMap R K ε * (𝒟.red (v i) ^ (p - 1) * (𝒟.field b)^[p] (𝒟.red (v i)) -
          𝒟.field b (𝒟.red (v i)) ^ p) + (𝒟.field b)^[p] (δ' (v i))) := by
      rw [hϖ, iterate_derivation_eq_pow, map_sum]
      refine sum_congr rfl fun i _ => ?_
      have hU : 𝒟.field b (𝒟.red (u i) ^ p) = 0 := derivation_char_pow_eq_zero _ p _
      have h_loc_22639 : 𝒟.field b (𝒟.red (u i) ^ p * algebraMap R K ε) = 0 := by
        rw [Derivation.leibniz, hU, Derivation.map_algebraMap, smul_zero, smul_zero, add_zero]
      rw [← iterate_derivation_eq_pow, show ∀ x y : K, 𝒟.red (u i) ^ p *
          (algebraMap R K ε * 𝒟.red (v i) ^ (p - 1) * x + y) =
          𝒟.red (u i) ^ p * algebraMap R K ε * (𝒟.red (v i) ^ (p - 1) * x) +
            𝒟.red (u i) ^ p * y from fun x y => by ring,
        iterate_derivation_add, iterate_derivation_const_mul _ h_loc_22639,
        iterate_derivation_const_mul _ hU, hPow p R K (𝒟.field b) (𝒟.red (v i)),
        iterate_pred_derivation]
      ring
    ext
    rw [𝒟.coe_restricted_derivation_map, h1, h2, ← sum_sub_distrib, Subalgebra.coe_algebraMap]
    calc _ = algebraMap R K ε * ∑ i, (𝒟.red (u i) * 𝒟.field b (𝒟.red (v i))) ^ p := by
          rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
      _ = _ := by
          rw [← sum_pow_char p, h_loc_16134 b]
          split_ifs <;> simp [(Fact.out : p.Prime).ne_zero]

end w_arith.AbelianHeights_1.valuation_level_condition
