module
public import P.DistBoxAddFourLe_M52324
public import P.PrimeWeightScaleBound_M99648
public import P.NonnegativeFamilyBoundZero_M90666
public import P.EvalWeightedHomogeneousScale_M70872
public import P.EventuallyPlaneIntegralEstimate_M47195
public import P.UniformizationOfEncodingBounds_M64431

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {σ : Type} [Fintype σ] [DecidableEq σ]

private theorem uniform_equiv {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {E : characteristic_locus → Γ} (hE : siegel_uniformization_1 E) (e : Γ ≃ Δ) :
    siegel_uniformization_1 fun o => e (E o) := by
  obtain ⟨⟨I, hI⟩, hp⟩ := hE
  refine ⟨⟨I, fun x y hxy => by simp only [hI hxy]⟩, fun c => ?_⟩
  have h1 : (fun o => e (E o) = c) = fun o => E o = e.symm c := by
    funext o; exact propext (e.eq_symm_apply).symm
  rw [h1, hp, Fintype.card_congr e]

private theorem family_bound_min {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : nonnegative_function_family_bound n a) (θ : ℝ≥0) :
    nonnegative_function_family_bound n fun i μ => min (a i μ) θ := by
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := ha
  refine ⟨fun m => (hm m).min measurable_const, ⟨B, fun m μ => (min_le_left _ _).trans (hB m μ)⟩,
    fun m μ => min_le_min_right _ (hd m μ), fun m hm' => ?_⟩
  funext μ; simp [hz m hm']

private theorem nonnegative_family_bound_sub {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : nonnegative_function_family_bound n a) (θ : ℝ≥0) :
    nonnegative_function_family_bound n fun i μ => a i μ - θ := by
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := ha
  refine ⟨fun m => (hm m).sub measurable_const, ⟨B, fun m μ => tsub_le_self.trans (hB m μ)⟩,
    fun m μ => tsub_le_tsub_right (hd m μ) _, fun m hm' => ?_⟩
  funext μ; simp [hz m hm']

omit [DecidableEq σ] in
private theorem prime_family_sum_estimate {ω : indexed_polynomial_family_parameter_condition} {S : ℝ} {n : ℕ} {σ' : Type} [Fintype σ']
    {x : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {y : Nat.Primes → σ' → ℕ → ℝ → ℝ≥0} (hx : prime_family_estimate ω S n x)
    (hy : prime_family_estimate ω S n y) (hc : (Fintype.card σ : ℝ) + Fintype.card σ' ≤ S) :
    prime_family_estimate ω S n fun P => Sum.elim (x P) (y P) := by
  refine ⟨fun P hP => ⟨fun β => ?_, fun β m μ => ?_⟩, ?_, hx.2.2⟩
  · cases β with
    | inl α => exact (hx.1 P hP).1 α
    | inr α => exact (hy.1 P hP).1 α
  · cases β with
    | inl α => exact (hx.1 P hP).2 α m μ
    | inr α => exact (hy.1 P hP).2 α m μ
  · rw [Fintype.card_sum]; push_cast; exact hc

omit [DecidableEq σ] in
private theorem prime_family_min {ω : indexed_polynomial_family_parameter_condition} {S : ℝ} {n : ℕ} {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    (ha : prime_family_estimate ω S n a) (θ : ℝ≥0) : prime_family_estimate ω S n fun P α i μ => min (a P α i μ) θ :=
  ⟨fun P hP => ⟨fun α => family_bound_min ((ha.1 P hP).1 α) θ,
    fun α m μ => (NNReal.coe_le_coe.mpr (min_le_left _ _)).trans ((ha.1 P hP).2 α m μ)⟩, ha.2.1, ha.2.2⟩

omit [DecidableEq σ] in
private theorem prime_family_sub {ω : indexed_polynomial_family_parameter_condition} {S : ℝ} {n : ℕ} {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    (ha : prime_family_estimate ω S n a) (θ : ℝ≥0) : prime_family_estimate ω S n fun P α i μ => a P α i μ - θ :=
  ⟨fun P hP => ⟨fun α => nonnegative_family_bound_sub ((ha.1 P hP).1 α) θ,
    fun α m μ => (NNReal.coe_le_coe.mpr tsub_le_self).trans ((ha.1 P hP).2 α m μ)⟩, ha.2.1, ha.2.2⟩

omit [Fintype σ] [DecidableEq σ] in
private theorem encoding_bounds_sum_elim {ω : indexed_polynomial_family_parameter_condition} {S : ℝ} {n : ℕ} {σ' : Type} {q : σ → ℕ} {q' : σ' → ℕ}
    (hq : EncodingSizeBounds ω S n q) (hq' : EncodingSizeBounds ω S n q') : EncodingSizeBounds ω S n (Sum.elim q q') := fun β => by
  cases β with
  | inl α => exact hq α
  | inr α => exact hq' α

private theorem prime_family_estimate_sum_elim {w : FlatUltrafilterModel} {ω : indexed_polynomial_family_parameter_condition} {S : ℝ} {n : ℕ} {σ' : Type} [Fintype σ'] [DecidableEq σ']
    {x : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {y : Nat.Primes → σ' → ℕ → ℝ → ℝ≥0}
    (hst : prime_family_estimate ω S n fun P => Sum.elim (x P) (y P)) {q : σ → ℕ} {q' : σ' → ℕ} [∀ α, NeZero (q α)]
    [∀ α, NeZero (q' α)] {B e : ℝ} (h : w.BaseChangeCompatibility ω S n (fun P => Sum.elim (x P) (y P)) (Sum.elim q q') B e) :
    w.BaseChangeCompatibility ω S n (fun P => Sum.elim (y P) (x P)) (Sum.elim q' q) B e := by
  intro X hX
  let ope_100 : ((β : σ' ⊕ σ) → ZMod (Sum.elim q' q β)) ≃ ((β : σ ⊕ σ') → ZMod (Sum.elim q q' β)) :=
    { toFun := fun c β => match β with
        | .inl α => c (.inr α)
        | .inr α => c (.inl α)
      invFun := fun c β => match β with
        | .inl α => c (.inr α)
        | .inr α => c (.inl α)
      left_inv := fun c => by funext β; cases β <;> rfl
      right_inv := fun c => by funext β; cases β <;> rfl }
  let Y : (β : σ ⊕ σ') → characteristic_locus → ZMod (Sum.elim q q' β) := fun β o => ope_100 (fun γ => X γ o) β
  have hY : siegel_uniformization_1 fun o β => Y β o := uniform_equiv hX ope_100
  have h1 := (h Y hY).exists_integral_reindexing hst (Equiv.sumComm σ σ')
  have e1 : (fun P => Sum.elim (y P) (x P)) = fun P => Sum.elim (x P) (y P) ∘ (Equiv.sumComm σ σ').symm := by
    funext P β; cases β <;> rfl
  have e2 : (fun β => exists_uniform_adjoint_residual_bound (X β)) = (fun β => exists_uniform_adjoint_residual_bound (Y β)) ∘ (Equiv.sumComm σ σ').symm := by
    funext β; cases β <;> rfl
  rw [e1, e2]; exact h1

private theorem prime_family_estimate_add_transfer {w : FlatUltrafilterModel} {ω : indexed_polynomial_family_parameter_condition} {S G : ℝ} (hreg : UltrafilterScale ω S G) {n : ℕ}
    {a b : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} (ha : prime_family_estimate ω S n a) (hb : prime_family_estimate ω S n b) (hab : prime_family_estimate ω S n (a + b))
    {q : σ → ℕ} [∀ α, NeZero (q α)] (hq : EncodingSizeBounds ω S n q) {B B' e e' : ℝ} (hB : B ≤ G) (hB' : B' ≤ G) (he : e ≤ 1)
    (lie_bracket_eq_zero_of_ne : e' ≤ 1) (h : w.BaseChangeCompatibility ω S n a q B e) (h' : w.BaseChangeCompatibility ω S n b q B' e') :
    w.BaseChangeCompatibility ω S n (a + b) q (B + B' + S ^ 30) (e + e' + 1 / S) := by
  have hS : (1 : ℝ) ≤ S := by linarith [hreg.1]
  intro X hX
  exact FlatUltrafilterModel.prime_weight_estimate_1.add hreg (uniformization_of_encoding_bounds hS ha hq hX) (uniformization_of_encoding_bounds hS hb hq hX) (uniformization_of_encoding_bounds hS hab hq hX) hB hB'
    he lie_bracket_eq_zero_of_ne (h X hX) (h' X hX)

private theorem ultrafilter_scale_bounds {ω : indexed_polynomial_family_parameter_condition} {S G : ℝ} (hreg : UltrafilterScale ω S G) :
    1 ≤ S ∧ S ^ 30 ≤ G ∧ 1 / S ≤ 1 ∧ 0 ≤ G := by
  have hS : (1 : ℝ) ≤ S := by linarith [hreg.1]
  have h_le_6153 : S ^ 30 ≤ S ^ 50 := pow_le_pow_right₀ hS (by norm_num)
  have hG := hreg.2.1
  refine ⟨hS, h_le_6153.trans hG, by rw [div_le_one (by linarith)]; exact hS, ?_⟩
  have : (0 : ℝ) ≤ S ^ 50 := by positivity
  linarith

theorem FlatUltrafilterModel.BaseChangeCompatibility.bounded_multiplier_of_cell_bounds {w : FlatUltrafilterModel} {ω : indexed_polynomial_family_parameter_condition} {S G : ℝ} (hreg : UltrafilterScale ω S G) {n : ℕ} {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} (ha : prime_family_estimate ω S n a)
    (hσ : 2 * (Fintype.card σ : ℝ) ≤ S) {q : σ → ℕ} [∀ α, NeZero (q α)] (hq : EncodingSizeBounds ω S n q)
    (h_le_6437 : ∀ α, ∀ P ∈ ω.S, 8 * (P : ℝ) ^ n * S ^ 40 ≤ q α) {θ : ℝ≥0} (hθ : (θ : ℝ) ≤ S) {B e : ℝ} (hB : B ≤ G)
    (he : e ≤ 1) (h : w.BaseChangeCompatibility ω S n a q B e) :
    w.BaseChangeCompatibility ω S n (fun P α i μ => min (a P α i μ) θ) q (B + 2 * S ^ 30) (e + 2 / S) := by
  obtain ⟨hS1, h_le_6153, hS', hne_106⟩ := ultrafilter_scale_bounds hreg
  have hS0 : (0 : ℝ) < S := by linarith
  obtain ⟨P₀, hP₀⟩ : ω.S.Nonempty := by
    by_contra eva_108
    rw [Finset.not_nonempty_iff_eq_empty] at eva_108
    have := ω.sum_fiber_eq_sum_sigma
    simp [eva_108] at this
  have h_loc_6700 : (0 : ℝ) < S ^ 20 := by positivity
  let q' : σ → ℕ := fun α => ⌊(q α : ℝ) / S ^ 20⌋₊
  have h_mem_139 : ∀ α, ∀ P ∈ ω.S, 4 * (P : ℝ) ^ n * S ^ 20 ≤ q' α := by
    intro α P hP
    have h_loc_9582 := h_le_6437 α P hP
    have hP1 : (1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast P.prop.one_lt.le
    have h_mem_1963 : (1 : ℝ) ≤ (P : ℝ) ^ n := one_le_pow₀ hP1
    have h_loc_11139 : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ hS1
    have hlt := Nat.lt_floor_add_one ((q α : ℝ) / S ^ 20)
    have hlo_139 : S ^ 40 = S ^ 20 * S ^ 20 := by ring
    have height_ratio_le : 8 * (P : ℝ) ^ n * S ^ 20 ≤ (q α : ℝ) / S ^ 20 := by
      rw [le_div_iff₀ h_loc_6700]; nlinarith
    have h1 : 1 ≤ (P : ℝ) ^ n * S ^ 20 := by nlinarith
    have : (q' α : ℝ) = (⌊(q α : ℝ) / S ^ 20⌋₊ : ℝ) := rfl
    linarith
  have h_loc_12463 : ∀ α, (0 : ℝ) < q' α := fun α => by
    have h := h_mem_139 α P₀ hP₀
    have : (0 : ℝ) < (P₀ : ℝ) := by exact_mod_cast P₀.prop.pos
    have : 0 < 4 * (P₀ : ℝ) ^ n * S ^ 20 := by positivity
    linarith
  have : ∀ α, NeZero (q' α) := fun α => ⟨fun h0 => by have := h_loc_12463 α; rw [h0, Nat.cast_zero] at this; linarith⟩
  have hlo_172 : ∀ α, (q' α : ℝ) * S ^ 20 ≤ q α := fun α => by
    have := Nat.floor_le (a := (q α : ℝ) / S ^ 20) (by positivity)
    exact (le_div_iff₀ h_loc_6700).mp this
  have hq' : EncodingSizeBounds ω S n q' := fun α => by
    refine ⟨?_, h_mem_139 α⟩
    have hle : (q' α : ℝ) ≤ q α := by
      have := hlo_172 α
      have : (q' α : ℝ) ≤ (q' α : ℝ) * S ^ 20 := le_mul_of_one_le_right (h_loc_12463 α).le (one_le_pow₀ hS1)
      linarith
    exact (Real.log_le_log (h_loc_12463 α) hle).trans (hq α).1
  have commuting_matrix_polynomial_relation := FlatUltrafilterModel.BaseChangeCompatibility.split hreg ha hσ hq hq' hlo_172 hθ (by linarith) (by linarith) h
  have hst := prime_family_sum_estimate (prime_family_min ha θ) (prime_family_sub ha θ) (by linarith)
  have hd := FlatUltrafilterModel.BaseChangeCompatibility.drop hreg (a := fun P α i μ => min (a P α i μ) θ) (a' := fun P α i μ => a P α i μ - θ) hst
    (encoding_bounds_sum_elim hq hq') (by linarith) (by linarith) commuting_matrix_polynomial_relation
  have e1 : B + 2 * S ^ 30 = B + S ^ 30 + S ^ 30 := by ring
  have e2 : e + 2 / S = e + 1 / S + 1 / S := by ring
  rw [e1, e2]; exact hd

theorem FlatUltrafilterModel.BaseChangeCompatibility.mat_100 {w : FlatUltrafilterModel} {ω : indexed_polynomial_family_parameter_condition} {S G : ℝ} (hreg : UltrafilterScale ω S G) {n : ℕ} {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} (ha : prime_family_estimate ω S n a)
    (hσ : 2 * (Fintype.card σ : ℝ) ≤ S) {q q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]
    (hq : EncodingSizeBounds ω S n q) (hq' : EncodingSizeBounds ω S n q') (hlo_172 : ∀ α, (q' α : ℝ) * S ^ 20 ≤ q α) {θ : ℝ≥0} (hθ : (θ : ℝ) ≤ S)
    {B e : ℝ} (hB : B ≤ G) (he : e ≤ 1) (h : w.BaseChangeCompatibility ω S n a q B e) :
    w.BaseChangeCompatibility ω S n (fun P α i μ => a P α i μ - θ) q' (B + 2 * S ^ 30) (e + 2 / S) := by
  obtain ⟨hS1, h_le_6153, hS', hne_106⟩ := ultrafilter_scale_bounds hreg
  have commuting_matrix_polynomial_relation := FlatUltrafilterModel.BaseChangeCompatibility.split hreg ha hσ hq hq' hlo_172 hθ (by linarith) (by linarith) h
  have hlo_119 := prime_family_estimate_sum_elim (prime_family_sum_estimate (prime_family_min ha θ) (prime_family_sub ha θ) (by linarith)) commuting_matrix_polynomial_relation
  have hst := prime_family_sum_estimate (prime_family_sub ha θ) (prime_family_min ha θ) (by linarith)
  have hd := FlatUltrafilterModel.BaseChangeCompatibility.drop hreg (a := fun P α i μ => a P α i μ - θ) (a' := fun P α i μ => min (a P α i μ) θ) hst
    (encoding_bounds_sum_elim hq' hq) (by linarith) (by linarith) hlo_119
  have e1 : B + 2 * S ^ 30 = B + S ^ 30 + S ^ 30 := by ring
  have e2 : e + 2 / S = e + 1 / S + 1 / S := by ring
  rw [e1, e2]; exact hd

theorem FlatUltrafilterModel.BaseChangeCompatibility.exi_100 {w : FlatUltrafilterModel} {ω : indexed_polynomial_family_parameter_condition} {S G : ℝ} (hreg : UltrafilterScale ω S G) {n : ℕ} {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} (ha : prime_family_estimate ω S n a)
    (hσ : 2 * (Fintype.card σ : ℝ) ≤ S) {q q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]
    (hq : EncodingSizeBounds ω S n q) (hq' : EncodingSizeBounds ω S n q') (hlo_172 : ∀ α, (q' α : ℝ) * S ^ 20 ≤ q α) {B e : ℝ} (hB : B ≤ G)
    (he : e ≤ 1) (h : w.BaseChangeCompatibility ω S n a q B e) : w.BaseChangeCompatibility ω S n a q' (B + 2 * S ^ 30) (e + 2 / S) := by
  have hc := FlatUltrafilterModel.BaseChangeCompatibility.mat_100 hreg ha hσ hq hq' hlo_172 (θ := 0) (by rw [NNReal.coe_zero]; linarith [hreg.1]) hB he h
  simpa only [tsub_zero] using hc

theorem FlatUltrafilterModel.BaseChangeCompatibility.polynomial_matrix_induction_step {w : FlatUltrafilterModel} {ω : indexed_polynomial_family_parameter_condition} {S G : ℝ} (hreg : UltrafilterScale ω S G) {n : ℕ} {a b : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} (ha : prime_family_estimate ω S n a)
    (hb : prime_family_estimate ω S n b) (hab : prime_family_estimate ω S n (a + b)) (hσ : 2 * (Fintype.card σ : ℝ) ≤ S) {q : σ → ℕ}
    [∀ α, NeZero (q α)] (hq : EncodingSizeBounds ω S n q) (h_le_6437 : ∀ α, ∀ P ∈ ω.S, 8 * (P : ℝ) ^ n * S ^ 40 ≤ q α)
    {B B' e e' : ℝ} (hB : B ≤ G) (hB' : B' ≤ G) (h_loc_20404 : B + B' + S ^ 30 ≤ G) (he : e ≤ 1) (lie_bracket_eq_zero_of_ne : e' ≤ 1)
    (hee : e + e' + 1 / S ≤ 1) (h : w.BaseChangeCompatibility ω S n a q B e) (h' : w.BaseChangeCompatibility ω S n b q B' e') :
    w.BaseChangeCompatibility ω S n (fun P α i μ => min (a P α i μ + b P α i μ) 1) q (B + B' + 3 * S ^ 30) (e + e' + 3 / S) := by
  obtain ⟨hS1, h_le_6153, hS', hne_106⟩ := ultrafilter_scale_bounds hreg
  have hs := prime_family_estimate_add_transfer hreg ha hb hab hq hB hB' he lie_bracket_eq_zero_of_ne h h'
  have hm := FlatUltrafilterModel.BaseChangeCompatibility.bounded_multiplier_of_cell_bounds hreg hab hσ hq h_le_6437 (θ := 1) (by rw [NNReal.coe_one]; exact hS1) h_loc_20404 hee hs
  have e1 : B + B' + 3 * S ^ 30 = B + B' + S ^ 30 + 2 * S ^ 30 := by ring
  have e2 : e + e' + 3 / S = e + e' + 1 / S + 2 / S := by ring
  rw [e1, e2]; exact hm

theorem FlatUltrafilterModel.BaseChangeCompatibility.add {w : FlatUltrafilterModel} {ω : indexed_polynomial_family_parameter_condition} {S G : ℝ} (hreg : UltrafilterScale ω S G) {n : ℕ} {a b : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} (ha : prime_family_estimate ω S n a)
    (hb : prime_family_estimate ω S n b) (hab : prime_family_estimate ω S n (a + b)) {q : σ → ℕ} [∀ α, NeZero (q α)] (hq : EncodingSizeBounds ω S n q)
    {B B' e e' : ℝ} (hB : B ≤ G) (hB' : B' ≤ G) (he : e ≤ 1) (lie_bracket_eq_zero_of_ne : e' ≤ 1) (h : w.BaseChangeCompatibility ω S n a q B e)
    (h' : w.BaseChangeCompatibility ω S n b q B' e') : w.BaseChangeCompatibility ω S n (a + b) q (B + B' + S ^ 30) (e + e' + 1 / S) := by
  exact prime_family_estimate_add_transfer hreg ha hb hab hq hB hB' he lie_bracket_eq_zero_of_ne h h'

theorem FlatUltrafilterModel.BaseChangeCompatibility.smul {w : FlatUltrafilterModel} {ω : indexed_polynomial_family_parameter_condition} {S G : ℝ} (hreg : UltrafilterScale ω S G) {n : ℕ} {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} (ha : prime_family_estimate ω S n a) {c : ℝ≥0}
    (hc : (c : ℝ) ≤ S) (hca : prime_family_estimate ω S n (c • a)) {q : σ → ℕ} [∀ α, NeZero (q α)] (hq : EncodingSizeBounds ω S n q) {B e : ℝ}
    (hB : B ≤ G) (he : e ≤ 1) (hce : c * e ≤ 1) (h : w.BaseChangeCompatibility ω S n a q B e) :
    w.BaseChangeCompatibility ω S n (c • a) q (c * B) (c * e + 1 / S) := by
  have hS : (1 : ℝ) ≤ S := by linarith [hreg.1]
  intro X hX
  exact FlatUltrafilterModel.prime_weight_estimate_1.smul hreg (uniformization_of_encoding_bounds hS ha hq hX) hc (uniformization_of_encoding_bounds hS hca hq hX) hB he hce (h X hX)

theorem FlatUltrafilterModel.BaseChangeCompatibility.pol_100 {w : FlatUltrafilterModel} {ω : indexed_polynomial_family_parameter_condition} {S G : ℝ} (hreg : UltrafilterScale ω S G) {n : ℕ} {ι : Type} (s : Finset ι) (hs : (s.card : ℝ) ≤ S)
    {a : ι → Nat.Primes → σ → ℕ → ℝ → ℝ≥0} (ha : ∀ i ∈ s, prime_family_estimate ω S n (a i)) (hsum : prime_family_estimate ω S n (∑ i ∈ s, a i))
    {q : σ → ℕ} [∀ α, NeZero (q α)] (hq : EncodingSizeBounds ω S n q) {B e : ι → ℝ} (hB : ∀ i ∈ s, B i ≤ G)
    (hBs : ∑ i ∈ s, B i ≤ G) (he : ∀ i ∈ s, e i ≤ 1) (h : ∀ i ∈ s, w.BaseChangeCompatibility ω S n (a i) q (B i) (e i)) :
    w.BaseChangeCompatibility ω S n (∑ i ∈ s, a i) q (∑ i ∈ s, B i + S ^ 30) (∑ i ∈ s, e i + 1 / S) := by
  have hS : (1 : ℝ) ≤ S := by linarith [hreg.1]
  intro X hX
  exact FlatUltrafilterModel.prime_weight_estimate_1.pol_100 hreg s hs (fun i hi => uniformization_of_encoding_bounds hS (ha i hi) hq hX) (uniformization_of_encoding_bounds hS hsum hq hX) hB hBs he
    (fun i hi => h i hi X hX)

end com_125
