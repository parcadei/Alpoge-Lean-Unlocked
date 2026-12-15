module
public import P.TwoStageEncodingInduction_M77574
public import P.DifferentialHeightFinsetProd_M33568

@[expose] public section

namespace Ari_102.PolynomialEliminationData.SiegelGeneratorStep
open Finset FiniteCombinatorics_1 Classical
open FiniteModularCombinatorics (modular_matrix_space)
open W (F)
open Comp (depends_on_one_coordinate)
open Fintype (card)
noncomputable section

lemma le_twice_mul_div {a b : ℕ} (hb : 0 < b) (h : b ≤ a) : a ≤ 2 * b * (a / b) := by
  have h1 := Nat.lt_mul_div_succ a hb
  have h2 : b ≤ b * (a / b) := Nat.le_mul_of_pos_right b (Nat.div_pos h hb)
  nlinarith

lemma encoding_cardinality_step {K x C C₀ C₀' β w h GeometricallyPrimeLinearPresentation : ℕ} (hC : 8 * (x + 2) ≤ C) (hw : 1 ≤ w) (hN : C ≤ GeometricallyPrimeLinearPresentation)
    (h1 : 256 * C * h ≤ C₀ * (GeometricallyPrimeLinearPresentation * w)) (h2 : 512 * C ^ 2 ≤ C₀) (h3 : 256 * C ^ 2 * (x + 2) * (C₀ + β) ≤ C₀') :
    (monomial_parameters K (x + 1) C₀ C₀' β w).AuxiliarySizeBounds h (C * GeometricallyPrimeLinearPresentation) (GeometricallyPrimeLinearPresentation / (8 * (x + 2))) := by
  have hx : 8 * (x + 2) ≤ GeometricallyPrimeLinearPresentation := hC.trans hN
  have hσ := le_twice_mul_div (a := GeometricallyPrimeLinearPresentation) (b := 8 * (x + 2)) (by omega) hx
  have h_loc_12429 : 1 + 4 * (x + 1) * C ≤ C ^ 2 := by
    have := Nat.mul_le_mul_right C hC
    nlinarith
  have integral_finset : 16 ≤ C := by omega
  have analytic_geometry : 32 ≤ C₀ * w := by
    have : 512 ≤ 512 * C ^ 2 := Nat.le_mul_of_pos_right _ (pow_pos (by omega) 2)
    exact (show 32 ≤ C₀ by omega).trans (Nat.le_mul_of_pos_right _ hw)
  have h_ne_zero_802 : 32 ≤ C₀' * w := by
    have hp : 0 < C ^ 2 * (x + 2) * (C₀ + β) := Nat.mul_pos (Nat.mul_pos (pow_pos (by omega) 2) (by omega)) (by omega)
    have he : 256 * C ^ 2 * (x + 2) * (C₀ + β) = 256 * (C ^ 2 * (x + 2) * (C₀ + β)) := by ring
    exact (show 32 ≤ C₀' by omega).trans (Nat.le_mul_of_pos_right _ hw)
  have hE := le_twice_mul_div (a := C₀ * w) (b := 32) (by norm_num) analytic_geometry
  have int_109 := le_twice_mul_div (a := C₀' * w) (b := 32) (by norm_num) h_ne_zero_802
  simp only [MonomialParameters.AuxiliarySizeBounds, monomial_parameters]
  generalize GeometricallyPrimeLinearPresentation / (8 * (x + 2)) = σ at hσ ⊢
  generalize C₀ * w / 32 = E at hE ⊢
  generalize C₀' * w / 32 = Z at int_109 ⊢
  constructor
  · have key : 2048 * (x + 2) * (h + 2 * (C * GeometricallyPrimeLinearPresentation)) ≤ 2048 * (x + 2) * (E * σ) :=
      calc 2048 * (x + 2) * (h + 2 * (C * GeometricallyPrimeLinearPresentation)) = 2048 * (x + 2) * h + 4096 * (x + 2) * (C * GeometricallyPrimeLinearPresentation) := by ring
        _ ≤ 256 * C * h + 512 * C * (C * GeometricallyPrimeLinearPresentation) :=
          Nat.add_le_add (Nat.mul_le_mul_right h (by omega)) (Nat.mul_le_mul_right _ (by omega))
        _ ≤ C₀ * (GeometricallyPrimeLinearPresentation * w) + C₀ * GeometricallyPrimeLinearPresentation * w := by
          refine Nat.add_le_add h1 ?_
          calc 512 * C * (C * GeometricallyPrimeLinearPresentation) = 512 * C ^ 2 * GeometricallyPrimeLinearPresentation := by ring
            _ ≤ C₀ * GeometricallyPrimeLinearPresentation := Nat.mul_le_mul_right GeometricallyPrimeLinearPresentation h2
            _ ≤ C₀ * GeometricallyPrimeLinearPresentation * w := Nat.le_mul_of_pos_right _ hw
        _ = C₀ * w * GeometricallyPrimeLinearPresentation * 2 := by ring
        _ ≤ 2 * 32 * E * (2 * (8 * (x + 2)) * σ) * 2 := Nat.mul_le_mul_right 2 (Nat.mul_le_mul hE hσ)
        _ = 2048 * (x + 2) * (E * σ) := by ring
    exact Nat.le_of_mul_le_mul_left key (by omega)
  · have number_field_polynomial_data_2 : C ^ 2 * ((C₀ + β) * w * GeometricallyPrimeLinearPresentation) ≤ 4 * (Z * σ) := by
      have key : 256 * (x + 2) * (C ^ 2 * ((C₀ + β) * w * GeometricallyPrimeLinearPresentation)) ≤ 256 * (x + 2) * (4 * (Z * σ)) :=
        calc 256 * (x + 2) * (C ^ 2 * ((C₀ + β) * w * GeometricallyPrimeLinearPresentation)) = 256 * C ^ 2 * (x + 2) * (C₀ + β) * (w * GeometricallyPrimeLinearPresentation) := by ring
          _ ≤ C₀' * (w * GeometricallyPrimeLinearPresentation) := Nat.mul_le_mul_right _ h3
          _ = C₀' * w * GeometricallyPrimeLinearPresentation := by ring
          _ ≤ 2 * 32 * Z * (2 * (8 * (x + 2)) * σ) := Nat.mul_le_mul int_109 hσ
          _ = 256 * (x + 2) * (4 * (Z * σ)) := by ring
      exact Nat.le_of_mul_le_mul_left key (by omega)
    have key : 4 * (h + (C₀ + β) * (x + 1) * w * (C * GeometricallyPrimeLinearPresentation)) ≤ 4 * (Z * σ) :=
      calc 4 * (h + (C₀ + β) * (x + 1) * w * (C * GeometricallyPrimeLinearPresentation))
          = 4 * h + 4 * (x + 1) * C * ((C₀ + β) * w * GeometricallyPrimeLinearPresentation) := by ring
        _ ≤ (C₀ + β) * w * GeometricallyPrimeLinearPresentation + 4 * (x + 1) * C * ((C₀ + β) * w * GeometricallyPrimeLinearPresentation) := by
          refine Nat.add_le_add_right ?_ _
          calc 4 * h ≤ 256 * C * h := Nat.mul_le_mul_right h (by omega)
            _ ≤ C₀ * (GeometricallyPrimeLinearPresentation * w) := h1
            _ ≤ (C₀ + β) * (GeometricallyPrimeLinearPresentation * w) := Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
            _ = (C₀ + β) * w * GeometricallyPrimeLinearPresentation := by ring
        _ = (1 + 4 * (x + 1) * C) * ((C₀ + β) * w * GeometricallyPrimeLinearPresentation) := by ring
        _ ≤ C ^ 2 * ((C₀ + β) * w * GeometricallyPrimeLinearPresentation) := Nat.mul_le_mul_right _ h_loc_12429
        _ ≤ 4 * (Z * σ) := number_field_polynomial_data_2
    exact Nat.le_of_mul_le_mul_left key (by omega)

lemma encoding_condition_mono [Val] {D i x w s s' : ℕ} {p : MonomialParameters} (h : monomial_parameter_condition_2 D i p x w s) (e : s ≤ s') : monomial_parameter_condition_2 D i p x w s' := by
  obtain ⟨A, h1, h2, h3⟩ := h
  refine ⟨A, fun b => growth_le_of_power_bound (h1 b) e, fun b y => ⟨(h2 b y).1, (h2 b y).2.trans ?_⟩, h3⟩
  exact pow_le_pow_right₀ (by norm_num) (by omega)

lemma box_cardinality_estimate [Val] {T : ℕ} {Q J PrimeAdicLiftingHypotheses Kv h_arg_10907 : Type} [Fintype Q] [Fintype J] [Fintype PrimeAdicLiftingHypotheses] [Fintype Kv] [Fintype h_arg_10907]
    {DifferentialGeneratingSystem : Frame} {h i : ℕ} {p : FiniteCountingParameters} (wed_100 : card Kv ≤ card h_arg_10907)
    (H : Box DifferentialGeneratingSystem h i p (modular_differential_height (T := T) (Q := Q) (J := J) (PrimeAdicLiftingHypotheses := PrimeAdicLiftingHypotheses) (Kv := h_arg_10907))) :
    Box DifferentialGeneratingSystem h i p (modular_differential_height (T := T) (Q := Q) (J := J) (PrimeAdicLiftingHypotheses := PrimeAdicLiftingHypotheses) (Kv := Kv)) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le wed_100
  let r : (Q × J × ((Bool ⊕ PrimeAdicLiftingHypotheses) ⊕ Kv) → F) → Q × J × ((Bool ⊕ PrimeAdicLiftingHypotheses) ⊕ h_arg_10907) → F := fun y c =>
    Sum.elim (fun t => y (c.1, c.2.1, .inl t))
      (fun k' => (Function.partialInv e k').elim 0 fun k => y (c.1, c.2.1, .inr k)) c.2.2
  have hr : ∀ c, depends_on_one_coordinate (r · c) := by
    rintro ⟨q, j, t | k'⟩
    · exact ⟨(q, j, .inl t), id, fun _ => rfl⟩
    · cases hk : Function.partialInv e k' with
      | none => exact ⟨(q, j, .inl (.inl true)), fun _ => 0, fun y => by simp [r, hk]⟩
      | some k => exact ⟨(q, j, .inr k), id, fun y => by simp [r, hk]⟩
  have H' := Box.use (joint_complexity_bound.comp r hr) H
  have hp : p + (⟨0, 0, 0 + 0, 0, 0⟩ : FiniteCountingParameters) = p := by cases p; rfl
  rw [hp] at H'
  refine Box.congr H' fun x => ?_
  simp only [modular_differential_height]
  refine Finset.prod_congr rfl fun g _ => Finset.prod_congr rfl fun q _ => ?_
  simp only [IntegralFieldRealization]
  congr 1
  apply propext
  refine and_congr Iff.rfl (forall₂_congr fun a b => imp_congr_right fun _ => ?_)
  constructor
  · intro H k'
    cases hk : Function.partialInv e k' with
    | none => simp [r, hk]
    | some k => simp [r, hk, H]
  · intro H k
    simpa [r, Function.partialInv_left e.injective] using H (e k)

lemma exists_dyadic_polynomial_majorant (e l : ℕ) : ∃ x j : ℕ, 100 * (x + 2) ^ 2 ≤ 2 ^ j * 64 ∧ (64 * l ^ 2 * (j + 1) ^ 5) ^ e ≤ x := by
  obtain ⟨b₀, hb⟩ := @eventually_pow_le_two_pow Val.aeval_zero_of_universal_vanishing (64 * l ^ 2 + 6) (6 * e)
  have ht : b₀ ≤ max b₀ 1 := le_max_left _ _
  have mem_base_of_mem_dvr_localizations : 1 ≤ max b₀ 1 := le_max_right _ _
  generalize max b₀ 1 = t at ht mem_base_of_mem_dvr_localizations
  refine ⟨2 ^ t, 2 * t + 5, ?_, ?_⟩
  · have h1 : 1 ≤ 2 ^ t := Nat.one_le_two_pow
    have h2 : 2 ^ (2 * t + 5) = (2 ^ t) ^ 2 * 32 := by rw [pow_add, pow_mul']; norm_num
    rw [h2]
    nlinarith
  · have hk : 6 * t ≤ (64 * l ^ 2 + 6) * t := Nat.mul_le_mul_right t (by omega)
    have hk' : 64 * l ^ 2 ≤ (64 * l ^ 2 + 6) * t := by nlinarith
    calc (64 * l ^ 2 * (2 * t + 5 + 1) ^ 5) ^ e
        ≤ (((64 * l ^ 2 + 6) * t + 2) ^ 6) ^ e := by
          refine Nat.pow_le_pow_left ?_ e
          rw [pow_succ' _ 5]
          exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) 5)
      _ = ((64 * l ^ 2 + 6) * t + 2) ^ (6 * e) := by rw [← pow_mul]
      _ ≤ 2 ^ t := hb t ht

lemma reduced_gram_coordinate_bound {T C W u : ℕ} (hC : 1 ≤ C) (hW : 2 ^ (T / 2 + C) ≤ W) (h0 : 1 ≤ T) (hT : T ≤ u) :
    (T + 1) ^ 2 ≤ 2 * (W * u) := by
  have hk : T / 2 < 2 ^ (T / 2) := Nat.lt_two_pow_self
  have h2 : 2 ^ (T / 2 + 1) ≤ W := le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) hW
  rw [pow_succ] at h2
  have h3 : T + 1 ≤ W := by
    generalize 2 ^ (T / 2) = P at hk h2
    omega
  have h4 : T + 1 ≤ 2 * u := by omega
  calc (T + 1) ^ 2 = (T + 1) * (T + 1) := sq _
    _ ≤ W * (2 * u) := Nat.mul_le_mul h3 h4
    _ = 2 * (W * u) := by ring

lemma weighted_complexity_le {E R B C W N w s t U : ℕ} (hC : 400000 * (E + 2) + E * (2 * R + 6) + 5 * B ≤ C) (hw : 1 ≤ w) (hs : w ≤ s)
    (ht : t ≤ 2 * (W * (N * w))) (hU : C * (W * N * s) = U) :
    W * (E * N * w + E * N * (R * (s + 1) + w) + E * N * (s + 2)) + W * (E * N * w) + B * (W * N) * (2 * w) ≤ U ∧
    4 * (10 ^ 5 * (W * (E * N) + t)) + W * (E * N * (R * (s + 1) + w)) + W * (E * N * w) +
      (B * (W * N) * (3 * w) + B * (W * N) * (2 * w)) ≤ U := by
  subst hU
  have hs1 : 1 ≤ s := hw.trans hs
  have f1 := Nat.mul_le_mul_left (W * N * E) hs
  have f2 := Nat.mul_le_mul_left (W * N * (E * R)) hs1
  have map_ring_bifiltration_exp_mul_exp := Nat.mul_le_mul_left (W * N * E) hs1
  have lie_bracket_matrix_intertwine := Nat.mul_le_mul_left (W * N * B) hs
  have bracket_eq_zero_of_fixed := Nat.mul_le_mul_left (W * N) hs
  have bracket_map_of_fixed_vector := Nat.mul_le_mul_right (W * N * s) hC
  constructor <;> nlinarith

end
end Ari_102.PolynomialEliminationData.SiegelGeneratorStep
