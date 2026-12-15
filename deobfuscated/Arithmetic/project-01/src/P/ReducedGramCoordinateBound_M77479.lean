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
  have h2 := Nat.mul_le_mul_left b (Nat.div_pos h hb)
  rw [mul_assoc]; rw [mul_add] at h1; omega

lemma encoding_cardinality_step {K x C C₀ C₀' β w h GeometricallyPrimeLinearPresentation : ℕ} (hC : 8 * (x + 2) ≤ C) (hw : 1 ≤ w) (hN : C ≤ GeometricallyPrimeLinearPresentation)
    (h1 : 256 * C * h ≤ C₀ * (GeometricallyPrimeLinearPresentation * w)) (h2 : 512 * C ^ 2 ≤ C₀) (h3 : 256 * C ^ 2 * (x + 2) * (C₀ + β) ≤ C₀') :
    (monomial_parameters K (x + 1) C₀ C₀' β w).AuxiliarySizeBounds h (C * GeometricallyPrimeLinearPresentation) (GeometricallyPrimeLinearPresentation / (8 * (x + 2))) := by
  have c1 : 1 ≤ C ^ 2 := Nat.one_le_pow _ _ (by omega)
  have c2 : 32 ≤ C₀' := le_trans (show C₀ ≥ 32 by omega) (((Nat.le_add_right _ β).trans
    (Nat.le_mul_of_pos_left _ (by positivity))).trans h3)
  have hσ := le_twice_mul_div (by omega) (hC.trans hN)
  have he := le_twice_mul_div (a := C₀ * w) (b := 32) (by omega) (by nlinarith)
  have hζ := le_twice_mul_div (a := C₀' * w) (b := 32) (by omega) (by nlinarith)
  simp only [MonomialParameters.AuxiliarySizeBounds, monomial_parameters]
  generalize GeometricallyPrimeLinearPresentation / (8 * (x + 2)) = σ, C₀ * w / 32 = e, C₀' * w / 32 = ζ at *
  constructor
  · refine Nat.le_of_mul_le_mul_left ?_ (show 0 < 2048 * (x + 2) by omega)
    have a1 := Nat.mul_le_mul he hσ
    have a2 := Nat.mul_le_mul_right h hC
    have a3 := Nat.mul_le_mul_right (C * GeometricallyPrimeLinearPresentation) hC
    have le_one_sub_inv_mul := Nat.mul_le_mul (Nat.mul_le_mul_right GeometricallyPrimeLinearPresentation h2) hw
    linarith
  · have a1 : C ^ 2 * ((C₀ + β) * (GeometricallyPrimeLinearPresentation * w)) ≤ 4 * (ζ * σ) := by
      refine Nat.le_of_mul_le_mul_left ?_ (show 0 < 256 * (x + 2) by omega)
      have evr_100 := Nat.mul_le_mul hζ hσ
      have blm_100 := Nat.mul_le_mul_right (w * GeometricallyPrimeLinearPresentation) h3
      linarith
    have a2 : 4 * h ≤ (C₀ + β) * (GeometricallyPrimeLinearPresentation * w) :=
      le_trans (Nat.mul_le_mul_right _ (by omega)) (h1.trans (Nat.mul_le_mul_right _ (by omega)))
    have a3 := Nat.mul_le_mul_right ((C₀ + β) * (GeometricallyPrimeLinearPresentation * w)) (show 1 + 4 * (x + 1) * C ≤ C ^ 2 by nlinarith)
    linarith

lemma encoding_condition_mono [Val] {D i x w s s' : ℕ} {p : MonomialParameters} (h : monomial_parameter_condition_2 D i p x w s) (e : s ≤ s') : monomial_parameter_condition_2 D i p x w s' :=
  let ⟨A, a, b, c⟩ := h
  ⟨A, fun t => growth_le_of_power_bound (a t) e,
    fun t y => ⟨(b t y).1, (b t y).2.trans (pow_le_pow_right₀ one_le_two (Nat.mul_le_mul_left _ e))⟩, c⟩

lemma box_cardinality_estimate [Val] {T : ℕ} {Q J PrimeAdicLiftingHypotheses Kv h_arg_10907 : Type} [Fintype Q] [Fintype J] [Fintype PrimeAdicLiftingHypotheses] [Fintype Kv] [Fintype h_arg_10907]
    {DifferentialGeneratingSystem : Frame} {h i : ℕ} {p : FiniteCountingParameters} (wed_100 : card Kv ≤ card h_arg_10907)
    (H : Box DifferentialGeneratingSystem h i p (modular_differential_height (T := T) (Q := Q) (J := J) (PrimeAdicLiftingHypotheses := PrimeAdicLiftingHypotheses) (Kv := h_arg_10907))) :
    Box DifferentialGeneratingSystem h i p (modular_differential_height (T := T) (Q := Q) (J := J) (PrimeAdicLiftingHypotheses := PrimeAdicLiftingHypotheses) (Kv := Kv)) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le wed_100
  refine (Box.use (joint_complexity_bound.comp (fun y r => r.2.2.elim (fun c => y (r.1, r.2.1, .inl c)) fun l =>
    (Function.partialInv e l).elim 0 fun k => y (r.1, r.2.1, .inr k)) ?_) H).congr fun y => ?_
  · rintro ⟨q, j, c | l⟩
    · exact .exists_complex_lattice_realization _
    · simp only [Sum.elim_inr]
      cases Function.partialInv e l
      exacts [(depends_on_one_coordinate.exists_complex_lattice_realization (q, j, .inl (.inl true))).map fun _ => 0, .exists_complex_lattice_realization _]
  · refine prod_congr rfl fun g _ => prod_congr rfl fun q _ => indicator_congr (and_congr_right' ?_)
    refine forall₃_congr fun a b _ => ⟨fun H l => ?_, fun H k => ?_⟩
    · simp only [Sum.elim_inr]
      cases Function.partialInv e l
      exacts [rfl, H _]
    · simpa only [Sum.elim_inr, Function.partialInv_left e.injective, Option.elim_some] using H (e k)

lemma exists_dyadic_polynomial_majorant (e l : ℕ) : ∃ x j : ℕ, 100 * (x + 2) ^ 2 ≤ 2 ^ j * 64 ∧ (64 * l ^ 2 * (j + 1) ^ 5) ^ e ≤ x := by
  obtain ⟨t₀, H⟩ := @eventually_pow_le_two_pow Val.aeval_zero_of_universal_vanishing (8 * (64 * l ^ 2 + 1)) (5 * e)
  have h := H (t₀ + 1) (by omega)
  generalize ht : t₀ + 1 = t at h
  refine ⟨2 ^ t, 2 * t + 5, ?_, le_trans ?_ h⟩
  · have : 1 ≤ 2 ^ t := Nat.one_le_two_pow
    rw [pow_add, pow_mul']
    nlinarith
  · rw [pow_mul]
    refine Nat.pow_le_pow_left ?_ _
    generalize 64 * l ^ 2 = B
    calc B * (2 * t + 5 + 1) ^ 5 ≤ (B + 1) ^ 5 * (8 * t) ^ 5 :=
          Nat.mul_le_mul ((Nat.le_succ _).trans (Nat.le_self_pow (by omega) _)) (Nat.pow_le_pow_left (by omega) _)
      _ ≤ _ := by rw [← mul_pow]; exact Nat.pow_le_pow_left (by linarith) _

lemma reduced_gram_coordinate_bound {T C W u : ℕ} (hC : 1 ≤ C) (hW : 2 ^ (T / 2 + C) ≤ W) (h0 : 1 ≤ T) (hT : T ≤ u) :
    (T + 1) ^ 2 ≤ 2 * (W * u) := by
  have h1 : T / 2 < 2 ^ (T / 2) := Nat.lt_two_pow_self
  have h2 : 2 ^ (T / 2 + 1) ≤ W := (Nat.pow_le_pow_right two_pos (by omega)).trans hW
  rw [pow_succ] at h2
  calc (T + 1) ^ 2 = (T + 1) * (T + 1) := sq _
    _ ≤ W * (2 * u) := Nat.mul_le_mul (by omega) (by omega)
    _ = _ := by ring

lemma weighted_complexity_le {E R B C W N w s t U : ℕ} (hC : 400000 * (E + 2) + E * (2 * R + 6) + 5 * B ≤ C) (hw : 1 ≤ w) (hs : w ≤ s)
    (ht : t ≤ 2 * (W * (N * w))) (hU : C * (W * N * s) = U) :
    W * (E * N * w + E * N * (R * (s + 1) + w) + E * N * (s + 2)) + W * (E * N * w) + B * (W * N) * (2 * w) ≤ U ∧
    4 * (10 ^ 5 * (W * (E * N) + t)) + W * (E * N * (R * (s + 1) + w)) + W * (E * N * w) +
      (B * (W * N) * (3 * w) + B * (W * N) * (2 * w)) ≤ U := by
  have u1 : W * N * w ≤ W * N * s := Nat.mul_le_mul_left _ hs
  have mem_subfield_of_algebraic_sequence : W * N ≤ W * N * s := Nat.le_mul_of_pos_right _ (by omega)
  have triple_sub_one_mul_eq_zero := (Nat.mul_le_mul_right (W * N * s) hC).trans_eq hU
  have u4 := Nat.mul_le_mul_left E u1
  have h_loc_20248 := Nat.mul_le_mul_left E mem_subfield_of_algebraic_sequence
  have h_loc_7277 := Nat.mul_le_mul_left B u1
  have h_le_7867 := Nat.mul_le_mul_left (E * R) mem_subfield_of_algebraic_sequence
  constructor <;> linarith [(W * N * s).zero_le, (E * (W * N * s)).zero_le, (B * (W * N * s)).zero_le]

end
end Ari_102.PolynomialEliminationData.SiegelGeneratorStep
