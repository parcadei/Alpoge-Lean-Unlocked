module
public import P.ChartTransitionComplexityBound_M54722
public import P.MapOne_M69400

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace com_125.Field
open Ari_102

namespace NumberFieldScalarExtension
variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  {b : Module.Basis D ℚ L} {A : DenseRationalPlaceSystem} (chart_linear_comp_eq_transition : NumberFieldScalarExtension L b A) (ω : Module.Basis D ℤ (𝓞 L))
  {κ : Type} [Fintype κ] [DecidableEq κ]

theorem local_weight_eq_norm_mul (hb : ∀ j, b j = (ω j : L)) (deg : SubspaceDegree A) (ℓ : Nat.Primes) (S : chart_linear_comp_eq_transition.W.M.Sub κ)
    (hS : chart_linear_comp_eq_transition.W.GeneratedSublattice S) (a : 𝓞 L) (ha : a ≠ 0) :
    chart_linear_comp_eq_transition.local_subspace_weight ω ℓ a S = (padicValInt ℓ (Algebra.norm ℤ a) : ℝ≥0∞) * ENNReal.ofReal (Fin_101.eta_100 S) := by
  classical
  haveI : Fact (ℓ : ℕ).Prime := ⟨ℓ.2⟩
  have h_lt_110 : 0 < Real.log (ℓ : ℕ) := Real.log_pos (by exact_mod_cast ℓ.2.one_lt)
  have hlg : 0 ≤ Fin_101.eta_100 S := Fin_101.subspace_measure_nonneg_1 S
  have hd : (Module.finrank ℚ L : ℝ) = Fintype.card D := by
    rw [Module.finrank_eq_card_basis b]
  have h_loc_9470 : (0 : ℝ) < Fintype.card D := by
    rw [← hd]; exact_mod_cast Module.finrank_pos
  obtain ⟨C, hC⟩ := chart_linear_comp_eq_transition.chart_transition_complexity_bound ω hb deg S hS
  set χ : 𝓞 L → ℝ := fun x => Real.log (ℓ : ℕ) * (chart_linear_comp_eq_transition.local_subspace_weight ω ℓ x S).toReal with h_arg_2246
  have hχ : integer_ring_character_condition χ := by
    intro x y hx hy
    simp only [h_arg_2246]
    rw [chart_linear_comp_eq_transition.local_subspace_weight_add ω hb ℓ x y hx hy S,
      ENNReal.toReal_add (chart_linear_comp_eq_transition.prime_matrix_bound_ne_top ω hb ℓ x hx S) (chart_linear_comp_eq_transition.prime_matrix_bound_ne_top ω hb ℓ y hy S)]
    ring
  have hnn : ∀ x : 𝓞 L, x ≠ 0 → 0 ≤ χ x := fun x _ =>
    mul_nonneg h_lt_110.le ENNReal.toReal_nonneg
  have height_linear_forms_le : ∀ x : 𝓞 L, x ≠ 0 →
      χ x ≤ (Fintype.card D * Fin_101.eta_100 S) * Real.log (NumberField.house (x : L)) + C := by
    intro x hx
    have hw : A.GeneratedSublattice (chart_linear_comp_eq_transition.e κ S) := chart_linear_comp_eq_transition.generated_sublattice_restrict_scalars S hS
    have hs := deg.summable (derivation_frame_base_change ω (x • (1 : Matrix κ κ (𝓞 L)))) (chart_linear_comp_eq_transition.e κ S) hw
    have hsum := A.summable_log_prime_matrix_measure hs
    have hle : Real.log (ℓ : ℕ) * A.prime_subspace_weight ℓ (derivation_frame_base_change ω (x • (1 : Matrix κ κ (𝓞 L)))) (chart_linear_comp_eq_transition.e κ S) ≤
        A.local_component_lifting (derivation_frame_base_change ω (x • (1 : Matrix κ κ (𝓞 L)))) (chart_linear_comp_eq_transition.e κ S) :=
      hsum.le_tsum ℓ (fun j _ => mul_nonneg (Real.log_nonneg (by exact_mod_cast j.2.one_lt.le))
        (by rw [A.matrix_weight_eq_to_real]; exact ENNReal.toReal_nonneg))
    have h1 : χ x = Real.log (ℓ : ℕ) * A.prime_subspace_weight ℓ (derivation_frame_base_change ω (x • (1 : Matrix κ κ (𝓞 L)))) (chart_linear_comp_eq_transition.e κ S) := by
      simp only [h_arg_2246]; rw [A.matrix_weight_eq_to_real]; rfl
    rw [h1]
    exact hle.trans (hC x hx)
  have hint : ∀ q : ℤ, q ≠ 0 →
      χ (q : 𝓞 L) = (Fintype.card D * Fin_101.eta_100 S) * (padicValInt ℓ q : ℝ) * Real.log (ℓ : ℕ) := by
    intro q hq
    simp only [h_arg_2246]
    rw [chart_linear_comp_eq_transition.valuation_rank_bound ω ℓ q hq S, ENNReal.toReal_ofReal (by positivity)]
    ring
  have key := hχ.logarithmic_house_valuation_bound (ℓ := (ℓ : ℕ)) hnn height_linear_forms_le hint a ha
  simp only [h_arg_2246] at key
  rw [hd] at key
  have hT : (chart_linear_comp_eq_transition.local_subspace_weight ω ℓ a S).toReal =
      (padicValInt ℓ (Algebra.norm ℤ a) : ℝ) * Fin_101.eta_100 S := by
    have h2 : Real.log (ℓ : ℕ) * (chart_linear_comp_eq_transition.local_subspace_weight ω ℓ a S).toReal =
        Real.log (ℓ : ℕ) * ((padicValInt ℓ (Algebra.norm ℤ a) : ℝ) * Fin_101.eta_100 S) := by
      rw [key]; field_simp
    exact mul_left_cancel₀ h_lt_110.ne' h2
  rw [← ENNReal.ofReal_toReal (chart_linear_comp_eq_transition.prime_matrix_bound_ne_top ω hb ℓ a ha S), hT,
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]

end NumberFieldScalarExtension

end com_125.Field
