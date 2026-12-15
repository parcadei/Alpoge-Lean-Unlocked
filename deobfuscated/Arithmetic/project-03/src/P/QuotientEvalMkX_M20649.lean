module
public import P.PolynomialSystemLocalHeightEstimate_M56052
public import P.ExistsPrimeLeOfDerivativeDetNotMem_M00009
public import P.WittCoefficientProductBound_M16255
import all P.WittCoefficientProductBound_M16255

@[expose] public section

noncomputable section

open Ari_102 NumberField Module AbcStatement_1 w_arith.V.EffectiveForm_1
open w_arith.translated_modular_norm (number_field_log_bound)

namespace w_arith.scalar_extension_condition_1

section DifferentialExactness
variable {A φ : Type} [CommRing A]

def indexed_set_condition (k : ℕ) (Z : φ → Set A) (β : φ → A) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ x₀ : WittCoordinatePoint p A, ∃ Φ : prime_submodule p A, Φ x₀ ≠ 0 ∧
    ∀ f, ∃ r ∈ witt_evaluation_submodule p (Z f) (k * p), Φ = constant_degree_atlas p (β f) ^ p * r

theorem indexed_set_condition.mono {k k' : ℕ} {Z : φ → Set A} {β : φ → A} (h : indexed_set_condition k Z β) (hk : k ≤ k') :
    indexed_set_condition k' Z β := by
  intro p _ hp x₀
  obtain ⟨Φ, h_loc_3015, hΦ⟩ := h p (hk.trans_lt hp) x₀
  refine ⟨Φ, h_loc_3015, fun f => ?_⟩
  obtain ⟨r, hr, h_loc_22864⟩ := hΦ f
  exact ⟨r, witt_evaluation_submodule_mono le_rfl (Nat.mul_le_mul_right p hk) hr, h_loc_22864⟩

private def witt_point_of_quotient {ι : Type} {p : ℕ} [Fact p.Prime] {I : Ideal (MvPolynomial ι ℤ)}
    (x : ι → WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)) (hx : vanishes_on_ideal_1 I x) : WittCoordinatePoint p (MvPolynomial ι ℤ ⧸ I) :=
  Ideal.Quotient.lift I (MvPolynomial.aeval x).toRingHom hx

private theorem quotient_eval_mk_X {ι : Type} {p : ℕ} [Fact p.Prime] {I : Ideal (MvPolynomial ι ℤ)}
    (x : ι → WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)) (hx : vanishes_on_ideal_1 I x) (l : ι) :
    witt_point_of_quotient x hx (Ideal.Quotient.mk I (MvPolynomial.X l)) = x l := by
  simp [witt_point_of_quotient]

theorem indexed_set_condition.quotient_polynomial_family_relation {ι ζ : Type} [Fintype ζ] {I : Ideal (MvPolynomial ι ℤ)} {k : ℕ}
    {Z : φ → Set (MvPolynomial ι ℤ ⧸ I)} {z : φ → ζ → ι} {β : φ → ι}
    (h : indexed_set_condition k Z fun f => Ideal.Quotient.mk I (MvPolynomial.X (β f)))
    (int_109 : ∀ f, Z f ⊆ Set.range fun a => Ideal.Quotient.mk I (MvPolynomial.X (z f a))) :
    polynomial_ideal_relation I z β k := by
  intro p _ hp x₀ hx₀ _
  obtain ⟨Φ, h_loc_3015, hΦ⟩ := h p hp (witt_point_of_quotient x₀ hx₀)
  choose r hr h_loc_22864 using hΦ
  have hrep : ∀ f, prime_submodule_bound_1 p (fun a => Ideal.Quotient.mk I (MvPolynomial.X (z f a))) (k : ℝ) (r f) := fun f => by
    have h := witt_evaluation_reduction (int_109 f) (hr f)
    have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
    rwa [Nat.cast_mul, mul_div_assoc, div_self hp0, mul_one] at h
  choose R hR h_loc_15205 using hrep
  have key : ∀ x (hx : vanishes_on_ideal_1 I x) f, padic_coordinate_eval p z β R x f = Φ (witt_point_of_quotient x hx) := by
    intro x hx f
    rw [h_loc_22864 f]
    simp only [padic_coordinate_eval, Pi.mul_apply, Pi.pow_apply, constant_coordinate_eq_coeff_zero, h_loc_15205 f, quotient_eval_mk_X]
  refine ⟨R, hR, fun f => ?_, fun x hx _ f f' => by rw [key x hx f, key x hx f']⟩
  rw [key x₀ hx₀ f]
  exact h_loc_3015

end DifferentialExactness

end w_arith.scalar_extension_condition_1
