module
public import P.WeightedCoeff_M03981
import Mathlib.RingTheory.WittVector.Complete
import Mathlib.RingTheory.WittVector.DiscreteValuationRing
import Mathlib.RingTheory.Henselian
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Separable

public section

namespace w_arith.AbelianHeights_1

open Polynomial

private theorem vandermonde_mul_coeff_matrix {R : Type*} [CommRing R] [Nontrivial R]
    {c : R[X]} {d : ℕ} (hc : c.Monic) (hd : c.natDegree = d) (has_matrix_derivative_at_ratio : d ≠ 0) {ρ : Fin d → R}
    (scaled_root_bound : ∀ σ, c.eval (ρ σ) = 0) (h : R[X]) :
    Matrix.vandermonde ρ * polynomial_multiplication_matrix c d h =
      Matrix.diagonal (fun σ => h.eval (ρ σ)) * Matrix.vandermonde ρ := by
  ext σ j
  rw [Matrix.mul_apply, Matrix.diagonal_mul, Matrix.vandermonde_apply]
  have hc1 : c ≠ 1 := by
    rintro rfl
    exact has_matrix_derivative_at_ratio (by simpa using hd.symm)
  have hlt : (X ^ (j : ℕ) * h %ₘ c).natDegree < d :=
    (natDegree_modByMonic_lt _ hc hc1).trans_eq hd
  have heval : (X ^ (j : ℕ) * h %ₘ c).eval (ρ σ) = ρ σ ^ (j : ℕ) * h.eval (ρ σ) := by
    have := aeval_modByMonic_eq_self_of_root (p := X ^ (j : ℕ) * h) (x := ρ σ)
      (by rw [coe_aeval_eq_eval]; exact scaled_root_bound σ)
    simpa [coe_aeval_eq_eval] using this
  rw [eval_eq_sum_range' hlt, Finset.sum_range] at heval
  simp only [Matrix.vandermonde_apply, polynomial_multiplication_matrix, truncated_coefficient_vector, Matrix.of_apply]
  rw [mul_comm (h.eval _), ← heval]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

private theorem weighted_coeff_eq_prod_eval {R : Type*} [CommRing R] [IsDomain R] {c : R[X]} {d : ℕ}
    (hc : c.Monic) (hd : c.natDegree = d) {ρ : Fin d → R} (scaled_root_bound : ∀ σ, c.eval (ρ σ) = 0)
    (hinj : Function.Injective ρ) (h : R[X]) : weighted_coeff c d h = ∏ σ, h.eval (ρ σ) := by
  unfold weighted_coeff
  rcases Nat.eq_zero_or_pos d with rfl | hpos
  · simp
  have key := congrArg Matrix.det (vandermonde_mul_coeff_matrix hc hd hpos.ne' scaled_root_bound h)
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal,
    mul_comm _ (Matrix.vandermonde ρ).det] at key
  exact mul_left_cancel₀ (Matrix.det_vandermonde_ne_zero_iff.mpr hinj) key

private theorem witt_separable_reduction_condition (p : ℕ) [Fact p.Prime] (S : Type) [Field S]
    [CharP S p] [IsAlgClosed S] (d : ℕ) (c : (WittVector p S)[X]) (hc : c.Monic)
    (hd : c.natDegree = d)
    (hsep : (c.map (WittVector.constantCoeff (p := p) (R := S))).Separable) :
    ∃ ρ : Fin d → WittVector p S, (∀ σ, c.eval (ρ σ) = 0) ∧
      Function.Injective (fun σ => (ρ σ).coeff 0) := by
  classical
  set φ : WittVector p S →+* S := WittVector.constantCoeff
  set valuation_det_le_of_span := c.map φ with hcb
  have h_loc_15364 : valuation_det_le_of_span.natDegree = d := by rw [hcb, hc.natDegree_map, hd]
  have hcard : valuation_det_le_of_span.roots.toFinset.card = d := by
    rw [Multiset.toFinset_card_of_nodup (nodup_roots hsep), IsAlgClosed.card_roots_eq_natDegree,
      h_loc_15364]
  let e := valuation_det_le_of_span.roots.toFinset.equivFinOfCardEq hcard
  let r : Fin d → S := fun σ => (e.symm σ : S)
  have hr : ∀ σ, valuation_det_le_of_span.eval (r σ) = 0 := fun σ => by
    have hmem := (e.symm σ).2
    rw [Multiset.mem_toFinset, mem_roots (hc.map φ).ne_zero] at hmem
    exact hmem
  have h_inj_173 : Function.Injective r := fun a b hab => e.symm.injective (Subtype.ext hab)
  have hlift : ∀ σ, ∃ a : WittVector p S, c.eval a = 0 ∧ φ a = r σ := by
    intro σ
    obtain ⟨a₀, ha₀⟩ := WittVector.constantCoeff_surjective p (r σ)
    have exi_115 : φ (c.eval a₀) = valuation_det_le_of_span.eval (r σ) := by
      rw [hcb, eval_map, ← ha₀, eval₂_at_apply]
    have has_deriv_at_radial_eval : φ ((derivative c).eval a₀) = (derivative valuation_det_le_of_span).eval (r σ) := by
      rw [hcb, derivative_map, eval_map, ← ha₀, eval₂_at_apply]
    have hI : c.eval a₀ ∈ Ideal.span {(p : WittVector p S)} := by
      rw [← WittVector.ker_constantCoeff, RingHom.mem_ker]
      exact exi_115.trans (hr σ)
    have hunit : IsUnit ((derivative c).eval a₀) := by
      apply WittVector.isUnit_of_coeff_zero_ne_zero
      change φ _ ≠ 0
      rw [has_deriv_at_radial_eval]
      have := hsep.aeval_derivative_ne_zero (x := r σ) (by rw [coe_aeval_eq_eval]; exact hr σ)
      rwa [coe_aeval_eq_eval] at this
    obtain ⟨a, ha, hsub⟩ := HenselianRing.is_henselian (I := Ideal.span {(p : WittVector p S)})
      c hc a₀ hI (hunit.map _)
    refine ⟨a, ha, ?_⟩
    rw [← WittVector.ker_constantCoeff, RingHom.mem_ker, map_sub, sub_eq_zero] at hsub
    exact hsub.trans ha₀
  choose ρ hρ h_loc_3382 using hlift
  refine ⟨ρ, hρ, fun a b hab => h_inj_173 ?_⟩
  have : φ (ρ a) = φ (ρ b) := hab
  rwa [h_loc_3382, h_loc_3382] at this

theorem witt_valuation_criterion : polynomial_projection_condition_1 := by
  intro p _ S _ _ _ d c hc hd hsep
  obtain ⟨ρ, scaled_root_bound, hinj⟩ := witt_separable_reduction_condition p S d c hc hd hsep
  exact ⟨ρ, scaled_root_bound, hinj, weighted_coeff_eq_prod_eval hc hd scaled_root_bound
    (fun a b hab => hinj (congrArg (fun x => x.coeff 0) hab))⟩

end w_arith.AbelianHeights_1
