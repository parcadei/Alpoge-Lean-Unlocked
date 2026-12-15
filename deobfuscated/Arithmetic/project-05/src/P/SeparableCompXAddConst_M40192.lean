module
public import P.PrimePolynomialRealBound_M01450

@[expose] public section

noncomputable section
namespace w_arith.FinitePolynomialEstimates
open Polynomial

namespace prime_polynomial_condition_8

theorem separable_comp_x_add_const {K : Type*} [Field K] {g : K[X]} (hg : g.Separable) (c : K) :
    (g.comp (X + C c)).Separable := by
  obtain ⟨a, b, h⟩ := (separable_def' g).1 hg
  refine (separable_def' _).2 ⟨a.comp (X + C c), b.comp (X + C c), ?_⟩
  rw [derivative_comp, derivative_add, derivative_X, derivative_C, add_zero, one_mul]
  have h' := congrArg (fun p => p.comp (X + C c)) h
  simpa [add_comp, mul_comp] using h'

theorem map_shift_product_rat (f : ℤ[X]) (S : Finset ℤ) :
    (relation_endomorphism f S).map (Int.castRingHom ℚ) =
      ∏ s ∈ S, (f.map (Int.castRingHom ℚ)).comp (X + C (s : ℚ)) := by
  simp [relation_endomorphism, Polynomial.map_prod, Polynomial.map_comp]

theorem add_mem_roots_of_shift {g : ℚ[X]} (hg : g ≠ 0) {c : ℚ} {z : ℂ}
    (hz : aeval z (g.comp (X + C c)) = 0) : z + (c : ℂ) ∈ (g.map (algebraMap ℚ ℂ)).roots := by
  rw [mem_roots_map hg, ← aeval_def]
  simpa [aeval_comp] using hz

def rational_polynomial_size_2 (g : ℚ[X]) : ℝ :=
  ∑ α ∈ (g.map (algebraMap ℚ ℂ)).roots.toFinset, ∑ β ∈ (g.map (algebraMap ℚ ℂ)).roots.toFinset, ‖β - α‖

theorem norm_root_sub_le_diameter {g : ℚ[X]} {α β : ℂ} (hα : α ∈ (g.map (algebraMap ℚ ℂ)).roots)
    (hβ : β ∈ (g.map (algebraMap ℚ ℂ)).roots) : ‖β - α‖ ≤ rational_polynomial_size_2 g := by
  classical
  unfold rational_polynomial_size_2
  calc ‖β - α‖ ≤ ∑ β' ∈ (g.map (algebraMap ℚ ℂ)).roots.toFinset, ‖β' - α‖ :=
        Finset.single_le_sum (f := fun β' => ‖β' - α‖) (fun _ _ => norm_nonneg _)
          (Multiset.mem_toFinset.2 hβ)
    _ ≤ _ := Finset.single_le_sum
        (f := fun α' => ∑ β' ∈ (g.map (algebraMap ℚ ℂ)).roots.toFinset, ‖β' - α'‖)
        (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Multiset.mem_toFinset.2 hα)

theorem coprime_translates_of_diameter_lt {g : ℚ[X]} (hg : g ≠ 0) {s t : ℤ} (hst : rational_polynomial_size_2 g < |(s : ℝ) - t|) :
    IsCoprime (g.comp (X + C (s : ℚ))) (g.comp (X + C (t : ℚ))) := by
  rw [isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℚ ℂ]
  intro z
  by_contra h
  push Not at h
  have hle := norm_root_sub_le_diameter (add_mem_roots_of_shift hg h.1) (add_mem_roots_of_shift hg h.2)
  have e : (z + (((t : ℚ)) : ℂ)) - (z + (((s : ℚ)) : ℂ)) = ((t - s : ℤ) : ℂ) := by push_cast; ring
  rw [e, Complex.norm_intCast, Int.cast_sub, abs_sub_comm] at hle
  linarith

end prime_polynomial_condition_8

theorem prime_polynomial_condition_holds_2 : prime_polynomial_condition_8 := by
  unfold prime_polynomial_condition_8
  intro f hf
  refine ⟨⌈prime_polynomial_condition_8.rational_polynomial_size_2 (f.map (Int.castRingHom ℚ))⌉₊, fun S hS => ?_⟩
  rw [prime_polynomial_condition_8.map_shift_product_rat]
  refine separable_prod' (fun s hs t ht eva_108 => ?_)
    (fun s _ => prime_polynomial_condition_8.separable_comp_x_add_const hf _)
  refine prime_polynomial_condition_8.coprime_translates_of_diameter_lt hf.ne_zero ?_
  have h := hS s hs t ht eva_108
  have h' : ((⌈prime_polynomial_condition_8.rational_polynomial_size_2 (f.map (Int.castRingHom ℚ))⌉₊ : ℕ) : ℝ) < |(s : ℝ) - t| := by
    exact_mod_cast h
  exact (Nat.le_ceil _).trans_lt h'

end w_arith.FinitePolynomialEstimates
