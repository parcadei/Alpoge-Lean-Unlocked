import P.FieldConditionAnd_M09109
import P.TensorHomExt_M71702

namespace w_arith.UniformTestBounds
open has_bounded_polynomial_representation.V Polynomial TensorProduct
open scoped Classical Polynomial.Bivariate

namespace PolynomialGenerators_1
variable {K L : Type} [Field K] [Field L] [Algebra K L] {m : ℕ}

theorem aeval_aeval_mem_subring {R : Subring K} (c : AnalyticLocalSection K L m) {p : K[X][Y]} (hp : ∀ i j, (p.coeff i).coeff j ∈ R) :
    c.val p ∈ gen R {c.φ, c.z} := by
  rw [AnalyticLocalSection.val, p.as_sum_support_C_mul_X_pow, map_sum]
  refine sum_mem fun i _ => ?_
  rw [map_mul, map_pow, aevalAeval_C, aevalAeval_Y, aeval_eq_sum_range]
  refine mul_mem (sum_mem fun j _ => ?_) (pow_mem (coordinate_mem_generated_field (by simp)) _)
  rw [Algebra.smul_def]
  exact mul_mem (algebra_map_mem_gen_1 (hp i j)) (pow_mem (coordinate_mem_generated_field (by simp)) _)

theorem clear_denominators_of_generators {R : Subring K} {s t : Set L} {h : L} (hh : h ∈ gen R s)
    (ht : ∀ y ∈ t, ∃ n : ℕ, h ^ n * y ∈ gen R s) : ∀ y ∈ gen R t, ∃ n : ℕ, h ^ n * y ∈ gen R s := by
  intro y hy
  induction hy using Subring.closure_induction with
  | mem x hx =>
    rcases hx with ⟨a, ha, rfl⟩ | hx
    · exact ⟨0, by simpa using algebra_map_mem_gen_1 ha⟩
    · exact ht x hx
  | zero => exact ⟨0, by simp⟩
  | one => exact ⟨0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨n, hn⟩ := hx
    obtain ⟨k, hk⟩ := hy
    exact ⟨n + k, by convert add_mem (mul_mem (pow_mem hh k) hn) (mul_mem (pow_mem hh n) hk) using 1; ring⟩
  | neg x _ hx =>
    obtain ⟨n, hn⟩ := hx
    exact ⟨n, by simpa using hn⟩
  | mul x y _ _ hx hy =>
    obtain ⟨n, hn⟩ := hx
    obtain ⟨k, hk⟩ := hy
    exact ⟨n + k, by convert mul_mem hn hk using 1; ring⟩

end PolynomialGenerators_1
open PolynomialGenerators_1

theorem integral_zero_set_of_algebra_tests (h : FiniteAlgebraTests) : IntegralZeroSetBounds := by
  intro K L _ _ _ _ _ _
  refine ⟨exists_finite_vanishing_test_1, fun m Q d k Δ => ⟨family_window_subring_condition Q d k Δ, fun R R' G le _ H => ?_⟩⟩
  have part : ∀ b z, mul H (Set.range fun i => Δ.e i / Δ.u b) z = 0 → z = 0 := fun b z hz => by
    obtain ⟨β, hβ, e⟩ := G.cover b
    have l : ∀ c ∈ Δ.exists_curve_derivation_bound b, gen R {c.φ, c.z} ≤ Δ.ring R b := fun c hc => by
      obtain ⟨e, -, hz, -⟩ := G.exists_chart_for_parameter_fiber b c hc
      exact gen_mono_of_span_le.2 ⟨fun _ => algebra_map_mem_gen_1, Set.pair_subset (e ▸ (G.mem b).2) hz⟩
    have hh : ∀ c ∈ Δ.exists_curve_derivation_bound b, c.val c.h ∈ Δ.ring R b := fun c hc =>
      l c hc (aeval_aeval_mem_subring c fun i j => ((G.exists_chart_for_parameter_fiber b c hc).2.1.coeff i j).2)
    refine polynomial_zero_of_local_lifts (Δ.exists_curve_derivation_bound b).attach (fun c => 1 ⊗ₜ ⟨β c, hβ c⟩) (fun c => 1 ⊗ₜ ⟨_, hh c c.2⟩) ?_ z ?_
    · simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
      rw [← tmul_sum, Algebra.TensorProduct.one_def]
      congr 1
      apply Subtype.ext
      rw [AddSubmonoidClass.coe_finsetSum, OneMemClass.coe_one, ← e, ← Finset.sum_attach (Δ.exists_curve_derivation_bound b)]
      rfl
    · rintro ⟨c, hc⟩ -
      obtain ⟨-, g, -, he, -⟩ := G.exists_chart_for_parameter_fiber b c hc
      obtain ⟨-, -, -, f, f'⟩ := h.coordinate_fiber K L m Q R c g
      exact (kernel_transfer_by_clearing_denominators H (t := {c.φ, c.z, (c.val c.h)⁻¹}) (gen_mono_of_span_le.2 ⟨fun _ => algebra_map_mem_gen_1, Set.range_subset_iff.2 he⟩)
        ⟨_, hh c hc⟩ g.ne (coordinate_mem_generated_field (by simp)) fun y hy => ((f y).1 hy).imp fun _ a => l c hc a).1
        ((tensor_equiv_iff_mul_kernel_trivial H _).1 (f' R' le H)) z hz
  rintro s (rfl | rfl | rfl) <;> rw [tensor_equiv_iff_mul_kernel_trivial H]
  · exact part false
  · exact part true
  · have pair_eq_code_of_equality : Δ.f ≠ 0 := fun e => G.tr (e ▸ isAlgebraic_zero)
    have l : ∀ b, Δ.ring R b ≤ gen R (Set.range fun x : _ × _ => Δ.e x.1 / Δ.u x.2) := fun b =>
      coordinate_condition_of_subfield_le le_rfl (Set.range_subset_iff.2 fun i => ⟨(i, b), rfl⟩)
    refine (kernel_transfer_by_clearing_denominators H (l false) ⟨Δ.f, (G.mem false).2⟩ pair_eq_code_of_equality (l true (G.mem true).2)
      (clear_denominators_of_generators (G.mem false).2 ?_)).2 (part false)
    rintro _ ⟨⟨i, _ | _⟩, rfl⟩
    · exact ⟨0, coordinate_mem_generated_field ⟨i, by simp⟩⟩
    · refine ⟨2, coordinate_mem_generated_field ⟨i, ?_⟩⟩
      change Δ.e i / Δ.η = Δ.f ^ 2 * (Δ.e i / (Δ.η * Δ.f ^ 2))
      rw [← div_div, mul_div_cancel₀ _ (pow_ne_zero 2 pair_eq_code_of_equality)]

end w_arith.UniformTestBounds
