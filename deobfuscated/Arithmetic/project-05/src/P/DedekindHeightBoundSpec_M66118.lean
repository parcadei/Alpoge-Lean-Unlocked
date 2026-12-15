module
public import P.SeparablePolyBoundOfFieldBound_M28455

@[expose] public section

noncomputable section

namespace Corollaries_1

open NumberField IsDedekindDomain Real Module Polynomial AbcStatement_1

def ramification_height_degree_bound (e H n : ℕ) : ℕ := blowup_step_bound e (e, H + 1, n)

def dedekind_height_bound_3 (e H n : ℕ) : ℕ := height_iteration_bound e (e, H + 1, n)

theorem dedekind_height_bound_spec_1 : polynomial_bounds_spec ramification_height_degree_bound dedekind_height_bound_3 := by
  intro f hf H n hH F _ _ B hB
  have hQ : rational_polynomial_bounds (f.map (Int.castRingHom ℚ)) f.natDegree (H + 1) :=
    ((degree_height_bound_of_int_coeff f hH).mono le_rfl (Nat.le_succ H)).rational_bounds_of_degree_height (Nat.le_add_left 1 H)
  have hk : rational_polynomial_size (f.map (Int.castRingHom ℚ)) ≤ f.natDegree :=
    (separable_invariant_le_nat_degree hf).trans (natDegree_map_le)
  exact polynomial_estimate_of_smaller_epsilon f.natDegree (f.natDegree, H + 1, n) _ hf hk hQ F B hB

theorem field_condition_of_separable_polynomial {D C : ℕ → ℕ → ℕ → ℕ} (h : polynomial_bounds_spec D C) (f : ℤ[X])
    (hf : (f.map (Int.castRingHom ℚ)).Separable) : rational_polynomial_condition_1 (f.map (Int.castRingHom ℚ)) := by
  intro ε hε
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  set H : ℕ := ∑ i ∈ f.support, (f.coeff i).natAbs
  have hH : ∀ i, |f.coeff i| ≤ (H : ℤ) := by
    intro i
    rw [Int.abs_eq_natAbs]
    by_cases hi : i ∈ f.support
    · exact_mod_cast Finset.single_le_sum (f := fun j => (f.coeff j).natAbs) (fun _ _ => Nat.zero_le _) hi
    · simp only [Polynomial.mem_support_iff, not_not] at hi
      simp [hi]
  refine ⟨1 / ((D f.natDegree H n : ℝ) + 1), by positivity, C f.natDegree H n, ?_⟩
  intro F _ _ B hB
  exact polynomial_estimate_mono_exponent hn.le (h f hf H n hH F B hB)

end Corollaries_1
