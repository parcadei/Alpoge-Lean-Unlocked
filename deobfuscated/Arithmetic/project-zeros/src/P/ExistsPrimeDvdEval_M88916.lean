module

public import P.FiniteGroupNormCondition_M55825

@[expose] public section

namespace ExtendedRiemannHypothesis_1

open scoped Classical

open Module


theorem exists_prime_dvd_eval {X : Type*} [Finite X] (R : AddSubgroup (X → ℤ))
    (hmul : ∀ a ∈ R, ∀ b ∈ R, a * b ∈ R) (h1 : (1 : X → ℤ) ∉ R) :
    ∃ (x : X) (p : ℕ), p.Prime ∧ ∀ r ∈ R, (p : ℤ) ∣ r x := by
  by_contra hcon
  push_neg at hcon
  have hx : ∀ x : X, ∃ r ∈ R, r x = 1 := by
    intro x
    obtain ⟨d, hd⟩ := Int.subgroup_cyclic (R.map (Pi.evalAddMonoidHom (fun _ => ℤ) x))
    have hmem : ∀ r ∈ R, ∃ n : ℤ, n • d = r x := by
      intro r hr
      have : r x ∈ R.map (Pi.evalAddMonoidHom (fun _ => ℤ) x) := ⟨r, hr, rfl⟩
      rw [hd] at this
      exact AddSubgroup.mem_closure_singleton.mp this
    have hdmem : d ∈ R.map (Pi.evalAddMonoidHom (fun _ => ℤ) x) := by
      rw [hd]
      exact AddSubgroup.subset_closure rfl
    obtain ⟨tendsto_inv_pow_at_top_zero, hr0, h_arg_2737⟩ := hdmem
    simp only [Pi.evalAddMonoidHom_apply] at h_arg_2737
    by_cases exists_normalized_moment_derivative : d.natAbs = 1
    · rcases Int.natAbs_eq_iff.mp exists_normalized_moment_derivative with h | h
      · exact ⟨tendsto_inv_pow_at_top_zero, hr0, by rw [h_arg_2737, h]; rfl⟩
      · exact ⟨-tendsto_inv_pow_at_top_zero, R.neg_mem hr0, by rw [Pi.neg_apply, h_arg_2737, h]; rfl⟩
    · obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd exists_normalized_moment_derivative
      obtain ⟨r, hr, h_loc_9963⟩ := hcon x p hp
      obtain ⟨n, hn⟩ := hmem r hr
      apply absurd _ h_loc_9963
      rw [← hn, smul_eq_mul]
      exact Dvd.dvd.mul_left (Int.ofNat_dvd_left.mpr hpd) n
  choose r hrR hr1 using hx
  haveI := Fintype.ofFinite X
  have key : ∀ s : Finset X, ∃ t ∈ R, ∏ x ∈ s, (1 - r x) = 1 - t := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨0, R.zero_mem, by simp⟩
    | insert a s ha ih =>
      obtain ⟨t, ht, polynomial_criterion_of_level_bounds⟩ := ih
      refine ⟨r a + t - r a * t, R.sub_mem (R.add_mem (hrR a) ht) (hmul _ (hrR a) _ ht), ?_⟩
      rw [Finset.prod_insert ha, polynomial_criterion_of_level_bounds]
      ring
  obtain ⟨t, ht, polynomial_criterion_of_level_bounds⟩ := key Finset.univ
  have h0 : ∏ x ∈ Finset.univ, (1 - r x) = 0 := by
    funext y
    rw [Finset.prod_apply]
    exact Finset.prod_eq_zero (Finset.mem_univ y) (by simp [hr1 y])
  have : t = 1 := by
    rw [h0] at polynomial_criterion_of_level_bounds
    linear_combination polynomial_criterion_of_level_bounds
  exact h1 (this ▸ ht)

end ExtendedRiemannHypothesis_1
