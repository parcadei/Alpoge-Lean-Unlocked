import P.TwistedHolomorphicRepresentation_M92619
import P.ExPowEqImaginaryUnit_M71083

namespace NumberFieldEmbeddings_1

open ComplexArithmetic.K ComplexArithmetic.K.AdjointGeneratingTriple Matrix

variable {g h k j n r s t t' : ℕ} {W : Matrix (Fin h) (Fin h) ℂ} {κ ν ν' : ℂ} {R : Subring ℂ} {x z : V (Fin h)}
  {B B' : V (Fin h) → V (Fin h) → ℝ} {F G : V (Fin h) → ℂ} {v w : V (Fin h) →ₗ[ℝ] V (Fin h)}

namespace period_subring_compatibility

theorem mono {R' : Subring ℂ} (b : period_subring_compatibility r W κ R) (le : R ≤ R') : period_subring_compatibility r W κ R' :=
  ⟨le b.1, fun t => le (b.2.1 t), fun a => have ⟨h₀, h₁, j, h₂, h₃⟩ := b.2.2 a
    ⟨h₀, fun i => le (h₁ i), j, h₂, le h₃⟩⟩

theorem exp_int_mul_sym_mem (b : period_subring_compatibility r W κ R) (hx : IsRat x) (hz : IsRat z) (t : ℤ) : ex (t * sym x z) ∈ R := by
  obtain ⟨q, e⟩ := sym_rat_of_is_rat hx hz
  simpa [e] using b.2.1 (t * q)

theorem weighted_phase_mem (b : period_subring_compatibility r W κ R) (hx : IsRat x) : κ * EvenAutomorphicFunctionConditions W x ∈ R := by
  obtain ⟨a, rfl⟩ := exists_preimage_of_nsmul_kernel hx
  obtain ⟨-, -, c, -⟩ := b.2.2 a
  simpa using (b.2.2 (a - is_dependent_over_set.exists_coordinate_slice_degree_lt_three c)).2.1 c

theorem exists_commuting_lattice_unit (b : period_subring_compatibility r W κ R) (hx : IsRat x) : ∃ l, ∃ u ∈ R, u * (κ * EvenAutomorphicFunctionConditions W (x + torsion_card_le_degree_pow r l)) = 1 := by
  obtain ⟨a, rfl⟩ := exists_preimage_of_nsmul_kernel hx
  obtain ⟨-, -, c, h₀, h₁⟩ := b.2.2 a
  refine ⟨up c, _, h₁, ?_⟩
  rw [torsion_card_le_degree_pow, ← integral_generator_mod_prime, ← coordinate_slice_range_eq, ← reindex_add]
  exact div_mul_cancel₀ _ h₀

theorem period_lattice_membership (b : period_subring_compatibility r W κ R) (k₀ : k ≠ 0) (hx : IsRat x) (l) :
    period_lattice_term W κ k x l ∈ R := by
  have u : IsRat (torsion_card_le_degree_pow k l) := admissible_period_inv_smul (is_rat_lattice_embedding l) k₀
  rw [period_lattice_term, trdeg_of_independent_coordinate_polynomials, mul_left_comm]
  exact R.mul_mem (by simpa using b.exp_int_mul_sym_mem u hx 1) (b.weighted_phase_mem (is_rat_add hx u))

theorem exists_rational_derivation_eigenvalue (b : period_subring_compatibility r W κ R) (hW : Adj_101 W) (k₀ : k ≠ 0) (l) : ∃ u ∈ R, ∃ c : FiniteRelationWitnesses (Fin h) k,
    ∀ z, period_lattice_term W κ k z l = u * period_lattice_term W κ k z (up c) := by
  have := NeZero.mk k₀
  obtain ⟨c, hc⟩ := dist_le_of_rare_residue_error (m := k) l
  obtain ⟨m, hm⟩ := hc 0
  rw [show up (0 : FiniteRelationWitnesses (Fin h) k) = 0 by ext <;> simp [up], zero_add, zero_add] at hm
  have e₁ : torsion_card_le_degree_pow k l = field_range_le_of_ratios_generate c + exists_kernel_vector_or_bounded_multiplier m := by
    rw [torsion_card_le_degree_pow, hm, weierstrass_p_add, period_pair_smul_1, smul_add, integral_generator_mod_prime, Int.cast_natCast, inv_smul_smul₀ (Nat.cast_ne_zero.2 k₀)]
  have e₂ := period_uniformization_comp 1 (field_range_le_of_ratios_generate c) (exists_kernel_vector_or_bounded_multiplier m) (EvenAutomorphicFunctionConditions W)
  rw [hW.lattice_action_eq_sign_smul, valuation_polynomial_smul, ← quadratic_exp_invariant_int_shift, ← inv_smul_eq_iff₀ (ex_pow_succ_ne_zero _)] at e₂
  refine ⟨_, R.mul_mem (b.exp_int_mul_sym_mem (is_rat_lattice_embedding m) (exists_equivariant_coordinate_algebra_1 c) (-1)) (b.2.1 (m.1 ⬝ᵥ m.2 : ℤ)), c, fun z => ?_⟩
  rw [period_lattice_term, period_lattice_term, e₁, ← e₂, torsion_card_le_degree_pow, ← integral_generator_mod_prime]
  simp only [Pi.smul_apply, smul_eq_mul, ex, ← Complex.exp_neg]
  push_cast
  ring_nf

end period_subring_compatibility

end NumberFieldEmbeddings_1
