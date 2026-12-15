module

public import P.RationalMatrixAlgebraConditions_M09698

@[expose] public section

open scoped BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.Filter.LogarithmicResidueSums

open com_125 Ari_102

def polynomial_matrix_induction_step (n j : ℕ) (p : ZMod (2 ^ n) × ZMod (2 ^ (j - n))) : ZMod (2 ^ j) :=
  ((p.1.val + 2 ^ n * p.2.val : ℕ) : ZMod (2 ^ j))

theorem val_combine_digits {n j : ℕ} (hnj : n ≤ j) (p : ZMod (2 ^ n) × ZMod (2 ^ (j - n))) :
    (polynomial_matrix_induction_step n j p).val = p.1.val + 2 ^ n * p.2.val := by
  have h1 : p.1.val < 2 ^ n := ZMod.val_lt _
  have h2 : p.2.val + 1 ≤ 2 ^ (j - n) := ZMod.val_lt _
  have h3 : 2 ^ n * 2 ^ (j - n) = 2 ^ j := by rw [← pow_add, Nat.add_sub_cancel' hnj]
  have hlt : p.1.val + 2 ^ n * p.2.val < 2 ^ j := by
    calc p.1.val + 2 ^ n * p.2.val < 2 ^ n + 2 ^ n * p.2.val := Nat.add_lt_add_right h1 _
      _ = 2 ^ n * (p.2.val + 1) := by ring
      _ ≤ 2 ^ n * 2 ^ (j - n) := Nat.mul_le_mul_left _ h2
      _ = 2 ^ j := h3
  unfold polynomial_matrix_induction_step
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]

theorem injective_matrix_induction_step {n j : ℕ} (hnj : n ≤ j) : Function.Injective (polynomial_matrix_induction_step n j) := by
  intro p q h
  have wed_100 := congrArg ZMod.val h
  rw [val_combine_digits hnj, val_combine_digits hnj] at wed_100
  have hP : 0 < 2 ^ n := by positivity
  have h1 : p.1.val = q.1.val := by
    have := congrArg (· % 2 ^ n) wed_100
    simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ZMod.val_lt p.1),
      Nat.mod_eq_of_lt (ZMod.val_lt q.1)] using this
  have h2 : p.2.val = q.2.val := by
    have := congrArg (· / 2 ^ n) wed_100
    simpa [Nat.add_mul_div_left _ _ hP, Nat.div_eq_of_lt (ZMod.val_lt p.1),
      Nat.div_eq_of_lt (ZMod.val_lt q.1)] using this
  exact Prod.ext (ZMod.val_injective _ h1) (ZMod.val_injective _ h2)

theorem polynomial_matrix_step_bijective {n j : ℕ} (hnj : n ≤ j) : Function.Bijective (polynomial_matrix_induction_step n j) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨injective_matrix_induction_step hnj, ?_⟩
  simp only [Fintype.card_prod, ZMod.card]
  rw [← pow_add, Nat.add_sub_cancel' hnj]

abbrev wit_100 (κ m n : ℕ) : Type := NormalizedWeightCoordinates κ m → ZMod (2 ^ n)

abbrev Top (κ m : ℕ) (k : Fin (m + 1) → ℕ) (n : ℕ) : Type := ∀ α : NormalizedWeightCoordinates κ m, ZMod (2 ^ (k α.2 - n))

def subspace_top_equiv {κ m : ℕ} {k : Fin (m + 1) → ℕ} {n : ℕ} (hk : ∀ i, n ≤ k i) :
    wit_100 κ m n × Top κ m k n ≃ has_bounded_valuation_representation (κ := κ) (fun i => 2 ^ k i) :=
  (Equiv.arrowProdEquivProdArrow _ _ _).symm.trans
    (Equiv.piCongrRight fun α : NormalizedWeightCoordinates κ m => Equiv.ofBijective _ (polynomial_matrix_step_bijective (hk α.2)))

theorem matrix_induction_apply {κ m : ℕ} {k : Fin (m + 1) → ℕ} {n : ℕ} (hk : ∀ i, n ≤ k i)
    (p : wit_100 κ m n × Top κ m k n) (α : NormalizedWeightCoordinates κ m) : subspace_top_equiv hk p α = polynomial_matrix_induction_step n (k α.2) (p.1 α, p.2 α) := rfl

def equivariant_polynomial_components {κ m : ℕ} {k : Fin (m + 1) → ℕ} {n : ℕ} (𝓔 : Finset (NormalizedWeightCoordinates κ m → ℤ)) (N : ℕ)
    (p : wit_100 κ m n × Top κ m k n) (x : EquivariantDomainMap 𝓔 N) : wit_100 κ m n × Top κ m k n :=
  (fun α => p.1 α + ((domain_weight_vector 𝓔 N x α : ℤ) : ZMod (2 ^ n)), p.2)

theorem residue_parameterization_bijective {κ m : ℕ} {k : Fin (m + 1) → ℕ} {n : ℕ} (𝓔 : Finset (NormalizedWeightCoordinates κ m → ℤ)) (N : ℕ)
    (x : EquivariantDomainMap 𝓔 N) : Function.Bijective fun p : wit_100 κ m n × Top κ m k n => equivariant_polynomial_components 𝓔 N p x :=
  (Equiv.prodCongr (Equiv.addRight fun α => ((domain_weight_vector 𝓔 N x α : ℤ) : ZMod (2 ^ n)))
    (Equiv.refl (Top κ m k n))).bijective

end ExtendedRiemannHypothesis_1.Filter.LogarithmicResidueSums
