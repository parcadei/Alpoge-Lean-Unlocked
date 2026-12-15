import P.ChainOfInjectiveReindexing_M50399

namespace is_dependent_over_set

open Matrix MvPolynomial ComplexArithmetic.K
namespace MonomialExpansion

variable {n : Type} [Fintype n] [DecidableEq n] {k : Type} [Field k] {r : ℕ} {e : ℚ → k} {θ : auxiliary_index_type n → k}

def witt_pullback (n : Type) [Fintype n] : auxiliary_index_type n →ₗ[ℚ] auxiliary_index_type n →ₗ[ℚ] ℚ := LinearMap.mk₂ ℚ auxiliary_polynomial_substitution_1
  (fun a b c => by simp only [auxiliary_polynomial_substitution_1, Prod.fst_add, Prod.snd_add, add_dotProduct]; ring)
  (fun s a b => by simp only [auxiliary_polynomial_substitution_1, Prod.smul_fst, Prod.smul_snd, smul_dotProduct, smul_eq_mul]; ring)
  (fun a b c => by simp only [auxiliary_polynomial_substitution_1, Prod.fst_add, Prod.snd_add, dotProduct_add]; ring)
  fun s a b => by simp only [auxiliary_polynomial_substitution_1, Prod.smul_fst, Prod.smul_snd, dotProduct_smul, smul_eq_mul]; ring

omit [DecidableEq n] in
theorem auxiliary_substitution_eq_2 (a b : auxiliary_index_type n) : auxiliary_polynomial_substitution_1 a b = witt_pullback n a b := rfl

omit [DecidableEq n] in
theorem witt_pairing_skew (a b : auxiliary_index_type n) : witt_pullback n a b = -witt_pullback n b a := by
  simp only [← auxiliary_substitution_eq_2, auxiliary_polynomial_substitution_1, dotProduct_comm a.1, dotProduct_comm a.2]; ring

def polynomial_index_of_pair (z : (n → ℤ) × (n → ℤ)) : auxiliary_index_type n := (fun i => z.1 i, fun i => z.2 i)

omit [Fintype n] [DecidableEq n] in
theorem mem_lattice_iff_int_pair {l : auxiliary_index_type n} : l ∈ NondegenerateAdjointRepresentation n ↔ ∃ z, l = polynomial_index_of_pair z := by
  simp only [NondegenerateAdjointRepresentation, AddSubgroup.mem_prod, AddSubgroup.mem_pi, Set.mem_univ, true_imp_iff,
    AddSubgroup.mem_zmultiples_iff, zsmul_one]
  constructor
  · rintro ⟨h1, h2⟩
    choose a ha using h1
    choose b hb using h2
    exact ⟨(a, b), Prod.ext (funext fun i => (ha i).symm) (funext fun i => (hb i).symm)⟩
  · rintro ⟨z, rfl⟩
    exact ⟨fun i => ⟨_, rfl⟩, fun i => ⟨_, rfl⟩⟩

omit [Fintype n] [DecidableEq n] in
theorem coordinate_slice_eq_pair_index {m : ℕ} (hm : m ≠ 0) (b : FiniteRelationWitnesses n m) :
    m • exists_coordinate_slice_degree_lt_three b = polynomial_index_of_pair (fun i => b.1 i, fun i => b.2 i) := by
  have : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hm
  ext i <;> simp [exists_coordinate_slice_degree_lt_three, polynomial_index_of_pair] <;> field_simp

omit [Fintype n] [DecidableEq n] in
theorem smul_coordinate_mem {m : ℕ} (hm : m ≠ 0) (b : FiniteRelationWitnesses n m) : m • exists_coordinate_slice_degree_lt_three b ∈ NondegenerateAdjointRepresentation n :=
  mem_lattice_iff_int_pair.2 ⟨_, coordinate_slice_eq_pair_index hm b⟩

omit [Fintype n] [DecidableEq n] in
theorem sum_squares_mem_pow {a : auxiliary_index_type n} (h : r • a ∈ NondegenerateAdjointRepresentation n) : r ^ 2 • a ∈ NondegenerateAdjointRepresentation n := by
  rw [sq, mul_smul]
  exact nsmul_mem h r

omit [Fintype n] [DecidableEq n] in
theorem exists_slice_modulo {m : ℕ} (hm : m ≠ 0) {z : (n → ℤ) × (n → ℤ)} {β : auxiliary_index_type n} (h : m • β = polynomial_index_of_pair z) :
    ∃ b : FiniteRelationWitnesses n m, β - exists_coordinate_slice_degree_lt_three b ∈ NondegenerateAdjointRepresentation n ∧ ∀ i, ((b.1 i : ℕ) : ℤ) = z.1 i % m ∧
      ((b.2 i : ℕ) : ℤ) = z.2 i % m := by
  have m0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hm
  have m1 : (0 : ℤ) < m := by omega
  let f : ℤ → Fin m := fun a => ⟨(a % m).toNat, by have := Int.emod_lt_of_pos a m1; omega⟩
  have hf : ∀ a, ((f a : ℕ) : ℤ) = a % m := fun a => Int.toNat_of_nonneg (Int.emod_nonneg _ m1.ne')
  have k : ∀ (a : ℤ) (x : ℚ), m * x = a → x - ((f a : ℕ) : ℚ) / m = (a / m : ℤ) := fun a x h => by
    have := congrArg (Int.cast : ℤ → ℚ) ((congrArg (· + m * (a / m)) (hf a)).trans
      (Int.emod_add_mul_ediv a m))
    push_cast at this
    field_simp
    linear_combination h - this
  refine ⟨(fun i => f (z.1 i), fun i => f (z.2 i)), mem_lattice_iff_int_pair.2
    ⟨(fun i => z.1 i / m, fun i => z.2 i / m), ?_⟩, fun i => ⟨hf _, hf _⟩⟩
  ext i
  · exact k _ _ (by simpa [polynomial_index_of_pair] using congrFun (congrArg Prod.fst h) i)
  · exact k _ _ (by simpa [polynomial_index_of_pair] using congrFun (congrArg Prod.snd h) i)

def T (e : ℚ → k) (θ : auxiliary_index_type n → k) (A β : auxiliary_index_type n) : k := e (auxiliary_polynomial_substitution_1 β A) * θ (A + β)

variable (h : EvenThetaCharacter r e θ)
include h

theorem aeval_sum_eq_zero_iff_coeff : e 0 = 1 := by
  have := h.add 1 0
  rw [add_zero, h.one] at this
  linear_combination this

theorem affine_derivative_ne_zero (t : ℚ) : e t ≠ 0 :=
  left_ne_zero_of_mul_eq_one ((h.add t (-t)).symm.trans (by rw [add_neg_cancel, aeval_sum_eq_zero_iff_coeff h]))

theorem prod_character_eq_character_sum_1 {J : Type} (s : Finset J) (f : J → ℚ) : ∏ j ∈ s, e (f j) = e (∑ j ∈ s, f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [aeval_sum_eq_zero_iff_coeff h]
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, h.add, ih]

theorem character_double_eq_one (z : ℤ) : e (2 * z) = 1 := by
  have h2 : e 2 = 1 := by rw [← one_add_one_eq_two, h.add, h.one]; ring
  induction z with
  | zero => simp [aeval_sum_eq_zero_iff_coeff h]
  | succ i ih =>
    rw [Int.cast_add, Int.cast_one, mul_add, mul_one, h.add, ih, h2, mul_one]
  | pred i ih =>
    have := h.add (2 * ((-i - 1 : ℤ) : ℚ)) 2
    rw [h2, mul_one, show 2 * ((-i - 1 : ℤ) : ℚ) + 2 = 2 * ((-i : ℤ) : ℚ) by push_cast; ring] at this
    rw [← this, ih]

theorem simultaneous_neg_invariant (A β : auxiliary_index_type n) : T e θ (-A) (-β) = T e θ A β := by
  rw [T, T, ← neg_add, h.even, auxiliary_substitution_eq_2, auxiliary_substitution_eq_2]
  simp

theorem term_eq_zero_of_ge (β : auxiliary_index_type n) : T e θ 0 β = θ β := by
  rw [T, auxiliary_substitution_eq_2, map_zero, aeval_sum_eq_zero_iff_coeff h, zero_add, one_mul]

theorem exists_proportional_adjoint_tensor {β β' : auxiliary_index_type n} (hl : β - β' ∈ NondegenerateAdjointRepresentation n) :
    ∃ u, u ≠ 0 ∧ ∀ A, T e θ A β = u * T e θ A β' := by
  obtain ⟨l, rfl⟩ : ∃ l, β = β' + l := ⟨β - β', by abel⟩
  rw [add_sub_cancel_left] at hl
  refine ⟨e (l.1 ⬝ᵥ l.2 + auxiliary_polynomial_substitution_1 β' l), affine_derivative_ne_zero h _, fun A => ?_⟩
  rw [T, T, ← add_assoc, h.eve_101 _ l hl, ← mul_assoc, ← mul_assoc, ← h.add, ← h.add]
  simp only [auxiliary_substitution_eq_2, map_add, LinearMap.add_apply, witt_pairing_skew l A]
  congr 2
  ring

theorem riemann_theta_addition (hr : r ≠ 0) (h₀ : (r : k) ≠ 0) {J : Type} [Fintype J] (blo_104 : Fintype.card J = 2 * r)
    (β : J → auxiliary_index_type n) (h₁ : ∀ j, r ^ 2 • β j ∈ NondegenerateAdjointRepresentation n) (h₂ : r • ∑ j, β j ∈ NondegenerateAdjointRepresentation n) :
    ∃ (κ : FiniteRelationWitnesses n r → k) (ι : FiniteRelationWitnesses n r → J → FiniteRelationWitnesses n (r ^ 2)), ∀ (A : J → auxiliary_index_type n) (B : auxiliary_index_type n),
      ∑ j, A j = r • B → ∏ j, T e θ (A j) (β j) = ∑ b, κ b * ∏ j, T e θ (A j - B) (exists_coordinate_slice_degree_lt_three (ι b j)) := by
  have tendsto_inv_pow_at_top_zero : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hr
  obtain ⟨c, hc⟩ := h.exists_shift_norm_prod_ge
  obtain ⟨δ, hδ⟩ : ∃ δ, ∑ j, β j = r • δ := ⟨(r : ℚ)⁻¹ • ∑ j, β j, by
    rw [← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ tendsto_inv_pow_at_top_zero]⟩
  have : ∀ (b : FiniteRelationWitnesses n r) j, ∃ i : FiniteRelationWitnesses n (r ^ 2), ∃ u, ∀ A,
      T e θ A (β j - δ + exists_coordinate_slice_degree_lt_three b) = u * T e θ A (exists_coordinate_slice_degree_lt_three i) := fun b j => by
    obtain ⟨z, hz⟩ := mem_lattice_iff_int_pair.1 (show r ^ 2 • (β j - δ + exists_coordinate_slice_degree_lt_three b) ∈ NondegenerateAdjointRepresentation n by
      rw [smul_add, smul_sub]
      exact add_mem (sub_mem (h₁ j) (by rwa [sq, mul_smul, ← hδ])) (sum_squares_mem_pow (smul_coordinate_mem hr b)))
    obtain ⟨i, h1, -⟩ := exists_slice_modulo (pow_ne_zero 2 hr) hz
    obtain ⟨u, -, hu⟩ := exists_proportional_adjoint_tensor h h1
    exact ⟨i, u, hu⟩
  choose ι u hu using this
  refine ⟨fun b => ((r : k) ^ Fintype.card n)⁻¹ * e (c b - auxiliary_polynomial_substitution_1 (exists_coordinate_slice_degree_lt_three b) (r • δ)) * ∏ j, u b j, ι,
    fun A B hA => ?_⟩
  let q := (Fintype.equivFinOfCardEq blo_104).symm
  have s1 : ∀ (A : J → auxiliary_index_type n) B, ∑ j, A j = r • B → ∑ j, (A j - B) = -(r • B) := fun A B h => by
    rw [Finset.sum_sub_distrib, h, Finset.sum_const, Finset.card_univ, blo_104]
    module
  have s2 : ∑ j, (A j - B + (β j - δ)) = -(r • (B + δ)) := by
    rw [Finset.sum_add_distrib, s1 A B hA, s1 β δ hδ]
    module
  have e1 := hc fun i => A (q i) - B + (β (q i) - δ)
  rw [q.sum_comp fun j => A j - B + (β j - δ), s2] at e1
  rw [q.prod_comp fun j => θ (A j - B + (β j - δ) - (r : ℚ)⁻¹ • -(r • (B + δ)))] at e1
  simp only [fun b => q.prod_comp fun j => θ (A j - B + (β j - δ) + exists_coordinate_slice_degree_lt_three (m := r) b)] at e1
  have e2 : ∀ j, A j - B + (β j - δ) - (r : ℚ)⁻¹ • -(r • (B + δ)) = A j + β j := fun j => by
    rw [smul_neg, ← Nat.cast_smul_eq_nsmul ℚ, inv_smul_smul₀ tendsto_inv_pow_at_top_zero]
    abel
  simp only [e2] at e1
  simp only [T, Finset.prod_mul_distrib, prod_character_eq_character_sum_1 h]
  rw [← (inv_mul_eq_iff_eq_mul₀ (pow_ne_zero _ h₀)).2 e1.symm, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have spe_100 := Finset.prod_congr (rfl : (Finset.univ : Finset J) = _) fun j _ => hu b j (A j - B)
  simp only [T, Finset.prod_mul_distrib, prod_character_eq_character_sum_1 h, ← add_assoc] at spe_100
  simp only [← add_assoc, add_sub_assoc'] at spe_100 ⊢
  rw [mul_assoc _ (∏ j, u b j), ← spe_100]
  have finite_prime_condition_of_max_valuation_diff : ∑ j, auxiliary_polynomial_substitution_1 (β j) (A j) + (c b + auxiliary_polynomial_substitution_1 (exists_coordinate_slice_degree_lt_three b) (-(r • (B + δ)))) =
      c b - auxiliary_polynomial_substitution_1 (exists_coordinate_slice_degree_lt_three b) (r • δ) + ∑ j, auxiliary_polynomial_substitution_1 (β j - δ + exists_coordinate_slice_degree_lt_three b) (A j - B) := by
    simp only [auxiliary_substitution_eq_2, map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, ← map_sum, ← LinearMap.sum_apply, hA, hδ,
      map_neg, map_nsmul, LinearMap.smul_apply, Finset.sum_const, Finset.card_univ, blo_104]
    simp only [nsmul_eq_mul]
    push_cast
    ring
  rw [mul_left_comm, ← mul_assoc (e _), ← h.add, finite_prime_condition_of_max_valuation_diff, h.add]
  ring

end MonomialExpansion

open MonomialExpansion
variable {k : Type} [Field k] {r : ℕ} {e : ℚ → k} {θ : auxiliary_index_type (Fin 2) → k}
end is_dependent_over_set
