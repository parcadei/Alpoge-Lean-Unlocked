import Mathlib
import P.NotMemLatticeOfTwoMulNotMem_M35800

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace residue_matrix_condition_6.WeierstrassPolynomials_1.PowerSeriesIdeal

open MvPowerSeries residue_matrix_condition_6.WeierstrassPolynomials_1 residue_matrix_condition_6.WeierstrassPolynomials_1.Z residue_matrix_condition_6.WeierstrassPolynomials_1.MatrixSubspaces_2 residue_matrix_condition_6.WeierstrassPolynomials_1.PolynomialDifferentiation

noncomputable section

def compare_compatible_matrix_images (a b : Fin 4 → ℕ) : GeneratedDegreeBound := ∏ i, definable_exists_coordinates i ^ a i * integer_constraint_entry i ^ b i

def exponent_pair_condition (J : Finset (Fin 4)) (K : ℕ) (a b : Fin 4 → ℕ) : Prop :=
  (∀ i, i ∉ J → a i = 0 ∧ b i = 0) ∧ ∀ i, 2 * a i + 3 * b i ≤ K

def characteristic_locus (J : Finset (Fin 4)) (K : ℕ) : Submodule ℂ GeneratedDegreeBound :=
  Submodule.span ℂ {q | ∃ a b, exponent_pair_condition J K a b ∧ q = compare_compatible_matrix_images a b}

theorem matrix_character_add (a b a' b' : Fin 4 → ℕ) : compare_compatible_matrix_images (a + a') (b + b') = compare_compatible_matrix_images a b * compare_compatible_matrix_images a' b' := by
  rw [compare_compatible_matrix_images, compare_compatible_matrix_images, compare_compatible_matrix_images, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [Pi.add_apply, pow_add]
  ring

theorem monomial_relation_eq_zero : compare_compatible_matrix_images 0 0 = 1 := by
  simp [compare_compatible_matrix_images]

theorem mixed_monomial_single (i : Fin 4) (a b : ℕ) :
    compare_compatible_matrix_images (Pi.single i a) (Pi.single i b) = definable_exists_coordinates i ^ a * integer_constraint_entry i ^ b := by
  rw [compare_compatible_matrix_images, Finset.prod_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · intro h
    exact absurd (Finset.mem_univ i) h

theorem mem_submonoid_of_conjugate_period_lattice {J : Finset (Fin 4)} {K : ℕ} {a b : Fin 4 → ℕ} (h : exponent_pair_condition J K a b) :
    compare_compatible_matrix_images a b ∈ characteristic_locus J K :=
  Submodule.subset_span ⟨a, b, h, rfl⟩

theorem characteristic_locus_mono (J : Finset (Fin 4)) : Monotone (characteristic_locus J) := by
  intro K K' hK
  refine Submodule.span_mono ?_
  rintro q ⟨a, b, ⟨h1, h2⟩, rfl⟩
  exact ⟨a, b, ⟨h1, fun i => (h2 i).trans hK⟩, rfl⟩

theorem mul_mem_characteristic_locus (J : Finset (Fin 4)) (K K' : ℕ) (x y : GeneratedDegreeBound) (hx : x ∈ characteristic_locus J K) (hy : y ∈ characteristic_locus J K') :
    x * y ∈ characteristic_locus J (K + K') := by
  have h := Submodule.mul_mem_mul hx hy
  rw [characteristic_locus, characteristic_locus, Submodule.span_mul_span] at h
  refine Submodule.span_mono ?_ h
  rintro z ⟨x', ⟨a, b, ⟨harnack_imaginary_part, polynomial_differentiation⟩, rfl⟩, y', ⟨a', b', ⟨hb1, hb2⟩, rfl⟩, rfl⟩
  refine ⟨a + a', b + b', ⟨fun i hi => ?_, fun i => ?_⟩, (matrix_character_add a b a' b').symm⟩
  · simp [(harnack_imaginary_part i hi).1, (harnack_imaginary_part i hi).2, (hb1 i hi).1, (hb1 i hi).2]
  · have := polynomial_differentiation i
    have := hb2 i
    simp only [Pi.add_apply]
    omega

theorem one_mem_characteristic_locus (J : Finset (Fin 4)) : (1 : GeneratedDegreeBound) ∈ characteristic_locus J 0 := by
  rw [← monomial_relation_eq_zero]
  exact mem_submonoid_of_conjugate_period_lattice ⟨fun _ _ => ⟨rfl, rfl⟩, fun _ => by simp⟩

theorem constant_mem_character_space (J : Finset (Fin 4)) (K : ℕ) (c : ℂ) : MvPolynomial.C c ∈ characteristic_locus J K := by
  have : MvPolynomial.C c = c • (1 : GeneratedDegreeBound) := by
    rw [MvPolynomial.smul_eq_C_mul, mul_one]
  rw [this]
  exact Submodule.smul_mem _ _ (characteristic_locus_mono J (Nat.zero_le K) (one_mem_characteristic_locus J))

theorem coordinate_mem_characteristic_locus (J : Finset (Fin 4)) (i : Fin 4) (hi : i ∈ J) : definable_exists_coordinates i ∈ characteristic_locus J 2 := by
  have := mixed_monomial_single i 1 0
  rw [pow_one, pow_zero, mul_one] at this
  rw [← this]
  refine mem_submonoid_of_conjugate_period_lattice ⟨fun j hj => ?_, fun j => ?_⟩
  · have : j ≠ i := fun h => hj (h ▸ hi)
    simp [this]
  · by_cases h : j = i
    · subst h; simp
    · simp [h]

theorem integer_constraint_mem_characteristic_locus (J : Finset (Fin 4)) (i : Fin 4) (hi : i ∈ J) : integer_constraint_entry i ∈ characteristic_locus J 3 := by
  have := mixed_monomial_single i 0 1
  rw [pow_one, pow_zero, one_mul] at this
  rw [← this]
  refine mem_submonoid_of_conjugate_period_lattice ⟨fun j hj => ?_, fun j => ?_⟩
  · have : j ≠ i := fun h => hj (h ▸ hi)
    simp [this]
  · by_cases h : j = i
    · subst h; simp
    · simp [h]

theorem pow_mem_characteristic_locus (J : Finset (Fin 4)) (K : ℕ) (x : GeneratedDegreeBound) (hx : x ∈ characteristic_locus J K) :
    ∀ n : ℕ, x ^ n ∈ characteristic_locus J (K * n)
  | 0 => by simpa using one_mem_characteristic_locus J
  | n + 1 => by
    rw [pow_succ, show K * (n + 1) = K * n + K by ring]
    exact mul_mem_characteristic_locus J _ _ _ _ (pow_mem_characteristic_locus J K x hx n) hx

theorem prod_mem_characteristic_locus {α : Type} [DecidableEq α] (J : Finset (Fin 4)) (K : ℕ) (s : Finset α)
    (f : α → GeneratedDegreeBound) (hf : ∀ j ∈ s, f j ∈ characteristic_locus J K) : ∏ j ∈ s, f j ∈ characteristic_locus J (K * s.card) := by
  induction s using Finset.induction_on with
  | empty => simpa using one_mem_characteristic_locus J
  | insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.card_insert_of_notMem hx,
      show K * (s.card + 1) = K + K * s.card by ring]
    exact mul_mem_characteristic_locus J _ _ _ _ (hf x (Finset.mem_insert_self x s))
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

theorem cast_add_mem_lifted_indices (J : Finset (Fin 4)) (i : Fin 4) (h : Fin.castAdd 4 i ∈ lift_paired_indices J) : i ∈ J := by
  obtain ⟨i', hi', h1 | h1⟩ := h
  · have : i = i' := by
      have := congrArg Fin.val h1
      simp at this
      exact Fin.ext this
    exact this ▸ hi'
  · have := congrArg Fin.val h1
    simp at this
    omega

theorem nat_add_mem_lifted_indices (J : Finset (Fin 4)) (i : Fin 4) (h : Fin.natAdd 4 i ∈ lift_paired_indices J) : i ∈ J := by
  obtain ⟨i', hi', h1 | h1⟩ := h
  · have := congrArg Fin.val h1
    simp at this
    omega
  · have : i = i' := by
      have := congrArg Fin.val h1
      simp at this
      exact Fin.ext this
    exact this ▸ hi'

theorem monomial_eq_split_coordinate_product (v : Fin 8 →₀ ℕ) :
    MvPolynomial.monomial v (1 : ℂ) =
      compare_compatible_matrix_images (fun i => v (Fin.castAdd 4 i)) (fun i => v (Fin.natAdd 4 i)) := by
  rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (by simp)]
  show ∏ i : Fin (4 + 4), MvPolynomial.X i ^ v i = _
  rw [Fin.prod_univ_add, compare_compatible_matrix_images, Finset.prod_mul_distrib]
  rfl

theorem mem_characteristic_locus_of_degree (J : Finset (Fin 4)) (d : ℕ) (b : GeneratedDegreeBound)
    (hb : b ∈ MvPolynomial.supported ℂ (lift_paired_indices J)) (hd : b.totalDegree ≤ d) : b ∈ characteristic_locus J (3 * d) := by
  rw [MvPolynomial.as_sum b]
  refine Submodule.sum_mem _ fun v wed_100 => ?_
  rw [show MvPolynomial.monomial v (b.coeff v) =
      b.coeff v • MvPolynomial.monomial v (1 : ℂ) by
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]]
  refine Submodule.smul_mem _ _ ?_
  rw [monomial_eq_split_coordinate_product]
  have h_mem_558 : ∀ k, v k ≠ 0 → k ∈ lift_paired_indices J := by
    intro k hk
    have : k ∈ b.vars := MvPolynomial.mem_vars k |>.mpr ⟨v, wed_100, by simpa using hk⟩
    exact MvPolynomial.mem_supported.mp hb (by simpa using this)
  have hsum : ∀ i, v (Fin.castAdd 4 i) + v (Fin.natAdd 4 i) ≤ d := by
    intro i
    have h1 := MvPolynomial.le_totalDegree wed_100
    rw [Finsupp.sum_fintype _ _ (by simp)] at h1
    have eva_108 : Fin.castAdd 4 i ≠ Fin.natAdd 4 i := by
      intro h
      have := congrArg Fin.val h
      simp at this
    have h2 : v (Fin.castAdd 4 i) + v (Fin.natAdd 4 i) ≤ ∑ k, v k := by
      rw [← Finset.sum_pair eva_108]
      exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    omega
  refine mem_submonoid_of_conjugate_period_lattice ⟨fun i hi => ⟨?_, ?_⟩, fun i => ?_⟩
  · by_contra h
    exact hi (cast_add_mem_lifted_indices J i (h_mem_558 _ h))
  · by_contra h
    exact hi (nat_add_mem_lifted_indices J i (h_mem_558 _ h))
  · have := hsum i
    simp only
    omega

end

end residue_matrix_condition_6.WeierstrassPolynomials_1.PowerSeriesIdeal
