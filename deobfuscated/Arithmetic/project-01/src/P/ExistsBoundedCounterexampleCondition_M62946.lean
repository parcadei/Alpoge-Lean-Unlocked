import P.Core_M98206
import P.CoefficientDegreeCondition_M05632
import P.SumPullbackEqOfBilinearFormEq_M58490
import P.DerivationResidueSet_M93614
import P.PrimeFieldElementCondition_M46760
import P.AbsNormSpanNatCast_M27523
import P.MemRangeOfFiniteAutomorphismOrbit_M11823
import P.ExistsAlgClosedValuationExtension_M76893
import P.SubstitutionAdditionLaw_M29070
import P.ExistsBoundedReductionOfLocalBounds_M65448
import P.ExistsBoundedCounterexampleCondition_M53868

set_option linter.unusedSectionVars false
open Module Matrix ComplexArithmetic.K is_dependent_over_set int_106
noncomputable section
namespace finite_place_sum.K

variable {n : Type} [Fintype n] [DecidableEq n] {k : Type} [Field k] {g r : ℕ} {E : ℚ → k}
  {θ θ' : auxiliary_index_type n → k} {a a' b b' : auxiliary_index_type n}
open is_dependent_over_set.MonomialExpansion

theorem exists_character_of_nonvanishing_translates {G : Type} [AddCommGroup G] {z z' : G → k} {w : k}
    (H : ∀ a b c d γ, a + b + c + d = 2 • γ → z a * z b * z c * z d = w * (z' a * z' b * z' c * z' d))
    (s : ∀ β, ∃ γ, z (β + 2 • γ) ≠ 0) : ∃ (c : k) (χ : G → k), c ≠ 0 ∧ χ 0 = 1 ∧
      (∀ x y, χ (x + y) = χ x * χ y) ∧ (∀ x, χ x ^ 2 = 1) ∧ ∀ β, z β = c * χ β * z' β := by
  choose γ s using s
  have e := fun β => H _ _ _ _ (2 • (β + 2 • γ β)) (show β + 2 • γ β + (β + 2 • γ β) + (β + 2 • γ β) +
    (β + 2 • γ β) = _ by module)
  have s' : ∀ β, z' (β + 2 • γ β) ≠ 0 := fun β o => by simpa [o, s β] using e β
  obtain ⟨ρ, r⟩ : ∃ ρ : G → k, ∀ β, z (β + 2 • γ β) = ρ β * z' (β + 2 • γ β) :=
    ⟨_, fun β => (div_mul_cancel₀ _ (s' β)).symm⟩
  have r₀ : ∀ β, ρ β ≠ 0 := fun β => left_ne_zero_of_mul (r β ▸ s β)
  have q : ∀ a b c d δ, a + b + c + d = 2 • δ → ρ a * ρ b * ρ c * ρ d = w := fun a b c d δ u => by
    have := H _ _ _ _ (δ + γ a + γ b + γ c + γ d) (show a + 2 • γ a + (b + 2 • γ b) + (c + 2 • γ c) +
      (d + 2 • γ d) = _ by linear_combination (norm := module) u)
    simp only [r] at this
    refine mul_right_cancel₀ (mul_ne_zero (mul_ne_zero (mul_ne_zero (s' a) (s' b)) (s' c)) (s' d)) ?_
    linear_combination this
  have o := r₀ 0
  refine ⟨ρ 0, fun x => ρ x / ρ 0, o, div_self o, fun x y => ?_, fun x => ?_, fun β => ?_⟩
  · field_simp
    refine mul_right_cancel₀ (mul_ne_zero (r₀ (x + y)) o) ?_
    linear_combination q (x + y) (x + y) 0 0 (x + y) (by module) - q x y (x + y) 0 (x + y) (by module)
  · field_simp
    refine mul_right_cancel₀ (mul_ne_zero o o) ?_
    linear_combination q x x 0 0 x (by module) - q 0 0 0 0 0 (by module)
  · have := H _ _ _ _ (2 • β + 3 • γ β) (show β + 2 • γ β + (β + 2 • γ β) + (β + 2 • γ β) + β = _ by
      module)
    rw [r, ← q β β β β (2 • β) (by module)] at this
    rw [mul_div_cancel₀ _ o]
    refine mul_right_cancel₀ (pow_ne_zero 3 (mul_ne_zero (r₀ β) (s' β))) ?_
    linear_combination this

theorem polynomial_index_of_pair_add (x y : (n → ℤ) × (n → ℤ)) : polynomial_index_of_pair (x + y) = polynomial_index_of_pair x + polynomial_index_of_pair y := by ext i <;> simp [polynomial_index_of_pair]

theorem pair_index_mem (x : (n → ℤ) × (n → ℤ)) : polynomial_index_of_pair x ∈ NondegenerateAdjointRepresentation n := mem_lattice_iff_int_pair.2 ⟨x, rfl⟩

theorem pairing_single_right (l : (n → ℤ) × (n → ℤ)) (i : n) : auxiliary_polynomial_substitution_1 (polynomial_index_of_pair (Pi.single i 1, 0)) (polynomial_index_of_pair l) = l.2 i ∧
    auxiliary_polynomial_substitution_1 (polynomial_index_of_pair (0, Pi.single i 1)) (polynomial_index_of_pair l) = (-l.1 i : ℤ) := by
  simp [auxiliary_polynomial_substitution_1, polynomial_index_of_pair, dotProduct, Pi.single_apply]

theorem quadratic_substitution_pair_identity (h : EvenThetaCharacter 2 E θ) {χ : (n → ℤ) × (n → ℤ) → k} (h₀ : χ 0 = 1)
    (h₁ : ∀ x y, χ (x + y) = χ x * χ y) (h₂ : ∀ x, χ x ^ 2 = 1) :
    ∃ l, ∀ x, χ x = E (auxiliary_polynomial_substitution_1 (polynomial_index_of_pair x) (polynomial_index_of_pair l)) := by
  classical
  let l : (n → ℤ) × (n → ℤ) := (fun i => if χ (0, Pi.single i 1) = 1 then 0 else -1,
    fun i => if χ (Pi.single i 1, 0) = 1 then 0 else 1)
  have ad : ∀ x y, E (auxiliary_polynomial_substitution_1 (polynomial_index_of_pair (x + y)) (polynomial_index_of_pair l)) = E (auxiliary_polynomial_substitution_1 (polynomial_index_of_pair x) (polynomial_index_of_pair l)) * E (auxiliary_polynomial_substitution_1 (polynomial_index_of_pair y) (polynomial_index_of_pair l)) :=
    fun x y => by rw [← h.add, polynomial_index_of_pair_add, auxiliary_substitution_eq_2, auxiliary_substitution_eq_2, auxiliary_substitution_eq_2, map_add, LinearMap.add_apply]
  have z : E (auxiliary_polynomial_substitution_1 (polynomial_index_of_pair 0) (polynomial_index_of_pair l)) = 1 := by simp [auxiliary_polynomial_substitution_1, polynomial_index_of_pair, dotProduct, aeval_sum_eq_zero_iff_coeff h]
  let P : AddSubgroup ((n → ℤ) × (n → ℤ)) :=
    { carrier := {x | χ x = E (auxiliary_polynomial_substitution_1 (polynomial_index_of_pair x) (polynomial_index_of_pair l))}
      zero_mem' := h₀.trans z.symm
      add_mem' := fun {x y} a b => (h₁ x y).trans (by rw [ad, ← a, ← b])
      neg_mem' := fun {x} a => mul_left_cancel₀ (affine_derivative_ne_zero h (auxiliary_polynomial_substitution_1 (polynomial_index_of_pair x) (polynomial_index_of_pair l))) (by
        rw [← ad, ← a, ← h₁, add_neg_cancel, h₀, z]) }
  have u : ∀ x, χ x = E (if χ x = 1 then 0 else 1) := fun x => by
    split_ifs with c
    · rw [c, aeval_sum_eq_zero_iff_coeff h]
    · rw [h.one, (sq_eq_one_iff.1 (h₂ x)).resolve_left c]
  refine ⟨l, fun x => show x ∈ P from ?_⟩
  rw [show x = ∑ i, x.1 i • (Pi.single i 1, 0) + ∑ i, x.2 i • (0, Pi.single i 1) by
    ext j <;> simp [Prod.fst_sum, Prod.snd_sum, Pi.single_apply]]
  refine add_mem (sum_mem fun i _ => zsmul_mem ((u _).trans (congrArg E ?_)) _)
    (sum_mem fun i _ => zsmul_mem ((u _).trans (congrArg E ?_)) _)
  · rw [(pairing_single_right l i).1]
    simp [l]
  · rw [(pairing_single_right l i).2]
    split_ifs with c <;> simp [l, c]

theorem theta_translation_both_arguments (h : EvenThetaCharacter 2 E θ) (A β : auxiliary_index_type n) {l} (hl : l ∈ NondegenerateAdjointRepresentation n) :
    T E θ A (β + l) = E (l.1 ⬝ᵥ l.2 + auxiliary_polynomial_substitution_1 β l) * T E θ A β ∧
      T E θ (A + l) β = E (l.1 ⬝ᵥ l.2 + auxiliary_polynomial_substitution_1 A l) * E (2 * auxiliary_polynomial_substitution_1 β l) * T E θ A β := by
  rw [T, T, T, ← add_assoc, add_right_comm A l, h.eve_101 _ l hl]
  simp only [← mul_assoc, ← h.add, auxiliary_substitution_eq_2, map_add, LinearMap.add_apply, witt_pairing_skew l A]
  constructor <;> congr 2 <;> ring

theorem theta_values_proportional (h : ThetaAdditionLaw E θ) (h' : ThetaAdditionLaw E θ') : IntegralFieldRealization E θ θ' a a' ↔ ∃ c, c ≠ 0 ∧
    ∀ β, 4 • β ∈ NondegenerateAdjointRepresentation n → T E θ (4 • a) β = c * T E θ' (4 • a') β := by
  refine exists_congr fun c => and_congr_right' ?_
  refine ⟨fun e β m => ?_, fun e => funext fun b => e _ (smul_coordinate_mem four_ne_zero b)⟩
  obtain ⟨z, hz⟩ := mem_lattice_iff_int_pair.1 m
  obtain ⟨b, l, -⟩ := exists_slice_modulo four_ne_zero hz
  rw [← add_sub_cancel (exists_coordinate_slice_degree_lt_three b) β, (theta_translation_both_arguments h.affine_map_intertwines _ _ l).1, (theta_translation_both_arguments h'.affine_map_intertwines _ _ l).1, mul_left_comm]
  exact congrArg _ (congrFun e b)

theorem IntegralFieldRealization.exists_root_reflection_matrix : IntegralFieldRealization E θ θ a a := ⟨1, one_ne_zero, (one_smul _ _).symm⟩

theorem IntegralFieldRealization.symm (p : IntegralFieldRealization E θ θ' a a') : IntegralFieldRealization E θ' θ a' a :=
  let ⟨c, u, v⟩ := p
  ⟨(c⁻¹ : k), inv_ne_zero u, by rw [v, inv_smul_smul₀ u]⟩

theorem IntegralFieldRealization.trans {h_arg_7408} (p : IntegralFieldRealization E θ θ' a a') (q : IntegralFieldRealization E θ' h_arg_7408 a' b) : IntegralFieldRealization E θ h_arg_7408 a b :=
  let ⟨c, u, v⟩ := p
  let ⟨d, x, y⟩ := q
  ⟨c * d, mul_ne_zero u x, by rw [v, y, smul_smul]⟩

theorem pow_smul_mem_of_le {i j : ℕ} (h : 2 ^ i • a ∈ NondegenerateAdjointRepresentation n) (l : i ≤ j) : 2 ^ j • a ∈ NondegenerateAdjointRepresentation n := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le l
  rw [pow_add, mul_comm, mul_smul]
  exact nsmul_mem h _

theorem derivation_y_eq.add (h : derivation_y_eq a) (h' : derivation_y_eq b) : derivation_y_eq (a + b) :=
  let ⟨i, u⟩ := h
  let ⟨j, v⟩ := h'
  ⟨i + j, by rw [smul_add]; exact add_mem (pow_smul_mem_of_le u le_self_add) (pow_smul_mem_of_le v le_add_self)⟩

theorem derivation_y_eq.exi_106 (h : derivation_y_eq a) : derivation_y_eq (-a) := h.imp fun _ u => by rw [smul_neg]; exact neg_mem u

theorem derivation_y_eq.smul (h : derivation_y_eq a) (m : ℕ) : derivation_y_eq (m • a) :=
  h.imp fun _ u => by rw [smul_comm]; exact nsmul_mem u m

theorem exists_nonzero_even_translate (h : ThetaAdditionLaw E θ) (s : GermExpressionBound θ) (d : derivation_y_eq a) (x : (n → ℤ) × (n → ℤ)) :
    ∃ y, T E θ a ((4 : ℚ)⁻¹ • polynomial_index_of_pair (x + 2 • y)) ≠ 0 := by
  obtain ⟨b, u, v⟩ := s (a + (4 : ℚ)⁻¹ • polynomial_index_of_pair x) (d.add ⟨2, by
    convert pair_index_mem x using 1
    module⟩)
  obtain ⟨y, hy⟩ := mem_lattice_iff_int_pair.1 u
  refine ⟨y, mul_ne_zero (affine_derivative_ne_zero h.affine_map_intertwines _) ?_⟩
  convert v using 2
  rw [two_smul, polynomial_index_of_pair_add, polynomial_index_of_pair_add, ← hy]
  module

theorem scaled_pair_mem_adjoint_representation (x : (n → ℤ) × (n → ℤ)) : 4 • (4 : ℚ)⁻¹ • polynomial_index_of_pair x ∈ NondegenerateAdjointRepresentation n := by
  convert pair_index_mem x using 1
  module

theorem exists_theta_translation_factor_1 (h : EvenThetaCharacter 2 E θ) (A : auxiliary_index_type n) (l : (n → ℤ) × (n → ℤ)) : ∃ c, c ≠ 0 ∧ ∀ x,
    T E θ (A + 2 • polynomial_index_of_pair l) ((4 : ℚ)⁻¹ • polynomial_index_of_pair x) = c * E (auxiliary_polynomial_substitution_1 (polynomial_index_of_pair x) (polynomial_index_of_pair l)) * T E θ A ((4 : ℚ)⁻¹ • polynomial_index_of_pair x) := by
  refine ⟨_, affine_derivative_ne_zero h ((2 • polynomial_index_of_pair l).1 ⬝ᵥ (2 • polynomial_index_of_pair l).2 + auxiliary_polynomial_substitution_1 A (2 • polynomial_index_of_pair l)), fun x => (theta_translation_both_arguments h _ _ (nsmul_mem (pair_index_mem l) 2)).2.trans ?_⟩
  congr 3
  simp only [auxiliary_substitution_eq_2, map_smul, two_smul, map_add, LinearMap.smul_apply, smul_eq_mul]
  ring

theorem theta_addition_coordinate_comparison (h : ThetaAdditionLaw E θ) (h' : ThetaAdditionLaw E θ') (t : (2 : k) ≠ 0) {c c₀ : k} {x y z w : auxiliary_index_type n}
    (p : ∀ b : FiniteRelationWitnesses n 4, T E θ (4 • (-(2 • a : auxiliary_index_type n))) (exists_coordinate_slice_degree_lt_three b) = c * T E θ' (4 • (-(2 • a' : auxiliary_index_type n))) (exists_coordinate_slice_degree_lt_three b))
    (o : ∀ b : FiniteRelationWitnesses n 4, T E θ 0 (exists_coordinate_slice_degree_lt_three b) = c₀ * T E θ' 0 (exists_coordinate_slice_degree_lt_three b)) (hx : 4 • x ∈ NondegenerateAdjointRepresentation n) (hy : 4 • y ∈ NondegenerateAdjointRepresentation n)
    (hz : 4 • z ∈ NondegenerateAdjointRepresentation n) (hw : 4 • w ∈ NondegenerateAdjointRepresentation n) (q : 2 • (x + y + z + -w) ∈ NondegenerateAdjointRepresentation n) :
    T E θ (4 • a) x * T E θ (4 • a) y * T E θ (4 • a) z * T E θ (4 • a) w = c₀ ^ 3 * c *
      (T E θ' (4 • a') x * T E θ' (4 • a') y * T E θ' (4 • a') z * T E θ' (4 • a') w) := by
  obtain ⟨κ, ι, r⟩ := riemann_theta_addition E ![x, y, z, -w] (fun j => by
    fin_cases j
    exacts [hx, hy, hz, show 4 • -w ∈ _ by rw [smul_neg]; exact neg_mem hw])
    (by rw [Fin.sum_univ_four]; exact q)
  have m : ∀ A : auxiliary_index_type n, ∑ j, ![A, A, A, -A] j = 2 • A := fun A => by
    rw [Fin.sum_univ_four]
    change A + A + A + -A = _
    module
  have g : ∀ A : auxiliary_index_type n, 4 • (-(2 • A : auxiliary_index_type n)) = -(4 • A : auxiliary_index_type n) - 4 • A := fun A => by module
  rw [g, g] at p
  generalize 4 • a = A at p ⊢
  generalize 4 • a' = A' at p ⊢
  have r₁ := r θ h _ _ (m A)
  have r₂ := r θ' h' _ _ (m A')
  simp only [Fin.prod_univ_four, cons_val, simultaneous_neg_invariant h.affine_map_intertwines, simultaneous_neg_invariant h'.affine_map_intertwines, sub_self, p, o] at r₁ r₂
  refine mul_left_cancel₀ (pow_ne_zero (Fintype.card n) t) ?_
  rw [r₁, mul_left_comm, r₂, Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => by ring

variable (h : ThetaAdditionLaw E θ) (h' : ThetaAdditionLaw E θ') (t : (2 : k) ≠ 0) (s : GermExpressionBound θ) (s' : GermExpressionBound θ') (o : IntegralFieldRealization E θ θ' 0 0)
include h t s

theorem IntegralFieldRealization.inj (d : derivation_y_eq a) (p : IntegralFieldRealization E θ θ a 0) : a ∈ NondegenerateAdjointRepresentation n := by
  obtain ⟨j, hj⟩ := d
  induction j generalizing a with
  | zero => simpa using hj
  | succ j ih =>
  obtain ⟨l, hl⟩ := mem_lattice_iff_int_pair.1 (ih (a := a + a) (by
    simpa using IntegralFieldRealization.add h h t s s .exists_root_reflection_matrix ⟨_, hj⟩ ⟨_, hj⟩ p p) (by rwa [← two_smul ℕ, smul_smul]))
  obtain ⟨c, -, p⟩ := (theta_values_proportional h h).1 p
  obtain ⟨d, d₀, q⟩ := exists_theta_translation_factor_1 h.affine_map_intertwines 0 l
  rw [show 4 • a = 0 + 2 • polynomial_index_of_pair l by rw [← hl]; module, smul_zero] at p
  have ev : ∀ x, d * E (auxiliary_polynomial_substitution_1 (polynomial_index_of_pair x) (polynomial_index_of_pair l)) = c := fun x => by
    obtain ⟨y, u⟩ := exists_nonzero_even_translate h s (a := 0) ⟨0, by simp⟩ x
    rw [← mul_right_cancel₀ u ((q _).symm.trans (p _ (scaled_pair_mem_adjoint_representation _))), show auxiliary_polynomial_substitution_1 (polynomial_index_of_pair (x + 2 • y)) (polynomial_index_of_pair l) =
      auxiliary_polynomial_substitution_1 (polynomial_index_of_pair x) (polynomial_index_of_pair l) + 2 * (y.1 ⬝ᵥ l.2 - y.2 ⬝ᵥ l.1 : ℤ) by
        simp [auxiliary_polynomial_substitution_1, polynomial_index_of_pair, dotProduct, add_mul, Finset.sum_add_distrib, mul_sub, Finset.mul_sum, mul_assoc]
        ring, h.affine_map_intertwines.add, character_double_eq_one h.affine_map_intertwines, mul_one]
  have one : ∀ x (z : ℤ), auxiliary_polynomial_substitution_1 (polynomial_index_of_pair x) (polynomial_index_of_pair l) = z → 2 ∣ z := fun x z e => by_contra fun u => by
    have := mul_left_cancel₀ d₀ ((ev x).trans (ev 0).symm)
    obtain ⟨w, rfl⟩ : ∃ w, z = 2 * w + 1 := ⟨z / 2, by omega⟩
    rw [e, show auxiliary_polynomial_substitution_1 (polynomial_index_of_pair 0) (polynomial_index_of_pair l) = 0 by simp [auxiliary_polynomial_substitution_1, polynomial_index_of_pair, dotProduct], aeval_sum_eq_zero_iff_coeff h.affine_map_intertwines] at this
    push_cast at this
    rw [h.affine_map_intertwines.add, character_double_eq_one h.affine_map_intertwines, h.affine_map_intertwines.one] at this
    exact t (by linear_combination -this)
  choose u hu using fun i => one (0, Pi.single i (-1)) (l.1 i) (by
    simp [auxiliary_polynomial_substitution_1, polynomial_index_of_pair, dotProduct, Pi.single_apply])
  choose v wed_100 using fun i => one (Pi.single i 1, 0) (l.2 i) (by
    simp [auxiliary_polynomial_substitution_1, polynomial_index_of_pair, dotProduct, Pi.single_apply])
  refine mem_lattice_iff_int_pair.2 ⟨(u, v), ?_⟩
  ext i
  · have := congrFun (congrArg Prod.fst hl) i
    simp [polynomial_index_of_pair, hu] at this ⊢
    linarith
  · have := congrFun (congrArg Prod.snd hl) i
    simp [polynomial_index_of_pair, wed_100] at this ⊢
    linarith

include h' s' o

theorem IntegralFieldRealization.mat_110 (d : derivation_y_eq a) (p : IntegralFieldRealization E θ θ' (2 • a) (2 • a')) :
    ∃ l, 2 • l ∈ NondegenerateAdjointRepresentation n ∧ IntegralFieldRealization E θ θ' a (a' + l) := by
  obtain ⟨c, -, p⟩ := p.exi_106 h h'
  obtain ⟨c₀, -, o⟩ := o
  obtain ⟨e, χ, e₀, χ₀, χ₁, χ₂, u⟩ := exists_character_of_nonvanishing_translates (w := c₀ ^ 3 * c)
    (z := fun x => T E θ (4 • a) ((4 : ℚ)⁻¹ • polynomial_index_of_pair x)) (z' := fun x => T E θ' (4 • a') ((4 : ℚ)⁻¹ • polynomial_index_of_pair x))
    (fun x y z w γ q => theta_addition_coordinate_comparison h h' t (congrFun p) (fun b => by
      simpa only [exists_homogeneous_polynomial_over_algebra, T, smul_zero, Pi.smul_apply, smul_eq_mul] using congrFun o b) (scaled_pair_mem_adjoint_representation x) (scaled_pair_mem_adjoint_representation y) (scaled_pair_mem_adjoint_representation z) (scaled_pair_mem_adjoint_representation w) (by
      have := congrArg polynomial_index_of_pair q
      rw [two_smul] at this
      simp only [polynomial_index_of_pair_add] at this
      convert sub_mem (pair_index_mem γ) (pair_index_mem w) using 1
      linear_combination (norm := module) (2 : ℚ)⁻¹ • this)) (exists_nonzero_even_translate h s (d.smul 4))
  obtain ⟨l, hl⟩ := quadratic_substitution_pair_identity h.affine_map_intertwines χ₀ χ₁ χ₂
  obtain ⟨f, f₀, q⟩ := exists_theta_translation_factor_1 h'.affine_map_intertwines (4 • a') l
  refine ⟨(2 : ℚ)⁻¹ • polynomial_index_of_pair l, by
    rw [show 2 • (2 : ℚ)⁻¹ • polynomial_index_of_pair l = polynomial_index_of_pair l by module]; exact pair_index_mem l, (theta_values_proportional h h').2
    ⟨e / f, div_ne_zero e₀ f₀, fun β m => ?_⟩⟩
  obtain ⟨x, hx⟩ := mem_lattice_iff_int_pair.1 m
  obtain rfl : β = (4 : ℚ)⁻¹ • polynomial_index_of_pair x := by rw [← hx]; module
  rw [show 4 • (a' + (2 : ℚ)⁻¹ • polynomial_index_of_pair l) = 4 • a' + 2 • polynomial_index_of_pair l by module, q, ← hl]
  refine (u x).trans ?_
  field_simp

theorem exists_nondegenerate_integral_realization (j : ℕ) : ∀ a : auxiliary_index_type n, 2 ^ j • a ∈ NondegenerateAdjointRepresentation n → ∃ a', 2 ^ j • a' ∈ NondegenerateAdjointRepresentation n ∧ IntegralFieldRealization E θ θ' a a' := by
  induction j with
  | zero => exact fun a m => ⟨0, by simp, o.eve_101 h h' (by simpa using m) (by simp)⟩
  | succ j ih =>
    intro a m
    obtain ⟨b, u, v⟩ := ih (2 • a) (by rwa [smul_smul])
    obtain ⟨b, rfl⟩ : ∃ b', b = 2 • b' := ⟨(2 : ℚ)⁻¹ • b, by module⟩
    obtain ⟨l, x, y⟩ := IntegralFieldRealization.mat_110 h h' t s s' o ⟨_, m⟩ v
    refine ⟨_, ?_, y⟩
    rw [pow_succ, mul_smul, smul_add, smul_add]
    exact add_mem u (nsmul_mem x _)

theorem sub_mem_of_integral_realizations (d : derivation_y_eq a) (d' : derivation_y_eq a') (d'' : derivation_y_eq b') (p : IntegralFieldRealization E θ θ' a a') (q : IntegralFieldRealization E θ θ' a b') :
    a' - b' ∈ NondegenerateAdjointRepresentation n := by
  have := IntegralFieldRealization.add h h' t s s' o d d.exi_106 p (q.exi_106 h h')
  rw [add_neg_cancel] at this
  rw [sub_eq_add_neg]
  exact (this.symm.trans o).inj h' t s' (d'.add d''.exi_106)

theorem exists_integral_realization (j : ℕ) : ∃ A : Matrix (n ⊕ n) (n ⊕ n) ℤ, ∀ a : auxiliary_index_type n, 2 ^ j • a ∈ NondegenerateAdjointRepresentation n →
    2 ^ j • minpoly_eq_of_monic_irreducible A a ∈ NondegenerateAdjointRepresentation n ∧ IntegralFieldRealization E θ θ' a (minpoly_eq_of_monic_irreducible A a) := by
  let Γ : AddSubgroup (auxiliary_index_type n × auxiliary_index_type n) :=
    { carrier := {x | 2 ^ j • x.1 ∈ NondegenerateAdjointRepresentation n ∧ 2 ^ j • x.2 ∈ NondegenerateAdjointRepresentation n ∧ IntegralFieldRealization E θ θ' x.1 x.2}
      zero_mem' := ⟨by simp, by simp, o⟩
      add_mem' := fun u v => ⟨by simpa using add_mem u.1 v.1, by simpa using add_mem u.2.1 v.2.1,
        IntegralFieldRealization.add h h' t s s' o ⟨_, u.1⟩ ⟨_, v.1⟩ u.2.2 v.2.2⟩
      neg_mem' := fun u => ⟨by simpa using u.1, by simpa using u.2.1, u.2.2.exi_106 h h'⟩ }
  let ε : n ⊕ n → (n → ℤ) × (n → ℤ) := Sum.elim (fun i => (Pi.single i 1, 0)) fun i => (0, Pi.single i 1)
  have exists_monic_division_degree_bound : ∀ {a : auxiliary_index_type n}, 2 ^ j • a ∈ NondegenerateAdjointRepresentation n ↔ ∃ x, a = ((2 : ℚ) ^ j)⁻¹ • polynomial_index_of_pair x := fun {a} =>
    mem_lattice_iff_int_pair.trans (exists_congr fun x => by
      rw [eq_inv_smul_iff₀ (by positivity), ← Nat.cast_smul_eq_nsmul ℚ, Nat.cast_pow, Nat.cast_ofNat])
  choose b b₁ b₂ using fun i => exists_nondegenerate_integral_realization h h' t s s' o j _ (exists_monic_division_degree_bound.2 ⟨ε i, rfl⟩)
  choose z hz using fun i => exists_monic_division_degree_bound.1 (b₁ i)
  refine ⟨of fun i i' => Sum.elim (z i').1 (z i').2 i, fun a m => ?_⟩
  obtain ⟨x, rfl⟩ := exists_monic_division_degree_bound.1 m
  have := Γ.sum_mem (t := Finset.univ) fun i _ => Γ.zsmul_mem
    (x := (((2 : ℚ) ^ j)⁻¹ • polynomial_index_of_pair (ε i), b i)) ⟨exists_monic_division_degree_bound.2 ⟨_, rfl⟩, b₁ i, b₂ i⟩ (Sum.elim x.1 x.2 i)
  refine And.right (show (_, _) ∈ Γ from ?_)
  convert this using 1
  ext i <;> simp [Prod.fst_sum, Prod.snd_sum, polynomial_index_of_pair, ε, minpoly_eq_of_monic_irreducible, hz, mulVec, dotProduct, Pi.single_apply,
    mul_comm, mul_left_comm, mul_assoc]

theorem eq_of_coefficient_map_eq (j : ℕ) : ∃ A B : Matrix (n ⊕ n) (n ⊕ n) ℤ, ∀ a : auxiliary_index_type n, 2 ^ j • a ∈ NondegenerateAdjointRepresentation n →
    minpoly_eq_of_monic_irreducible B (minpoly_eq_of_monic_irreducible A a) - a ∈ NondegenerateAdjointRepresentation n ∧ ∀ a', derivation_y_eq a' → (IntegralFieldRealization E θ θ' a a' ↔ a' - minpoly_eq_of_monic_irreducible A a ∈ NondegenerateAdjointRepresentation n) := by
  obtain ⟨A, hA⟩ := exists_integral_realization h h' t s s' o j
  obtain ⟨B, hB⟩ := exists_integral_realization h' h t s' s o.symm j
  refine ⟨A, B, fun a m => ?_⟩
  obtain ⟨u, v⟩ := hA a m
  obtain ⟨x, y⟩ := hB _ u
  exact ⟨sub_mem_of_integral_realizations h' h t s' s o.symm ⟨_, u⟩ ⟨_, x⟩ ⟨_, m⟩ y v.symm, fun a' d =>
    ⟨fun p => sub_mem_of_integral_realizations h h' t s s' o ⟨_, m⟩ d ⟨_, u⟩ p v, fun l => v.eve_101 h h' (by simp) l⟩⟩

end finite_place_sum.K

end
