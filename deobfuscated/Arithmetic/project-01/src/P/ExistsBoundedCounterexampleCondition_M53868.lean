import P.Core_M98206
import P.EmbeddingSubstitutionIdentity_M01202
import P.CoefficientDegreeCondition_M05632
import P.SumPullbackEqOfBilinearFormEq_M58490
import P.DerivationResidueSet_M93614
import P.PrimeFieldElementCondition_M46760
import P.AbsNormSpanNatCast_M27523
import P.MemRangeOfFiniteAutomorphismOrbit_M11823
import P.ExistsAlgClosedValuationExtension_M76893
import P.SubstitutionAdditionLaw_M29070
import P.ExistsBoundedReductionOfLocalBounds_M65448
import P.RiemannThetaAddition_M29784
import P.AdmissibleSubobjectAction_M57335

set_option linter.unusedSectionVars false
open Module Matrix ComplexArithmetic.K is_dependent_over_set int_106
noncomputable section
namespace finite_place_sum.K

variable {n : Type} [Fintype n] [DecidableEq n] {k : Type} [Field k] {g r : ℕ} {E : ℚ → k}
  {θ θ' : auxiliary_index_type n → k} {a a' b b' : auxiliary_index_type n}
open is_dependent_over_set.MonomialExpansion

theorem theta_character_translation (E : ℚ → k) {β : auxiliary_index_type n} (h : 4 • β ∈ NondegenerateAdjointRepresentation n) : ∃ (i : FiniteRelationWitnesses n 4) (t : ℚ),
    ∀ θ, EvenThetaCharacter 2 E θ → ∀ A, T E θ A β = E t * T E θ A (exists_coordinate_slice_degree_lt_three i) := by
  obtain ⟨z, hz⟩ := mem_lattice_iff_int_pair.1 h
  obtain ⟨i, hl, -⟩ := exists_slice_modulo four_ne_zero hz
  obtain ⟨l, rfl⟩ : ∃ l, β = exists_coordinate_slice_degree_lt_three i + l := ⟨β - exists_coordinate_slice_degree_lt_three i, by abel⟩
  rw [add_sub_cancel_left] at hl
  refine ⟨i, l.1 ⬝ᵥ l.2 + auxiliary_polynomial_substitution_1 (exists_coordinate_slice_degree_lt_three i) l, fun θ h A => ?_⟩
  rw [T, T, ← add_assoc, h.eve_101 _ l hl, ← mul_assoc, ← mul_assoc, ← h.add, ← h.add]
  simp only [auxiliary_substitution_eq_2, map_add, LinearMap.add_apply, witt_pairing_skew l A]
  congr 2
  ring

theorem quadruple_mem_of_double_mem {β : auxiliary_index_type n} (h : 2 • β ∈ NondegenerateAdjointRepresentation n) : 4 • β ∈ NondegenerateAdjointRepresentation n := sum_squares_mem_pow h

theorem theta_fourfold_proportional (h : EvenThetaCharacter 2 E θ) (h' : EvenThetaCharacter 2 E θ') {c : k} (p : exists_homogeneous_polynomial_over_algebra 4 E θ a = c • exists_homogeneous_polynomial_over_algebra 4 E θ' a')
    {β : auxiliary_index_type n} (m : 4 • β ∈ NondegenerateAdjointRepresentation n) : T E θ (4 • a) β = c * T E θ' (4 • a') β := by
  obtain ⟨i, t, e⟩ := theta_character_translation E m
  rw [e θ h, e θ' h', show T E θ (4 • a) (exists_coordinate_slice_degree_lt_three i) = c * T E θ' (4 • a') (exists_coordinate_slice_degree_lt_three i) from congrFun p i]
  ring

theorem derivation_condition_add_sub_fourfold (d : derivation_y_eq a) (d' : derivation_y_eq b) : derivation_y_eq (a + b) ∧ derivation_y_eq (a - b) ∧ derivation_y_eq (4 • a) := by
  obtain ⟨i, p⟩ := d
  obtain ⟨j, q⟩ := d'
  have p' : 2 ^ (i + j) • a ∈ NondegenerateAdjointRepresentation n := by rw [add_comm, pow_add, mul_smul]; exact nsmul_mem p _
  have q' : 2 ^ (i + j) • b ∈ NondegenerateAdjointRepresentation n := by rw [pow_add, mul_smul]; exact nsmul_mem q _
  exact ⟨⟨_, by rw [smul_add]; exact add_mem p' q'⟩, ⟨_, by rw [smul_sub]; exact sub_mem p' q'⟩,
    i, by rw [smul_comm]; exact nsmul_mem p 4⟩

theorem exists_nonzero_homogeneous_coordinate (h : EvenThetaCharacter 2 E θ) (s : GermExpressionBound θ) (d : derivation_y_eq a) : ∃ i, exists_homogeneous_polynomial_over_algebra 4 E θ a i ≠ 0 := by
  obtain ⟨b, b₁, b₂⟩ := s _ (derivation_condition_add_sub_fourfold d d).2.2
  obtain ⟨i, t, e⟩ := theta_character_translation E (quadruple_mem_of_double_mem b₁)
  exact ⟨i, right_ne_zero_of_mul ((e θ h (4 • a)).symm.trans_ne (mul_ne_zero (affine_derivative_ne_zero h _) b₂))⟩

theorem riemann_theta_addition (E : ℚ → k) (β : Fin 4 → auxiliary_index_type n) (h₁ : ∀ j, 4 • β j ∈ NondegenerateAdjointRepresentation n) (h₂ : 2 • ∑ j, β j ∈ NondegenerateAdjointRepresentation n) :
    ∃ (κ : FiniteRelationWitnesses n 2 → k) (ι : FiniteRelationWitnesses n 2 → Fin 4 → FiniteRelationWitnesses n 4), ∀ θ, ThetaAdditionLaw E θ → ∀ (A : Fin 4 → auxiliary_index_type n) (B : auxiliary_index_type n),
      ∑ j, A j = 2 • B → 2 ^ Fintype.card n * ∏ j, T E θ (A j) (β j) =
        ∑ b, κ b * ∏ j, T E θ (A j - B) (exists_coordinate_slice_degree_lt_three (ι b j)) := by
  obtain ⟨δ, hδ⟩ : ∃ δ, ∑ j, β j = 2 • δ := ⟨(2 : ℚ)⁻¹ • ∑ j, β j, by module⟩
  choose ι u hu using fun (b : FiniteRelationWitnesses n 2) j => theta_character_translation E (β := β j - δ + exists_coordinate_slice_degree_lt_three b) (by
    rw [smul_add, smul_sub]
    exact add_mem (sub_mem (h₁ j) (by rwa [show 4 • δ = 2 • 2 • δ by module, ← hδ]))
      (quadruple_mem_of_double_mem (smul_coordinate_mem two_ne_zero b)))
  refine ⟨fun b => E (-auxiliary_polynomial_substitution_1 (exists_coordinate_slice_degree_lt_three b) (2 • δ)) * ∏ j, E (u b j), ι, fun θ R A B hA => ?_⟩
  have h := R.affine_map_intertwines
  have s1 : ∀ (A : Fin 4 → auxiliary_index_type n) B, ∑ j, A j = 2 • B → ∑ j, (A j - B) = -(2 • B) := fun A B h => by
    rw [Finset.sum_sub_distrib, h, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    module
  have s2 : ∑ j, (A j - B + (β j - δ)) = -(2 • (B + δ)) := by
    rw [Finset.sum_add_distrib, s1 A B hA, s1 β δ hδ]
    module
  have e1 := R.exists_shift_norm_prod_ge fun i => A i - B + (β i - δ)
  rw [s2] at e1
  have e2 : ∀ j, A j - B + (β j - δ) - (2 : ℚ)⁻¹ • -(2 • (B + δ)) = A j + β j := fun j => by module
  simp only [e2] at e1
  simp only [T, Finset.prod_mul_distrib]
  rw [mul_left_comm, e1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have spe_100 := Finset.prod_congr (rfl : (Finset.univ : Finset (Fin 4)) = _)
    fun j _ => hu b j θ h (A j - B)
  simp only [T, Finset.prod_mul_distrib, ← add_assoc] at spe_100
  simp only [← add_assoc, add_sub_assoc'] at spe_100 ⊢
  rw [mul_assoc _ (∏ j, E (u b j)), ← spe_100]
  have finite_prime_condition_of_max_valuation_diff : ∑ j, auxiliary_polynomial_substitution_1 (β j) (A j) + auxiliary_polynomial_substitution_1 (exists_coordinate_slice_degree_lt_three b) (-(2 • (B + δ))) =
      -auxiliary_polynomial_substitution_1 (exists_coordinate_slice_degree_lt_three b) (2 • δ) + ∑ j, auxiliary_polynomial_substitution_1 (β j - δ + exists_coordinate_slice_degree_lt_three b) (A j - B) := by
    simp only [auxiliary_substitution_eq_2, map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, ← map_sum, ← LinearMap.sum_apply, hA, hδ,
      map_neg, map_nsmul, LinearMap.smul_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    simp only [nsmul_eq_mul]
    push_cast
    ring
  rw [prod_character_eq_character_sum_1 h, prod_character_eq_character_sum_1 h, ← mul_assoc, ← h.add, finite_prime_condition_of_max_valuation_diff, h.add]
  ring

variable (h : ThetaAdditionLaw E θ) (h' : ThetaAdditionLaw E θ') (t : (2 : k) ≠ 0) (s : GermExpressionBound θ) (s' : GermExpressionBound θ') (o : IntegralFieldRealization E θ θ' 0 0)
include h h'

theorem IntegralFieldRealization.exi_106 (p : IntegralFieldRealization E θ θ' a a') : IntegralFieldRealization E θ θ' (-a) (-a') := by
  obtain ⟨c, c₀, p⟩ := p
  refine ⟨c, c₀, funext fun i => ?_⟩
  change T E θ (4 • -a) (exists_coordinate_slice_degree_lt_three i) = c * T E θ' (4 • -a') (exists_coordinate_slice_degree_lt_three i)
  rw [smul_neg, smul_neg, ← neg_neg (exists_coordinate_slice_degree_lt_three i), simultaneous_neg_invariant h.affine_map_intertwines, simultaneous_neg_invariant h'.affine_map_intertwines]
  exact theta_fourfold_proportional h.affine_map_intertwines h'.affine_map_intertwines p (smul_neg 4 (exists_coordinate_slice_degree_lt_three i) ▸ neg_mem (smul_coordinate_mem four_ne_zero i))

theorem IntegralFieldRealization.eve_101 (p : IntegralFieldRealization E θ θ' a a') (l : b - a ∈ NondegenerateAdjointRepresentation n) (l' : b' - a' ∈ NondegenerateAdjointRepresentation n) : IntegralFieldRealization E θ θ' b b' := by
  obtain ⟨c, c₀, p⟩ := p
  have e := theta_quartic_substitution h.affine_map_intertwines a l
  have e' := theta_quartic_substitution h'.affine_map_intertwines a' l'
  rw [add_sub_cancel] at e e'
  exact ⟨_, mul_ne_zero (mul_ne_zero (affine_derivative_ne_zero h.affine_map_intertwines _) c₀) (inv_ne_zero (affine_derivative_ne_zero h.affine_map_intertwines _)), by
    rw [e, e', p, smul_smul, smul_smul]
    exact congrArg (· • _) (inv_mul_cancel_right₀ (affine_derivative_ne_zero h.affine_map_intertwines _) _).symm⟩

include t s s' o

theorem IntegralFieldRealization.add (d : derivation_y_eq a) (d' : derivation_y_eq b) (p : IntegralFieldRealization E θ θ' a a') (q : IntegralFieldRealization E θ θ' b b') :
    IntegralFieldRealization E θ θ' (a + b) (a' + b') := by
  obtain ⟨c₁, n₁, p₁⟩ := p.exi_106 h h'
  obtain ⟨c₂, n₂, p₂⟩ := q.exi_106 h h'
  obtain ⟨c₃, n₃, p₃⟩ := q
  obtain ⟨c₀, n₀, p₀⟩ := o
  obtain ⟨j, hj⟩ := exists_nonzero_homogeneous_coordinate h.affine_map_intertwines s (derivation_condition_add_sub_fourfold d d').2.1
  obtain ⟨i₀, hi⟩ := exists_nonzero_homogeneous_coordinate h.affine_map_intertwines s (derivation_condition_add_sub_fourfold d d').1
  have m := fun i : FiniteRelationWitnesses n 4 => smul_coordinate_mem four_ne_zero i
  have key : ∀ i, exists_homogeneous_polynomial_over_algebra 4 E θ (a + b) i * (c₀ ^ 2 * exists_homogeneous_polynomial_over_algebra 4 E θ (a - b) j) =
      c₃ * c₂ * c₁ ^ 2 * exists_homogeneous_polynomial_over_algebra 4 E θ' (a' - b') j * exists_homogeneous_polynomial_over_algebra 4 E θ' (a' + b') i := fun i => by
    obtain ⟨x, x₁, x₂⟩ := s 0 ⟨0, by simp⟩
    have h_mem_1657 : 4 • -(exists_coordinate_slice_degree_lt_three i + exists_coordinate_slice_degree_lt_three j) ∈ NondegenerateAdjointRepresentation n := by
      rw [smul_neg, smul_add]; exact neg_mem (add_mem (m i) (m j))
    obtain ⟨y, y₁, y₂⟩ := s (-(exists_coordinate_slice_degree_lt_three i + exists_coordinate_slice_degree_lt_three j)) ⟨2, h_mem_1657⟩
    rw [zero_add] at x₂
    have my : 4 • (-(exists_coordinate_slice_degree_lt_three i + exists_coordinate_slice_degree_lt_three j) + y) ∈ NondegenerateAdjointRepresentation n := smul_add 4 _ y ▸ add_mem h_mem_1657 (quadruple_mem_of_double_mem y₁)
    obtain ⟨κ, ι, H⟩ := riemann_theta_addition E ![exists_coordinate_slice_degree_lt_three i, exists_coordinate_slice_degree_lt_three j, -(exists_coordinate_slice_degree_lt_three i + exists_coordinate_slice_degree_lt_three j) + y, x]
      (by
        intro l
        fin_cases l
        exacts [m i, m j, my, quadruple_mem_of_double_mem x₁])
      (by
        convert add_mem x₁ y₁ using 1
        simp only [Fin.sum_univ_four, cons_val]
        module)
    have R : ∀ θ, ThetaAdditionLaw E θ → ∀ a b : auxiliary_index_type n, 2 ^ Fintype.card n * (exists_homogeneous_polynomial_over_algebra 4 E θ (a + b) i *
        exists_homogeneous_polynomial_over_algebra 4 E θ (a - b) j * T E θ (4 • 0) (-(exists_coordinate_slice_degree_lt_three i + exists_coordinate_slice_degree_lt_three j) + y) * T E θ (4 • 0) x) =
        ∑ l, κ l * (exists_homogeneous_polynomial_over_algebra 4 E θ b (ι l 0) * exists_homogeneous_polynomial_over_algebra 4 E θ (-b) (ι l 1) * exists_homogeneous_polynomial_over_algebra 4 E θ (-a) (ι l 2) *
          exists_homogeneous_polynomial_over_algebra 4 E θ (-a) (ι l 3)) := fun θ h a b => by
      have := H θ h ![4 • (a + b), 4 • (a - b), 4 • 0, 4 • 0] (4 • a) (by
        simp only [Fin.sum_univ_four, cons_val]
        module)
      simp only [Fin.prod_univ_four, cons_val, show 4 • (a + b) - 4 • a = 4 • b by module,
        show 4 • (a - b) - 4 • a = 4 • -b by module,
        show 4 • (0 : auxiliary_index_type n) - 4 • a = 4 • -a by module] at this
      exact this
    have e := R θ h a b
    have e' := R θ' h' a' b'
    have z₁ := theta_fourfold_proportional h.affine_map_intertwines h'.affine_map_intertwines p₀ my
    have z₂ := theta_fourfold_proportional h.affine_map_intertwines h'.affine_map_intertwines p₀ (quadruple_mem_of_double_mem x₁)
    have w₁ : T E θ' (4 • 0) (-(exists_coordinate_slice_degree_lt_three i + exists_coordinate_slice_degree_lt_three j) + y) ≠ 0 :=
      right_ne_zero_of_mul (z₁.symm.trans_ne (by rwa [smul_zero, term_eq_zero_of_ge h.affine_map_intertwines]))
    have w₂ : T E θ' (4 • 0) x ≠ 0 :=
      right_ne_zero_of_mul (z₂.symm.trans_ne (by rwa [smul_zero, term_eq_zero_of_ge h.affine_map_intertwines]))
    rw [z₁, z₂, p₁, p₂, p₃] at e
    have e₂ := congrArg (c₃ * c₂ * c₁ ^ 2 * ·) e'
    simp only [Finset.mul_sum] at e₂
    have e₃ := e.trans ((Finset.sum_congr rfl fun l _ => by
      simp only [Pi.smul_apply, smul_eq_mul]; ring).trans e₂.symm)
    refine mul_left_cancel₀ (mul_ne_zero (pow_ne_zero (Fintype.card n) t) (mul_ne_zero w₁ w₂)) ?_
    linear_combination e₃
  have w := mul_ne_zero (pow_ne_zero 2 n₀) hj
  refine ⟨c₃ * c₂ * c₁ ^ 2 * exists_homogeneous_polynomial_over_algebra 4 E θ' (a' - b') j / (c₀ ^ 2 * exists_homogeneous_polynomial_over_algebra 4 E θ (a - b) j),
    div_ne_zero (left_ne_zero_of_mul ((key i₀).symm.trans_ne (mul_ne_zero hi w))) w,
    funext fun i => ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, ← key, mul_div_cancel_right₀ _ w]

end finite_place_sum.K

end
