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
import P.ExistsNonzeroHomogeneousSubstitution_M24750
import P.IntegralSeriesOfDerivativeUnit_M09020

set_option linter.unusedSectionVars false
open Matrix ComplexArithmetic.K is_dependent_over_set PlaneCurveParametrizationData int_106 is_dependent_over_set.MonomialExpansion Polynomial
noncomputable section
namespace finite_place_sum.K.BoundedCentralizerWitness

variable {n : Type} [Fintype n] [DecidableEq n] {k : Type}

theorem theta_coefficient_bound_of_unit_shifts [NormedField k] [IsUltrametricDist k] {E : ℚ → k} {θ : auxiliary_index_type n → k} (h : ThetaAdditionLaw E θ) (t : ‖(2 : k)‖ = 1)
    (u : ∀ s, ‖E s‖ = 1) (le : ∀ a, ‖θ a‖ ≤ 1) (s : ∀ a, derivation_y_eq a → ∃ b, 2 • b ∈ NondegenerateAdjointRepresentation n ∧ ‖θ (a + b)‖ = 1)
    (ne : ∀ a, ∃ b : FiniteRelationWitnesses n 4, θ (a + exists_coordinate_slice_degree_lt_three b) ≠ 0) (a : auxiliary_index_type n) : ∃ b : FiniteRelationWitnesses n 4, ‖θ (a + exists_coordinate_slice_degree_lt_three b)‖ = 1 := by
  choose ν hν using fun A => Finite.exists_max fun i : FiniteRelationWitnesses n 4 => ‖θ (A + exists_coordinate_slice_degree_lt_three i)‖
  have homogeneous_relation_matrix (A β) (m : 4 • β ∈ NondegenerateAdjointRepresentation n) : ‖θ (A + β)‖ ≤ ‖θ (A + exists_coordinate_slice_degree_lt_three (ν A))‖ := by
    obtain ⟨i, w, e⟩ := theta_character_translation E m
    simpa [T, u] using (congrArg norm (e θ h.affine_map_intertwines A)).trans_le (by simpa [T, u] using hν A i)
  have m := fun i : FiniteRelationWitnesses n 4 => smul_coordinate_mem four_ne_zero i
  have up {A A'} (l : A - A' ∈ NondegenerateAdjointRepresentation n) : ‖θ (A + exists_coordinate_slice_degree_lt_three (ν A))‖ ≤ ‖θ (A' + exists_coordinate_slice_degree_lt_three (ν A'))‖ := by
    convert homogeneous_relation_matrix A' (A - A' + exists_coordinate_slice_degree_lt_three (ν A)) (smul_add 4 (A - A') _ ▸ add_mem (nsmul_mem l 4) (m _)) using 3
    abel
  obtain ⟨N, z, o⟩ := exists_nsmul_mem_adjoint a
  have := NeZero.mk z
  obtain ⟨c, hc⟩ := Finite.exists_min fun c : FiniteRelationWitnesses n N => ‖θ (exists_coordinate_slice_degree_lt_three c + exists_coordinate_slice_degree_lt_three (ν (exists_coordinate_slice_degree_lt_three c)))‖
  have lo (A) (o : N • A ∈ NondegenerateAdjointRepresentation n) : ‖θ (exists_coordinate_slice_degree_lt_three c + exists_coordinate_slice_degree_lt_three (ν (exists_coordinate_slice_degree_lt_three c)))‖ ≤ ‖θ (A + exists_coordinate_slice_degree_lt_three (ν A))‖ :=
    (PolynomialSystems.exists_relation_mod_adjoint z o).elim fun b l => (hc b).trans (up (neg_sub A _ ▸ neg_mem l))
  refine ⟨ν a, (le _).antisymm (le_trans ?_ (lo a o))⟩
  have l := lo (2 • exists_coordinate_slice_degree_lt_three c) (smul_comm N 2 (exists_coordinate_slice_degree_lt_three c) ▸ nsmul_mem (smul_coordinate_mem z c) 2)
  generalize exists_coordinate_slice_degree_lt_three c = B at l ⊢
  obtain ⟨x, x₁, x₂⟩ := s 0 ⟨0, by simp⟩
  obtain ⟨y, y₁, y₂⟩ := s (-exists_coordinate_slice_degree_lt_three (ν (2 • B))) (derivation_y_eq.exi_106 ⟨2, m _⟩)
  have m₁ := m (ν (2 • B))
  generalize exists_coordinate_slice_degree_lt_three (ν (2 • B)) = β at l y₂ m₁
  obtain ⟨δ, rfl⟩ : ∃ δ, y = 2 • δ := ⟨(2 : ℚ)⁻¹ • y, by module⟩
  replace y₁ : 4 • δ ∈ NondegenerateAdjointRepresentation n := by rwa [smul_smul] at y₁
  have e := congrArg norm (h.exists_shift_norm_prod_ge ![B + (β - δ - x), -(B + (β - δ + x)), -(B + δ), -(B + δ)])
  rw [show ∑ j, ![B + (β - δ - x), -(B + (β - δ + x)), -(B + δ), -(B + δ)] j = (2 : ℚ) • -(B + δ + x) by
    simp only [Fin.sum_univ_four, cons_val]; module, inv_smul_smul₀ two_ne_zero] at e
  simp only [Fin.prod_univ_four, cons_val, norm_mul, norm_pow, t, show B + (β - δ - x) - -(B + δ + x) = 2 • B + β by module,
    show -(B + (β - δ + x)) - -(B + δ + x) = -β + 2 • δ by module, show -(B + δ) - -(B + δ + x) = 0 + x by module,
    x₂, y₂, one_pow, mul_one, one_mul] at e
  have p : 0 < ‖θ (B + exists_coordinate_slice_degree_lt_three (ν B))‖ := (ne B).elim fun b o => (norm_pos_iff.2 o).trans_le (hν B b)
  have : ‖θ (2 • B + β)‖ ≤ ‖θ (B + exists_coordinate_slice_degree_lt_three (ν B))‖ ^ 4 := e.trans_le
    (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun b _ => by
      have b₁ := quadruple_mem_of_double_mem (smul_coordinate_mem two_ne_zero b)
      have x₃ := quadruple_mem_of_double_mem x₁
      have polynomial_family_relation_of_det_bound (γ) (o : 4 • γ ∈ NondegenerateAdjointRepresentation n) : ‖θ (-(B + γ) + exists_coordinate_slice_degree_lt_three b)‖ ≤ ‖θ (B + exists_coordinate_slice_degree_lt_three (ν B))‖ := by
        rw [← h.affine_map_intertwines.even, show -(-(B + γ) + exists_coordinate_slice_degree_lt_three b) = B + (γ - exists_coordinate_slice_degree_lt_three b) by abel]
        exact homogeneous_relation_matrix _ _ (smul_sub 4 γ _ ▸ sub_mem o b₁)
      have a₁ := homogeneous_relation_matrix B (β - δ - x + exists_coordinate_slice_degree_lt_three b) (by simpa only [smul_add, smul_sub] using add_mem (sub_mem (sub_mem m₁ y₁) x₃) b₁)
      have a₂ := polynomial_family_relation_of_det_bound (β - δ + x) (by simpa only [smul_add, smul_sub] using add_mem (sub_mem m₁ y₁) x₃)
      have a₃ := polynomial_family_relation_of_det_bound δ y₁
      simp only [norm_mul, u, one_mul, add_assoc B, pow_succ, pow_zero]
      gcongr)
  by_contra! o
  exact (l.trans this).not_gt (pow_lt_self_of_lt_one₀ p o (by decide))

theorem theta_order_of_nonvanishing [Field k] {E : ℚ → k} {θ : auxiliary_index_type n → k} (h : ThetaAdditionLaw E θ) (t : (2 : k) ≠ 0) (s : GermExpressionBound θ)
    (ne : ∀ a, ∃ b : FiniteRelationWitnesses n 4, θ (a + exists_coordinate_slice_degree_lt_three b) ≠ 0) : coefficient_order_condition 2 θ := fun a => by
  obtain ⟨i, o⟩ := ne (-a)
  obtain ⟨x, x₁, x₂⟩ := s (exists_coordinate_slice_degree_lt_three i) ⟨2, smul_coordinate_mem four_ne_zero i⟩
  obtain ⟨b, b₁, b₂⟩ := exists_nonvanishing_theta_shift h t ![-a + exists_coordinate_slice_degree_lt_three i, -a + exists_coordinate_slice_degree_lt_three i, exists_coordinate_slice_degree_lt_three i + x, -(exists_coordinate_slice_degree_lt_three i + x)] (fun j => by
    fin_cases j
    exacts [o, o, x₂, (h.affine_map_intertwines.even _).trans_ne x₂]) 2
  refine ⟨x + b, smul_add 2 x b ▸ add_mem x₁ b₁, ?_⟩
  convert b₂ using 2
  simp only [Fin.sum_univ_four, cons_val]
  module

end finite_place_sum.K.BoundedCentralizerWitness

end
