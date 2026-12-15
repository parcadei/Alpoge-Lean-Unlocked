module

public import Q.ExistsAlgEquivOfFixedValues_M64183

@[expose] public section

open Finset FiniteModularCombinatorics PadicComplexValuation

namespace Ari_102.bombieri_lang_height_hypothesis

set_option linter.unusedSectionVars false

variable {K V J : Type} [Field K] [Fintype V] [DecidableEq V] [Inhabited V] [Fintype J] [DecidableEq J]

structure MultiplicativeMajorantFamily (φ : HomogeneousDerivationPolynomial K V → ℝ) (𝒲 : Set (HomogeneousDerivationPolynomial K (V ⊕ J) × ℝ)) : Prop where
  one : (1, 1) ∈ 𝒲
  mul : ∀ w ∈ 𝒲, ∀ w' ∈ 𝒲, (w.1 * w'.1, w.2 * w'.2) ∈ 𝒲
  pos : ∀ w ∈ 𝒲, 0 < w.2
  le : ∀ w ∈ 𝒲, ∀ f, φ (first_factor_relation_of_product (exists_alg_equiv_of_fixed_values f w.1.f)) ≤ w.2

noncomputable def lift (φ : HomogeneousDerivationPolynomial K V → ℝ) (𝒲 : Set (HomogeneousDerivationPolynomial K (V ⊕ J) × ℝ)) (U : HomogeneousDerivationPolynomial K (V ⊕ J)) : ℝ :=
  sSup {r | ∃ w ∈ 𝒲, ∃ f, r = φ (first_factor_relation_of_product (exists_alg_equiv_of_fixed_values f (exists_bounded_integer_kernel_generators U.f w.1.f))) / w.2}

variable {φ : HomogeneousDerivationPolynomial K V → ℝ} {𝒲 : Set (HomogeneousDerivationPolynomial K (V ⊕ J) × ℝ)}

theorem MultiplicativeMajorantFamily.small (hw : MultiplicativeMajorantFamily φ 𝒲) (h : GermExpressionBound φ) (U : HomogeneousDerivationPolynomial K (V ⊕ J)) (hU : U ≼ 1) {w} (hm : w ∈ 𝒲) (f) :
    φ (first_factor_relation_of_product (exists_alg_equiv_of_fixed_values f (exists_bounded_integer_kernel_generators U.f w.1.f))) ≤ w.2 := by
  obtain ⟨f', hf⟩ := exists_comparable_subspace_image ((hU.mul (BasedComparisonFamily.exists_root_reflection_matrix w.1.f)).trans (BasedComparisonFamily.sub' (fun _ s => s.2) fun x => one_mul _)) f
  exact (h.exists_residue_specialization hf).trans (hw.le w hm f')

theorem MultiplicativeMajorantFamily.kernel_generator_bound (hw : MultiplicativeMajorantFamily φ 𝒲) (h : GermExpressionBound φ) (U : HomogeneousDerivationPolynomial K (V ⊕ J)) {w} (hm : w ∈ 𝒲) (f) :
    φ (first_factor_relation_of_product (exists_alg_equiv_of_fixed_values f (exists_bounded_integer_kernel_generators U.f w.1.f))) ≤ lift φ 𝒲 U * w.2 := by
  classical
  rw [← div_le_iff₀ (hw.pos w hm)]
  refine le_csSup ⟨Fintype.card (V ⊕ J → U.X), ?_⟩ ⟨w, hm, f, rfl⟩
  rintro _ ⟨w, hm, f, rfl⟩
  rw [div_le_iff₀ (hw.pos w hm)]
  refine h.bound_of_disjoint_prime_supports (fun y => exists_alg_equiv_of_fixed_values f (exists_bounded_integer_kernel_generators (fun x => if x = y then U.f y else 0) w.1.f)) (fun x => ?_)
    fun y => hw.small h (first_factor_relation_of_product fun x => if x = y then U.f y else 0) ?_ hm f
  · simp only [exists_alg_equiv_of_fixed_values, exists_bounded_integer_kernel_generators]
    rw [sum_comm]
    simp
  · convert based_comparison_of_nonzero_value U.f y (1 : HomogeneousDerivationPolynomial K (V ⊕ J)).f (fun _ => ()) one_ne_zero

theorem MultiplicativeMajorantFamily.power_growth_estimate (hw : MultiplicativeMajorantFamily φ 𝒲) (U : HomogeneousDerivationPolynomial K (V ⊕ J)) {b : ℝ}
    (H : ∀ w ∈ 𝒲, ∀ f, φ (first_factor_relation_of_product (exists_alg_equiv_of_fixed_values f (exists_bounded_integer_kernel_generators U.f w.1.f))) ≤ b * w.2) : lift φ 𝒲 U ≤ b := by
  refine csSup_le ⟨_, _, hw.one, 0, rfl⟩ ?_
  rintro _ ⟨w, hm, f, rfl⟩
  rw [div_le_iff₀ (hw.pos w hm)]
  exact H w hm f

theorem MultiplicativeMajorantFamily.affine_relation_bifiltration_transfer (hw : MultiplicativeMajorantFamily φ 𝒲) (h : GermExpressionBound φ) : WeightedRingFiltration (lift φ 𝒲) where
  mono S T H := hw.power_growth_estimate _ fun w hm f => by
    obtain ⟨f', hf⟩ := exists_comparable_subspace_image (H.mul (BasedComparisonFamily.exists_root_reflection_matrix w.1.f)) f
    exact (h.exists_residue_specialization hf).trans (hw.kernel_generator_bound h T hm f')
  add X _ F G := hw.power_growth_estimate _ fun w hm f => by
    have : exists_alg_equiv_of_fixed_values f (exists_bounded_integer_kernel_generators (F + G) w.1.f) = exists_alg_equiv_of_fixed_values f (exists_bounded_integer_kernel_generators F w.1.f) + exists_alg_equiv_of_fixed_values f (exists_bounded_integer_kernel_generators G w.1.f) :=
      funext fun x => by simp [exists_alg_equiv_of_fixed_values, exists_bounded_integer_kernel_generators, add_mul, mul_add, sum_add_distrib]
    refine le_trans (le_of_eq (congrArg (fun t => φ (first_factor_relation_of_product t)) this)) ((h.add _ _ _).trans ?_)
    linarith [hw.kernel_generator_bound h (first_factor_relation_of_product F) hm f, hw.kernel_generator_bound h (first_factor_relation_of_product G) hm f]
  zero X _ := by
    refine le_antisymm (hw.power_growth_estimate _ fun w hm f => ?_) ?_
    · have : exists_alg_equiv_of_fixed_values f (exists_bounded_integer_kernel_generators (0 : (V ⊕ J → X) → K) w.1.f) = 0 := funext fun x => by simp [exists_alg_equiv_of_fixed_values, exists_bounded_integer_kernel_generators]
      exact le_trans (le_of_eq (congrArg (fun t => φ (first_factor_relation_of_product t)) this)) (by simp [h.zero])
    · simpa using (h.nonneg_of_invariant_approximation _).trans (hw.kernel_generator_bound h _ hw.one 0)

theorem MultiplicativeMajorantFamily.lift_one_1 (hw : MultiplicativeMajorantFamily φ 𝒲) (h : GermExpressionBound φ) : lift φ 𝒲 1 = 1 := by
  refine le_antisymm (hw.power_growth_estimate _ fun w hm f => by simpa using hw.small h 1 (BasedComparisonFamily.exists_root_reflection_matrix _) hm f) ?_
  have := hw.kernel_generator_bound h 1 hw.one fun _ _ => 1
  rw [mul_one] at this
  refine (h.one_le_log_norm_discr_sum _ (fun _ => ((), ())) ?_).trans this
  show (∑ t : J → Unit × Unit, (∏ j, 1 : K) * (1 * 1)) ≠ 0
  simp

theorem MultiplicativeMajorantFamily.lift_mul_le_of_mem (hw : MultiplicativeMajorantFamily φ 𝒲) (h : GermExpressionBound φ) {w} (hm : w ∈ 𝒲) (U : HomogeneousDerivationPolynomial K (V ⊕ J)) :
    lift φ 𝒲 (w.1 * U) ≤ w.2 * lift φ 𝒲 (1 * U) := by
  refine hw.power_growth_estimate _ fun w' hm' f => ?_
  obtain ⟨f', hf⟩ := exists_comparable_subspace_image (S := exists_bounded_integer_kernel_generators (exists_bounded_integer_kernel_generators w.1.f U.f) w'.1.f)
    (T := exists_bounded_integer_kernel_generators (exists_bounded_integer_kernel_generators (1 : HomogeneousDerivationPolynomial K (V ⊕ J)).f U.f) (exists_bounded_integer_kernel_generators w.1.f w'.1.f))
    (BasedComparisonFamily.sub' (fun _ s => (((), s.1.2), s.1.1, s.2)) fun x => by
      show _ * _ * _ = 1 * _ * (_ * _)
      ring) f
  refine (h.exists_residue_specialization hf).trans ((hw.kernel_generator_bound h (1 * U) (hw.mul w hm w' hm') f').trans (le_of_eq ?_))
  ring

theorem MultiplicativeMajorantFamily.lift_first_factor_mul_le (hw : MultiplicativeMajorantFamily φ 𝒲) (h : GermExpressionBound φ) (T : HomogeneousDerivationPolynomial K V) (U : HomogeneousDerivationPolynomial K (V ⊕ J)) :
    lift φ 𝒲 (first_factor_relation_of_product (affine_lie_morphism_of_torsion_fixed J T.f) * U) ≤ φ T * lift φ 𝒲 (1 * U) := by
  refine hw.power_growth_estimate _ fun w hm f => ?_
  obtain ⟨f', hf⟩ := exists_comparable_subspace_image (T := exists_bounded_integer_kernel_generators (affine_lie_morphism_of_torsion_fixed J T.f) (exists_bounded_integer_kernel_generators (1 * U).f w.1.f)) (S := exists_bounded_integer_kernel_generators (exists_bounded_integer_kernel_generators (affine_lie_morphism_of_torsion_fixed J T.f) U.f) w.1.f)
    (BasedComparisonFamily.sub' (fun _ s => (s.1.1, ((), s.1.2), s.2)) fun x => by
      show _ * _ * _ = _ * (1 * _ * _)
      rw [one_mul, mul_assoc]) f
  refine (h.exists_residue_specialization hf).trans ?_
  rw [kernel_generators_of_fiber_sum, h.mul', mul_assoc]
  exact mul_le_mul_of_nonneg_left (hw.kernel_generator_bound h _ hm _) (h.nonneg_of_invariant_approximation _)

theorem MultiplicativeMajorantFamily.lift_le_first_factor_mul (hw : MultiplicativeMajorantFamily φ 𝒲) (h : GermExpressionBound φ) (T : HomogeneousDerivationPolynomial K V) (U : HomogeneousDerivationPolynomial K (V ⊕ J)) :
    φ T * lift φ 𝒲 (1 * U) ≤ lift φ 𝒲 (first_factor_relation_of_product (affine_lie_morphism_of_torsion_fixed J T.f) * U) := by
  classical
  rcases (h.nonneg_of_invariant_approximation T).eq_or_lt with h0 | h0
  · simpa [← h0] using (hw.affine_relation_bifiltration_transfer h).nonneg_of_invariant_approximation _
  have hT : T.f ≠ 0 := fun e => by
    have : φ T = 0 := (congrArg (fun t => φ (first_factor_relation_of_product t)) e).trans (h.zero _)
    exact h0.ne' this
  obtain ⟨t, -⟩ := Function.ne_iff.1 hT
  rw [← le_div_iff₀' h0]
  refine hw.power_growth_estimate _ fun w hm f => ?_
  obtain ⟨f', hf⟩ := exists_comparable_subspace_image (S := exists_bounded_integer_kernel_generators (affine_lie_morphism_of_torsion_fixed J T.f) (exists_bounded_integer_kernel_generators (1 * U).f w.1.f)) (T := exists_bounded_integer_kernel_generators (exists_bounded_integer_kernel_generators (affine_lie_morphism_of_torsion_fixed J T.f) U.f) w.1.f)
    (BasedComparisonFamily.sub' (fun _ s => ((s.1, s.2.1.2), s.2.2)) fun x => by
      show _ * (1 * _ * _) = _ * _ * _
      rw [one_mul, mul_assoc]) fun j s => if s.1 = t default then f j s.2 else 0
  have := (h.exists_residue_specialization hf).trans (hw.kernel_generator_bound h (first_factor_relation_of_product (affine_lie_morphism_of_torsion_fixed J T.f) * U) hm f')
  rw [kernel_generators_of_fiber_sum, h.mul'] at this
  rw [div_mul_eq_mul_div, le_div_iff₀' h0]
  simpa using this

theorem MultiplicativeMajorantFamily.exists_bounded_germ_functional (hw : MultiplicativeMajorantFamily φ 𝒲) (h : GermExpressionBound φ) : ∃ φ' : HomogeneousDerivationPolynomial K (V ⊕ J) → ℝ, GermExpressionBound φ' ∧
    (∀ w ∈ 𝒲, φ' w.1 ≤ w.2) ∧ ∀ T : HomogeneousDerivationPolynomial K V, φ' (first_factor_relation_of_product (affine_lie_morphism_of_torsion_fixed J T.f)) = φ T := by
  obtain ⟨φ', h', H⟩ := (hw.affine_relation_bifiltration_transfer h).map_aeval_eq_zero_of_ker_le (hw.lift_one_1 h)
    {r | (∃ w ∈ 𝒲, r = (1, w.1, w.2, 1)) ∨ ∃ T : HomogeneousDerivationPolynomial K V, r = (φ T, 1, 1, first_factor_relation_of_product (affine_lie_morphism_of_torsion_fixed J T.f)) ∨
      r = (1, first_factor_relation_of_product (affine_lie_morphism_of_torsion_fixed J T.f), φ T, 1)} (by
      rintro _ (⟨w, hm, rfl⟩ | ⟨T, rfl | rfl⟩) U <;> rw [one_mul]
      exacts [hw.lift_mul_le_of_mem h hm U, hw.lift_le_first_factor_mul h T U, hw.lift_first_factor_mul_le h T U])
  refine ⟨φ', h', fun w hm => by simpa [h'.one] using H _ (.inl ⟨w, hm, rfl⟩), fun T => le_antisymm ?_ ?_⟩
  · simpa [h'.one] using H _ (.inr ⟨T, .inr rfl⟩)
  · simpa [h'.one] using H _ (.inr ⟨T, .inl rfl⟩)

theorem polynomial_lift_family {X : Type} [Fintype X] (f : J → X → K) (W : (V ⊕ J → X) → K) : BasedComparisonFamily (affine_lie_morphism_of_torsion_fixed J (exists_alg_equiv_of_fixed_values f W)) W := by
  classical
  refine ⟨fun v a b => v.elim (fun _ => if b = a then 1 else 0) fun j => f j b, fun x => ?_⟩
  rw [← (Equiv.sumArrowEquivProdArrow V J X).symm.sum_comp, Fintype.sum_prod_type,
    Fintype.sum_eq_single fun v => x (.inl v)]
  · refine sum_congr rfl fun t _ => ?_
    rw [Fintype.prod_sum_type]
    show _ = (∏ v, if x (.inl v) = x (.inl v) then 1 else 0) * (∏ j, f j (t j)) *
      W (Sum.elim (fun v => x (.inl v)) t)
    simp
  · intro y hy
    obtain ⟨v, wed_100⟩ := Function.ne_iff.1 hy
    refine sum_eq_zero fun t _ => ?_
    rw [prod_eq_zero (mem_univ (Sum.inl v)) (ite_eq_right wed_100), zero_mul]

end Ari_102.bombieri_lang_height_hypothesis
