module

public import Q.ExistsAlgEquivOfFixedValues_M64183

@[expose] public section

open Finset FiniteModularCombinatorics PadicComplexValuation

namespace Ari_102.bombieri_lang_height_hypothesis

set_option linter.unusedSectionVars false

variable {K V J : Type} [Field K] [Fintype V] [DecidableEq V] [Inhabited V] [Fintype J]
  [DecidableEq J]

structure MultiplicativeMajorantFamily (φ : HomogeneousDerivationPolynomial K V → ℝ) (𝒲 : Set (HomogeneousDerivationPolynomial K (V ⊕ J) × ℝ)) : Prop where
  one : (1, 1) ∈ 𝒲
  mul : ∀ w ∈ 𝒲, ∀ w' ∈ 𝒲, (w.1 * w'.1, w.2 * w'.2) ∈ 𝒲
  pos : ∀ w ∈ 𝒲, 0 < w.2
  le : ∀ w ∈ 𝒲, ∀ f, φ (first_factor_relation_of_product (exists_alg_equiv_of_fixed_values f w.1.f)) ≤ w.2

noncomputable def lift (φ : HomogeneousDerivationPolynomial K V → ℝ) (𝒲 : Set (HomogeneousDerivationPolynomial K (V ⊕ J) × ℝ)) (U : HomogeneousDerivationPolynomial K (V ⊕ J)) : ℝ :=
  sSup {r | ∃ w ∈ 𝒲, ∃ f, r = φ (first_factor_relation_of_product (exists_alg_equiv_of_fixed_values f (exists_bounded_integer_kernel_generators U.f w.1.f))) / w.2}

variable {φ : HomogeneousDerivationPolynomial K V → ℝ} {𝒲 : Set (HomogeneousDerivationPolynomial K (V ⊕ J) × ℝ)}

private lemma one_eval (y : V ⊕ J → Unit) : (1 : HomogeneousDerivationPolynomial K (V ⊕ J)).f y = 1 := rfl

private lemma mul_eval_eq_convolution (S T : HomogeneousDerivationPolynomial K (V ⊕ J)) : (S * T).f = exists_bounded_integer_kernel_generators S.f T.f := rfl

theorem MultiplicativeMajorantFamily.small (hw : MultiplicativeMajorantFamily φ 𝒲) (h : GermExpressionBound φ) (U : HomogeneousDerivationPolynomial K (V ⊕ J)) (hU : U ≼ 1) {w}
    (hm : w ∈ 𝒲) (f) : φ (first_factor_relation_of_product (exists_alg_equiv_of_fixed_values f (exists_bounded_integer_kernel_generators U.f w.1.f))) ≤ w.2 :=
  let ⟨f', hf⟩ := exists_comparable_subspace_image ((hU.mul (BasedComparisonFamily.exists_root_reflection_matrix w.1.f)).trans
    (BasedComparisonFamily.sub' (fun _ z => z.2) fun x => one_mul _)) f
  (h.exists_residue_specialization hf).trans (hw.le w hm f')

theorem MultiplicativeMajorantFamily.kernel_generator_bound (hw : MultiplicativeMajorantFamily φ 𝒲) (h : GermExpressionBound φ) (U : HomogeneousDerivationPolynomial K (V ⊕ J)) {w} (hm : w ∈ 𝒲) (f) :
    φ (first_factor_relation_of_product (exists_alg_equiv_of_fixed_values f (exists_bounded_integer_kernel_generators U.f w.1.f))) ≤ lift φ 𝒲 U * w.2 :=
  (div_le_iff₀ (hw.pos w hm)).1 <| le_csSup ⟨_, by
    classical
    rintro _ ⟨w, hm, f, rfl⟩
    exact (div_le_iff₀ (hw.pos w hm)).2 <| h.bound_of_disjoint_prime_supports
      (fun y => exists_alg_equiv_of_fixed_values f (exists_bounded_integer_kernel_generators (fun x => if x = y then U.f y else 0) w.1.f))
      (fun x => by simp only [exists_alg_equiv_of_fixed_values, exists_bounded_integer_kernel_generators]; rw [sum_comm]; simp [ite_mul, mul_ite])
      fun y => hw.small h (first_factor_relation_of_product fun x => if x = y then U.f y else 0)
        (based_comparison_of_nonzero_value U.f y (1 : HomogeneousDerivationPolynomial K (V ⊕ J)).f (fun _ => ()) one_ne_zero) hm f⟩ ⟨w, hm, f, rfl⟩

private lemma aeval_preserves_congruence (hw : MultiplicativeMajorantFamily φ 𝒲) (h : GermExpressionBound φ) {X : Type} [Fintype X] {S : (V ⊕ J → X) → K} (U) {w}
    (hm : w ∈ 𝒲) (hS : BasedComparisonFamily S (exists_bounded_integer_kernel_generators U.f w.1.f)) (f : J → X → K) : φ (first_factor_relation_of_product (exists_alg_equiv_of_fixed_values f S)) ≤ lift φ 𝒲 U * w.2 :=
  let ⟨f', hf⟩ := exists_comparable_subspace_image hS f; (h.exists_residue_specialization hf).trans (hw.kernel_generator_bound h U hm f')

theorem MultiplicativeMajorantFamily.power_growth_estimate (hw : MultiplicativeMajorantFamily φ 𝒲) (U : HomogeneousDerivationPolynomial K (V ⊕ J)) {b : ℝ}
    (H : ∀ w ∈ 𝒲, ∀ f, φ (first_factor_relation_of_product (exists_alg_equiv_of_fixed_values f (exists_bounded_integer_kernel_generators U.f w.1.f))) ≤ b * w.2) : lift φ 𝒲 U ≤ b :=
  csSup_le ⟨_, (1, 1), hw.one, 0, rfl⟩ <| by
    rintro _ ⟨w, hm, f, rfl⟩; exact (div_le_iff₀ (hw.pos w hm)).2 (H w hm f)

theorem MultiplicativeMajorantFamily.affine_relation_bifiltration_transfer (hw : MultiplicativeMajorantFamily φ 𝒲) (h : GermExpressionBound φ) : WeightedRingFiltration (lift φ 𝒲) :=
  ⟨fun S T hST => hw.power_growth_estimate S fun w hm => aeval_preserves_congruence hw h T hm (hST.mul (BasedComparisonFamily.exists_root_reflection_matrix _)),
    fun X _ F G => hw.power_growth_estimate _ fun w hm f => ((h.exists_residue_specialization (BasedComparisonFamily.sub' (fun _ x => x) fun x => by
      simp [exists_alg_equiv_of_fixed_values, exists_bounded_integer_kernel_generators, add_mul, mul_add, sum_add_distrib])).trans ((h.add ..).trans
      (add_le_add (hw.kernel_generator_bound h (first_factor_relation_of_product F) hm f) (hw.kernel_generator_bound h (first_factor_relation_of_product G) hm f)))).trans_eq
      (add_mul ..).symm,
    fun X _ => le_antisymm (hw.power_growth_estimate _ fun w hm f => by
      simp [show exists_alg_equiv_of_fixed_values f (exists_bounded_integer_kernel_generators 0 w.1.f) = 0 from funext fun _ => by simp [exists_alg_equiv_of_fixed_values, exists_bounded_integer_kernel_generators], h.zero])
      (by simpa using (h.toWeightedRingFiltration.nonneg_of_invariant_approximation _).trans
            (hw.kernel_generator_bound h (first_factor_relation_of_product (0 : (V ⊕ J → X) → K)) hw.one 0))⟩

theorem MultiplicativeMajorantFamily.lift_one_1 (hw : MultiplicativeMajorantFamily φ 𝒲) (h : GermExpressionBound φ) : lift φ 𝒲 1 = 1 := by
  refine le_antisymm (hw.power_growth_estimate 1 fun w hm f => (hw.small h 1 (BasedComparisonFamily.exists_root_reflection_matrix _) hm f).trans_eq
    (one_mul _).symm) ?_
  simpa using (h.one_le_log_norm_discr_sum _ (fun _ => ((), ())) (by
    simp [exists_alg_equiv_of_fixed_values, exists_bounded_integer_kernel_generators, one_eval, show Fintype.card (1 : HomogeneousDerivationPolynomial K (V ⊕ J)).X = 1 from rfl])).trans
    (hw.kernel_generator_bound h 1 hw.one fun _ _ => 1)

theorem MultiplicativeMajorantFamily.lift_mul_le_of_mem (hw : MultiplicativeMajorantFamily φ 𝒲) (h : GermExpressionBound φ) {w} (hm : w ∈ 𝒲) (U : HomogeneousDerivationPolynomial K (V ⊕ J)) :
    lift φ 𝒲 (w.1 * U) ≤ w.2 * lift φ 𝒲 (1 * U) :=
  hw.power_growth_estimate _ fun w' hm' f => (aeval_preserves_congruence hw h (1 * U) (hw.mul w hm w' hm')
    (BasedComparisonFamily.sub' (fun _ z => (((), z.1.2), z.1.1, z.2)) fun x => by simp only [exists_bounded_integer_kernel_generators, mul_eval_eq_convolution, one_eval]; ring)
    f).trans_eq (by dsimp only; ring)

theorem MultiplicativeMajorantFamily.lift_first_factor_mul_le (hw : MultiplicativeMajorantFamily φ 𝒲) (h : GermExpressionBound φ) (T : HomogeneousDerivationPolynomial K V) (U : HomogeneousDerivationPolynomial K (V ⊕ J)) :
    lift φ 𝒲 (first_factor_relation_of_product (affine_lie_morphism_of_torsion_fixed J T.f) * U) ≤ φ T * lift φ 𝒲 (1 * U) :=
  hw.power_growth_estimate _ fun w hm f => by
    obtain ⟨f', hf⟩ := exists_comparable_subspace_image (S := exists_bounded_integer_kernel_generators (first_factor_relation_of_product (affine_lie_morphism_of_torsion_fixed J T.f) * U).f w.1.f)
      (T := exists_bounded_integer_kernel_generators (affine_lie_morphism_of_torsion_fixed J T.f) (exists_bounded_integer_kernel_generators (1 * U).f w.1.f))
      (BasedComparisonFamily.sub' (fun _ z => (z.1.1, ((), z.1.2), z.2)) fun x => by
        simp only [exists_bounded_integer_kernel_generators, mul_eval_eq_convolution, one_eval, affine_lie_morphism_of_torsion_fixed]; ring) f
    rw [kernel_generators_of_fiber_sum] at hf
    exact (h.exists_residue_specialization hf).trans_eq (h.mul' ..) |>.trans
      ((mul_le_mul_of_nonneg_left (hw.kernel_generator_bound h (1 * U) hm _)
      (h.toWeightedRingFiltration.nonneg_of_invariant_approximation T)).trans_eq (mul_assoc ..).symm)

theorem MultiplicativeMajorantFamily.lift_le_first_factor_mul (hw : MultiplicativeMajorantFamily φ 𝒲) (h : GermExpressionBound φ) (T : HomogeneousDerivationPolynomial K V) (U : HomogeneousDerivationPolynomial K (V ⊕ J)) :
    φ T * lift φ 𝒲 (1 * U) ≤ lift φ 𝒲 (first_factor_relation_of_product (affine_lie_morphism_of_torsion_fixed J T.f) * U) := by
  classical
  rcases (h.toWeightedRingFiltration.nonneg_of_invariant_approximation T).eq_or_lt with h0 | h0
  · rw [← h0, zero_mul]; exact (hw.affine_relation_bifiltration_transfer h).nonneg_of_invariant_approximation _
  obtain ⟨t, -⟩ := Function.ne_iff.1 fun e : T.f = 0 =>
    h0.ne' (show φ (first_factor_relation_of_product T.f) = 0 by rw [e]; exact h.zero _)
  rw [mul_comm, ← le_div_iff₀ h0]
  refine hw.power_growth_estimate _ fun w hm f => ?_
  rw [div_mul_eq_mul_div, le_div_iff₀' h0, ← h.mul' T.f]
  let F : J → T.X × _ → K := fun j s => if s.1 = t default then f j s.2 else 0
  rw [show exists_bounded_integer_kernel_generators T.f (exists_alg_equiv_of_fixed_values f (exists_bounded_integer_kernel_generators (1 * U).f w.1.f)) = exists_alg_equiv_of_fixed_values F (exists_bounded_integer_kernel_generators (affine_lie_morphism_of_torsion_fixed J T.f) (exists_bounded_integer_kernel_generators (1 * U).f w.1.f)) by
    rw [kernel_generators_of_fiber_sum]; congr 2; ext j u; simp [F]]
  exact aeval_preserves_congruence hw h _ hm (BasedComparisonFamily.sub' (fun _ z => ((z.1, z.2.1.2), z.2.2)) fun x => by
    simp only [exists_bounded_integer_kernel_generators, mul_eval_eq_convolution, one_eval, affine_lie_morphism_of_torsion_fixed]; ring) F

theorem MultiplicativeMajorantFamily.exists_bounded_germ_functional (hw : MultiplicativeMajorantFamily φ 𝒲) (h : GermExpressionBound φ) : ∃ φ' : HomogeneousDerivationPolynomial K (V ⊕ J) → ℝ, GermExpressionBound φ' ∧
    (∀ w ∈ 𝒲, φ' w.1 ≤ w.2) ∧ ∀ T : HomogeneousDerivationPolynomial K V, φ' (first_factor_relation_of_product (affine_lie_morphism_of_torsion_fixed J T.f)) = φ T := by
  obtain ⟨φ', h', hR⟩ := (hw.affine_relation_bifiltration_transfer h).map_aeval_eq_zero_of_ker_le (hw.lift_one_1 h)
    ((Set.range fun w : 𝒲 => (1, w.1.1, w.1.2, 1)) ∪
      Set.range (fun T => (φ T, 1, 1, first_factor_relation_of_product (affine_lie_morphism_of_torsion_fixed J T.f))) ∪
      Set.range fun T => (1, first_factor_relation_of_product (affine_lie_morphism_of_torsion_fixed J T.f), φ T, 1)) (by
      rintro _ ((⟨⟨w, hm⟩, rfl⟩ | ⟨T, rfl⟩) | ⟨T, rfl⟩) U
      · simpa using hw.lift_mul_le_of_mem h hm U
      · simpa using hw.lift_le_first_factor_mul h T U
      · simpa using hw.lift_first_factor_mul_le h T U)
  exact ⟨φ', h', fun w hm => by simpa [h'.one] using hR _ (.inl (.inl ⟨⟨w, hm⟩, rfl⟩)), fun T =>
    le_antisymm (by simpa [h'.one] using hR _ (.inr ⟨T, rfl⟩))
      (by simpa [h'.one] using hR _ (.inl (.inr ⟨T, rfl⟩)))⟩

theorem polynomial_lift_family {X : Type} [Fintype X] (f : J → X → K) (W : (V ⊕ J → X) → K) :
    BasedComparisonFamily (affine_lie_morphism_of_torsion_fixed J (exists_alg_equiv_of_fixed_values f W)) W := by
  classical
  refine ⟨fun u x y => Sum.elim (fun _ => if y = x then 1 else 0) (fun j => f j y) u, fun z => ?_⟩
  rw [← (Equiv.sumArrowEquivProdArrow V J X).symm.sum_comp, Fintype.sum_prod_type,
    Fintype.sum_eq_single (fun v => z (.inl v))]
  · simp [Fintype.prod_sum_type, affine_lie_morphism_of_torsion_fixed, exists_alg_equiv_of_fixed_values]; rfl
  · intro a ha
    obtain ⟨v, wed_100⟩ := Function.ne_iff.1 ha
    exact sum_eq_zero fun t _ => by
      rw [Fintype.prod_sum_type, prod_eq_zero (mem_univ v) (by simp [wed_100]), zero_mul, zero_mul]

end Ari_102.bombieri_lang_height_hypothesis
