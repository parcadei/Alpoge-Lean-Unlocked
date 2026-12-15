import P.SumSqNormInnerMatrixMulVecEq_M26794

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.valued_extension_condition

open Module NumberField DynamicalSetting_1
open scoped Classical

namespace valued_extension_place_bound

variable {F : Type} [Field F] [NumberField F]

abbrev Pol_101 (l : FinitePlace F) : Subalgebra (𝓞 F) F :=
  Localization.subalgebra.ofField F l.maximalIdeal.asIdeal.primeCompl
    l.maximalIdeal.asIdeal.primeCompl_le_nonZeroDivisors

theorem finite_place_le_one_of_mem (l : FinitePlace F) (a : Pol_101 l) : l (a : F) ≤ 1 := by
  obtain ⟨b, s, hs, h⟩ := a.2
  rw [h, map_mul, map_inv₀, ← FinitePlace.norm_embedding_eq, ← FinitePlace.norm_embedding_eq,
    (FinitePlace.norm_eq_one_iff_notMem F _ s).2 hs, inv_one, mul_one]
  exact FinitePlace.norm_le_one F _ b

instance valuation_of_independent_coordinates (l : FinitePlace F) : IsDiscreteValuationRing (Pol_101 l) :=
  IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain (𝓞 F)
    l.maximalIdeal.ne_bot (Pol_101 l)

end valued_extension_place_bound

theorem valued_extension_place_bound : factorial_height_growth_condition := by
  intro F _ _ _ v l hA ι _ x hx
  obtain ⟨hna, t, ht, wed_100⟩ := hA
  have hO : ∀ a : valued_extension_place_bound.Pol_101 l, v (up (a : F)) ≤ 1 := fun a => by
    rw [wed_100]; exact Real.rpow_le_one (by positivity) (valued_extension_place_bound.finite_place_le_one_of_mem l a) ht.le
  have : Module.IsTorsionFree (valued_extension_place_bound.Pol_101 l) base_field := .trans_faithfulSMul (valued_extension_place_bound.Pol_101 l) F base_field
  let M : Submodule (valued_extension_place_bound.Pol_101 l) base_field := Submodule.span (valued_extension_place_bound.Pol_101 l) (Set.range x)
  have : Module.Finite (valued_extension_place_bound.Pol_101 l) M := Module.Finite.span_of_finite _ (Set.finite_range x)
  obtain ⟨n, b⟩ := Module.basisOfFiniteTypeTorsionFree' (R := valued_extension_place_bound.Pol_101 l) (M := M)
  have aeval_smul_of_homogeneous_2 : ∀ (a : valued_extension_place_bound.Pol_101 l) (y : base_field), a • y = up (a : F) * y := fun a y => by
    rw [Algebra.smul_def]; rfl
  have hM : ∀ y ∈ M, v y ≤ 1 := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy => obtain ⟨i, rfl⟩ := hy; exact hx i
    | zero => simp
    | add a b _ _ ha hb => exact (hna a b).trans (max_le ha hb)
    | smul a y _ hy =>
      rw [aeval_smul_of_homogeneous_2, map_mul]
      exact (mul_le_mul (hO a) hy (by positivity) zero_le_one).trans_eq (one_mul 1)
  refine ⟨n, fun j => (b j : base_field),
    fun j i => (b.repr ⟨x i, Submodule.subset_span ⟨i, rfl⟩⟩ j : F), ?_, ?_, ?_⟩
  · have h1 : LinearIndependent (valued_extension_place_bound.Pol_101 l) (fun j => (b j : base_field)) :=
      b.linearIndependent.map' M.subtype (Submodule.ker_subtype M)
    exact (LinearIndependent.iff_fractionRing (valued_extension_place_bound.Pol_101 l) F).1 h1
  · exact fun j => ⟨hM _ (b j).2, fun i => valued_extension_place_bound.finite_place_le_one_of_mem l _⟩
  · intro i
    have h := congrArg (fun y : M => (y : base_field))
      (b.sum_repr ⟨x i, Submodule.subset_span ⟨i, rfl⟩⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul] at h
    rw [← h]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [aeval_smul_of_homogeneous_2, mul_comm]

end w_arith.ValuedFieldExtensions_5.valued_extension_condition
