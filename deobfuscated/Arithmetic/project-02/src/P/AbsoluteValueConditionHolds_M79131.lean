import P.SumSqNormInnerMatrixMulVecEq_M26794

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.valued_extension_condition

open NumberField IsDedekindDomain DynamicalSetting_1

namespace place_estimate_1

def embedding_absolute_value (σ : base_field →+* ℂ) : AbsoluteValue base_field ℝ where
  toFun x := ‖σ x‖
  map_mul' x y := by simp
  nonneg' x := norm_nonneg _
  eq_zero' x := by simp
  add_le' x y := by simpa using norm_add_le (σ x) (σ y)

lemma exists_extension_infinite_embedding {E : Type} [Field E] [NumberField E] [Algebra E base_field] (w : InfinitePlace E) :
    ∃ σ : base_field →+* ℂ, ∀ a : E, σ (up a) = w.embedding a := by
  let _ : Algebra E ℂ := w.embedding.toAlgebra
  have : Algebra.IsAlgebraic E base_field := Algebra.IsAlgebraic.tower_top (K := ℚ) (L := E) (A := base_field)
  refine ⟨(IsAlgClosed.lift : base_field →ₐ[E] ℂ).toRingHom, fun a => ?_⟩
  exact (IsAlgClosed.lift : base_field →ₐ[E] ℂ).commutes a

lemma exists_nonarchimedean_extension_3 {E : Type} [Field E] [NumberField E] [Algebra E base_field] (w : FinitePlace E) :
    ∃ f : AbsoluteValue base_field ℝ, (∀ a : E, f (up a) = w a) ∧ IsNonarchimedean f := by
  classical
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot w.maximalIdeal.ne_bot
  let _ : NontriviallyNormedField (w.maximalIdeal.adicCompletion E) :=
    NontriviallyNormedField.ofNormNeOne ⟨FinitePlace.embedding w.maximalIdeal (algebraMap _ E x), by
      simpa using hx0, ((FinitePlace.norm_lt_one_iff_mem E (v := w.maximalIdeal) x).2 hx).ne⟩
  let L := AlgebraicClosure (w.maximalIdeal.adicCompletion E)
  let _ : Algebra E L := ((algebraMap (w.maximalIdeal.adicCompletion E) L).comp
    (FinitePlace.embedding w.maximalIdeal)).toAlgebra
  have : Algebra.IsAlgebraic E base_field := Algebra.IsAlgebraic.tower_top (K := ℚ) (L := E) (A := base_field)
  let ψ : base_field →ₐ[E] L := IsAlgClosed.lift
  let N := spectralMulAlgNorm (w.maximalIdeal.adicCompletion E) L
  let f : AbsoluteValue base_field ℝ :=
    { toFun := fun y => N (ψ y)
      map_mul' := fun y z => by simp [map_mul]
      nonneg' := fun y => apply_nonneg N _
      eq_zero' := fun y => by simp
      add_le' := fun y z => by simpa [map_add] using map_add_le_add N (ψ y) (ψ z) }
  refine ⟨f, fun a => ?_, fun y z => ?_⟩
  · change N (ψ (algebraMap E base_field a)) = w a
    rw [ψ.commutes a, RingHom.algebraMap_toAlgebra, RingHom.comp_apply, spectralMulAlgNorm_def,
      spectralNorm_extends, FinitePlace.norm_embedding_eq]
  · change N (ψ (y + z)) ≤ max (N (ψ y)) (N (ψ z))
    rw [map_add]
    exact isNonarchimedean_spectralNorm (ψ y) (ψ z)

end place_estimate_1

open place_estimate_1 in
theorem absolute_value_condition_holds : place_estimate_1 := by
  intro E _ _ _
  choose σ hσ using fun w : InfinitePlace E => exists_extension_infinite_embedding w
  choose f hf hn using fun w : FinitePlace E => exists_nonarchimedean_extension_3 w
  refine ⟨⟨fun w => embedding_absolute_value (σ w), f, fun w a => ?_, hf⟩, ⟨fun w => ⟨σ w, fun a => rfl⟩, hn⟩⟩
  change ‖σ w (up a)‖ = w a
  rw [hσ, InfinitePlace.norm_embedding_eq]

end w_arith.ValuedFieldExtensions_5.valued_extension_condition
