import P.Closed_M25736

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.Scheme

open Module IntermediateFieldIndependence_2 IntermediateField NumberField DynamicalSetting_1 SmoothCurve_1 KaehlerDifferential AlgebraicGeometry
open scoped Classical TensorProduct

section h_arg_3468

variable {F K₀ K : Type} [Field F] [Field K₀] [Field K] [Algebra F K₀]
  [Algebra F base_field] [Algebra K₀ K] [Algebra base_field K] [Algebra F K] [IsScalarTower F K₀ K]
  [IsScalarTower F base_field K]

lemma base_field_is_galois [NumberField F] : IsGalois F base_field := by
  have : Algebra.IsAlgebraic F base_field := Algebra.IsAlgebraic.tower_top (K := ℚ) F
  have : IsAlgClosure F base_field := ⟨inferInstance, this⟩
  exact {}

def extend_field_equiv [Algebra.IsPushout F K₀ base_field K] (γ : base_field ≃ₐ[F] base_field) : K ≃ₐ[F] K :=
  ((Algebra.IsPushout.equiv F K₀ base_field K).symm.restrictScalars F).trans
    ((Algebra.TensorProduct.congr (AlgEquiv.refl (R := F) (A₁ := K₀)) γ).trans
      ((Algebra.IsPushout.equiv F K₀ base_field K).restrictScalars F))

lemma tensor_map_galois_action [Algebra.IsPushout F K₀ base_field K] (γ : base_field ≃ₐ[F] base_field)
    (t : K₀ ⊗[F] base_field) :
    extend_field_equiv (K₀ := K₀) γ (Algebra.IsPushout.equiv F K₀ base_field K t) =
      Algebra.IsPushout.equiv F K₀ base_field K
        (Algebra.TensorProduct.congr (AlgEquiv.refl (R := F) (A₁ := K₀)) γ t) := by
  simp [extend_field_equiv]

lemma pushout_automorphism_apply [Algebra.IsPushout F K₀ base_field K] (γ : base_field ≃ₐ[F] base_field) (a : K₀)
    (c : base_field) :
    extend_field_equiv (K₀ := K₀) γ (algebraMap K₀ K a * algebraMap base_field K c) =
      algebraMap K₀ K a * algebraMap base_field K (γ c) := by
  rw [← Algebra.IsPushout.equiv_tmul F K₀ base_field K a c, tensor_map_galois_action,
    Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul,
    Algebra.IsPushout.equiv_tmul]
  rfl

lemma base_change_automorphism_constant [Algebra.IsPushout F K₀ base_field K] (γ : base_field ≃ₐ[F] base_field) (c : base_field) :
    extend_field_equiv (K₀ := K₀) γ (algebraMap base_field K c) = algebraMap base_field K (γ c) := by
  have h := pushout_automorphism_apply (K₀ := K₀) (K := K) γ 1 c
  simpa only [map_one, one_mul] using h

lemma pushout_automorphism_base [Algebra.IsPushout F K₀ base_field K] (γ : base_field ≃ₐ[F] base_field) (a : K₀) :
    extend_field_equiv (K₀ := K₀) γ (algebraMap K₀ K a) = algebraMap K₀ K a := by
  have h := pushout_automorphism_apply (K₀ := K₀) (K := K) γ a 1
  simpa only [map_one, mul_one] using h

lemma hom_ext_of_pushout [Algebra.IsPushout F K₀ base_field K] (f g : K →ₐ[F] K)
    (h₁ : ∀ c, f (algebraMap base_field K c) = g (algebraMap base_field K c))
    (h₂ : ∀ a, f (algebraMap K₀ K a) = g (algebraMap K₀ K a)) (x : K) : f x = g x := by
  have : f = g := Algebra.IsPushout.algHom_ext (R := F) (S := K₀) (R' := base_field)
    (S' := K) (h₁ := AlgHom.ext h₁) (h₂ := AlgHom.ext h₂)
  rw [this]

def extend_base_automorphism [Algebra.IsPushout F K₀ base_field K] : (base_field ≃ₐ[F] base_field) →* (K ≃+* K) where
  toFun γ := (extend_field_equiv (K₀ := K₀) γ).toRingEquiv
  map_one' := by
    ext x
    change extend_field_equiv (K₀ := K₀) 1 x = x
    exact hom_ext_of_pushout (K₀ := K₀) (extend_field_equiv (K₀ := K₀) 1).toAlgHom (AlgHom.id F K)
      (fun c => by rw [AlgEquiv.toAlgHom_apply, base_change_automorphism_constant]; rfl)
      (fun a => by rw [AlgEquiv.toAlgHom_apply, pushout_automorphism_base]; rfl) x
  map_mul' γ δ := by
    ext x
    change extend_field_equiv (K₀ := K₀) (γ * δ) x =
      extend_field_equiv (K₀ := K₀) γ (extend_field_equiv (K₀ := K₀) δ x)
    exact hom_ext_of_pushout (K₀ := K₀) (extend_field_equiv (K₀ := K₀) (γ * δ)).toAlgHom
      ((extend_field_equiv (K₀ := K₀) γ).toAlgHom.comp (extend_field_equiv (K₀ := K₀) δ).toAlgHom)
      (fun c => by
        rw [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, AlgEquiv.toAlgHom_apply,
          AlgEquiv.toAlgHom_apply, base_change_automorphism_constant, base_change_automorphism_constant, base_change_automorphism_constant]
        rfl)
      (fun a => by
        rw [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, AlgEquiv.toAlgHom_apply,
          AlgEquiv.toAlgHom_apply, pushout_automorphism_base, pushout_automorphism_base, pushout_automorphism_base]) x

end h_arg_3468

theorem archimedean_bound_holds_2 : closed_archimedean_bound := by
  intro scheme_absolute_value_data F K₀ _ _ _ _ h_mem_1663 K _ _ _ _ _ _ _ _ X d hadj hx hD
  have h_loc_22745 : IsGalois F base_field := base_field_is_galois
  have halg : Algebra.IsAlgebraic F base_field := inferInstance
  have hpo : Algebra.IsPushout F K₀ base_field K := (scheme_absolute_value_data.algebra_condition F K₀ base_field K h_mem_1663 halg hadj).1
  have hbc : IsBaseChange base_field (IsScalarTower.toAlgHom F K₀ K).toLinearMap := hpo.symm.out
  refine ⟨⟨extend_base_automorphism (K₀ := K₀), fun γ c => base_change_automorphism_constant γ c,
    fun γ a => pushout_automorphism_base γ a⟩, ?_, ?_⟩
  · intro φ hφ
    let b := Module.Basis.ofVectorSpace F K₀
    let B := hbc.basis b
    have hB : ∀ i, B i = algebraMap K₀ K (b i) := fun i => by
      simp [B, IsBaseChange.basis_apply]
    have hfix : ∀ (γ : base_field ≃ₐ[F] base_field) i, γ (B.repr φ i) = B.repr φ i := by
      intro γ i
      have h1 : extend_field_equiv (K₀ := K₀) γ φ = φ :=
        hφ (extend_base_automorphism (K₀ := K₀) γ) (fun a => pushout_automorphism_base γ a)
      set c := B.repr φ with hc
      have hsum : φ = Finsupp.linearCombination base_field B c := (B.linearCombination_repr φ).symm
      have h2 : extend_field_equiv (K₀ := K₀) γ φ =
          Finsupp.linearCombination base_field B (c.mapRange γ (map_zero γ)) := by
        conv_lhs => rw [hsum]
        rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply,
          Finsupp.sum_mapRange_index (by simp), Finsupp.sum, Finsupp.sum, map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hB, Algebra.smul_def, Algebra.smul_def, mul_comm, mul_comm (algebraMap base_field K _)]
        exact pushout_automorphism_apply γ (b j) (c j)
      have h3 := congrArg (fun y => B.repr y i) (h2.symm.trans h1)
      simpa [Module.Basis.repr_linearCombination] using h3
    have hmem : φ ∈ (IsScalarTower.toAlgHom F K₀ K).range := by
      rw [← B.linearCombination_repr φ, Finsupp.linearCombination_apply]
      refine Subalgebra.sum_mem _ fun i _ => ?_
      obtain ⟨f, hf⟩ :=
        (InfiniteGalois.mem_range_algebraMap_iff_fixed (B.repr φ i)).2 (fun γ => hfix γ i)
      have pri_105 : B i ∈ (IsScalarTower.toAlgHom F K₀ K).range := by
        rw [hB]; exact AlgHom.mem_range_self (IsScalarTower.toAlgHom F K₀ K) (b i)
      beta_reduce
      rw [← hf, algebraMap_smul]
      exact Subalgebra.smul_mem _ pri_105 f
    obtain ⟨y, hy⟩ := hmem
    exact ⟨y, by simpa using hy⟩
  · intro N e he
    have hs : LinearIndepOn F id (Set.range e) := he.linearIndepOn_id
    let b := Module.Basis.extend hs
    let B := hbc.basis b
    let g : Fin N → hs.extend (Set.subset_univ _) :=
      fun i => ⟨e i, hs.subset_extend _ ⟨i, rfl⟩⟩
    have hg : Function.Injective g := fun i j h => he.injective (congrArg Subtype.val h)
    have := B.linearIndependent.comp g hg
    convert this using 1
    funext i
    simp [B, g, IsBaseChange.basis_apply, b, Module.Basis.coe_extend]

end w_arith.ValuedFieldExtensions_5.Scheme
