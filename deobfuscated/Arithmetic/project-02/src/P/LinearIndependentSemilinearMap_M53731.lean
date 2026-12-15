import P.ResidueBasisLifts_M35447

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.indexed_field_extension_principle.IntermediateFieldBasis

open scoped TensorProduct

variable {k F k' : Type} [Field k] [Field F] [Algebra k F] [Field k'] [Algebra k k']

theorem exists_tensor_product_hom {S : Type} [CommRing S] (g₁ : k' →+* S) (g₂ : F →+* S)
    (h : ∀ c, g₁ (algebraMap k k' c) = g₂ (algebraMap k F c)) :
    ∃ ψ : k' ⊗[k] F →+* S, ∀ a f, ψ (a ⊗ₜ f) = g₁ a * g₂ f := by
  let _ : Algebra k S := (g₁.comp (algebraMap k k')).toAlgebra
  let f₁ : k' →ₐ[k] S := { g₁ with commutes' := fun _ => rfl }
  let f₂ : F →ₐ[k] S := { g₂ with commutes' := fun c => (h c).symm }
  exact ⟨(Algebra.TensorProduct.productMap f₁ f₂).toRingHom, fun a f => rfl⟩

theorem linear_independent_semilinear_map {σ : k ≃+* k} {φ : F ≃+* F}
    (hφ : ∀ c, φ (algebraMap k F c) = algebraMap k F (σ c)) {ι : Type} {v : ι → F}
    (wed_100 : LinearIndependent k v) : LinearIndependent k (φ ∘ v) := by
  rw [linearIndependent_iff] at wed_100 ⊢
  intro l hl
  have hsum : φ (Finsupp.linearCombination k v (l.mapRange σ.symm (map_zero _))) =
      Finsupp.linearCombination k (φ ∘ v) l := by
    rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply,
      Finsupp.sum_mapRange_index (h := fun x (a : k) => a • v x) (fun _ => zero_smul _ _),
      map_finsuppSum]
    refine Finsupp.sum_congr fun x _ => ?_
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, hφ, RingEquiv.apply_symm_apply]
    rfl
  rw [← hsum, map_eq_zero_iff φ φ.injective] at hl
  ext x
  simpa using congrArg (· x) (wed_100 _ hl)

theorem tensor_product_hom_injective {S : Type} [Field S] [Algebra k' S] (e : k' ≃+* k') (g₂ : F →+* S)
    (ψ : k' ⊗[k] F →+* S) (hψ : ∀ a f, ψ (a ⊗ₜ f) = algebraMap k' S (e a) * g₂ f)
    (hli : ∀ (ι : Type) (v : ι → F), LinearIndependent k v → LinearIndependent k' (g₂ ∘ v)) :
    Function.Injective ψ := by
  let b := Module.Basis.ofVectorSpace k F
  let B := Algebra.TensorProduct.basis k' b
  rw [injective_iff_map_eq_zero]
  intro t ht
  have key : ψ t = Finsupp.linearCombination k' (g₂ ∘ b) ((B.repr t).mapRange e (map_zero e)) := by
    conv_lhs => rw [← B.linearCombination_repr t]
    rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply,
      Finsupp.sum_mapRange_index (h := fun x (a : k') => a • (g₂ ∘ b) x) (fun _ => zero_smul _ _),
      map_finsuppSum]
    refine Finsupp.sum_congr fun x _ => ?_
    rw [Algebra.TensorProduct.basis_repr_symm_apply', hψ, Algebra.smul_def]
    rfl
  have hl := (linearIndependent_iff.mp (hli _ b b.linearIndependent)) _ (key ▸ ht)
  have hr : B.repr t = 0 := by
    ext x
    simpa using congrArg (· x) hl
  simpa using hr

theorem tensor_product_range_criterion {L : Type} [Field L] [Algebra k' L] [IsDomain (k' ⊗[k] F)] (j : F →+* L)
    (hgen : IntermediateField.adjoin k' (Set.range j) = ⊤) (g : k' ⊗[k] F →+* L)
    (hg : Function.Injective g) (hc : ∀ c, algebraMap k' L c ∈ g.range) (hj : ∀ f, j f ∈ g.range) :
    Function.Surjective (IsFractionRing.lift (K := FractionRing (k' ⊗[k] F)) hg) := by
  intro z
  have hz : z ∈ (IsFractionRing.lift (K := FractionRing (k' ⊗[k] F)) hg).fieldRange := by
    rw [IsFractionRing.lift_fieldRange]
    let C' : IntermediateField k' L :=
      (Subfield.closure (g.range : Set L)).toIntermediateField fun c => Subfield.subset_closure (hc c)
    have hle : IntermediateField.adjoin k' (Set.range j) ≤ C' :=
      IntermediateField.adjoin_le_iff.mpr (by
        rintro _ ⟨f, rfl⟩
        exact Subfield.subset_closure (hj f))
    rw [hgen] at hle
    exact hle IntermediateField.mem_top
  obtain ⟨w, hw⟩ := hz
  exact ⟨w, hw⟩

end w_arith.IntermediateFieldIndependence_2.indexed_field_extension_principle.IntermediateFieldBasis

namespace w_arith.IntermediateFieldIndependence_2.indexed_field_extension_principle

open IntermediateFieldBasis
open scoped TensorProduct

theorem independent_coordinate_extension_1 : intermediate_field_polynomial_generation := by
  intro _ hE k F k' F' _ _ _ _ _ _ _ _ i j hj σ τ hτ hσ
  obtain ⟨φ, hφ⟩ := hσ
  let _ : Algebra k k' := i.toAlgebra
  have hli := (hE.1 k F k' F' i j hj).2.2.2.1
  obtain ⟨m, hm⟩ := exists_tensor_product_hom (k := k) (algebraMap k' F') j fun c => (hj.comm c).symm
  obtain ⟨h_loc_16503, h_loc_20390⟩ := exists_tensor_product_hom (k := k) ((algebraMap k' F').comp τ.toRingHom)
    (j.comp φ.toRingHom) fun c => by
      simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
        RingHom.algebraMap_toAlgebra, hτ, hφ, hj.comm]
  have hmi : Function.Injective m :=
    tensor_product_hom_injective (RingEquiv.refl k') j m (fun a f => by simp [hm]) hli
  have h_inj_64 : Function.Injective h_loc_16503 :=
    tensor_product_hom_injective τ (j.comp φ.toRingHom) h_loc_16503 (fun a f => by simpa using h_loc_20390 a f)
      fun ι v wed_100 => hli ι (φ ∘ v) (linear_independent_semilinear_map hφ wed_100)
  have : IsDomain (k' ⊗[k] F) := hmi.isDomain m
  let K := FractionRing (k' ⊗[k] F)
  have hms := tensor_product_range_criterion j hj.gen m hmi (fun c => ⟨c ⊗ₜ 1, by simp [hm]⟩)
    fun f => ⟨1 ⊗ₜ f, by simp [hm]⟩
  have hψs := tensor_product_range_criterion j hj.gen h_loc_16503 h_inj_64
    (fun c => ⟨τ.symm c ⊗ₜ 1, by simp [h_loc_20390]⟩) fun f => ⟨1 ⊗ₜ φ.symm f, by simp [h_loc_20390]⟩
  let e₁ : K ≃+* F' := RingEquiv.ofBijective _ ⟨(IsFractionRing.lift (K := K) hmi).injective, hms⟩
  let e₂ : K ≃+* F' := RingEquiv.ofBijective _ ⟨(IsFractionRing.lift (K := K) h_inj_64).injective, hψs⟩
  refine ⟨e₁.symm.trans e₂, fun c => ?_⟩
  have h₁ : e₁.symm (algebraMap k' F' c) = algebraMap (k' ⊗[k] F) K (c ⊗ₜ 1) := by
    rw [RingEquiv.symm_apply_eq]
    change _ = IsFractionRing.lift hmi _
    rw [IsFractionRing.lift_algebraMap, hm, map_one, mul_one]
  rw [RingEquiv.trans_apply, h₁]
  change IsFractionRing.lift h_inj_64 _ = _
  rw [IsFractionRing.lift_algebraMap, h_loc_20390]
  simp

end w_arith.IntermediateFieldIndependence_2.indexed_field_extension_principle
