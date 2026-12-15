module
public import P.LiftOfValuationAndNonresonance_M38405

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.Dual
namespace independent_embeddings_twist_condition

section Group
variable {E H : Type} [Field E] [Algebra base_field E] [AddCommGroup H] (Θ : AdditiveFieldAction E H)

theorem zero_action_apply (x : E) : Θ.t 0 x = x := by
  have h := Θ.period_condition_add 0 0 x
  rw [add_zero] at h
  exact ((Θ.t 0).injective h).symm

theorem exists_base_scalar_at_zero : ∃ c : base_field, algebraMap base_field E c = Θ.r 0 :=
  Θ.const 0 (zero_mem _)

theorem correspondence_antitone {G₀ G₁ G₀' group_eq : AddSubgroup H} (h₀ : Θ.subgroup_compatibility_1 G₀ G₀') (h₁ : Θ.subgroup_compatibility_1 G₁ group_eq)
    (hle : G₀ ≤ G₁) : group_eq ≤ G₀' := fun m hm =>
  (h₀.2 m).2 fun l hl => (h₁.2 m).1 hm l (hle hl)

end Group

section Restrict
variable {Φ A : Type} [Field Φ] [Algebra base_field Φ] [Field A] [Algebra base_field A]

def restrict_to_intermediate_field (F : IntermediateField base_field Φ) (f : A →ₐ[base_field] Φ) (h : ∀ x, f x ∈ F) : A →ₐ[base_field] F where
  toFun x := ⟨f x, h x⟩
  map_one' := Subtype.ext (by simp)
  map_mul' x y := Subtype.ext (by simp)
  map_zero' := Subtype.ext (by simp)
  map_add' x y := Subtype.ext (by simp)
  commutes' c := Subtype.ext (by simp)

end Restrict

theorem field_embedding_tuple_criterion {K A : Type} [Field K] [Field A] (f : K →+* A) {n : ℕ}
    (x : Fin n → A) :
    (letI := f.toAlgebra; LinearIndependent K x) ↔ ∀ g : Fin n → K, ∑ i, f (g i) * x i = 0 → ∀ i, g i = 0 := by
  letI := f.toAlgebra
  rw [Fintype.linearIndependent_iff]
  simp only [Algebra.smul_def, RingHom.algebraMap_toAlgebra]

theorem embedding_compatibility {E Φ F₁ F₂ : Type} [Field E] [Algebra base_field E] [Field Φ] [Algebra base_field Φ] [Field F₁]
    [Algebra base_field F₁] [Field F₂] [Algebra base_field F₂] (i₁ i₂ : E →ₐ[base_field] Φ) (j₁ : F₁ →ₐ[base_field] E)
    (j₂ : F₂ →ₐ[base_field] E) (height_bound_prod : independent_embeddings i₁ i₂) (F : IntermediateField base_field Φ)
    (hF : F = IntermediateField.adjoin base_field (Set.range (i₁.comp j₁) ∪ Set.range (i₂.comp j₂)))
    (h₁ : ∀ x, i₁.comp j₁ x ∈ F) (h₂ : ∀ x, i₂.comp j₂ x ∈ F) :
    independent_embeddings (restrict_to_intermediate_field F (i₁.comp j₁) h₁) (restrict_to_intermediate_field F (i₂.comp j₂) h₂) := by
  subst hF
  obtain ⟨-, hind, -⟩ := height_bound_prod
  refine ⟨RingHom.ext fun c => by
    rw [RingHom.comp_apply, RingHom.comp_apply, AlgHom.coe_toRingHom, AlgHom.coe_toRingHom, AlgHom.commutes,
      AlgHom.commutes], ?_, ?_⟩
  · intro n x hx
    have hx₁ := (field_embedding_tuple_criterion _ x).1 hx
    have hE : ∀ g : Fin n → base_field, ∑ i, algebraMap base_field E (g i) * j₁ (x i) = 0 → ∀ i, g i = 0 := by
      intro g hg
      refine hx₁ g (j₁.toRingHom.injective ?_)
      simpa [map_sum] using hg
    have h := (field_embedding_tuple_criterion _ _).1
      (hind n (j₁ ∘ x) ((field_embedding_tuple_criterion _ _).2 hE))
    refine (field_embedding_tuple_criterion _ _).2 fun g hg i => ?_
    have hg' := congrArg Subtype.val hg
    simp only [IntermediateField.coe_sum, IntermediateField.coe_mul, IntermediateField.coe_zero] at hg'
    have := h (j₂ ∘ g) hg'
    simpa using this i
  · rw [eq_top_iff]
    rintro ⟨z, hz⟩ -
    induction hz using IntermediateField.adjoin_induction with
    | mem x hx =>
      rcases hx with ⟨w, rfl⟩ | ⟨w, rfl⟩
      · exact Subfield.subset_closure (Or.inr ⟨w, rfl⟩)
      · exact Subfield.subset_closure (Or.inl ⟨w, rfl⟩)
    | algebraMap c =>
      exact Subfield.subset_closure (Or.inr ⟨algebraMap base_field F₁ c, Subtype.ext ((i₁.comp j₁).commutes c)⟩)
    | add x y hx hy ihx ihy => exact Subfield.add_mem _ ihx ihy
    | inv x hx ih => exact Subfield.inv_mem _ ih
    | mul x y hx hy ihx ihy => exact Subfield.mul_mem _ ihx ihy

end independent_embeddings_twist_condition

open independent_embeddings_twist_condition in
public theorem intermediate_field_independence_1 : comparison_hypothesis_10 := by
  intro h_loc_14038 h_loc_22416 h_loc_14536 E H _ _ _ _ Θ h_loc_11455 F₁ F₂ _ _ _ _ j₁ j₂ G₀ G₁ G₀' group_eq a b ζ σ₁ σ₂ hp₀ hp₁ hle ha hb hab
    hj₁ hj₂ h_loc_6297 h_lt_1193
  obtain ⟨Φ, _, _, i₁, i₂, μ, h_loc_11455⟩ := h_loc_11455
  have height_bound_prod : independent_embeddings i₁ i₂ := h_loc_11455.1
  have hle' : group_eq ≤ G₀' := correspondence_antitone Θ hp₀ hp₁ hle
  obtain ⟨β₀, hβ₀, h_arg_5655⟩ := h_loc_14536 E H Θ Φ i₁ i₂ μ G₀ G₀' h_loc_11455 hp₀
  obtain ⟨β₁, hβ₁, h_arg_8013⟩ := h_loc_14536 E H Θ Φ i₁ i₂ μ G₁ group_eq h_loc_11455 hp₁
  have h_ne_zero_748 : ∀ m, μ (Θ.r m) ≠ 0 := fun m => by simpa using Θ.exists_image_ne_zero m
  have h_ne_zero_497 : ∀ m, i₂ (Θ.r m) ≠ 0 := fun m => by simpa using Θ.exists_image_ne_zero m
  set y : Φ := β₁ / β₀ with hy
  have hy0 : y ≠ 0 := div_ne_zero hβ₁ hβ₀
  have hfix : ∀ (τ : Φ ≃ₐ[base_field] Φ), ∀ a ∈ G₀, ∀ b ∈ group_eq, (∀ x, τ (i₁ x) = i₁ (Θ.t a x)) →
      (∀ x, τ (i₂ x) = i₂ (Θ.t b x)) → τ y = y := by
    intro τ a' ha' b' hb' h₁ h₂
    have e₀ := h_arg_5655 τ a' ha' b' (hle' hb') h₁ h₂
    have e₁ := h_arg_8013 τ a' (hle ha') b' hb' h₁ h₂
    have h_ne_zero_351 : τ β₀ ≠ 0 := by simpa using hβ₀
    rw [hy, map_div₀, div_eq_div_iff h_ne_zero_351 hβ₀]
    apply mul_right_cancel₀ (h_ne_zero_748 b')
    linear_combination β₀ * e₁ - β₁ * e₀
  have hyS := h_loc_22416 E H Θ Φ i₁ i₂ G₀ group_eq y height_bound_prod hfix
  set F : IntermediateField base_field Φ :=
    IntermediateField.adjoin base_field (Set.range (i₁.comp j₁) ∪ Set.range (i₂.comp j₂)) with hF
  have hS : i₁ '' {x | ∀ a ∈ G₀, Θ.t a x = x} ∪ i₂ '' {x | ∀ b ∈ group_eq, Θ.t b x = x} =
      Set.range (i₁.comp j₁) ∪ Set.range (i₂.comp j₂) := by
    have e₁ : {x | ∀ a ∈ G₀, Θ.t a x = x} = Set.range j₁ := Set.ext fun x => (hj₁ x).symm
    have e₂ : {x | ∀ b ∈ group_eq, Θ.t b x = x} = Set.range j₂ := Set.ext fun x => (hj₂ x).symm
    rw [e₁, e₂, AlgHom.coe_comp, AlgHom.coe_comp, Set.range_comp, Set.range_comp]
  rw [hS] at hyS
  have h₁ : ∀ x, i₁.comp j₁ x ∈ F := fun x =>
    IntermediateField.subset_adjoin _ _ (Or.inl ⟨x, rfl⟩)
  have h₂ : ∀ x, i₂.comp j₂ x ∈ F := fun x =>
    IntermediateField.subset_adjoin _ _ (Or.inr ⟨x, rfl⟩)
  set k₁ := restrict_to_intermediate_field F (i₁.comp j₁) h₁
  set k₂ := restrict_to_intermediate_field F (i₂.comp j₂) h₂
  have h_loc_699 : independent_embeddings k₁ k₂ := embedding_compatibility i₁ i₂ j₁ j₂ height_bound_prod F hF h₁ h₂
  obtain ⟨σ', ⟨hσ'₁, h_arg_4335⟩, -⟩ := h_loc_14038 E E Φ i₁ i₂ height_bound_prod (Θ.t a) (AlgEquiv.refl)
  obtain ⟨τ', ⟨h_arg_8560, h_arg_8624⟩, -⟩ := h_loc_14038 E E Φ i₁ i₂ height_bound_prod (AlgEquiv.refl) (Θ.t b)
  obtain ⟨ρ, -, hρ⟩ := h_loc_14038 E E Φ i₁ i₂ height_bound_prod (Θ.t a) (Θ.t b)
  have hcomm : ∀ z, σ' (τ' z) = τ' (σ' z) := by
    have e₁ := hρ (τ'.trans σ') ⟨fun x => by simp [h_arg_8560, hσ'₁], fun x => by simp [h_arg_8624, h_arg_4335]⟩
    have e₂ := hρ (σ'.trans τ') ⟨fun x => by simp [h_arg_8560, hσ'₁], fun x => by simp [h_arg_8624, h_arg_4335]⟩
    intro z
    have := congrArg (fun e : Φ ≃ₐ[base_field] Φ => e z) (e₁.trans e₂.symm)
    simpa using this
  obtain ⟨σ, ⟨h_arg_7211, h_arg_3207⟩, -⟩ := h_loc_14038 F₁ F₂ F k₁ k₂ h_loc_699 σ₁ AlgEquiv.refl
  obtain ⟨τ, ⟨h_arg_9466, h_arg_6777⟩, -⟩ := h_loc_14038 F₁ F₂ F k₁ k₂ h_loc_699 AlgEquiv.refl σ₂
  have hk₁ : ∀ w, ((k₁ w : F) : Φ) = i₁ (j₁ w) := fun w => rfl
  have hk₂ : ∀ w, ((k₂ w : F) : Φ) = i₂ (j₂ w) := fun w => rfl
  have hσσ' : ∀ z : F, (σ z : Φ) = σ' z := by
    have e := IntermediateField.algHom_ext_of_eq_adjoin base_field hF (φ₁ := F.val.comp σ.toAlgHom)
      (φ₂ := σ'.toAlgHom.comp F.val) (by
        rintro _ (⟨w, rfl⟩ | ⟨w, rfl⟩)
        · change ((σ (k₁ w) : F) : Φ) = σ' (i₁ (j₁ w))
          rw [h_arg_7211, hk₁, h_loc_6297, hσ'₁]
        · change ((σ (k₂ w) : F) : Φ) = σ' (i₂ (j₂ w))
          rw [h_arg_3207, hk₂, h_arg_4335]
          simp only [AlgEquiv.coe_refl, id_eq])
    exact fun z => congrArg (fun f => f z) e
  have hττ' : ∀ z : F, (τ z : Φ) = τ' z := by
    have e := IntermediateField.algHom_ext_of_eq_adjoin base_field hF (φ₁ := F.val.comp τ.toAlgHom)
      (φ₂ := τ'.toAlgHom.comp F.val) (by
        rintro _ (⟨w, rfl⟩ | ⟨w, rfl⟩)
        · change ((τ (k₁ w) : F) : Φ) = τ' (i₁ (j₁ w))
          rw [h_arg_9466, hk₁, h_arg_8560]
          simp only [AlgEquiv.coe_refl, id_eq]
        · change ((τ (k₂ w) : F) : Φ) = τ' (i₂ (j₂ w))
          rw [h_arg_6777, hk₂, h_lt_1193, h_arg_8624])
    exact fun z => congrArg (fun f => f z) e
  obtain ⟨c, hc⟩ := exists_base_scalar_at_zero Θ
  have hr₀ : μ (Θ.r 0) = i₂ (Θ.r 0) := by rw [← hc, AlgHom.commutes, AlgHom.commutes]
  have h_loc_14825 : σ' β₁ = β₁ := by
    have e := h_arg_8013 σ' a ha 0 (zero_mem _) hσ'₁ (fun x => by rw [h_arg_4335, AlgEquiv.coe_refl, id_eq, zero_action_apply])
    rw [hr₀] at e
    exact mul_right_cancel₀ (h_ne_zero_497 0) e
  have h_ne_zero_351 : τ' β₀ * μ (Θ.r b) = β₀ * i₂ (Θ.r b) :=
    h_arg_5655 τ' 0 (zero_mem _) b hb (fun x => by rw [h_arg_8560, AlgEquiv.coe_refl, id_eq, zero_action_apply]) h_arg_8624
  have hζ : ζ ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hab
    exact Θ.exists_image_ne_zero b ((Θ.t a).injective (hab.trans (map_zero _).symm))
  have hζ' : algebraMap base_field Φ ζ ≠ 0 := (map_ne_zero _).mpr hζ
  have h_loc_19032 : σ' (μ (Θ.r b)) = algebraMap base_field Φ ζ * μ (Θ.r b) := by
    rw [h_loc_11455.2 σ' a 0 hσ'₁ (fun x => by rw [h_arg_4335, AlgEquiv.coe_refl, id_eq, zero_action_apply]), add_zero, hab,
      map_smul, Algebra.smul_def]
  have hσi : σ' (i₂ (Θ.r b)) = i₂ (Θ.r b) := by rw [h_arg_4335, AlgEquiv.coe_refl, id_eq]
  have hQ : σ' (τ' β₀) * (algebraMap base_field Φ ζ * μ (Θ.r b)) = σ' β₀ * i₂ (Θ.r b) := by
    rw [← h_loc_19032, ← hσi, ← map_mul, ← map_mul, h_ne_zero_351]
  have hT : τ' β₀ = β₀ * i₂ (Θ.r b) / μ (Θ.r b) := eq_div_of_mul_eq (h_ne_zero_748 b) h_ne_zero_351
  have hQ' : σ' (τ' β₀) = σ' β₀ * i₂ (Θ.r b) / (algebraMap base_field Φ ζ * μ (Θ.r b)) :=
    eq_div_of_mul_eq (mul_ne_zero hζ' (h_ne_zero_748 b)) hQ
  have hP : σ' β₀ ≠ 0 := (map_ne_zero _).mpr hβ₀
  have hX : τ' β₁ ≠ 0 := (map_ne_zero _).mpr hβ₁
  have key : σ' (τ' y) * y = algebraMap base_field Φ ζ * (σ' y * τ' y) := by
    rw [hy, map_div₀, map_div₀, map_div₀, hcomm β₁, h_loc_14825, hQ', hT]
    have := h_ne_zero_497 b
    have := h_ne_zero_748 b
    field_simp
  refine ⟨F, inferInstance, inferInstance, k₁, k₂, σ, τ, ⟨y, hyS⟩, h_loc_699, h_arg_7211,
    fun x => by rw [h_arg_3207, AlgEquiv.coe_refl, id_eq], fun x => by rw [h_arg_9466, AlgEquiv.coe_refl, id_eq], h_arg_6777, ?_, ?_⟩
  · intro h
    exact hy0 (congrArg Subtype.val h)
  · apply Subtype.ext
    have hA : ((algebraMap base_field F ζ : F) : Φ) = algebraMap base_field Φ ζ := rfl
    have hM : ∀ u v : F, ((u * v : F) : Φ) = (u : Φ) * v := fun _ _ => rfl
    rw [hM, hM, hM, hA, hσσ', hσσ', hττ']
    exact key

end w_arith.AbelianHeights_1.Dual
