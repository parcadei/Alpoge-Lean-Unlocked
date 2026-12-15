import P.Bounded_M75760

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.ValuedSubspaces.AdmissibleScale

open Module IntermediateFieldIndependence_2 IntermediateField discriminant_error_bound
open scoped NNReal Classical Matrix

section

variable {F F' W W' : Type} [Field F] [Field F'] [AddCommGroup W] [Module F W] [AddCommGroup W'] [Module F' W']
  {V : ValuationSubring F} {V' : ValuationSubring F'} {S S' : Set W} {a a' c : F} {s w : W}

theorem exists_finite_eval_expansion (a : F) (h : s ∈ S) : a • s ∈ map_aeval_eq_zero_of_ker_le V a S := Submodule.subset_span ⟨s, h, rfl⟩

theorem smul_mem_of_div_mem {U : Submodule V W} (ha : a ≠ 0) (hc : c / a ∈ V) (h : a • s ∈ U) : c • s ∈ U := by
  have := smul_mem_integral_differential_span hc h
  rwa [smul_smul, div_mul_cancel₀ _ ha] at this

theorem smul_mem_scaled_chart_1 (ha : a ≠ 0) (hc : c / a ∈ V) (h : s ∈ S) : c • s ∈ map_aeval_eq_zero_of_ker_le V a S := smul_mem_of_div_mem ha hc (exists_finite_eval_expansion a h)

theorem chart_bound_le_of_column_choice {U : Submodule V W} (h : ∀ s ∈ S, a • s ∈ U) : map_aeval_eq_zero_of_ker_le V a S ≤ U :=
  Submodule.span_le.2 <| by
    rintro _ ⟨s, hs, rfl⟩
    exact h s hs

theorem germ_bound_of_dvd (h : S ⊆ S') : map_aeval_eq_zero_of_ker_le V a S ≤ map_aeval_eq_zero_of_ker_le V a S' := chart_bound_le_of_column_choice fun _ hs => exists_finite_eval_expansion a (h hs)

theorem chart_mono_of_div_mem (ha : a' ≠ 0) (hc : a / a' ∈ V) : map_aeval_eq_zero_of_ker_le V a S ≤ map_aeval_eq_zero_of_ker_le V a' S := chart_bound_le_of_column_choice fun _ hs => smul_mem_scaled_chart_1 ha hc hs

theorem exists_small_principal_multiple : map_aeval_eq_zero_of_ker_le V 1 S = .span V S := by simp [map_aeval_eq_zero_of_ker_le]

theorem chart_insert : map_aeval_eq_zero_of_ker_le V a (insert s S) = map_aeval_eq_zero_of_ker_le V a {s} ⊔ map_aeval_eq_zero_of_ker_le V a S := by
  rw [map_aeval_eq_zero_of_ker_le, map_aeval_eq_zero_of_ker_le, map_aeval_eq_zero_of_ker_le, ← Submodule.span_union, ← Set.image_union, Set.singleton_union]

theorem tensor_map_of_pure_tensor_formula (σ : F →+* F') (hV : ∀ a ∈ V, σ a ∈ V') (T : W →+ W') (hT : ∀ (a : F) w, T (a • w) = σ a • T w)
    {U : Submodule V' W'} (h : ∀ s ∈ S, T s ∈ U) (hw : w ∈ Submodule.span V S) : T w ∈ U := by
  induction hw using Submodule.span_induction with
  | mem s hs => exact h s hs
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact U.add_mem hx hy
  | smul e x _ hx => exact (hT e x).symm ▸ smul_mem_integral_differential_span (hV e e.2) hx

theorem linear_mem_lifts_of_bounded [Module F W'] (T : W →ₗ[F] W') {U : Submodule V W'} (h : ∀ s ∈ S, T s ∈ U)
    (hw : w ∈ Submodule.span V S) : T w ∈ U :=
  tensor_map_of_pure_tensor_formula (RingHom.id F) (fun _ h => h) T.toAddMonoidHom T.map_smul h hw

theorem map_mem_of_scaled_generators [Module F W'] (T : W →ₗ[F] W') {U : Submodule V W'} (h : ∀ s ∈ S, a • T s ∈ U)
    (hw : w ∈ map_aeval_eq_zero_of_ker_le V a S) : T w ∈ U :=
  linear_mem_lifts_of_bounded T (by rintro _ ⟨s, hs, rfl⟩; exact (T.map_smul a s).symm ▸ h s hs) hw

theorem smul_mem_of_mem_span {U : Submodule V W} (c : F) (h : ∀ s ∈ S, c • s ∈ U) (hw : w ∈ Submodule.span V S) : c • w ∈ U :=
  linear_mem_lifts_of_bounded (c • (LinearMap.id : W →ₗ[F] W)) h hw

theorem smul_mem_of_generator_smul_mem {U : Submodule V W} (c : F) (h : ∀ s ∈ S, (c * a) • s ∈ U) (hw : w ∈ map_aeval_eq_zero_of_ker_le V a S) : c • w ∈ U :=
  smul_mem_of_mem_span c (by rintro _ ⟨s, hs, rfl⟩; exact (smul_smul c a s).symm ▸ h s hs) hw

theorem smul_mem_linearized_chart (σ : F →+* F') (hV : ∀ a ∈ V, σ a ∈ V') (T : W →+ W') (hT : ∀ (a : F) w, T (a • w) = σ a • T w)
    (c : F') {S' : Set W'} (h : ∀ s ∈ S, T s ∈ S') (hw : w ∈ map_aeval_eq_zero_of_ker_le V a S) : c • T w ∈ map_aeval_eq_zero_of_ker_le V' (c * σ a) S' :=
  smul_mem_of_generator_smul_mem c (a := σ a) (fun _ hs => exists_finite_eval_expansion _ hs) <| tensor_map_of_pure_tensor_formula σ hV T hT
    (by rintro _ ⟨s, hs, rfl⟩; exact (hT a s).symm ▸ exists_finite_eval_expansion _ (h s hs)) hw

end

theorem Loc.map {Ω F F' : Type} [Field Ω] [Field F] [Field F'] [Algebra Ω F] [Algebra Ω F'] {ρ ρ' N : ℕ}
    {V : ValuationSubring F} {V' : ValuationSubring F'} {κ : Fin ρ → Ω} {κ' : Fin ρ' → Ω} {E G G' : Set (GermExpressionBound F ρ)}
    {E₁ H H' : Set (GermExpressionBound F' ρ')} {Λ : Set (F × F)} {Λ' : Set (F' × F')} {p l : GermExpressionBound F ρ} {u ξ z m : F}
    (h : Loc V N κ E G G' Λ p l u ξ z m) (σ : F →+* F') (hV : ∀ a ∈ V, σ a ∈ V') (T : GermExpressionBound F ρ →+ GermExpressionBound F' ρ')
    (hT : ∀ (a : F) w, T (a • w) = σ a • T w) (h2 : ∀ g, (T g).2 = σ g.2)
    (hκ : ∀ g, lie_representation_of_adjoint_generation κ' (T g) = Prod.map σ σ (lie_representation_of_adjoint_generation κ g)) (c : F') (hE : ∀ e ∈ E, T e ∈ E₁)
    (hΛ : ∀ ω ∈ Λ, Prod.map σ σ ω ∈ Λ') (hG : ∀ g ∈ H, g ∈ map_aeval_eq_zero_of_ker_le V' c (T '' G))
    (hG' : Submodule.span V' H' = map_aeval_eq_zero_of_ker_le V' c (T '' G')) :
    Loc V' N κ' E₁ H H' Λ' (T p) (T l) (c * σ u) (σ ξ) (σ z) (σ m) := by
  have pr : ∀ (c : F') (a : F) ω, ω ∈ map_aeval_eq_zero_of_ker_le V a Λ → c • Prod.map σ σ ω ∈ map_aeval_eq_zero_of_ker_le V' (c * σ a) Λ' := fun c a ω hω =>
    smul_mem_linearized_chart σ hV (σ.toAddMonoidHom.prodMap σ.toAddMonoidHom) (fun a w => by ext <;> simp) c hΛ hω
  have e : c * σ u * σ ξ = c * σ (u * ξ) := by rw [map_mul, mul_assoc]
  refine ⟨hV _ h.hermitian_pairing_eq_twice_norm_sq, by simpa using hV _ h.adjoint_conjugate_bracket_coordinates, by simpa using hV _ h.mm, by rw [h2, h.one, map_one],
    fun g hg => ?_, fun g hg => ?_, by simpa [hκ] using pr 1 _ _ h.lie_representation_mem_chart, fun v wed_100 => ?_, ?_⟩
  · refine map_mem_of_scaled_generators (LinearMap.id - (LinearMap.snd F' _ _).smulRight (T l)) ?_ (hG g hg)
    rintro _ ⟨g, hg, rfl⟩
    have := smul_mem_linearized_chart σ hV T hT c (S' := insert (σ z • T p) E₁) ?_ (h.sec g hg)
    · simpa [e, hT, h2] using this
    · rintro _ (rfl | hs)
      · exact Or.inl (hT _ _)
      · exact Or.inr (hE _ hs)
  · refine map_mem_of_scaled_generators (germ_pair_linear_map κ') ?_ (hG g hg)
    rintro _ ⟨g, hg, rfl⟩
    rw [adjoint_generation_eq, hκ, e]
    exact pr _ _ _ (h.log g hg)
  · refine chart_bound_le_of_column_choice ?_ (hG' ▸ Submodule.subset_span wed_100)
    rintro _ ⟨g, hg, rfl⟩
    obtain ⟨y, hy, y', hy', rfl⟩ := Submodule.mem_sup.1 (h.sub g hg)
    rw [map_add, smul_add, e]
    exact Submodule.add_mem_sup (smul_mem_linearized_chart σ hV T hT c (by simp) hy) (smul_mem_linearized_chart σ hV T hT c hE hy')
  · obtain ⟨y, hy, y', hy', hp⟩ := Submodule.mem_sup.1 h.gen
    rw [mul_smul, ← hT, ← hp, map_add, smul_add, e, hG']
    refine Submodule.add_mem_sup ?_ (smul_mem_linearized_chart σ hV T hT c hE hy')
    simpa using smul_mem_linearized_chart σ hV T hT c (a := 1) (fun s hs => Set.mem_image_of_mem T hs) (exists_small_principal_multiple.ge hy)

end w_arith.ValuedFieldExtensions_5.ValuedSubspaces.AdmissibleScale
