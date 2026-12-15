import P.ArithmeticGeometryCondition_M74193

namespace AbelianSetting_1.SemiAbelianExtension

open CategoryTheory AlgebraicGeometry MonObj MvPolynomial Corollaries_1.LogCotangent_1

noncomputable section

namespace arithmetic_geometry_condition_2

variable {K : Ground_1} {r : ℕ} {κ : Type} (ρ : κ → MvPolynomial (Fin (r + 1)) K) (o : Fin (r + 1))

abbrev affine_chart_to_sections : Type := MvPolynomial (Fin (r + 1)) K ⧸ Ideal.span (insert (X o - 1) (Set.range ρ))

def upper_triangular_entry_1 (i : Fin (r + 1)) : affine_chart_to_sections ρ o := Ideal.Quotient.mk _ (X i)

variable {ρ o}

theorem aeval_chart_eq_quotient (p : MvPolynomial (Fin (r + 1)) K) :
    aeval (upper_triangular_entry_1 ρ o) p = Ideal.Quotient.mk _ p := by
  have : aeval (upper_triangular_entry_1 ρ o) = Ideal.Quotient.mkₐ K (Ideal.span (insert (X o - 1) (Set.range ρ))) :=
    MvPolynomial.algHom_ext fun i => by simp [upper_triangular_entry_1]
  rw [this, Ideal.Quotient.mkₐ_eq_mk]

theorem upper_triangular_entry_diag : upper_triangular_entry_1 ρ o o = 1 := by
  rw [upper_triangular_entry_1, ← sub_eq_zero, ← map_one (Ideal.Quotient.mk _), ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span (Set.mem_insert _ _)

theorem aeval_relation_eq_zero (i : κ) : aeval (upper_triangular_entry_1 ρ o) (ρ i) = 0 := by
  rw [aeval_chart_eq_quotient, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span (Set.mem_insert_of_mem _ ⟨i, rfl⟩)

variable {R : Type} [CommRing R] [Algebra K R]

def blowup_chart_coordinate_1 (x : Fin (r + 1) → R) (h₁ : x o = 1) (h : ∀ i, aeval x (ρ i) = 0) : affine_chart_to_sections ρ o →ₐ[K] R :=
  Ideal.Quotient.liftₐ _ (aeval x) fun p hp => by
    refine Submodule.span_induction (fun q hq => ?_) (map_zero _) (fun a b _ _ ha hb => by
      rw [map_add, ha, hb, add_zero]) (fun a b _ hb => by rw [smul_eq_mul, map_mul, hb, mul_zero]) hp
    rcases hq with rfl | ⟨i, rfl⟩
    · simp [h₁]
    · exact h i

theorem chart_coordinate_apply (x : Fin (r + 1) → R) (h₁ : x o = 1) (h : ∀ i, aeval x (ρ i) = 0) (i : Fin (r + 1)) :
    blowup_chart_coordinate_1 x h₁ h (upper_triangular_entry_1 ρ o i) = x i :=
  (Ideal.Quotient.lift_mk _ _ _).trans (aeval_X x i)

theorem chart_hom_ext_2 {f g : affine_chart_to_sections ρ o →ₐ[K] R} (h : ∀ i, f (upper_triangular_entry_1 ρ o i) = g (upper_triangular_entry_1 ρ o i)) :
    f = g :=
  Ideal.Quotient.algHom_ext _ (MvPolynomial.algHom_ext h)

variable {G : SemiAbelianExtension K} (T : PolynomialGroupFunctor ρ)
  (ψ : ∀ (R : Type) [CommRing R] [Algebra K R], T.WittCoordinateLift R ≃+ Additive (Over.mk (specMap_1 (algebraMap K R)) ⟶ G.X))

def ring_relation_condition : Prop :=
  ∀ (R S : Type) [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] (f : R →ₐ[K] S) (P : T.WittCoordinateLift R),
    (ψ S (T.map f P)).toMul.left = specMap_1 (f : R →+* S) ≫ (ψ R P).toMul.left

variable {T} (ho : T.AnalyticGroupCoordinatesAtOne o)

def affine_chart_witt_lift : T.WittCoordinateLift (affine_chart_to_sections ρ o) :=
  (T.exists_etale_solution ho upper_triangular_entry_diag aeval_relation_eq_zero).choose

theorem etale_solution_upper_triangular : T.EtaleSolution (affine_chart_witt_lift ho) o (upper_triangular_entry_1 ρ o) :=
  (T.exists_etale_solution ho upper_triangular_entry_diag aeval_relation_eq_zero).choose_spec

def localization_to_function_field : Spec (.of (affine_chart_to_sections ρ o)) ⟶ G.X.left :=
  (ψ _ (affine_chart_witt_lift ho)).toMul.left

theorem chart_map_comp_structure : localization_to_function_field ψ ho ≫ G.X.hom = specMap_1 (algebraMap K (affine_chart_to_sections ρ o)) :=
  Over.w (ψ _ (affine_chart_witt_lift ho)).toMul

variable {ψ}

theorem witt_lift_ext_left {P Q : T.WittCoordinateLift R} (h : (ψ R P).toMul.left = (ψ R Q).toMul.left) : P = Q :=
  (ψ R).injective (Additive.toMul.injective (Over.OverMorphism.ext h))

theorem etale_reindex_comp_localization (hψ : ring_relation_condition T ψ) {P : T.WittCoordinateLift R} {x} (h : T.EtaleSolution P o x) :
    (ψ R P).toMul.left = specMap_1 (blowup_chart_coordinate_1 x (T.etale_solution_reindex_iff h).1 (T.etale_solution_reindex_iff h).2 : affine_chart_to_sections ρ o →+* R) ≫ localization_to_function_field ψ ho := by
  have e : T.map (blowup_chart_coordinate_1 x (T.etale_solution_reindex_iff h).1 (T.etale_solution_reindex_iff h).2) (affine_chart_witt_lift ho) = P := by
    refine T.ext (T.etale_solution_map_iff _ (etale_solution_upper_triangular ho)) ?_
    convert h using 1
    exact funext fun i => chart_coordinate_apply _ _ _ i
  have := hψ _ R (blowup_chart_coordinate_1 x (T.etale_solution_reindex_iff h).1 (T.etale_solution_reindex_iff h).2) (affine_chart_witt_lift ho)
  rw [e] at this
  exact this

theorem localization_cancel_right (hψ : ring_relation_condition T ψ) {R : CommRingCat} (g₁ g₂ : Spec R ⟶ Spec (.of (affine_chart_to_sections ρ o)))
    (h : g₁ ≫ localization_to_function_field ψ ho = g₂ ≫ localization_to_function_field ψ ho) : g₁ = g₂ := by
  rw [← Spec.map_preimage g₁, ← Spec.map_preimage g₂]
  set φ₁ := (Spec.preimage g₁).hom
  set φ₂ := (Spec.preimage g₂).hom
  letI : Algebra K R := (φ₁.comp (algebraMap K (affine_chart_to_sections ρ o))).toAlgebra
  have hc : φ₂.comp (algebraMap K (affine_chart_to_sections ρ o)) = φ₁.comp (algebraMap K (affine_chart_to_sections ρ o)) := by
    have := congrArg (· ≫ G.X.hom) h
    simp only [Category.assoc, chart_map_comp_structure] at this
    rw [← Spec.map_preimage g₁, ← Spec.map_preimage g₂, specMap_1, ← Spec.map_comp, ← Spec.map_comp] at this
    exact (congrArg CommRingCat.Hom.hom (Spec.map_injective this)).symm
  let f₁ : affine_chart_to_sections ρ o →ₐ[K] R := { φ₁ with commutes' := fun _ => rfl }
  let f₂ : affine_chart_to_sections ρ o →ₐ[K] R := { φ₂ with commutes' := fun a => congrArg (· a) hc }
  have e : T.map f₁ (affine_chart_witt_lift ho) = T.map f₂ (affine_chart_witt_lift ho) := by
    refine witt_lift_ext_left (ψ := ψ) ?_
    rw [hψ, hψ]
    have h' := h
    rw [← Spec.map_preimage g₁, ← Spec.map_preimage g₂] at h'
    exact h'
  have a₁ := T.etale_solution_map_iff f₁ (etale_solution_upper_triangular ho)
  have a₂ := T.etale_solution_map_iff f₂ (etale_solution_upper_triangular ho)
  rw [e] at a₁
  have hx := T.integral_scheme_condition_1 a₁ a₂
  simp only [upper_triangular_entry_diag, map_one, one_smul] at hx
  have : f₁ = f₂ := chart_hom_ext_2 fun i => congrFun hx i
  congr 1
  ext1
  exact congrArg AlgHom.toRingHom this

end arithmetic_geometry_condition_2

end

end AbelianSetting_1.SemiAbelianExtension
