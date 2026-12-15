module
public import P.ExistsNormalClosureValuations_M34591
public import P.AlgebraMapMemAdjoin_M60249
public import P.ExistsUniformTraceBound_M25804
public import P.ValueProductDualDerivations_M91665

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.RelativeForm_1
open w_arith.AbelianHeights_1.Neron_1 w_arith.AbelianHeights_1.Dual w_arith.AbelianHeights_1.intermediate_field_valuation_condition_39 ArithmeticBasis

public theorem orbit_label_of_integrality : WittHomogeneityHypotheses → arithmetic_dedekind_polynomial_condition → ded_100 → number_field_local_condition_1 → orbit_label_condition := by
  intro k h_loc_4808 hV hX K _ A m hm hg
  obtain ⟨F, _, _, ψ, hψ, hcov, hreg, hsum⟩ := exists_normal_closure_valuations k K A m hm hg
  have hbase : ∀ {Ω Ω' : Type} [Field Ω] [Algebra base_field Ω] [Field Ω'] [Algebra base_field Ω'] (l : Ω →ₐ[base_field] Ω'),
      (l : Ω →+* Ω').comp ((algebraMap base_field Ω).comp (algebraMap K base_field)) =
        (algebraMap base_field Ω').comp (algebraMap K base_field) := fun l => by
    rw [← RingHom.comp_assoc, l.comp_algebraMap]
  refine ⟨F, _, _, ψ, hψ, hcov, fun {_} => ⟨fun P χ hP => ?_, fun P R χ χ' B hP hR hB hind => ?_⟩⟩
  · obtain ⟨b, hb, hbv⟩ := hX K A.coordinate_field_of_two_families F (algebraMap K base_field) ψ hψ χ
      ((k.finite_valuation_data K ℂ A (exists_valuation_adapted_coordinates K)).2.1 P χ hP).1
    obtain ⟨-, ι, P₁, h₁, h₂⟩ := hsum
    have e : A.map_points (b : F →+* ℂ) (hbase b) P₁ = P := by
      have := ((k.finite_valuation_data K F A _).2.2.2 ℂ _ _ (hbase b)).2 _ _ h₁
      rw [hb] at this
      exact ((k.finite_valuation_data K ℂ A (exists_valuation_adapted_coordinates K)).1 χ ((k.finite_valuation_data K ℂ A (exists_valuation_adapted_coordinates K)).2.1 P χ hP).1).unique this hP
    have := ((k.finite_valuation_data K F A _).2.2.2 ℂ _ _ (hbase b)).2 _ _ h₂
    rw [map_neg, e] at this
    exact ⟨_, this, fun y => hbv _⟩
  have hχ := ((k.finite_valuation_data K ℂ A (exists_valuation_adapted_coordinates K)).2.1 P χ hP).1
  have hχ' := ((k.finite_valuation_data K ℂ A (exists_valuation_adapted_coordinates K)).2.1 R χ' hR).1
  obtain ⟨b, hb, hbv⟩ := hX K A.coordinate_field_of_two_families F (algebraMap K base_field) ψ hψ χ hχ
  obtain ⟨b', hb', h_mem_1908⟩ := hX K A.coordinate_field_of_two_families F (algebraMap K base_field) ψ hψ χ' hχ'
  have hdis : compatible_field_embeddings b b' := by
    refine local_section_matrix_bound k.intermediate_field_integral_condition hreg.1 b b' ?_
    have := algebraic_independent_of_range_subset (b' : F →+* ℂ) B
      (fun e => IntermediateField.adjoin_le_iff.2 (by rintro _ ⟨y, rfl⟩; exact hB y) (h_mem_1908 e)) hind
    rw [← hb] at this
    exact this
  obtain ⟨Φ, _, _, i₁, i₂, μ, P₀, Q₀, height_bound_prod, h₁, h₂, h₃, complex_function_pairing⟩ := exi_114 k hψ hreg hsum
  obtain ⟨l, hl₁, hl₂⟩ := ((k.valuation_measure_criterion_1 F F).2 ℂ b b').2.2 Φ i₁ i₂ height_bound_prod hdis
  have htop := (((k.valuation_measure_criterion_1 F F).2 Φ i₁ i₂).2.1.1 height_bound_prod).2
  have c₁ : (l : Φ →+* ℂ).comp ((i₁ : F →+* Φ).comp ψ) = χ := by
    rw [← hb]; ext y; exact congrArg (fun f : F →ₐ[base_field] ℂ => f (ψ y)) hl₁
  have c₂ : (l : Φ →+* ℂ).comp ((i₂ : F →+* Φ).comp ψ) = χ' := by
    rw [← hb']; ext y; exact congrArg (fun f : F →ₐ[base_field] ℂ => f (ψ y)) hl₂
  have push := ((k.finite_valuation_data K Φ A _).2.2.2 ℂ (l : Φ →+* ℂ) _ (hbase l)).2
  have e₁ : A.map_points (l : Φ →+* ℂ) (hbase l) P₀ = P := by
    have := push _ _ h₁
    rw [c₁] at this
    exact ((k.finite_valuation_data K ℂ A (exists_valuation_adapted_coordinates K)).1 χ hχ).unique this hP
  have e₂ : A.map_points (l : Φ →+* ℂ) (hbase l) Q₀ = R := by
    have := push _ _ h₂
    rw [c₂] at this
    exact ((k.finite_valuation_data K ℂ A (exists_valuation_adapted_coordinates K)).1 χ' hχ').unique this hR
  have exists_ad_nilpotent_eigenvector_of_row_pairings := push _ _ h₃
  rw [map_add, e₁, e₂] at exists_ad_nilpotent_eigenvector_of_row_pairings
  have hsub : IntermediateField.adjoin base_field (Set.range (l.comp i₁) ∪ Set.range (l.comp i₂)) ≤
      IntermediateField.adjoin base_field (Set.range χ ∪ Set.range χ') := by
    rw [hl₁, hl₂, IntermediateField.adjoin_le_iff]
    rintro _ (⟨z, rfl⟩ | ⟨z, rfl⟩)
    · exact IntermediateField.adjoin_le_iff.2 (Set.subset_union_left.trans (IntermediateField.subset_adjoin _ _)) (hbv z)
    · exact IntermediateField.adjoin_le_iff.2 (Set.subset_union_right.trans (IntermediateField.subset_adjoin _ _)) (h_mem_1908 z)
  refine ⟨_, exists_ad_nilpotent_eigenvector_of_row_pairings, fun y => hsub (algebra_map_mem_adjoin i₁ i₂ l htop _), fun D hD => ?_⟩
  have h_inj_21 : AlgebraicIndependent base_field (χ' ∘ fun j => (m.coord j : A.coordinate_field_of_two_families)) := by
    rw [← hb']
    exact hreg.1.1.map' (f := b') b'.toRingHom.injective
  choose E _ hE using fun i : Fin A.dim => (h_loc_4808 (Fin A.dim) _).1 ⊥ (fun j => if i = j then 1 else 0)
    (algebraic_independent_bot h_inj_21)
  have hz : ∀ i j, D i ((l : Φ →+* ℂ) ((i₂ : F →+* Φ) (ψ (m.coord j)))) = 0 := fun i j => by
    rw [show (l : Φ →+* ℂ) ((i₂ : F →+* Φ) (ψ (m.coord j))) = χ' (m.coord j) from RingHom.congr_fun c₂ _]
    exact hD i _
  have hz' : ∀ i j, E i ((l : Φ →+* ℂ) ((i₂ : F →+* Φ) (ψ (m.coord j)))) = if i = j then 1 else 0 := fun i j => by
    rw [show (l : Φ →+* ℂ) ((i₂ : F →+* Φ) (ψ (m.coord j))) = χ' (m.coord j) from RingHom.congr_fun c₂ _]
    exact hE i j
  have h_loc_5765 : ∀ i c, Fin.append D E i ((l : Φ →+* ℂ) (algebraMap base_field Φ c)) = 0 := fun i c => by
    rw [show (l : Φ →+* ℂ) (algebraMap base_field Φ c) = algebraMap base_field ℂ c from l.commutes c]
    exact Derivation.map_algebraMap _ _
  have h_subset_62 : ∀ (φ₁ φ' : Φ) (x₁ x' : Fin (A.dim + A.dim) → Φ), gram_form_eq_quadratic_of_sum base_field φ₁ x₁ = gram_form_eq_quadratic_of_sum base_field φ' x' →
      value_1 φ₁ x₁ (l : Φ →+* ℂ) (Fin.append D E) = value_1 φ' x' (l : Φ →+* ℂ) (Fin.append D E) :=
    fun φ₁ φ' x₁ x' => ((hV base_field Φ (A.dim + A.dim) φ₁ x₁ (l : Φ →+* ℂ) (Fin.append D E) 1 0).1 h_loc_5765).1 φ' x'
  have eva_108 : (l : Φ →+* ℂ) ((i₂ : F →+* Φ) (ψ m.coeff)) ≠ 0 := (map_ne_zero _).2 ((map_ne_zero _).2 hreg.2.1)
  have e₁ : value_1 (μ (ψ m.coeff) * i₂ (ψ m.coeff))
      (Fin.append (μ ∘ fun j => ψ (m.coord j)) (i₂ ∘ fun j => ψ (m.coord j))) (l : Φ →+* ℂ) (Fin.append D E) =
      (l : Φ →+* ℂ) ((i₂ : F →+* Φ) (ψ m.coeff)) *
        value_1 (m.coeff : A.coordinate_field_of_two_families) (fun j => m.coord j) ((l : Φ →+* ℂ).comp ((μ : F →+* Φ).comp ψ)) D :=
    value_product_dual_derivations _ _ _ _ _ _ _ hz hz'
  have e₂ : ∀ f : Φ, value_1 (f * i₂ (ψ m.coeff))
      (Fin.append (i₁ ∘ fun j => ψ (m.coord j)) (i₂ ∘ fun j => ψ (m.coord j))) (l : Φ →+* ℂ) (Fin.append D E) =
      (l : Φ →+* ℂ) ((i₂ : F →+* Φ) (ψ m.coeff)) * value_1 f (i₁ ∘ fun j => ψ (m.coord j)) (l : Φ →+* ℂ) D :=
    fun f => value_product_dual_derivations _ _ _ _ _ _ _ hz hz'
  have v₁ : value_1 (i₁ (ψ m.coeff)) (i₁ ∘ fun j => ψ (m.coord j)) (l : Φ →+* ℂ) D =
      value_1 (m.coeff : A.coordinate_field_of_two_families) (fun j => m.coord j) χ D := by
    rw [← c₁]; rfl
  rcases complex_function_pairing with h | h
  · left
    have := e₁.symm.trans ((h_subset_62 _ _ _ _ h).trans (e₂ _))
    rw [v₁] at this
    exact mul_left_cancel₀ eva_108 this
  · right
    have h' : paired_differential_wedge μ i₂ (ψ m.coeff) (fun j => ψ (m.coord j)) = gram_form_eq_quadratic_of_sum base_field
        (-i₁ (ψ m.coeff) * i₂ (ψ m.coeff))
        (Fin.append (i₁ ∘ fun j => ψ (m.coord j)) (i₂ ∘ fun j => ψ (m.coord j))) := by
      rw [h]; simp only [paired_differential_wedge, gram_form_eq_quadratic_of_sum, neg_mul, neg_smul]
    have := e₁.symm.trans ((h_subset_62 _ _ _ _ h').trans (e₂ _))
    have v₂ : value_1 (-i₁ (ψ m.coeff)) (i₁ ∘ fun j => ψ (m.coord j)) (l : Φ →+* ℂ) D =
        -value_1 (m.coeff : A.coordinate_field_of_two_families) (fun j => m.coord j) χ D := by
      rw [← v₁]; simp only [value_1, map_neg, neg_mul]
    rw [v₂] at this
    exact mul_left_cancel₀ eva_108 this

end w_arith.AbelianHeights_1.RelativeForm_1
