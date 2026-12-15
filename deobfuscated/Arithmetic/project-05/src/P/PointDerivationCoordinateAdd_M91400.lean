module
public import P.NonarchimedeanPlaceBound_M37235
public import P.FiniteDerivationApply_M13118
public import P.DerivationExtensionCompatibility_M64960

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1.has_normalized_valuation
open w_arith.V.EffectiveForm_1

section Conj
variable {S : SmoothHomogeneousPresentation} {Ω : Type} [Field Ω] [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω]

private def galois_derivation_action (σ : Ω ≃ₐ[S.E] Ω) (D : Derivation S.E Ω Ω) : Derivation S.E Ω Ω where
  toFun x := σ (D (σ.symm x))
  map_add' x y := by simp only [map_add]
  map_smul' c x := by simp only [map_smul, Derivation.map_smul, RingHom.id_apply]
  map_one_eq_zero' := by simp
  leibniz' x y := by
    show σ (D (σ.symm (x * y))) = x * σ (D (σ.symm y)) + y * σ (D (σ.symm x))
    simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add, AlgEquiv.apply_symm_apply]

private theorem conjugate_point_derivation_coordinate (σ : Ω ≃ₐ[S.E] Ω) (D : Derivation S.E Ω Ω) (Q : S.G.FieldValuedPoint Ω) (b : Fin S.ω.g) :
    S.point_derivation_coordinate (galois_derivation_action σ D) (S.G.map S.homogeneous ((σ : Ω →ₐ[S.E] Ω).restrictScalars S.k) Q) b =
      σ (S.point_derivation_coordinate D Q b) :=
  S.G.base_change_of_compatible_maps S.homogeneous ((σ : Ω →ₐ[S.E] Ω).restrictScalars S.k) b (D.restrictScalars S.k)
    ((galois_derivation_action σ D).restrictScalars S.k) (fun t => by
      show σ (D (σ.symm (σ t))) = σ (D t)
      rw [AlgEquiv.symm_apply_apply]) Q

private theorem point_derivation_coordinate_add (D : Derivation S.E Ω Ω) (A B : S.G.FieldValuedPoint Ω) :
    S.point_derivation_coordinate D (A + B) = S.point_derivation_coordinate D A + S.point_derivation_coordinate D B := by
  funext a
  simp [SmoothHomogeneousPresentation.point_derivation_coordinate, map_add]

end Conj

open growth_duality_valuation_bound in
theorem growth_duality_for_homogeneous_points {G : ℕ → ℕ} (hG : Num_100 G) (hT : GrowthDualityHypotheses G) {S : SmoothHomogeneousPresentation} {g : ℕ} {θ : S.k}
    (hS : S.homogeneous_chart_data g θ) {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] {P : S.G.FieldValuedPoint Ω} {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → Ω}
    {T : Finset (Fin (S.r + 1))} (hP : S.field_point_coordinate_condition_1 g P o ξ T) (hbasis : IsTranscendenceBasis S.E fun t : T => ξ t)
    {C : IntermediateField S.E Ω} (Γ : S.FieldPointCoordinateData (G g) θ P o ξ C) :
    ∃ (a : ℕ) (w : Fin a → Ω), AlgebraicIndependent ℚ w ∧
      (∀ (σ : Ω ≃ₐ[S.E] Ω) (s : S.G.FieldValuedPoint S.E),
        S.G.map S.homogeneous ((σ : Ω →ₐ[S.E] Ω).restrictScalars S.k) P = P + S.const Ω s → ∀ i, σ (w i) = w i) ∧
      ∀ (m : ℕ) (x : C), g ≤ m → Alg_102 m (fun t : T => ξ t) (algebraMap C Ω x) →
        Alg_102 (G^[40] m) w (algebraMap C Ω x) := by
  classical
  obtain ⟨hch, h_loc_10457, -, log_height_le_of_size_bound⟩ := hP
  obtain ⟨_, h_loc_5004, -⟩ := id hS
  have hr : S.r + 1 ≤ g := h_loc_5004.2.2.2.1
  have hL : Pol_100.EquivariantRadialContraction G := hT.1
  have : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  have : Algebra.IsAlgebraic ℚ S.E := Algebra.IsAlgebraic.trans ℚ S.k S.E
  have h_mem_229 : IsTranscendenceBasis ℚ (fun t : T => ξ t) := is_transcendence_basis_over_rat hbasis
  have hy₁ : AlgebraicIndependent ℚ (fun t : T => ξ t) := h_mem_229.1
  have hTcard : Fintype.card T ≤ S.r + 1 := by
    rw [Fintype.card_coe]
    simpa using T.card_le_univ
  have height_linear_forms_le : ∀ {x : ℕ} (k : ℕ), 1 ≤ k → x ≤ g + 1 → x ≤ G^[k] g := fun k hk hx =>
    hx.trans ((hG.add_le_iterate_succ_of_le_iterate_2 1 g).trans (hG.iterate_le_size_add_mul hk le_rfl))
  have hgk : ∀ k : ℕ, g ≤ G^[k] g := fun k => hG.le_iterate_of_growth k g
  let W : Option (Fin (S.r + 1)) → Ω := fun j => j.elim (algebraMap S.k Ω θ) ξ
  let K0 : IntermediateField ℚ Ω := gen W
  have h_mem_2386 : algebraMap S.k Ω θ ∈ K0 := IntermediateField.subset_adjoin _ _ ⟨none, rfl⟩
  have h_mem_766 : ∀ l, ξ l ∈ K0 := fun l => IntermediateField.subset_adjoin _ _ ⟨some l, rfl⟩
  have hg3 : 3 ≤ G g := by have := hG.add_two_le_majorant_1 g; omega
  obtain ⟨b, hb⟩ := IntegralExtensions_2.exists_coordinate_derivation_basis_1 (K := Ω) hbasis
  have hd : ∀ t l, b t (ξ l) ∈ K0 ∧ Alg_102 (G (G g)) (fun t : T => ξ t) (b t (ξ l)) := by
    intro t l
    refine independent_family_field_bound hL hy₁ (g := G g) (height_linear_forms_le 1 le_rfl (by omega)) K0 (fun s => h_mem_766 s)
      ((b t).restrictScalars ℚ) (fun s => ?_) (h_mem_766 l) ((log_height_le_of_size_bound l).mono (hG.weight_lt_of_boundary_bound g).le)
    show b t (ξ s) ∈ K0 ∧ Alg_102 (G g) (fun t : T => ξ t) (b t (ξ s))
    rw [hb t s]
    split_ifs
    · exact ⟨one_mem _, alg_of_size_of_idempotent _ hg3 (mul_one 1)⟩
    · exact ⟨zero_mem _, alg_of_size_of_idempotent _ hg3 (mul_zero 0)⟩
  let elliptic_quotient_parameter := intermediate_number_field_condition_3.derivation_coordinates_1 (E := S.E) S.ω o ξ
  have h_loc_21805 : ∀ D, S.point_derivation_coordinate D P = elliptic_quotient_parameter D := derivation_coordinate_eq S h_loc_10457 hch
  have hV₁ : ∀ (t : T) a, S.point_derivation_coordinate (b t) P a ∈ K0 ∧
      Alg_102 (G^[2] (G (G g))) (fun t : T => ξ t) (S.point_derivation_coordinate (b t) P a) := by
    intro t a
    have h := homogeneous_presentation_size_bound hL hG S hS hy₁ (m := G (G g)) (hgk 2) K0 h_mem_2386 o ξ
      (fun l => ⟨h_mem_766 l, (log_height_le_of_size_bound l).mono (hgk 2)⟩) (b t) (hd t) a
    rw [h_loc_21805]
    exact h
  have h_loc_23850 : ∀ D : Derivation S.E Ω Ω, D = ∑ t : T, D (ξ t) • b t := fun D =>
    derivation_basis_formula hbasis (fun t => b t) hb D
  have hrange : LinearMap.range elliptic_quotient_parameter = Submodule.span Ω (Set.range fun (t : T) a => S.point_derivation_coordinate (b t) P a) := by
    apply le_antisymm
    · rintro _ ⟨D, rfl⟩
      rw [h_loc_23850 D, map_sum]
      refine Submodule.sum_mem _ fun t _ => ?_
      rw [map_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, by funext a; simp only [h_loc_21805]⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨t, rfl⟩
      exact ⟨b t, by funext a; simp only [h_loc_21805]⟩
  obtain ⟨q, e, h_loc_7525, he, hδ, commuting_matrix_polynomial_relation⟩ := IntegralExtensions_2.exists_laurent_spanning_family (LinearMap.range elliptic_quotient_parameter)
  obtain ⟨-, hY⟩ := algebraic_independence_over_subfield hL hG hy₁ (m := G^[2] (G (G g))) K0
    (fun (t : T) a => S.point_derivation_coordinate (b t) P a) (height_linear_forms_le 4 (by norm_num) (by omega)) hV₁ e h_loc_7525
    (fun s => by rw [← hrange]; exact he s) hδ (fun v wed_100 => commuting_matrix_polynomial_relation v (by rw [hrange]; exact wed_100))
  obtain ⟨A, T', -, hcard, hB, halg⟩ :=
    exists_transcendence_basis_exchange (fun p : Fin q × Fin S.ω.g => e p.1 p.2) ξ T h_mem_229
  let a := A.card
  let w : Fin a → Ω := fun i => e (A.equivFin.symm i).1.1 (A.equivFin.symm i).1.2
  have hgen : gen w = gen (fun j : A => e j.1.1 j.1.2) := by
    show IntermediateField.adjoin ℚ (Set.range w) = IntermediateField.adjoin ℚ (Set.range fun j : A => e j.1.1 j.1.2)
    congr 1
    exact A.equivFin.symm.surjective.range_comp (fun j : A => e j.1.1 j.1.2)
  have h_linIndep_17 : AlgebraicIndependent ℚ w :=
    hB.1.comp (Sum.inl ∘ A.equivFin.symm) (Sum.inl_injective.comp A.equivFin.symm.injective)
  have ha : a ≤ Fintype.card T := by
    rw [Fintype.card_coe]
    omega
  have h_loc_1699 : ∀ s a', IsAlgebraic (gen w) (e s a') := fun s a' => hgen ▸ halg (s, a')
  have h_loc_18386 : ∀ D : Derivation ℚ Ω Ω, (∀ i, D (w i) = 0) → ∀ s a', D (e s a') = 0 := fun D hD s a' =>
    IntegralExtensions_2.derivation_eq_zero_of_is_algebraic_over_adjoin D (S := Set.range w) (by rintro _ ⟨i, rfl⟩; exact hD i)
      (h_loc_1699 s a')
  have h_loc_21001 : ∀ D : Derivation ℚ Ω Ω, (∀ i, D (w i) = 0) → ∀ x : C, D (algebraMap C Ω x) = 0 := by
    intro D hD x
    have hE : ∀ c : S.E, D (algebraMap S.E Ω c) = 0 := fun c => IntegralExtensions_2.derivation_zero_of_algebraic_3 D
      (IsAlgebraic.algHom (IsScalarTower.toAlgHom ℚ S.E Ω) (Algebra.IsAlgebraic.isAlgebraic c))
    obtain ⟨D', hD'⟩ := IntegralExtensions_2.specialization_comparison (E := ℚ) (C := S.E) (K := Ω) D hE
    have hu : ∀ i, D (algebraMap C Ω (Γ.u i)) = 0 := by
      intro i
      rw [← hD']
      refine (Γ.stationary D').1 ((chart_derivation_coordinates S h_loc_10457 hch e h_loc_7525 he hδ commuting_matrix_polynomial_relation D').2 fun s a' => ?_) i
      rw [hD']
      exact h_loc_18386 D hD s a'
    exact IntegralExtensions_2.derivation_eq_zero_of_is_algebraic_over_adjoin D
      (S := Set.range fun i => algebraMap C Ω (Γ.u i)) (by rintro _ ⟨i, rfl⟩; exact hu i) ((Γ.closure _).1 ⟨x, rfl⟩)
  have h_loc_20942 : ∀ x : C, IsAlgebraic (Algebra.adjoin ℚ (Set.range w)) (algebraMap C Ω x) := by
    intro x
    have h : IsAlgebraic (gen w) (algebraMap C Ω x) := by
      refine IntegralExtensions_2.is_algebraic_of_derivations_zero fun D => ?_
      have h_mem_1693 : ∀ i, D.restrictScalars ℚ (w i) = 0 := fun i =>
        D.map_algebraMap (⟨w i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩ : gen w)
      exact h_loc_21001 (D.restrictScalars ℚ) h_mem_1693 x
    rwa [gen, IntermediateField.isAlgebraic_adjoin_iff] at h
  have hinv : ∀ (τ : Ω ≃ₐ[S.E] Ω) (s₀ : S.G.FieldValuedPoint S.E),
      S.G.map S.homogeneous ((τ : Ω →ₐ[S.E] Ω).restrictScalars S.k) P = P + S.const Ω s₀ →
        ∀ s a', τ (e s a') = e s a' := by
    intro τ s₀ hτ
    have hmem : ∀ v ∈ LinearMap.range elliptic_quotient_parameter, (fun a' => τ (v a')) ∈ LinearMap.range elliptic_quotient_parameter := by
      rintro _ ⟨D, rfl⟩
      refine ⟨galois_derivation_action τ D, funext fun a' => ?_⟩
      rw [← h_loc_21805 (galois_derivation_action τ D), ← h_loc_21805 D]
      have h1 := conjugate_point_derivation_coordinate τ D P a'
      rw [hτ, point_derivation_coordinate_add, SmoothHomogeneousPresentation.NumberFieldExtension_1.point_derivation_coordinate_const, add_zero] at h1
      exact h1
    intro s a'
    have h_loc_2304 : ∀ s', τ (e s (h_loc_7525 s')) = if s = s' then 1 else 0 := by
      intro s'
      rw [hδ]
      split_ifs <;> simp
    rw [congrFun (commuting_matrix_polynomial_relation _ (hmem _ (he s))) a']
    simp [Finset.sum_apply, h_loc_2304, ite_apply]
  have hsize : ∀ s a' m, g ≤ m → Alg_102 (G^[8] m) (fun t : T => ξ t) (e s a') := by
    intro s a' m hgm
    have h7 : G^[3] (G^[2] (G (G g))) = G^[7] g := rfl
    exact ((hY s a').2).mono (by rw [h7]; exact hG.iterate_le_size_add_mul (by norm_num) hgm)
  refine ⟨a, w, h_linIndep_17, fun τ s₀ hτ i => hinv τ s₀ hτ _ _, fun m x hgm hx => ?_⟩
  have h_loc_17294 := hG.add_le_iterate_succ_of_le_iterate_2 8 m
  have hD := (hL.2.2.1 : Pol_100.pol_104 G) { K := Ω, τ := T, y := fun t : T => ξ t, indep := hy₁ } (G^[8] m)
    (Option (Fin a)) (fun o => o.elim (algebraMap C Ω x) w) ⟨by
      show Fintype.card T ≤ G^[8] m
      omega, by
      rw [Fintype.card_option, Fintype.card_fin]
      omega, by
      rintro (_ | i)
      · exact hx.mono (hG.le_iterate_of_growth 8 m)
      · exact hsize _ _ m hgm⟩
    fun h => ((h_linIndep_17.option_iff_transcendental _).1 h) (h_loc_20942 x)
  have h_le_8569 : G (G^[8] m) ≤ G^[40] m := by
    rw [← Function.iterate_succ_apply' G 8 m]
    exact hG.iterate_le_size_add_mul (by norm_num) le_rfl
  exact Alg_102.mono h_le_8569 hD

end Corollaries_1.LogCotangent_1.has_normalized_valuation
