module
public import P.CoeAevalAdjoin_M17812
public import P.FiniteDerivationApply_M98030
public import P.AlgOfSizeCoord_M12867
import P.FgAdjoinAndIsTranscendenceBasis_M56140

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1
open MvPolynomial w_arith.V.EffectiveForm_1 smooth_presentation_comparison

theorem smooth_presentation_comparison {G : ℕ → ℕ} (hG : Num_100 G) (hT : GrowthDualityHypotheses G) (h_loc_4848 : projective_chart_derivation_formula) (S : SmoothHomogeneousPresentation)
    (hΛ : ∀ b, S.ω.Λ b = ∅) {g : ℕ} {θ : S.k} (hS : S.homogeneous_chart_data g θ) (K : Type) [Field K] [Algebra S.k K]
    (o₁ : Fin (S.r + 1)) (ζ : Fin (S.r + 1) → K) (hgen : S.ω.normalized_at o₁ ζ) {Ω : Type} [Field Ω]
    [CharZero Ω] [IsAlgClosed Ω] [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] {P : S.G.FieldValuedPoint Ω}
    {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → Ω} {C : IntermediateField S.E Ω} (Γ : S.FieldPointCoordinateData g θ P o ξ C) :
    ∃ (γ : Type) (_ : Fintype γ) (k' K' : Type) (_ : Field k') (_ : CharZero k') (_ : Field K') (_ : CharZero K')
      (_ : Algebra k' K') (f : S.k →+* k') (c : γ → k') (j₀ : γ) (coordinate_values : Fin (S.r + 1) → K') (φ : K' →+* Ω)
      (Φ : (S.ω.stable_under_base_changed_endomorphism f).GeneratingPointData o coordinate_values) (U : Finset γ) (T : Finset (Fin (S.r + 1))),
      Φ.homogeneous_chart_data (G^[3] g) c U T ∧ c j₀ = f θ ∧ (∀ l, φ (coordinate_values l) = ξ l) ∧
      (∀ a, φ (algebraMap k' K' (f a)) = algebraMap S.k Ω a) ∧
      (∀ j, Alg_102 (G^[3] g) (combine_selected_coordinates c U coordinate_values T) (algebraMap k' K' (c j))) ∧
      gen (Sum.elim (fun j => algebraMap k' K' (c j)) coordinate_values) = ⊤ ∧
      ∀ j, φ (algebraMap k' K' (c j)) = algebraMap S.k Ω θ ∨
        (∃ i, φ (algebraMap k' K' (c j)) = algebraMap C Ω (Γ.u i)) ∨
          ∃ i b, φ (algebraMap k' K' (c j)) = algebraMap S.E Ω (Γ.lam i b) := by
  classical
  have hS' := hS
  obtain ⟨_, hD, -⟩ := hS
  haveI : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  obtain ⟨n, D, e, σ, hδ, h_mem_1004, h_loc_21805, h_loc_14607, h_arg_6599⟩ := linear_independent_of_local_matrix S Γ
  let h_loc_18236 : Option (Fin Γ.a ⊕ Fin Γ.p × Fin S.ω.g) → Ω := fun j => j.elim (algebraMap S.k Ω θ)
    (Sum.elim (fun i => algebraMap C Ω (Γ.u i)) fun x => algebraMap S.E Ω (Γ.lam x.1 x.2))
  let k' : IntermediateField ℚ Ω := IntermediateField.adjoin ℚ (Set.range h_loc_18236)
  have h_loc_24255 : ∀ j, h_loc_18236 j ∈ k' := fun j => IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩
  have h_le_5660 : ∀ a : S.k, algebraMap S.k Ω a ∈ k' := by
    intro a
    let φ₀ := IsScalarTower.toAlgHom ℚ S.k Ω
    have h : φ₀ a ∈ (IntermediateField.adjoin ℚ {θ}).map φ₀ :=
      (IntermediateField.mem_map _).2 ⟨a, hD.1 ▸ IntermediateField.mem_top, rfl⟩
    rw [IntermediateField.adjoin_map, Set.image_singleton] at h
    exact IntermediateField.adjoin_le_iff.2 (Set.singleton_subset_iff.2 (h_loc_24255 none)) h
  let f : S.k →+* k' := (algebraMap S.k Ω).codRestrict k' h_le_5660
  have hf : ∀ a, (f a : Ω) = algebraMap S.k Ω a := fun a => rfl
  have h_loc_18474 : ∀ i, ∀ x ∈ k', D i x = 0 := by
    intro i x hx
    refine IntegralExtensions_2.derivation_eq_zero_of_is_algebraic_over_adjoin ((D i).restrictScalars ℚ) (S := Set.range h_loc_18236) ?_
      (isAlgebraic_algebraMap (⟨x, hx⟩ : k'))
    rintro _ ⟨j | j | j, rfl⟩
    · change D i (algebraMap S.k Ω θ) = 0
      rw [IsScalarTower.algebraMap_apply S.k S.E Ω, Derivation.map_algebraMap]
    · exact h_loc_14607 i j
    · exact (D i).map_algebraMap _
  have he : ∀ i a, algebraMap S.E Ω (e i a) ∈ k' := fun i a =>
    IntermediateField.adjoin_le_iff.2 (by rintro _ ⟨x, rfl⟩; exact h_loc_24255 (some (Sum.inr x))) (h_mem_1004 i a)
  have hlo_136 : ∀ D' : Derivation S.E Ω Ω, (∀ x ∈ k', D' x = 0) → D' = ∑ s, S.point_derivation_coordinate D' P (σ s) • D s :=
    fun D' h => h_arg_6599 D' fun j => h _ (h_loc_24255 (some (Sum.inl j)))
  obtain ⟨Φ, a', ha', h_mem_943⟩ := projective_chart_derivation S k' ξ h_loc_4848 hΛ K o₁ ζ hgen Γ.reindex_auxiliary_polynomial Γ.is_unit_of_invertible_change f hf D e σ hδ
    he h_loc_21805 h_loc_18474 hlo_136
  let K' := IntermediateField.adjoin k' (Set.range ξ)
  let coordinate_values := adjoined_coordinates S k' ξ
  let c : Option (Fin Γ.a ⊕ Fin Γ.p × Fin S.ω.g) → k' := fun j => ⟨h_loc_18236 j, h_loc_24255 j⟩
  let U : Finset (Option (Fin Γ.a ⊕ Fin Γ.p × Fin S.ω.g)) :=
    Finset.univ.map ⟨fun i => some (Sum.inl i), fun i j h => by simpa using h⟩
  have hU : ∀ i, some (Sum.inl i) ∈ U := fun i => Finset.mem_map_of_mem _ (Finset.mem_univ i)
  let log_104 : Fin Γ.a ≃ U := Equiv.ofBijective (fun i => ⟨_, hU i⟩) ⟨fun i j h => by simpa using h, fun j => by
    obtain ⟨i, -, hi⟩ := Finset.mem_map.1 j.2
    exact ⟨i, Subtype.ext hi⟩⟩
  let E : U ⊕ Γ.T ≃ Fin Γ.a ⊕ Γ.T := Equiv.sumCongr log_104.symm (Equiv.refl _)
  let y : Fin Γ.a ⊕ Γ.T → Ω := Sum.elim (fun i => algebraMap C Ω (Γ.u i)) fun t : Γ.T => ξ t
  have hme_109 : ∀ x, K'.val (combine_selected_coordinates c U coordinate_values Γ.T x) = y (E x) := by
    rintro (j | t)
    · change h_loc_18236 j.1 = algebraMap C Ω (Γ.u (log_104.symm j))
      have hj : j.1 = some (Sum.inl (log_104.symm j)) := congrArg Subtype.val (log_104.apply_symm_apply j).symm
      rw [hj]
      rfl
    · rfl
  have log_height_le_of_size_bound : ∀ {z : K'} {m : ℕ}, Alg_102 m y (K'.val z) → Alg_102 m (combine_selected_coordinates c U coordinate_values Γ.T) z := by
    intro z m h
    have h3 := alg_of_size_comp_equiv E h
    have h4 : (y ∘ E) = fun t => K'.val.toRingHom (combine_selected_coordinates c U coordinate_values Γ.T t) := funext fun t => (hme_109 t).symm
    rw [h4] at h3
    exact alg_of_size_of_map_1 K'.val.toRingHom.injective h3
  have h_ne_zero_631 : ∀ b, b ≤ G b := fun b =>
    le_trans (by omega) (le_trans (Nat.le_self_pow (by omega) (b + 2)) (hG.2 b))
  have lift_compatibility_1 : ∀ b, G b ≤ G^[3] b := fun b => by
    rw [Function.iterate_succ_apply]
    exact Function.id_le_iterate_of_id_le h_ne_zero_631 2 _
  have hg3 : g ≤ G^[3] g := (h_ne_zero_631 g).trans (lift_compatibility_1 g)
  have h23 : 2 ≤ G^[3] g := by
    refine le_trans ?_ (lift_compatibility_1 g)
    exact le_trans (by omega) (le_trans (Nat.le_self_pow (by omega) (g + 2)) (hG.2 g))
  have h_mem_2362 : ∀ j, Alg_102 (G^[3] g) y (h_loc_18236 j) := by
    rintro (_ | i | x)
    · exact (algebraic_size_under_embedding (algebraMap S.k Ω) hD.2.1 y).mono hg3
    · exact (alg_106 y (Sum.inl i)).mono h23
    · exact (algebraic_size_under_embedding (algebraMap S.E Ω) (Γ.exceptional_parameter x.1 x.2).1 y).mono hg3
  have h_loc_14846 : ∀ i j, S.point_derivation_coordinate (D i) P (σ j) = if i = j then 1 else 0 := fun i j => by
    rw [h_loc_21805 i]
    change algebraMap S.E Ω (e i (σ j)) = _
    rw [hδ i j]
    split_ifs <;> simp
  refine ⟨Option (Fin Γ.a ⊕ Fin Γ.p × Fin S.ω.g), inferInstance, k', K', inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, f, c, none, coordinate_values, K'.val.toRingHom, Φ, U, Γ.T,
    ⟨?_, ?_, ?_, ⟨a', ha'⟩, ?_, ?_, fun l => ⟨?_, fun i => ?_⟩⟩, rfl, fun l => rfl, fun a => rfl,
    fun j => log_height_le_of_size_bound (h_mem_2362 j), ?_, ?_⟩
  ·
    exact compositum_tower_compatibility k'.val c fun z => z.2
  ·
    have hcard : Fintype.card (Option (Fin Γ.a ⊕ Fin Γ.p × Fin S.ω.g)) = Γ.a + Γ.p * S.ω.g + 1 := by
      simp [Fintype.card_option, Fintype.card_sum, Fintype.card_prod]
    change Fintype.card _ + S.r + S.ω.g + 1 ≤ G^[3] g
    rw [hcard]
    have hc := Γ.card
    have h_le_6218 := hD.2.2.2.2.2.1
    have hpg : Γ.p * S.ω.g ≤ g * g := Nat.mul_le_mul (by omega) h_le_6218
    have hsq : (g + 2) ^ 2 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have h_le_1978 : (g + 2) ^ 2 = g * g + 4 * g + 4 := by ring
    have differential_eq := hG.2 g
    have h_loc_9815 := lift_compatibility_1 g
    linarith
  ·
    intro a b l
    obtain ⟨q, hq, hqp⟩ := hD.2.2.2.2.2.2.2 a b l
    let ρ' : Option (Fin (S.r + 1)) → Option (Fin Γ.a ⊕ Fin Γ.p × Fin S.ω.g) ⊕ Fin (S.r + 1) :=
      fun x => x.elim (Sum.inl none) Sum.inr
    have hq' : Bounded_1 g (rename ρ' q) := hq.rename ρ'
    refine ⟨rename ρ' q, hq'.mono hg3, ?_⟩
    change _ = map f (S.ω.c a b l)
    rw [← hqp, aeval_rename]
    unfold GeneratedCotangent_1.specialise_1
    refine Eq.trans ?_ (aeval_int_comp_ring_hom (MvPolynomial.map f : MvPolynomial (Fin (S.r + 1)) S.k →+* MvPolynomial (Fin (S.r + 1)) k')
      (fun x : Option (Fin (S.r + 1)) => x.elim (MvPolynomial.C θ) X) q)
    refine congrArg (fun v => aeval v q) (funext fun x => ?_)
    rcases x with _ | i
    · change MvPolynomial.C (c none) = map f (MvPolynomial.C θ)
      rw [map_C]
      rfl
    · change X i = map f (X i)
      rw [map_X]
  ·
    refine AlgebraicIndependent.of_comp (K'.val : K' →+* Ω).toRatAlgHom ?_
    have h1 := Γ.basis.1.comp E E.injective
    convert h1 using 1
    funext x
    exact hme_109 x
  ·
    intro j
    refine alg_of_size_of_map_1 (φ := k'.val.toRingHom) k'.val.toRingHom.injective ?_
    rcases j with _ | i | x
    · exact (algebraic_size_under_embedding (algebraMap S.k Ω) hD.2.1 _).mono hg3
    · have h := (alg_106 (fun j : U => k'.val.toRingHom (c j)) (log_104 i)).mono h23
      exact h
    · exact (algebraic_size_under_embedding (algebraMap S.E Ω) (Γ.exceptional_parameter x.1 x.2).1 _).mono hg3
  · exact log_height_le_of_size_bound ((Γ.size l).mono hg3)
  · obtain ⟨j, hj⟩ := h_mem_943 i l
    refine log_height_le_of_size_bound ?_
    rw [show K'.val (Φ.D i (coordinate_values l)) = D j (ξ l) from hj]
    exact specialization_of_effective_coset hG hT S hS' Γ D σ h_loc_14846 h_loc_14607 h_arg_6599 j l
  ·
    refine compositum_tower_compatibility (K'.val : K' →+* Ω).toRatAlgHom _ fun z => ?_
    have hr : (Set.range fun i => (K'.val : K' →+* Ω).toRatAlgHom
        (Sum.elim (fun j => algebraMap k' K' (c j)) coordinate_values i)) = Set.range h_loc_18236 ∪ Set.range ξ := by
      rw [← Set.Sum.elim_range]
      congr 1
      funext i
      rcases i with i | i <;> rfl
    rw [hr, ← IntermediateField.adjoin_adjoin_left]
    exact z.2
  · rintro (_ | i | x)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨i, rfl⟩)
    · exact Or.inr (Or.inr ⟨x.1, x.2, rfl⟩)

end Corollaries_1.LogCotangent_1
