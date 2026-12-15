module

public import P.ExistsSiegelCombinationMatrix_M67877

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators ENNReal

namespace Ari_102.number_field_zeta_condition.ModularMeasure_4
open PrimeLocalAnalysis (sum_sq_norm_inner_matrix_mul_vec_eq exists_geometric_bound_of_generators)
open FiniteMeasureSpaces

variable {κ σ : Type} [Fintype κ] [Fintype σ] {Q : κ → σ → ℕ}

theorem exists_local_uniform_crt (hQ : ∀ b α, 2 ≤ Q b α)
    (hc : ∀ α, Pairwise fun b b' => Nat.Coprime (Q b α) (Q b' α)) (idx : κ × σ ↪ ℕ) :
    ∃ F : characteristic_locus → σ → ℤ, Loc F ∧
      (IntegralFieldRealization.map F = Measure.pi fun α => integer_measure (∏ b, Q b α : ℕ)) ∧
      ∀ b α, ∀ ω ω' : characteristic_locus,
        ω (sum_sq_norm_inner_matrix_mul_vec_eq (Q b α) (idx (b, α))) = ω' (sum_sq_norm_inner_matrix_mul_vec_eq (Q b α) (idx (b, α))) →
        F ω α ≡ F ω' α [ZMOD Q b α] := by
  classical
  have : ∀ b α, NeZero (Q b α) := fun b α => ⟨by have := hQ b α; omega⟩
  have : ∀ α, NeZero (∏ b, Q b α) := fun _ =>
    ⟨Finset.prod_ne_zero_iff.2 fun _ _ => NeZero.ne _⟩
  let e : ∀ α, ZMod (∏ b, Q b α) ≃+* ∀ b, ZMod (Q b α) := fun α =>
    ZMod.prodEquivPi _ (hc α)
  let E : characteristic_locus → ∀ α, ZMod (∏ b, Q b α) := fun ω α =>
    (e α).symm fun b => exists_geometric_bound_of_generators (Q b α) (idx (b, α)) ω
  have hE : siegel_uniformization_1 E := PrimeLocalAnalysis.FiniteMeasureModels.siegel_uniformization_comp_equiv
    (siegel_uniformization_of_generators (π := κ × σ) _ (fun p => hQ p.1 p.2) idx)
    ⟨fun x α => (e α).symm fun b => x (b, α), fun c p => e p.2 (c p.2) p.1,
      fun x => by ext; simp, fun c => funext fun α => (e α).symm_apply_apply (c α)⟩
  refine ⟨fun ω α => ((E ω α).val : ℤ), hE.1.comp fun x α => ((x α).val : ℤ),
    map_integer_coordinates_eq_pi_1 hE, fun b α ω ω' hω => ?_⟩
  have hk : ∀ x : ZMod (∏ b, Q b α), ((x.val : ℤ) : ZMod (Q b α)) = e α x b := fun x => by
    have hd : Q b α ∣ ∏ b, Q b α := Finset.dvd_prod_of_mem _ (Finset.mem_univ b)
    rw [Int.cast_natCast, ZMod.natCast_val, ← ZMod.castHom_apply (h := hd)]
    exact congrArg (· x) (RingHom.ext_zmod _ ((Pi.evalRingHom _ b).comp (e α).toRingHom))
  rw [← ZMod.intCast_eq_intCast_iff, hk, hk]
  simp [E, exists_geometric_bound_of_generators, hω]

theorem exists_siegel_combination_matrix {Z : σ → characteristic_locus → ℤ} (l : ∀ α, Loc (Z α)) (hQ : ∀ b α, 2 ≤ Q b α)
    (hc : ∀ α, Pairwise fun b b' => Nat.Coprime (Q b α) (Q b' α)) (idx : κ × σ ↪ ℕ) :
    ∃ g : configuration_permutation_subgroup, ∀ b α, ∀ h : configuration_permutation_subgroup,
      (∀ ω, (g⁻¹ * h * g : configuration_permutation_subgroup).1 ω (sum_sq_norm_inner_matrix_mul_vec_eq (Q b α) (idx (b, α))) =
        ω (sum_sq_norm_inner_matrix_mul_vec_eq (Q b α) (idx (b, α)))) →
      IntegralFieldRealization.real {ω | ¬ Z α ω ≡ prime_power_lift_condition_reindex h (Z α) ω [ZMOD Q b α]} ≤
        2 * valuation_bound_weighted_family (IntegralFieldRealization.map fun ω α => Z α ω % (∏ b, Q b α : ℕ))
          (Measure.pi fun α => integer_measure (∏ b, Q b α : ℕ)) := by
  classical
  obtain ⟨F, hF, h_loc_11455, hres⟩ := exists_local_uniform_crt hQ hc idx
  let IsSymplecticLatticeComparison : characteristic_locus → σ → ℤ := fun ω α => Z α ω % (∏ b, Q b α : ℕ)
  have h_loc_18952 : Loc IsSymplecticLatticeComparison := by
    choose I hI using l
    exact ⟨Finset.univ.biUnion I, fun x y hxy => funext fun α =>
      congrArg (· % _) (hI α fun i hi => hxy i (by simpa using ⟨α, hi⟩))⟩
  obtain ⟨g, hg⟩ := disagreement_measure_le_weight hF h_loc_18952
  refine ⟨g, fun b α h hh => ?_⟩
  let A := {ω | prime_power_lift_condition_reindex g F ω ≠ IsSymplecticLatticeComparison ω}
  have hA : IntegralFieldRealization.real A ≤ valuation_bound_weighted_family (IntegralFieldRealization.map IsSymplecticLatticeComparison) (Measure.pi fun α => integer_measure (∏ b, Q b α : ℕ)) := by
    rw [measure_pair_bound_comm, ← h_loc_11455]; exact hg
  have hpre : IntegralFieldRealization.real (h.1.symm ⁻¹' A) ≤ IntegralFieldRealization.real A := by
    refine ENNReal.toReal_mono (measure_ne_top _ _) ?_
    have := Measure.le_map_apply (measurable_configuration_permutation h⁻¹).aemeasurable (μ := IntegralFieldRealization) A
    rwa [realization_map_perm] at this
  have hd : ((Q b α : ℕ) : ℤ) ∣ ((∏ b, Q b α : ℕ) : ℤ) :=
    Int.natCast_dvd_natCast.2 (Finset.dvd_prod_of_mem _ (Finset.mem_univ b))
  have hsub : {ω | ¬ Z α ω ≡ prime_power_lift_condition_reindex h (Z α) ω [ZMOD Q b α]} ⊆ A ∪ h.1.symm ⁻¹' A := by
    intro ω hω
    by_contra hn
    simp only [Set.mem_union, Set.mem_preimage, A, Set.mem_ofPred_eq, not_or, not_not] at hn
    have h1 := congrFun hn.1 α
    have h2 := congrFun hn.2 α
    refine hω (((Int.mod_modEq _ _).symm.of_dvd hd).trans ?_)
    simp only [prime_power_lift_condition_reindex, Function.comp_apply, IsSymplecticLatticeComparison] at h1 h2 ⊢
    rw [← h1]
    have hn' := hh (g.1.symm (h.1.symm ω))
    simp [Subgroup.coe_mul, Equiv.Perm.mul_apply, Equiv.Perm.inv_def] at hn'
    exact (hres b α _ _ hn').trans (h2 ▸ (Int.mod_modEq _ _).of_dvd hd)
  exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans (by linarith))

theorem coprime_family_reduction {R : UltrafilterScale} {Z : σ → prime_residue_family} (l : ∀ α i, Loc (Z α i))
    (Q : κ → σ → ℕ → ℕ)
    (hQ : ∀ᶠ i in (R.U : Filter ℕ), (∀ b α, 2 ≤ Q b α i) ∧
      ∀ α, Pairwise fun b b' => Nat.Coprime (Q b α i) (Q b' α i))
    (hu : R.residue_family_compatible_1 Z fun α i => ∏ b, Q b α i) :
    ∃ H : κ → Set ProjectiveVarieties_1, UltrafilterScale.projective_family_condition H ∧
      ∀ b, ∀ g ∈ H b, ∀ α, R.SubmodulePreorder (Q b α) (Z α) (g • Z α) := by
  classical
  let idx : κ × σ ↪ ℕ := (Fintype.equivFin _).toEmbedding.trans Fin.valEmbedding
  have := fun i => exists_siegel_combination_matrix (Q := fun b α => Q b α i) (fun α => l α i)
  choose! g hg using fun i (hi : _ ∧ _) => this i hi.1 hi.2 idx
  let I : κ → ℕ → Finset prime_measure_index := fun b i =>
    Finset.univ.image fun α => sum_sq_norm_inner_matrix_mul_vec_eq (Q b α i) (idx (b, α))
  refine ⟨fun b => {h | ∀ i ω, ∀ m ∈ I b i, ((g i)⁻¹ * h i * g i : configuration_permutation_subgroup).1 ω m = ω m},
    ⟨g, I, fun i b b' hb => ?_, fun _ => rfl⟩, fun b h hh α => ?_⟩
  · simp only [I, Finset.disjoint_left, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    rintro _ ⟨α, rfl⟩ α' he
    exact hb (congrArg Prod.fst (idx.injective (congrArg Prod.snd he))).symm
  · refine (hu.expansion_const_mul 2).mono' (.of_forall fun _ => measureReal_nonneg) ?_
    filter_upwards [hQ] with i hi
    exact hg i hi b α (h i) fun ω => hh i ω _ (by simp [I])

end Ari_102.number_field_zeta_condition.ModularMeasure_4
