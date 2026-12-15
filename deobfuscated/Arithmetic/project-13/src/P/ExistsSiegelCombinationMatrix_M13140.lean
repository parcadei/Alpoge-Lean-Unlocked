module

public import P.ExistsSiegelCombinationMatrix_M67877

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators ENNReal

namespace Ari_102.number_field_zeta_condition.ModularMeasure_4
open PrimeLocalAnalysis (sum_sq_norm_inner_matrix_mul_vec_eq exists_geometric_bound_of_generators)
open FiniteMeasureSpaces

variable {κ σ : Type} [Fintype κ] [Fintype σ] {Q : κ → σ → ℕ}

theorem exists_local_uniform_crt (hQ : ∀ b α, 2 ≤ Q b α) (hc : ∀ α, Pairwise fun b b' => Nat.Coprime (Q b α) (Q b' α))
    (idx : κ × σ ↪ ℕ) :
    ∃ F : characteristic_locus → σ → ℤ, Loc F ∧ (IntegralFieldRealization.map F = Measure.pi fun α => integer_measure (∏ b, Q b α : ℕ)) ∧
      ∀ b α, ∀ ω ω' : characteristic_locus, ω (sum_sq_norm_inner_matrix_mul_vec_eq (Q b α) (idx (b, α))) = ω' (sum_sq_norm_inner_matrix_mul_vec_eq (Q b α) (idx (b, α))) →
        F ω α ≡ F ω' α [ZMOD Q b α] := by
  classical
  have : ∀ b α, NeZero (Q b α) := fun b α => ⟨by have := hQ b α; omega⟩
  have : ∀ α, NeZero (∏ b, Q b α) := fun α => ⟨Finset.prod_ne_zero_iff.2 fun b _ => NeZero.ne _⟩
  let exists_integer_approximation := fun α => ZMod.prodEquivPi (fun b => Q b α) (hc α)
  let finite_index_comap : (Σ _ : σ, κ) ↪ ℕ := ⟨fun p => idx (p.2, p.1), by
    rintro ⟨α, b⟩ ⟨α', b'⟩ h
    obtain ⟨rfl, rfl⟩ : b = b' ∧ α = α' := Prod.ext_iff.1 (idx.injective h)
    rfl⟩
  have hE := (siegel_uniformization_of_generators (fun p : Σ _ : σ, κ => Q p.2 p.1) (fun p => hQ _ _) finite_index_comap).comp (PrimeLocalAnalysis.uniform_fibers_of_equiv
    ((Equiv.piCurry fun α (b : κ) => ZMod (Q b α)).trans (Equiv.piCongrRight fun α => (exists_integer_approximation α).symm.toEquiv)))
  refine ⟨_, hE.1.comp fun x α => ((x α).val : ℤ), map_integer_coordinates_eq_pi_1 hE, fun b α ω ω' h => ?_⟩
  have h_loc_23868 : ∀ x, (((ZMod.val x : ℕ) : ℤ) : ZMod (Q b α)) = exists_integer_approximation α x b := fun x => by
    rw [Int.cast_natCast, ZMod.natCast_val]
    exact ((ZMod.prodEquivPi_apply (fun b => Q b α) _ x b).trans (ZMod.castHom_apply _)).symm
  have key : ∀ ω : characteristic_locus, ((((exists_integer_approximation α).symm fun b => exists_geometric_bound_of_generators (Q b α) (idx (b, α)) ω).val : ℤ) : ZMod (Q b α)) =
      exists_geometric_bound_of_generators (Q b α) (idx (b, α)) ω := fun ω => by
    have := congrFun ((exists_integer_approximation α).apply_symm_apply fun b => exists_geometric_bound_of_generators (Q b α) (idx (b, α)) ω) b
    exact (h_loc_23868 _).trans this
  refine (ZMod.intCast_eq_intCast_iff _ _ _).1 ((key ω).trans (Eq.trans ?_ (key ω').symm))
  simp only [exists_geometric_bound_of_generators, h]

theorem exists_siegel_combination_matrix {Z : σ → characteristic_locus → ℤ} (l : ∀ α, Loc (Z α)) (hQ : ∀ b α, 2 ≤ Q b α)
    (hc : ∀ α, Pairwise fun b b' => Nat.Coprime (Q b α) (Q b' α)) (idx : κ × σ ↪ ℕ) :
    ∃ g : configuration_permutation_subgroup, ∀ b α, ∀ h : configuration_permutation_subgroup,
      (∀ ω, (g⁻¹ * h * g : configuration_permutation_subgroup).1 ω (sum_sq_norm_inner_matrix_mul_vec_eq (Q b α) (idx (b, α))) = ω (sum_sq_norm_inner_matrix_mul_vec_eq (Q b α) (idx (b, α)))) →
      IntegralFieldRealization.real {ω | ¬ Z α ω ≡ prime_power_lift_condition_reindex h (Z α) ω [ZMOD Q b α]} ≤
        2 * valuation_bound_weighted_family (IntegralFieldRealization.map fun ω α => Z α ω % (∏ b, Q b α : ℕ)) (Measure.pi fun α => integer_measure (∏ b, Q b α : ℕ)) := by
  obtain ⟨F, lF, hF, hres⟩ := exists_local_uniform_crt hQ hc idx
  have h_loc_24168 : Loc fun ω α => Z α ω % (∏ b, Q b α : ℕ) := (PrimeLocalAnalysis.Loc.wei_100 l).comp fun x α => x α % (∏ b, Q b α : ℕ)
  obtain ⟨g, hg⟩ := disagreement_measure_le_weight lF h_loc_24168
  rw [hF, measure_pair_bound_comm] at hg
  refine ⟨g, fun b α h hh => ?_⟩
  set reduction_of_canonical_height_hypotheses : characteristic_locus → Prop := fun ω => prime_power_lift_condition_reindex g F ω ≠ fun α => Z α ω % (∏ b, Q b α : ℕ) with h_loc_9509
  have h_loc_1010 : Loc reduction_of_canonical_height_hypotheses := ((lF.prime_power_lift_condition_reindex g).exi_114 h_loc_24168).comp fun v => v.1 ≠ v.2
  have hlo_168 : ∀ ω, ¬ reduction_of_canonical_height_hypotheses ω → F (g.1.symm ω) α ≡ Z α ω [ZMOD Q b α] := fun ω hω => by
    rw [show F (g.1.symm ω) α = _ from congrFun (not_not.1 hω) α]
    exact (Int.mod_modEq _ _).of_dvd
      (Int.natCast_dvd_natCast.2 (Finset.dvd_prod_of_mem (fun b => Q b α) (Finset.mem_univ b)))
  have hsub : {ω | ¬ Z α ω ≡ prime_power_lift_condition_reindex h (Z α) ω [ZMOD Q b α]} ⊆ {ω | reduction_of_canonical_height_hypotheses ω} ∪ {ω | prime_power_lift_condition_reindex h reduction_of_canonical_height_hypotheses ω} := fun ω hω => by
    by_contra hcon
    obtain ⟨h₁, h₂⟩ := not_or.1 hcon
    refine hω ((hlo_168 ω h₁).symm.trans ((hres b α _ _ ?_).trans (hlo_168 _ h₂)))
    rw [← hh (g.1.symm (h.1.symm ω))]
    simp [Equiv.Perm.inv_def]
  have homogeneous_component_mem_move : IntegralFieldRealization.real {ω | prime_power_lift_condition_reindex h reduction_of_canonical_height_hypotheses ω} = IntegralFieldRealization.real {ω | reduction_of_canonical_height_hypotheses ω} := PrimeLocalAnalysis.frame_matrix_reindex_eq h h_loc_1010
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ?_)
  rw [homogeneous_component_mem_move, two_mul]
  exact add_le_add hg hg

theorem coprime_family_reduction {R : UltrafilterScale} {Z : σ → prime_residue_family} (l : ∀ α i, Loc (Z α i)) (Q : κ → σ → ℕ → ℕ)
    (hQ : ∀ᶠ i in (R.U : Filter ℕ), (∀ b α, 2 ≤ Q b α i) ∧
      ∀ α, Pairwise fun b b' => Nat.Coprime (Q b α i) (Q b' α i))
    (hu : R.residue_family_compatible_1 Z fun α i => ∏ b, Q b α i) :
    ∃ H : κ → Set ProjectiveVarieties_1, UltrafilterScale.projective_family_condition H ∧ ∀ b, ∀ g ∈ H b, ∀ α, R.SubmodulePreorder (Q b α) (Z α) (g • Z α) := by
  classical
  obtain ⟨idx⟩ := nonempty_embedding_nat (κ × σ)
  let I : κ → ℕ → Finset prime_measure_index := fun b i => Finset.univ.image fun α => sum_sq_norm_inner_matrix_mul_vec_eq (Q b α i) (idx (b, α))
  choose! g hg using fun i (hi : (∀ b α, 2 ≤ Q b α i) ∧
      ∀ α, Pairwise fun b b' => Nat.Coprime (Q b α i) (Q b' α i)) =>
    exists_siegel_combination_matrix (Q := fun b α => Q b α i) (fun α => l α i) hi.1 hi.2 idx
  refine ⟨_, ⟨g, I, fun i b b' hb => ?_, fun _ => rfl⟩, fun b h hh α => ?_⟩
  · refine Finset.disjoint_left.2 fun m hm hm' => ?_
    obtain ⟨α, -, rfl⟩ := Finset.mem_image.1 hm
    obtain ⟨α', -, e⟩ := Finset.mem_image.1 hm'
    exact hb (congrArg Prod.fst (idx.injective (congrArg Prod.snd e))).symm
  · refine (UltrafilterScale.admissible_error_sequence.expansion_const_mul hu 2).mono' (Eventually.of_forall fun _ => measureReal_nonneg)
      (hQ.mono fun i hi => ?_)
    exact hg i hi b α (h i) fun ω => hh i ω _ (Finset.mem_image_of_mem _ (Finset.mem_univ α))

end Ari_102.number_field_zeta_condition.ModularMeasure_4
