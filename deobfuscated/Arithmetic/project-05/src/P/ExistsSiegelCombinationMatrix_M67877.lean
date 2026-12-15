module

public import P.FinitePolynomialSystemEstimate_M61676

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators ENNReal

namespace Ari_102.number_field_zeta_condition.FiniteMeasureSpaces
open PrimeLocalAnalysis (sum_sq_norm_inner_matrix_mul_vec_eq exists_geometric_bound_of_generators)

theorem siegel_uniformization_of_generators {π : Type} [Fintype π] [DecidableEq π] (q : π → ℕ) [∀ p, NeZero (q p)] (hq : ∀ p, 2 ≤ q p)
    (idx : π ↪ ℕ) : siegel_uniformization_1 fun ω p => exists_geometric_bound_of_generators (q p) (idx p) ω := by
  have h₁ : ∀ p, siegel_uniformization_1 (exists_geometric_bound_of_generators (q p) (idx p)) := fun p =>
    (PrimeLocalAnalysis.joint_iff_marginals_and_independence.1 (PrimeLocalAnalysis.uniformization_row_sum (hq p) (σ := Unit) ⟨fun _ => idx p, fun _ _ _ => rfl⟩)).1 ()
  refine PrimeLocalAnalysis.joint_iff_marginals_and_independence.2 ⟨h₁, fun p => (h₁ p).1, fun c => ?_⟩
  have hinj : Function.Injective fun p => sum_sq_norm_inner_matrix_mul_vec_eq (q p) (idx p) := fun p p' h => idx.injective (congrArg Prod.snd h)
  have hind : iIndepFun (fun (n : prime_measure_index) (ω : characteristic_locus) => ω n) IntegralFieldRealization :=
    iIndepFun_infinitePi (X := fun _ x => x) fun _ => measurable_id
  have h := (hind.precomp hinj).measure_inter_preimage_eq_mul Finset.univ
    (sets := fun p => {a | ((a : ℕ) : ZMod (q p)) = c p}) fun _ _ => MeasurableSet.of_discrete
  simp only [thi_100, measureReal_def, ← ENNReal.toReal_prod]
  refine congrArg ENNReal.toReal (Eq.trans (congrArg IntegralFieldRealization ?_) h)
  ext ω
  simp [exists_geometric_bound_of_generators]

theorem map_integer_coordinates_eq_pi_1 {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)]
    {E : characteristic_locus → ∀ α, ZMod (q α)} (h : siegel_uniformization_1 E) :
    IntegralFieldRealization.map (fun ω α => ((E ω α).val : ℤ)) = Measure.pi fun α => integer_measure (q α) := by
  have := fun α => is_probability_measure_of_one_le (u := q α) (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne (q α)))
  have l : Loc fun ω α => ((E ω α).val : ℤ) := h.1.comp fun x α => ((x α).val : ℤ)
  refine Measure.ext_of_singleton fun c => ?_
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _), Measure.pi_singleton,
    ENNReal.toReal_prod, ← measureReal_def, map_measureReal_apply (measurable_of_loc l) MeasurableSet.of_discrete]
  have hc : ∀ α, (Set.Ico (0 : ℤ) (q α)).ncard = q α := fun α => by
    rw [← Finset.coe_Ico, Set.ncard_coe_finset]
    simp
  simp only [← measureReal_def, uniform_on_real_singleton (Set.finite_Ico _ _), hc]
  by_cases combine_arithmetic_bounds : ∀ α, c α ∈ Set.Ico (0 : ℤ) (q α)
  · have e : (fun ω α => ((E ω α).val : ℤ)) ⁻¹' {c} = {ω | E ω = fun α => (c α : ZMod (q α))} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, funext_iff]
      refine forall_congr' fun α => ⟨fun h' => by rw [← h', Int.cast_natCast, ZMod.natCast_zmod_val], fun h' => ?_⟩
      rw [h', ZMod.val_intCast, Int.emod_eq_of_lt (combine_arithmetic_bounds α).1 (combine_arithmetic_bounds α).2]
    rw [e]
    refine (h.2 _).trans ?_
    simp [combine_arithmetic_bounds]
  · obtain ⟨α, hα⟩ := not_forall.1 combine_arithmetic_bounds
    have e : (fun ω α => ((E ω α).val : ℤ)) ⁻¹' {c} = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun ω hω => hα ?_
      rw [← Set.mem_singleton_iff.1 hω]
      exact ⟨Nat.cast_nonneg _, Int.ofNat_lt.2 (ZMod.val_lt _)⟩
    rw [e, measureReal_empty, Finset.prod_eq_zero (Finset.mem_univ α) (by simp [hα])]

variable {κ σ ι : Type} [Fintype κ] [Fintype σ] [DecidableEq ι] (eval_sum_elim_eq_algebra_map_mul : σ → ι) (c : κ → ι) {Q : κ → ℕ}

theorem exists_local_uniform_crt (hQ : ∀ b, 2 ≤ Q b) (hc : Pairwise fun b b' => Nat.Coprime (Q b) (Q b')) (idx : κ × σ ↪ ℕ) :
    ∃ F : characteristic_locus → σ → ℤ, Loc F ∧ (IntegralFieldRealization.map F = Measure.pi fun α => integer_measure (∏ b with c b = eval_sum_elim_eq_algebra_map_mul α, Q b : ℕ)) ∧
      ∀ b α, eval_sum_elim_eq_algebra_map_mul α = c b → ∀ ω ω' : characteristic_locus, ω (sum_sq_norm_inner_matrix_mul_vec_eq (Q b) (idx (b, α))) = ω' (sum_sq_norm_inner_matrix_mul_vec_eq (Q b) (idx (b, α))) →
        F ω α ≡ F ω' α [ZMOD Q b] := by
  classical
  have e : ∀ α, ∏ b with c b = eval_sum_elim_eq_algebra_map_mul α, Q b = ∏ b : {b // c b = eval_sum_elim_eq_algebra_map_mul α}, Q b := fun α =>
    Finset.prod_subtype _ (by simp) _
  simp only [e]
  have : ∀ b, NeZero (Q b) := fun b => ⟨by have := hQ b; omega⟩
  have : ∀ α, NeZero (∏ b : {b // c b = eval_sum_elim_eq_algebra_map_mul α}, Q b) := fun α => ⟨Finset.prod_ne_zero_iff.2 fun b _ => NeZero.ne _⟩
  let exists_integer_approximation := fun α => ZMod.prodEquivPi (fun b : {b // c b = eval_sum_elim_eq_algebra_map_mul α} => Q b) fun b b' h => hc (Subtype.coe_ne_coe.2 h)
  let finite_index_comap : (Σ α, {b // c b = eval_sum_elim_eq_algebra_map_mul α}) ↪ ℕ := ⟨fun p => idx (p.2, p.1), by
    rintro ⟨α, b, hb⟩ ⟨α', b', hb'⟩ h
    obtain ⟨rfl, rfl⟩ : b = b' ∧ α = α' := Prod.ext_iff.1 (idx.injective h)
    rfl⟩
  have hE := (siegel_uniformization_of_generators (fun p : Σ α, {b // c b = eval_sum_elim_eq_algebra_map_mul α} => Q p.2) (fun p => hQ _) finite_index_comap).comp (PrimeLocalAnalysis.uniform_fibers_of_equiv
    ((Equiv.piCurry fun α (b : {b // c b = eval_sum_elim_eq_algebra_map_mul α}) => ZMod (Q b)).trans
      (Equiv.piCongrRight fun α => (exists_integer_approximation α).symm.toEquiv)))
  refine ⟨_, hE.1.comp fun x α => ((x α).val : ℤ), map_integer_coordinates_eq_pi_1 hE, fun b α hb ω ω' h => ?_⟩
  have h_loc_23868 : ∀ x, (((ZMod.val x : ℕ) : ℤ) : ZMod (Q b)) = exists_integer_approximation α x ⟨b, hb.symm⟩ := fun x => by
    rw [Int.cast_natCast, ZMod.natCast_val]
    exact ((ZMod.prodEquivPi_apply (fun b : {b // c b = eval_sum_elim_eq_algebra_map_mul α} => Q b) _ x ⟨b, hb.symm⟩).trans
      (ZMod.castHom_apply _)).symm
  have key : ∀ ω : characteristic_locus, ((((exists_integer_approximation α).symm fun b => exists_geometric_bound_of_generators (Q b) (idx (b, α)) ω).val : ℤ) : ZMod (Q b)) =
      exists_geometric_bound_of_generators (Q b) (idx (b, α)) ω := fun ω => by
    have := congrFun ((exists_integer_approximation α).apply_symm_apply fun b => exists_geometric_bound_of_generators (Q b) (idx (b, α)) ω) ⟨b, hb.symm⟩
    exact (h_loc_23868 _).trans this
  refine (ZMod.intCast_eq_intCast_iff _ _ _).1 ((key ω).trans (Eq.trans ?_ (key ω').symm))
  simp only [exists_geometric_bound_of_generators, h]

theorem exists_siegel_combination_matrix {Z : σ → characteristic_locus → ℤ} (l : ∀ α, Loc (Z α)) (hQ : ∀ b, 2 ≤ Q b)
    (hc : Pairwise fun b b' => Nat.Coprime (Q b) (Q b')) (idx : κ × σ ↪ ℕ) :
    ∃ g : configuration_permutation_subgroup, ∀ b α, eval_sum_elim_eq_algebra_map_mul α = c b → ∀ h : configuration_permutation_subgroup,
      (∀ ω, (g⁻¹ * h * g : configuration_permutation_subgroup).1 ω (sum_sq_norm_inner_matrix_mul_vec_eq (Q b) (idx (b, α))) = ω (sum_sq_norm_inner_matrix_mul_vec_eq (Q b) (idx (b, α)))) →
      IntegralFieldRealization.real {ω | ¬ Z α ω ≡ prime_power_lift_condition_reindex h (Z α) ω [ZMOD Q b]} ≤
        2 * valuation_bound_weighted_family (IntegralFieldRealization.map fun ω α => Z α ω % (∏ b with c b = eval_sum_elim_eq_algebra_map_mul α, Q b : ℕ))
          (Measure.pi fun α => integer_measure (∏ b with c b = eval_sum_elim_eq_algebra_map_mul α, Q b : ℕ)) := by
  obtain ⟨F, lF, hF, hres⟩ := exists_local_uniform_crt eval_sum_elim_eq_algebra_map_mul c hQ hc idx
  have h_loc_24168 : Loc fun ω α => Z α ω % (∏ b with c b = eval_sum_elim_eq_algebra_map_mul α, Q b : ℕ) :=
    (PrimeLocalAnalysis.Loc.wei_100 l).comp fun x α => x α % (∏ b with c b = eval_sum_elim_eq_algebra_map_mul α, Q b : ℕ)
  obtain ⟨g, hg⟩ := disagreement_measure_le_weight lF h_loc_24168
  rw [hF, measure_pair_bound_comm] at hg
  refine ⟨g, fun b α hb h hh => ?_⟩
  set reduction_of_canonical_height_hypotheses : characteristic_locus → Prop := fun ω => prime_power_lift_condition_reindex g F ω ≠ fun α => Z α ω % (∏ b with c b = eval_sum_elim_eq_algebra_map_mul α, Q b : ℕ) with h_loc_9509
  have h_loc_1010 : Loc reduction_of_canonical_height_hypotheses := ((lF.prime_power_lift_condition_reindex g).exi_114 h_loc_24168).comp fun v => v.1 ≠ v.2
  have hlo_168 : ∀ ω, ¬ reduction_of_canonical_height_hypotheses ω → F (g.1.symm ω) α ≡ Z α ω [ZMOD Q b] := fun ω hω => by
    rw [show F (g.1.symm ω) α = _ from congrFun (not_not.1 hω) α]
    refine (Int.mod_modEq _ _).of_dvd (Int.natCast_dvd_natCast.2 (Finset.dvd_prod_of_mem _ ?_))
    simp [hb]
  have hsub : {ω | ¬ Z α ω ≡ prime_power_lift_condition_reindex h (Z α) ω [ZMOD Q b]} ⊆ {ω | reduction_of_canonical_height_hypotheses ω} ∪ {ω | prime_power_lift_condition_reindex h reduction_of_canonical_height_hypotheses ω} := fun ω hω => by
    by_contra hcon
    obtain ⟨h₁, h₂⟩ := not_or.1 hcon
    refine hω ((hlo_168 ω h₁).symm.trans ((hres b α hb _ _ ?_).trans (hlo_168 _ h₂)))
    rw [← hh (g.1.symm (h.1.symm ω))]
    simp [Equiv.Perm.inv_def]
  have homogeneous_component_mem_move : IntegralFieldRealization.real {ω | prime_power_lift_condition_reindex h reduction_of_canonical_height_hypotheses ω} = IntegralFieldRealization.real {ω | reduction_of_canonical_height_hypotheses ω} := PrimeLocalAnalysis.frame_matrix_reindex_eq h h_loc_1010
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ?_)
  rw [homogeneous_component_mem_move, two_mul]
  exact add_le_add hg hg

end Ari_102.number_field_zeta_condition.FiniteMeasureSpaces
