module

public import P.FinitePolynomialSystemEstimate_M61676

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators ENNReal

namespace Ari_102.number_field_zeta_condition.FiniteMeasureSpaces
open PrimeLocalAnalysis (sum_sq_norm_inner_matrix_mul_vec_eq exists_geometric_bound_of_generators)

theorem siegel_uniformization_of_generators {π : Type} [Fintype π] [DecidableEq π] (q : π → ℕ) [∀ p, NeZero (q p)]
    (hq : ∀ p, 2 ≤ q p) (idx : π ↪ ℕ) : siegel_uniformization_1 fun ω p => exists_geometric_bound_of_generators (q p) (idx p) ω := by
  have hlt : ∀ p (x : Fin (SizedAtLeastTwo.size (sum_sq_norm_inner_matrix_mul_vec_eq (q p) (idx p)))), (x : ℕ) < q p := fun p x => by
    have : (x : ℕ) < q p - 2 + 2 := x.isLt
    have := hq p
    omega
  let f : (∀ n : ↥(Finset.univ.image fun p => sum_sq_norm_inner_matrix_mul_vec_eq (q p) (idx p)), Fin (SizedAtLeastTwo.size n.1)) →
      ∀ p, ZMod (q p) := fun x p => (x ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ p)⟩ : ℕ)
  have hf : f.Injective := fun x y h => funext fun ⟨n, hn⟩ => by
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hn
    have e := congrFun h p
    simp only [f, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (hlt p _)] at e
    exact Fin.ext e
  refine (PrimeLocalAnalysis.finite_projection_uniformization _).comp (PrimeLocalAnalysis.uniform_fibers_of_equiv (.ofBijective f
    ((Fintype.bijective_iff_injective_and_card f).2 ⟨hf, ?_⟩)))
  simp only [Fintype.card_pi, Fintype.card_fin, ZMod.card, Finset.prod_coe_sort]
  rw [Finset.prod_image (g := fun p => sum_sq_norm_inner_matrix_mul_vec_eq (q p) (idx p))
    fun p _ p' _ h => idx.injective (congrArg Prod.snd h)]
  exact Finset.prod_congr rfl fun p _ => Nat.sub_add_cancel (hq p)
theorem map_integer_coordinates_eq_pi_1 {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)]
    {E : characteristic_locus → ∀ α, ZMod (q α)} (h : siegel_uniformization_1 E) :
    IntegralFieldRealization.map (fun ω α => ((E ω α).val : ℤ)) = Measure.pi fun α => integer_measure (q α) := by
  have := fun α => is_probability_measure_of_one_le (u := q α) (by exact_mod_cast NeZero.one_le)
  have l : Loc fun ω α => ((E ω α).val : ℤ) := h.1.comp fun x α => ((x α).val : ℤ)
  refine Measure.ext_of_singleton fun c => ?_
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _),
    Measure.pi_singleton, ENNReal.toReal_prod, ← measureReal_def,
    map_measureReal_apply (measurable_of_loc l) MeasurableSet.of_discrete]
  simp only [← measureReal_def, uniform_on_real_singleton (Set.finite_Ico _ _), Set.ncard_Ico,
    Int.toNat_natCast, sub_zero]
  by_cases combine_arithmetic_bounds : ∀ α, c α ∈ Set.Ico (0 : ℤ) (q α)
  · have e : (fun ω α => ((E ω α).val : ℤ)) ⁻¹' {c} = {ω | E ω = fun α => (c α : ZMod (q α))} :=
      Set.ext fun ω => by
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_setOf_eq, funext_iff]
        refine forall_congr' fun α => ⟨fun h' => ?_, fun h' => ?_⟩
        · simp [← h']
        · rw [h', ZMod.val_intCast, Int.emod_eq_of_lt (combine_arithmetic_bounds α).1 (combine_arithmetic_bounds α).2]
    rw [e, ← thi_100, h.2]
    simp [combine_arithmetic_bounds, Fintype.card_pi]
  · obtain ⟨α, hα⟩ := not_forall.1 combine_arithmetic_bounds
    rw [Finset.prod_eq_zero (Finset.mem_univ α) (by simp [hα]), Set.preimage_eq_empty
      (Set.disjoint_singleton_left.2 fun ⟨ω, hω⟩ => hα (by
        rw [← hω]; exact ⟨Nat.cast_nonneg _, Int.ofNat_lt.2 (ZMod.val_lt _)⟩)),
      measureReal_empty]
variable {κ σ ι : Type} [Fintype κ] [Fintype σ] [DecidableEq ι] (eval_sum_elim_eq_algebra_map_mul : σ → ι) (c : κ → ι) {Q : κ →
    ℕ}

theorem exists_local_uniform_crt (hQ : ∀ b, 2 ≤ Q b) (hc : Pairwise fun b b' => Nat.Coprime (Q b) (Q b'))
    (idx : κ × σ ↪ ℕ) :
    ∃ F : characteristic_locus → σ → ℤ, Loc F ∧
      (IntegralFieldRealization.map F = Measure.pi fun α => integer_measure (∏ b with c b = eval_sum_elim_eq_algebra_map_mul α, Q b : ℕ)) ∧
      ∀ b α, eval_sum_elim_eq_algebra_map_mul α = c b → ∀ ω ω' : characteristic_locus, ω (sum_sq_norm_inner_matrix_mul_vec_eq (Q b) (idx (b, α))) = ω' (sum_sq_norm_inner_matrix_mul_vec_eq (Q b) (idx (b, α))) →
        F ω α ≡ F ω' α [ZMOD Q b] := by
  classical
  haveI : ∀ b, NeZero (Q b) := fun b => ⟨by linarith [hQ b]⟩
  let s α : Finset κ := Finset.univ.filter fun b => c b = eval_sum_elim_eq_algebra_map_mul α
  let e α : ZMod (∏ b ∈ s α, Q b) ≃+* ∀ i : s α, ZMod (Q i) :=
    (ZMod.ringEquivCongr (Finset.prod_coe_sort _ Q).symm).trans
      (ZMod.prodEquivPi (fun i : s α => Q i) fun i j hij => hc fun h => hij (Subtype.ext h))
  haveI : ∀ α, NeZero (∏ b ∈ s α, Q b) := fun _ =>
    ⟨Finset.prod_ne_zero_iff.2 fun b _ => NeZero.ne _⟩
  let f : (∀ p : κ × σ, ZMod (Q p.1)) →+ ∀ α, ZMod (∏ b ∈ s α, Q b) :=
    { toFun x α := (e α).symm fun i => x (i.1, α)
      map_zero' := funext fun α => (e α).symm.map_zero
      map_add' x y := funext fun α => (e α).symm.map_add _ _ }
  have hG := (siegel_uniformization_of_generators (fun p => Q p.1) (fun p => hQ p.1) idx).comp (PrimeLocalAnalysis.prime_condition_of_surjective f
    fun z => ⟨fun p => if hp : c p.1 = eval_sum_elim_eq_algebra_map_mul p.2 then e p.2 (z p.2) ⟨p.1, by simp [s, hp]⟩ else 0,
      funext fun α => (e α).symm_apply_eq.2 (funext fun i => by
        simp [(Finset.mem_filter.1 i.2).2])⟩)
  refine ⟨_, hG.1.comp fun y α => ((y α).val : ℤ), map_integer_coordinates_eq_pi_1 hG, fun b α hb ω ω' hω => ?_⟩
  have hmem : b ∈ s α := by simp [s, hb]
  have key ω : (((f (fun p => exists_geometric_bound_of_generators (Q p.1) (idx p) ω) α).val : ℤ) : ZMod (Q b)) =
      exists_geometric_bound_of_generators (Q b) (idx (b, α)) ω := by
    have := RingHom.congr_fun (Subsingleton.elim ((Pi.evalRingHom (fun i : s α => ZMod (Q i))
      ⟨b, hmem⟩).comp (e α)) (ZMod.castHom (Finset.dvd_prod_of_mem Q hmem) (ZMod (Q b))))
    rw [Int.cast_natCast, ZMod.natCast_val]
    simpa [f] using (this (f (fun p => exists_geometric_bound_of_generators (Q p.1) (idx p) ω) α)).symm
  rw [← ZMod.intCast_eq_intCast_iff]
  exact (key ω).trans ((congrArg (fun v : Fin _ => ((v : ℕ) : ZMod (Q b))) hω).trans (key ω').symm)
theorem exists_siegel_combination_matrix {Z : σ → characteristic_locus → ℤ} (l : ∀ α, Loc (Z α)) (hQ : ∀ b, 2 ≤ Q b)
    (hc : Pairwise fun b b' => Nat.Coprime (Q b) (Q b')) (idx : κ × σ ↪ ℕ) :
    ∃ g : configuration_permutation_subgroup, ∀ b α, eval_sum_elim_eq_algebra_map_mul α = c b → ∀ h : configuration_permutation_subgroup,
      (∀ ω, (g⁻¹ * h * g : configuration_permutation_subgroup).1 ω (sum_sq_norm_inner_matrix_mul_vec_eq (Q b) (idx (b, α))) = ω (sum_sq_norm_inner_matrix_mul_vec_eq (Q b) (idx (b, α)))) →
      IntegralFieldRealization.real {ω | ¬ Z α ω ≡ prime_power_lift_condition_reindex h (Z α) ω [ZMOD Q b]} ≤
        2 * valuation_bound_weighted_family (IntegralFieldRealization.map fun ω α => Z α ω % (∏ b with c b = eval_sum_elim_eq_algebra_map_mul α, Q b : ℕ))
          (Measure.pi fun α => integer_measure (∏ b with c b = eval_sum_elim_eq_algebra_map_mul α, Q b : ℕ)) := by
  classical
  obtain ⟨F, lF, hF, hres⟩ := exists_local_uniform_crt eval_sum_elim_eq_algebra_map_mul c hQ hc idx
  have has_lift : Loc fun ω α => Z α ω % (∏ b with c b = eval_sum_elim_eq_algebra_map_mul α, Q b : ℕ) :=
    (PrimeLocalAnalysis.Loc.wei_100 l).comp fun x α => x α % (∏ b with c b = eval_sum_elim_eq_algebra_map_mul α, Q b : ℕ)
  obtain ⟨g, hg⟩ := disagreement_measure_le_weight lF has_lift
  rw [hF, measure_pair_bound_comm] at hg
  refine ⟨g, fun b α hb h hh => ?_⟩
  let A ω := prime_power_lift_condition_reindex g F ω ≠ fun α => Z α ω % (∏ b with c b = eval_sum_elim_eq_algebra_map_mul α, Q b : ℕ)
  have mab_100 ω (hω : ¬ A ω) : Z α ω ≡ F (g.1.symm ω) α [ZMOD Q b] := by
    rw [show F (g.1.symm ω) α = _ from congrFun (not_not.1 hω) α]
    exact (Int.mod_modEq _ _).symm.of_dvd (Int.natCast_dvd_natCast.2
      (Finset.dvd_prod_of_mem Q (Finset.mem_filter.2 ⟨Finset.mem_univ _, hb.symm⟩)))
  have inv ω : F (g.1.symm (h.1.symm ω)) α ≡ F (g.1.symm ω) α [ZMOD Q b] :=
    hres b α hb _ _ (by simpa [Equiv.Perm.inv_def] using (hh (g.1.symm (h.1.symm ω))).symm)
  have e2 : thi_100 (prime_power_lift_condition_reindex h A) = thi_100 A := PrimeLocalAnalysis.frame_matrix_reindex_eq h (((lF.prime_power_lift_condition_reindex g).exi_114 has_lift).comp fun p => p.1 ≠ p.2)
  calc IntegralFieldRealization.real {ω | ¬ Z α ω ≡ prime_power_lift_condition_reindex h (Z α) ω [ZMOD Q b]}
    _ ≤ IntegralFieldRealization.real ({ω | A ω} ∪ {ω | prime_power_lift_condition_reindex h A ω}) := measureReal_mono fun ω hω => by_contra fun hn =>
        hω ((mab_100 ω (not_or.1 hn).1).trans ((inv ω).symm.trans (mab_100 _ (not_or.1 hn).2).symm))
    _ ≤ thi_100 A + thi_100 (prime_power_lift_condition_reindex h A) := measureReal_union_le _ _
    _ ≤ _ := by rw [e2]; unfold thi_100; linarith
end Ari_102.number_field_zeta_condition.FiniteMeasureSpaces
