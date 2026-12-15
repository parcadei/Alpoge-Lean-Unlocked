module

public import P.LambdaPowerBounds_M75852

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.WeightFiltrationSplitting
open MetricCone

section Vars
variable {q : ℕ} [NeZero q] {Θ Γ : Type} {X : characteristic_locus → ZMod q} {Z : characteristic_locus → Θ}

theorem exists_independent_directional_difference (hX : siegel_uniformization_1 X) (hi : Indep X Z) (f : Θ → ℤ) :
    siegel_uniformization_1 (valuation_of_directional_difference X fun ω => f (Z ω)) ∧ Indep (valuation_of_directional_difference X fun ω => f (Z ω)) Z :=
  hi.finite_polynomial_system_estimate hX fun c => Equiv.addRight (f c : ZMod q)

omit [NeZero q] in
theorem directional_difference_relation (f : Θ → ℤ) : observable_relation (valuation_of_directional_difference X fun ω => f (Z ω)) (exi_114 X Z) := fun _ _ e => by
  simp only [valuation_of_directional_difference, (Prod.mk.inj e).1, (Prod.mk.inj e).2]

theorem observable_relation_prime_power_zero_one {A : characteristic_locus → Γ} : observable_relation A (exi_114 A Z) := fun _ _ e => (Prod.mk.inj e).1
theorem coordinate_pair_relation {A : characteristic_locus → Γ} : observable_relation Z (exi_114 A Z) := fun _ _ e => (Prod.mk.inj e).2
theorem random_variable_relation_refl : observable_relation Z Z := fun _ _ e => e
end Vars

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : prime_measure_space_2 p} [W.IsDense] {n : ℕ} {lam η : ℝ} {T : Tow_100 W n lam η}
  {q : ℕ} [NeZero q] {j : ℕ} {δ : ℝ} {yo : (characteristic_locus → ZMod q) → W.M.F} {Θ : Type} {X : characteristic_locus → ZMod q} {Z : characteristic_locus → Θ}

theorem reindex_add_fixed (h : HomogeneousMonomialCircuit T j δ yo) (hX : siegel_uniformization_1 X) (hi : Indep X Z) {X' : characteristic_locus → ZMod q} (hX' : siegel_uniformization_1 X')
    (hi' : Indep X' (exi_114 X Z)) {g : residue_coordinate_space} (coordinate_variable : prime_power_lift_condition_reindex g X = fun ω => X ω + X' ω) (h_loc_175 : prime_power_lift_condition_reindex g X' = X') (coordinate_directional_data : prime_power_lift_condition_reindex g Z = Z)
    (f : Θ → ℤ) {y : W.M.F} (hy : bou_100 Z y) :
    dist (g • (nonnegative_scale_3 η lam • witt_lift_matrix_condition W X' ⊞₂ (yo (valuation_of_directional_difference X fun ω => f (Z ω)) ⊞₂ y)))
      (nonnegative_scale_3 η lam • witt_lift_matrix_condition W X' ⊞₂ (yo (valuation_of_directional_difference X fun ω => f (Z ω)) ⊞₂ y)) ≤ δ := by
  obtain ⟨hV, -⟩ := exists_independent_directional_difference hX hi f
  have mem_subfield_of_fixed_by_aut : bou_100 X' (nonnegative_scale_3 η lam • witt_lift_matrix_condition W X') := bounded_and_zero_smul (bounded_parameter_set_of_loc hX'.1) _
  have exists_full_root_presentation : prime_power_lift_condition_reindex g (valuation_of_directional_difference X fun ω => f (Z ω)) = fun ω => (valuation_of_directional_difference X fun ω => f (Z ω)) ω + X' ω := funext fun ω => by
    have e₁ : X (g.1.symm ω) = X ω + X' ω := congrFun coordinate_variable ω
    have e₂ : Z (g.1.symm ω) = Z ω := congrFun coordinate_directional_data ω
    simp only [valuation_of_directional_difference, Function.comp, e₁, e₂, add_right_comm]
  rw [(indep_dist_and_assoc hi' ((mem_polar_cone_of_local hX'.1).smul _) mem_subfield_of_fixed_by_aut ((h.eqv.exists_base_coordinates_of_galois_stable_line hV).mono (directional_difference_relation f)) (hy.mono coordinate_pair_relation)).2,
    smul_box_add, smul_box_add, mem_subfield_of_fixed_by_aut g h_loc_175, hy g coordinate_directional_data, h.eqv g _ hV, exists_full_root_presentation]
  refine (dist_translate_scaled_sum _ _ _ _).trans ?_
  rw [dist_self, add_zero, binary_sum_comm, binary_sum_comm _ (yo (valuation_of_directional_difference _ _))]
  exact h.up _ _ (uniform_pair_iff.2 ⟨hV, hX', (hi'.mono random_variable_relation_refl (directional_difference_relation f)).symm⟩)

theorem rank_preserving_evaluation_estimate (h : HomogeneousMonomialCircuit T j δ yo) (hX : siegel_uniformization_1 X) (hi : Indep X Z) {ι : Type} [Fintype ι] (f : ι → Θ → ℤ) {y : W.M.F}
    (hy : bou_100 Z y) {L : RankPreservingEvaluation W.M W.mass} {ν : ι → AlgebraicClosure (ZMod p)} {ϑ R τ D : ℝ} {u : W.M.F}
    (hu : bou_100 (exi_114 X Z) u) (hs : finite_lattice_configuration L ν ϑ R τ D (exi_114 X Z) (fun i => yo (valuation_of_directional_difference X fun ω => f i (Z ω)) ⊞₂ y) u)
    {a : ℝ≥0} (ha : (nonnegative_scale_3 η lam : ℝ) * a ≤ R) (hτ : τ ≤ 3)
    (clip : ∀ X' : characteristic_locus → ZMod q, siegel_uniformization_1 X' → nonnegative_scale_3 η lam * dist (witt_lift_matrix_condition W X') ((witt_lift_matrix_condition W X').prime_weight_bound_of_uniform_estimate a) ≤ τ) :
    observable_family_close (δ + 2 * τ + D) (transport_along_observable X (filtration_level_condition_bounded_filtration_map X u)) fun X => nonnegative_scale_3 η lam • witt_lift_matrix_condition W X := by
  obtain ⟨X', hX', hi'⟩ := exists_independent_subset_rank_bound (ZMod q) (hX.1.exi_114 hi.2.1)
  obtain ⟨g, coordinate_variable, coordinate_directional_data⟩ := exists_reindex_of_indep hX (hi'.indep_pair_reassoc hi).2 fun c => Equiv.addRight c.1
  have h_loc_175 : prime_power_lift_condition_reindex g X' = X' := congrArg (Prod.fst ∘ ·) coordinate_directional_data
  set x := nonnegative_scale_3 η lam • witt_lift_matrix_condition W X'
  set definable_exists_of_reindexing := nonnegative_scale_3 η lam • (witt_lift_matrix_condition W X').prime_weight_bound_of_uniform_estimate a
  have preserved_under_nonneg_shift : mem_polar_cone_1 x := (mem_polar_cone_of_local hX'.1).smul _
  have fix : bou_100 X' x := bounded_and_zero_smul (bounded_parameter_set_of_loc hX'.1) _
  have range : filtration_level_condition definable_exists_of_reindexing R := ((filtration_level_of_weight_bound a _).smul _).mono ha
  have mab_100 : dist definable_exists_of_reindexing x ≤ τ := by rw [MetricCone.dist_smul_smul, dist_comm]; exact clip X' hX'
  have exists_full_root_presentation := hs X' (fun _ => x) (fun _ => definable_exists_of_reindexing) x (L.eq_constant_of_derivations_eq_zero definable_exists_of_reindexing) g (δ + 2 * τ) hX' hi' (fun _ => ⟨preserved_under_nonneg_shift, fix, range, mab_100⟩)
    preserved_under_nonneg_shift fix ((L.filtration_level_eval_bind_iff 0).1 (by rwa [L.eval_bind_constant])) (by simp [L.filtration_mass_trivial_eq_zero]) (by simp [L.filtration_mass_trivial_eq_zero])
    (fun _ => by rw [L.eval_bind_constant]; linarith) (by rw [L.eval_bind_constant]; linarith) fun i => by
      have h_loc_11527 := dist_translate_scaled_sum definable_exists_of_reindexing (yo (valuation_of_directional_difference X fun ω => f i (Z ω)) ⊞₂ y) x (yo (valuation_of_directional_difference X fun ω => f i (Z ω)) ⊞₂ y)
      rw [dist_self] at h_loc_11527
      linarith [displacement_le_add_twice_dist g (definable_exists_of_reindexing ⊞₂ (yo (valuation_of_directional_difference X fun ω => f i (Z ω)) ⊞₂ y)) (x ⊞₂ (yo (valuation_of_directional_difference X fun ω => f i (Z ω)) ⊞₂ y)),
        reindex_add_fixed h hX hi hX' hi' coordinate_variable h_loc_175 (congrArg (Prod.snd ∘ ·) coordinate_directional_data) (f i) hy]
  have h_loc_4134 : prime_power_lift_condition_reindex g (exi_114 X' X) = exi_114 X' fun ω => X ω + X' ω :=
    funext fun ω => Prod.ext (congrFun h_loc_175 ω) (congrFun coordinate_variable ω)
  have proj := (bounded_filtration_displacement_le (g := g) (Z := exi_114 X' X) (h_loc_4134 ▸ fun ω ω' e => by
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    exact Prod.ext e₁ (add_right_cancel (e₂.trans (congrArg _ e₁.symm)))) (h_loc_4134 ▸ fun ω ω' e => by
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    exact Prod.ext e₁ (congrArg₂ _ e₂ e₁)) (x ⊞₂ u)).trans exists_full_root_presentation
  obtain ⟨eqv, self⟩ := equivariant_extension_spec hX (bounded_filtration_map_mem X u)
  rw [filtration_map_independent_sum hi' observable_relation_prime_power_zero_one preserved_under_nonneg_shift fix hu, smul_box_add, fix g h_loc_175, ← self, eqv g X hX, coordinate_variable, binary_sum_comm, binary_sum_comm x] at proj
  exact equivariant_bound_of_indep eqv (fun g E hE => by rw [smul_comm, smul_local_observable g hE.1])
    (uniform_pair_iff.2 ⟨hX, hX', (hi'.mono random_variable_relation_refl observable_relation_prime_power_zero_one).symm⟩) proj

end Ari_102.PrimeLocalAnalysis.WeightFiltrationSplitting
