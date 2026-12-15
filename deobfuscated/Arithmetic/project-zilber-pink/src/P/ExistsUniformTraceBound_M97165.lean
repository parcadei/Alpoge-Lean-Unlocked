module

public import P.EquivariantFiltrationAssignment_M95591

namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
export _root_.Ari_102.PrimeLocalAnalysis (ResidueStabilizerSequence admissible_ray_prime_power uniformized_polar_family_bound conj exists_independent_subset_rank_bound weighted_matrix_closed_cone)
export _root_.Ari_102.PrimeLocalAnalysis (orbit_average_sq_dist_le equiv_bounded_multiplier)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.BoxCone
export _root_.Ari_102.PrimeLocalAnalysis.BoxCone (prime_power_fiber_scaling_finset_sum)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.BoxCone
namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.FiniteAverages
open _root_.Ari_102 _root_.Ari_102.PrimeLocalAnalysis

open MetricCone Had_100

section Seq

variable {Γ : Type} [Fintype Γ]

def sequence_locus_condition (E : ℕ → characteristic_locus → Γ) : Prop :=
  ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (i : σ ↪ ℕ), siegel_uniformization_1 fun ω α => E (i α) ω

variable {E : ℕ → characteristic_locus → Γ} (hE : sequence_locus_condition E)

include hE

theorem sequence_locus_condition.exi_114 {a b : ℕ} (h : a ≠ b) : siegel_uniformization_1 (exi_114 (E a) (E b)) := by
  have inj : Function.Injective ![a, b] := by
    intro x y hxy
    fin_cases x <;> fin_cases y <;> simp_all [eq_comm]
  exact siegel_uniformization_comp_equiv (hE (Fin 2) ⟨_, inj⟩) (piFinTwoEquiv fun _ => _)

theorem sequence_locus_condition.exists_residue_stabilizer_sequence : ∃ g, ResidueStabilizerSequence (E 0) (fun i => E (i + 1)) g := by
  have conj : ∀ i : ℕ, ∃ g : residue_coordinate_space, prime_power_lift_condition_reindex g (E 0) = E 0 ∧ prime_power_lift_condition_reindex g (E 1) = E (i + 1) := fun i => by
    obtain ⟨g, hg⟩ := conj' (hE.exi_114 one_ne_zero).1 (hE.exi_114 i.succ_ne_zero).1 fun c =>
      ((hE.exi_114 one_ne_zero).2 c).trans ((hE.exi_114 i.succ_ne_zero).2 c).symm
    exact ⟨g, congrArg (Prod.snd ∘ ·) hg, congrArg (Prod.fst ∘ ·) hg⟩
  choose g hg using conj
  refine ⟨g, ⟨fun i => (hg i).1, fun i => (hg i).2, fun i => ?_⟩⟩
  refine (indep_coordinate_complement (hE (Fin (i + 2)) Fin.valEmbedding) (Fin.last (i + 1))).mono (fun _ _ e => e)
    fun ω ω' e => Prod.ext ?_ (funext fun l => ?_)
  · exact congrFun e ⟨0, fun h => by simp [Fin.ext_iff] at h⟩
  · exact congrFun e ⟨l.succ.castSucc, fun h => by simp [Fin.ext_iff] at h; omega⟩

end Seq

section arithmetic_chart_valuation_condition

variable {K : Type} [Field K] {W : NormalizedMeasureAction K} {Γ : Type} [Fintype Γ] [AddCommGroup Γ]

omit [AddCommGroup Γ] in
theorem sequence_locus_condition.tendsto_reindexed_averages {E : ℕ → characteristic_locus → Γ} (hE : sequence_locus_condition E) {z : (characteristic_locus → Γ) → (characteristic_locus → Γ) → W.M.F}
    (hz : ∀ (g : residue_coordinate_space) L L', siegel_uniformization_1 (PrimeLocalAnalysis.exi_114 L L') → g • z L L' = z (prime_power_lift_condition_reindex g L) (prime_power_lift_condition_reindex g L')) :
    Tendsto (disjoint_average_norm_dist_bounds fun i => z (E 0) (E (i + 1))) atTop (𝓝 (filtration_level_condition_bounded_filtration_map (E 0) (z (E 0) (E 1)))) := by
  have fx : ∀ {a b : ℕ}, a ≠ b → bou_100 (PrimeLocalAnalysis.exi_114 (E a) (E b)) (z (E a) (E b)) :=
    fun {a b} hab g hg => by
      rw [hz g _ _ (hE.exi_114 hab),
        show prime_power_lift_condition_reindex g (E a) = E a from funext fun ω => congrArg Prod.fst (congrFun hg ω),
        show prime_power_lift_condition_reindex g (E b) = E b from funext fun ω => congrArg Prod.snd (congrFun hg ω)]
  obtain ⟨g, hg⟩ := hE.exists_residue_stabilizer_sequence
  refine ((orbit_average_sq_dist_le hg (fx (a := 0) (b := 1) one_ne_zero.symm)).2).congr fun N => local_submodule_congr_eventually_eq fun i _ => ?_
  rw [hz (g i) _ _ (hE.exi_114 (by decide : (0 : ℕ) ≠ 1)), hg.keep i, hg.move i]

def local_differential_average (c : ℝ≥0) (y : (characteristic_locus → Γ) → W.M.F) (L L' : characteristic_locus → Γ) : W.M.F :=
  y L' ⊞₂ c • witt_lift_matrix_condition W fun ω => L ω + L' ω

theorem reindex_local_differential_average {y : (characteristic_locus → Γ) → W.M.F} (hy : Eqv y) (c : ℝ≥0) (g : residue_coordinate_space) (L L' : characteristic_locus → Γ)
    (h : siegel_uniformization_1 (exi_114 L L')) :
    g • local_differential_average c y L L' = local_differential_average c y (prime_power_lift_condition_reindex g L) (prime_power_lift_condition_reindex g L') := by
  rw [local_differential_average, local_differential_average, smul_box_add, hy g L' (uniform_pair_iff.1 h).2.1, smul_comm,
    smul_local_observable g (show Loc fun ω => L ω + L' ω from h.1.comp fun p => p.1 + p.2)]
  rfl

theorem sequence_locus_condition.tendsto_differential_average {E : ℕ → characteristic_locus → Γ} (hE : sequence_locus_condition E) {y : (characteristic_locus → Γ) → W.M.F} (hy : Eqv y)
    (c : ℝ≥0) :
    Tendsto (disjoint_average_norm_dist_bounds fun i => local_differential_average c y (E 0) (E (i + 1))) atTop (𝓝 (bounded_multiplier_of_cell_bounds W c y (E 0))) := by
  convert hE.tendsto_reindexed_averages (z := local_differential_average c y) fun g L L' h => reindex_local_differential_average hy c g L L' h using 2
  exact equivariant_transport_eq hy c (hE.exi_114 zero_ne_one)

end arithmetic_chart_valuation_condition

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} {n : ℕ}

theorem local_ray_zero : admissible_ray_of_local_bounds p 0 (0 : ZMod (p ^ (n + 1))) = 0 := by
  simp [admissible_ray_of_local_bounds]

theorem first_digit_one : admissible_ray_of_local_bounds p 0 (1 : ZMod (p ^ (n + 1))) = 1 := by
  have : Fact (1 < p ^ (n + 1)) := ⟨Nat.one_lt_pow (Nat.succ_ne_zero _) (Fact.out : p.Prime).one_lt⟩
  simp [admissible_ray_of_local_bounds, ZMod.val_one]

def weighted_residue_pair_filtration (D : CommonMeasureFamily W) (c : ℝ≥0) (β : ℕ → ℝ → ℝ≥0) (L L' : characteristic_locus → ZMod (p ^ n)) : W.M.F :=
  weighted_residue_element D β (prime_power_digit_equiv_1 p n ∘ L') ⊞₂ weighted_residue_element D (fun _ _ => c) fun ω => prime_power_digit_equiv_1 p n (L ω) + prime_power_digit_equiv_1 p n (L' ω)

variable [W.IsDense] (D : CommonMeasureFamily W) (c : ℝ≥0) {β : ℕ → ℝ → ℝ≥0} (hβ : ∀ i, measurable_bounded_on_fundamental_interval p (β i))

omit [W.IsDense] in
theorem siegel_uniformization_digits {L L' : characteristic_locus → ZMod (p ^ n)} (h : siegel_uniformization_1 (exi_114 L L')) :
    siegel_uniformization_1 (exi_114 (prime_power_digit_equiv_1 p n ∘ L) (prime_power_digit_equiv_1 p n ∘ L')) := by
  exact h.comp (uniform_fibers_of_equiv ((prime_power_digit_equiv_1 p n).prodCongr (prime_power_digit_equiv_1 p n)))

omit [W.IsDense] in
theorem weighted_digits_eq_residue_profile (β : ℕ → ℝ → ℝ≥0) (L : characteristic_locus → ZMod (p ^ n)) :
    weighted_residue_element D β (prime_power_digit_equiv_1 p n ∘ L) = residue_profile_mem D n β L := by
  show residue_profile_mem D n β ((prime_power_digit_equiv_1 p n).symm ∘ prime_power_digit_equiv_1 p n ∘ L) = _
  rw [← Function.comp_assoc, Equiv.symm_comp_self]
  rfl

omit [W.IsDense] in
theorem indicator_transform_range_average (β : ℕ → ℝ → ℝ≥0) (L L' : characteristic_locus → ZMod (p ^ n)) : weighted_residue_pair_filtration D c β L L' =
    prime_power_fiber_scaling_finset_sum (Finset.range n) (fun i => D.indicator_transform_at_six (β i) (admissible_ray_of_local_bounds p i ∘ L')) ⊞₂
      prime_power_fiber_scaling_finset_sum (Finset.range n) fun i =>
        D.indicator_transform_at_six (fun _ => c) fun ω => admissible_ray_of_local_bounds p i (L ω) + admissible_ray_of_local_bounds p i (L' ω) := by
  have e : ∀ (x : ZMod (p ^ n)) (i : Fin n), prime_power_digit_equiv_1 p n x i = admissible_ray_of_local_bounds p i x := fun x i => by
    simpa using (digit_equiv_symm_apply i.2 (prime_power_digit_equiv_1 p n x)).symm
  rw [weighted_residue_pair_filtration, weighted_residue_eq_character_sum D (E := prime_power_digit_equiv_1 p n ∘ L') (u := fun i => D.indicator_transform_at_six (β i) (admissible_ray_of_local_bounds p i ∘ L')) fun i =>
      congrArg _ (funext fun ω => e _ i),
    weighted_residue_eq_character_sum D (u := fun i => D.indicator_transform_at_six (fun _ => c) fun ω => admissible_ray_of_local_bounds p i (L ω) + admissible_ray_of_local_bounds p i (L' ω))
      fun i => congrArg _ (funext fun ω => by simp [e])]

include hβ

theorem residue_pair_filtration_reindex (g : residue_coordinate_space) (L L' : characteristic_locus → ZMod (p ^ n)) (h : siegel_uniformization_1 (exi_114 L L')) :
    g • weighted_residue_pair_filtration D c β L L' = weighted_residue_pair_filtration D c β (prime_power_lift_condition_reindex g L) (prime_power_lift_condition_reindex g L') := by
  have u := siegel_uniformization_digits h
  rw [weighted_residue_pair_filtration, weighted_residue_pair_filtration, smul_box_add]
  congr 1
  · exact (equivariant_filtration_assignment D hβ).eqv g _ (uniformization_right u)
  · exact (equivariant_filtration_assignment D fun _ => measurable_bounded_on_fundamental_interval.const c).eqv g _ (uniformization_right (uniformization_add_left u))

theorem residue_pair_profile_eq_inf {ϱ : ℝ≥0} (h0 : ϱ ≠ 0) (h_loc_1054 : ∀ i μ, β i μ ≤ ϱ) {L L' : characteristic_locus → ZMod (p ^ n)}
    (h : siegel_uniformization_1 (exi_114 L L')) : filtration_level_condition_bounded_filtration_map L (weighted_residue_pair_filtration D c β L L') = residue_profile_mem D n ((fun _ _ => c) ⊓ β) L := by
  rw [filtration_map_eq_of_mutual_observability (Z := L) (Z' := prime_power_digit_equiv_1 p n ∘ L) (fun _ _ e => (prime_power_digit_equiv_1 p n).injective e)
    (fun _ _ e => congrArg (prime_power_digit_equiv_1 p n) e), ← weighted_digits_eq_residue_profile]
  exact weighted_residue_filtration_bound D hβ (fun _ => measurable_bounded_on_fundamental_interval.const c) h0 h_loc_1054 (siegel_uniformization_digits h)

theorem square_corner_bounds_of_uniformization (hp : 3 ≤ p) {x : ReductionCompatible W (n + 1)} (hx : Eqv x)
    (mab_100 : ∀ L, siegel_uniformization_1 L → SquareCornerBounds (invariant_form_matrix W (n + 1) L) (x L) (residue_profile_mem D (n + 1) β L))
    {L L' : characteristic_locus → ZMod (p ^ (n + 1))} (h : siegel_uniformization_1 (exi_114 L L')) :
    SquareCornerBounds (observable_family_value W (n + 1) ![L, L']) (local_differential_average c x L L') (weighted_residue_pair_filtration D c β L L') := by
  have hL : siegel_uniformization_1 fun ω => L ω + L' ω := uniformization_right (uniformization_add_left h)
  have one : ∀ _ : ℕ, measurable_bounded_on_fundamental_interval p 1 := fun _ => measurable_bounded_on_fundamental_interval.const 1
  have upper_half_plane_twist : residue_profile_mem D (n + 1) (fun _ _ => c) (fun ω => L ω + L' ω) =
      c • witt_lift_matrix_condition W (fun ω => L ω + L' ω) := by
    rw [show (fun (_ : ℕ) (_ : ℝ) => c) = c • fun _ : ℕ => (1 : ℝ → ℝ≥0) by funext i μ; simp,
      (residue_profile_add_smul one one c hL).2.1, residue_profile_one hL]
  have double_block_equiv_1 : siegel_uniformization_1 fun ω α => ![L, L'] α ω := by
    convert siegel_uniformization_comp_equiv h (piFinTwoEquiv fun _ => _).symm using 1
    funext ω α; fin_cases α <;> rfl
  let g : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (n + 1))) := !![1, 1; 0, 1]
  have hg : IsUnit g := by simp [g, Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two_of]
  have analytic_at_of_local_condition : polynomial_expression_bound_map_of_monomials (g 0) ![L, L'] = fun ω => L ω + L' ω := by funext ω; simp [polynomial_expression_bound_map_of_monomials, g, Fin.sum_univ_two]
  have l1 : polynomial_expression_bound_map_of_monomials (g 1) ![L, L'] = L' := by funext ω; simp [polynomial_expression_bound_map_of_monomials, g, Fin.sum_univ_two]
  have ch := exists_chart_for_parameter_fiber (D := D) double_block_equiv_1 g hg ![fun _ _ => c, β]
    (Fin.forall_fin_two.2 ⟨fun _ => measurable_bounded_on_fundamental_interval.const c, hβ⟩)
    ![c • witt_lift_matrix_condition W fun ω => L ω + L' ω, x L']
    (Fin.forall_fin_two.2
      ⟨by simp only [Matrix.cons_val_zero, analytic_at_of_local_condition]; exact (box_cone_and_is_closed_of_bounded_parameters _).1.smul c _ (bounded_parameter_set_of_loc hL.1),
        by simp only [Matrix.cons_val_one, l1]; exact hx.exists_base_coordinates_of_galois_stable_line (uniformization_right h)⟩)
    (Fin.forall_fin_two.2 ⟨by simp only [Matrix.cons_val_zero, analytic_at_of_local_condition, upper_half_plane_twist]; simp [SquareCornerBounds, weighted_pairing],
      by simp only [Matrix.cons_val_one, l1]; exact mab_100 L' (uniformization_right h)⟩) hp
  rw [sum_eq_pair_add_sum_erase, sum_eq_pair_add_sum_erase] at ch
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at ch
  rw [local_differential_average, indicator_transform_range_average, binary_sum_comm (x L'), binary_sum_comm (prime_power_fiber_scaling_finset_sum _ fun i => D.indicator_transform_at_six (β i) _)]
  convert ch using 3 <;> funext i <;> congr 1 <;> funext ω <;>
    simp [linear_combination_digit, polynomial_expression_bound_map_of_monomials, g, Fin.sum_univ_two, first_digit_one, local_ray_zero]

omit [W.IsDense] in
theorem weighted_matrix_of_local_bounds {Ξ h_arg_3910 : W.M.F} (adj_100 : Mri_100.compatible_ring_filtrations Ξ h_arg_3910) {L L' : characteristic_locus → ZMod (p ^ n)}
    (h : siegel_uniformization_1 (exi_114 L L'))
    (the_104 : ∀ i < n, ∀ y, bou_100 (exi_114 (admissible_ray_of_local_bounds p i ∘ L) (admissible_ray_of_local_bounds p i ∘ L')) y → Mri_100.weighted_witt_matrix_condition Ξ h_arg_3910 y) :
    Mri_100.weighted_witt_matrix_condition Ξ h_arg_3910 (weighted_residue_pair_filtration D c β L L') := by
  have cone := (weighted_matrix_closed_cone W.mass adj_100).cone
  have hd : ∀ i < n, siegel_uniformization_1 (exi_114 (admissible_ray_of_local_bounds p i ∘ L) (admissible_ray_of_local_bounds p i ∘ L')) := fun i hi =>
    uniform_pair_iff.2 ⟨(siegel_uniformization_fst_of_prod_1 h).comp (admissible_ray_prime_power hi), (uniformization_right h).comp (admissible_ray_prime_power hi),
      (indep_of_joint_uniformization h).mono (fun _ _ e => by simp [e]) fun _ _ e => by simp [e]⟩
  rw [indicator_transform_range_average D c β L L']
  refine cone.box _ (BoxCone.prime_power_fiber_scaling_finset_sum cone fun i hi => ?_) _ (BoxCone.prime_power_fiber_scaling_finset_sum cone fun i hi => ?_) <;>
    rw [Finset.mem_range] at hi
  · exact the_104 i hi _ (bou_100.mono (Eqv.exists_base_coordinates_of_galois_stable_line (D.eqv _ (hβ i))
      (uniformization_right (hd i hi)))
      fun _ _ e => congrArg Prod.snd e)
  · exact the_104 i hi _ (bou_100.mono (Eqv.exists_base_coordinates_of_galois_stable_line (D.eqv _ (measurable_bounded_on_fundamental_interval.const c))
      (uniformization_right (uniformization_add_left (hd i hi))))
      fun _ _ e => congrArg (fun z : ZMod p × ZMod p => z.1 + z.2) e)

omit hβ in
include D in
theorem observable_pairing_eq {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → characteristic_locus → ZMod (p ^ n)}
    (hE : siegel_uniformization_1 fun ω α => E α ω)
    (a : σ) {x y : W.M.F} (hx : bou_100 (E a) x) (hy : bou_100 (E a) y) :
    weighted_pairing (observable_family_value W n E) x y = weighted_pairing (invariant_form_matrix W n (E a)) x y := by
  have hF : siegel_uniformization_1 fun ω (k : σ × Fin n) => (admissible_ray_of_local_bounds p k.2 ∘ E k.1) ω :=
    hE.comp (uniform_fibers_of_equiv ((Equiv.arrowCongr (Equiv.refl σ)
      (Equiv.ofBijective _ (residue_digits_bijective n))).trans (Equiv.curry _ _ _).symm))
  obtain ⟨𝒦, flat, mem, preserved_under_nonneg_shift, -⟩ := D.flat hF
  have eventually_norm_sub_fderiv_le_second_variable := (joint_iff_marginals_and_independence.1 hE).1
  have hermitian_pairing_eq_twice_norm_sq : ∀ α, invariant_form_matrix W n (E α) ∈ 𝒦 := fun α => (box_cone_of_additive_pairing flat).prime_power_fiber_scaling_finset_sum fun i hi => by
    have hi := Finset.mem_range.1 hi
    rw [← residue_profile_one (D := D) ((eventually_norm_sub_fderiv_le_second_variable α).comp (residue_map_of_le hi.le))]
    exact (box_cone_of_additive_pairing flat).prime_power_fiber_scaling_finset_sum fun k hk => by
      have hk := Finset.mem_range.1 hk
      rw [show admissible_ray_of_local_bounds p k ∘ dist_le_of_rare_residue_error p i ∘ E α = admissible_ray_of_local_bounds p k ∘ E α from funext fun ω => ray_truncate_of_lt hk hi.le _]
      exact mem _ (α, ⟨k, hk.trans hi⟩) (measurable_bounded_on_fundamental_interval.const 1)
  have fix : ∀ α, bou_100 (E α) (invariant_form_matrix W n (E α)) := fun α => (invariant_form_equiv n).exists_base_coordinates_of_galois_stable_line (eventually_norm_sub_fderiv_le_second_variable α)
  rw [observable_family_value, ← Finset.insert_erase (Finset.mem_univ a),
    uniformized_polar_family_bound flat (Finset.notMem_erase a _) fun α _ => hermitian_pairing_eq_twice_norm_sq α]
  refine weighted_pairing_independent_sum (indep_coordinate_complement hE a).symm (preserved_under_nonneg_shift _ ((box_cone_of_additive_pairing flat).prime_power_fiber_scaling_finset_sum fun α _ => hermitian_pairing_eq_twice_norm_sq α)).1
    ((box_cone_and_is_closed_of_bounded_parameters _).1.prime_power_fiber_scaling_finset_sum fun β hβ =>
      (fix β).mono fun _ _ e => congrFun e ⟨β, Finset.ne_of_mem_erase hβ⟩) (fix a) hx hy

theorem compare_local_measure_profiles (hp : 3 ≤ p) {ϱ : ℝ≥0} (h0 : ϱ ≠ 0) (h_loc_1054 : ∀ i μ, β i μ ≤ ϱ) {x : ReductionCompatible W (n + 1)}
    (hx : Eqv x)
    (mab_100 : ∀ L, siegel_uniformization_1 L → SquareCornerBounds (invariant_form_matrix W (n + 1) L) (x L) (residue_profile_mem D (n + 1) β L))
    {E : ℕ → characteristic_locus → ZMod (p ^ (n + 1))} (hE : sequence_locus_condition E) :
    isi_100 (bounded_multiplier_of_cell_bounds W c x (E 0)) ^ 2 +
      weighted_pairing (invariant_form_matrix W (n + 1) (E 0)) (bounded_multiplier_of_cell_bounds W c x (E 0))
          (residue_profile_mem D (n + 1) ((fun _ _ => c) ⊓ β) (E 0)) ^ 2 ≤
        isi_100 (residue_profile_mem D (n + 1) ((fun _ _ => c) ⊓ β) (E 0)) ^ 2 := by
  have u0 : siegel_uniformization_1 (E 0) := siegel_uniformization_fst_of_prod_1 (hE.exi_114 zero_ne_one)
  have hy' := hE.tendsto_reindexed_averages (z := weighted_residue_pair_filtration D c β) fun g L L' h => residue_pair_filtration_reindex D c hβ g L L' h
  rw [residue_pair_profile_eq_inf D c hβ h0 h_loc_1054 (hE.exi_114 zero_ne_one)] at hy'
  refine exists_uniform_filtration_bound (hE.tendsto_differential_average hx c) hy' fun N => ?_
  have hU := hE (Fin (N + 2)) Fin.valEmbedding
  obtain ⟨Z, -, ind⟩ := exists_independent_subset_rank_bound Unit hU.1
  obtain ⟨B, hB, -⟩ := hU.periodic_relation_of_coefficients ind.symm
  obtain ⟨h_arg_3910, adj_100, -, -, -, the_104⟩ :=
    observable_family_satisfies_evaluation (W := W) (n := n + 1) (E := fun α : Fin (N + 2) => E α) hU hB
  refine ⟨_, h_arg_3910, adj_100, fun i hi => ⟨?_, ?_⟩, ?_⟩
  · exact weighted_matrix_of_local_bounds D c hβ adj_100 (hE.exi_114 (by omega : 0 ≠ i + 1)) fun j hj y hy => the_104 j hj y
      (hy.mono fun _ _ e => Prod.ext (congrFun e ⟨0, by omega⟩) (congrFun e ⟨i + 1, by omega⟩))
  · have hp2 := hE.exi_114 (by omega : 0 ≠ i + 1)
    have galois_valuation_estimate := square_corner_bounds_of_uniformization D c hβ hp hx mab_100 hp2
    let emb : Fin 2 ↪ Fin (N + 2) := ⟨![⟨0, by omega⟩, ⟨i + 1, by omega⟩], by
      intro a b h; fin_cases a <;> fin_cases b <;> simp_all [Fin.ext_iff]⟩
    have fx : ∀ {z : _ → _ → W.M.F},
        (∀ g : residue_coordinate_space, g • z (E 0) (E (i + 1)) = z (prime_power_lift_condition_reindex g (E 0)) (prime_power_lift_condition_reindex g (E (i + 1)))) →
          bou_100 (fun ω β => E (emb β) ω) (z (E 0) (E (i + 1))) := fun hz g hg => by
      rw [hz g, show prime_power_lift_condition_reindex g (E 0) = E 0 from funext fun ω => congrFun (congrFun hg ω) 0,
        show prime_power_lift_condition_reindex g (E (i + 1)) = E (i + 1) from funext fun ω => congrFun (congrFun hg ω) 1]
    refine (observable_square_corner_bounds (E := fun α : Fin (N + 2) => E α) hU emb (fx fun g => reindex_local_differential_average hx c g _ _ hp2)
      (fx fun g => residue_pair_filtration_reindex D c hβ g _ _ hp2)).2 ?_
    convert galois_valuation_estimate using 2
    funext β
    fin_cases β <;> rfl
  · exact (observable_pairing_eq D hU ⟨0, by omega⟩ ((equiv_bounded_multiplier hx c).exists_base_coordinates_of_galois_stable_line u0)
      ((residue_profile_equivariant fun i => (measurable_bounded_on_fundamental_interval.const c).min (hβ i).1).eqv.exists_base_coordinates_of_galois_stable_line u0)).ge

end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.FiniteAverages
