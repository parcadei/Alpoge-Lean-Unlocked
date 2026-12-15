module

public import P.PairedIntegralsEqDiagonal_M43883
public import P.MapPreservesBilinearForm_M69934
public import P.FinsetSumCharacterCongr_M94857

namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
export _root_.Ari_102.PrimeLocalAnalysis (smul_eq_move_of_eventual_residue_model)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.PrimeMeasureBounds_6
open _root_.Ari_102 _root_.Ari_102.PrimeLocalAnalysis

open MetricCone

section Graph

variable {K : Type} [Field K] {M N : Fin_101.{0} K}

def weighted_matrix_value {ρ κ : Type} [Fintype ρ] (v : Matrix ρ κ K) (y : κ → M.F) (a : κ → ℝ) : ℝ :=
  Fin_101.eta_100 (M := M) (⨆ i, int_102.Sub.homogeneous_gradient_estimate (fun r => v r i) ((y i).step (a i)))

theorem matrix_relation_of_linear_tests (R : Set (M.F × N.F)) (h0 : (0, 0) ∈ R)
    (h : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ K) (z : κ → M.F × N.F)
      (a : κ → ℝ), (∀ i, z i ∈ R) → weighted_matrix_value v (fun i => (z i).1) a = weighted_matrix_value v (fun i => (z i).2) a) :
    ∃ (M₀ : Fin_101.{0} K) (φ : M₀.toint_102.Hom M.toint_102) (ψ : M₀.toint_102.Hom N.toint_102)
      (hφ : ∀ S : M₀.Sub Unit, Fin_101.eta_100 (M := M) (φ.app Unit S) = Fin_101.eta_100 S)
      (hψ : ∀ S : M₀.Sub Unit, Fin_101.eta_100 (M := N) (ψ.app Unit S) = Fin_101.eta_100 S),
      ∀ z ∈ R, ∃ x, Fin_101.map_mem_cone_of_maps_generators φ hφ x = z.1 ∧ Fin_101.map_mem_cone_of_maps_generators ψ hψ x = z.2 := by
  classical
  let T := {t : (M.F × N.F) × ℝ // t.1 ∈ R}
  let exists_finite_bihomogeneous_relations : Set (M.Sub Unit) := Set.range fun t : T => t.1.1.1.step t.1.2
  let φ := M.generated_measure_inclusion exists_finite_bihomogeneous_relations
  have hφ : ∀ (ι : Type) [Fintype ι] (A : (M.gen exists_finite_bihomogeneous_relations).Sub ι), Fin_101.eta_100 (φ.app ι A) = Fin_101.eta_100 A :=
    fun _ _ => Fin_101.generated_subobject_ratio_multiplier M exists_finite_bihomogeneous_relations
  choose S hS using fun t : T => (Fin_101.mem_inclusion_range_iff M exists_finite_bihomogeneous_relations).2
    (Fin_101.generated_sublattice_mem_divisor_data M exists_finite_bihomogeneous_relations (.gen ⟨t, rfl⟩))
  let U : Option T → (M.gen exists_finite_bihomogeneous_relations).Sub Unit := fun o => o.elim ⊤ S
  let V : Option T → N.Sub Unit := fun o => o.elim ⊤ fun t => t.1.1.2.step t.1.2
  have hgen : ∀ (ι : Type) [Fintype ι], (M.gen exists_finite_bihomogeneous_relations).SubspaceDivisorData (Set.range U) ι = Set.univ := fun ι _ =>
    Fin_101.generated_subspace_eq_univ fun _ ⟨t, ht⟩ => ⟨S t, ⟨some t, rfl⟩, (hS t).trans ht⟩
  let pair : Option T → M.F × N.F := fun o => o.elim (0, 0) fun t => t.1.1
  let level : Option T → ℝ := fun o => o.elim 0 fun t => t.1.2
  have h_loc_7251 : ∀ o, pair o ∈ R := by rintro (_ | t); exacts [h0, t.2]
  have hU : ∀ o, φ.app Unit (U o) = (pair o).1.step (level o) := by
    rintro (_ | t)
    exacts [by simpa [U, pair, level, Mri_100.zero_step] using φ.app_top, hS t]
  have hV : ∀ o, V o = (pair o).2.step (level o) := by
    rintro (_ | t) <;> simp [V, pair, level, Mri_100.zero_step]
  have hlo_136 : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (a : ι → Option T) (t : Matrix κ ι K),
      Fin_101.eta_100 (⨆ i, int_102.Sub.homogeneous_gradient_estimate (fun k => t k i) (U (a i))) =
        Fin_101.eta_100 (⨆ i, int_102.Sub.homogeneous_gradient_estimate (fun k => t k i) (V (a i))) := by
    intro ι κ _ _ a t
    rw [← hφ κ (⨆ i, int_102.Sub.homogeneous_gradient_estimate (fun k => t k i) (U (a i))), Fin_101.map_finite_sup]
    simp only [int_102.Hom.map_gradient, hU, hV]
    exact h t (fun i => pair (a i)) (fun i => level (a i)) fun i => h_loc_7251 (a i)
  obtain ⟨ψ, h_loc_11794, hψ⟩ := Fin_101.exists_group_hom_of_mul_on_points (M.gen exists_finite_bihomogeneous_relations) N U V rfl rfl hgen hlo_136
  refine ⟨M.gen exists_finite_bihomogeneous_relations, φ, ψ, hφ Unit, hψ Unit, fun z hz => ?_⟩
  obtain ⟨x, hx⟩ := Fin_101.exists_preimage_of_step_mem_range φ (hφ Unit) (y := z.1) fun a => ⟨S ⟨(z, a), hz⟩, hS _⟩
  exact ⟨x, hx, Mri_100.ext (funext fun a => (congrArg (ψ.app Unit) (Fin_101.subspace_multiplier_bound φ (hφ Unit)
    ((congrArg (Mri_100.step · a) hx).trans (hS ⟨(z, a), hz⟩).symm))).trans (h_loc_11794 (some ⟨(z, a), hz⟩)))⟩

end Graph

theorem cone_map_pair {p : ℕ} [Fact p.Prime] {M₀ M N : Fin_101.{0} (padic_matrix_set_transform p)} (φ : M₀.toint_102.Hom M.toint_102)
    (ψ : M₀.toint_102.Hom N.toint_102) (hφ) (hψ) :
    ClosedPairedBoxCone (Set.range fun x => (Fin_101.map_mem_cone_of_maps_generators φ hφ x, Fin_101.map_mem_cone_of_maps_generators ψ hψ x)) := by
  refine
    { zero := ⟨0, Prod.ext (Fin_101.cone_map_zero φ hφ) (Fin_101.cone_map_zero ψ hψ)⟩
      smul := ?_, box := ?_, closed := ?_, fib := ?_ }
  · rintro c _ _ ⟨x, ⟨⟩⟩
    exact ⟨c • x, Prod.ext (Fin_101.map_cone_smul φ hφ c x) (Fin_101.map_cone_smul ψ hψ c x)⟩
  · rintro _ _ _ _ ⟨x, ⟨⟩⟩ ⟨y, ⟨⟩⟩
    exact ⟨MetricCone.box x y, Prod.ext (Fin_101.map_binary_sum φ hφ x y) (Fin_101.map_binary_sum ψ hψ x y)⟩
  · exact (Isometry.of_dist_eq fun x y => by
      rw [Prod.dist_eq, (Fin_101.isometry_cone_map φ hφ).dist_eq, (Fin_101.isometry_cone_map ψ hψ).dist_eq,
        max_self]).isClosedEmbedding.isClosed_range
  · classical
    intro nodes z z' s hz
    choose x hx using hz
    let y : OnePoint (ZMod p) → M₀.F := fun v => if h : v ∈ nodes then x v h else 0
    refine ⟨real_place_factor p nodes y s, Prod.ext ?_ ?_⟩ <;> dsimp only <;> rw [real_place_factor, real_place_factor, ← measure_hom_of_singleton_bounds] <;>
      refine finite_point_modification_congr p _ _ _ _ fun v wed_100 => ?_ <;>
      obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 wed_100 <;>
      rw [Function.leftInverse_invFun (exists_intermediate_field_with_indep_generators p).injective u] <;>
      simp [y, hu, Prod.mk.inj (hx u hu)]

section Power

variable {K : Type} [Field K] {W : NormalizedMeasureAction K}

private theorem normalized_section_sum {J : Type} [DecidableEq J] (s : Finset J) {x : J → configuration_space prime_measure_index}
    (hx : ∀ i ∈ s, x i = configuration_space.exists_bounded_local_ideal_expansion) : configuration_space.pol_100 s x = configuration_space.exists_bounded_local_ideal_expansion := by
  induction s using Finset.induction_on with
  | empty => exact configuration_space.filtration_sum_empty x
  | insert j s hj ih => rw [configuration_space.configuration_sum_insert, hx j (Finset.mem_insert_self j s),
      ih fun i hi => hx i (Finset.mem_insert_of_mem hi), configuration_space.add_zero_and_zero_add]

private theorem finset_sum_eq_list_fold {J : Type} [DecidableEq J] (x : J → configuration_space prime_measure_index) (l : List J)
    (hl : l.Nodup) : configuration_space.pol_100 l.toFinset x = l.foldr (fun j y => (x j).add y) configuration_space.exists_bounded_local_ideal_expansion := by
  induction l with
  | nil => exact configuration_space.filtration_sum_empty x
  | cons j l ih => rw [List.toFinset_cons, configuration_space.configuration_sum_insert, ih hl.of_cons, List.foldr_cons]

private theorem disjoint_action_fold_apply {J : Type} [DecidableEq J] (x : J → configuration_space prime_measure_index) (A : J → Finset prime_measure_index)
    (hx : ∀ j, (x j).FiniteLeftContinuousFiltration (A j)) (hA : Pairwise fun i j => Disjoint (A i) (A j)) (l : List J)
    (hl : l.Nodup) : W.F (l.foldr (fun j y => (x j).add y) configuration_space.exists_bounded_local_ideal_expansion) =
      (l.map fun j => W.F (x j)).foldr MetricCone.box 0 := by
  induction l with
  | nil => exact W.map_eq_zero_of_condition
  | cons j l ih =>
    have hj : j ∉ l := (List.nodup_cons.1 hl).1
    have h_mem_588 : (l.foldr (fun j y => (x j).add y) configuration_space.exists_bounded_local_ideal_expansion).FiniteLeftContinuousFiltration (l.toFinset.biUnion A) := by
      rw [← finset_sum_eq_list_fold x l hl.of_cons]
      exact configuration_space.finite_filtration_sum_of_disjoint _ x A (fun i _ => hx i) fun i _ k _ ne => hA ne
    have hdisj : Disjoint (A j) (l.toFinset.biUnion A) := Finset.disjoint_biUnion_right _ _ _
      |>.2 fun i hi => hA fun e => hj (e ▸ List.mem_toFinset.1 hi)
    rw [List.foldr_cons, W.add _ _ _ _ (hx j) h_mem_588 hdisj, ih hl.of_cons, List.map_cons,
      List.foldr_cons]

theorem map_filtration_sum {J : Type} (s : Finset J) (x : J → configuration_space prime_measure_index) (A : J → Finset prime_measure_index)
    (h : ∀ j, (x j).FiniteLeftContinuousFiltration (A j)) (hd : Pairwise fun i j => Disjoint (A i) (A j)) :
    W.F (configuration_space.pol_100 s x) = prime_power_fiber_scaling_finset_sum s fun j => W.F (x j) := by
  classical
  conv_lhs => rw [← Finset.toList_toFinset s]
  rw [finset_sum_eq_list_fold x _ s.nodup_toList, disjoint_action_fold_apply x A h hd _ s.nodup_toList]
  rfl

theorem sum_eq_single_of_eq_neutral {J : Type} [Fintype J] [DecidableEq J] (j : J) {x : J → configuration_space prime_measure_index}
    (h : ∀ i ≠ j, x i = configuration_space.exists_bounded_local_ideal_expansion) : configuration_space.pol_100 Finset.univ x = x j := by
  rw [← Finset.insert_erase (Finset.mem_univ j), configuration_space.configuration_sum_insert,
    normalized_section_sum _ fun i hi => h i (Finset.ne_of_mem_erase hi), configuration_space.add_zero_and_zero_add]

theorem map_normalized_weighted_sum {m : ℕ} (c : DisjointPrimeBlocks m) (j : Fin m) {x : configuration_space prime_measure_index} (hx : x.FiniteLeftContinuousFiltration (c.I j)) :
    W.F (c.pow (Function.update (fun _ => .exists_bounded_local_ideal_expansion) j x)) =
      (NNReal.sqrt (c.q j))⁻¹ • prime_power_fiber_scaling_finset_sum Finset.univ fun k => c.g j k • W.F x := by
  have ten_101 : c.pow (Function.update (fun _ => configuration_space.exists_bounded_local_ideal_expansion) j x) =
      (configuration_space.pol_100 Finset.univ fun k => x.move (c.g j k).1).eval_weighted_homogeneous_scale (1 / √(c.q j : ℝ)) := by
    rw [DisjointPrimeBlocks.pow, configuration_space.of_fn_list_eq_univ_sum, sum_eq_single_of_eq_neutral j fun i hi => ?_]
    · rw [Function.update_self, configuration_space.of_fn_list_eq_univ_sum]
    · rw [Function.update_of_ne hi, configuration_space.of_fn_list_eq_univ_sum]
      simp only [configuration_space.move_base_configuration]
      rw [normalized_section_sum _ fun _ _ => rfl, configuration_space.eval_weighted_scale_eq_self
        (one_div_pos.2 (Real.sqrt_pos.2 (Nat.cast_pos.2 (c.pos i))))]
  have h_exists_144 : ∀ k, (x.move (c.g j k).1).FiniteLeftContinuousFiltration (c.I' j k) := fun k =>
    hx.move (c.mat_109 j k) (c.move_exceptional_integer j k)
  have hd : Pairwise fun k k' => Disjoint (c.I' j k) (c.I' j k') := fun k k' ne =>
    c.linear_independence (i := ⟨j, k⟩) (j := ⟨j, k'⟩) fun e => ne (by simpa using e)
  have hcoe : ((NNReal.sqrt (c.q j))⁻¹ : NNReal) = (1 / √(c.q j : ℝ) : ℝ) := by simp
  rw [ten_101, ← hcoe,
    W.scale _ _ (by simpa using (c.pos j).ne')
      ⟨_, configuration_space.finite_filtration_sum_of_disjoint _ _ _ (fun k _ => h_exists_144 k) fun k _ k' _ ne => hd ne⟩,
    map_filtration_sum _ _ (c.I' j) h_exists_144 hd]
  congr 2
  funext k
  exact (smul_eq_move_of_eventual_residue_model (c.g j k) ⟨_, hx⟩).symm

private noncomputable def prime_index_block_family {σ : Type} [Fintype σ] {I : σ → Finset prime_measure_index}
    (hI : Pairwise fun α β => Disjoint (I α) (I β)) {q : σ → ℕ} (hq : ∀ α, 0 < q α)
    {g : ∀ α, Fin (q α) → residue_coordinate_space}
    {I' : ∀ α, Fin (q α) → Finset prime_measure_index}
    (hg : ∀ α k, (exists_integral_tuple_of_valuation_bound (I α)).move (g α k).1 = exists_integral_tuple_of_valuation_bound (I' α k) ∧
      (exists_common_exceptional_integer (I α)).move (g α k).1 = exists_common_exceptional_integer (I' α k))
    (hI' : Pairwise fun a b : Σ α, Fin (q α) => Disjoint (I' a.1 a.2) (I' b.1 b.2)) :
    DisjointPrimeBlocks (Fintype.card σ) where
  I j := I ((Fintype.equivFin σ).symm j)
  disjoint_span_image_1 j j' ne := hI ((Fintype.equivFin σ).symm.injective.ne ne)
  q j := q ((Fintype.equivFin σ).symm j)
  pos j := hq _
  g j k := g _ k
  I' j k := I' _ k
  mat_109 j k := (hg _ k).1
  move_exceptional_integer j k := (hg _ k).2
  linear_independence := by
    rintro ⟨a, k⟩ ⟨b, l⟩ ne
    refine hI' (i := ⟨_, k⟩) (j := ⟨_, l⟩) fun e => ne ?_
    obtain ⟨e₁, e₂⟩ := Sigma.mk.inj_iff.1 e
    obtain rfl := (Fintype.equivFin σ).symm.injective e₁
    rw [eq_of_heq e₂]

theorem prime_index_refinement {σ : Type} [Fintype σ] {I : σ → Finset prime_measure_index}
    (disjoint_span_image_1 : Pairwise fun α β => Disjoint (I α) (I β))
    {q : σ → ℕ} (pos : ∀ α, 0 < q α) {g : ∀ α, Fin (q α) → residue_coordinate_space} {I' : ∀ α, Fin (q α) → Finset prime_measure_index}
    (mat_109 : ∀ α k, (exists_integral_tuple_of_valuation_bound (I α)).move (g α k).1 = exists_integral_tuple_of_valuation_bound (I' α k) ∧
      (exists_common_exceptional_integer (I α)).move (g α k).1 = exists_common_exceptional_integer (I' α k))
    (linear_independence : Pairwise fun a b : Σ α, Fin (q α) => Disjoint (I' a.1 a.2) (I' b.1 b.2))
    {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ K) (z : κ → W.M.F × W.M.F) (a : κ → ℝ)
    (hz : ∀ i, z i = (0, 0) ∨ ∃ α x, configuration_space.FiniteLeftContinuousFiltration x (I α) ∧
      z i = (W.F x, (NNReal.sqrt (q α))⁻¹ • prime_power_fiber_scaling_finset_sum Finset.univ fun k => g α k • W.F x)) :
    weighted_matrix_value v (fun i => (z i).1) a = weighted_matrix_value v (fun i => (z i).2) a := by
  classical
  set c := prime_index_block_family disjoint_span_image_1 pos mat_109 linear_independence
  have h_exists_140 : ∀ i, ∃ x : Fin (Fintype.card σ) → configuration_space prime_measure_index, (∀ j, (x j).FiniteLeftContinuousFiltration (c.I j)) ∧
      z i = (W.F (configuration_space.combine_configurations (List.ofFn x)), W.F (c.pow x)) := by
    intro i
    rcases hz i with house_zero_2 | ⟨α, x, hx, hzi⟩
    · refine ⟨fun _ => configuration_space.exists_bounded_local_ideal_expansion, fun _ => configuration_space.empty_configuration_filtration, ?_⟩
      rw [house_zero_2, c.configuration_map_basepoint.1, c.configuration_map_basepoint.2, W.map_eq_zero_of_condition]
    · obtain ⟨j, rfl⟩ := (Fintype.equivFin σ).symm.surjective α
      refine ⟨Function.update (fun _ => configuration_space.exists_bounded_local_ideal_expansion) j x, fun j' => ?_, ?_⟩
      · by_cases h : j' = j <;> simp [h, configuration_space.empty_configuration_filtration]
        exact hx
      · rw [hzi, configuration_space.of_fn_list_eq_univ_sum, sum_eq_single_of_eq_neutral j fun i hi => Function.update_of_ne hi _ _,
          Function.update_self, map_normalized_weighted_sum c j hx]
        rfl
  choose x hx hzx using h_exists_140
  simp only [hzx]
  exact (W.power c v x a hx).symm

end Power

end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.PrimeMeasureBounds_6
