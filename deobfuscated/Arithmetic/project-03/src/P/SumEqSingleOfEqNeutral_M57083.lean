module

public import P.PairedIntegralsEqDiagonal_M19709
public import P.MapPreservesBilinearForm_M69934
public import P.FinsetSumCharacterCongr_M94857

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.PrimeMeasureBounds_6
open MetricCone

section Graph
variable {K : Type} [Field K] {M N : Fin_101.{0} K}
def weighted_matrix_value {ρ κ : Type} [Fintype ρ] (v : Matrix ρ κ K) (y : κ → M.F) (a : κ → ℝ) : ℝ :=
  Fin_101.eta_100 (M := M) (⨆ i, int_102.Sub.homogeneous_gradient_estimate (fun r => v r i) ((y i).step (a i)))

theorem matrix_relation_of_linear_tests (R : Set (M.F × N.F)) (h0 : (0, 0) ∈ R)
    (h : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ K) (z : κ → M.F × N.F) (a : κ → ℝ), (∀ i, z i ∈ R) →
      weighted_matrix_value v (fun i => (z i).1) a = weighted_matrix_value v (fun i => (z i).2) a) :
    ∃ (M₀ : Fin_101.{0} K) (φ : M₀.toint_102.Hom M.toint_102) (ψ : M₀.toint_102.Hom N.toint_102)
      (hφ : ∀ S : M₀.Sub Unit, Fin_101.eta_100 (M := M) (φ.app Unit S) = Fin_101.eta_100 S)
      (hψ : ∀ S : M₀.Sub Unit, Fin_101.eta_100 (M := N) (ψ.app Unit S) = Fin_101.eta_100 S),
      ∀ z ∈ R, ∃ x, Fin_101.map_mem_cone_of_maps_generators φ hφ x = z.1 ∧ Fin_101.map_mem_cone_of_maps_generators ψ hψ x = z.2 := by
  let tag : Option (R × ℝ) → R × ℝ := fun j => j.getD (⟨_, h0⟩, 0)
  let 𝒰 : Set (M.Sub Unit) := Set.range fun j : R × ℝ => j.1.1.1.step j.2
  have mem : ∀ j : R × ℝ, j.1.1.1.step j.2 ∈ Set.range ((M.generated_measure_inclusion 𝒰).app Unit) := fun j =>
    (M.mem_inclusion_range_iff 𝒰).2 (M.generated_sublattice_mem_divisor_data 𝒰 (.gen ⟨j, rfl⟩))
  have inj := Fin_101.subspace_multiplier_bound (ι := Unit) _ (M.generated_subobject_ratio_multiplier 𝒰)
  choose U hU using id mem
  obtain ⟨ψ, h_loc_11794, hψ⟩ := Fin_101.exists_group_hom_of_mul_on_points (M.gen 𝒰) N (U ∘ tag) (fun j => (tag j).1.1.2.step (tag j).2)
    (inj ((hU _).trans (Mri_100.const_step_eq_top le_rfl))) (Mri_100.const_step_eq_top le_rfl)
    (fun ι _ => Fin_101.generated_subspace_eq_univ (by rintro _ ⟨j, rfl⟩; exact ⟨_, ⟨some j, rfl⟩, hU j⟩)) fun a t => by
      rw [← M.generated_subobject_ratio_multiplier 𝒰, Fin_101.map_finite_sup]
      simp only [int_102.Hom.map_gradient, Function.comp_apply, hU]
      exact h t (fun i => (tag (a i)).1.1) (fun i => (tag (a i)).2) fun i => (tag (a i)).1.2
  refine ⟨_, M.generated_measure_inclusion 𝒰, ψ, M.generated_subobject_ratio_multiplier 𝒰, hψ Unit, fun z hz => ?_⟩
  obtain ⟨x, hx⟩ := Fin_101.exists_preimage_of_step_mem_range _ (M.generated_subobject_ratio_multiplier 𝒰) (y := z.1) fun a => mem (⟨z, hz⟩, a)
  refine ⟨x, hx, Mri_100.ext (funext fun a => ?_)⟩
  have : x.step a = U (⟨z, hz⟩, a) := inj ((congrArg (·.step a) hx).trans (hU (⟨z, hz⟩, a)).symm)
  rw [Fin_101.map_filtration_step_2, this]
  exact h_loc_11794 (some (⟨z, hz⟩, a))
end Graph

theorem cone_map_pair {p : ℕ} [Fact p.Prime] {M₀ M N : Fin_101.{0} (padic_matrix_set_transform p)} (φ : M₀.toint_102.Hom M.toint_102)
    (ψ : M₀.toint_102.Hom N.toint_102) (hφ) (hψ) : ClosedPairedBoxCone (Set.range fun x => (Fin_101.map_mem_cone_of_maps_generators φ hφ x, Fin_101.map_mem_cone_of_maps_generators ψ hψ x)) where
  zero := ⟨0, Prod.ext (cone_map_zero φ hφ) (cone_map_zero ψ hψ)⟩
  smul c _ _ := by
    rintro ⟨x, ⟨⟩⟩
    exact ⟨c • x, Prod.ext (map_cone_smul φ hφ c x) (map_cone_smul ψ hψ c x)⟩
  box _ _ _ _ := by
    rintro ⟨x, ⟨⟩⟩ ⟨y, ⟨⟩⟩
    exact ⟨x ⊞₂ y, Prod.ext (map_binary_sum φ hφ x y) (map_binary_sum ψ hψ x y)⟩
  closed := (Isometry.of_dist_eq fun x y => by
    rw [Prod.dist_eq, (induced_map_isometry φ hφ).dist_eq, (induced_map_isometry ψ hψ).dist_eq, max_self]).isClosedEmbedding.2
  fib C z z' s h := by
    choose! x hx using h
    have node : ∀ v ∈ C.map (exists_intermediate_field_with_indep_generators p), Function.invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) v ∈ C := fun v wed_100 => by
      obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 wed_100
      rwa [Function.leftInverse_invFun (exists_intermediate_field_with_indep_generators p).injective]
    refine ⟨real_place_factor p C x s, Prod.ext ?_ ?_⟩
    · exact (measure_hom_of_singleton_bounds p _ _ _ φ hφ).symm.trans (finite_point_modification_congr p _ _ _ _ fun v wed_100 => congrArg Prod.fst (hx _ (node v wed_100)))
    · exact (measure_hom_of_singleton_bounds p _ _ _ ψ hψ).symm.trans (finite_point_modification_congr p _ _ _ _ fun v wed_100 => congrArg Prod.snd (hx _ (node v wed_100)))

section Power
variable {K : Type} [Field K] {W : NormalizedMeasureAction K}
theorem map_filtration_sum {J : Type} (s : Finset J) (x : J → configuration_space prime_measure_index) (A : J → Finset prime_measure_index) (h : ∀ j, (x j).FiniteLeftContinuousFiltration (A j))
    (hd : Pairwise fun i j => Disjoint (A i) (A j)) : W.F (configuration_space.pol_100 s x) = prime_power_fiber_scaling_finset_sum s fun j => W.F (x j) := by
  classical
  have list : ∀ l : List J, l.Nodup →
      W.F (configuration_space.pol_100 l.toFinset x) = (l.map fun j => W.F (x j)).foldr (· ⊞₂ ·) 0 := fun l hl => by
    induction l with
    | nil => rw [List.toFinset_nil, configuration_space.filtration_sum_empty, W.map_eq_zero_of_condition]; rfl
    | cons j l ih =>
      obtain ⟨hj, hl⟩ := List.nodup_cons.1 hl
      rw [List.toFinset_cons, configuration_space.configuration_sum_insert, List.map_cons, List.foldr_cons, ← ih hl]
      refine W.add _ _ _ _ (h j) (configuration_space.finite_filtration_sum_of_disjoint _ x A (fun i _ => h i) fun _ _ _ _ ne => hd ne) ?_
      exact (Finset.disjoint_biUnion_right ..).2 fun i hi => hd fun e => hj (e ▸ List.mem_toFinset.1 hi)
  simpa only [Finset.toList_toFinset, prime_power_fiber_scaling_finset_sum] using list _ s.nodup_toList

theorem sum_eq_single_of_eq_neutral {J : Type} [Fintype J] [DecidableEq J] (j : J) {x : J → configuration_space prime_measure_index}
    (h : ∀ i ≠ j, x i = configuration_space.exists_bounded_local_ideal_expansion) : configuration_space.pol_100 Finset.univ x = x j := by
  have zero : ∀ s : Finset J, j ∉ s → configuration_space.pol_100 s x = configuration_space.exists_bounded_local_ideal_expansion := fun s hs => by
    induction s using Finset.induction_on with
    | empty => exact configuration_space.filtration_sum_empty x
    | insert i s _ ih =>
      rw [configuration_space.configuration_sum_insert, ih fun h' => hs (Finset.mem_insert_of_mem h'), configuration_space.add_zero_and_zero_add]
      exact h i fun e => hs (e ▸ Finset.mem_insert_self i s)
  rw [← Finset.insert_erase (Finset.mem_univ j), configuration_space.configuration_sum_insert, zero _ (Finset.notMem_erase _ _), configuration_space.add_zero_and_zero_add]

theorem map_normalized_weighted_sum {m : ℕ} (c : DisjointPrimeBlocks m) (j : Fin m) {x : configuration_space prime_measure_index} (hx : x.FiniteLeftContinuousFiltration (c.I j)) :
    W.F (c.pow (Function.update (fun _ => .exists_bounded_local_ideal_expansion) j x)) =
      (NNReal.sqrt (c.q j))⁻¹ • prime_power_fiber_scaling_finset_sum Finset.univ fun k => c.g j k • W.F x := by
  have pos : ∀ i, 0 < 1 / √(c.q i) := fun i => by have := c.pos i; positivity
  have on : ∀ k, (x.move (c.g j k).1).FiniteLeftContinuousFiltration (c.I' j k) := fun k => hx.move (c.mat_109 j k) (c.move_exceptional_integer j k)
  have disjoint_span_image_1 : Pairwise fun k k' => Disjoint (c.I' j k) (c.I' j k') := fun k k' ne =>
    c.linear_independence (i := ⟨j, k⟩) (j := ⟨j, k'⟩) (by simpa using ne)
  have scale : 1 / √(c.q j) = ((NNReal.sqrt (c.q j))⁻¹ : ℝ≥0) := by simp
  rw [DisjointPrimeBlocks.pow, configuration_space.of_fn_list_eq_univ_sum, sum_eq_single_of_eq_neutral j fun i hi => ?_, Function.update_self, configuration_space.of_fn_list_eq_univ_sum, scale,
    W.scale _ _ (by simpa using (c.pos j).ne') ⟨_, configuration_space.finite_filtration_sum_of_disjoint _ _ _ (fun k _ => on k) fun _ _ _ _ ne => disjoint_span_image_1 ne⟩,
    map_filtration_sum _ _ _ on disjoint_span_image_1]
  · exact congrArg _ (finset_sum_character_congr_1 fun k _ => (smul_eq_move_of_eventual_residue_model _ ⟨_, hx⟩).symm)
  · simp only [Function.update_of_ne hi, configuration_space.move_base_configuration]
    rw [configuration_space.of_fn_list_eq_univ_sum, sum_eq_single_of_eq_neutral ⟨0, c.pos i⟩ fun _ _ => rfl, configuration_space.eval_weighted_scale_eq_self (pos i)]

theorem prime_index_refinement {σ : Type} [Fintype σ] {I : σ → Finset prime_measure_index} (disjoint_span_image_1 : Pairwise fun α β => Disjoint (I α) (I β))
    {q : σ → ℕ} (pos : ∀ α, 0 < q α) {g : ∀ α, Fin (q α) → residue_coordinate_space} {I' : ∀ α, Fin (q α) → Finset prime_measure_index}
    (mat_109 : ∀ α k, (exists_integral_tuple_of_valuation_bound (I α)).move (g α k).1 = exists_integral_tuple_of_valuation_bound (I' α k) ∧ (exists_common_exceptional_integer (I α)).move (g α k).1 = exists_common_exceptional_integer (I' α k))
    (linear_independence : Pairwise fun a b : Σ α, Fin (q α) => Disjoint (I' a.1 a.2) (I' b.1 b.2))
    {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ K) (z : κ → W.M.F × W.M.F) (a : κ → ℝ)
    (hz : ∀ i, z i = (0, 0) ∨ ∃ α x, configuration_space.FiniteLeftContinuousFiltration x (I α) ∧
      z i = (W.F x, (NNReal.sqrt (q α))⁻¹ • prime_power_fiber_scaling_finset_sum Finset.univ fun k => g α k • W.F x)) :
    weighted_matrix_value v (fun i => (z i).1) a = weighted_matrix_value v (fun i => (z i).2) a := by
  let e := (Fintype.equivFin σ).symm
  let c : DisjointPrimeBlocks (Fintype.card σ) := ⟨fun j => I (e j), fun _ _ ne => disjoint_span_image_1 (e.injective.ne ne), fun j => q (e j),
    fun j => pos _, fun j => g (e j), fun j => I' (e j), fun j k => (mat_109 _ k).1, fun j k => (mat_109 _ k).2,
    fun _ _ ne => linear_independence (((Equiv.sigmaCongrLeft (β := fun α => Fin (q α)) e).injective.ne ne))⟩
  have differential_height_data_of_coordinates_2 : ∀ i, ∃ x : Fin (Fintype.card σ) → configuration_space prime_measure_index, (∀ j, (x j).FiniteLeftContinuousFiltration (c.I j)) ∧
      (z i).1 = W.F (configuration_space.combine_configurations (List.ofFn x)) ∧ (z i).2 = W.F (c.pow x) := fun i => by
    rcases hz i with h | ⟨α, x, hx, h⟩ <;> rw [h]
    · exact ⟨fun _ => .exists_bounded_local_ideal_expansion, fun _ => configuration_space.empty_configuration_filtration, by rw [c.configuration_map_basepoint.2, W.map_eq_zero_of_condition], by rw [c.configuration_map_basepoint.1, W.map_eq_zero_of_condition]⟩
    obtain ⟨j, rfl⟩ := e.surjective α
    refine ⟨Function.update (fun _ => .exists_bounded_local_ideal_expansion) j x, fun j' => ?_, ?_, (map_normalized_weighted_sum c j hx).symm⟩
    · rcases eq_or_ne j' j with rfl | ne
      · rwa [Function.update_self]
      · rw [Function.update_of_ne ne]; exact configuration_space.empty_configuration_filtration
    · rw [configuration_space.of_fn_list_eq_univ_sum, sum_eq_single_of_eq_neutral j fun _ ne => Function.update_of_ne ne _ _, Function.update_self]
  choose x on h₁ h₂ using differential_height_data_of_coordinates_2
  simp only [weighted_matrix_value, h₁, h₂]
  exact (W.power c v x a on).symm
end Power

end Ari_102.PrimeLocalAnalysis.PrimeMeasureBounds_6
