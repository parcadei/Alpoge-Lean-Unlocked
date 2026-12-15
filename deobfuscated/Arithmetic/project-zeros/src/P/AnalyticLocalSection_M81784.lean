module

public import P.TransferInvariantValuationPredicate_M78842
public import P.CompatiblePairWeightEstimate_M47331

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.global_valuation_bound
open MetricCone weighted_atlas_transform
variable {K : Type} [Field K] {M : Fin_101.{0} K} {I J : Type} [Fintype I] [Fintype J]

theorem uniform_test_bounds_transfer {S : M.Sub Unit} {u : Module.End K M.W} :
    S.UniformTestBounds u ↔ ∀ w ∈ bounded_aeval_of_common_denominator S, u w ∈ bounded_aeval_of_common_denominator S :=
  ⟨fun h w hw => h _ hw, fun h x hx => h (x ()) hx⟩
theorem uniform_test_bounds_iff {ι : Type} [Fintype ι] {S : M.Sub ι} {u : M.toint_102.admissible_endomorphisms} :
    S.UniformTestBounds u.1 ↔ S.transform_submodule u ≤ S := by
  refine ⟨fun h y hy => ?_, fun h x hx => h (int_102.Sub.mem_transform_submodule_iff.2 ⟨x, hx, rfl⟩)⟩
  obtain ⟨x, hx, rfl⟩ := int_102.Sub.mem_transform_submodule_iff.1 hy
  exact h x hx
theorem fixed_space_projection {P N : M.Sub Unit} {q : Module.End K M.W} (hP : ∀ w, w ∈ bounded_aeval_of_common_denominator P ↔ q w = w)
    (hq : ∀ w, q w ∈ bounded_aeval_of_common_denominator P) (h : IsCompl P N) (hN : N.UniformTestBounds q) (w : M.W) :
    w ∈ bounded_aeval_of_common_denominator N ↔ q w = 0 := by
  have hN' := uniform_test_bounds_transfer.1 hN
  refine ⟨fun hw => ?_, fun hw => ?_⟩
  · have := mem_inf_iff_2.2 ⟨hq w, hN' w hw⟩
    rw [h.inf_eq_bot] at this
    exact mem_bot_iff_eq_zero_1.1 this
  · obtain ⟨a, ha, b, hb, rfl⟩ := exists_add_bounded_eval.1 (h.sup_eq_top ▸ mem_top_evaluation w)
    rw [map_add, (hP a).1 ha] at hw
    rw [eq_neg_of_add_eq_zero_left hw]
    exact (bounded_aeval_of_common_denominator N).add_mem ((bounded_aeval_of_common_denominator N).neg_mem (hN' b hb)) hb
theorem commute_of_uniform_test_bounds {P N : M.Sub Unit} {q u : M.toint_102.admissible_endomorphisms} (hq : q * q = q)
    (hP : ∀ w, w ∈ bounded_aeval_of_common_denominator P ↔ q.1 w = w) (hN : ∀ w, w ∈ bounded_aeval_of_common_denominator N ↔ q.1 w = 0) (h : P.UniformTestBounds u.1)
    (h' : N.UniformTestBounds u.1) :
    Commute u q := by
  have qq : ∀ w, q.1 (q.1 w) = q.1 w := fun w => LinearMap.congr_fun (congrArg Subtype.val hq) w
  refine Subtype.ext (LinearMap.ext fun w => ?_)
  have h1 : q.1 (u.1 (q.1 w)) = u.1 (q.1 w) := (hP _).1 (uniform_test_bounds_transfer.1 h _ ((hP _).2 (qq w)))
  have h2 : q.1 (u.1 (w - q.1 w)) = 0 :=
    (hN _).1 (uniform_test_bounds_transfer.1 h' _ ((hN _).2 (by rw [map_sub, qq, sub_self])))
  rw [map_sub, map_sub, h1, sub_eq_zero] at h2
  exact h2.symm
private theorem uniform_test_bounds_mul {S : M.Sub Unit} {f g : Module.End K M.W} (hf : S.UniformTestBounds f)
    (hg : S.UniformTestBounds g) : S.UniformTestBounds (f * g) := fun x hx => hf _ (hg x hx)
private theorem uniform_test_bounds_sub {S : M.Sub Unit} {f g : Module.End K M.W} (hf : S.UniformTestBounds f)
    (hg : S.UniformTestBounds g) : S.UniformTestBounds (f - g) := fun x hx => S.1.sub_mem (hf x hx) (hg x hx)
private theorem OrthogonalIdempotentDecomposition_1.projection_singleton_1 (F : OrthogonalIdempotentDecomposition_1 M I) (k : I) : F.P {k} = F.pr k := by
  classical
  exact (Finset.sum_eq_single k (fun l _ hl => if_neg hl)
    (fun h => absurd (Finset.mem_univ k) h)).trans (if_pos (Set.mem_singleton k))
private theorem OrthogonalIdempotentDecomposition_1.mem_complement_iff_projection_zero (F : OrthogonalIdempotentDecomposition_1 M I) (A : Set I) (w : M.W) :
    w ∈ bounded_aeval_of_common_denominator (F.E Aᶜ) ↔ F.p A w = 0 :=
  ⟨fun hw => OrthogonalIdempotentDecomposition_1.char_cast_eq_zero hw fun k hk hk' => hk hk', fun h0 =>
    OrthogonalIdempotentDecomposition_1.mem_of_projection_zero_of_diff_subset (A := Set.univ) (F.universal_submodule_eq_top ▸ mem_top_evaluation w) h0 fun k _ hk => hk⟩
private theorem image_top_eq_fixed_subspace {u : M.toint_102.admissible_endomorphisms} (hu : u * u = u) {S : M.Sub Unit}
    (h : ∀ w, w ∈ bounded_aeval_of_common_denominator S ↔ u.1 w = w) : int_102.Sub.transform_submodule u ⊤ = S :=
  le_antisymm (le_of_test_set_subset fun w hw => (h w).2 ((mem_transformed_top_iff_fixed hu).1 hw))
    (le_of_test_set_subset fun w hw => (mem_transformed_top_iff_fixed hu).2 ((h w).1 hw))
private theorem exists_orthogonal_step_decomposition (c : weighted_atlas_transform.CoreHypotheses M) : ∃ F : OrthogonalIdempotentDecomposition_1 M (Finset.Icc (-c.R : ℤ) c.R),
    (∀ m : ℤ, c.z.step m = F.E {k | m ≤ (k : ℤ)}) ∧
    (∀ m : ℤ, c.z'.step (-m) = F.E {k | (k : ℤ) ≤ m}) ∧ (∀ k, F.E {k} = local_sq_error_cutoff_estimate c k) ∧
    ∀ S : M.Sub Unit, Mri_100.filtration_pair_compatible_1 c.z c.z' S → ∀ k, S.UniformTestBounds (F.pr k).1 := by
  obtain ⟨π, idem, ske_100, sum, prime_degree_bounds_map_cast_int_matrix, hz, hz', the_104⟩ := c.exists_orthogonal_filtration_projections
  have zero : ∀ m ∉ Finset.Icc (-c.R : ℤ) c.R, π m = 0 := fun m hm => by
    rw [← mul_one (π m), ← sum, Finset.mul_sum]
    exact Finset.sum_eq_zero fun i hi => ske_100 m i fun e => hm (e ▸ hi)
  let F : OrthogonalIdempotentDecomposition_1 M (Finset.Icc (-c.R : ℤ) c.R) :=
    ⟨fun k => π k, fun k => idem k, fun k l h => ske_100 k l fun e => h (Subtype.ext e),
      (Finset.sum_coe_sort (Finset.Icc _ _) π).trans sum⟩
  have one : ∀ k, F.E {k} = int_102.Sub.transform_submodule (π k) ⊤ := fun k =>
    congrArg (int_102.Sub.transform_submodule · ⊤) (OrthogonalIdempotentDecomposition_1.projection_singleton_1 F k)
  have sup : ∀ r : ℤ → Prop, ⨆ i, ⨆ (_ : r i), int_102.Sub.transform_submodule (π i) ⊤ = F.E {k | r k} := by
    refine fun r => le_antisymm (iSup₂_le fun i hi => ?_) (F.error_le_of_box_approximation fun k hk => ?_)
    · by_cases hm : i ∈ Finset.Icc (-c.R : ℤ) c.R
      · rw [← one ⟨i, hm⟩]
        exact OrthogonalIdempotentDecomposition_1.bound_mono_right fun k hk => by rw [Set.mem_singleton_iff.1 hk]; exact hi
      · rw [zero i hm]
        refine int_102.Sub.subobject_le_iff.2 fun x hx => ?_
        obtain ⟨y, -, rfl⟩ := int_102.Sub.mem_transform_submodule_iff.1 hx
        exact (F.E _).1.zero_mem
    · rw [one k]
      exact le_iSup₂_of_le (k : ℤ) hk le_rfl
  exact ⟨F, fun m => (hz m).trans (sup fun i => m ≤ i), fun m => (hz' m).trans (sup fun i => i ≤ m),
    fun k => (one k).trans (prime_degree_bounds_map_cast_int_matrix k), fun S hS k => uniform_test_bounds_iff.2 ((the_104 S).1 hS k)⟩
theorem is_compl_step_neg (c : weighted_atlas_transform.CoreHypotheses M) (n : ℤ) :
    IsCompl (c.z.step (n + 1 : ℤ)) (c.z'.step (-n : ℤ)) := by
  obtain ⟨F, hz, hz', -, -⟩ := exists_orthogonal_step_decomposition c
  rw [hz, Int.cast_neg, hz']
  have : {k : Finset.Icc (-c.R : ℤ) c.R | (k : ℤ) ≤ n} =
      {k : Finset.Icc (-c.R : ℤ) c.R | n + 1 ≤ (k : ℤ)}ᶜ := by
    ext k
    simp only [Set.mem_setOf_eq, Set.mem_compl_iff, not_le]
    omega
  rw [this]
  exact F.is_compl_projection_compl _
namespace OrthogonalIdempotentDecomposition_1
private theorem invariant_complement_eq (F : OrthogonalIdempotentDecomposition_1 M I) {B : Set I} {S : M.Sub Unit} (h : IsCompl (F.E B) S)
    (hS : ∀ A, S.UniformTestBounds (F.p A)) : S = F.E Bᶜ := by
  refine le_antisymm (le_of_test_set_subset fun w hw => (mem_complement_iff_projection_zero F B w).2 ?_) (le_of_test_set_subset fun w hw => ?_)
  · have := mem_inf_iff_2.2 ⟨F.projection_mem_bound B w, uniform_test_bounds_transfer.1 (hS B) w hw⟩
    rw [h.inf_eq_bot] at this
    exact mem_bot_iff_eq_zero_1.1 this
  · obtain ⟨b, hb, s, hs, rfl⟩ := exists_add_bounded_eval.1 (h.sup_eq_top ▸ mem_top_evaluation w)
    rw [← F.mem_filtered_space_iff.1 hw, map_add, char_cast_eq_zero (B := Bᶜ) hb fun k hk hk' => hk' hk, zero_add]
    exact uniform_test_bounds_transfer.1 (hS _) s hs
theorem submodule_limit_model_of_uniform_bounds (F : OrthogonalIdempotentDecomposition_1 M I) {c : weighted_atlas_transform.CoreHypotheses M} {f : I → ℤ}
    (hz : ∀ n : ℤ, c.z.step n = F.E {k | n ≤ f k})
    (hz' : ∀ a A, (c.z'.step a).UniformTestBounds (F.p A)) : F.SubmoduleLimitModel c f := by
  intro a
  refine ⟨by rw [c.int.1 a, hz]; congr 1; ext k; simp only [Set.mem_setOf_eq, Int.ceil_le], ?_⟩
  have hc := is_compl_step_neg c (-⌈a⌉)
  rw [neg_neg, hz] at hc
  rw [c.is_integral_of_jet_coordinates.1 a, invariant_complement_eq F hc (hz' _)]
  congr 1
  ext k
  simp only [Set.mem_compl_iff, Set.mem_setOf_eq, not_le, ← Int.cast_neg, ← Int.ceil_le]
  omega
theorem projection_eq_of_fibrewise_eq (F : OrthogonalIdempotentDecomposition_1 M I) {S : M.Sub Unit} {m : I → ℤ} (hS : F.reindexed_fiber_set m S)
    {A : ℤ → Set I} (h : ∀ k, S ⊓ F.E {l | m l = m k} = F.E (A (m k)) ⊓ F.E {l | m l = m k}) :
    S = F.E {k | k ∈ A (m k)} := by
  classical
  have e := fun w => F.sum_fiber_projections m Set.univ w
  simp only [Set.univ_inter, projection_univ] at e
  refine le_antisymm (le_of_test_set_subset fun w hw => ?_) (le_of_test_set_subset fun w hw => ?_) <;> rw [← e w] <;>
    refine Submodule.sum_mem _ fun n hn => ?_ <;> obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hn
  · have h1 := mem_inf_iff_2.2 ⟨hS (m k) w hw, F.projection_mem_bound _ w⟩
    rw [h k, ← intersection_maps_to_infimum] at h1
    exact complexity_bound_mono (bound_mono_right fun l hl => by
      rw [Set.mem_setOf_eq, (show m l = m k from hl.2)]; exact hl.1) h1
  · have h1 := projection_mem_of_inter_subset (B := {l | m l = m k}) (C := A (m k) ∩ {l | m l = m k}) hw
      fun l hl hl' => ⟨(show m l = m k from hl') ▸ hl, hl'⟩
    rw [intersection_maps_to_infimum, ← h k] at h1
    exact (mem_inf_iff_2.1 h1).1
theorem uniform_bounds_event (F : OrthogonalIdempotentDecomposition_1 M I) {S : M.Sub Unit} (h : ∀ k, S.UniformTestBounds (F.pr k).1) (A : Set I) :
    S.UniformTestBounds (F.p A) := by
  show S.UniformTestBounds (F.P A).1
  refine Finset.sum_induction _ (fun u : M.toint_102.admissible_endomorphisms => S.UniformTestBounds u.1)
    (fun u v hu wed_100 x hx => S.1.add_mem (hu x hx) (wed_100 x hx)) (fun x _ => S.1.zero_mem) fun k _ => ?_
  split_ifs
  exacts [h k, fun x _ => S.1.zero_mem]
theorem projection_singleton (F : OrthogonalIdempotentDecomposition_1 M I) (k : I) : F.P {k} = F.pr k := projection_singleton_1 F k
def witt_filtration_finset_prod (F : OrthogonalIdempotentDecomposition_1 M I) (G : OrthogonalIdempotentDecomposition_1 M J) (h : ∀ k l, Commute (F.pr k) (G.pr l)) :
    OrthogonalIdempotentDecomposition_1 M (I × J) where
  pr q := F.pr q.1 * G.pr q.2
  idem q := by rw [(h q.1 q.2).symm.mul_mul_mul_comm, F.idem, G.idem]
  ske_100 q q' hq := by
    rw [(h q'.1 q.2).symm.mul_mul_mul_comm]
    by_cases e : q.1 = q'.1
    · rw [G.ske_100 _ _ fun e' => hq (Prod.ext e e'), mul_zero]
    · rw [F.ske_100 _ _ e, zero_mul]
  sum := by rw [Fintype.sum_prod_type, ← Finset.sum_mul_sum, F.sum, G.sum, one_mul]
theorem product_measure_first_marginal (F : OrthogonalIdempotentDecomposition_1 M I) (G : OrthogonalIdempotentDecomposition_1 M J) (h) (A : Set I) :
    (F.witt_filtration_finset_prod G h).P {q | q.1 ∈ A} = F.P A := by
  classical
  simp only [OrthogonalIdempotentDecomposition_1.P, OrthogonalIdempotentDecomposition_1.witt_filtration_finset_prod, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs with hk
  · exact (Finset.sum_congr rfl fun l _ => if_pos hk).trans
      (by rw [← Finset.mul_sum, G.sum, mul_one])
  · exact Finset.sum_eq_zero fun l _ => if_neg hk
theorem product_projection_right (F : OrthogonalIdempotentDecomposition_1 M I) (G : OrthogonalIdempotentDecomposition_1 M J) (h) (B : Set J) :
    (F.witt_filtration_finset_prod G h).P {q | q.2 ∈ B} = G.P B := by
  classical
  simp only [OrthogonalIdempotentDecomposition_1.P, OrthogonalIdempotentDecomposition_1.witt_filtration_finset_prod, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun l _ => ?_
  split_ifs with hl
  · exact (Finset.sum_congr rfl fun k _ => if_pos hl).trans
      (by rw [← Finset.sum_mul, F.sum, one_mul])
  · exact Finset.sum_eq_zero fun k _ => if_neg hl
private theorem product_decomposition_first (F : OrthogonalIdempotentDecomposition_1 M I) (G : OrthogonalIdempotentDecomposition_1 M J) (h) (A : Set I) :
    (F.witt_filtration_finset_prod G h).E {q | q.1 ∈ A} = F.E A :=
  congrArg (int_102.Sub.transform_submodule · ⊤) (F.product_measure_first_marginal G h A)
private theorem product_decomposition_second (F : OrthogonalIdempotentDecomposition_1 M I) (G : OrthogonalIdempotentDecomposition_1 M J) (h) (B : Set J) :
    (F.witt_filtration_finset_prod G h).E {q | q.2 ∈ B} = G.E B :=
  congrArg (int_102.Sub.transform_submodule · ⊤) (F.product_projection_right G h B)
def orthogonal_decomposition_of_nested_projections (Q : ℕ → M.toint_102.admissible_endomorphisms) (n : ℕ) (h₀ : Q 0 = 1) (hn : Q n = 0)
    (mul : ∀ i j, Q i * Q j = Q (max i j)) :
    OrthogonalIdempotentDecomposition_1 M (Fin n) where
  pr i := Q i - Q (i + 1)
  idem i := by simp [mul_sub, sub_mul, mul]
  ske_100 i j h := by
    simp only [mul_sub, sub_mul, mul]
    rcases (Fin.val_ne_of_ne h).lt_or_gt with h | h
    · rw [max_eq_right h.le, max_eq_right h, max_eq_right (by omega), max_eq_right (by omega)]; simp
    · rw [max_eq_left h.le, max_eq_left (by omega), max_eq_left h, max_eq_left (by omega)]; simp
  sum := by
    rw [Fin.sum_univ_eq_sum_range (fun i => Q i - Q (i + 1)), Finset.sum_range_sub', h₀, hn,
      sub_zero]
theorem tail_projection_eq (Q : ℕ → M.toint_102.admissible_endomorphisms) (n : ℕ) (h₀ hn mul) (k : Fin n) :
    (orthogonal_decomposition_of_nested_projections Q n h₀ hn mul).P {i | k ≤ i} = Q k := by
  calc (orthogonal_decomposition_of_nested_projections Q n h₀ hn mul).P {i | k ≤ i}
      = ∑ i : Fin n, (Q (max (k : ℕ) i) - Q (max (k : ℕ) (i + 1))) :=
        Finset.sum_congr rfl fun i _ => by
          split_ifs with hi
          · have hi' : (k : ℕ) ≤ i := hi
            rw [max_eq_right hi', max_eq_right (by omega)]
            rfl
          · have hi' : ¬(k : ℕ) ≤ i := hi
            rw [max_eq_left (by omega), max_eq_left (by omega), sub_self]
    _ = Q k := by
        rw [Fin.sum_univ_eq_sum_range (fun i => Q (max (k : ℕ) i) - Q (max (k : ℕ) (i + 1))),
          Finset.sum_range_sub', max_eq_left (Nat.zero_le _), max_eq_right k.2.le, hn, sub_zero]
end OrthogonalIdempotentDecomposition_1

theorem exists_derivative_of_vanishing (p : ℕ) [Fact p.Prime] {α α' : M.F} (h : Mri_100.compatible_ring_filtrations α α') (t : ℝ) :
    ∃ (q : M.toint_102.admissible_endomorphisms) (y : M.F), q * q = q ∧ (∀ w, w ∈ bounded_aeval_of_common_denominator (α.step t) ↔ q.1 w = w) ∧
      (∀ w, w ∈ bounded_aeval_of_common_denominator (y.step 0) ↔ q.1 w = 0) ∧ Mri_100.weighted_witt_matrix_condition α α' y ∧
      (∀ u u', Mri_100.compatible_ring_filtrations u u' → Mri_100.weighted_witt_matrix_condition u u' α → Mri_100.weighted_witt_matrix_condition u u' α' → Mri_100.weighted_witt_matrix_condition u u' y) ∧
      ∀ x, Mri_100.weighted_witt_matrix_condition α α' x → ∀ b, (x.step b).UniformTestBounds q.1 := by
  obtain ⟨F, hz, hz', -, hS⟩ := exists_orthogonal_step_decomposition (core_of_compatible_pair p h 0 (-t) 1)
  refine ⟨F.P {k | 0 ≤ (k : ℤ)}, (core_of_compatible_pair p h 0 (-t) 1).z'.represents_ultralimit_scalar_action (-1),
    by rw [F.sum_compl_coordinates_mul_nonneg, Set.inter_self], fun w => ?_, fun w => ?_,
    fun a => (compatible_pair_weight_estimate h 0 (-t) 1).2 _,
    fun u u' hu h₁ h₂ a => (compatible_core_weighted_matrix h 0 (-t) 1 hu h₁ h₂).2 _,
    fun x hx b => OrthogonalIdempotentDecomposition_1.uniform_bounds_event F (hS _ (compatible_core_weighted_matrix_1 h 0 (-t) 1 hx b)) _⟩
  · rw [show α.step t = (core_of_compatible_pair p h 0 (-t) 1).z.step ((0 : ℤ) : ℝ) by rw [prime_power_smul_bounded]; norm_num [filtration_eq_self_of_bounded,
      Mri_100.truncated_filtration_step, Mri_100.smul_eq_left_mul_matrix, Mri_100.weighted_scale_one], hz]
    exact F.mem_filtered_space_iff
  · rw [Mri_100.shift_step, show (0 : ℝ) - -1 = -((-1 : ℤ) : ℝ) by norm_num, hz']
    refine (Iff.of_eq (congrArg (w ∈ bounded_aeval_of_common_denominator ·) (congrArg F.E (Set.ext fun k => ?_)))).trans
      (OrthogonalIdempotentDecomposition_1.mem_complement_iff_projection_zero F _ w)
    simp only [Set.mem_setOf_eq, Set.mem_compl_iff, not_le]
    omega
structure AnalyticLocalSection (e : weighted_atlas_transform.CoreHypotheses M) (α α' : M.F) (ϱ : ℕ) (Γ : Set ℝ) (I : Type) [Fintype I]
    extends OrthogonalIdempotentDecomposition_1 M I where
  m : I → ℤ
  a : I → ℝ
  nat_abs_le_level_bound : ∀ k, |m k| ≤ e.R
  action_mem_domain : ∀ k, a k ∈ Set.Icc (-ϱ : ℝ) ϱ
  compare_dominated_families : ∀ k, toOrthogonalIdempotentDecomposition_1.E {l | m l = m k} = local_sq_error_cutoff_estimate e (m k)
  the_104 : ∀ n S, Mri_100.filtration_pair_compatible_1 e.z e.z' S → S.transform_submodule (toOrthogonalIdempotentDecomposition_1.P {l | m l = n}) ≤ S
  le : ∀ s, toOrthogonalIdempotentDecomposition_1.E {k | s ≤ a k} ≤ (α.prime_weight_bound_of_uniform_estimate ϱ).step s
  good : ∀ t ∈ Γ, toOrthogonalIdempotentDecomposition_1.E {k | t ≤ a k} = (α.prime_weight_bound_of_uniform_estimate ϱ).step t
  der_100 : ∀ x : M.F, Mri_100.weighted_witt_matrix_condition e.z e.z' x → Mri_100.weighted_witt_matrix_condition α α' x → ∀ t A,
    (x.step t).UniformTestBounds (toOrthogonalIdempotentDecomposition_1.p A)

theorem exists_orthogonal_step_decomposition_1 (e : weighted_atlas_transform.CoreHypotheses M) : ∃ F : OrthogonalIdempotentDecomposition_1 M (Finset.Icc (-e.R : ℤ) e.R),
    (∀ k, F.E {k} = local_sq_error_cutoff_estimate e k) ∧ ∀ k S, Mri_100.filtration_pair_compatible_1 e.z e.z' S → S.UniformTestBounds (F.pr k).1 := by
  obtain ⟨F, -, -, h, hS⟩ := exists_orthogonal_step_decomposition e
  exact ⟨F, h, fun k S hk => hS S hk k⟩
theorem exists_valued_chart_maps (p : ℕ) [Fact p.Prime] {α α' : M.F} (h : Mri_100.compatible_ring_filtrations α α') (ϱ : ℕ) :
    ∃ q : ℝ → M.toint_102.admissible_endomorphisms, (∀ t, int_102.Sub.transform_submodule (q t) ⊤ = (α.prime_weight_bound_of_uniform_estimate ϱ).step t) ∧
      (∀ t ≤ (-ϱ : ℝ), q t = 1) ∧
      (∀ s t, q s * q t = q (max s t)) ∧
      (∀ x, Mri_100.weighted_witt_matrix_condition α α' x → ∀ t b, (x.step b).UniformTestBounds (q t).1) ∧
      ∀ (e : weighted_atlas_transform.CoreHypotheses M) (u : M.toint_102.admissible_endomorphisms), Mri_100.weighted_witt_matrix_condition e.z e.z' α → Mri_100.weighted_witt_matrix_condition e.z e.z' α' →
        (∀ S, Mri_100.filtration_pair_compatible_1 e.z e.z' S → S.UniformTestBounds u.1) → ∀ t, Commute u (q t) := by
  choose Q y h_loc_969 hP hN hy h_loc_7969 hQx using fun t => exists_derivative_of_vanishing p h t
  have adjoint_commutator_estimate : ∀ s t, Commute (Q s) (Q t) := fun s t =>
    commute_of_uniform_test_bounds (h_loc_969 t) (hP t) (hN t) (hQx s α h.weighted_matrix_condition_self t) (hQx s _ (hy t) 0)
  have L : ∀ s t, s ≤ t → Q s * Q t = Q t := fun s t hst => Subtype.ext (LinearMap.ext fun w =>
    (hP s _).1 (complexity_bound_mono (α.anti hst) ((hP t _).2
      (LinearMap.congr_fun (congrArg Subtype.val (h_loc_969 t)) w))))
  refine ⟨fun t => if t ≤ -(ϱ : ℝ) then 1 else if t ≤ ϱ then Q t else 0, fun t => ?_,
    fun t ht => if_pos ht,
    fun s t => ?_, fun x hx t b => ?_, fun e u h₁ h₂ hu t => ?_⟩ <;> dsimp only
  · rw [Mri_100.truncated_filtration_step, NNReal.coe_natCast]
    split_ifs
    · exact image_top_eq_fixed_subspace (mul_one 1) fun w => ⟨fun _ => rfl, fun _ => mem_top_evaluation w⟩
    · exact image_top_eq_fixed_subspace (h_loc_969 t) (hP t)
    · refine image_top_eq_fixed_subspace (mul_zero 0) fun w => ?_
      rw [mem_bot_iff_eq_zero_1]
      exact ⟨fun e => by subst e; exact map_zero _, fun e => e.symm⟩
  · rcases le_total s t with hst | hst
    · rw [max_eq_right hst]
      split_ifs <;> first | exact one_mul _ | exact mul_zero _ | exact L s t hst | skip
      all_goals (exfalso; linarith)
    · rw [max_eq_left hst]
      split_ifs <;> first | exact mul_one _ | exact zero_mul _ | skip
      all_goals first | exact (adjoint_commutator_estimate s t).eq.trans (L t s hst) | skip
      all_goals (exfalso; linarith)
  · split_ifs
    exacts [fun z hz => hz, hQx t x hx b, fun z _ => (x.step b).1.zero_mem]
  · split_ifs
    exacts [Commute.one_right u, commute_of_uniform_test_bounds (h_loc_969 t) (hP t) (hN t) (hu _ (h₁ t))
      (hu _ (h_loc_7969 t e.z e.z' e.adj_100 h₁ h₂ 0)), Commute.zero_right u]
theorem nested_projection_bound {q : ℝ → M.toint_102.admissible_endomorphisms} {ϱ : ℝ} (h_loc_1054 : 0 ≤ ϱ) (one : ∀ t ≤ -ϱ, q t = 1)
    (mul : ∀ s t, q s * q t = q (max s t)) {Γ : Set ℝ} (hΓ : (Γ ∩ Set.Icc (-ϱ) ϱ).Finite) :
    ∃ (n : ℕ) (G : OrthogonalIdempotentDecomposition_1 M (Fin n)) (t : Fin n → ℝ), (∀ i, t i ∈ Set.Icc (-ϱ) ϱ) ∧
      (∀ s ∈ Γ ∩ Set.Icc (-ϱ) ϱ, ∃ i, t i = s) ∧ (∀ i, G.P {j | t i ≤ t j} = q (t i)) ∧
      ∀ i, ∃ s s', G.pr i = q s - q s' ∨ G.pr i = q s := by
  classical
  obtain ⟨T, hT⟩ : ∃ T : Finset ℝ, T = insert (-ϱ) hΓ.toFinset := ⟨_, rfl⟩
  have mem : ∀ s, s ∈ T ↔ s = -ϱ ∨ s ∈ Γ ∩ Set.Icc (-ϱ) ϱ := by simp [hT]
  let f := T.orderEmbOfFin rfl
  obtain ⟨i₀, hi₀⟩ := (Finset.range_orderEmbOfFin T rfl).ge ((mem _).2 (.inl rfl))
  let Q : ℕ → M.toint_102.admissible_endomorphisms := fun k => if hk : k < T.card then q (f ⟨k, hk⟩) else 0
  have quotient_lattice_scalar_endomorphism : ∀ i j, Q i * Q j = Q (max i j) := fun i j => by
    rcases le_total i j with hij | hij
    · rw [max_eq_right hij]
      by_cases hj : j < T.card
      · simp only [Q, dif_pos (lt_of_le_of_lt hij hj), dif_pos hj, mul,
          max_eq_right (f.monotone (Fin.mk_le_mk.2 hij))]
      · simp only [Q, dif_neg hj, mul_zero]
    · rw [max_eq_left hij]
      by_cases hi : i < T.card
      · simp only [Q, dif_pos (lt_of_le_of_lt hij hi), dif_pos hi, mul,
          max_eq_left (f.monotone (Fin.mk_le_mk.2 hij))]
      · simp only [Q, dif_neg hi, zero_mul]
  refine ⟨T.card, OrthogonalIdempotentDecomposition_1.orthogonal_decomposition_of_nested_projections Q T.card ?_ (by simp [Q]) quotient_lattice_scalar_endomorphism, f, fun i => ?_,
    fun s hs => (Finset.range_orderEmbOfFin T rfl).ge ((mem s).2 (.inr hs)), fun i => ?_,
    fun i => ?_⟩
  · simp only [Q, dif_pos i₀.pos]
    exact one _ (by rw [← hi₀]; exact f.monotone (Nat.zero_le _))
  · rcases (mem _).1 (Finset.orderEmbOfFin_mem T rfl i) with h | h
    · rw [h]; exact ⟨le_rfl, by linarith⟩
    · exact h.2
  · rw [show {j | f i ≤ f j} = {j | i ≤ j} from Set.ext fun j => f.le_iff_le, OrthogonalIdempotentDecomposition_1.tail_projection_eq]
    simp [Q]
  · by_cases hi : (i : ℕ) + 1 < T.card
    exacts [⟨f i, f ⟨i + 1, hi⟩, .inl (by simp [Q, hi, OrthogonalIdempotentDecomposition_1.orthogonal_decomposition_of_nested_projections])⟩,
      ⟨f i, f i, .inr (by simp [Q, hi, OrthogonalIdempotentDecomposition_1.orthogonal_decomposition_of_nested_projections])⟩]
theorem exists_siegel_combination_matrix (p : ℕ) [Fact p.Prime] {α α' : M.F} (h : Mri_100.compatible_ring_filtrations α α') (ϱ : ℕ) (e : weighted_atlas_transform.CoreHypotheses M)
    (h₁ : Mri_100.weighted_witt_matrix_condition e.z e.z' α) (h₂ : Mri_100.weighted_witt_matrix_condition e.z e.z' α') {Γ : Set ℝ}
    (hΓ : (Γ ∩ Set.Icc (-ϱ : ℝ) ϱ).Finite) :
    ∃ (I : Type) (_ : Fintype I), Nonempty (AnalyticLocalSection e α α' ϱ Γ I) := by
  obtain ⟨F, hF, h_mem_2241⟩ := exists_orthogonal_step_decomposition_1 e
  obtain ⟨q, hq, one, mul, trace_span_of_paired_scalars, comm⟩ := exists_valued_chart_maps p h ϱ
  obtain ⟨N, G, t, h_arg_9708, h_arg_3918, eval_annihilator_eq_zero_iff, h_arg_3814⟩ :=
    nested_projection_bound (ϱ := (ϱ : ℝ)) (Nat.cast_nonneg _) one mul hΓ
  have hc : ∀ k l, Commute (F.pr k) (G.pr l) := fun k l => by
    have hu := comm e _ h₁ h₂ (h_mem_2241 k)
    obtain ⟨s, s', hl | hl⟩ := h_arg_3814 l <;> rw [hl]
    exacts [(hu s).sub_right (hu s'), hu s]
  have hG : ∀ x, Mri_100.weighted_witt_matrix_condition α α' x → ∀ s l, (x.step s).UniformTestBounds (G.pr l).1 := fun x hx s l => by
    obtain ⟨r, r', hl | hl⟩ := h_arg_3814 l <;> rw [hl]
    exacts [uniform_test_bounds_sub (trace_span_of_paired_scalars x hx r s) (trace_span_of_paired_scalars x hx r' s), trace_span_of_paired_scalars x hx r s]
  have hle : ∀ s, (F.witt_filtration_finset_prod G hc).E {k | s ≤ t k.2} ≤ (α.prime_weight_bound_of_uniform_estimate ϱ).step s := fun s =>
    (OrthogonalIdempotentDecomposition_1.product_decomposition_second F G hc {i | s ≤ t i}).trans_le (G.error_le_of_box_approximation fun i hi =>
      ((OrthogonalIdempotentDecomposition_1.bound_mono_right (F := G) (B := {j | t i ≤ t j}) fun j hj => by
        rw [Set.mem_singleton_iff.1 hj]; exact le_refl (t i)).trans_eq
        ((congrArg (int_102.Sub.transform_submodule · ⊤) (eval_annihilator_eq_zero_iff i)).trans (hq _))).trans ((α.prime_weight_bound_of_uniform_estimate ϱ).anti hi))
  refine ⟨Finset.Icc (-e.R : ℤ) e.R × Fin N, inferInstance, ⟨{
    toOrthogonalIdempotentDecomposition_1 := F.witt_filtration_finset_prod G hc
    m := fun k => k.1
    a := fun k => t k.2
    nat_abs_le_level_bound := fun k => abs_le.2 (Finset.mem_Icc.1 k.1.2)
    action_mem_domain := fun k => h_arg_9708 k.2
    compare_dominated_families := fun k => (OrthogonalIdempotentDecomposition_1.product_decomposition_first F G hc {x | (x : ℤ) = k.1}).trans
      ((congrArg F.E (Set.ext fun x => Subtype.ext_iff.symm)).trans (hF k.1))
    the_104 := fun n S hS =>
      (congrArg (S.transform_submodule · ≤ S) (OrthogonalIdempotentDecomposition_1.product_measure_first_marginal F G hc {x | (x : ℤ) = n})).mpr
      (uniform_test_bounds_iff.1 (OrthogonalIdempotentDecomposition_1.uniform_bounds_event F (h_mem_2241 · S hS) _))
    le := hle
    good := fun s hs => (hle s).antisymm (by
      show _ ≤ (F.witt_filtration_finset_prod G hc).E {q | q.2 ∈ {i | s ≤ t i}}
      rw [OrthogonalIdempotentDecomposition_1.product_decomposition_second, Mri_100.truncated_filtration_step, NNReal.coe_natCast]
      split_ifs with h₃ h₄
      · exact (G.projection_eq_top_of_forall_mem (A := {i | s ≤ t i}) fun i => h₃.trans (h_arg_9708 i).1).ge
      · obtain ⟨i, rfl⟩ := h_arg_3918 s ⟨hs, (not_le.1 h₃).le, h₄⟩
        rw [OrthogonalIdempotentDecomposition_1.E, eval_annihilator_eq_zero_iff, hq, Mri_100.truncated_filtration_step, NNReal.coe_natCast, if_neg h₃, if_pos h₄]
      · exact bot_le)
    der_100 := fun x hx hx' s A =>
      OrthogonalIdempotentDecomposition_1.uniform_bounds_event _ (fun k => uniform_test_bounds_mul (h_mem_2241 k.1 _ (hx s)) (hG x hx' s k.2)) A }⟩⟩
end Ari_102.PrimeLocalAnalysis.global_valuation_bound
