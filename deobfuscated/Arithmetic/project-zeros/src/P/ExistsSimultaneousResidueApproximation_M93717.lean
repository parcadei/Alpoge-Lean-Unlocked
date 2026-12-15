module
public import P.TransferInvariantValuationPredicate_M78842
@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.global_valuation_bound
open MetricCone weighted_atlas_transform
variable {K : Type} [Field K] {M : Fin_101.{0} K} {I : Type} [Fintype I]
theorem mem_product_iff_forall {J : Type} [Fintype J] {A : J → M.Sub Unit} {s : J → M.W} :
    s ∈ (deriv_eq_sum_of_weighted_sum A).1 ↔ ∀ j, s j ∈ bounded_aeval_of_common_denominator (A j) :=
  mem_coordinate_product_iff A s
theorem mem_coordinate_image_iff_1 {n : ℕ} (j : Fin n) {S : M.Sub (Fin n)} {y : M.W} :
    y ∈ bounded_aeval_of_common_denominator (S.map (exists_geometric_bound_of_generators K n j)) ↔ ∃ s ∈ S.1, s j = y := by
  refine exists_congr fun s => and_congr_right fun _ => ?_
  refine ⟨fun h => (by simpa [binary_map_apply_eq_sum, exists_geometric_bound_of_generators, Fin.val_inj] using congrFun h ()), fun h => ?_⟩
  funext u
  simpa [binary_map_apply_eq_sum, exists_geometric_bound_of_generators, Fin.val_inj] using h
theorem glued_residue_uniform_bounds (X : SaturatedSiegelFamilyData M) {u : M.toint_102.admissible_endomorphisms} (hu : u * u = u) (hX : ∀ e, (X.b e).UniformTestBounds u.1)
    (γ : Matrix (Fin 2) (Fin 2) K) (q : ℕ) : (X.exists_glued_residue_data γ q).UniformTestBounds u.1 := by
  have := hu
  have h : X.exists_glued_residue_data γ q ≤ int_102.Sub.transform_submodule_2 u (X.exists_glued_residue_data γ q) := by
    refine iSup_le fun e => (int_102.Sub.transform_submodule_galois_connection u).le_iff_le.1 ?_
    rw [int_102.Sub.transform_submodule_map]
    refine le_trans (int_102.Sub.le_iff_pointwise.2 fun y hy => ?_)
      (le_iSup (fun e => ((X.b e).exi_108 (symmetric_power_matrix γ e)).map (trunc K q e)) e)
    obtain ⟨z, hz, rfl⟩ := int_102.Sub.variable_pow_eq_sum_iff_map.1 hy
    obtain ⟨w, hw, rfl⟩ := int_102.Sub.mem_transform_submodule_iff.1 hz
    refine int_102.Sub.variable_pow_eq_sum_iff_map.2 ⟨fun i => u.1 (w i), ?_, rfl⟩
    show arithmeticAction_1 M.W _ (fun i => u.1 (w i)) ∈ (X.b e).1
    rw [int_102.arithmetic_action_map]
    exact hX e _ hw
  exact fun x hx => h hx
theorem invariant_pull_reindex (X : SaturatedSiegelFamilyData M) {γ : Matrix (Fin 2) (Fin 2) K} (hγ : γ.det ≠ 0) {r ρ n m : ℕ} (hρ : ρ
    < r)
    (hm : r * m + ρ < n + r) {s : Fin n → M.W} (hs : s ∈ (Inv_100.pull r (X.exists_glued_residue_data γ) n).1) (reindex_sigma_of_admissible : Fin m →
        Fin n)
    (hix : ∀ b, (reindex_sigma_of_admissible b : ℕ) = r * b + ρ) : (fun b => s (reindex_sigma_of_admissible b)) ∈ (X.exists_glued_residue_data γ m).1 := by
  have hm' : m ≤ (n + r - 1 - ρ) / r := (Nat.le_div_iff_mul_le (by omega)).2
    (by rw [mul_comm]; omega)
  have hs' := (iInf_le (fun ρ' : Fin r => (X.exists_glued_residue_data γ _).exi_108 (exists_independent_subfamily_span_eq K r ρ' n)) ⟨ρ, hρ⟩) hs
  rw [← X.map_trunc_residue_data hγ hm']
  refine ⟨_, hs', funext fun b => ?_⟩
  have hb : (b : ℕ) < (n + r - 1 - ρ) / r := lt_of_lt_of_le b.2 hm'
  rw [binary_map_apply_eq_sum, Finset.sum_eq_single ⟨b, hb⟩ (fun j _ hj => by
      rw [show trunc K m _ b j = 0 from ite_eq_right fun h => hj (Fin.ext h.symm), zero_smul]) (by
          simp),
    show trunc K m _ b ⟨b, hb⟩ = 1 from ite_eq_left rfl, one_smul, binary_map_apply_eq_sum,
    Finset.sum_eq_single (reindex_sigma_of_admissible b) (fun i _ hi => by
      rw [show exists_independent_subfamily_span_eq K r ρ n ⟨b, hb⟩ i = 0 from ite_eq_right fun h => hi (Fin.ext (h.trans (hix
          b).symm)), zero_smul])
      (by simp),
    show exists_independent_subfamily_span_eq K r ρ n ⟨b, hb⟩ (reindex_sigma_of_admissible b) = 1 from ite_eq_left (hix b), one_smul]
theorem mul_add_le_iff_lex {r a u x w : ℤ} (hu : 0 ≤ u) (hu' : u ≤ r) (hw : 0 ≤ w) (hw' : w < r) :
    r * a + u ≤ r * x + w ↔ a < x ∨ a = x ∧ u ≤ w := by
  constructor
  · intro h
    rcases lt_trichotomy a x with hax | rfl | hax
    · exact Or.inl hax
    · exact Or.inr ⟨rfl, by linarith⟩
    · nlinarith [mul_le_mul_of_nonneg_left (show x + 1 ≤ a by omega) (show 0 ≤ r by omega)]
  · rintro (hax | ⟨rfl, h⟩)
    · nlinarith [mul_le_mul_of_nonneg_left (show a + 1 ≤ x by omega) (show 0 ≤ r by omega)]
    · linarith
namespace OrthogonalIdempotentDecomposition_1
variable {F : OrthogonalIdempotentDecomposition_1 M I} {x : I → ℤ}
theorem SubmoduleLimitModel.exists_simultaneous_residue_approximation {c : weighted_atlas_transform.CoreHypotheses M} {f : I → ℤ} (hc : F.SubmoduleLimitModel c f) (X : SaturatedSiegelFamilyData M) (γ : Matrix (Fin 2)
    (Fin 2) K)
    (j : Fin (2 * c.R + 1)) {y : M.W} : y ∈ bounded_aeval_of_common_denominator (X.one_le_valuation_of_integral_ratios γ c.z c.R j ⊓ c.z'.step (j - c.R)) ↔
      ∃ s ∈ (X.exists_glued_residue_data γ (2 * c.R + 1)).1, (∀ i : Fin (2 * c.R + 1),
        s i ∈ bounded_aeval_of_common_denominator (F.E {k | (c.R : ℤ) - (i : ℕ) + (if (i : ℕ) < j then 1 else 0) ≤ f k})) ∧
        F.p {k | f k = c.R - (j : ℕ)} (s j) = y := by
  have hA : ∀ i : Fin (2 * c.R + 1), c.z.step ((c.R : ℝ) - (i : ℕ) + if (i : ℕ) < (j : ℕ) then 1
      else 0) =
      F.E {k | (c.R : ℤ) - (i : ℕ) + (if (i : ℕ) < j then 1 else 0) ≤ f k} := fun i => by
    rw [← hc.con_101]; congr 1; split_ifs <;> push_cast <;> ring
  have hB : c.z.step ((c.R : ℝ) - (j : ℕ) + 1) = F.E {k | (c.R : ℤ) - (j : ℕ) + 1 ≤ f k} := by
    rw [← hc.con_101]; congr 1; push_cast; ring
  have hC : c.z'.step ((j : ℕ) - (c.R : ℝ)) = F.E {k | f k ≤ (c.R : ℤ) - (j : ℕ)} := by
    rw [← hc.step_neg_eq_sublevel]; congr 1; push_cast; ring
  simp only [SaturatedSiegelFamilyData.one_le_valuation_of_integral_ratios, hA, hB, hC, mem_inf_iff_2, exists_add_bounded_eval]
  constructor
  · rintro ⟨⟨u, hu, v, wed_100, rfl⟩, hy⟩
    obtain ⟨s, ⟨h_le_3003, h_loc_15195⟩, rfl⟩ := (mem_coordinate_image_iff_1 j).1 hu
    have hs := mem_product_iff_forall.1 h_loc_15195
    have hsj := hs j
    simp only [lt_self_iff_false, ite_false, add_zero] at hsj
    have h1 : s j + v ∈ bounded_aeval_of_common_denominator (F.E ({k | (c.R : ℤ) - (j : ℕ) ≤ f k} ∩ {k | f k ≤ (c.R : ℤ) - (j : ℕ)}))
        := by
      rw [F.intersection_maps_to_infimum]
      exact ⟨Submodule.add_mem _ hsj (complexity_bound_mono (F.bound_mono_right (by intro k hk; tiles)) wed_100), hy⟩
    refine ⟨s, h_le_3003, hs, ?_⟩
    rw [← F.projection_eq_self_of_subset h1 (B := {k | f k = c.R - (j : ℕ)}) (by tiles), map_add, F.char_cast_eq_zero wed_100 (by
        tiles),
      add_zero]
  · rintro ⟨s, h_le_3003, hs, rfl⟩
    have hsj := hs j
    simp only [lt_self_iff_false, ite_false, add_zero] at hsj
    refine ⟨⟨s j, (mem_coordinate_image_iff_1 j).2 ⟨s, ⟨h_le_3003, mem_product_iff_forall.2 hs⟩, rfl⟩, _, ?_, add_sub_cancel _
        _⟩,
      complexity_bound_mono (F.bound_mono_right (by intro k hk; tiles)) (F.projection_mem_bound _ _)⟩
    refine F.mem_of_projection_zero_of_diff_subset (Submodule.sub_mem _ (complexity_bound_mono (F.bound_mono_right (by intro k hk; tiles))
        (F.projection_mem_bound _ _)) hsj)
      (B := {k | f k = c.R - (j : ℕ)}) ?_ (by tiles)
    simp only [map_sub, F.projection_projection_eq_inter, Set.inter_self, sub_self]
variable (F x) in
def central_projection (R : ℕ) (J : M.Sub (Fin (2 * R + 1))) : M.Sub Unit :=
  (((J ⊓ deriv_eq_sum_of_weighted_sum fun i : Fin (2 * R + 1) => F.E {k | (R : ℤ) - (i : ℕ) ≤ x k}) ⊔
    deriv_eq_sum_of_weighted_sum fun i : Fin (2 * R + 1) => F.E {k | (R : ℤ) - (i : ℕ) < x k}) ⊓
    deriv_eq_sum_of_weighted_sum fun i : Fin (2 * R + 1) => F.E {k | x k ≤ (R : ℤ) - (i : ℕ)}).map fun _ _ => 1
theorem integer_level_mass_decomposition {R : ℕ} {J : M.Sub (Fin (2 * R + 1))} {y : M.W} : y ∈ bounded_aeval_of_common_denominator (F.central_projection x R J) ↔
    ∃ s ∈ J.1, (∀ i : Fin (2 * R + 1), s i ∈ bounded_aeval_of_common_denominator (F.E {k | (R : ℤ) - (i : ℕ) ≤ x k})) ∧
      ∑ i : Fin (2 * R + 1), F.p {k | x k = R - (i : ℕ)} (s i) = y := by
  have sum_inv_sq_le : ∀ (t : Fin (2 * R + 1) → M.W) u,
      arithmeticAction_1 M.W (fun _ _ => (1 : K) : Matrix Unit (Fin (2 * R + 1)) K) t u = ∑ i, t i :=
    fun t u => (binary_map_apply_eq_sum _ t u).trans (by simp)
  constructor
  · intro hw
    obtain ⟨t, ⟨ht, height_affine_pair_le⟩, e⟩ := int_102.Sub.variable_pow_eq_sum_iff_map.1 hw
    obtain ⟨a, ⟨haJ, h_le_1732⟩, b, hb, rfl⟩ := int_102.Sub.mem_adjoin_inv_iff_mul_pow_mem.1 ht
    have ha := mem_product_iff_forall.1 h_le_1732
    have hb' := mem_product_iff_forall.1 hb
    have h3 := mem_product_iff_forall.1 height_affine_pair_le
    refine ⟨a, haJ, ha, (Finset.sum_congr rfl fun i _ => ?_).trans ((sum_inv_sq_le _ ()).symm.trans (congrFun
        e ()))⟩
    have pri_105 : F.p {k | x k = R - (i : ℕ)} (b i) = 0 := F.char_cast_eq_zero (hb' i) (by tiles)
    have h1 : (a + b) i ∈ bounded_aeval_of_common_denominator (F.E ({k | (R : ℤ) - (i : ℕ) ≤ x k} ∩ {k | x k ≤ (R : ℤ) - (i : ℕ)}))
        := by
      rw [F.intersection_maps_to_infimum]
      exact ⟨Submodule.add_mem _ (ha i) (complexity_bound_mono (F.bound_mono_right (by intro k hk; tiles)) (hb' i)), h3 i⟩
    rw [← F.projection_eq_self_of_subset h1 (B := {k | x k = R - (i : ℕ)}) (by tiles), Pi.add_apply, map_add, pri_105,
        add_zero]
  · rintro ⟨s, h_le_3003, hs, rfl⟩
    have hq : ∀ i : Fin (2 * R + 1), F.p {k | x k = R - (i : ℕ)} (s i) ∈ bounded_aeval_of_common_denominator (F.E {k | (R : ℤ) - (i :
        ℕ) ≤ x k}) :=
      fun i => complexity_bound_mono (F.bound_mono_right (by intro k hk; tiles)) (F.projection_mem_bound _ _)
    refine int_102.Sub.variable_pow_eq_sum_iff_map.2 ⟨fun i => F.p {k | x k = R - (i : ℕ)} (s i), ⟨int_102.Sub.mem_adjoin_inv_iff_mul_pow_mem.2 ⟨s, ⟨h_le_3003,
      mem_product_iff_forall.2 hs⟩, _, mem_product_iff_forall.2 fun i => ?_, add_sub_cancel s _⟩, mem_product_iff_forall.2 fun i =>
        complexity_bound_mono (F.bound_mono_right (by intro k hk; tiles)) (F.projection_mem_bound _ _)⟩, funext fun u => sum_inv_sq_le _ u⟩
    refine F.mem_of_projection_zero_of_diff_subset (Submodule.sub_mem _ (hq i) (hs i)) (B := {k | x k = R - (i : ℕ)})
        ?_ (by tiles)
    simp only [map_sub, F.projection_projection_eq_inter, Set.inter_self, sub_self]
theorem reindexed_fiber_mem {R : ℕ} {J : M.Sub (Fin (2 * R + 1))} {h : I → ℤ} (blo_104 : ∀ m, J.UniformTestBounds (F.p {k | h
    k = m})) :
    F.reindexed_fiber_set h (F.central_projection x R J) := by
  intro m w hw
  obtain ⟨s, h_le_3003, hs, rfl⟩ := integer_level_mass_decomposition.1 hw
  refine integer_level_mass_decomposition.2 ⟨fun i => F.p {k | h k = m} (s i), blo_104 m s h_le_3003, fun i => F.projection_mem_of_inter_subset (hs i) (by
      tiles), ?_⟩
  simp only [map_sum, F.projection_projection_eq_inter, Set.inter_comm]
theorem valuation_le_of_det_ne_zero {R : ℕ} (hx : ∀ k, |x k| ≤ R) (X : SaturatedSiegelFamilyData M) {γ : Matrix (Fin 2) (Fin 2) K} (hγ :
    γ.det ≠ 0) :
    val (F.central_projection x R (X.exists_glued_residue_data γ _)) ≤ X.exi_111 := by
  obtain ⟨c, hR, hc⟩ := F.differential_cover_transform hx
  subst hR
  rw [← F.val_transfer (-x)]
  refine (Con_101.val_mono (F.transfer_bound_of_fiber_sums fun n z hz hz' => ?_)).trans (SaturatedSiegelFamilyData.multiplier_eq_minor_criterion hγ X c).le
  obtain ⟨s, h_le_3003, hs, rfl⟩ := integer_level_mass_decomposition.1 hz
  by_cases hn : -(c.R : ℤ) ≤ n ∧ n ≤ c.R
  swap
  · rw [Set.eq_empty_of_forall_notMem (s := {k | (-x) k = n}) fun k hk => hn ?_, F.prob_empty_1]
    · exact Submodule.zero_mem _
    · have := abs_le.1 (hx k); simp only [Set.mem_ofPred_eq, Pi.neg_apply] at hk; omega
  set j : Fin (2 * c.R + 1) := ⟨(c.R + n).toNat, by omega⟩ with h_loc_22285
  have hj : ((j : ℕ) : ℤ) = c.R + n := by simp only [h_loc_22285]; omega
  have comp : ∀ (i : Fin (2 * c.R + 1)) (A : Set I), (∀ k ∈ A, x k = c.R - (i : ℕ)) →
      F.p A (∑ i' : Fin (2 * c.R + 1), F.p {k | x k = c.R - (i' : ℕ)} (s i')) = F.p A (s i) := by
    intro i A hA
    rw [map_sum, Finset.sum_eq_single i (fun i' _ hi' => F.char_cast_eq_zero (F.projection_mem_bound _ _) fun k hk hk' =>
        hi' (Fin.ext (by have := hA k hk'; simp only [Set.mem_ofPred_eq] at hk; omega))) (by simp),
            F.projection_projection_eq_inter]
    exact F.projection_congr_on (F.mem_filtered_space_iff.2 (F.projection_univ _)) fun k _ => ⟨fun h => h.1, fun h => ⟨h, hA k h⟩⟩
  rw [comp j _ fun k hk => by simp only [Set.mem_ofPred_eq, Pi.neg_apply] at hk; omega]
  rw [F.projection_congr_on (F.mem_filtered_space_iff.2 (F.projection_univ (s j))) (B' := {k | x k = c.R - (j : ℕ)}) fun k _ => by
    simp only [Set.mem_ofPred_eq, Pi.neg_apply]; omega]
  refine complexity_bound_mono (le_iSup (fun j : Fin (2 * c.R + 1) => X.one_le_valuation_of_integral_ratios γ c.z c.R j ⊓ c.z'.step (j - c.R)) j)
    ((hc.exists_simultaneous_residue_approximation X γ j).2 ⟨s, h_le_3003, fun i => ?_, rfl⟩)
  split_ifs with hij
  · have h0 : F.p {k | x k = c.R - (i : ℕ)}
        (∑ i' : Fin (2 * c.R + 1), F.p {k | x k = c.R - (i' : ℕ)} (s i')) = 0 :=
      F.char_cast_eq_zero hz' fun k hk hk' => by
        simp only [Set.mem_ofPred_eq, Pi.neg_apply] at hk hk'; omega
    rw [comp i {k | x k = c.R - (i : ℕ)} fun k hk => hk] at h0
    exact F.mem_of_projection_zero_of_diff_subset (hs i) h0 (by tiles)
  · simpa using hs i
theorem pullback_matrix_action {R : ℕ} (hx : ∀ k, |x k| ≤ R) (X : SaturatedSiegelFamilyData M) (Λ : ThresholdIndexedPath K) (s₀ : OnePoint K)
    {w : I → ℤ} (hw : ∀ k, 0 ≤ w k ∧ w k < Λ.q) {c : weighted_atlas_transform.CoreHypotheses M}
    (hc : F.SubmoduleLimitModel c fun k => Λ.q * x k + w k) :
    (X.pull Λ).matrix_action_value (projective_point_matrix s₀) c =
      F.transfer_invariant_valuation_predicate (-x) (F.transfer_invariant_valuation_predicate w (F.central_projection x R (X.exists_glued_residue_data (projective_point_matrix (Λ.up 1 s₀)) _))) := by
  have hq := Λ.q_pos
  have dif_105 : ∀ t : OnePoint K, (projective_point_matrix t).det ≠ 0 := fun t => by
    rw [det_projective_point_matrix]; exact one_ne_zero
  have hy : ∀ k, |Λ.q * x k + w k| ≤ ((Λ.q * R + (Λ.q - 1) : ℕ) : ℤ) := fun k => by
    have h1 := abs_le.1 (hx k)
    have h2 := hw k
    have h3 : (Λ.q : ℤ) * -R ≤ Λ.q * x k := mul_le_mul_of_nonneg_left h1.1 (by positivity)
    have h4 : (Λ.q : ℤ) * x k ≤ Λ.q * R := mul_le_mul_of_nonneg_left h1.2 (by positivity)
    rw [abs_le]; push_cast [Nat.cast_sub (show 1 ≤ Λ.q from hq)]; constructor <;> nlinarith
  obtain ⟨c', hR', hc'⟩ := F.differential_cover_transform hy
  obtain ⟨hz, hz'⟩ := hc.eq hc'
  rw [← SaturatedSiegelFamilyData.matrix_action_shift_invariant (dif_105 s₀) (X.pull Λ) c (dif_105 s₀) (a := 1) (by simp) c' 0 (by rw [hz,
      Int.cast_zero, Mri_100.scalar_action_zero])
    (by rw [hz', Int.cast_zero, neg_zero, Mri_100.scalar_action_zero])]
  refine Con_101.eq_of_le_of_val_ge ?_ ?_
  swap
  · rw [F.val_transfer, F.val_transfer]
    refine (valuation_le_of_det_ne_zero hx X (dif_105 _)).trans (le_of_eq ?_)
    rw [← (SaturatedSiegelFamilyData.pull_invariants_and_degree X Λ).1]
    exact (SaturatedSiegelFamilyData.multiplier_eq_minor_criterion (dif_105 s₀) (X.pull Λ) c').symm
  refine iSup_le fun j => le_of_test_set_subset fun v wed_100 => ?_
  obtain ⟨s, h_le_3003, hs, rfl⟩ := (hc'.exists_simultaneous_residue_approximation (X.pull Λ) (projective_point_matrix s₀) j).1 wed_100
  rw [SaturatedSiegelFamilyData.pull_projective_point_eq] at h_le_3003
  have h_loc_23055 : ((c'.R : ℕ) : ℤ) = Λ.q * R + Λ.q - 1 := by
    rw [hR']; push_cast [Nat.cast_sub (show 1 ≤ Λ.q from hq)]; ring
  obtain ⟨exi_122, ρ', h_loc_17569, hj⟩ : ∃ exi_122 ρ', ρ' < Λ.q ∧ (j : ℕ) = Λ.q * exi_122 + ρ' :=
    ⟨_, _, Nat.mod_lt _ hq, (Nat.div_add_mod _ _).symm⟩
  have field_tower_polynomial_criterion : ∀ k, (Λ.q : ℤ) * x k + w k = (c'.R : ℤ) - (j : ℕ) ↔
      x k = R - exi_122 ∧ w k = Λ.q - 1 - ρ' := by
    intro k
    have e : (c'.R : ℤ) - (j : ℕ) = Λ.q * ((R : ℤ) - exi_122) + (Λ.q - 1 - ρ') := by
      rw [h_loc_23055, hj]; push_cast; ring
    rw [e]
    have h1 := mul_add_le_iff_lex (r := Λ.q) (a := (R : ℤ) - exi_122) (u := Λ.q - 1 - ρ') (x := x k) (w := w k)
      (by omega) (by omega) (hw k).1 (hw k).2
    have h2 := mul_add_le_iff_lex (r := Λ.q) (a := x k) (u := w k) (x := (R : ℤ) - exi_122) (w := Λ.q - 1 - ρ')
      (hw k).1 (hw k).2.le (by omega) (by omega)
    constructor
    · intro h; have := h1.1 h.symm.le; have := h2.1 h.le; omega
    · rintro ⟨h, h'⟩; rw [h, h']
  by_cases hb : exi_122 < 2 * R + 1
  swap
  · rw [F.char_cast_eq_zero (F.mem_filtered_space_iff.2 (F.projection_univ (s j))) fun k _ hk => ?_]
    · exact Submodule.zero_mem _
    · have := (field_tower_polynomial_criterion k).1 hk; have := abs_le.1 (hx k); omega
  let reindex_sigma_of_admissible : Fin (2 * R + 1) → Fin (2 * c'.R + 1) := fun b => ⟨Λ.q * b + ρ', by
    have hb' : ((b : ℕ) : ℤ) ≤ 2 * R := by omega
    have h1 : ((Λ.q * b + ρ' : ℕ) : ℤ) < 2 * (c'.R : ℤ) + 1 := by
      have h0 : (0 : ℤ) ≤ Λ.q := by positivity
      push_cast; rw [h_loc_23055]; nlinarith [mul_le_mul_of_nonneg_left hb' h0]
    exact_mod_cast h1⟩
  have hix : ∀ b, ((reindex_sigma_of_admissible b : Fin _) : ℕ) = Λ.q * b + ρ' := fun b => rfl
  have hlt : ∀ b : Fin (2 * R + 1), (reindex_sigma_of_admissible b : ℕ) < (j : ℕ) ↔ (b : ℕ) < exi_122 := fun b => by
    rw [hix, hj]; constructor <;> intro h <;> nlinarith
  have ht := invariant_pull_reindex X (dif_105 _) h_loc_17569 (m := 2 * R + 1) (by
    have h1 : ((Λ.q * (2 * R + 1) + ρ' : ℕ) : ℤ) < (2 * c'.R + 1 : ℕ) + Λ.q := by
      push_cast; rw [h_loc_23055]; nlinarith
    exact_mod_cast h1) h_le_3003 reindex_sigma_of_admissible hix
  have tendsto_centered_value_log : ∀ (b : Fin (2 * R + 1)) k, k ∈ {k | (c'.R : ℤ) - ((reindex_sigma_of_admissible b : ℕ) : ℤ) +
      (if (reindex_sigma_of_admissible b : ℕ) < (j : ℕ) then 1 else 0) ≤ Λ.q * x k + w k} →
      (R : ℤ) - (b : ℕ) ≤ x k ∧
        (x k = R - (b : ℕ) → (Λ.q - 1 - ρ' : ℤ) + (if (b : ℕ) < exi_122 then 1 else 0) ≤ w k) := by
    intro b k hk
    simp only [Set.mem_ofPred_eq, hlt] at hk
    have e : (c'.R : ℤ) - ((reindex_sigma_of_admissible b : ℕ) : ℤ) = Λ.q * ((R : ℤ) - (b : ℕ)) + (Λ.q - 1 - ρ') := by
      rw [h_loc_23055, hix]; push_cast; ring
    rw [e, add_assoc] at hk
    have hwk := hw k
    split_ifs at hk ⊢
    · have := (mul_add_le_iff_lex (r := Λ.q) (a := (R : ℤ) - (b : ℕ)) (u := Λ.q - 1 - ρ' + 1)
        (x := x k) (w := w k) (by omega) (by omega) hwk.1 hwk.2).1 hk
      omega
    · have := (mul_add_le_iff_lex (r := Λ.q) (a := (R : ℤ) - (b : ℕ)) (u := Λ.q - 1 - ρ' + 0)
        (x := x k) (w := w k) (by omega) (by omega) hwk.1 hwk.2).1 hk
      omega
  set u := ∑ b : Fin (2 * R + 1), F.p {k | x k = R - (b : ℕ)} (s (reindex_sigma_of_admissible b)) with h_arg_6372
  have hu : u ∈ bounded_aeval_of_common_denominator (F.central_projection x R (X.exists_glued_residue_data (projective_point_matrix (Λ.up 1 s₀)) (2 * R + 1))) :=
    integer_level_mass_decomposition.2 ⟨fun b => s (reindex_sigma_of_admissible b), ht, fun b => complexity_bound_mono (F.bound_mono_right fun k hk => (tendsto_centered_value_log b k hk).1)
      (hs (reindex_sigma_of_admissible b)), rfl⟩
  have hu1 : u ∈ bounded_aeval_of_common_denominator (F.E {k | (Λ.q - 1 - ρ' : ℤ) ≤ w k}) :=
    Submodule.sum_mem _ fun b _ => F.projection_mem_of_inter_subset (hs (reindex_sigma_of_admissible b)) fun k hk hk' => by
      have := (tendsto_centered_value_log b k hk).2 hk'
      simp only [Set.mem_ofPred_eq]
      split_ifs at this <;> omega
  have hu2 : F.p {k | w k = Λ.q - 1 - ρ'} u ∈ bounded_aeval_of_common_denominator (F.E {k | -((R : ℤ) - exi_122) ≤ (-x) k}) := by
    rw [h_arg_6372, map_sum]
    refine Submodule.sum_mem _ fun b _ => ?_
    rw [F.projection_projection_eq_inter]
    refine F.projection_mem_of_inter_subset (hs (reindex_sigma_of_admissible b)) fun k hk hk' => ?_
    obtain ⟨h1, h2⟩ := hk'
    have := (tendsto_centered_value_log b k hk).2 h2
    simp only [Set.mem_ofPred_eq, Pi.neg_apply] at h1 h2 ⊢
    split_ifs at this <;> omega
  have hfin := projection_mem_transfer (f := -x) (n := -((R : ℤ) - exi_122)) 
    (projection_mem_transfer (f := w) (n := Λ.q - 1 - ρ') hu hu1) hu2
  convert hfin using 1
  rw [h_arg_6372, map_sum, map_sum, Finset.sum_eq_single ⟨exi_122, hb⟩ (fun b _ hb' => ?_) (by simp)]
  · rw [F.projection_projection_eq_inter, F.projection_projection_eq_inter, show reindex_sigma_of_admissible ⟨exi_122, hb⟩ = j from Fin.ext (by rw [hix]; exact hj.symm)]
    refine F.projection_congr_on (F.mem_filtered_space_iff.2 (F.projection_univ _)) fun k _ => ?_
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Pi.neg_apply]
    rw [field_tower_polynomial_criterion k]
    constructor <;> intro h <;> omega
  · rw [F.projection_projection_eq_inter, F.projection_projection_eq_inter, F.char_cast_eq_zero (F.mem_filtered_space_iff.2 (F.projection_univ _)) fun k _ hk => ?_]
    obtain ⟨⟨h1, -⟩, h3⟩ := hk
    simp only [Set.mem_ofPred_eq, Pi.neg_apply] at h1 h3
    exact hb' (Fin.ext (by simp only; omega))
end OrthogonalIdempotentDecomposition_1
end Ari_102.PrimeLocalAnalysis.global_valuation_bound
