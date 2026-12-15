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
    s ∈ (deriv_eq_sum_of_weighted_sum A).1 ↔ ∀ j, s j ∈ bounded_aeval_of_common_denominator (A j) := mem_coordinate_product_iff A s
theorem mem_coordinate_image_iff_1 {n : ℕ} (j : Fin n) {S : M.Sub (Fin n)} {y : M.W} :
    y ∈ bounded_aeval_of_common_denominator (S.map (exists_geometric_bound_of_generators K n j)) ↔ ∃ s ∈ S.1, s j = y := by
  have e : ∀ s : Fin n → M.W, arithmeticAction_1 M.W (exists_geometric_bound_of_generators K n j) s = fun _ => s j := fun s =>
    Ari_102.matrix_action_eq_reindex (fun _ => j) (exists_geometric_bound_of_generators K n j) (fun _ => ite_eq_left rfl)
      (fun _ _ h => ite_eq_right fun e => h (Fin.ext e)) s
  simp only [mem_unit_submodule_iff, int_102.Sub.variable_pow_eq_sum_iff_map, e]
  exact exists_congr fun s => and_congr_right fun _ => ⟨fun h => congrFun h (), fun h => funext fun _ => h⟩

theorem glued_residue_uniform_bounds (X : SaturatedSiegelFamilyData M) {u : M.toint_102.admissible_endomorphisms} (hu : u * u = u) (hX : ∀ e, (X.b e).UniformTestBounds u.1)
    (γ : Matrix (Fin 2) (Fin 2) K) (q : ℕ) : (X.exists_glued_residue_data γ q).UniformTestBounds u.1 := by
  refine (int_102.Sub.split_submodule_iff_uniform_test_bounds hu _).1 (le_antisymm (iSup_le fun e => ?_) (sup_le inf_le_left inf_le_left))
  have st : (((X.b e).exi_108 (symmetric_power_matrix γ e)).map (trunc K q e)).UniformTestBounds u.1 := by
    rintro _ ⟨s, hs, rfl⟩
    exact ⟨_, int_102.Sub.mem_matrix_preimage_iff.2 (int_102.arithmetic_action_map u.1 _ s ▸ hX e _ hs), int_102.arithmetic_action_map u.1 _ s⟩
  have le : ((X.b e).exi_108 (symmetric_power_matrix γ e)).map (trunc K q e) ≤ X.exists_glued_residue_data γ q :=
    le_iSup (fun e => ((X.b e).exi_108 (symmetric_power_matrix γ e)).map (trunc K q e)) e
  exact ((int_102.Sub.split_submodule_iff_uniform_test_bounds hu _).2 st).le.trans (sup_le_sup (inf_le_inf_right _ le) (inf_le_inf_right _ le))

theorem invariant_pull_reindex (X : SaturatedSiegelFamilyData M) {γ : Matrix (Fin 2) (Fin 2) K} (hγ : γ.det ≠ 0) {r ρ n m : ℕ} (hρ : ρ < r)
    (hm : r * m + ρ < n + r) {s : Fin n → M.W} (hs : s ∈ (Inv_100.pull r (X.exists_glued_residue_data γ) n).1) (reindex_sigma_of_admissible : Fin m → Fin n)
    (hix : ∀ b, (reindex_sigma_of_admissible b : ℕ) = r * b + ρ) : (fun b => s (reindex_sigma_of_admissible b)) ∈ (X.exists_glued_residue_data γ m).1 := by
  have hr : 0 < r := by omega
  have hL : m ≤ (n + r - 1 - ρ) / r := (Nat.le_div_iff_mul_le hr).2 (by rw [mul_comm]; omega)
  have lt : ∀ b : Fin ((n + r - 1 - ρ) / r), r * b + ρ < n := fun b => by
    have := (Nat.le_div_iff_mul_le hr).1 (Nat.succ_le_of_lt b.2)
    rw [Nat.succ_mul, mul_comm] at this
    omega
  have h₁ := int_102.Sub.mem_matrix_preimage_iff.1 ((iInf_le (fun ρ : Fin r => (X.exists_glued_residue_data γ _).exi_108 (exists_independent_subfamily_span_eq K r ρ n)) ⟨ρ, hρ⟩ :) hs)
  rw [Ari_102.matrix_action_eq_reindex (fun b => (⟨_, lt b⟩ : Fin n)) (exists_independent_subfamily_span_eq K r ρ n) (fun _ => ite_eq_left rfl)
    fun _ _ h => ite_eq_right fun e => h (Fin.ext e)] at h₁
  rw [← X.map_trunc_residue_data hγ hL]
  refine ⟨_, h₁, ?_⟩
  rw [Ari_102.matrix_action_eq_reindex (Fin.castLE hL) (trunc K _ _) (fun _ => ite_eq_left rfl)
    fun _ _ h => ite_eq_right fun e => h (Fin.ext e.symm)]
  exact funext fun b => congrArg s (Fin.ext (hix b).symm)

theorem mul_add_le_iff_lex {r a u x w : ℤ} (hu : 0 ≤ u) (hu' : u ≤ r) (hw : 0 ≤ w) (hw' : w < r) :
    r * a + u ≤ r * x + w ↔ a < x ∨ a = x ∧ u ≤ w := by
  rcases lt_trichotomy a x with h | rfl | h
  · exact iff_of_true (by nlinarith) (.inl h)
  · simp
  · exact iff_of_false (by nlinarith) (by omega)

namespace OrthogonalIdempotentDecomposition_1
variable {F : OrthogonalIdempotentDecomposition_1 M I} {x : I → ℤ}
theorem SubmoduleLimitModel.exists_simultaneous_residue_approximation {c : weighted_atlas_transform.CoreHypotheses M} {f : I → ℤ} (hc : F.SubmoduleLimitModel c f) (X : SaturatedSiegelFamilyData M) (γ : Matrix (Fin 2) (Fin 2) K)
    (j : Fin (2 * c.R + 1)) {y : M.W} : y ∈ bounded_aeval_of_common_denominator (X.one_le_valuation_of_integral_ratios γ c.z c.R j ⊓ c.z'.step (j - c.R)) ↔
      ∃ s ∈ (X.exists_glued_residue_data γ (2 * c.R + 1)).1, (∀ i : Fin (2 * c.R + 1),
        s i ∈ bounded_aeval_of_common_denominator (F.E {k | (c.R : ℤ) - (i : ℕ) + (if (i : ℕ) < j then 1 else 0) ≤ f k})) ∧
        F.p {k | f k = c.R - (j : ℕ)} (s j) = y := by
  have e₁ : ∀ i : Fin (2 * c.R + 1), c.z.step (c.R - i + if (i : ℕ) < j then 1 else 0) =
      F.E {k | (c.R : ℤ) - (i : ℕ) + (if (i : ℕ) < j then 1 else 0) ≤ f k} := fun i => by
    rw [← hc.con_101]; congr 1; split_ifs <;> simp
  have e₂ : c.z.step (c.R - j + 1) = F.E {k | (c.R : ℤ) - (j : ℕ) + 1 ≤ f k} := by rw [← hc.con_101]; simp
  have e₃ : c.z'.step (j - c.R) = F.E {k | f k ≤ (c.R : ℤ) - (j : ℕ)} := by rw [← hc.step_neg_eq_sublevel]; simp
  simp only [SaturatedSiegelFamilyData.one_le_valuation_of_integral_ratios, e₁, e₂, e₃, mem_inf_iff_2, exists_add_bounded_eval, mem_coordinate_image_iff_1]
  constructor
  · rintro ⟨⟨_, ⟨s, ⟨hs, hs'⟩, rfl⟩, v, wed_100, e⟩, hy⟩
    have hj := mem_product_iff_forall.1 hs' j
    rw [ite_eq_right (lt_irrefl _)] at hj
    refine ⟨s, hs, mem_product_iff_forall.1 hs', ?_⟩
    rw [← F.mem_filtered_space_iff.1 hy, ← e, map_add, char_cast_eq_zero wed_100 (B := {k | f k ≤ c.R - (j : ℕ)}) (by tiles), add_zero]
    exact projection_congr_on hj (by tiles)
  · rintro ⟨s, hs, hs', rfl⟩
    have hj := hs' j
    rw [ite_eq_right (lt_irrefl _)] at hj
    refine ⟨⟨s j, ⟨s, ⟨hs, mem_product_iff_forall.2 hs'⟩, rfl⟩, -F.p (Set.univ ∩ {k | f k = c.R - (j : ℕ)}ᶜ) (s j),
      Submodule.neg_mem _ (projection_mem_of_inter_subset hj (by tiles)), ?_⟩, projection_mem_of_inter_subset hj (by tiles)⟩
    have := F.prob_inter_add_inter_compl Set.univ {k | f k = c.R - (j : ℕ)} (s j)
    rw [Set.univ_inter, projection_univ] at this
    exact add_neg_eq_iff_eq_add.2 this.symm

variable (F x) in
def central_projection (R : ℕ) (J : M.Sub (Fin (2 * R + 1))) : M.Sub Unit :=
  (((J ⊓ deriv_eq_sum_of_weighted_sum fun i : Fin (2 * R + 1) => F.E {k | (R : ℤ) - (i : ℕ) ≤ x k}) ⊔
    deriv_eq_sum_of_weighted_sum fun i : Fin (2 * R + 1) => F.E {k | (R : ℤ) - (i : ℕ) < x k}) ⊓
    deriv_eq_sum_of_weighted_sum fun i : Fin (2 * R + 1) => F.E {k | x k ≤ (R : ℤ) - (i : ℕ)}).map fun _ _ => 1
theorem integer_level_mass_decomposition {R : ℕ} {J : M.Sub (Fin (2 * R + 1))} {y : M.W} : y ∈ bounded_aeval_of_common_denominator (F.central_projection x R J) ↔
    ∃ s ∈ J.1, (∀ i : Fin (2 * R + 1), s i ∈ bounded_aeval_of_common_denominator (F.E {k | (R : ℤ) - (i : ℕ) ≤ x k})) ∧
      ∑ i : Fin (2 * R + 1), F.p {k | x k = R - (i : ℕ)} (s i) = y := by
  constructor
  · rintro ⟨t, ⟨ht, ht'⟩, e⟩
    obtain ⟨s, ⟨hs, hs'⟩, v, wed_100, rfl⟩ := int_102.Sub.mem_adjoin_inv_iff_mul_pow_mem.1 ht
    refine ⟨s, hs, mem_product_iff_forall.1 hs', Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (congrFun e ())⟩
    rw [one_smul, ← F.mem_filtered_space_iff.1 (mem_product_iff_forall.1 ht' i), Pi.add_apply, map_add,
      char_cast_eq_zero (mem_product_iff_forall.1 wed_100 i) (B := {k | x k ≤ R - (i : ℕ)}) (by tiles), add_zero]
    exact projection_congr_on (mem_product_iff_forall.1 hs' i) (by tiles)
  · rintro ⟨s, hs, hs', rfl⟩
    refine ⟨fun i => F.p {k | x k = R - (i : ℕ)} (s i), ⟨int_102.Sub.mem_adjoin_inv_iff_mul_pow_mem.2 ⟨s, ⟨hs, mem_product_iff_forall.2 hs'⟩,
      fun i => -F.p (Set.univ ∩ {k | x k = R - (i : ℕ)}ᶜ) (s i), mem_product_iff_forall.2 fun i =>
        Submodule.neg_mem _ (projection_mem_of_inter_subset (hs' i) (by tiles)), funext fun i => ?_⟩,
      mem_product_iff_forall.2 fun i => projection_mem_of_inter_subset (hs' i) (by tiles)⟩, funext fun _ => ?_⟩
    swap
    · exact (binary_map_apply_eq_sum _ _ _).trans (Finset.sum_congr rfl fun _ _ => one_smul _ _)
    have := F.prob_inter_add_inter_compl Set.univ {k | x k = R - (i : ℕ)} (s i)
    rw [Set.univ_inter, projection_univ] at this
    exact add_neg_eq_iff_eq_add.2 this.symm
theorem reindexed_fiber_mem {R : ℕ} {J : M.Sub (Fin (2 * R + 1))} {h : I → ℤ} (blo_104 : ∀ m, J.UniformTestBounds (F.p {k | h k = m})) :
    F.reindexed_fiber_set h (F.central_projection x R J) := by
  intro m _ hw
  obtain ⟨s, hs, hs', rfl⟩ := integer_level_mass_decomposition.1 hw
  refine integer_level_mass_decomposition.2 ⟨_, blo_104 m s hs, fun i => projection_mem_of_inter_subset (hs' i) fun _ hk _ => hk, ?_⟩
  simp only [map_sum, projection_projection_eq_inter, Set.inter_comm]

theorem valuation_le_of_det_ne_zero {R : ℕ} (hx : ∀ k, |x k| ≤ R) (X : SaturatedSiegelFamilyData M) {γ : Matrix (Fin 2) (Fin 2) K} (hγ : γ.det ≠ 0) :
    val (F.central_projection x R (X.exists_glued_residue_data γ _)) ≤ X.exi_111 := by
  obtain ⟨c, rfl, hc⟩ := F.differential_cover_transform hx
  rw [← SaturatedSiegelFamilyData.multiplier_eq_minor_criterion hγ X c, ← F.val_transfer (-x)]
  refine Con_101.val_mono (transfer_bound_of_fiber_sums fun n _ hz hz' => ?_)
  obtain ⟨s, hs, hs', rfl⟩ := integer_level_mass_decomposition.1 hz
  have comp : ∀ i : Fin (2 * c.R + 1), F.p {k | x k = c.R - (i : ℕ)}
      (∑ i : Fin (2 * c.R + 1), F.p {k | x k = c.R - (i : ℕ)} (s i)) = F.p {k | x k = c.R - (i : ℕ)} (s i) := by
    intro i
    rw [map_sum, Finset.sum_eq_single i (fun l _ hl => char_cast_eq_zero (F.projection_mem_bound _ _) ?_) (by simp), projection_projection_eq_inter, Set.inter_self]
    have := Fin.val_ne_of_ne hl
    tiles
  by_cases hn : |n| ≤ c.R
  · have hn' := abs_le.1 hn
    let j : Fin (2 * c.R + 1) := ⟨(n + c.R).toNat, by omega⟩
    have hj : ((j : ℕ) : ℤ) = n + c.R := Int.toNat_of_nonneg (by omega)
    refine complexity_bound_mono (le_iSup _ j) ((hc.exists_simultaneous_residue_approximation X γ j).2 ⟨s, hs, fun i => ?_, ?_⟩)
    · split_ifs with hi
      · exact mem_of_projection_zero_of_diff_subset (hs' i) ((comp i).symm.trans (char_cast_eq_zero hz' (by tiles))) (by tiles)
      · simpa using hs' i
    · exact (comp j).symm.trans (projection_congr_on hz' (by tiles))
  · rw [char_cast_eq_zero hz' (B := {k | (-x) k = n}) fun k _ hk => hn (by rw [← show -x k = n from hk, abs_neg]; exact hx k)]
    exact Submodule.zero_mem _

theorem pullback_matrix_action {R : ℕ} (hx : ∀ k, |x k| ≤ R) (X : SaturatedSiegelFamilyData M) (Λ : ThresholdIndexedPath K) (s₀ : OnePoint K) {w : I → ℤ}
    (hw : ∀ k, 0 ≤ w k ∧ w k < Λ.q) {c : weighted_atlas_transform.CoreHypotheses M} (hc : F.SubmoduleLimitModel c fun k => Λ.q * x k + w k) :
    (X.pull Λ).matrix_action_value (projective_point_matrix s₀) c = F.transfer_invariant_valuation_predicate (-x) (F.transfer_invariant_valuation_predicate w (F.central_projection x R (X.exists_glued_residue_data (projective_point_matrix (Λ.up 1 s₀)) _))) := by
  have det : ∀ s : OnePoint K, (projective_point_matrix s).det ≠ 0 := fun s => by rw [det_projective_point_matrix]; exact one_ne_zero
  obtain ⟨r, hr⟩ : ∃ r, Λ.q = r + 1 := Nat.exists_eq_succ_of_ne_zero Λ.q_pos.ne'
  obtain ⟨d, hR, hd⟩ := F.differential_cover_transform (f := fun k => Λ.q * x k + w k) (R := Λ.q * R + r) fun k => by
    have h₁ := abs_le.1 (hx k)
    have h₂ := hw k
    rw [hr] at h₂ ⊢
    push_cast at h₂ ⊢
    exact abs_le.2 ⟨by nlinarith, by nlinarith⟩
  rw [SaturatedSiegelFamilyData.matrix_action_shift_invariant (det s₀) _ d (det s₀) (one_smul K _).symm c 0 (by simpa using (hd.eq hc).1)
    (by simpa using (hd.eq hc).2)]
  refine Con_101.eq_of_le_of_val_ge (iSup_le fun j => le_of_test_set_subset fun y hy => ?_) ?_
  swap
  · rw [val_transfer, val_transfer, Fin_101.val_eq_ratio_multiplier ((X.pull Λ).matrix_action_value _ _), SaturatedSiegelFamilyData.multiplier_eq_minor_criterion (det s₀), (X.pull_invariants_and_degree Λ).1]
    exact valuation_le_of_det_ne_zero hx X (det _)
  obtain ⟨s, hs, hs', rfl⟩ := (hd.exists_simultaneous_residue_approximation _ _ j).1 hy
  obtain ⟨b₀, ρ, hρ, hj⟩ : ∃ b₀ ρ : ℕ, ρ < Λ.q ∧ (j : ℕ) = Λ.q * b₀ + ρ :=
    ⟨j / Λ.q, j % Λ.q, Nat.mod_lt _ Λ.q_pos, (Nat.div_add_mod _ _).symm⟩
  obtain ⟨u, hu⟩ : ∃ u : ℤ, u = r - ρ := ⟨_, rfl⟩
  have norm_kronecker_eq_mul : ∀ b : ℕ, (d.R : ℤ) - (Λ.q * b + ρ : ℕ) = Λ.q * (R - b) + u := fun b => by rw [hR, hu]; push_cast; ring
  have lex : ∀ (a v : ℤ) k, u ≤ v → v ≤ u + 1 → (Λ.q * a + v ≤ Λ.q * x k + w k ↔ a < x k ∨ a = x k ∧ v ≤ w k) :=
    fun a v k h h' => mul_add_le_iff_lex (by omega) (by omega) (hw k).1 (hw k).2
  have top : {k | Λ.q * x k + w k = d.R - (j : ℕ)} = {k | x k = R - b₀ ∧ w k = u} := Set.ext fun k => by
    have h₁ := lex (R - b₀) u k le_rfl (by omega)
    have h₂ := lex (R - b₀) (u + 1) k (by omega) le_rfl
    simp only [Set.mem_ofPred_eq, hj, norm_kronecker_eq_mul]
    omega
  rw [top]
  by_cases hb : b₀ < 2 * R + 1
  swap
  · rw [char_cast_eq_zero (F.mem_filtered_space_iff.2 (F.projection_univ _)) (B := {k | x k = R - b₀ ∧ w k = u}) fun k _ hk => by
      have := abs_le.1 (hx k)
      have := hk.1
      omega]
    exact Submodule.zero_mem _
  have lt : ∀ b : Fin (2 * R + 1), Λ.q * b + ρ < 2 * d.R + 1 := fun b => by
    have := Nat.mul_le_mul_left Λ.q (Nat.le_of_lt_succ b.2)
    rw [hR]; nlinarith
  let reindex_sigma_of_admissible : Fin (2 * R + 1) → Fin (2 * d.R + 1) := fun b => ⟨_, lt b⟩
  have hf : ∀ b : Fin (2 * R + 1), s (reindex_sigma_of_admissible b) ∈ bounded_aeval_of_common_denominator (F.E {k | (R : ℤ) - (b : ℕ) < x k ∨
      (R : ℤ) - (b : ℕ) = x k ∧ u + (if (b : ℕ) < b₀ then 1 else 0) ≤ w k}) := fun b => by
    refine complexity_bound_mono (bound_mono_right fun k hk => (lex _ _ k (by split_ifs <;> omega) (by split_ifs <;> omega)).1 ?_) (hs' (reindex_sigma_of_admissible b))
    have e : (reindex_sigma_of_admissible b : ℕ) < j ↔ (b : ℕ) < b₀ := by
      rw [hj, add_lt_add_iff_right]; exact Nat.mul_lt_mul_left Λ.q_pos
    simpa only [Set.mem_ofPred_eq, e, reindex_sigma_of_admissible, norm_kronecker_eq_mul, add_assoc] using hk
  rw [SaturatedSiegelFamilyData.pull_projective_point_eq] at hs
  have blo_104 := invariant_pull_reindex X (det _) hρ (m := 2 * R + 1) (by rw [hR]; nlinarith) hs reindex_sigma_of_admissible fun _ => rfl
  have h₁ := projection_mem_transfer (f := w) (n := u)
    ((integer_level_mass_decomposition (x := x)).2 ⟨_, blo_104, fun b => complexity_bound_mono (bound_mono_right (by intro; tiles)) (hf b), rfl⟩)
    (Submodule.sum_mem _ fun b _ => projection_mem_of_inter_subset (hf b) (by split_ifs <;> tiles))
  have h₂ := projection_mem_transfer (f := -x) (n := -(R - b₀)) h₁ (by
    rw [map_sum]
    exact Submodule.sum_mem _ fun b _ => by rw [projection_projection_eq_inter]; exact projection_mem_of_inter_subset (hf b) (by split_ifs <;> tiles))
  rw [map_sum, map_sum, Finset.sum_eq_single ⟨b₀, hb⟩ (fun b _ hb' => ?_) (by simp), projection_projection_eq_inter, projection_projection_eq_inter] at h₂
  · rw [show j = reindex_sigma_of_admissible ⟨b₀, hb⟩ from Fin.ext hj]
    rwa [projection_congr_on (F.mem_filtered_space_iff.2 (F.projection_univ _)) (B := _ ∩ _ ∩ _) (B' := {k | x k = R - b₀ ∧ w k = u})] at h₂
    tiles
  · have : (b : ℕ) ≠ b₀ := fun e => hb' (Fin.ext e)
    rw [projection_projection_eq_inter, projection_projection_eq_inter]
    exact char_cast_eq_zero (hf b) (by tiles)
end OrthogonalIdempotentDecomposition_1
end Ari_102.PrimeLocalAnalysis.global_valuation_bound
