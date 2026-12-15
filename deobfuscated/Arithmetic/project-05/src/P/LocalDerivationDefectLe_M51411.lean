module

public import P.AnalyticLocalSection_M81784

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.global_valuation_bound
open MetricCone weighted_atlas_transform
variable {K : Type} [Field K] {M : Fin_101.{0} K} {I : Type} [Fintype I]

def eq_zero_of_grid_vanishing (Q θ : ℝ) : Set ℝ := {t | ∃ v : ℤ, Q * t + θ = v}
theorem finite_grid_inter_interval {Q : ℝ} (hQ : 0 < Q) (θ a b : ℝ) : (eq_zero_of_grid_vanishing Q θ ∩ Set.Icc a b).Finite := by
  refine ((Set.finite_Icc ⌈Q * a + θ⌉ ⌊Q * b + θ⌋).image fun v : ℤ => (v - θ) / Q).subset ?_
  rintro t ⟨⟨v, wed_100⟩, h₁, h₂⟩
  refine ⟨v, ⟨Int.ceil_le.2 ?_, Int.le_floor.2 ?_⟩, ?_⟩
  · rw [← wed_100]; gcongr
  · rw [← wed_100]; gcongr
  · simp only [← wed_100]; field_simp; ring

theorem exists_small_sum_step_differences (y : M.F) (G : Finset ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, δ ≤ 1 ∧ ∑ t ∈ G, (val (y.step (t - δ)) - val (y.step t)) ≤ η := by
  have one : ∀ t, Tendsto (fun δ => val (y.step (t - δ)) - val (y.step t)) (𝓝[>] 0) (𝓝 0) := fun t => by
    refine tendsto_order.2 ⟨fun a ha => eventually_mem_nhdsWithin.mono fun δ hδ => ha.trans_le
      (sub_nonneg.2 (Con_101.val_mono (y.anti (sub_le_self t (le_of_lt hδ))))), fun ε hε => ?_⟩
    have analytic_matrix_criterion_1 := CompleteValuedLattice.is_glb_val_iinf (a := fun b : Set.Iio t => y.step b)
      (Antitone.directed_ge fun _ _ h => y.anti h)
    rw [iInf_subtype'', ← y.left] at analytic_matrix_criterion_1
    obtain ⟨_, ⟨b, rfl⟩, -, hb⟩ := analytic_matrix_criterion_1.exists_between (lt_add_of_pos_right _ hε)
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 b.2)] with δ hδ
    linarith [Con_101.val_mono (y.anti (show b.1 ≤ t - δ by linarith [hδ.2]))]
  have := (tendsto_finsetSum G fun t _ => one t).eventually_le_const (by simpa using hη)
  obtain ⟨δ, h, h'⟩ := (this.and (Ioc_mem_nhdsGT one_pos)).exists
  exact ⟨δ, h'.1, h'.2, h⟩

theorem OrthogonalIdempotentDecomposition_1.val_projection_iunion_le_sum (F : OrthogonalIdempotentDecomposition_1 M I) {J : Type} (G : Finset J) (A : J → Set I) :
    val (F.E {k | ∃ t ∈ G, k ∈ A t}) ≤ ∑ t ∈ G, val (F.E (A t)) := by
  classical
  induction G using Finset.induction_on with
  | empty => rw [F.subspace_eq_bot_of_empty (by simp), CompleteValuedLattice.val_bot, Finset.sum_empty]
  | insert t G ht ih =>
    rw [Finset.sum_insert ht]
    refine le_trans (le_of_eq ?_) ((F.val_projection_union_le _ _).trans (add_le_add le_rfl ih))
    congr 2
    ext k
    simp

def AnalyticLocalSection.rank_preserving_evaluation_bound {e : weighted_atlas_transform.CoreHypotheses M} {α α' : M.F} {ϱ : ℕ} {Γ : Set ℝ} (C : AnalyticLocalSection e α α' ϱ Γ I) (Γ₀ : Set ℝ) (δ : ℝ) :
    Set I := {k | ∃ t ∈ Γ₀, t - δ ≤ C.a k ∧ C.a k < t}
theorem exists_uniform_section_delta (α α' : M.F) (ϱ : ℕ) {Γ₀ : Set ℝ} (h₀ : (Γ₀ ∩ Set.Icc (-ϱ : ℝ) (ϱ + 1)).Finite) {η : ℝ}
    (hη : 0 < η) : ∃ δ > 0, ∀ (e : weighted_atlas_transform.CoreHypotheses M) (Γ : Set ℝ) (I : Type) [Fintype I] (C : AnalyticLocalSection e α α' ϱ Γ I),
      Γ₀ ⊆ Γ → val (C.E (C.rank_preserving_evaluation_bound Γ₀ δ)) ≤ η := by
  obtain ⟨δ, hδ, prime_measure_eq_3, h⟩ := exists_small_sum_step_differences (α.prime_weight_bound_of_uniform_estimate ϱ) h₀.toFinset hη
  refine ⟨δ, hδ, fun e Γ I _ C hΓ => le_trans ?_ h⟩
  refine le_trans (Con_101.val_mono (OrthogonalIdempotentDecomposition_1.bound_mono_right ?_)) ((C.val_projection_iunion_le_sum h₀.toFinset
    fun t => {k | t - δ ≤ C.a k} ∩ {k | t ≤ C.a k}ᶜ).trans (Finset.sum_le_sum fun t ht => ?_))
  · rintro k ⟨t, ht, h₁, h₂⟩
    have := C.action_mem_domain k
    exact ⟨t, h₀.mem_toFinset.2 ⟨ht, by linarith [this.1], by linarith [this.2]⟩, h₁, h₂.not_ge⟩
  · rw [C.val_projection_diff_of_subset (A := {k | t - δ ≤ C.a k}) (B := {k | t ≤ C.a k}) fun k hk => (sub_le_self t hδ.le).trans hk,
      C.good t (hΓ (h₀.mem_toFinset.1 ht).1)]
    exact sub_le_sub_right (Con_101.val_mono (C.le _)) _

variable {p : ℕ} [Fact p.Prime] {α α' : M.F} (h : Mri_100.compatible_ring_filtrations α α')
theorem prime_pow_pos (p : ℕ) [Fact p.Prime] (j : ℕ) : (0 : ℝ) < p ^ j := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) j
theorem shifted_prime_weight_step (j : ℕ) {θ : ℝ} (hθ : θ ∈ Set.Ico (0 : ℝ) 1) (ϱ : ℕ) (u : ℤ) :
    (core_of_compatible_pair p h j θ ϱ).z.step u = (α.prime_weight_bound_of_uniform_estimate ϱ).step ((u - θ) / p ^ j) := by
  have hp := prime_pow_pos p j
  have hp' : (p : ℝ≥0) ^ j ≠ 0 := by exact_mod_cast hp.ne'
  rw [prime_power_smul_bounded, filtration_eq_self_of_bounded, Mri_100.rounded_filtration_step, Mri_100.truncated_filtration_step, Mri_100.truncated_filtration_step, Mri_100.shift_step, Mri_100.smul_step_bounds hp']
  simp only [sub_zero, div_one, Int.ceil_intCast, one_mul, zero_add, NNReal.coe_natCast, NNReal.coe_pow,
    div_le_iff₀ hp]
  have key : ∀ v : ℤ, (u - θ ≤ v ↔ (u : ℝ) ≤ v) := fun v =>
    ⟨fun h => Int.cast_le.2 (Int.lt_add_one_iff.1 (by exact_mod_cast (by linarith [hθ.2] : (u : ℝ) < v + 1))),
      fun h => by linarith [hθ.1]⟩
  have e₁ := key (-(ϱ * p ^ j : ℕ))
  have e₂ := key (ϱ * p ^ j : ℕ)
  push_cast at e₁ e₂ ⊢
  simp only [neg_mul, e₁, e₂]

namespace AnalyticLocalSection
variable {e : weighted_atlas_transform.CoreHypotheses M} {ϱ : ℕ} {Γ : Set ℝ} (C : AnalyticLocalSection e α α' ϱ Γ I)
theorem limit_model_shifted_floor (h₁ : Mri_100.weighted_witt_matrix_condition e.z e.z' α) (h₂ : Mri_100.weighted_witt_matrix_condition e.z e.z' α') (j : ℕ) {θ : ℝ}
    (hθ : θ ∈ Set.Ico (0 : ℝ) 1) (hΓ : eq_zero_of_grid_vanishing (p ^ j) θ ⊆ Γ) :
    C.SubmoduleLimitModel (core_of_compatible_pair p h j θ ϱ) fun k => ⌊p ^ j * C.a k + θ⌋ := by
  have hp := prime_pow_pos p j
  refine C.submodule_limit_model_of_uniform_bounds (fun u => ?_)
    (C.der_100 _ (compatible_core_weighted_matrix h j θ ϱ e.adj_100 h₁ h₂).2 (compatible_pair_weight_estimate h j θ ϱ).2)
  rw [shifted_prime_weight_step h j hθ, ← C.good _ (hΓ ⟨u, by field_simp; ring⟩)]
  simp only [Int.le_floor, div_le_iff₀' hp, sub_le_iff_le_add]
theorem local_derivation_defect_le {S : M.Sub Unit} (hS : Mri_100.filtration_pair_compatible_1 e.z e.z' S) : C.reindexed_fiber_set C.m S := fun n =>
  uniform_test_bounds_transfer.1 (uniform_test_bounds_iff.2 (C.the_104 n S hS))
theorem diagonal_submodule_limit {c : weighted_atlas_transform.CoreHypotheses M} {cs : ℤ → weighted_atlas_transform.CoreHypotheses M} (hc : CutoffFiltrationCompatibility e c cs) {f : ℤ → I → ℤ}
    (hf : ∀ k, C.SubmoduleLimitModel (cs (C.m k)) (f (C.m k))) : C.SubmoduleLimitModel c fun k => f (C.m k) k := fun a =>
  ⟨C.projection_eq_of_fibrewise_eq (C.local_derivation_defect_le (hc.the_104.1 a)) (A := fun m => {k | a ≤ f m k}) fun k => by
      rw [C.compare_dominated_families, (hc.eq _ a).1, (hf k a).1],
    C.projection_eq_of_fibrewise_eq (C.local_derivation_defect_le (hc.the_104.2 a)) (A := fun m => {k | a ≤ -f m k}) fun k => by
      rw [C.compare_dominated_families, (hc.eq _ a).2, (hf k a).2]⟩
end AnalyticLocalSection

def filtered_sign_index (r : ℕ) (θ b : ℝ) : ℤ := min ⌊r * Int.fract b + θ⌋ (r - 1)
theorem floor_mul_add_eq_floor_fract_add (r : ℕ) (θ b : ℝ) : ⌊r * b + θ⌋ = r * ⌊b⌋ + ⌊r * Int.fract b + θ⌋ := by
  rw [← Int.floor_intCast_add]
  congr 1
  push_cast
  rw [← add_assoc, ← mul_add, Int.floor_add_fract]
theorem filtered_sign_index_bounds {r : ℕ} (hr : 0 < r) {θ : ℝ} (hθ : 0 ≤ θ) (b : ℝ) : 0 ≤ filtered_sign_index r θ b ∧ filtered_sign_index r θ b < r :=
  ⟨le_min (Int.floor_nonneg.2 (add_nonneg (mul_nonneg r.cast_nonneg (Int.fract_nonneg b)) hθ)) (by omega),
    (min_le_right _ _).trans_lt (by omega)⟩
theorem floor_mul_add_eq_filtered_index {r : ℕ} {θ b : ℝ} (h : r * Int.fract b + θ < r) : ⌊r * b + θ⌋ = r * ⌊b⌋ + filtered_sign_index r θ b := by
  have : ⌊r * Int.fract b + θ⌋ < r := Int.floor_lt.2 (by exact_mod_cast h)
  rw [floor_mul_add_eq_floor_fract_add, filtered_sign_index, min_eq_left (by omega)]
theorem floor_mul_eq_add_sign_index {r : ℕ} (hr : 0 < r) (b : ℝ) : ⌊r * b + 0⌋ = r * ⌊b⌋ + filtered_sign_index r 0 b :=
  floor_mul_add_eq_filtered_index (by rw [add_zero]; exact mul_lt_of_lt_one_right (Nat.cast_pos.2 hr) (Int.fract_lt_one b))
theorem exists_integer_crossing_of_sign_index_lt {r : ℕ} (hr : 0 < r) {θ b b' : ℝ} (h : filtered_sign_index r θ b < filtered_sign_index r θ b') :
    ∃ s, Int.fract b < s ∧ s ≤ Int.fract b' ∧ ∃ v : ℤ, r * s + θ = v := by
  have hr' : (0 : ℝ) < r := Nat.cast_pos.2 hr
  have h₁ : ⌊r * Int.fract b + θ⌋ < filtered_sign_index r θ b' := by unfold filtered_sign_index at h ⊢; omega
  have h₂ : filtered_sign_index r θ b' ≤ ⌊r * Int.fract b' + θ⌋ := min_le_left _ _
  refine ⟨(filtered_sign_index r θ b' - θ) / r, ?_, ?_, filtered_sign_index r θ b', by field_simp; ring⟩
  · rw [lt_div_iff₀' hr']; linarith [Int.floor_lt.1 h₁]
  · rw [div_le_iff₀' hr']; linarith [Int.le_floor.1 h₂]
theorem fract_lower_bound_of_sign_index_le {r : ℕ} (hr : 0 < r) {θ b b' : ℝ} (hθ : θ ∈ Set.Ico (0 : ℝ) 1)
    (h : filtered_sign_index r θ b' ≤ filtered_sign_index r θ b) : Int.fract b' - 2 / r ≤ Int.fract b := by
  have hr' : (0 : ℝ) < r := Nat.cast_pos.2 hr
  have h₁ := Int.le_floor.1 (h.trans (min_le_left _ _))
  have h₂ : r * Int.fract b' - 1 ≤ filtered_sign_index r θ b' := by
    rw [filtered_sign_index, Int.cast_min]
    refine le_min (by linarith [Int.lt_floor_add_one (r * Int.fract b' + θ), hθ.1]) ?_
    push_cast
    nlinarith [Int.fract_lt_one b']
  rw [sub_le_iff_le_add, ← mul_le_mul_iff_right₀ hr', mul_add, mul_div_cancel₀ _ hr'.ne']
  linarith [hθ.2]

namespace AnalyticLocalSection
variable {e : weighted_atlas_transform.CoreHypotheses M} {ϱ : ℕ} {Γ Γ₀ : Set ℝ} (C : AnalyticLocalSection e α α' ϱ Γ I) {N : ℝ} {δ : ℝ}
theorem mem_rank_bound_of_rounding (hN : 1 ≤ N) (hδ : 0 ≤ δ) {k : I} {s : ℝ} (h₁ : Int.fract (N * C.a k) < s)
    (h₂ : s - δ ≤ Int.fract (N * C.a k)) (h₃ : (⌊N * C.a k⌋ + s) / N ∈ Γ₀) : k ∈ C.rank_preserving_evaluation_bound Γ₀ δ := by
  have hN' : 0 < N := by linarith
  have := Int.floor_add_fract (N * C.a k)
  refine ⟨_, h₃, ?_, ?_⟩
  · rw [sub_le_iff_le_add, div_le_iff₀' hN']; nlinarith
  · rw [lt_div_iff₀' hN']; linarith
theorem multiplicity_eq_outside_exceptional_set (hN : 1 ≤ N) {r r' : ℕ} (hr : 0 < r) (hr' : 0 < r') {θ θ' : ℤ → ℝ}
    (h_loc_10794 : ∀ m, θ' m ∈ Set.Ico (0 : ℝ) 1) (hΓ : ∀ k, eq_zero_of_grid_vanishing (N * r) (θ (C.m k)) ⊆ Γ₀) (hδ : 2 / (r' : ℝ) ≤ δ) :
    ∀ k ∉ C.rank_preserving_evaluation_bound Γ₀ δ, ∀ l, C.m l = C.m k →
      filtered_sign_index r' (θ' (C.m l)) (N * C.a l) ≤ filtered_sign_index r' (θ' (C.m k)) (N * C.a k) →
      filtered_sign_index r (θ (C.m l)) (N * C.a l) ≤ filtered_sign_index r (θ (C.m k)) (N * C.a k) := by
  intro k hk l e h
  rw [e] at h ⊢
  refine not_lt.1 fun lt => hk ?_
  obtain ⟨s, h₁, h₂, v, wed_100⟩ := exists_integer_crossing_of_sign_index_lt hr lt
  refine C.mem_rank_bound_of_rounding hN (le_trans (by positivity) hδ) h₁ (by linarith [fract_lower_bound_of_sign_index_le hr' (h_loc_10794 _) h])
    (hΓ k ⟨r * ⌊N * C.a k⌋ + v, ?_⟩)
  have : N ≠ 0 := by positivity
  push_cast
  rw [← wed_100]; field_simp; ring
theorem floor_mul_add_eq_filtered_sign (hN : 1 ≤ N) {r : ℕ} (hr : 0 < r) {θ : ℝ} (hθ : θ ∈ Set.Ico (0 : ℝ) 1) (hΓ : eq_zero_of_grid_vanishing N 0 ⊆ Γ₀)
    (hδ : 2 / (r : ℝ) ≤ δ) {k : I} (hk : k ∉ C.rank_preserving_evaluation_bound Γ₀ δ) :
    ⌊r * (N * C.a k) + θ⌋ = r * ⌊N * C.a k⌋ + filtered_sign_index r θ (N * C.a k) := by
  refine floor_mul_add_eq_filtered_index (not_le.1 fun h => hk ?_)
  have hr' : (0 : ℝ) < r := Nat.cast_pos.2 hr
  refine C.mem_rank_bound_of_rounding hN (le_trans (by positivity) hδ) (Int.fract_lt_one _) ?_ (hΓ ⟨⌊N * C.a k⌋ + 1, ?_⟩)
  · rw [div_le_iff₀ hr'] at hδ
    nlinarith [hθ.2]
  · have : N ≠ 0 := by positivity
    push_cast; field_simp; ring
theorem abs_floor_prime_power_mul_le (f : ℕ) (k : I) : |⌊(p : ℝ) ^ f * C.a k⌋| ≤ (ϱ * p ^ f : ℕ) := by
  have hp := prime_pow_pos p f
  refine abs_le.2 ⟨Int.le_floor.2 ?_, Int.cast_le (R := ℝ).1 ((Int.floor_le _).trans ?_)⟩ <;> push_cast <;>
    nlinarith [(C.action_mem_domain k).1, (C.action_mem_domain k).2]
theorem floor_prime_power_shift (h₁ : Mri_100.weighted_witt_matrix_condition e.z e.z' α) (h₂ : Mri_100.weighted_witt_matrix_condition e.z e.z' α') (f i : ℕ)
    (hΓ : eq_zero_of_grid_vanishing (p ^ (f + i)) 0 ⊆ Γ) : C.SubmoduleLimitModel (core_of_compatible_pair p h (f + i) 0 ϱ) fun k =>
      (p ^ i : ℕ) * ⌊(p : ℝ) ^ f * C.a k⌋ + filtered_sign_index (p ^ i) 0 (p ^ f * C.a k) := by
  convert C.limit_model_shifted_floor h h₁ h₂ (f + i) ⟨le_rfl, one_pos⟩ hΓ using 2 with k
  rw [← floor_mul_eq_add_sign_index (pow_pos (Fact.out : p.Prime).pos i)]
  congr 1
  push_cast; ring
end AnalyticLocalSection
theorem eventually_two_div_prime_pow_le (p : ℕ) [Fact p.Prime] {δ : ℝ} (hδ : 0 < δ) : ∃ i₀, ∀ i ≥ i₀, 2 / ((p ^ i : ℕ) : ℝ) ≤ δ := by
  have hp : (1 : ℝ) < p := Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt
  have := ((tendsto_pow_atTop_atTop_of_one_lt hp).const_div_atTop 2).eventually_le_const hδ
  simpa using this
theorem prime_power_grid_subset (p f i : ℕ) : eq_zero_of_grid_vanishing (p ^ f) 0 ⊆ eq_zero_of_grid_vanishing (p ^ (f + i)) 0 := by
  rintro t ⟨v, wed_100⟩
  refine ⟨p ^ i * v, ?_⟩
  push_cast
  rw [← wed_100]; ring
end Ari_102.PrimeLocalAnalysis.global_valuation_bound
