module

public import P.PairedIntegralsEqDiagonal_M76592
public import P.ExistsResidueSpecialization_M70545
import P.UniformCriterionIffCongruent_M12953

@[expose] public section

open Finset Filter Topology MeasureTheory
noncomputable section
namespace Ari_102.FiniteConfigurations.MatrixIntegration
variable {I : Finset indexed_three_by_three_matrix}

theorem residue_bound_top (I : Finset indexed_three_by_three_matrix) : exists_uniform_residue_bound I (⊤ : RelationTerm indexed_three_by_three_matrix) = 0 := by
  unfold exists_uniform_residue_bound
  exact expect_eq_zero fun a _ => by simp [Setoid.top_def]

open Classical in
private theorem relation_fiber_density_pos (Y : RelationTerm indexed_three_by_three_matrix) (a : HomogeneousAdditionLaw I) :
    (0 : ℝ) < dens (univ.filter fun b : HomogeneousAdditionLaw I => Y (exists_countable_compatible_extension I a) (exists_countable_compatible_extension I b)) := by
  exact_mod_cast Nonempty.dens_pos ⟨a, mem_filter.2 ⟨mem_univ _, Y.iseqv.refl _⟩⟩

private theorem residue_extension_agrees (ω : local_residue_space indexed_three_by_three_matrix) : exists_integral_tuple_of_valuation_bound I ω (exists_countable_compatible_extension I fun n => ω n) :=
  coefficient_order_condition.invariant_pair_approximation_iff.2 fun n hn => by simp [exists_countable_compatible_extension, hn]

theorem strict_anti_residue_bound {Y Y' : RelationTerm indexed_three_by_three_matrix} (hY : Y.power_series_evaluation_condition I) (h : Y < Y') : exists_uniform_residue_bound I Y' < exists_uniform_residue_bound I Y := by
  classical
  obtain ⟨hle, hn⟩ := lt_iff_le_not_ge.1 h
  obtain ⟨ω, ω', h1, h2⟩ : ∃ ω ω', Y' ω ω' ∧ ¬ Y ω ω' := by
    by_contra! H
    exact hn fun a b hab => H a b hab
  have F : ∀ {ω}, Y' ω (exists_countable_compatible_extension I fun n => ω n) := (hY.trans hle) (residue_extension_agrees _)
  have sub (a : HomogeneousAdditionLaw I) : (univ.filter fun b : HomogeneousAdditionLaw I => Y (exists_countable_compatible_extension I a) (exists_countable_compatible_extension I b)) ⊆
      univ.filter fun b => Y' (exists_countable_compatible_extension I a) (exists_countable_compatible_extension I b) :=
    fun b hb => mem_filter.2 ⟨mem_univ _, hle (mem_filter.1 hb).2⟩
  have is_semisimple_ad_of_commuting := (ssubset_iff_of_subset (sub fun n => ω n)).2 ⟨fun n => ω' n,
    mem_filter.2 ⟨mem_univ _, Y'.iseqv.trans (Y'.iseqv.symm F) (Y'.iseqv.trans h1 F)⟩,
    fun hb => h2 <| Y.iseqv.trans (hY (residue_extension_agrees ω)) <|
      Y.iseqv.trans (mem_filter.1 hb).2 (Y.iseqv.symm (hY (residue_extension_agrees ω')))⟩
  unfold exists_uniform_residue_bound
  exact expect_lt_expect (fun a _ => neg_le_neg (Real.log_le_log (relation_fiber_density_pos Y a)
    (by exact_mod_cast dens_le_dens (sub a)))) ⟨fun n => ω n, mem_univ _, neg_lt_neg
    (Real.log_lt_log (relation_fiber_density_pos Y _) (by exact_mod_cast dens_lt_dens is_semisimple_ad_of_commuting))⟩

private theorem con_101 {a b k : ℝ} {f : ℝ → ℝ} (hab : a ≤ b) (hf : ∀ h ∈ Set.Ioc a b, f h = k) :
    IntervalIntegrable f volume a b ∧ ∫ h in a..b, f h = k * (b - a) := by
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2
    ((integrableOn_const (C := k) measure_Ioc_lt_top.ne).congr_fun (fun h hh => (hf h hh).symm)
      measurableSet_Ioc), ?_⟩
  rw [intervalIntegral.integral_congr_ae (g := fun _ => k) (.of_forall fun h hh =>
    hf h (by rwa [Set.uIoc_of_le hab] at hh)), intervalIntegral.integral_const, smul_eq_mul,
    mul_comm]

theorem integral_eq_sum_of_piecewise_const {q : ℕ} (E : Fin (q + 1) → ℝ) (hE : Antitone E) (f : ℝ → ℝ)
    (c : Fin q → ℝ) (hf : ∀ i : Fin q, ∀ h ∈ Set.Ioc (E i.succ) (E i.castSucc), f h = c i) :
    ∫ h in E (Fin.last q)..E 0, f h = ∑ i, c i * (E i.castSucc - E i.succ) := by
  suffices ∀ q (E : Fin (q + 1) → ℝ), Antitone E → ∀ c : Fin q → ℝ,
      (∀ i : Fin q, ∀ h ∈ Set.Ioc (E i.succ) (E i.castSucc), f h = c i) →
      IntervalIntegrable f volume (E (Fin.last q)) (E 0) ∧
        ∫ h in E (Fin.last q)..E 0, f h = ∑ i, c i * (E i.castSucc - E i.succ) from
    (this q E hE c hf).2
  intro q
  induction q with
  | zero =>
    intro E _ c _
    exact ⟨.refl, by rw [Fin.sum_univ_zero]; exact intervalIntegral.integral_same⟩
  | succ q ih =>
    intro E hE c hf
    obtain ⟨ist_101, h1⟩ := ih (E ∘ Fin.succ) (hE.comp_monotone (Fin.strictMono_succ.monotone))
      (c ∘ Fin.succ) fun i h hh => hf i.succ h
        (by simpa only [Function.comp_apply, Fin.succ_castSucc] using hh)
    obtain ⟨i0, h0⟩ := con_101 (hE (Fin.castSucc_lt_succ (i := (0 : Fin (q + 1)))).le) (hf 0)
    simp only [Function.comp_apply, Fin.succ_last, Nat.succ_eq_add_one, Fin.castSucc_zero]
      at ist_101 h1 i0 h0
    refine ⟨ist_101.trans i0, ?_⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals ist_101 i0, h1, h0, Fin.sum_univ_succ]
    simp only [Fin.castSucc_zero, Fin.succ_castSucc]
    ring

structure RelationChain (I : Finset indexed_three_by_three_matrix) where
  q : ℕ
  Y : Fin (q + 1) → RelationTerm indexed_three_by_three_matrix
  mono : StrictMono Y
  bot : Y 0 = exists_integral_tuple_of_valuation_bound I
  top : Y (Fin.last q) = ⊤

theorem exists_relation_chain_containing {S : Set (RelationTerm indexed_three_by_three_matrix)} (hS : S.Finite) (hc : IsChain (· ≤ ·) S)
    (hI : ∀ Y ∈ S, RelationTerm.power_series_evaluation_condition Y I) : ∃ c : RelationChain I, ∀ Y ∈ S, ∃ m, c.Y m = Y := by
  classical
  have hT := (hS.insert ⊤).insert (exists_integral_tuple_of_valuation_bound I)
  have lo : ∀ Y ∈ insert (exists_integral_tuple_of_valuation_bound I) (insert ⊤ S), exists_integral_tuple_of_valuation_bound I ≤ Y := by
    rintro Y (rfl | rfl | hY)
    exacts [le_rfl, le_top, hI Y hY]
  have ch : IsChain (· ≤ ·) (insert (exists_integral_tuple_of_valuation_bound I) (insert ⊤ S)) :=
    (hc.insert fun _ _ _ => .inr le_top).insert fun b hb _ => .inl (lo b (.inr hb))
  let F := hT.toFinset
  let _ : LinearOrder F := { (inferInstance : PartialOrder F) with
    le_total := fun a b => ch.total (hT.mem_toFinset.1 a.2) (hT.mem_toFinset.1 b.2)
    toDecidableLE := Classical.decRel _ }
  have mem {Y} (h : Y ∈ insert (exists_integral_tuple_of_valuation_bound I) (insert ⊤ S)) : Y ∈ F := hT.mem_toFinset.2 h
  obtain ⟨q, hq⟩ : ∃ q, Fintype.card F = q + 1 :=
    ⟨_, (Nat.succ_pred_eq_of_pos (Fintype.card_pos_iff.2 ⟨⟨_, mem (.inl rfl)⟩⟩)).symm⟩
  let e := monoEquivOfFin F hq
  refine ⟨⟨q, fun m => (e m).1, Subtype.strictMono_coe _ |>.comp e.strictMono, ?_, ?_⟩,
    fun Y hY => ⟨e.symm ⟨Y, mem (.inr (.inr hY))⟩, by simp⟩⟩
  · exact le_antisymm ((e.monotone (Fin.zero_le _)).trans_eq
      (e.apply_symm_apply ⟨_, mem (.inl rfl)⟩)) (lo _ (hT.mem_toFinset.1 (e 0).2))
  · exact le_antisymm le_top
      ((e.apply_symm_apply ⟨⊤, mem (.inr (.inl rfl))⟩).symm.trans_le (e.monotone (Fin.le_last _)))

namespace RelationChain
variable (c : RelationChain I)

theorem on (m : Fin (c.q + 1)) : (c.Y m).power_series_evaluation_condition I := by
  rw [RelationTerm.power_series_evaluation_condition, ← c.bot]
  exact c.mono.monotone (Fin.zero_le m)

def e (i : Fin c.q) : ℝ := exists_uniform_residue_bound I (c.Y i.castSucc) - exists_uniform_residue_bound I (c.Y i.succ)

theorem residue_bound_strictly_decreasing : StrictAnti fun m => exists_uniform_residue_bound I (c.Y m) :=
  fun _ _ h => strict_anti_residue_bound (c.on _) (c.mono h)

theorem ramification_index_pos (i : Fin c.q) : 0 < c.e i :=
  sub_pos.2 (c.residue_bound_strictly_decreasing (Fin.castSucc_lt_succ (i := i)))

structure ThresholdIndexedPath (x : configuration_space indexed_three_by_three_matrix) (ξ : Fin c.q → ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ ξ i
  eq : ∀ t, 0 < t → ∃ m, x t = c.Y m ∧ ∀ i : Fin c.q, m ≤ i.castSucc ↔ t ≤ ξ i

variable {c} {x x' : configuration_space indexed_three_by_three_matrix} {ξ coordinate_values : Fin c.q → ℝ}

private theorem annulus_bound_eq_value (hx : configuration_constraint I x) {t : ℝ} (ht : 0 < t) : x.relative_differential_annulus_bound I t = x t :=
  sup_eq_left.2 (hx.2.pos t ht)

private theorem annulus_bound_of_nonpos (hx : configuration_constraint I x) {t : ℝ} (ht : t ≤ 0) : x.relative_differential_annulus_bound I t = exists_integral_tuple_of_valuation_bound I := by
  rw [configuration_space.relative_differential_annulus_bound, hx.1.2 t ht, bot_sup_eq]

theorem exists_coordinate_representatives_1 (hx : configuration_constraint I x) (h : ∀ t, ∃ m, c.Y m = x.relative_differential_annulus_bound I t) : ∃ ξ, c.ThresholdIndexedPath x ξ := by
  obtain ⟨t₀, ht₀⟩ := hx.2.high
  have zero (i : Fin c.q) : (0 : ℝ) ∈ {t | x t ≤ c.Y i.castSucc} :=
    (hx.1.2 0 le_rfl).trans_le bot_le
  have bdd (i : Fin c.q) : BddAbove {t | x t ≤ c.Y i.castSucc} := by
    refine ⟨t₀, fun t (ht : x t ≤ _) => le_of_not_gt fun hlt => ?_⟩
    have h1 := (hx.2.mono hlt.le).trans ht
    rw [ht₀, ← c.top] at h1
    exact (c.mono (Fin.castSucc_lt_last i)).not_ge h1
  refine ⟨fun i => sSup {t | x t ≤ c.Y i.castSucc}, fun i => le_csSup (bdd i) (zero i),
    fun t ht => ?_⟩
  obtain ⟨m, hm⟩ := h t
  rw [annulus_bound_eq_value hx ht] at hm
  refine ⟨m, hm.symm, fun i => ⟨fun hmi => le_csSup (bdd i) ?_, fun hti => ?_⟩⟩
  · exact hm.symm.trans_le (c.mono.monotone hmi)
  by_contra hmi
  obtain ⟨ε, hε, hl⟩ := hx.2.left t
  obtain ⟨s, hs : x s ≤ _, polynomial_criterion_of_level_bounds⟩ :=
    exists_lt_of_lt_csSup ⟨0, zero i⟩ ((sub_lt_self t hε).trans_le hti)
  have : x t ≤ c.Y i.castSucc := by
    rcases le_or_gt t s with h1 | h1
    · exact (hx.2.mono h1).trans hs
    · exact (hl s ⟨polynomial_criterion_of_level_bounds, h1.le⟩).symm.trans_le hs
  exact (c.mono (not_le.1 hmi)).not_ge (hm.trans_le this)

theorem zero_backward_orbit : c.ThresholdIndexedPath configuration_space.exists_bounded_local_ideal_expansion 0 :=
  ⟨fun _ => le_rfl, fun t ht => ⟨Fin.last _, by simp [configuration_space.exists_bounded_local_ideal_expansion, configuration_space.F, ht.not_ge, c.top],
    fun i => by simp [(Fin.castSucc_lt_last i).not_ge, ht.not_ge]⟩⟩

theorem ThresholdIndexedPath.configuration_condition_transform (h : c.ThresholdIndexedPath x ξ) {y : ℝ} (hy : 0 ≤ y) : c.ThresholdIndexedPath (configuration_condition_transform x y) (y • ξ) := by
  rcases hy.eq_or_lt with rfl | hy
  · simpa [FiniteConfigurations.configuration_condition_transform] using zero_backward_orbit
  refine ⟨fun i => mul_nonneg hy.le (h.nonneg i), fun t ht => ?_⟩
  obtain ⟨m, hm, hi⟩ := h.eq (t / y) (div_pos ht hy)
  exact ⟨m, by simp [FiniteConfigurations.configuration_condition_transform, hy.not_ge, configuration_space.eval_weighted_homogeneous_scale, hm], fun i => by
    rw [hi, div_le_iff₀' hy]; rfl⟩

theorem ThresholdIndexedPath.hom_congruence_of_trace_nondegenerate (h : c.ThresholdIndexedPath x ξ) (hx : configuration_constraint I x) (i : Fin c.q) {s : ℝ}
    (hs : s ∈ Set.Ioc (exists_uniform_residue_bound I (c.Y i.succ)) (exists_uniform_residue_bound I (c.Y i.castSucc))) : x.hom_congruence_of_trace_nondegenerate I s = ξ i := by
  have key (m) : s ≤ exists_uniform_residue_bound I (c.Y m) ↔ m ≤ i.castSucc := by
    refine ⟨fun hm => not_lt.1 fun H => ?_, fun hm => hs.2.trans (c.residue_bound_strictly_decreasing.antitone hm)⟩
    exact (hs.1.trans_le hm).not_ge (c.residue_bound_strictly_decreasing.antitone (Fin.castSucc_lt_iff_succ_le.1 H))
  have : {t | s ≤ exists_uniform_residue_bound I (x.relative_differential_annulus_bound I t)} = Set.Iic (ξ i) := by
    ext t
    rcases le_or_gt t 0 with ht | ht
    · simp [annulus_bound_of_nonpos hx ht, ← c.bot, key, ht.trans (h.nonneg i)]
    · obtain ⟨m, hm, hi⟩ := h.eq t ht
      simp [annulus_bound_eq_value hx ht, hm, key, hi]
  rw [configuration_space.hom_congruence_of_trace_nondegenerate, this, csSup_Iic]

theorem ThresholdIndexedPath.pairing_eq_weighted_sum (h : c.ThresholdIndexedPath x ξ) (h' : c.ThresholdIndexedPath x' coordinate_values) (hx : configuration_constraint I x) (hx' : configuration_constraint I x') :
    configuration_space.pairing_eq_weighted_sum I x x' = ∑ i, ξ i * coordinate_values i * c.e i := by
  have := integral_eq_sum_of_piecewise_const (fun m => exists_uniform_residue_bound I (c.Y m)) c.residue_bound_strictly_decreasing.antitone
    (fun s => x.hom_congruence_of_trace_nondegenerate I s * x'.hom_congruence_of_trace_nondegenerate I s) (fun i => ξ i * coordinate_values i)
    fun i s hs => by rw [h.hom_congruence_of_trace_nondegenerate hx i hs, h'.hom_congruence_of_trace_nondegenerate hx' i hs]
  simp only [c.top, c.bot, residue_bound_top] at this
  exact this

private theorem fin_le_of_cast_succ_le {n : ℕ} (a b : Fin (n + 1))
    (H : ∀ i : Fin n, b ≤ i.castSucc → a ≤ i.castSucc) : a ≤ b := by
  rcases Fin.eq_castSucc_or_eq_last b with ⟨j, rfl⟩ | rfl
  exacts [H j le_rfl, Fin.le_last a]

open Classical in
theorem ThresholdIndexedPath.level_condition_positive_image (h : c.ThresholdIndexedPath x ξ) : configuration_level_condition x ((univ.image ξ).filter (0 < ·)) := by
  refine ⟨fun e he => (mem_filter.1 he).2, fun s t hs hst hE => ?_⟩
  obtain ⟨m, hm, hi⟩ := h.eq s hs
  obtain ⟨m', hm', hi'⟩ := h.eq t (hs.trans_le hst)
  have iff (i : Fin c.q) : m ≤ i.castSucc ↔ m' ≤ i.castSucc := by
    rw [hi, hi']
    exact ⟨fun hsi => (hE _ (mem_filter.2 ⟨mem_image_of_mem _ (mem_univ i),
      hs.trans_le hsi⟩)).resolve_left hsi.not_gt, hst.trans⟩
  rw [hm, hm', le_antisymm (fin_le_of_cast_succ_le _ _ fun i => (iff i).2)
    (fin_le_of_cast_succ_le _ _ fun i => (iff i).1)]

theorem ThresholdIndexedPath.positive_coordinate_mem_levels (h : c.ThresholdIndexedPath x ξ) {E : Finset ℝ} (hE : configuration_level_condition x E) {i : Fin c.q}
    (hi : 0 < ξ i) : ξ i ∈ E := by
  by_contra hn
  have ev : ∀ᶠ t in 𝓝[>] ξ i, ξ i < t ∧ ∀ e ∈ E, e < ξ i ∨ t ≤ e := by
    refine (eventually_mem_nhdsWithin (a := ξ i) (s := Set.Ioi _)).and
      ((eventually_all_finset E).2 fun e he => ?_)
    rcases lt_or_gt_of_ne (ne_of_mem_of_not_mem he hn) with hl | hl
    · exact .of_forall fun _ => .inl hl
    · exact (eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds hl)).mono
        fun _ => .inr
  obtain ⟨t, ht, h_mem_58⟩ := ev.exists
  obtain ⟨m, hm, hmi⟩ := h.eq _ hi
  obtain ⟨m', hm', h_exists_85⟩ := h.eq t (hi.trans ht)
  have := hE.2 _ _ hi ht.le h_mem_58
  rw [hm, hm'] at this
  exact ht.not_ge ((h_exists_85 i).1 (c.mono.injective this ▸ (hmi i).2 le_rfl))

end RelationChain

theorem exists_backward_orbit_pair {x x' : configuration_space indexed_three_by_three_matrix} (hx : configuration_constraint I x) (hx' : configuration_constraint I x')
    (hc : configuration_space.agree_on_finset I x x') :
    ∃ (c : RelationChain I) (ξ coordinate_values : Fin c.q → ℝ), c.ThresholdIndexedPath x ξ ∧ c.ThresholdIndexedPath x' coordinate_values := by
  have mono {z : configuration_space indexed_three_by_three_matrix} (hz : configuration_constraint I z) : Monotone (z.relative_differential_annulus_bound I) :=
    fun _ _ hst => sup_le_sup_right (hz.2.mono hst) _
  have fin {z : configuration_space indexed_three_by_three_matrix} (hz : configuration_constraint I z) : (Set.range (z.relative_differential_annulus_bound I)).Finite :=
    (hz.2.finite.image (· ⊔ exists_integral_tuple_of_valuation_bound I)).subset (Set.range_subset_iff.2 fun t => ⟨z t, ⟨t, rfl⟩, rfl⟩)
  obtain ⟨c, h_mem_621⟩ := exists_relation_chain_containing (S := Set.range (x.relative_differential_annulus_bound I) ∪ Set.range (x'.relative_differential_annulus_bound I))
    ((fin hx).union (fin hx'))
    (by
      rintro _ (⟨s, rfl⟩ | ⟨s, rfl⟩) _ (⟨t, rfl⟩ | ⟨t, rfl⟩) -
      · exact (le_total s t).imp (fun h => mono hx h) (fun h => mono hx h)
      · exact hc.2.2 s t
      · exact (hc.2.2 t s).symm
      · exact (le_total s t).imp (fun h => mono hx' h) (fun h => mono hx' h))
    (by rintro _ (⟨t, rfl⟩ | ⟨t, rfl⟩) <;> exact le_sup_right)
  obtain ⟨ξ, h⟩ := RelationChain.exists_coordinate_representatives_1 hx fun t => h_mem_621 _ (.inl ⟨t, rfl⟩)
  obtain ⟨coordinate_values, h'⟩ := RelationChain.exists_coordinate_representatives_1 hx' fun t => h_mem_621 _ (.inr ⟨t, rfl⟩)
  exact ⟨c, ξ, coordinate_values, h, h'⟩

end Ari_102.FiniteConfigurations.MatrixIntegration
