module

public import P.PairedIntegralsEqDiagonal_M01175
import P.PrimeWeightBoundOfUniformEstimate_M54777

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
universe u
namespace Con_101
variable {L : Type*} [Lattice L] [Con_101 L]
theorem val_mono {a b : L} (h : a ≤ b) : val a ≤ val b := Con_101.strict.monotone h
theorem eq_of_le_of_val_ge {a b : L} (h : a ≤ b) (h' : val b ≤ val a) : a = b :=
  h.eq_of_not_lt fun hlt => absurd h' (not_le.mpr (Con_101.strict hlt))
private theorem scaled_sq_mul_pow_le_two_pow_size {x y z : L} (h : z ≤ x ⊓ y) : val (x ⊔ y) + val z ≤ val x + val y := by
  linarith [Con_101.sym_101 x y, val_mono h]
private theorem val_add_le_val_add_inf {x y w : L} (h : x ⊔ y ≤ w) : val x + val y ≤ val w + val (x ⊓ y) := by
  linarith [Con_101.sym_101 x y, val_mono h]
theorem valuation_lattice_modular : IsModularLattice L := by
  refine ⟨fun {x} y {z} hxz => ?_⟩
  refine (eq_of_le_of_val_ge (by order : x ⊔ y ⊓ z ≤ (x ⊔ y) ⊓ z) ?_).ge
  linarith [Con_101.sym_101 (x ⊔ y) z, Con_101.sym_101 x (y ⊓ z), Con_101.sym_101 x y,
    Con_101.sym_101 y z, val_mono (by order : x ⊓ (y ⊓ z) ≤ x ⊓ y),
    val_mono (by order : y ⊔ z ≤ x ⊔ y ⊔ z)]
instance (priority := 100) x_loc_13 : IsModularLattice L := valuation_lattice_modular
theorem rel_nonneg (a b : L) : 0 ≤ rel a b := by
  unfold rel; linarith [val_mono (inf_le_left : a ⊓ b ≤ a)]
theorem rel_eq_val_sup_sub (a b : L) : rel a b = val (a ⊔ b) - val b := by
  unfold rel; linarith [Con_101.sym_101 a b]
theorem ree_100 {a b : L} (h : a ≤ b) : rel a b = 0 := by
  unfold rel; rw [inf_eq_left.mpr h, sub_self]
theorem le_of_rel_nonpos {a b : L} (h : rel a b ≤ 0) : a ≤ b := by
  unfold rel at h
  exact inf_eq_left.mp (eq_of_le_of_val_ge inf_le_left (by linarith))
theorem rel_monotone_left {a a' : L} (h : a ≤ a') (b : L) : rel a b ≤ rel a' b := by
  rw [rel_eq_val_sup_sub, rel_eq_val_sup_sub]; linarith [val_mono (sup_le_sup_right h b)]
theorem rel_antitone_right_1 (a : L) {b b' : L} (h : b ≤ b') : rel a b' ≤ rel a b := by
  unfold rel; linarith [val_mono (inf_le_inf_left a h)]
theorem rel_inf_le_2 (a b c : L) : rel (a ⊓ c) (b ⊓ c) ≤ rel a b := by
  unfold rel
  linarith [val_add_le_val_add_inf (by order : (a ⊓ c) ⊔ (a ⊓ b) ≤ a),
    val_mono (by order : (a ⊓ c) ⊓ (a ⊓ b) ≤ (a ⊓ c) ⊓ (b ⊓ c))]
theorem rel_finset_sup_le_integral (a b c : L) : rel (a ⊔ c) (b ⊔ c) ≤ rel a b := by
  rw [rel_eq_val_sup_sub, rel_eq_val_sup_sub]
  linarith [scaled_sq_mul_pow_le_two_pow_size (by order : b ≤ (a ⊔ b) ⊓ (b ⊔ c)),
    val_mono (by order : (a ⊔ c) ⊔ (b ⊔ c) ≤ (a ⊔ b) ⊔ (b ⊔ c))]
theorem rel_triangle_1 (a b c : L) : rel a c ≤ rel a b + rel b c := by
  unfold rel
  linarith [val_add_le_val_add_inf (by order : (a ⊓ b) ⊔ (b ⊓ c) ≤ b),
    val_mono (by order : (a ⊓ b) ⊓ (b ⊓ c) ≤ a ⊓ c)]
theorem relation_join_bound (a a' b : L) : rel (a ⊔ a') b ≤ rel a b + rel a' b := by
  rw [rel_eq_val_sup_sub, rel_eq_val_sup_sub, rel_eq_val_sup_sub]
  linarith [scaled_sq_mul_pow_le_two_pow_size (by order : b ≤ (a ⊔ b) ⊓ (a' ⊔ b)),
    val_mono (by order : a ⊔ a' ⊔ b ≤ (a ⊔ b) ⊔ (a' ⊔ b))]
theorem rel_inf_le_add_1 (a b b' : L) : rel a (b ⊓ b') ≤ rel a b + rel a b' := by
  unfold rel
  linarith [val_add_le_val_add_inf (by order : (a ⊓ b) ⊔ (a ⊓ b') ≤ a),
    val_mono (by order : (a ⊓ b) ⊓ (a ⊓ b') ≤ a ⊓ (b ⊓ b'))]
theorem derivation_correction_formula (a b : L) : is_term_conditional_prod a b = rel a b + rel b a := by
  unfold is_term_conditional_prod rel; rw [inf_comm b a]; linarith [Con_101.sym_101 a b]
theorem controlled_product_nonneg_1 (a b : L) : 0 ≤ is_term_conditional_prod a b := by
  rw [derivation_correction_formula]; linarith [rel_nonneg a b, rel_nonneg b a]
theorem relative_value_eq_sub_of_le {a b : L} (h : a ≤ b) : is_term_conditional_prod a b = val b - val a := by
  unfold is_term_conditional_prod; rw [sup_eq_right.mpr h, inf_eq_left.mpr h]
theorem valuation_sub_eq_relative_difference (a b : L) : val a - val b = rel a b - rel b a := by
  unfold rel; rw [inf_comm b a]; ring
theorem abs_val_sub_le_controlled_product (a b : L) : |val a - val b| ≤ is_term_conditional_prod a b := by
  rw [abs_le, derivation_correction_formula, valuation_sub_eq_relative_difference]
  constructor <;> linarith [rel_nonneg a b, rel_nonneg b a]
theorem join_contraction (a b c : L) : is_term_conditional_prod (a ⊔ c) (b ⊔ c) ≤ is_term_conditional_prod a b := by
  rw [derivation_correction_formula, derivation_correction_formula]; linarith [rel_finset_sup_le_integral a b c, rel_finset_sup_le_integral b a c]
theorem controlled_product_inf_le_1 (a b c : L) : is_term_conditional_prod (a ⊓ c) (b ⊓ c) ≤ is_term_conditional_prod a b := by
  rw [derivation_correction_formula, derivation_correction_formula]; linarith [rel_inf_le_2 a b c, rel_inf_le_2 b a c]
theorem rel_map_le {L' : Type*} [Lattice L'] [Con_101 L'] {f : L → L'} (hf : Monotone f)
    (wed_100 : ∀ a, val (f a) = val a) (a b : L) : rel (f a) (f b) ≤ rel a b := by
  unfold rel
  linarith [wed_100 a, wed_100 (a ⊓ b), val_mono (le_inf (hf inf_le_left) (hf inf_le_right) :
    f (a ⊓ b) ≤ f a ⊓ f b)]
theorem controlled_product_le_of_monotone_val_preserving {L' : Type*} [Lattice L'] [Con_101 L'] {f : L → L'} (hf : Monotone f)
    (wed_100 : ∀ a, val (f a) = val a) (a b : L) : is_term_conditional_prod (f a) (f b) ≤ is_term_conditional_prod a b := by
  rw [derivation_correction_formula, derivation_correction_formula]; linarith [rel_map_le hf wed_100 a b, rel_map_le hf wed_100 b a]
theorem controlled_product_self (a : L) : is_term_conditional_prod a a = 0 := by simp [is_term_conditional_prod]
theorem controlled_product_with_indicator_comm (a b : L) : is_term_conditional_prod a b = is_term_conditional_prod b a := by unfold is_term_conditional_prod; rw [sup_comm, inf_comm]
theorem symm_rel_triangle (a b c : L) : is_term_conditional_prod a c ≤ is_term_conditional_prod a b + is_term_conditional_prod b c := by
  rw [derivation_correction_formula, derivation_correction_formula, derivation_correction_formula]; linarith [rel_triangle_1 a b c, rel_triangle_1 c b a]
theorem eq_of_rel_add_rel_eq_zero {a b : L} (h : is_term_conditional_prod a b = 0) : a = b := by
  rw [derivation_correction_formula] at h
  exact le_antisymm (le_of_rel_nonpos (by linarith [rel_nonneg b a]))
    (le_of_rel_nonpos (by linarith [rel_nonneg a b]))
@[reducible] def measure_metric : MetricSpace L where
  dist := is_term_conditional_prod
  dist_self := controlled_product_self
  dist_comm := controlled_product_with_indicator_comm
  dist_triangle := symm_rel_triangle
  eq_of_dist_eq_zero := fun h => eq_of_rel_add_rel_eq_zero h
private theorem rel_eq_val_sub {a b : L} (h : b ≤ a) : rel a b = val a - val b := by
  unfold rel; rw [inf_eq_right.mpr h]
private theorem rel_le_controlled_product (a b : L) : rel a b ≤ is_term_conditional_prod a b := by
  rw [derivation_correction_formula]; linarith [rel_nonneg b a]
private theorem limit_preserves_order {S : ℕ → L} {b c : L} (h_le_6888 : ∀ k, S k ≤ b)
    (wed_100 : Tendsto (fun k => val (S k)) atTop (𝓝 (val b))) (hc : ∀ k, S k ≤ c) : b ≤ c := by
  suffices h : ∀ k, val (S k) ≤ val b - rel b c from le_of_rel_nonpos (by linarith [le_of_tendsto' wed_100 h])
  exact fun k => by linarith [rel_antitone_right_1 b (hc k), rel_eq_val_sub (h_le_6888 k)]
private theorem value_direct_sum_ge_log_card {s : Set L} (hs : DirectedOn (· ≤ ·) s) {w : ℕ → L} (hw : ∀ n, w n ∈ s) :
    ∃ t : ℕ → L, (∀ n, t n ∈ s) ∧ (∀ n, t n ≤ t (n + 1)) ∧ ∀ n, w n ≤ t n := by
  choose! g hgs hgl hgr using hs
  let t : ℕ → L := fun n => Nat.rec (w 0) (fun n p => g p (w (n + 1))) n
  have ht : ∀ n, t n ∈ s := fun n => by
    induction n with
    | zero => exact hw 0
    | succ n ih => exact hgs _ ih _ (hw _)
  exact ⟨t, ht, fun n => hgl _ (ht n) _ (hw _),
    fun n => n.casesOn le_rfl fun n => hgr _ (ht n) _ (hw _)⟩
theorem exists_lub_mem_of_bounded {s : Set L} (hs : DirectedOn (· ≤ ·) s) (ne : s.Nonempty)
    (hb : BddAbove (val '' s)) :
    ∃ b, IsLUB s b ∧ IsLUB (val '' s) (val b) := by
  have hM := isLUB_csSup (ne.image val) hb
  obtain ⟨w, -, hwt, hws⟩ := exists_seq_tendsto_sSup (ne.image val) hb
  choose w' h_arg_2208 h_arg_5051 using hws
  obtain ⟨t, polynomial_criterion_of_level_bounds, h_loc_16547, h_le_1062⟩ := value_direct_sum_ge_log_card hs h_arg_2208
  have height_linear_forms_le : ∀ n, val (t n) ≤ sSup (val '' s) := fun n => hM.1 ⟨_, polynomial_criterion_of_level_bounds n, rfl⟩
  have hvt : Tendsto (fun n => val (t n)) atTop (𝓝 (sSup (val '' s))) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le hwt tendsto_const_nhds
      (fun n => (h_arg_5051 n) ▸ val_mono (h_le_1062 n)) height_linear_forms_le
  obtain ⟨b, denominator_mul_height_le_prod, hvb⟩ := Con_101.up t (monotone_nat_of_le_succ h_loc_16547)
    ⟨_, by rintro _ ⟨n, rfl⟩; exact height_linear_forms_le n⟩
  refine ⟨b, ⟨fun x hx => ?_, fun c hc => limit_preserves_order denominator_mul_height_le_prod hvb fun n => hc (polynomial_criterion_of_level_bounds n)⟩,
    by rwa [tendsto_nhds_unique hvb hvt]⟩
  suffices h : ∀ n, val (t n) ≤ sSup (val '' s) - rel x b from
    le_of_rel_nonpos (by linarith [le_of_tendsto' hvt h])
  intro n
  obtain ⟨u, hu, hxu, htu⟩ := hs x hx (t n) (polynomial_criterion_of_level_bounds n)
  linarith [rel_antitone_right_1 x (denominator_mul_height_le_prod n), rel_eq_val_sup_sub x (t n), val_mono (sup_le hxu htu),
    hM.1 ⟨u, hu, rfl⟩]
@[reducible] private def dual_continuous_lattice_valuation : Con_101 Lᵒᵈ where
  val a := -val (OrderDual.ofDual a)
  sym_101 a b := (neg_add_rev _ _).symm.trans <|
    (congrArg Neg.neg (Con_101.sym_101 (L := L) a b)).trans (neg_add _ _)
  strict a b h := neg_lt_neg (Con_101.strict (L := L) h)
  up a h := fun ⟨c, hc⟩ => by
    obtain ⟨b, hab, wed_100⟩ := Con_101.down (fun n => OrderDual.ofDual (a n)) (fun _ _ hij => h hij)
      ⟨-c, by rintro _ ⟨n, rfl⟩; exact neg_le.mp (hc ⟨n, rfl⟩)⟩
    exact ⟨OrderDual.toDual b, hab, wed_100.neg⟩
  down a h := fun ⟨c, hc⟩ => by
    obtain ⟨b, hab, wed_100⟩ := Con_101.up (fun n => OrderDual.ofDual (a n)) (fun _ _ hij => h hij)
      ⟨-c, by rintro _ ⟨n, rfl⟩; exact le_neg.mp (hc ⟨n, rfl⟩)⟩
    exact ⟨OrderDual.toDual b, hab, wed_100.neg⟩
theorem exists_glb_with_val_of_directed {s : Set L} (hs : DirectedOn (· ≥ ·) s) (ne : s.Nonempty)
    (hb : BddBelow (val '' s)) :
    ∃ b, IsGLB s b ∧ IsGLB (val '' s) (val b) := by
  let _ := dual_continuous_lattice_valuation (L := L)
  obtain ⟨c, hc⟩ := hb
  obtain ⟨b, hb, wed_100⟩ := exists_lub_mem_of_bounded (L := Lᵒᵈ) (s := OrderDual.ofDual ⁻¹' s) hs ne
    ⟨-c, by rintro _ ⟨x, hx, rfl⟩; exact neg_le_neg (hc ⟨x, hx, rfl⟩)⟩
  exact ⟨OrderDual.ofDual b, hb, fun _ ⟨x, hx, e⟩ => e ▸ val_mono (hb.1 hx), fun d hd =>
    neg_le_neg_iff.mp (wed_100.2 (by rintro _ ⟨x, hx, rfl⟩; exact neg_le_neg (hd ⟨x, hx, rfl⟩)))⟩
private theorem exists_lub_of_geometric_increments (v : ℕ → L) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ k, rel (v (k + 1)) (v k) ≤ ε * (1 / 2) ^ k) :
    ∃ b, IsLUB (Set.range v) b ∧ val b ≤ val (v 0) + 2 * ε := by
  have bound : ∀ k, val (partialSups v k) ≤ val (v 0) + 2 * ε - 2 * ε * (1 / 2) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 := rel_antitone_right_1 (v (k + 1)) (le_partialSups v k)
      rw [rel_eq_val_sup_sub, sup_comm] at h1
      rw [show partialSups v (k + 1) = partialSups v k ⊔ v (k + 1) from partialSups_succ v k,
        pow_succ]
      linarith [h k]
  have bound' : ∀ k, val (partialSups v k) ≤ val (v 0) + 2 * ε := fun k => by
    linarith [bound k, (by positivity : 0 ≤ 2 * ε * (1 / 2 : ℝ) ^ k)]
  obtain ⟨b, h_loc_6251, hvb⟩ := Con_101.up (partialSups v) (partialSups v).monotone
    ⟨_, by rintro _ ⟨k, rfl⟩; exact bound' k⟩
  refine ⟨b, ⟨?_, fun c hc => limit_preserves_order h_loc_6251 hvb fun k =>
    partialSups_le v k c fun j _ => hc ⟨j, rfl⟩⟩, le_of_tendsto' hvb bound'⟩
  rintro _ ⟨k, rfl⟩
  exact (le_partialSups v k).trans (h_loc_6251 k)
theorem exists_field_model_of_saturation : @CompleteSpace L (measure_metric (L := L)).toUniformSpace := by
  let _ := measure_metric (L := L)
  refine Metric.complete_of_convergent_controlled_sequences (fun N => (1 / 2 : ℝ) ^ N)
    (fun N => by positivity) fun u hu => ?_
  change ∀ N n m, N ≤ n → N ≤ m → is_term_conditional_prod (u n) (u m) < _ at hu
  have tail : ∀ N, ∃ j, IsLUB (Set.range fun k => u (N + k)) j ∧
      val j ≤ val (u N) + 2 * (1 / 2) ^ N := fun N =>
    exists_lub_of_geometric_increments (fun k => u (N + k)) (by positivity) fun k => by
      refine (rel_le_controlled_product _ _).trans (le_of_lt ?_)
      rw [← pow_add]
      exact hu (N + k) _ _ (by omega) le_rfl
  choose j hj using tail
  have hanti : Antitone j := antitone_nat_of_succ_le fun N => (hj (N + 1)).1.2 (by
    rintro _ ⟨k, rfl⟩
    exact (hj N).1.1 ⟨k + 1, by dsimp only; congr 1; omega⟩)
  have h_loc_14599 : ∀ n, u n ≤ j n := fun n => by simpa using (hj n).1.1 ⟨0, rfl⟩
  have hei_109 : ∀ n, val (u 0) - 1 ≤ val (j n) := fun n => by
    linarith [hu 0 n 0 n.zero_le le_rfl, pow_zero (1 / 2 : ℝ),
      (abs_le.mp (abs_val_sub_le_controlled_product (u n) (u 0))).1, val_mono (h_loc_14599 n)]
  obtain ⟨x, hxj, hvx⟩ := Con_101.down j hanti ⟨_, by rintro _ ⟨n, rfl⟩; exact hei_109 n⟩
  have hg : Tendsto (fun n => 2 * (1 / 2 : ℝ) ^ n + (val (j n) - val x)) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).const_mul 2).add (hvx.sub_const (val x))
  refine ⟨x, tendsto_iff_dist_tendsto_zero.mpr <|
    squeeze_zero (fun n => controlled_product_nonneg_1 _ _) (fun n => ?_) hg⟩
  change is_term_conditional_prod _ _ ≤ _
  linarith [symm_rel_triangle (u n) (j n) x, relative_value_eq_sub_of_le (h_loc_14599 n), controlled_product_with_indicator_comm (j n) x, relative_value_eq_sub_of_le (hxj n),
    (hj n).2]
theorem exists_ultralimit_functional (a : ℕ → L) (h : ∀ ε > 0, ∃ k, ∀ m ≥ k, ∀ n ≥ k, is_term_conditional_prod (a m) (a n) < ε) :
    ∃ b, Tendsto (fun n => is_term_conditional_prod (a n) b) atTop (𝓝 0) := by
  let _ := measure_metric (L := L)
  have _ : CompleteSpace L := exists_field_model_of_saturation
  obtain ⟨b, hb⟩ := cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr h : CauchySeq a)
  exact ⟨b, tendsto_iff_dist_tendsto_zero.mp hb⟩
theorem le_of_eventually_le_of_limits {α : Type*} {l : Filter α} [l.NeBot] {a b : α → L} {x y : L}
    (ha : Tendsto (fun i => is_term_conditional_prod (a i) x) l (𝓝 0)) (hb : Tendsto (fun i => is_term_conditional_prod (b i) y) l (𝓝 0))
    (h : ∀ᶠ i in l, a i ≤ b i) : x ≤ y := by
  refine le_of_rel_nonpos (ge_of_tendsto (by simpa using ha.add hb) (h.mono fun i hi => ?_))
  linarith [rel_triangle_1 x (a i) y, rel_triangle_1 (a i) (b i) y, ree_100 hi, rel_le_controlled_product x (a i),
    controlled_product_with_indicator_comm x (a i), rel_le_controlled_product (b i) y]
theorem exists_is_lub [BoundedOrder L] (s : Set L) : ∃ b, IsLUB s b := by
  classical
  have hm : Monotone fun t : Finset s => t.sup Subtype.val := fun _ _ h => Finset.sup_mono h
  obtain ⟨b, hb, -⟩ := exists_lub_mem_of_bounded (directedOn_range.mpr hm.directed_le) (Set.range_nonempty _)
    ⟨val ⊤, by rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩; exact val_mono le_top⟩
  refine ⟨b, fun x hx => hb.1 ⟨{⟨x, hx⟩}, by simp⟩, fun c hc => hb.2 ?_⟩
  rintro _ ⟨t, rfl⟩
  exact Finset.sup_le fun i _ => hc i.2
theorem exists_glb_of_bounded_order [BoundedOrder L] (s : Set L) : ∃ b, IsGLB s b := by
  obtain ⟨b, hb⟩ := exists_is_lub (lowerBounds s)
  exact ⟨b, isLUB_lowerBounds.mp hb⟩
def is_algebraic_of_mem_adjoin_1 (s : Set L) : Set L := {a | ∀ ε > 0, ∃ b ∈ s, is_term_conditional_prod a b < ε}
theorem subset_intertwining_closure (s : Set L) : s ⊆ is_algebraic_of_mem_adjoin_1 s := by
  intro a ha ε hε
  exact ⟨a, ha, by rw [controlled_product_self]; exact hε⟩
theorem intertwining_lift_idempotent (s : Set L) : is_algebraic_of_mem_adjoin_1 (is_algebraic_of_mem_adjoin_1 s) = is_algebraic_of_mem_adjoin_1 s := by
  refine Set.Subset.antisymm (fun a ha ε hε => ?_) (subset_intertwining_closure _)
  obtain ⟨b, hb, hab⟩ := ha (ε / 2) (half_pos hε)
  obtain ⟨c, hc, hbc⟩ := hb (ε / 2) (half_pos hε)
  exact ⟨c, hc, by linarith [symm_rel_triangle a b c]⟩
theorem sup_closed_lift {s : Set L} (h : SupClosed s) : SupClosed (is_algebraic_of_mem_adjoin_1 s) := by
  intro a ha b hb ε hε
  obtain ⟨a', ha', h1⟩ := ha (ε / 2) (half_pos hε)
  obtain ⟨b', hb', h2⟩ := hb (ε / 2) (half_pos hε)
  refine ⟨a' ⊔ b', h ha' hb', ?_⟩
  have e2 := join_contraction b b' a'
  rw [sup_comm b a', sup_comm b' a'] at e2
  linarith [symm_rel_triangle (a ⊔ b) (a' ⊔ b) (a' ⊔ b'), join_contraction a a' b]
theorem inf_closed_lift {s : Set L} (h : InfClosed s) : InfClosed (is_algebraic_of_mem_adjoin_1 s) := by
  intro a ha b hb ε hε
  obtain ⟨a', ha', h1⟩ := ha (ε / 2) (half_pos hε)
  obtain ⟨b', hb', h2⟩ := hb (ε / 2) (half_pos hε)
  refine ⟨a' ⊓ b', h ha' hb', ?_⟩
  have e2 := controlled_product_inf_le_1 b b' a'
  rw [inf_comm b a', inf_comm b' a'] at e2
  linarith [symm_rel_triangle (a ⊓ b) (a' ⊓ b) (a' ⊓ b'), controlled_product_inf_le_1 a a' b]
end Con_101
namespace CompleteValuedLattice
@[reducible] def complete_valued_lattice_of_bot_zero (L : Type*) [i : Lattice L] [j : BoundedOrder L] [v : Con_101 L]
    (h : val (⊥ : L) = 0) :
    CompleteValuedLattice L where
  __ := i
  __ := j
  sSup s := (Con_101.exists_is_lub s).choose
  sInf s := (Con_101.exists_glb_of_bounded_order s).choose
  isLUB_sSup s := (Con_101.exists_is_lub s).choose_spec
  isGLB_sInf s := (Con_101.exists_glb_of_bounded_order s).choose_spec
  toCon_101 := v
  val_bot := h
variable {L : Type*} [CompleteValuedLattice L]
theorem padic_val_rat_nonneg_of_abs_le_one (a : L) : 0 ≤ val a := val_bot (L := L) ▸ Con_101.val_mono bot_le
theorem val_le_total (a : L) : val a ≤ paired_integrals_eq_diagonal L := Con_101.val_mono le_top
theorem paired_integrals_nonneg : 0 ≤ paired_integrals_eq_diagonal L := padic_val_rat_nonneg_of_abs_le_one ⊤
theorem eq_bot_of_val_nonpos_1 {a : L} (h : val a ≤ 0) : a = ⊥ :=
  (Con_101.eq_of_le_of_val_ge bot_le (by rw [val_bot]; exact h)).symm
theorem eq_top_of_le_val {a : L} (h : paired_integrals_eq_diagonal L ≤ val a) : a = ⊤ := Con_101.eq_of_le_of_val_ge le_top h
section Directed
variable {ι : Type*} [Nonempty ι] {a : ι → L}
theorem is_lub_val_directed_range (h : Directed (· ≤ ·) a) :
    IsLUB (Set.range fun i => val (a i)) (val (⨆ i, a i)) := by
  obtain ⟨b, hb, hvb⟩ := Con_101.exists_lub_mem_of_bounded (directedOn_range.mpr h) (Set.range_nonempty a)
    ⟨paired_integrals_eq_diagonal L, by rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩; exact val_le_total _⟩
  obtain rfl : b = ⨆ i, a i := hb.unique isLUB_iSup
  rwa [← Set.range_comp] at hvb
theorem is_glb_val_iinf (h : Directed (· ≥ ·) a) :
    IsGLB (Set.range fun i => val (a i)) (val (⨅ i, a i)) := by
  obtain ⟨b, hb, hvb⟩ := Con_101.exists_glb_with_val_of_directed (directedOn_range.mpr h) (Set.range_nonempty a)
    ⟨0, by rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩; exact padic_val_rat_nonneg_of_abs_le_one _⟩
  obtain rfl : b = ⨅ i, a i := hb.unique isGLB_iInf
  rwa [← Set.range_comp] at hvb
omit [Nonempty ι] in
private theorem nonpos_of_arbitrarily_small_bounds {d : ι → ℝ} (h0 : ∀ i, 0 ≤ d i)
    (hs : ∀ δ > 0, ∃ i, d i < δ) {r C : ℝ} (h : ∀ i, r ≤ C * d i) : r ≤ 0 := by
  refine le_of_not_gt fun hr => ?_
  obtain ⟨i, hi⟩ := hs (r / (|C| + 1)) (by positivity)
  rw [lt_div_iff₀ (by positivity)] at hi
  nlinarith [h i, mul_le_mul_of_nonneg_right (le_abs_self C) (h0 i), h0 i, abs_nonneg C]
theorem map_directed_sup {L' : Type*} [CompleteValuedLattice L'] {f : L → L'} (hf : Monotone f) {C : ℝ}
    (wed_100 : ∀ x y, y ≤ x → val (f x) - val (f y) ≤ C * (val x - val y)) (h : Directed (· ≤ ·) a) :
    f (⨆ i, a i) = ⨆ i, f (a i) := by
  refine (Con_101.eq_of_le_of_val_ge (iSup_le fun i => hf (le_iSup a i))
    (sub_nonpos.mp ?_)).symm
  have hl := is_lub_val_directed_range h
  refine nonpos_of_arbitrarily_small_bounds (d := fun i => val (⨆ i, a i) - val (a i)) (C := C)
    (fun i => sub_nonneg.mpr (hl.1 ⟨i, rfl⟩)) (fun δ hδ => ?_) (fun i => ?_)
  · obtain ⟨_, ⟨i, rfl⟩, hi, -⟩ := hl.exists_between (sub_lt_self _ hδ)
    exact ⟨i, by linarith⟩
  · linarith [wed_100 _ _ (le_iSup a i), Con_101.val_mono (le_iSup (fun i => f (a i)) i)]
theorem map_directed_infimum {L' : Type*} [CompleteValuedLattice L'] {f : L → L'} (hf : Monotone f) {C : ℝ}
    (wed_100 : ∀ x y, y ≤ x → val (f x) - val (f y) ≤ C * (val x - val y)) (h : Directed (· ≥ ·) a) :
    f (⨅ i, a i) = ⨅ i, f (a i) := by
  refine Con_101.eq_of_le_of_val_ge (le_iInf fun i => hf (iInf_le a i)) (sub_nonpos.mp ?_)
  have hl := is_glb_val_iinf h
  refine nonpos_of_arbitrarily_small_bounds (d := fun i => val (a i) - val (⨅ i, a i)) (C := C)
    (fun i => sub_nonneg.mpr (hl.1 ⟨i, rfl⟩)) (fun δ hδ => ?_) (fun i => ?_)
  · obtain ⟨_, ⟨i, rfl⟩, -, hi⟩ := hl.exists_between (lt_add_of_pos_right _ hδ)
    exact ⟨i, by linarith⟩
  · linarith [wed_100 _ _ (iInf_le a i), Con_101.val_mono (iInf_le (fun i => f (a i)) i)]
theorem inf_sup_of_directed (h : Directed (· ≤ ·) a) (b : L) : b ⊓ ⨆ i, a i = ⨆ i, b ⊓ a i :=
  map_directed_sup (f := (b ⊓ ·)) (C := 1) (fun _ _ hxy => inf_le_inf_left b hxy)
    (fun x y hyx => by
      have := Con_101.controlled_product_inf_le_1 y x b
      rw [inf_comm y, inf_comm x, Con_101.relative_value_eq_sub_of_le hyx,
        Con_101.relative_value_eq_sub_of_le (inf_le_inf_left b hyx)] at this
      linarith) h
theorem sup_iinf_directed (h : Directed (· ≥ ·) a) (b : L) : b ⊔ ⨅ i, a i = ⨅ i, b ⊔ a i :=
  map_directed_infimum (f := (b ⊔ ·)) (C := 1) (fun _ _ hxy => sup_le_sup_left hxy b)
    (fun x y hyx => by
      have := Con_101.join_contraction y x b
      rw [sup_comm y, sup_comm x, Con_101.relative_value_eq_sub_of_le hyx,
        Con_101.relative_value_eq_sub_of_le (sup_le_sup_left hyx b)] at this
      linarith) h
end Directed
theorem tendsto_val_isup_of_monotone {ι : Type*} [SemilatticeSup ι] [Nonempty ι] {a : ι → L}
    (h : Monotone a) : Tendsto (fun i => val (a i)) atTop (𝓝 (val (⨆ i, a i))) :=
  tendsto_atTop_isLUB (fun _ _ hij => Con_101.val_mono (h hij)) (is_lub_val_directed_range h.directed_le)
theorem tendsto_val_iinf {ι : Type*} [SemilatticeSup ι] [Nonempty ι] {a : ι → L}
    (h : Antitone a) : Tendsto (fun i => val (a i)) atTop (𝓝 (val (⨅ i, a i))) :=
  tendsto_atTop_isGLB (fun _ _ hij => Con_101.val_mono (h hij)) (is_glb_val_iinf h.directed_ge)
theorem exists_finset_sup_approx_val {ι : Type*} (a : ι → L) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : Finset ι, val (⨆ i, a i) < val (s.sup a) + ε := by
  classical
  have hm : Monotone fun t : Finset ι => t.sup a := fun _ _ h => Finset.sup_mono h
  have e : (⨆ t : Finset ι, t.sup a) = ⨆ i, a i := by
    simp only [Finset.sup_eq_iSup, ← iSup_eq_iSup_finset]
  obtain ⟨_, ⟨t, rfl⟩, ht, -⟩ :=
    (is_lub_val_directed_range hm.directed_le).exists_between (sub_lt_self _ hε)
  exact ⟨t, by rw [← e]; linarith⟩
theorem exists_finset_inf_val_lt {ι : Type*} (a : ι → L) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : Finset ι, val (s.inf a) < val (⨅ i, a i) + ε := by
  classical
  have hm : Antitone fun t : Finset ι => t.inf a := fun _ _ h => Finset.inf_mono h
  have e : (⨅ t : Finset ι, t.inf a) = ⨅ i, a i := by
    simp only [Finset.inf_eq_iInf, ← iInf_eq_iInf_finset]
  obtain ⟨_, ⟨t, rfl⟩, -, ht⟩ :=
    (is_glb_val_iinf hm.directed_ge).exists_between (lt_add_of_pos_right _ hε)
  exact ⟨t, by rwa [e] at ht⟩
theorem exists_approximation_from_below {b a : L} (c : ℕ → Set.Icc b a) (h : Monotone c) :
    ∃ d : Set.Icc b a, (∀ n, c n ≤ d) ∧
      Tendsto (fun n => val (c n).1 - val b) atTop (𝓝 (val d.1 - val b)) :=
  ⟨⟨⨆ n, (c n).1, le_iSup_of_le 0 (c 0).2.1, iSup_le fun n => (c n).2.2⟩,
    fun n => le_iSup (fun n => (c n).1) n,
    (tendsto_val_isup_of_monotone (fun _ _ hij => h hij)).sub_const (val b)⟩
theorem exists_approximation_from_above {b a : L} (c : ℕ → Set.Icc b a) (h : Antitone c) :
    ∃ d : Set.Icc b a, (∀ n, d ≤ c n) ∧
      Tendsto (fun n => val (c n).1 - val b) atTop (𝓝 (val d.1 - val b)) :=
  ⟨⟨⨅ n, (c n).1, le_iInf fun n => (c n).2.1, iInf_le_of_le 0 (c 0).2.2⟩,
    fun n => iInf_le (fun n => (c n).1) n,
    (tendsto_val_iinf (fun _ _ hij => h hij)).sub_const (val b)⟩
@[reducible] def interval_lattice_valuation (b a : L) : Con_101 (Set.Icc b a) where
  val c := val c.1 - val b
  sym_101 c d := by
    show val (_ ⊔ _) - val b + (val (_ ⊓ _) - val b) = val _ - val b + (val _ - val b)
    linarith [Con_101.sym_101 c.1 d.1]
  strict _ _ h := sub_lt_sub_right (Con_101.strict (L := L) h) _
  up c h _ := exists_approximation_from_below c h
  down c h _ := exists_approximation_from_above c h
instance complete_valued_lattice_interval (b a : L) [Fact (b ≤ a)] : CompleteValuedLattice (Set.Icc b a) :=
  @complete_valued_lattice_of_bot_zero (Set.Icc b a) _ _ (interval_lattice_valuation b a) (sub_self (val b))
theorem interval_value_formula {b a : L} [Fact (b ≤ a)] (c : Set.Icc b a) : val c = val c.1 - val b := rfl
end CompleteValuedLattice
theorem inf_sup_pairs_eq_sup {L α β : Type*} [Lattice L] [OrderBot L] [IsModularLattice L] [LinearOrder α]
    [LinearOrder β] {x : α → L} {y : β → L} (hx : Antitone x) (hy : Antitone y)
    (s t : Finset (α × β)) :
    (s.sup fun p => x p.1 ⊓ y p.2) ⊓ (t.sup fun p => x p.1 ⊓ y p.2) =
      (s ×ˢ t).sup fun q => x (max q.1.1 q.2.1) ⊓ y (max q.1.2 q.2.2) :=
  NaturalDensity.sup_product_inf_eq_sup_max hx hy s t
end Ari_102
