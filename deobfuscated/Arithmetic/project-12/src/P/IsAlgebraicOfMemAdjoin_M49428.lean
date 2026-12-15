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
theorem valuation_lattice_modular : IsModularLattice L := ⟨fun {x} y {z} h => by
  have l : x ⊔ y ⊓ z ≤ (x ⊔ y) ⊓ z := sup_le (le_inf le_sup_left h) (inf_le_inf_right z le_sup_right)
  have e₁ := sym_101 (x ⊔ y) z
  have e₂ := sym_101 y z
  have e₃ := sym_101 x (y ⊓ z)
  have e₄ := sym_101 x y
  rw [sup_right_comm, sup_eq_right.2 h, sup_comm] at e₁
  rw [inf_left_comm, inf_eq_left.2 h, inf_comm y x] at e₃
  exact (l.eq_or_lt.resolve_right fun c => (strict c).not_ge (by linarith)).ge⟩
instance (priority := 100) x_loc_13 : IsModularLattice L := valuation_lattice_modular
theorem val_mono {a b : L} (h : a ≤ b) : val a ≤ val b := strict.monotone h
theorem eq_of_le_of_val_ge {a b : L} (h : a ≤ b) (h' : val b ≤ val a) : a = b :=
  h.eq_or_lt.resolve_right fun l => (strict l).not_ge h'
theorem rel_nonneg (a b : L) : 0 ≤ rel a b := sub_nonneg.2 (val_mono inf_le_left)
theorem rel_eq_val_sup_sub (a b : L) : rel a b = val (a ⊔ b) - val b := by rw [rel]; linarith [sym_101 a b]
theorem ree_100 {a b : L} (h : a ≤ b) : rel a b = 0 := by rw [rel, inf_eq_left.2 h, sub_self]
theorem le_of_rel_nonpos {a b : L} (h : rel a b ≤ 0) : a ≤ b :=
  inf_eq_left.1 (eq_of_le_of_val_ge inf_le_left (sub_nonpos.1 h))
theorem rel_monotone_left {a a' : L} (h : a ≤ a') (b : L) : rel a b ≤ rel a' b := by
  rw [rel_eq_val_sup_sub, rel_eq_val_sup_sub]; exact sub_le_sub_right (val_mono (sup_le_sup_right h b)) _
theorem rel_antitone_right_1 (a : L) {b b' : L} (h : b ≤ b') : rel a b' ≤ rel a b :=
  sub_le_sub_left (val_mono (inf_le_inf_left a h)) _
theorem rel_inf_le_2 (a b c : L) : rel (a ⊓ c) (b ⊓ c) ≤ rel a b := by
  have := rel_monotone_left (inf_le_left : a ⊓ c ≤ a) b
  rwa [rel, show a ⊓ c ⊓ b = a ⊓ c ⊓ (b ⊓ c) by ac_rfl] at this
theorem rel_finset_sup_le_integral (a b c : L) : rel (a ⊔ c) (b ⊔ c) ≤ rel a b := by
  have := rel_antitone_right_1 a (le_sup_left : b ≤ b ⊔ c)
  rwa [rel_eq_val_sup_sub, show a ⊔ (b ⊔ c) = a ⊔ c ⊔ (b ⊔ c) by ac_rfl, ← rel_eq_val_sup_sub] at this
theorem rel_triangle_1 (a b c : L) : rel a c ≤ rel a b + rel b c := by
  have h₁ := rel_inf_le_2 b c a
  have h₂ := val_mono (show b ⊓ a ⊓ (c ⊓ a) ≤ a ⊓ c from le_inf (inf_le_left.trans inf_le_right)
    (inf_le_right.trans inf_le_left))
  simp only [rel, inf_comm b a] at *
  linarith
theorem relation_join_bound (a a' b : L) : rel (a ⊔ a') b ≤ rel a b + rel a' b := by
  have h := rel_triangle_1 (a ⊔ a') (b ⊔ a') b
  have h₁ := rel_finset_sup_le_integral a b a'
  have h₂ := rel_finset_sup_le_integral a' b b
  rw [sup_idem, sup_comm a' b] at h₂
  linarith
theorem rel_inf_le_add_1 (a b b' : L) : rel a (b ⊓ b') ≤ rel a b + rel a b' := by
  have h := rel_triangle_1 a (a ⊓ b') (b ⊓ b')
  have h₁ := rel_inf_le_2 a b b'
  have h₂ := rel_inf_le_2 a b' a
  rw [inf_idem, inf_comm b' a] at h₂
  linarith
theorem derivation_correction_formula (a b : L) : is_term_conditional_prod a b = rel a b + rel b a := by
  rw [rel_eq_val_sup_sub a b, rel, is_term_conditional_prod, inf_comm b a]; ring
theorem controlled_product_nonneg_1 (a b : L) : 0 ≤ is_term_conditional_prod a b := sub_nonneg.2 (val_mono inf_le_sup)
theorem relative_value_eq_sub_of_le {a b : L} (h : a ≤ b) : is_term_conditional_prod a b = val b - val a := by rw [is_term_conditional_prod, sup_eq_right.2 h, inf_eq_left.2 h]
theorem valuation_sub_eq_relative_difference (a b : L) : val a - val b = rel a b - rel b a := by rw [rel, rel, inf_comm]; ring
theorem abs_val_sub_le_controlled_product (a b : L) : |val a - val b| ≤ is_term_conditional_prod a b := by
  rw [derivation_correction_formula, valuation_sub_eq_relative_difference, abs_le]; constructor <;> linarith [rel_nonneg a b, rel_nonneg b a]
theorem join_contraction (a b c : L) : is_term_conditional_prod (a ⊔ c) (b ⊔ c) ≤ is_term_conditional_prod a b := by
  rw [derivation_correction_formula, derivation_correction_formula]; exact add_le_add (rel_finset_sup_le_integral ..) (rel_finset_sup_le_integral ..)
theorem controlled_product_inf_le_1 (a b c : L) : is_term_conditional_prod (a ⊓ c) (b ⊓ c) ≤ is_term_conditional_prod a b := by
  rw [derivation_correction_formula, derivation_correction_formula]; exact add_le_add (rel_inf_le_2 ..) (rel_inf_le_2 ..)
theorem rel_map_le {L' : Type*} [Lattice L'] [Con_101 L'] {f : L → L'} (hf : Monotone f)
    (wed_100 : ∀ a, val (f a) = val a) (a b : L) : rel (f a) (f b) ≤ rel a b := by
  rw [rel, rel, wed_100, ← wed_100 (a ⊓ b)]; exact sub_le_sub_left (val_mono (hf.map_inf_le a b)) _
theorem controlled_product_le_of_monotone_val_preserving {L' : Type*} [Lattice L'] [Con_101 L'] {f : L → L'} (hf : Monotone f)
    (wed_100 : ∀ a, val (f a) = val a) (a b : L) : is_term_conditional_prod (f a) (f b) ≤ is_term_conditional_prod a b := by
  rw [derivation_correction_formula, derivation_correction_formula]; exact add_le_add (rel_map_le hf wed_100 a b) (rel_map_le hf wed_100 b a)
theorem controlled_product_self (a : L) : is_term_conditional_prod a a = 0 := by simp [is_term_conditional_prod]
theorem controlled_product_with_indicator_comm (a b : L) : is_term_conditional_prod a b = is_term_conditional_prod b a := by rw [is_term_conditional_prod, is_term_conditional_prod, sup_comm, inf_comm]
theorem symm_rel_triangle (a b c : L) : is_term_conditional_prod a c ≤ is_term_conditional_prod a b + is_term_conditional_prod b c := by
  simp only [derivation_correction_formula]; linarith [rel_triangle_1 a b c, rel_triangle_1 c b a]
theorem eq_of_rel_add_rel_eq_zero {a b : L} (h : is_term_conditional_prod a b = 0) : a = b := by
  rw [derivation_correction_formula] at h
  exact le_antisymm (le_of_rel_nonpos (by linarith [rel_nonneg b a])) (le_of_rel_nonpos (by linarith [rel_nonneg a b]))
@[reducible] def measure_metric : MetricSpace L where
  dist := is_term_conditional_prod
  dist_self := controlled_product_self
  dist_comm := controlled_product_with_indicator_comm
  dist_triangle := symm_rel_triangle
  eq_of_dist_eq_zero := eq_of_rel_add_rel_eq_zero
private theorem rel_eq_val_sub {a b : L} (h : b ≤ a) : rel a b = val a - val b := by rw [rel, inf_eq_right.2 h]
private theorem rel_le_controlled_product (a b : L) : rel a b ≤ is_term_conditional_prod a b := by linarith [derivation_correction_formula a b, rel_nonneg b a]
private theorem exists_lub_and_val_lub {s : Set L} (hs : DirectedOn (· ≤ ·) s) (ne : s.Nonempty)
    (hb : BddAbove (val '' s)) : ∃ b, IsLUB s b ∧ IsLUB (val '' s) (val b) := by
  have hM := isLUB_csSup (ne.image val) hb
  set M := sSup (val '' s)
  obtain ⟨u, -, -, hu, hus⟩ := hM.exists_seq_monotone_tendsto (ne.image val)
  choose a is_unit_of_invertible_change hau using hus
  obtain rfl : u = fun n => val (a n) := funext fun n => (hau n).symm
  have hc : ∀ n, ∃ e ∈ s, partialSups a n ≤ e := fun n => by
    induction n with
    | zero => exact ⟨a 0, is_unit_of_invertible_change 0, (partialSups_zero a).le⟩
    | succ n ih =>
      obtain ⟨e, he, hle⟩ := ih
      obtain ⟨e', lie_bracket_eq_zero_of_ne, h₁, h₂⟩ := hs e he _ (is_unit_of_invertible_change (n + 1))
      exact ⟨e', lie_bracket_eq_zero_of_ne, (partialSups_add_one a n).le.trans (sup_le (hle.trans h₁) h₂)⟩
  have hcM : ∀ n, val (partialSups a n) ≤ M := fun n => by
    obtain ⟨e, he, hle⟩ := hc n
    exact (val_mono hle).trans (hM.1 ⟨e, he, rfl⟩)
  obtain ⟨b, hcb, hlim⟩ := up (partialSups a) (partialSups a).monotone ⟨M, Set.forall_mem_range.2 hcM⟩
  have hab : ∀ n, a n ≤ b := fun n => (le_partialSups a n).trans (hcb n)
  have h_le_6898 : val b = M := le_antisymm (le_of_tendsto' hlim hcM) (le_of_tendsto' hu fun n => val_mono (hab n))
  have h0 : Tendsto (fun n => M - val (a n)) atTop (𝓝 0) := by simpa using hu.const_sub M
  refine ⟨b, ⟨fun x hx => le_of_rel_nonpos (ge_of_tendsto' h0 fun n => ?_),
    fun y hy => le_of_rel_nonpos (ge_of_tendsto' h0 fun n => ?_)⟩, h_le_6898 ▸ hM⟩
  · obtain ⟨e, he, h₁, h₂⟩ := hs x hx _ (is_unit_of_invertible_change n)
    calc rel x b ≤ rel e (a n) := (rel_antitone_right_1 x (hab n)).trans (rel_monotone_left h₁ _)
      _ ≤ M - val (a n) := (rel_eq_val_sub h₂).le.trans (sub_le_sub_right (hM.1 ⟨e, he, rfl⟩) _)
  · exact (rel_antitone_right_1 b (hy (is_unit_of_invertible_change n))).trans (by rw [rel_eq_val_sub (hab n), h_le_6898])
private theorem exists_lub_of_geometric_increments (u : ℕ → L) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ k, rel (u (k + 1)) (u k) ≤ ε * (1 / 2) ^ k) :
    ∃ b, IsLUB (Set.range u) b ∧ val b ≤ val (u 0) + 2 * ε := by
  have hc : ∀ k, val (partialSups u k) ≤ val (u 0) + 2 * ε - 2 * ε * (1 / 2) ^ k := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      have h₁ := (rel_antitone_right_1 (u (k + 1)) (le_partialSups u k)).trans (h k)
      rw [rel_eq_val_sup_sub, sup_comm, ← partialSups_add_one] at h₁
      rw [pow_succ]
      linarith
  have valuation_polynomial_data : val (u 0) + 2 * ε ∈ upperBounds (val '' Set.range (partialSups u)) := by
    rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    exact (hc k).trans (sub_le_self _ (by positivity))
  obtain ⟨b, hb, wed_100⟩ := exists_lub_and_val_lub (partialSups u).monotone.directed_le.directedOn_range
    (Set.range_nonempty _) ⟨_, valuation_polynomial_data⟩
  refine ⟨b, ?_, wed_100.2 valuation_polynomial_data⟩
  rwa [IsLUB, upperBounds_range_partialSups] at hb
private theorem exists_controlled_product_tendsto_zero (u : ℕ → L) (h : ∀ N n m, N ≤ n → N ≤ m → is_term_conditional_prod (u n) (u m) < (1 / 2) ^ N) :
    ∃ x, Tendsto (fun n => is_term_conditional_prod (u n) x) atTop (𝓝 0) := by
  have hb : ∀ n, ∃ b, IsLUB (Set.range fun k => u (n + k)) b ∧ val b ≤ val (u n) + 2 * (1 / 2) ^ n := fun n =>
    exists_lub_of_geometric_increments _ (by positivity) fun k =>
      (rel_le_controlled_product ..).trans ((h (n + k) _ _ (by omega) le_rfl).le.trans_eq (pow_add ..))
  choose b hb wed_100 using hb
  have valuation_polynomial_data : ∀ n, u n ≤ b n := fun n => (hb n).1 ⟨0, rfl⟩
  have anti : Antitone b := antitone_nat_of_succ_le fun n => (hb (n + 1)).2 <| by
    rintro _ ⟨k, rfl⟩
    exact (hb n).1 ⟨k + 1, congrArg u (by omega)⟩
  have bdd : BddBelow (Set.range fun n => val (b n)) := ⟨val (u 0) - 1, Set.forall_mem_range.2 fun n => by
    have h₁ := (abs_le.1 ((abs_val_sub_le_controlled_product (u 0) (u n)).trans (h 0 0 n le_rfl n.zero_le).le)).2
    linarith [val_mono (valuation_polynomial_data n)]⟩
  obtain ⟨x, hx, hlim⟩ := down b anti bdd
  have h0 : Tendsto (fun n : ℕ => 2 * (1 / 2 : ℝ) ^ n + (val (b n) - val x)) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
      (by norm_num)).const_mul 2).add (hlim.sub_const (val x))
  refine ⟨x, squeeze_zero (fun n => controlled_product_nonneg_1 ..) (fun n => ?_) h0⟩
  have h₁ := symm_rel_triangle (u n) (b n) x
  rw [relative_value_eq_sub_of_le (valuation_polynomial_data n), controlled_product_with_indicator_comm (b n), relative_value_eq_sub_of_le (hx n)] at h₁
  linarith [wed_100 n]
theorem exists_field_model_of_saturation : @CompleteSpace L (measure_metric (L := L)).toUniformSpace := by
  let := measure_metric (L := L)
  refine Metric.complete_of_convergent_controlled_sequences (fun n => (1 / 2) ^ n) (fun n => by positivity)
    fun u hu => ?_
  obtain ⟨x, hx⟩ := exists_controlled_product_tendsto_zero u hu
  exact ⟨x, tendsto_iff_dist_tendsto_zero.2 hx⟩
theorem exists_lub_mem_of_bounded {s : Set L} (hs : DirectedOn (· ≤ ·) s) (ne : s.Nonempty) (hb : BddAbove (val '' s)) :
    ∃ b, IsLUB s b ∧ IsLUB (val '' s) (val b) := exists_lub_and_val_lub hs ne hb
@[reducible] private def exists_dual_coordinate_expansion : Con_101 Lᵒᵈ where
  val a := -val (OrderDual.ofDual a)
  sym_101 a b := by
    rw [ofDual_sup, ofDual_inf]
    linarith [sym_101 (OrderDual.ofDual a) (OrderDual.ofDual b)]
  strict _ _ h := neg_lt_neg (strict (L := L) h)
  up a h hb := by
    obtain ⟨C, hC⟩ := hb
    obtain ⟨b, hab, hlim⟩ := down (L := L) a h
      ⟨-C, Set.forall_mem_range.2 fun n => neg_le.1 (hC (Set.mem_range_self n))⟩
    exact ⟨b, hab, hlim.neg⟩
  down a h hb := by
    obtain ⟨C, hC⟩ := hb
    obtain ⟨b, hab, hlim⟩ := up (L := L) a h
      ⟨-C, Set.forall_mem_range.2 fun n => le_neg.1 (hC (Set.mem_range_self n))⟩
    exact ⟨b, hab, hlim.neg⟩
theorem exists_glb_with_val_of_directed {s : Set L} (hs : DirectedOn (· ≥ ·) s) (ne : s.Nonempty) (hb : BddBelow (val '' s)) :
    ∃ b, IsGLB s b ∧ IsGLB (val '' s) (val b) := by
  obtain ⟨C, hC⟩ := hb
  obtain ⟨b, hb, wed_100⟩ := @exists_lub_mem_of_bounded Lᵒᵈ _ exists_dual_coordinate_expansion s hs ne
    ⟨-C, Set.forall_mem_image.2 fun a ha => neg_le_neg (hC ⟨a, ha, rfl⟩)⟩
  refine ⟨b, hb, Set.forall_mem_image.2 fun a ha => val_mono (L := L) (hb.1 ha), fun c hc => ?_⟩
  exact neg_le_neg_iff.1 (wed_100.2 (Set.forall_mem_image.2 fun a ha => neg_le_neg (hc ⟨a, ha, rfl⟩)))
theorem exists_ultralimit_functional (a : ℕ → L) (h : ∀ ε > 0, ∃ k, ∀ m ≥ k, ∀ n ≥ k, is_term_conditional_prod (a m) (a n) < ε) :
    ∃ b, Tendsto (fun n => is_term_conditional_prod (a n) b) atTop (𝓝 0) := by
  let := measure_metric (L := L)
  have := exists_field_model_of_saturation (L := L)
  obtain ⟨b, hb⟩ := cauchySeq_tendsto_of_complete (u := a) (Metric.cauchySeq_iff.2 h)
  exact ⟨b, tendsto_iff_dist_tendsto_zero.1 hb⟩
theorem le_of_eventually_le_of_limits {α : Type*} {l : Filter α} [l.NeBot] {a b : α → L} {x y : L}
    (ha : Tendsto (fun i => is_term_conditional_prod (a i) x) l (𝓝 0)) (hb : Tendsto (fun i => is_term_conditional_prod (b i) y) l (𝓝 0))
    (h : ∀ᶠ i in l, a i ≤ b i) : x ≤ y := by
  refine le_of_rel_nonpos (ge_of_tendsto (by simpa using ha.add hb) (h.mono fun i hi => ?_))
  have h₁ := rel_triangle_1 x (a i) y
  have h₂ := (rel_monotone_left hi y).trans (rel_le_controlled_product ..)
  linarith [rel_le_controlled_product x (a i), controlled_product_with_indicator_comm x (a i)]
theorem exists_is_lub [BoundedOrder L] (s : Set L) : ∃ b, IsLUB s b := by
  have mono : Monotone fun t : Finset s => t.sup Subtype.val := fun _ _ h => Finset.sup_mono h
  obtain ⟨b, hb, -⟩ := exists_lub_mem_of_bounded mono.directed_le.directedOn_range (Set.range_nonempty _)
    ⟨val (⊤ : L), Set.forall_mem_image.2 fun _ _ => val_mono le_top⟩
  refine ⟨b, fun a ha => hb.1 ⟨{⟨a, ha⟩}, Finset.sup_singleton⟩, fun c hc => hb.2 ?_⟩
  exact Set.forall_mem_range.2 fun t => Finset.sup_le fun a _ => hc a.2
theorem exists_glb_of_bounded_order [BoundedOrder L] (s : Set L) : ∃ b, IsGLB s b :=
  @exists_is_lub Lᵒᵈ _ exists_dual_coordinate_expansion _ s
def is_algebraic_of_mem_adjoin_1 (s : Set L) : Set L := {a | ∀ ε > 0, ∃ b ∈ s, is_term_conditional_prod a b < ε}
theorem subset_intertwining_closure (s : Set L) : s ⊆ is_algebraic_of_mem_adjoin_1 s := fun a ha ε hε => ⟨a, ha, by rwa [controlled_product_self]⟩
theorem intertwining_lift_idempotent (s : Set L) : is_algebraic_of_mem_adjoin_1 (is_algebraic_of_mem_adjoin_1 s) = is_algebraic_of_mem_adjoin_1 s := by
  refine (subset_intertwining_closure _).antisymm' fun a ha ε hε => ?_
  obtain ⟨b, hb, hab⟩ := ha _ (half_pos hε)
  obtain ⟨c, hc, hbc⟩ := hb _ (half_pos hε)
  exact ⟨c, hc, by linarith [symm_rel_triangle a b c]⟩
theorem sup_closed_lift {s : Set L} (h : SupClosed s) : SupClosed (is_algebraic_of_mem_adjoin_1 s) := by
  intro a ha b hb ε hε
  obtain ⟨a', ha', h₁⟩ := ha _ (half_pos hε)
  obtain ⟨b', hb', h₂⟩ := hb _ (half_pos hε)
  refine ⟨_, h ha' hb', ?_⟩
  have h₃ := join_contraction b b' a'
  rw [sup_comm b, sup_comm b'] at h₃
  linarith [symm_rel_triangle (a ⊔ b) (a' ⊔ b) (a' ⊔ b'), join_contraction a a' b]
theorem inf_closed_lift {s : Set L} (h : InfClosed s) : InfClosed (is_algebraic_of_mem_adjoin_1 s) := by
  intro a ha b hb ε hε
  obtain ⟨a', ha', h₁⟩ := ha _ (half_pos hε)
  obtain ⟨b', hb', h₂⟩ := hb _ (half_pos hε)
  refine ⟨_, h ha' hb', ?_⟩
  have h₃ := controlled_product_inf_le_1 b b' a'
  rw [inf_comm b, inf_comm b'] at h₃
  linarith [symm_rel_triangle (a ⊓ b) (a' ⊓ b) (a' ⊓ b'), controlled_product_inf_le_1 a a' b]
end Con_101

namespace CompleteValuedLattice
@[reducible] def complete_valued_lattice_of_bot_zero (L : Type*) [i : Lattice L] [j : BoundedOrder L] [v : Con_101 L] (h : val (⊥ : L) = 0) :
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
theorem eq_bot_of_val_nonpos_1 {a : L} (h : val a ≤ 0) : a = ⊥ := (Con_101.eq_of_le_of_val_ge bot_le (by rwa [val_bot])).symm
theorem eq_top_of_le_val {a : L} (h : paired_integrals_eq_diagonal L ≤ val a) : a = ⊤ := Con_101.eq_of_le_of_val_ge le_top h
section Directed
variable {ι : Type*} [Nonempty ι] {a : ι → L}
theorem is_lub_val_directed_range (h : Directed (· ≤ ·) a) : IsLUB (Set.range fun i => val (a i)) (val (⨆ i, a i)) := by
  obtain ⟨b, hb, wed_100⟩ := Con_101.exists_lub_mem_of_bounded h.directedOn_range (Set.range_nonempty a)
    ⟨paired_integrals_eq_diagonal L, Set.forall_mem_image.2 fun x _ => val_le_total x⟩
  rwa [hb.unique isLUB_iSup, ← Set.range_comp] at wed_100
theorem is_glb_val_iinf (h : Directed (· ≥ ·) a) : IsGLB (Set.range fun i => val (a i)) (val (⨅ i, a i)) := by
  obtain ⟨b, hb, wed_100⟩ := Con_101.exists_glb_with_val_of_directed h.directedOn_range (Set.range_nonempty a)
    ⟨0, Set.forall_mem_image.2 fun x _ => padic_val_rat_nonneg_of_abs_le_one x⟩
  rwa [hb.unique isGLB_iInf, ← Set.range_comp] at wed_100
omit [Nonempty ι] in
private theorem nonpos_of_arbitrarily_small_bounds {g : ι → ℝ} (hg : IsGLB (Set.range g) 0) {r C : ℝ} (h : ∀ i, r ≤ C * g i) :
    r ≤ 0 := by
  have hC : 0 < |C| + 1 := by positivity
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨_, ⟨i, rfl⟩, h₀, hi⟩ := hg.exists_between (div_pos hε hC)
  have h₁ := (lt_div_iff₀ hC).1 hi
  nlinarith [h i, mul_le_mul_of_nonneg_right (le_abs_self C) h₀]
private theorem map_directed_sup_of_lipschitz {L' : Type*} [CompleteValuedLattice L'] {f : L → L'} (hf : Monotone f) {C : ℝ}
    (wed_100 : ∀ x y, y ≤ x → val (f x) - val (f y) ≤ C * (val x - val y)) (h : Directed (· ≤ ·) a) :
    f (⨆ i, a i) = ⨆ i, f (a i) := by
  have hl := is_lub_val_directed_range h
  have hg : IsGLB (Set.range fun i => val (⨆ i, a i) - val (a i)) 0 :=
    ⟨Set.forall_mem_range.2 fun i => sub_nonneg.2 (hl.1 ⟨i, rfl⟩), fun c hc => by
      linarith [hl.2 (Set.forall_mem_range.2 fun i => le_sub_comm.1 (hc ⟨i, rfl⟩))]⟩
  refine (Con_101.eq_of_le_of_val_ge hf.le_map_iSup (sub_nonpos.1 (nonpos_of_arbitrarily_small_bounds hg (C := C) fun i => ?_))).symm
  exact (sub_le_sub_left (Con_101.val_mono (le_iSup (fun i => f (a i)) i)) _).trans (wed_100 _ _ (le_iSup a i))
private theorem map_filtered_inf_of_lipschitz {L' : Type*} [CompleteValuedLattice L'] {f : L → L'} (hf : Monotone f) {C : ℝ}
    (wed_100 : ∀ x y, y ≤ x → val (f x) - val (f y) ≤ C * (val x - val y)) (h : Directed (· ≥ ·) a) :
    f (⨅ i, a i) = ⨅ i, f (a i) := by
  have hl := is_glb_val_iinf h
  have hg : IsGLB (Set.range fun i => val (a i) - val (⨅ i, a i)) 0 :=
    ⟨Set.forall_mem_range.2 fun i => sub_nonneg.2 (hl.1 ⟨i, rfl⟩), fun c hc => by
      linarith [hl.2 (Set.forall_mem_range.2 fun i => le_sub_iff_add_le'.1 (hc ⟨i, rfl⟩))]⟩
  refine Con_101.eq_of_le_of_val_ge hf.map_iInf_le (sub_nonpos.1 (nonpos_of_arbitrarily_small_bounds hg (C := C) fun i => ?_))
  exact (sub_le_sub_right (Con_101.val_mono (iInf_le (fun i => f (a i)) i)) _).trans (wed_100 _ _ (iInf_le a i))
theorem inf_sup_of_directed (h : Directed (· ≤ ·) a) (b : L) : b ⊓ ⨆ i, a i = ⨆ i, b ⊓ a i := by
  refine map_directed_sup_of_lipschitz (f := fun x => b ⊓ x) (fun _ _ hxy => inf_le_inf_left b hxy) (C := 1) (fun x y hxy => ?_) h
  have h₁ := Con_101.rel_inf_le_2 x y b
  rw [Con_101.rel_eq_val_sub (inf_le_inf_right b hxy), Con_101.rel_eq_val_sub hxy, inf_comm x, inf_comm y] at h₁
  rwa [one_mul]
theorem sup_iinf_directed (h : Directed (· ≥ ·) a) (b : L) : b ⊔ ⨅ i, a i = ⨅ i, b ⊔ a i := by
  refine map_filtered_inf_of_lipschitz (f := fun x => b ⊔ x) (fun _ _ hxy => sup_le_sup_left hxy b) (C := 1) (fun x y hxy => ?_) h
  have h₁ := Con_101.rel_finset_sup_le_integral x y b
  rw [Con_101.rel_eq_val_sub (sup_le_sup_right hxy b), Con_101.rel_eq_val_sub hxy, sup_comm x, sup_comm y] at h₁
  rwa [one_mul]
theorem map_directed_sup {L' : Type*} [CompleteValuedLattice L'] {f : L → L'} (hf : Monotone f) {C : ℝ}
    (wed_100 : ∀ x y, y ≤ x → val (f x) - val (f y) ≤ C * (val x - val y)) (h : Directed (· ≤ ·) a) :
    f (⨆ i, a i) = ⨆ i, f (a i) := map_directed_sup_of_lipschitz hf wed_100 h
theorem map_directed_infimum {L' : Type*} [CompleteValuedLattice L'] {f : L → L'} (hf : Monotone f) {C : ℝ}
    (wed_100 : ∀ x y, y ≤ x → val (f x) - val (f y) ≤ C * (val x - val y)) (h : Directed (· ≥ ·) a) :
    f (⨅ i, a i) = ⨅ i, f (a i) := map_filtered_inf_of_lipschitz hf wed_100 h
end Directed
theorem tendsto_val_isup_of_monotone {ι : Type*} [SemilatticeSup ι] [Nonempty ι] {a : ι → L} (h : Monotone a) :
    Tendsto (fun i => val (a i)) atTop (𝓝 (val (⨆ i, a i))) :=
  tendsto_atTop_isLUB (fun _ _ hij => Con_101.val_mono (h hij)) (is_lub_val_directed_range h.directed_le)
theorem tendsto_val_iinf {ι : Type*} [SemilatticeSup ι] [Nonempty ι] {a : ι → L} (h : Antitone a) :
    Tendsto (fun i => val (a i)) atTop (𝓝 (val (⨅ i, a i))) :=
  tendsto_atTop_isGLB (fun _ _ hij => Con_101.val_mono (h hij)) (is_glb_val_iinf h.directed_ge)
theorem exists_finset_sup_approx_val {ι : Type*} (a : ι → L) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : Finset ι, val (⨆ i, a i) < val (s.sup a) + ε := by
  have mono : Monotone fun s : Finset ι => s.sup a := fun _ _ h => Finset.sup_mono h
  have hle : ⨆ i, a i ≤ ⨆ s : Finset ι, s.sup a := iSup_le fun i => le_iSup_of_le {i} Finset.sup_singleton.ge
  obtain ⟨_, ⟨s, rfl⟩, hs, -⟩ := (is_lub_val_directed_range mono.directed_le).exists_between (sub_lt_self _ hε)
  exact ⟨s, by linarith [Con_101.val_mono hle]⟩
theorem exists_finset_inf_val_lt {ι : Type*} (a : ι → L) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : Finset ι, val (s.inf a) < val (⨅ i, a i) + ε := by
  have anti : Antitone fun s : Finset ι => s.inf a := fun _ _ h => Finset.inf_mono h
  have hle : ⨅ s : Finset ι, s.inf a ≤ ⨅ i, a i := le_iInf fun i => iInf_le_of_le {i} Finset.inf_singleton.le
  obtain ⟨_, ⟨s, rfl⟩, -, hs⟩ := (is_glb_val_iinf anti.directed_ge).exists_between (lt_add_of_pos_right _ hε)
  exact ⟨s, by linarith [Con_101.val_mono hle]⟩
theorem exists_approximation_from_below {b a : L} (c : ℕ → Set.Icc b a) (h : Monotone c) :
    ∃ d : Set.Icc b a, (∀ n, c n ≤ d) ∧ Tendsto (fun n => val (c n).1 - val b) atTop (𝓝 (val d.1 - val b)) :=
  ⟨⟨⨆ n, (c n).1, le_iSup_of_le 0 (c 0).2.1, iSup_le fun n => (c n).2.2⟩, le_iSup fun n => (c n).1,
    (tendsto_val_isup_of_monotone (a := fun n => (c n).1) h).sub_const _⟩
theorem exists_approximation_from_above {b a : L} (c : ℕ → Set.Icc b a) (h : Antitone c) :
    ∃ d : Set.Icc b a, (∀ n, d ≤ c n) ∧ Tendsto (fun n => val (c n).1 - val b) atTop (𝓝 (val d.1 - val b)) :=
  ⟨⟨⨅ n, (c n).1, le_iInf fun n => (c n).2.1, iInf_le_of_le 0 (c 0).2.2⟩, iInf_le fun n => (c n).1,
    (tendsto_val_iinf (a := fun n => (c n).1) h).sub_const _⟩
@[reducible] def interval_lattice_valuation (b a : L) : Con_101 (Set.Icc b a) where
  val c := val c.1 - val b
  sym_101 c d := by
    have := Con_101.sym_101 c.1 d.1
    change val (c.1 ⊔ d.1) - _ + (val (c.1 ⊓ d.1) - _) = _
    linarith
  strict _ _ h := sub_lt_sub_right (Con_101.strict (L := L) h) _
  up c h _ := exists_approximation_from_below c h
  down c h _ := exists_approximation_from_above c h
instance complete_valued_lattice_interval (b a : L) [Fact (b ≤ a)] : CompleteValuedLattice (Set.Icc b a) :=
  @complete_valued_lattice_of_bot_zero (Set.Icc b a) _ _ (interval_lattice_valuation b a) (sub_self (val b))
theorem interval_value_formula {b a : L} [Fact (b ≤ a)] (c : Set.Icc b a) : val c = val c.1 - val b := rfl
end CompleteValuedLattice

theorem inf_sup_pairs_eq_sup {L α β : Type*} [Lattice L] [OrderBot L] [IsModularLattice L] [LinearOrder α] [LinearOrder β]
    {x : α → L} {y : β → L} (hx : Antitone x) (hy : Antitone y) (s t : Finset (α × β)) :
    (s.sup fun p => x p.1 ⊓ y p.2) ⊓ (t.sup fun p => x p.1 ⊓ y p.2) =
      (s ×ˢ t).sup fun q => x (max q.1.1 q.2.1) ⊓ y (max q.1.2 q.2.2) := NaturalDensity.sup_product_inf_eq_sup_max hx hy s t

end Ari_102
