module

public import P.EqOfAgreeOnFinset_M59895

@[expose] public section

open Finset
noncomputable section
namespace Ari_102.FiniteConfigurations.FiniteSetFamilies
open Flat (half_support_integral)
variable {Ω P P' : Type} [Fintype Ω] [Fintype P] [DecidableEq P] [Fintype P'] [DecidableEq P']
  {Z W : P → Type} {Z' : P' → Type}

open Classical in
def valuation_transfer_of_weights (w : Ω → ℚ) (f : ∀ p, Ω → Z p) (z : ∀ p, Z p) : ℚ := ∑ x, if ∀ p, z p = f p x then w x else 0

theorem ite_congr_of_iff {α : Type} {p q : Prop} {_ : Decidable p} {_ : Decidable q} (h : p ↔ q) {a b : α} :
    ite p a b = ite q a b := if_congr h rfl rfl

open Classical in
theorem weight_transfer_of_fiber_sum [∀ p, Fintype (Z p)] (w : Ω → ℚ) (f : ∀ p, Ω → Z p) (R : ∀ p, W p → Ω → Prop)
    (hR : ∀ p z x x', f p x = f p x' → R p z x → R p z x') {S : (∀ p, W p) → ℚ}
    (hS : ∀ z, S z = ∑ x, if ∀ p, R p (z p) x then w x else 0) : BasedComparisonFamily S (valuation_transfer_of_weights w f) := by
  refine ⟨fun p z b => if ∃ x, f p x = b ∧ R p z x then 1 else 0, fun z => ?_⟩
  simp only [hS, map_sum_bilinear_columns, valuation_transfer_of_weights, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_eq_single fun p => f p x]
  · have key : ∀ p, (∃ x', f p x' = f p x ∧ R p (z p) x') ↔ R p (z p) x :=
      fun p => ⟨fun ⟨x', h, h'⟩ => hR p _ x' x h h', fun h => ⟨x, rfl, h⟩⟩
    simp [key, Fintype.prod_boole]
  · intro b _ hb
    rw [ite_eq_right fun h => hb (funext h), mul_zero]
  · simp

omit [DecidableEq P] in
theorem exists_preimage_of_transfer_ne_zero {w : Ω → ℚ} {f : ∀ p, Ω → Z p} {z : ∀ p, Z p} (h : valuation_transfer_of_weights w f z ≠ 0) :
    ∃ x, ∀ p, z p = f p x := by
  obtain ⟨x, -, hx⟩ := exists_ne_zero_of_sum_ne_zero h
  exact ⟨x, by_contra fun h' => hx (ite_eq_right h')⟩

omit [DecidableEq P] in
theorem pushforward_ne_zero_of_separating {w : Ω → ℚ} {f : ∀ p, Ω → Z p} (hw : w ≠ 0) (hf : ∀ x x', (∀ p, f p x = f p x') → x = x') :
    valuation_transfer_of_weights w f ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hw
  refine Function.ne_iff.2 ⟨fun p => f p x, ?_⟩
  rw [valuation_transfer_of_weights, sum_eq_single x]
  · simpa using hx
  · exact fun x' _ h => ite_eq_right fun h' => h (hf x x' h').symm
  · simp

theorem comparison_of_constant_or_factor {Q : Type} (F : MonotoneTensorFunctional Q) [Nonempty P] [∀ p, Fintype (Z p)] [∀ p, Fintype (Z' p)] (w : Ω → ℚ)
    (f : ∀ p, Ω → Z p) (f' : ∀ p, Ω → Z' p) (y : P → Q) (y' : P' → Q)
    (h : ∀ p', (∀ x x', f' p' x = f' p' x') ∨ ∃ p, y p = y' p' ∧ ∀ x x', f p x = f p x' → f' p' x = f' p' x') :
    F.val (is_term_eval_section (valuation_transfer_of_weights w f') y') ≤ F.val (is_term_eval_section (valuation_transfer_of_weights w f) y) := by
  classical
  have h' : ∀ p', ∃ p, (∀ x x', f p x = f p x' → f' p' x = f' p' x') ∧
      ((∀ x x', f' p' x = f' p' x') ∨ y p = y' p') := fun p' => by
    rcases h p' with hc | ⟨p, hp, hr⟩
    exacts [⟨Classical.arbitrary P, fun x x' _ => hc x x', .inl hc⟩, ⟨p, hr, .inr hp⟩]
  choose π h_mem_1440 h_loc_5752 using h'
  have merge : F.val (is_term_eval_section (valuation_transfer_of_weights w f') (y ∘ π)) ≤ F.val (is_term_eval_section (valuation_transfer_of_weights w f) y) := by
    rw [← F.push']
    refine F.exists_residue_specialization (weight_transfer_of_fiber_sum w f (fun p (z : ∀ p', Z' p') x => ∀ p', π p' = p → z p' = f' p' x) ?_ fun z => ?_) y
    · rintro p z x x' hx hz p' rfl
      exact (hz p' rfl).trans (h_mem_1440 p' x x' hx)
    · refine sum_congr rfl fun x _ => ite_congr_of_iff ⟨?_, fun hz p' => hz _ p' rfl⟩
      rintro hz p p' rfl
      exact hz p'
  have move := F.eval_section_le_log_card_sum (valuation_transfer_of_weights w f') (y ∘ π) y' (fun p' => univ.image (f' p')) fun z hz p' => by
    obtain ⟨x, hx⟩ := exists_preimage_of_transfer_ne_zero hz
    exact mem_image.2 ⟨x, mem_univ _, (hx p').symm⟩
  rw [sum_eq_zero, add_zero] at move
  · exact move.trans merge
  intro p' _
  rcases h_loc_5752 p' with hc | hp
  · have hcard : #(univ.image (f' p')) ≤ 1 := card_le_one.2 (by simpa using hc)
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hcard with h0 | h0 <;> simp [h0]
  · rw [Function.comp, hp, F.dist_self_1, mul_zero]

scoped instance h_arg_2902 (s : Setoid Ω) : Fintype (Quotient s) := Fintype.ofFinite _

def lie_100 (s : Setoid Ω) : ℝ := Real.log (Nat.card (Quotient s))

def weighted_flat_value (G : Flat) (w : Ω → ℚ) (y : P → double_block_equiv) (κ : P → Setoid Ω) : ℝ :=
  G.val (is_term_eval_section (valuation_transfer_of_weights w fun p => Quotient.mk (κ p)) y)

def group_condition_finset_update (κ : P → Setoid Ω) (N : Finset P) (σ : Setoid Ω) (p : P) : Setoid Ω := if p ∈ N then κ p ⊓ σ else κ p

def compact_chart_density_gluing (y : P → double_block_equiv) (S : Finset P) : ℝ := witt_lift_binary_variable_weight (y '' S)

omit [Fintype Ω] in
theorem lie_word_functional_nonneg (s : Setoid Ω) : 0 ≤ lie_100 s := Real.log_natCast_nonneg _

theorem coordinate_functional_antitone {s s' : Setoid Ω} (h : s ≤ s') : lie_100 s' ≤ lie_100 s := by
  have hle : Nat.card (Quotient s') ≤ Nat.card (Quotient s) :=
    Nat.card_le_card_of_surjective (Quotient.map id h) fun a => Quotient.inductionOn a fun x => ⟨⟦x⟧, rfl⟩
  rcases Nat.eq_zero_or_pos (Nat.card (Quotient s')) with h0 | h0
  · rw [lie_100, h0, Nat.cast_zero, Real.log_zero]
    exact lie_word_functional_nonneg s
  · exact Real.log_le_log (by exact_mod_cast h0) (by exact_mod_cast hle)

omit [Fintype Ω] [Fintype P] in
theorem setoid_update_of_mem (κ : P → Setoid Ω) {N : Finset P} (σ : Setoid Ω) {p : P} (h : p ∈ N) :
    group_condition_finset_update κ N σ p = κ p ⊓ σ := ite_eq_left h

omit [Fintype Ω] [Fintype P] in
theorem finset_update_of_not_mem (κ : P → Setoid Ω) {N : Finset P} (σ : Setoid Ω) {p : P} (h : p ∉ N) :
    group_condition_finset_update κ N σ p = κ p := ite_eq_right h

omit [Fintype Ω] [Fintype P] in
theorem setoid_update_le (κ : P → Setoid Ω) (N : Finset P) (σ : Setoid Ω) (p : P) : group_condition_finset_update κ N σ p ≤ κ p := by
  unfold group_condition_finset_update
  split_ifs
  exacts [inf_le_left, le_rfl]

omit [Fintype Ω] [Fintype P] in
theorem le_setoid_finset_update {κ : P → Setoid Ω} {N : Finset P} {σ s : Setoid Ω} {p : P} (h : s ≤ κ p) (h' : p ∈ N → s ≤ σ) :
    s ≤ group_condition_finset_update κ N σ p := by
  unfold group_condition_finset_update
  split_ifs with hp
  exacts [le_inf h (h' hp), h]

omit [Fintype Ω] [Fintype P] in
theorem setoid_update_empty (κ : P → Setoid Ω) (σ : Setoid Ω) : group_condition_finset_update κ ∅ σ = κ := by
  funext p
  simp [group_condition_finset_update]

omit [Fintype Ω] [Fintype P] in
theorem setoid_update_insert (κ : P → Setoid Ω) (N : Finset P) (q : P) (σ : Setoid Ω) :
    group_condition_finset_update κ (insert q N) σ = group_condition_finset_update (group_condition_finset_update κ N σ) {q} σ := by
  funext p
  by_cases hq : p = q <;> by_cases hN : p ∈ N <;> simp_all [group_condition_finset_update]

omit [Fintype P] [DecidableEq P] in
theorem half_support_integral_eq_density (y : P → double_block_equiv) (S : Finset P) : (half_support_integral fun v : S => y v) = compact_chart_density_gluing y S := by
  rw [half_support_integral_eq_range, compact_chart_density_gluing, Set.image_eq_range]
  rfl

omit [Fintype P] [DecidableEq P] [DecidableEq P'] in
theorem chart_density_le_half_support_integral {y : P → double_block_equiv} {S : Finset P} {y' : P' → double_block_equiv} (h : ∀ p ∈ S, y p ∈ convexHull ℝ (Set.range y')) :
    compact_chart_density_gluing y S ≤ half_support_integral y' :=
  half_support_integral_eq_density y S ▸ half_support_integral_mono _ _ fun p => h p p.2

omit [Fintype P] [DecidableEq P] [DecidableEq P'] in
theorem half_support_integral_le_chart_density {y : P → double_block_equiv} {S : Finset P} {y' : P' → double_block_equiv} (h : ∀ i, ∃ p ∈ S, y p = y' i) : half_support_integral y' ≤ compact_chart_density_gluing y S :=
  half_support_integral_eq_density y S ▸ half_support_integral_mono _ _ fun i =>
    let ⟨p, hp, e⟩ := h i
    subset_convexHull ℝ _ ⟨⟨p, hp⟩, e⟩

variable (G : Flat) (w : Ω → ℚ)

theorem weighted_flat_value_antitone [Nonempty P] {y : P → double_block_equiv} {y' : P' → double_block_equiv} {κ : P → Setoid Ω} {κ' : P' → Setoid Ω}
    (h : ∀ p', κ' p' = ⊤ ∨ ∃ p, y p = y' p' ∧ κ p ≤ κ' p') : weighted_flat_value G w y' κ' ≤ weighted_flat_value G w y κ := by
  refine comparison_of_constant_or_factor G.toMonotoneTensorFunctional w _ _ y y' fun p' => (h p').imp (fun h0 x x' => Quotient.sound ?_) ?_
  · rw [h0]; trivial
  · rintro ⟨p, hp, hle⟩
    exact ⟨p, hp, fun x x' hx => Quotient.sound (hle (Quotient.exact hx))⟩

theorem weighted_flat_value_antitone_1 [Nonempty P] (y : P → double_block_equiv) {κ κ' : P → Setoid Ω} (h : ∀ p, κ p ≤ κ' p) :
    weighted_flat_value G w y κ' ≤ weighted_flat_value G w y κ :=
  weighted_flat_value_antitone G w fun p => .inr ⟨p, rfl, h p⟩

theorem valuation_transfer_eq_kernel_flat_value [Nonempty P] [∀ p, Fintype (Z p)] (f : ∀ p, Ω → Z p) (y : P → double_block_equiv) :
    G.val (is_term_eval_section (valuation_transfer_of_weights w f) y) = weighted_flat_value G w y fun p => Setoid.ker (f p) :=
  le_antisymm (comparison_of_constant_or_factor G.toMonotoneTensorFunctional w _ _ y y fun p => .inr ⟨p, rfl, fun _ _ h => Quotient.exact h⟩)
    (comparison_of_constant_or_factor G.toMonotoneTensorFunctional w _ _ y y fun p => .inr ⟨p, rfl, fun _ _ h => Quotient.sound h⟩)

theorem weighted_flat_nonpos_of_single_support (y : P → double_block_equiv) {κ : P → Setoid Ω} (u : P) (h : ∀ p ≠ u, κ p = ⊤) : weighted_flat_value G w y κ ≤ 0 := by
  have h1 : weighted_flat_value G w y κ ≤ weighted_flat_value G w (fun _ : Unit => y u) fun _ => κ u := weighted_flat_value_antitone G w fun p => by
    by_cases hp : p = u
    exacts [.inr ⟨(), by rw [hp], by rw [hp]⟩, .inl (h p hp)]
  exact h1.trans (G.number_field_polynomial_of_local_data _ _ fun _ _ => rfl).le

end Ari_102.FiniteConfigurations.FiniteSetFamilies
