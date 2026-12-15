module

public import P.NonnegOfInvariantApproximation_M05191
import P.SquareCornerBounds_M41162
import P.FamilyValueEqImageLift_M67288
import P.LeOfLinearLeAddLog_M37618

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace Ari_102.FiniteConfigurations
variable {B Z W V A : Type} {X : V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V]
  [DecidableEq V] [∀ v, Fintype (X v)] [Fintype A] [DecidableEq A]

def exists_bounded_integer_arrays (y : V → double_block_equiv) : Set double_block_equiv := convexHull ℝ (Set.range y)

def block_index_1 (y : V → double_block_equiv) (v : V) : exists_bounded_integer_arrays y := ⟨y v, subset_convexHull ℝ _ ⟨v, rfl⟩⟩

def block_family_condition (R : Set double_block_equiv) (K : B → Set double_block_equiv) : Prop :=
  ∀ b, (K b).Nonempty ∧ IsCompact (K b) ∧ Convex ℝ (K b) ∧ K b ⊆ R

def SmallRangeSequence (F : Flat) {R : Set double_block_equiv} {G : ℝ} (K : B → Set double_block_equiv) (ψ : LabelledConfigurationFunctional R B G) : Prop :=
  ψ.edge_embedding_compatible F.toMonotoneTensorFunctional Subtype.val id ∧
    ∀ (b : B) (A : Type) [Fintype A] [DecidableEq A] (pos : A → R), (∀ a, (pos a : double_block_equiv) ∈ K b) → ψ.I b pos ≤ witt_lift_binary_variable_weight (K b)

def projective_residue_value (F : Flat) (T : Inv_100 B Z W V X) (y : V → double_block_equiv) (K : B → Set double_block_equiv) : ℝ :=
  sInf {r | ∃ ψ : LabelledConfigurationFunctional (exists_bounded_integer_arrays y) B (Flat.half_support_integral y), SmallRangeSequence F K ψ ∧ r = ψ.val T (block_index_1 y)}

variable (F : Flat) {T : Inv_100 B Z W V X} {y : V → double_block_equiv}

omit [Fintype B] [DecidableEq B] [Fintype A] [DecidableEq A] in
private theorem range_fiber_eq_specialization {R : Set double_block_equiv} (node : A → B) (pos : A → R) (b : B) :
    Set.range (Subtype.val ∘ fun a : {a // node a = b} => pos a) = recursive_specialization node (Subtype.val ∘ pos) b :=
  (Set.image_eq_range (Subtype.val ∘ pos) {a | node a = b}).symm

theorem fiber_weight_le_of_surjective {R : Set double_block_equiv} {G : ℝ} (hG : 0 < G) {ψ : LabelledConfigurationFunctional R B G} (h : ψ.edge_embedding_compatible F.toMonotoneTensorFunctional Subtype.val id)
    {node : A → B} (hn : Function.Surjective node) (pos : A → R)
    (hI : ∀ b, ψ.I b (fun a : {a // node a = b} => pos a) ≤ witt_lift_binary_variable_weight (recursive_specialization node (Subtype.val ∘ pos) b)) :
    SmallRangeSequence F (fun b => convexHull ℝ (recursive_specialization node (Subtype.val ∘ pos) b)) ψ := by
  refine ⟨h, fun b A' _ _ pos' hp => ?_⟩
  have eva_108 : Nonempty {a // node a = b} := ⟨⟨_, (hn b).choose_spec⟩⟩
  have hfin : (recursive_specialization node (Subtype.val ∘ pos) b).Finite := (Set.toFinite _).image _
  have h_loc_3797 := FiniteCounting_1.integral_le_cutoff_plus_remainder hG h b (isBounded_convexHull.2 hfin.isBounded) pos' hp
    (fun a : {a // node a = b} => pos a) fun a => subset_convexHull ℝ _ ⟨a, a.2, rfl⟩
  rw [range_fiber_eq_specialization] at h_loc_3797
  linarith [hI b]

theorem SmallRangeSequence.tensor_condition_of_node_mem {R : Set double_block_equiv} {G : ℝ} (hG : 0 < G) {K : B → Set double_block_equiv} {ψ : LabelledConfigurationFunctional R B G} (h : SmallRangeSequence F K ψ)
    (h0 : T ≠ 0) (y : V → R) (node : A → B) (pos : A → R) (hp : ∀ a, (pos a : double_block_equiv) ∈ K (node a)) :
    tensor_family_condition F.toMonotoneTensorFunctional T (Subtype.val ∘ y) node (Subtype.val ∘ pos) (ψ.val T y) fun b => witt_lift_binary_variable_weight (K b) := by
  intro M _ analytic_polynomial_bound_3 u θ eva_108
  rw [← Sum.comp_elim, ← h.1]
  refine (ψ.arithmetic_parameter_estimate _ _ u θ).trans ?_
  rw [Function.id_comp, ψ.eval_extended_family_eq_sum hG h0 y node pos analytic_polynomial_bound_3 (FiniteCounting_1.analytic_polynomial_set_nonempty eva_108)]
  refine add_le_add le_rfl (sum_le_sum fun b _ => ?_)
  exact mul_le_mul_of_nonneg_right (h.2 b _ _ fun ⟨a, ha⟩ => ha ▸ hp a) (Real.log_natCast_nonneg _)

private theorem SmallRangeSequence.mono {R : Set double_block_equiv} {G : ℝ} (hG : 0 < G) {K K' : B → Set double_block_equiv} {ψ : LabelledConfigurationFunctional R B G} (h : SmallRangeSequence F K ψ)
    (hK : block_family_condition R K) (hK' : block_family_condition R K') (h_le_7632 : ∀ b, K b ⊆ K' b) : SmallRangeSequence F K' ψ := by
  classical
  refine ⟨h.1, fun b A _ _ pos hp => le_of_forall_pos_le_add fun ε hε => ?_⟩
  obtain ⟨S, hS, hSK, hV⟩ := exists_finite_approximation (hK b).2.1.isBounded (hK b).1 hε
  have eva_108 : Nonempty S := hS.coe_sort
  let pos' : S → R := fun p => ⟨p, (hK b).2.2.2 (hSK p.2)⟩
  have h_loc_3797 := FiniteCounting_1.integral_le_cutoff_plus_remainder hG h.1 b (hK' b).2.1.isBounded pos hp pos' fun p => h_le_7632 b (hSK p.2)
  rw [show Set.range (Subtype.val ∘ pos') = S from Subtype.range_val] at h_loc_3797
  linarith [h.2 b S pos' fun p => hSK p.2]

private theorem block_family_of_ultrafilter {R : Set double_block_equiv} {G : ℝ} (hG : 0 < G) (𝒰 : Ultrafilter ℕ) (Ψ : ℕ → LabelledConfigurationFunctional R B G)
    (hΨ : ∀ i, (Ψ i).edge_embedding_compatible F.toMonotoneTensorFunctional Subtype.val id) {K : B → Set double_block_equiv}
    (hI : ∀ (b : B) (A : Type) [Fintype A] [DecidableEq A] (pos : A → R), (∀ a, (pos a : double_block_equiv) ∈ K b) →
      ∀ ε > 0, ∀ᶠ i in (𝒰 : Filter ℕ), (Ψ i).I b pos ≤ witt_lift_binary_variable_weight (K b) + ε)
    (y : V → R) {s : ℝ} (hs : ∀ ε > 0, ∀ᶠ i in (𝒰 : Filter ℕ), (Ψ i).val T y ≤ s + ε) :
    ∃ ψ : LabelledConfigurationFunctional R B G, SmallRangeSequence F K ψ ∧ ψ.val T y ≤ s := by
  obtain ⟨ψ, hψ⟩ := LabelledConfigurationFunctional.exists_ultralimit_functional hG 𝒰 Ψ
  refine ⟨ψ, ⟨fun S y' => ?_, fun b A _ _ pos hp => ?_⟩, ?_⟩
  · exact tendsto_nhds_unique (hψ _ _) (tendsto_const_nhds.congr fun i => (hΨ i S y').symm)
  · exact le_of_forall_pos_le_add fun ε hε => le_of_tendsto ((hψ _ _).div_const _) (hI b A pos hp ε hε)
  · exact le_of_forall_pos_le_add fun ε hε => le_of_tendsto (hψ _ _) (hs ε hε)

private theorem eventually_reciprocal_small {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i : ℕ in (hyperfilter ℕ : Filter ℕ), 1 / ((i : ℝ) + 1) ≤ ε :=
  (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (eventually_le_nhds hε)).filter_mono
    (Nat.hyperfilter_le_atTop)

theorem projective_residue_value_le {K : B → Set double_block_equiv} {ψ : LabelledConfigurationFunctional (exists_bounded_integer_arrays y) B (Flat.half_support_integral y)} (h : SmallRangeSequence F K ψ) :
    projective_residue_value F T y K ≤ ψ.val T (block_index_1 y) :=
  csInf_le ⟨0, by rintro _ ⟨ψ', -, rfl⟩; exact ψ'.nonneg_of_invariant_approximation _ _⟩ ⟨ψ, h, rfl⟩

omit [Fintype B] [DecidableEq B] [DecidableEq V] in
private theorem constant_block_family [Nonempty V] : block_family_condition (exists_bounded_integer_arrays y) fun _ : B => exists_bounded_integer_arrays y := fun _ =>
  ⟨(Set.range_nonempty y).mono (subset_convexHull ℝ _), (Set.finite_range y).isCompact_convexHull ℝ,
    convex_convexHull ℝ _, subset_rfl⟩

omit [DecidableEq V] in
private theorem nonempty_of_positive_support_integral (hy : 0 < Flat.half_support_integral y) : Nonempty V := by
  by_contra hV
  rw [not_nonempty_iff] at hV
  rw [Subsingleton.elim y fun _ => 0, half_support_integral_const] at hy
  exact lt_irrefl _ hy

omit [DecidableEq V] in
private theorem family_le_half_support_integral (pos : A → exists_bounded_integer_arrays y) : F.g (Subtype.val ∘ pos) ≤ Flat.half_support_integral y := by
  rw [FiniteCounting_1.family_value_eq_image_lift, ← half_support_integral_eq_range]
  exact half_support_integral_mono _ _ fun a => (pos a).2

section
variable (h0 : T ≠ 0) (hy : 0 < Flat.half_support_integral y)
include h0 hy

private theorem exists_compatible_edge_embedding (node : A → B) (pos : A → exists_bounded_integer_arrays y) {s : ℝ} {r : B → ℝ}
    (h : ∀ n : ℕ, tensor_family_condition F.toMonotoneTensorFunctional (T.exists_uniform_valuation_bound_of_is_algebraic n) y node (Subtype.val ∘ pos) (n * s) r) :
    ∃ ψ : LabelledConfigurationFunctional (exists_bounded_integer_arrays y) B (Flat.half_support_integral y), ψ.edge_embedding_compatible F.toMonotoneTensorFunctional Subtype.val id ∧ ψ.val T (block_index_1 y) ≤ s ∧
      ∀ b, ψ.I b (fun a : {a // node a = b} => pos a) ≤ r b :=
  have := nonempty_of_positive_support_integral hy
  exists_compatible_labelled_functional F.toMonotoneTensorFunctional Subtype.val hy (fun _ _ _ => family_le_half_support_integral F) h0 (block_index_1 y) node pos s r h

private theorem exists_small_range_sequence {K : B → Set double_block_equiv} (hK : block_family_condition (exists_bounded_integer_arrays y) K) :
    ∃ ψ : LabelledConfigurationFunctional (exists_bounded_integer_arrays y) B (Flat.half_support_integral y), SmallRangeSequence F K ψ := by
  choose c hc using fun b => (hK b).1
  let pos : B → exists_bounded_integer_arrays y := fun b => ⟨c b, (hK b).2.2.2 (hc b)⟩
  obtain ⟨C, -, hC⟩ := FiniteCounting_1.tensor_family_pow F.toMonotoneTensorFunctional T y c
  obtain ⟨ψ, hψ, -, hI⟩ := exists_compatible_edge_embedding F h0 hy id pos (hC B id)
  refine ⟨ψ, hψ, fun b A _ _ pos' hp => ?_⟩
  have eva_108 : Nonempty {a // id a = b} := ⟨⟨b, rfl⟩⟩
  have h_loc_3797 := FiniteCounting_1.integral_le_cutoff_plus_remainder hy hψ b (hK b).2.1.isBounded pos' hp (fun a : {a // id a = b} => pos a)
    fun ⟨a, ha⟩ => ha ▸ hc a
  have hV := bounded_set_functional_nonneg (Set.finite_range (Subtype.val ∘ fun a : {a // id a = b} => pos a)).isBounded
  have hI0 : ψ.I b (fun a : {a // id a = b} => pos a) ≤ 0 := hI b
  linarith

theorem exists_integral_derivation_witness {K : B → Set double_block_equiv} (hK : block_family_condition (exists_bounded_integer_arrays y) K) :
    ∃ ψ : LabelledConfigurationFunctional (exists_bounded_integer_arrays y) B (Flat.half_support_integral y), SmallRangeSequence F K ψ ∧ ψ.val T (block_index_1 y) = projective_residue_value F T y K := by
  obtain ⟨h_loc_16503, h_loc_20390⟩ := exists_small_range_sequence F h0 hy hK
  have hseq : ∀ i : ℕ, ∃ ψ : LabelledConfigurationFunctional (exists_bounded_integer_arrays y) B (Flat.half_support_integral y), SmallRangeSequence F K ψ ∧
      ψ.val T (block_index_1 y) < projective_residue_value F T y K + 1 / ((i : ℝ) + 1) := fun i => by
    obtain ⟨_, ⟨ψ, hψ, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt (s := {r | ∃ ψ : LabelledConfigurationFunctional (exists_bounded_integer_arrays y) B (Flat.half_support_integral y),
      SmallRangeSequence F K ψ ∧ r = ψ.val T (block_index_1 y)}) ⟨_, h_loc_16503, h_loc_20390, rfl⟩ (lt_add_of_pos_right _ Nat.one_div_pos_of_nat)
    exact ⟨ψ, hψ, hlt⟩
  choose Ψ hΨ com_102 using hseq
  obtain ⟨ψ, hψ, hle⟩ := block_family_of_ultrafilter F (T := T) (K := K) hy (hyperfilter ℕ) Ψ (fun i => (hΨ i).1)
    (fun b A _ _ pos hp ε hε => Eventually.of_forall fun i => by linarith [(hΨ i).2 b A pos hp]) (block_index_1 y)
    (s := projective_residue_value F T y K) fun ε hε => (eventually_reciprocal_small hε).mono fun i hi => by linarith [com_102 i]
  exact ⟨ψ, hψ, hle.antisymm (projective_residue_value_le F hψ)⟩

theorem projective_residue_value_antitone {K K' : B → Set double_block_equiv} (hK : block_family_condition (exists_bounded_integer_arrays y) K) (hK' : block_family_condition (exists_bounded_integer_arrays y) K')
    (h : ∀ b, K b ⊆ K' b) : projective_residue_value F T y K' ≤ projective_residue_value F T y K := by
  obtain ⟨ψ, hψ, com_102⟩ := exists_integral_derivation_witness F h0 hy hK
  exact com_102 ▸ projective_residue_value_le F (hψ.mono F hy hK hK' h)

theorem differential_section_estimate {ε : ℝ} (hε : 0 < ε) : ∃ ν > 0, ∃ u θ, (∀ b z, θ b z = 0 ∨ θ b z = 1) ∧
    (T.exists_uniform_valuation_bound_of_is_algebraic ν).differential_family_estimate u θ ≠ 0 ∧
    ν * (projective_residue_value F T y (fun _ => exists_bounded_integer_arrays y) - ε) ≤ F.val (is_term_eval_section ((T.exists_uniform_valuation_bound_of_is_algebraic ν).differential_family_estimate u θ) y) := by
  by_contra hcon
  push Not at hcon
  have hV := nonempty_of_positive_support_integral hy
  have szp_100 := FiniteCounting_1.tensor_power_valuation_estimate F.toMonotoneTensorFunctional y fun ν hν u θ hθ eva_108 => (hcon ν hν u θ hθ eva_108).le
  let pos : B × V → exists_bounded_integer_arrays y := fun a => block_index_1 y a.2
  obtain ⟨ψ, hψ, com_102, hI⟩ := exists_compatible_edge_embedding F h0 hy Prod.fst pos fun n =>
    FiniteCounting_1.tensor_condition_of_differential_bound F.toMonotoneTensorFunctional y Prod.fst (Subtype.val ∘ pos)
      (Sum.comp_elim Subtype.val (block_index_1 y) pos ▸ family_le_half_support_integral F (Sum.elim (block_index_1 y) pos)) (szp_100 n)
  have h_loc_20633 : ∀ b, recursive_specialization Prod.fst (Subtype.val ∘ pos) b = Set.range y := fun b =>
    Set.ext fun p => ⟨fun ⟨a, _, h⟩ => ⟨a.2, h⟩, fun ⟨v, h⟩ => ⟨(b, v), rfl, h⟩⟩
  have hadm := fiber_weight_le_of_surjective F hy hψ Prod.fst_surjective pos fun b => by
    rw [h_loc_20633, ← half_support_integral_eq_range]
    exact hI b
  simp only [h_loc_20633] at hadm
  have hle : projective_residue_value F T y (fun _ => exists_bounded_integer_arrays y) ≤ ψ.val T (block_index_1 y) := projective_residue_value_le F hadm
  linarith

private theorem projective_residue_limit_bound {L : B → Set double_block_equiv} (hL : block_family_condition (exists_bounded_integer_arrays y) L) (parity_subring : ℕ → B → Set double_block_equiv)
    (hKs : ∀ i, block_family_condition (exists_bounded_integer_arrays y) (parity_subring i)) (hsub : ∀ i b, parity_subring i b ⊆ L b) {s m : ℝ}
    (hs : ∀ i : ℕ, projective_residue_value F T y (parity_subring i) ≤ s + 1 / ((i : ℝ) + 1))
    (hm : ∀ i : ℕ, ∑ b, witt_lift_binary_variable_weight (parity_subring i b) ≤ m + 1 / ((i : ℝ) + 1)) :
    ∃ K, block_family_condition (exists_bounded_integer_arrays y) K ∧ (∀ b, K b ⊆ L b) ∧ projective_residue_value F T y K ≤ s ∧ ∑ b, witt_lift_binary_variable_weight (K b) ≤ m := by
  choose K hK h_loc_19040 using fun b => FiniteCounting_1.exists_compact_convex_limit (hyperfilter ℕ) (hL b).2.1 (fun i => parity_subring i b) fun i =>
    ⟨(hKs i b).1, (hKs i b).2.1, (hKs i b).2.2.1, hsub i b⟩
  refine ⟨K, fun b => ⟨(hK b).1, (hK b).2.1, (hK b).2.2.1, (hK b).2.2.2.trans (hL b).2.2.2⟩,
    fun b => (hK b).2.2.2, ?_, ?_⟩
  · choose Ψ hΨ com_102 using fun i => exists_integral_derivation_witness F h0 hy (hKs i)
    refine (block_family_of_ultrafilter F (T := T) (K := K) hy (hyperfilter ℕ) Ψ (fun i => (hΨ i).1)
      (fun b A _ _ pos hp ε hε => ?_) (block_index_1 y) (s := s) fun ε hε => (eventually_reciprocal_small hε).mono fun i hi => by
        linarith [com_102 i, hs i]).elim fun ψ hψ => (projective_residue_value_le F hψ.1).trans hψ.2
    have hc : 0 < Real.pi + Fintype.card A := by positivity
    filter_upwards [h_loc_19040 b _ (div_pos hε hc)] with i hi
    choose q hq hd using fun a => hi.1 _ (hp a)
    have h1 := FiniteCounting_1.index_le_of_dist_le hy (hΨ i).1 b pos (fun a => ⟨q a, (hKs i b).2.2.2 (hq a)⟩) hd
    have h2 := (hΨ i).2 b A (fun a => ⟨q a, (hKs i b).2.2.2 (hq a)⟩) hq
    have h3 := width_le_add_pi_mul (hK b).2.1.isBounded (div_pos hε hc).le hi.2
    have h4 := mul_div_cancel₀ ε hc.ne'
    linarith
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    have hc : 0 < 1 + Fintype.card B * Real.pi := by positivity
    have hδ := div_pos hε hc
    obtain ⟨i, hi, h_loc_11564⟩ := ((eventually_reciprocal_small hδ).and (eventually_all.2 fun b => h_loc_19040 b _ hδ)).exists
    have h1 := sum_le_sum fun b (_ : b ∈ univ) => width_le_add_pi_mul (hKs i b).2.1.isBounded hδ.le (h_loc_11564 b).1
    rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul] at h1
    have h2 := mul_div_cancel₀ ε hc.ne'
    linarith [hm i]

private theorem exists_block_family_with_residue_bound : ∃ K : B → Set double_block_equiv, block_family_condition (exists_bounded_integer_arrays y) K ∧
    projective_residue_value F T y K ≤ projective_residue_value F T y (fun _ => exists_bounded_integer_arrays y) ∧ ∀ K' : B → Set double_block_equiv, block_family_condition (exists_bounded_integer_arrays y) K' →
      projective_residue_value F T y K' ≤ projective_residue_value F T y (fun _ => exists_bounded_integer_arrays y) → ∑ b, witt_lift_binary_variable_weight (K b) ≤ ∑ b, witt_lift_binary_variable_weight (K' b) := by
  have hV := nonempty_of_positive_support_integral hy
  let D : Set ℝ := {r | ∃ K : B → Set double_block_equiv, block_family_condition (exists_bounded_integer_arrays y) K ∧
    projective_residue_value F T y K ≤ projective_residue_value F T y (fun _ => exists_bounded_integer_arrays y) ∧ r = ∑ b, witt_lift_binary_variable_weight (K b)}
  have eva_108 : D.Nonempty := ⟨_, _, constant_block_family, le_rfl, rfl⟩
  have hbdd : BddBelow D := ⟨0, by
    rintro _ ⟨K, hK, -, rfl⟩
    exact sum_nonneg fun b _ => bounded_set_functional_nonneg (hK b).2.1.isBounded⟩
  choose r hr hlt using fun i : ℕ => exists_lt_of_csInf_lt eva_108
    (lt_add_of_pos_right _ (Nat.one_div_pos_of_nat (n := i)))
  choose parity_subring hKs hΦ hsum using hr
  obtain ⟨K, hK, -, h_loc_14939, hKV⟩ := projective_residue_limit_bound F h0 hy constant_block_family parity_subring hKs (fun i b => (hKs i b).2.2.2)
    (fun i => (hΦ i).trans (le_add_of_nonneg_right Nat.one_div_pos_of_nat.le)) fun i => hsum i ▸ (hlt i).le
  exact ⟨K, hK, h_loc_14939, fun K' hK' h => hKV.trans (csInf_le hbdd ⟨K', hK', h, rfl⟩)⟩

theorem le_sum_weight_differences : ∃ K : B → Set double_block_equiv, block_family_condition (exists_bounded_integer_arrays y) K ∧
    projective_residue_value F T y K = projective_residue_value F T y (fun _ => exists_bounded_integer_arrays y) ∧ ∀ δ > 0, ∃ θ > 0, ∀ K' : B → Set double_block_equiv,
      block_family_condition (exists_bounded_integer_arrays y) K' → (∀ b, K' b ⊆ K b) → δ ≤ ∑ b, (witt_lift_binary_variable_weight (K b) - witt_lift_binary_variable_weight (K' b)) →
      projective_residue_value F T y K + θ ≤ projective_residue_value F T y K' := by
  have hV := nonempty_of_positive_support_integral hy
  obtain ⟨K, hK, hΦ, h_loc_11777⟩ := exists_block_family_with_residue_bound F h0 hy
  refine ⟨K, hK, hΦ.antisymm (projective_residue_value_antitone F h0 hy hK constant_block_family fun b => (hK b).2.2.2), fun δ hδ => ?_⟩
  by_contra hcon
  push Not at hcon
  choose parity_subring hKs hsub h_loc_20176 hlt using fun i : ℕ => hcon _ (Nat.one_div_pos_of_nat (n := i))
  obtain ⟨K', hK', -, h_analytic_55, hV'⟩ := projective_residue_limit_bound F h0 hy hK parity_subring hKs hsub (fun i => (hlt i).le)
    (m := ∑ b, witt_lift_binary_variable_weight (K b) - δ) fun i => by
      have h := h_loc_20176 i
      rw [sum_sub_distrib] at h
      linarith [Nat.one_div_pos_of_nat (α := ℝ) (n := i)]
  linarith [h_loc_11777 K' hK' (h_analytic_55.trans hΦ)]

private theorem tensor_family_condition_of_block_family {K P : B → Set double_block_equiv} (hK : block_family_condition (exists_bounded_integer_arrays y) K) {c : B → double_block_equiv} (hc : ∀ b, c b ∈ K b)
    {C τ η : ℝ} (hC : ∀ (A : Type) [Fintype A] [DecidableEq A] (node : A → B) (n : ℕ),
      tensor_family_condition F.toMonotoneTensorFunctional (T.exists_uniform_valuation_bound_of_is_algebraic n) y node (c ∘ node) (n * C) 0) (h_le_4907 : 0 ≤ τ) (hτ1 : τ ≤ 1) (hη : 0 < η)
    (hP : ∀ b, Bornology.IsBounded (P b)) (hKP : ∀ b, FiniteCounting_1.exi_100 (c b) τ '' K b ⊆ P b) :
    ∃ ψ : LabelledConfigurationFunctional (exists_bounded_integer_arrays y) B (Flat.half_support_integral y), ψ.edge_embedding_compatible F.toMonotoneTensorFunctional Subtype.val id ∧
      ψ.val T (block_index_1 y) ≤ (1 - τ) * projective_residue_value F T y K + τ * C ∧
      ∀ (b : B) (A : Type) [Fintype A] [DecidableEq A] (pos : A → exists_bounded_integer_arrays y), (∀ a, (pos a : double_block_equiv) ∈ P b) →
        ψ.I b pos ≤ witt_lift_binary_variable_weight (P b) + η := by
  classical
  obtain ⟨h_loc_16503, h_loc_20390, com_102⟩ := exists_integral_derivation_witness F h0 hy hK
  choose S hS hSK hV using fun b => exists_finite_approximation (hK b).2.1.isBounded (hK b).1 hη
  have hmem : ∀ a : Σ b, S b, (a.2 : double_block_equiv) ∈ K a.1 := fun a => hSK a.1 a.2.2
  let h_loc_21165 : (Σ b, S b) → exists_bounded_integer_arrays y := fun a => ⟨a.2, (hK a.1).2.2.2 (hmem a)⟩
  let pos₁ : (Σ b, S b) → exists_bounded_integer_arrays y := fun a => ⟨FiniteCounting_1.exi_100 (c a.1) τ a.2,
    (hK a.1).2.2.2 ((hK a.1).2.2.1 (hmem a) (hc a.1) (sub_nonneg.2 hτ1) h_le_4907 (sub_add_cancel 1 τ))⟩
  obtain ⟨ψ, hψ, hle, hI⟩ := exists_compatible_edge_embedding F h0 hy Sigma.fst pos₁ (s := (1 - τ) * projective_residue_value F T y K + τ * C)
    (r := fun b => (1 - τ) * witt_lift_binary_variable_weight (K b)) fun n => by
      have h := FiniteCounting_1.tensor_condition_interpolation (h_loc_20390.tensor_condition_of_node_mem F hy (FiniteCounting_1.siegel_pow_ne_zero h0 n) (block_index_1 y) Sigma.fst h_loc_21165 hmem)
        (hC _ Sigma.fst n) h_le_4907 hτ1
      rw [h_loc_16503.pow, com_102, mul_left_comm, mul_left_comm τ, ← mul_add] at h
      simpa only [Pi.zero_apply, mul_zero, add_zero] using! h
  refine ⟨ψ, hψ, hle, fun b A _ _ pos hp => ?_⟩
  have eva_108 : Nonempty {a : Σ b, S b // a.1 = b} := ⟨⟨⟨b, _, (hS b).choose_spec⟩, rfl⟩⟩
  have hrange : Set.range (Subtype.val ∘ fun a : {a : Σ b, S b // a.1 = b} => pos₁ a) =
      FiniteCounting_1.exi_100 (c b) τ '' S b := Set.ext fun p =>
    ⟨fun ⟨⟨⟨_, q⟩, rfl⟩, h⟩ => ⟨q, q.2, h⟩, fun ⟨q, hq, h⟩ => ⟨⟨⟨b, q, hq⟩, rfl⟩, h⟩⟩
  have h_loc_3797 := FiniteCounting_1.integral_le_cutoff_plus_remainder hy hψ b (hP b) pos hp (fun a : {a : Σ b, S b // a.1 = b} => pos₁ a)
    fun a => hKP b (Set.image_mono (hSK b) (hrange.le ⟨a, rfl⟩))
  rw [hrange, FiniteCounting_1.width_image_homothety (S b).finite_toSet.isBounded (hS b) _ hτ1] at h_loc_3797
  nlinarith [hI b, hV b, mul_nonneg h_le_4907 hη.le]

private theorem tensor_family_condition_reindex {K P : B → Set double_block_equiv} (hK : block_family_condition (exists_bounded_integer_arrays y) K) {c : B → double_block_equiv} (hc : ∀ b, c b ∈ K b)
    {C τ : ℝ} (hC : ∀ (A : Type) [Fintype A] [DecidableEq A] (node : A → B) (n : ℕ),
      tensor_family_condition F.toMonotoneTensorFunctional (T.exists_uniform_valuation_bound_of_is_algebraic n) y node (c ∘ node) (n * C) 0) (h_le_4907 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (hP : ∀ b, Bornology.IsBounded (P b)) (hKP : ∀ b, FiniteCounting_1.exi_100 (c b) τ '' K b ⊆ P b) :
    projective_residue_value F T y P ≤ (1 - τ) * projective_residue_value F T y K + τ * C := by
  choose Ψ hΨ com_102 hI using fun i : ℕ =>
    tensor_family_condition_of_block_family F h0 hy hK hc hC h_le_4907 hτ1 (Nat.one_div_pos_of_nat (n := i)) hP hKP
  obtain ⟨ψ, hψ, hle⟩ := block_family_of_ultrafilter F (T := T) (K := P) hy (hyperfilter ℕ) Ψ hΨ
    (fun b A _ _ pos hp ε hε => (eventually_reciprocal_small hε).mono fun i hi => by linarith [hI i b A pos hp])
    (block_index_1 y) fun ε hε => Eventually.of_forall fun i => (com_102 i).trans (le_add_of_nonneg_right hε.le)
  exact (projective_residue_value_le F hψ).trans hle

theorem projective_residue_convex_hull_le {K : B → Set double_block_equiv} (hK : block_family_condition (exists_bounded_integer_arrays y) K) {ε : ℝ} (hε : 0 < ε) :
    ∃ S : B → Finset double_block_equiv, (∀ b, (S b).Nonempty ∧ (S b : Set double_block_equiv) ⊆ K b) ∧
      projective_residue_value F T y (fun b => convexHull ℝ (S b : Set double_block_equiv)) ≤ projective_residue_value F T y K + ε := by
  choose c hc exists_mvpolynomial_of_bivariate using fun b => FiniteCounting_1.exists_finite_inner_approximation (hK b).1 (hK b).2.1 (hK b).2.2.1
  obtain ⟨C, analytic_geometry, hC⟩ := FiniteCounting_1.tensor_family_pow F.toMonotoneTensorFunctional T y c
  have h_lt_236 : 0 < C + ε := by positivity
  have h_le_4907 : 0 < ε / (C + ε) := div_pos hε h_lt_236
  have hτ1 : ε / (C + ε) ≤ 1 := (div_le_one h_lt_236).2 (le_add_of_nonneg_left analytic_geometry)
  choose S hS hSK h_loc_20812 using fun b => exists_mvpolynomial_of_bivariate b _ h_le_4907 hτ1
  refine ⟨S, fun b => ⟨hS b, hSK b⟩, (tensor_family_condition_reindex F h0 hy hK hc hC h_le_4907.le hτ1
    (fun b => isBounded_convexHull.2 (S b).finite_toSet.isBounded) h_loc_20812).trans ?_⟩
  obtain ⟨ψ, -, com_102⟩ := exists_integral_derivation_witness F h0 hy hK
  have hΦ : 0 ≤ projective_residue_value F T y K := com_102 ▸ ψ.nonneg_of_invariant_approximation _ _
  have h_loc_13545 := div_mul_cancel₀ ε h_lt_236.ne'
  nlinarith [mul_nonneg h_le_4907.le hΦ, mul_pos h_le_4907 hε]
end

end Ari_102.FiniteConfigurations
