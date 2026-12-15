module

public import P.NonnegOfInvariantApproximation_M05191
import P.SquareCornerBounds_M41162
import P.FamilyValueEqImageLift_M67288
import P.LeOfLinearLeAddLog_M37618

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace Ari_102.FiniteConfigurations
variable {B Z W V A : Type} {X : V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W]
  [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [Fintype A] [DecidableEq A]

def exists_bounded_integer_arrays (y : V → double_block_equiv) : Set double_block_equiv := convexHull ℝ (Set.range y)

def block_index_1 (y : V → double_block_equiv) (v : V) : exists_bounded_integer_arrays y := ⟨y v, subset_convexHull ℝ _ ⟨v, rfl⟩⟩

def block_family_condition (R : Set double_block_equiv) (K : B → Set double_block_equiv) : Prop :=
  ∀ b, (K b).Nonempty ∧ IsCompact (K b) ∧ Convex ℝ (K b) ∧ K b ⊆ R

def SmallRangeSequence (F : Flat) {R : Set double_block_equiv} {G : ℝ} (K : B → Set double_block_equiv) (ψ : LabelledConfigurationFunctional R B G) : Prop :=
  ψ.edge_embedding_compatible F.toMonotoneTensorFunctional Subtype.val id ∧
    ∀ (b : B) (A : Type) [Fintype A] [DecidableEq A] (pos : A → R), (∀ a, (pos a : double_block_equiv) ∈ K b) →
      ψ.I b pos ≤ witt_lift_binary_variable_weight (K b)

def projective_residue_value (F : Flat) (T : Inv_100 B Z W V X) (y : V → double_block_equiv) (K : B → Set double_block_equiv) : ℝ :=
  sInf {r | ∃ ψ : LabelledConfigurationFunctional (exists_bounded_integer_arrays y) B (Flat.half_support_integral y), SmallRangeSequence F K ψ ∧ r = ψ.val T (block_index_1 y)}

variable (F : Flat) {T : Inv_100 B Z W V X} {y : V → double_block_equiv}

theorem fiber_weight_le_of_surjective {R : Set double_block_equiv} {G : ℝ} (hG : 0 < G) {ψ : LabelledConfigurationFunctional R B G}
    (h : ψ.edge_embedding_compatible F.toMonotoneTensorFunctional Subtype.val id)
    {node : A → B} (hn : Function.Surjective node) (pos : A → R)
    (hI : ∀ b, ψ.I b (fun a : {a // node a = b} => pos a) ≤ witt_lift_binary_variable_weight (recursive_specialization node (Subtype.val ∘ pos) b)) :
    SmallRangeSequence F (fun b => convexHull ℝ (recursive_specialization node (Subtype.val ∘ pos) b)) ψ := by
  refine ⟨h, ?_⟩
  intro b A' _ _ q hq
  obtain ⟨a₀, ha₀⟩ := hn b
  have : Nonempty {a // node a = b} := ⟨⟨a₀, ha₀⟩⟩
  have hfin : (recursive_specialization node (Subtype.val ∘ pos) b).Finite := (Set.toFinite _).image _
  have h1 := FiniteCounting_1.integral_le_cutoff_plus_remainder hG h b (hfin.isCompact_convexHull ℝ).isBounded q hq
    (fun a : {a // node a = b} => pos a) fun a => subset_convexHull ℝ _ ⟨a.1, a.2, rfl⟩
  have e : Set.range (Subtype.val ∘ fun a : {a // node a = b} => pos a) =
      recursive_specialization node (Subtype.val ∘ pos) b := by
    rw [recursive_specialization, Set.image_eq_range]; rfl
  rw [e, width_convex_hull hfin.isBounded] at h1
  rw [width_convex_hull hfin.isBounded]
  linarith [hI b]

theorem SmallRangeSequence.tensor_condition_of_node_mem {R : Set double_block_equiv} {G : ℝ} (hG : 0 < G) {K : B → Set double_block_equiv} {ψ : LabelledConfigurationFunctional R B G}
    (h : SmallRangeSequence F K ψ) (h0 : T ≠ 0) (y : V → R) (node : A → B) (pos : A → R)
    (hp : ∀ a, (pos a : double_block_equiv) ∈ K (node a)) :
    tensor_family_condition F.toMonotoneTensorFunctional T (Subtype.val ∘ y) node (Subtype.val ∘ pos) (ψ.val T y)
      fun b => witt_lift_binary_variable_weight (K b) := by
  intro M _ analytic_polynomial_bound_3 u θ eva_108
  have e := h.1 ((T.extend_siegel_family node analytic_polynomial_bound_3).differential_family_estimate u θ) (Sum.elim y pos)
  rw [Function.id_comp, Sum.comp_elim] at e
  rw [← e]
  refine (ψ.arithmetic_parameter_estimate _ _ u θ).trans ?_
  rw [ψ.eval_extended_family_eq_sum hG h0 y node pos analytic_polynomial_bound_3 fun b => FiniteCounting_1.analytic_polynomial_set_nonempty eva_108 b]
  gcongr with b
  exact h.2 b _ _ fun a => by obtain ⟨a, rfl⟩ := a; exact hp a

private theorem SmallRangeSequence.mono {R : Set double_block_equiv} {G : ℝ} (hG : 0 < G) {K K' : B → Set double_block_equiv} {ψ : LabelledConfigurationFunctional R B G}
    (h : SmallRangeSequence F K ψ) (hK : block_family_condition R K) (hK' : block_family_condition R K') (h_le_7632 : ∀ b, K b ⊆ K' b) :
    SmallRangeSequence F K' ψ := by
  refine ⟨h.1, ?_⟩
  intro b A _ _ pos hp
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨S, h_loc_22759, hSK, hS⟩ := exists_finite_approximation (hK b).2.1.isBounded (hK b).1 hε
  have : Nonempty S := h_loc_22759.to_subtype
  let q : S → R := fun s => ⟨s, (hK b).2.2.2 (hSK s.2)⟩
  have h1 := FiniteCounting_1.integral_le_cutoff_plus_remainder hG h.1 b (hK' b).2.1.isBounded pos hp q
    fun s => h_le_7632 b (hSK s.2)
  have h2 := h.2 b S q fun s => hSK s.2
  have e : Set.range (Subtype.val ∘ q) = (S : Set double_block_equiv) := by ext p; simp [q]
  rw [e] at h1
  linarith

private theorem block_family_of_ultrafilter {R : Set double_block_equiv} {G : ℝ} (hG : 0 < G) (𝒰 : Ultrafilter ℕ)
    (Ψ : ℕ → LabelledConfigurationFunctional R B G) (hΨ : ∀ i, (Ψ i).edge_embedding_compatible F.toMonotoneTensorFunctional Subtype.val id) {K : B → Set double_block_equiv}
    (hI : ∀ (b : B) (A : Type) [Fintype A] [DecidableEq A] (pos : A → R),
      (∀ a, (pos a : double_block_equiv) ∈ K b) → ∀ ε > 0, ∀ᶠ i in (𝒰 : Filter ℕ), (Ψ i).I b pos ≤ witt_lift_binary_variable_weight (K b) + ε)
    (y : V → R) {s : ℝ} (hs : ∀ ε > 0, ∀ᶠ i in (𝒰 : Filter ℕ), (Ψ i).val T y ≤ s + ε) :
    ∃ ψ : LabelledConfigurationFunctional R B G, SmallRangeSequence F K ψ ∧ ψ.val T y ≤ s := by
  obtain ⟨ψ, hlim⟩ := LabelledConfigurationFunctional.exists_ultralimit_functional hG 𝒰 Ψ
  refine ⟨ψ, ⟨?_, ?_⟩, le_of_forall_pos_le_add fun ε hε => le_of_tendsto (hlim T y) (hs ε hε)⟩
  · intro V' X' _ _ _ T' y'
    exact tendsto_nhds_unique (hlim _ _) ((tendsto_congr fun i => hΨ i T' y').2 tendsto_const_nhds)
  · intro b A _ _ pos hp
    exact le_of_forall_pos_le_add fun ε hε =>
      le_of_tendsto ((hlim _ pos).div_const _) (hI b A pos hp ε hε)

private theorem eventually_reciprocal_small {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i : ℕ in (hyperfilter ℕ : Filter ℕ), 1 / ((i : ℝ) + 1) ≤ ε :=
  Nat.hyperfilter_le_atTop
    ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (eventually_le_nhds hε))

theorem projective_residue_value_le {K : B → Set double_block_equiv} {ψ : LabelledConfigurationFunctional (exists_bounded_integer_arrays y) B (Flat.half_support_integral y)} (h : SmallRangeSequence F K ψ) :
    projective_residue_value F T y K ≤ ψ.val T (block_index_1 y) :=
  csInf_le ⟨0, by rintro _ ⟨ψ', -, rfl⟩; exact ψ'.nonneg_of_invariant_approximation _ _⟩ ⟨ψ, h, rfl⟩

omit [Fintype B] [DecidableEq B] [DecidableEq V] in
private theorem constant_block_family [Nonempty V] : block_family_condition (exists_bounded_integer_arrays y) fun _ : B => exists_bounded_integer_arrays y :=
  fun _ => ⟨(Set.range_nonempty y).mono (subset_convexHull ℝ _),
    (Set.finite_range y).isCompact_convexHull ℝ, convex_convexHull ℝ _, subset_rfl⟩

omit [DecidableEq V] in
private theorem nonempty_of_positive_support_integral (hy : 0 < Flat.half_support_integral y) : Nonempty V := by
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [Subsingleton.elim y fun _ => 0, half_support_integral_const] at hy
    exact absurd hy (lt_irrefl 0)
  · exact hV

omit [DecidableEq V] in
private theorem family_le_half_support_integral (pos : A → exists_bounded_integer_arrays y) : F.g (Subtype.val ∘ pos) ≤ Flat.half_support_integral y := by
  rw [FiniteCounting_1.family_value_eq_image_lift, half_support_integral_eq_range, ← width_convex_hull (Set.finite_range y).isBounded]
  exact bounded_set_bound_mono (Set.range_subset_iff.2 fun a => (pos a).2)
    ((Set.finite_range y).isCompact_convexHull ℝ).isBounded

section
variable (h0 : T ≠ 0) (hy : 0 < Flat.half_support_integral y)
include h0 hy

private theorem exists_compatible_edge_embedding (node : A → B) (pos : A → exists_bounded_integer_arrays y) {s : ℝ} {r : B → ℝ}
    (h : ∀ n : ℕ, tensor_family_condition F.toMonotoneTensorFunctional (T.exists_uniform_valuation_bound_of_is_algebraic n) y node (Subtype.val ∘ pos) (n * s) r) :
    ∃ ψ : LabelledConfigurationFunctional (exists_bounded_integer_arrays y) B (Flat.half_support_integral y), ψ.edge_embedding_compatible F.toMonotoneTensorFunctional Subtype.val id ∧
      ψ.val T (block_index_1 y) ≤ s ∧ ∀ b, ψ.I b (fun a : {a // node a = b} => pos a) ≤ r b := by
  have := nonempty_of_positive_support_integral hy
  exact exists_compatible_labelled_functional F.toMonotoneTensorFunctional Subtype.val hy (by intro V' _ _ p; exact family_le_half_support_integral F p) h0
    (block_index_1 y) node pos s r h

private theorem exists_small_range_sequence {K : B → Set double_block_equiv} (hK : block_family_condition (exists_bounded_integer_arrays y) K) :
    ∃ ψ : LabelledConfigurationFunctional (exists_bounded_integer_arrays y) B (Flat.half_support_integral y), SmallRangeSequence F K ψ := by
  choose c hc using fun b => (hK b).1
  let p : B → exists_bounded_integer_arrays y := fun b => ⟨c b, (hK b).2.2.2 (hc b)⟩
  obtain ⟨C, -, hC⟩ := FiniteCounting_1.tensor_family_pow F.toMonotoneTensorFunctional T y c
  obtain ⟨ψ, hψ, -, hI⟩ := exists_compatible_edge_embedding F h0 hy id p (s := C) (r := 0) fun n => hC B id n
  refine ⟨ψ, hψ, ?_⟩
  intro b A _ _ pos hq
  have : Nonempty {a // id a = b} := ⟨⟨b, rfl⟩⟩
  have h3 := hI b
  simp only [Pi.zero_apply] at h3
  linarith [FiniteCounting_1.integral_le_cutoff_plus_remainder hy hψ b (hK b).2.1.isBounded pos hq
    (fun a : {a // id a = b} => p a) fun a => by obtain ⟨a, rfl⟩ := a; exact hc a,
    bounded_set_functional_nonneg (Set.finite_range (Subtype.val ∘ fun a : {a // id a = b} => p a)).isBounded]

theorem exists_integral_derivation_witness {K : B → Set double_block_equiv} (hK : block_family_condition (exists_bounded_integer_arrays y) K) :
    ∃ ψ : LabelledConfigurationFunctional (exists_bounded_integer_arrays y) B (Flat.half_support_integral y), SmallRangeSequence F K ψ ∧ ψ.val T (block_index_1 y) = projective_residue_value F T y K := by
  obtain ⟨h_loc_16503, h_loc_20390⟩ := exists_small_range_sequence F h0 hy hK
  choose t ht hlt using fun i : ℕ => exists_lt_of_csInf_lt
    (s := {r | ∃ ψ : LabelledConfigurationFunctional (exists_bounded_integer_arrays y) B (Flat.half_support_integral y), SmallRangeSequence F K ψ ∧ r = ψ.val T (block_index_1 y)})
    ⟨_, h_loc_16503, h_loc_20390, rfl⟩
    (lt_add_of_pos_right (projective_residue_value F T y K) (Nat.one_div_pos_of_nat (n := i)))
  simp only [Set.mem_setOf_eq] at ht
  choose Ψ hA he using ht
  obtain ⟨ψ, hψ, hle⟩ := block_family_of_ultrafilter F hy (hyperfilter ℕ) Ψ (fun i => (hA i).1) (K := K)
    (by
      intro b A _ _ pos hp ε hε
      exact .of_forall fun i => ((hA i).2 b A pos hp).trans (le_add_of_nonneg_right hε.le))
    (block_index_1 y) (s := projective_residue_value F T y K) fun ε hε =>
      (eventually_reciprocal_small hε).mono fun i hi => by linarith [hlt i, he i]
  exact ⟨ψ, hψ, le_antisymm hle (projective_residue_value_le F hψ)⟩

theorem projective_residue_value_antitone {K K' : B → Set double_block_equiv} (hK : block_family_condition (exists_bounded_integer_arrays y) K) (hK' : block_family_condition (exists_bounded_integer_arrays y) K')
    (h : ∀ b, K b ⊆ K' b) : projective_residue_value F T y K' ≤ projective_residue_value F T y K := by
  obtain ⟨ψ, hψ, e⟩ := exists_integral_derivation_witness F h0 hy hK
  exact (projective_residue_value_le F (hψ.mono F hy hK hK' h)).trans_eq e

theorem differential_section_estimate {ε : ℝ} (hε : 0 < ε) : ∃ ν > 0, ∃ u θ, (∀ b z, θ b z = 0 ∨ θ b z = 1) ∧
    (T.exists_uniform_valuation_bound_of_is_algebraic ν).differential_family_estimate u θ ≠ 0 ∧
    ν * (projective_residue_value F T y (fun _ => exists_bounded_integer_arrays y) - ε) ≤ F.val (is_term_eval_section ((T.exists_uniform_valuation_bound_of_is_algebraic ν).differential_family_estimate u θ) y) := by
  have := nonempty_of_positive_support_integral hy
  by_contra eva_108
  push_neg at eva_108
  have h_loc_20633 : ∀ b, recursive_specialization Prod.fst (Subtype.val ∘ fun p : B × V => block_index_1 y p.2) b =
      Set.range y := by
    intro b; ext q; simp [recursive_specialization, block_index_1]
  obtain ⟨ψ, hψ, com_102, hI⟩ := exists_compatible_edge_embedding F h0 hy Prod.fst (fun p : B × V => block_index_1 y p.2)
    (r := fun _ => Flat.half_support_integral y) fun n => FiniteCounting_1.tensor_condition_of_differential_bound F.toMonotoneTensorFunctional y _ _
      (by
        rw [FiniteCounting_1.family_value_eq_image_lift, half_support_integral_eq_range]
        refine bounded_set_bound_mono ?_ (Set.finite_range y).isBounded
        rintro _ ⟨v | p, rfl⟩
        exacts [⟨v, rfl⟩, ⟨p.2, rfl⟩])
      (FiniteCounting_1.tensor_power_valuation_estimate F.toMonotoneTensorFunctional y (fun ν hν u θ hθ hc => (eva_108 ν hν u θ hθ hc).le) n)
  have hadm := fiber_weight_le_of_surjective F hy hψ Prod.fst_surjective (fun p : B × V => block_index_1 y p.2)
    fun b => (hI b).trans_eq (by rw [h_loc_20633, half_support_integral_eq_range])
  simp only [h_loc_20633] at hadm
  linarith [(projective_residue_value_le F hadm : projective_residue_value F T y (fun _ => exists_bounded_integer_arrays y) ≤ _)]

private theorem projective_residue_limit_bound {L : B → Set double_block_equiv} (hL : block_family_condition (exists_bounded_integer_arrays y) L)
    (parity_subring : ℕ → B → Set double_block_equiv) (hKs : ∀ i, block_family_condition (exists_bounded_integer_arrays y) (parity_subring i)) (hsub : ∀ i b, parity_subring i b ⊆ L b)
    {s m : ℝ} (hs : ∀ i : ℕ, projective_residue_value F T y (parity_subring i) ≤ s + 1 / ((i : ℝ) + 1))
    (hm : ∀ i : ℕ, ∑ b, witt_lift_binary_variable_weight (parity_subring i b) ≤ m + 1 / ((i : ℝ) + 1)) :
    ∃ K, block_family_condition (exists_bounded_integer_arrays y) K ∧ (∀ b, K b ⊆ L b) ∧ projective_residue_value F T y K ≤ s ∧ ∑ b, witt_lift_binary_variable_weight (K b) ≤ m := by
  choose K hK h_loc_19040 using fun b => FiniteCounting_1.exists_compact_convex_limit (hyperfilter ℕ) (hL b).2.1
    (fun i => parity_subring i b) fun i => (hKs i b).imp_right (And.imp_right (And.imp_right fun _ => hsub i b))
  have szp_100 := fun δ (hδ : (0 : ℝ) < δ) => Filter.eventually_all.2 fun b => h_loc_19040 b δ hδ
  choose h_loc_20190 hψs h_loc_13641 using fun i => exists_integral_derivation_witness F h0 hy (hKs i)
  obtain ⟨ψ, hψ, hle⟩ := block_family_of_ultrafilter F hy (hyperfilter ℕ) h_loc_20190 (fun i => (hψs i).1) (K := K)
    (by
      intro b A _ _ pos hp ε hε
      obtain ⟨δ, prime_bound_le, h_loc_11568⟩ := exists_pos_mul_lt hε (Real.pi + Fintype.card A)
      filter_upwards [szp_100 δ prime_bound_le] with i hi
      choose q hq hdi_100 using fun a => (hi b).1 _ (hp a)
      let q' : A → exists_bounded_integer_arrays y := fun a => ⟨q a, (hKs i b).2.2.2 (hq a)⟩
      have h1 := FiniteCounting_1.index_le_of_dist_le hy (hψs i).1 b pos q' hdi_100
      have h2 := (hψs i).2 b A q' hq
      linarith [width_le_add_pi_mul (hK b).2.1.isBounded prime_bound_le.le (hi b).2])
    (block_index_1 y) (s := s) fun ε hε => (eventually_reciprocal_small hε).mono fun i hi => by
      rw [h_loc_13641 i]; linarith [hs i]
  refine ⟨K, fun b => (hK b).imp_right (And.imp_right (And.imp_right (·.trans (hL b).2.2.2))),
    fun b => (hK b).2.2.2, (projective_residue_value_le F hψ).trans hle, le_of_forall_pos_le_add fun ε hε => ?_⟩
  obtain ⟨δ, prime_bound_le, e⟩ := exists_pos_mul_lt hε (1 + Fintype.card B * Real.pi)
  obtain ⟨i, hi, hn⟩ := ((eventually_reciprocal_small prime_bound_le).and (szp_100 δ prime_bound_le)).exists
  have := sum_le_sum fun b (_ : b ∈ univ) =>
    width_le_add_pi_mul (hKs i b).2.1.isBounded prime_bound_le.le (hn b).1
  rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul] at this
  linarith [hm i]

private theorem exists_block_family_with_residue_bound : ∃ K : B → Set double_block_equiv, block_family_condition (exists_bounded_integer_arrays y) K ∧
    projective_residue_value F T y K ≤ projective_residue_value F T y (fun _ => exists_bounded_integer_arrays y) ∧ ∀ K' : B → Set double_block_equiv, block_family_condition (exists_bounded_integer_arrays y) K' →
      projective_residue_value F T y K' ≤ projective_residue_value F T y (fun _ => exists_bounded_integer_arrays y) → ∑ b, witt_lift_binary_variable_weight (K b) ≤ ∑ b, witt_lift_binary_variable_weight (K' b) := by
  have := nonempty_of_positive_support_integral hy
  let S := {t | ∃ K' : B → Set double_block_equiv, block_family_condition (exists_bounded_integer_arrays y) K' ∧
    projective_residue_value F T y K' ≤ projective_residue_value F T y (fun _ => exists_bounded_integer_arrays y) ∧ t = ∑ b, witt_lift_binary_variable_weight (K' b)}
  have hbdd : BddBelow S := ⟨0, by
    rintro _ ⟨K', hK', -, rfl⟩
    exact sum_nonneg fun b _ => bounded_set_functional_nonneg (hK' b).2.1.isBounded⟩
  choose t ht hlt using fun i : ℕ => exists_lt_of_csInf_lt (s := S)
    ⟨_, _, constant_block_family, le_rfl, rfl⟩ (lt_add_of_pos_right _ (Nat.one_div_pos_of_nat (n := i)))
  choose parity_subring hKs hΦ he using ht
  obtain ⟨K, hK, -, h_loc_14939, h_le_6180⟩ := projective_residue_limit_bound F h0 hy constant_block_family parity_subring hKs
    (fun i b => (hKs i b).2.2.2)
    (fun i => (hΦ i).trans (le_add_of_nonneg_right Nat.one_div_pos_of_nat.le))
    fun i => (he i).ge.trans (hlt i).le
  exact ⟨K, hK, h_loc_14939, fun K' hK' h_analytic_55 => h_le_6180.trans (csInf_le hbdd ⟨K', hK', h_analytic_55, rfl⟩)⟩

theorem le_sum_weight_differences : ∃ K : B → Set double_block_equiv, block_family_condition (exists_bounded_integer_arrays y) K ∧
    projective_residue_value F T y K = projective_residue_value F T y (fun _ => exists_bounded_integer_arrays y) ∧ ∀ δ > 0, ∃ θ > 0, ∀ K' : B → Set double_block_equiv,
      block_family_condition (exists_bounded_integer_arrays y) K' → (∀ b, K' b ⊆ K b) → δ ≤ ∑ b, (witt_lift_binary_variable_weight (K b) - witt_lift_binary_variable_weight (K' b)) →
      projective_residue_value F T y K + θ ≤ projective_residue_value F T y K' := by
  have := nonempty_of_positive_support_integral hy
  obtain ⟨K, hK, h_loc_14939, h_loc_11777⟩ := exists_block_family_with_residue_bound F h0 hy
  refine ⟨K, hK, le_antisymm h_loc_14939 (projective_residue_value_antitone F h0 hy hK constant_block_family fun b => (hK b).2.2.2),
    fun δ hδ => ?_⟩
  by_contra hno
  push_neg at hno
  choose parity_subring hKs hsub h_mem_15 hΦs using fun i : ℕ => hno _ (Nat.one_div_pos_of_nat (n := i))
  obtain ⟨K'', h_loc_14574, -, h_arg_13067, h_lt_340⟩ := projective_residue_limit_bound F h0 hy hK parity_subring hKs hsub
    (m := ∑ b, witt_lift_binary_variable_weight (K b) - δ) (fun i => (hΦs i).le) fun i => by
      have := h_mem_15 i
      rw [sum_sub_distrib] at this
      linarith [Nat.one_div_pos_of_nat (α := ℝ) (n := i)]
  linarith [h_loc_11777 K'' h_loc_14574 (h_arg_13067.trans h_loc_14939)]

private theorem tensor_family_condition_of_block_family {K P : B → Set double_block_equiv} (hK : block_family_condition (exists_bounded_integer_arrays y) K) {c : B → double_block_equiv}
    (hc : ∀ b, c b ∈ K b) {C τ η : ℝ}
    (hC : ∀ (A : Type) [Fintype A] [DecidableEq A] (node : A → B) (n : ℕ),
      tensor_family_condition F.toMonotoneTensorFunctional (T.exists_uniform_valuation_bound_of_is_algebraic n) y node (c ∘ node) (n * C) 0) (h_le_4907 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (hη : 0 < η) (hP : ∀ b, Bornology.IsBounded (P b))
    (hKP : ∀ b, FiniteCounting_1.exi_100 (c b) τ '' K b ⊆ P b) :
    ∃ ψ : LabelledConfigurationFunctional (exists_bounded_integer_arrays y) B (Flat.half_support_integral y), ψ.edge_embedding_compatible F.toMonotoneTensorFunctional Subtype.val id ∧
      ψ.val T (block_index_1 y) ≤ (1 - τ) * projective_residue_value F T y K + τ * C ∧
      ∀ (b : B) (A : Type) [Fintype A] [DecidableEq A] (pos : A → exists_bounded_integer_arrays y),
        (∀ a, (pos a : double_block_equiv) ∈ P b) → ψ.I b pos ≤ witt_lift_binary_variable_weight (P b) + η := by
  classical
  obtain ⟨h_loc_16503, h_loc_20390, e₀⟩ := exists_integral_derivation_witness F h0 hy hK
  choose S h_loc_22759 hSK h_mem_2400 using fun b => exists_finite_approximation (hK b).2.1.isBounded (hK b).1 hη
  have hm : ∀ a : Σ b, S b, (a.2 : double_block_equiv) ∈ K a.1 := fun a => hSK a.1 a.2.2
  have hr : ∀ b, K b ⊆ exists_bounded_integer_arrays y := fun b => (hK b).2.2.2
  let p : (Σ b, S b) → exists_bounded_integer_arrays y := fun a => ⟨FiniteCounting_1.exi_100 (c a.1) τ a.2,
    convex_convexHull ℝ _ (hr _ (hm a)) (hr _ (hc a.1)) (by linarith) h_le_4907 (by ring)⟩
  obtain ⟨ψ, hψ, com_102, hI⟩ := exists_compatible_edge_embedding F h0 hy Sigma.fst p
    (s := (1 - τ) * projective_residue_value F T y K + τ * C) (r := fun b => (1 - τ) * witt_lift_binary_variable_weight (K b)) fun n => by
      intro M _ analytic_polynomial_bound_3 u θ eva_108
      have h3 := FiniteCounting_1.tensor_condition_interpolation (h_loc_20390.tensor_condition_of_node_mem F hy (FiniteCounting_1.siegel_pow_ne_zero h0 n)
        (block_index_1 y) Sigma.fst (fun a => ⟨a.2, hr _ (hm a)⟩) hm) (hC _ Sigma.fst n) h_le_4907 hτ1
        M analytic_polynomial_bound_3 u θ eva_108
      simp only [h_loc_16503.pow, e₀, Pi.zero_apply, mul_zero, add_zero] at h3
      exact h3.trans_eq (by ring)
  refine ⟨ψ, hψ, com_102, ?_⟩
  intro b A _ _ q hq
  obtain ⟨s₀, hs₀⟩ := h_loc_22759 b
  have : Nonempty {a : Σ b, S b // a.1 = b} := ⟨⟨⟨b, s₀, hs₀⟩, rfl⟩⟩
  have h1 := FiniteCounting_1.integral_le_cutoff_plus_remainder hy hψ b (hP b) q hq
    (fun a : {a : Σ b, S b // a.1 = b} => p a) fun a => by
      obtain ⟨⟨b', s, hs⟩, rfl⟩ := a
      exact hKP b' ⟨s, hSK b' hs, rfl⟩
  have h3 := bounded_set_bound_mono (K := FiniteCounting_1.exi_100 (c b) τ '' (S b : Set double_block_equiv)) (by
    rintro _ ⟨s, hs, rfl⟩
    exact ⟨⟨⟨b, s, hs⟩, rfl⟩, rfl⟩)
    (Set.finite_range (Subtype.val ∘ fun a : {a : Σ b, S b // a.1 = b} => p a)).isBounded
  rw [FiniteCounting_1.width_image_homothety (S b).finite_toSet.isBounded (Finset.coe_nonempty.2 (h_loc_22759 b)) _ hτ1]
    at h3
  nlinarith [mul_le_mul_of_nonneg_left (h_mem_2400 b) (sub_nonneg.2 hτ1), hI b, mul_nonneg h_le_4907 hη.le]

private theorem tensor_family_condition_reindex {K P : B → Set double_block_equiv} (hK : block_family_condition (exists_bounded_integer_arrays y) K) {c : B → double_block_equiv}
    (hc : ∀ b, c b ∈ K b) {C τ : ℝ}
    (hC : ∀ (A : Type) [Fintype A] [DecidableEq A] (node : A → B) (n : ℕ),
      tensor_family_condition F.toMonotoneTensorFunctional (T.exists_uniform_valuation_bound_of_is_algebraic n) y node (c ∘ node) (n * C) 0) (h_le_4907 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (hP : ∀ b, Bornology.IsBounded (P b)) (hKP : ∀ b, FiniteCounting_1.exi_100 (c b) τ '' K b ⊆ P b) :
    projective_residue_value F T y P ≤ (1 - τ) * projective_residue_value F T y K + τ * C := by
  choose Ψ hΨ com_102 hI using fun i : ℕ => tensor_family_condition_of_block_family F h0 hy hK hc hC h_le_4907 hτ1
    (η := 1 / ((i : ℝ) + 1)) Nat.one_div_pos_of_nat hP hKP
  obtain ⟨ψ, hψ, hle⟩ := block_family_of_ultrafilter F hy (hyperfilter ℕ) Ψ hΨ (K := P)
    (by
      intro b A _ _ pos hp ε hε
      exact (eventually_reciprocal_small hε).mono fun i hi => (hI i b A pos hp).trans (by linarith))
    (block_index_1 y) fun ε hε => .of_forall fun i => (com_102 i).trans (le_add_of_nonneg_right hε.le)
  exact (projective_residue_value_le F hψ).trans hle

theorem projective_residue_convex_hull_le {K : B → Set double_block_equiv} (hK : block_family_condition (exists_bounded_integer_arrays y) K) {ε : ℝ} (hε : 0 < ε) :
    ∃ S : B → Finset double_block_equiv, (∀ b, (S b).Nonempty ∧ (S b : Set double_block_equiv) ⊆ K b) ∧
      projective_residue_value F T y (fun b => convexHull ℝ (S b : Set double_block_equiv)) ≤ projective_residue_value F T y K + ε := by
  choose c hc exists_mvpolynomial_of_bivariate using fun b =>
    FiniteCounting_1.exists_finite_inner_approximation (hK b).1 (hK b).2.1 (hK b).2.2.1
  obtain ⟨C, analytic_geometry, hC⟩ := FiniteCounting_1.tensor_family_pow F.toMonotoneTensorFunctional T y c
  have h_lt_236 : 0 < C + ε := by linarith
  have h_le_4907 : 0 < ε / (C + ε) := div_pos hε h_lt_236
  have hτ1 : ε / (C + ε) ≤ 1 := (div_le_one h_lt_236).2 (by linarith)
  choose S h_loc_22759 hSK hsub using fun b => exists_mvpolynomial_of_bivariate b _ h_le_4907 hτ1
  refine ⟨S, fun b => ⟨h_loc_22759 b, hSK b⟩, ?_⟩
  have h1 := tensor_family_condition_reindex F h0 hy hK hc hC h_le_4907.le hτ1
    (P := fun b => convexHull ℝ (S b : Set double_block_equiv))
    (fun b => ((S b).finite_toSet.isCompact_convexHull ℝ).isBounded) hsub
  obtain ⟨ψ, -, e⟩ := exists_integral_derivation_witness F h0 hy hK
  have h_loc_3015 : 0 ≤ projective_residue_value F T y K := e ▸ ψ.nonneg_of_invariant_approximation _ _
  have h_loc_13545 : ε / (C + ε) * C ≤ ε := by
    rw [div_mul_eq_mul_div, div_le_iff₀ h_lt_236]; nlinarith
  nlinarith [mul_nonneg h_le_4907.le h_loc_3015]
end

end Ari_102.FiniteConfigurations
