module

public import P.ExistsCountableCompatibleExtension_M76425
public import P.TendstoUltrafilterOfBounded_M95557

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace Ari_102.FiniteTypeLimits
universe u
variable {R : Type} [CommRing R] {I : Type} (𝒰 : Ultrafilter I) (M : I → RelativeSubmoduleMeasure.{u} R)
  {ι κ : Type} [Fintype ι] [Fintype κ]

theorem tendsto_ultrafilter_lim_under (f : I → ℝ≥0∞) : Tendsto f 𝒰 (𝓝 (limUnder (𝒰 : Filter I) f)) :=
  tendsto_nhds_limUnder ⟨_, (𝒰.map f).le_nhds_lim⟩

def relative_product_measure (A B : (int_102.wei_100 fun i => (M i).toint_102).Sub ι) : ℝ≥0∞ :=
  limUnder (𝒰 : Filter I) fun i => (M i).rel (int_102.weighted_product_component A i) (int_102.weighted_product_component B i)

theorem product_subobject_comparison (S T : ∀ i, (M i).toint_102.Sub ι) :
    Tendsto (fun i => (M i).rel (S i) (T i)) 𝒰 (𝓝 (relative_product_measure 𝒰 M (int_102.product_subobject_1 S) (int_102.product_subobject_1 T))) := by
  rw [relative_product_measure, int_102.components_of_assembled_submodule, int_102.components_of_assembled_submodule]
  exact tendsto_ultrafilter_lim_under 𝒰 _

theorem weighted_product_distance_axioms : SubobjectDistanceAxioms (int_102.wei_100 fun i => (M i).toint_102) (relative_product_measure 𝒰 M) where
  ree_100 {ι _ A B} h := by
    obtain ⟨S, rfl⟩ := int_102.product_submodule_bijective.2 A
    obtain ⟨T, rfl⟩ := int_102.product_submodule_bijective.2 B
    refine tendsto_nhds_unique (product_subobject_comparison 𝒰 M S T) ?_
    simp only [fun i => (M i).ree_100 (int_102.product_subobject_le_iff.1 h i), tendsto_const_nhds]
  rel_inf_right {ι _} A B := by
    obtain ⟨S, rfl⟩ := int_102.product_submodule_bijective.2 A
    obtain ⟨T, rfl⟩ := int_102.product_submodule_bijective.2 B
    rw [← int_102.product_subobject_inf_1]
    refine tendsto_nhds_unique (product_subobject_comparison 𝒰 M S (S ⊓ T)) ?_
    simpa only [Pi.inf_apply, RelativeSubmoduleMeasure.rel_inf_right] using product_subobject_comparison 𝒰 M S T
  rel_add {ι _ A B C} h h' := by
    obtain ⟨S, rfl⟩ := int_102.product_submodule_bijective.2 A
    obtain ⟨T, rfl⟩ := int_102.product_submodule_bijective.2 B
    obtain ⟨V, rfl⟩ := int_102.product_submodule_bijective.2 C
    refine tendsto_nhds_unique (product_subobject_comparison 𝒰 M S V) ?_
    simpa only [fun i => (M i).rel_add (int_102.product_subobject_le_iff.1 h i) (int_102.product_subobject_le_iff.1 h' i)] using
      (product_subobject_comparison 𝒰 M S T).add (product_subobject_comparison 𝒰 M T V)
  rel_map {ι κ _ _} t A B := by
    obtain ⟨S, rfl⟩ := int_102.product_submodule_bijective.2 A
    obtain ⟨T, rfl⟩ := int_102.product_submodule_bijective.2 B
    rw [← int_102.product_subobject_commutes_with_map, ← int_102.product_subobject_sup, ← int_102.product_subobject_matrix_map]
    refine tendsto_nhds_unique (product_subobject_comparison 𝒰 M _ T) ?_
    simpa only [Pi.sup_apply, RelativeSubmoduleMeasure.rel_map] using product_subobject_comparison 𝒰 M S fun i => (T i).exi_108 t

abbrev pre : RelativeSubmoduleMeasure.{u} R := RelativeSubmoduleMeasure.reindex_bounded_family (int_102.wei_100 fun i => (M i).toint_102) (relative_product_measure 𝒰 M) (weighted_product_distance_axioms 𝒰 M)

def sym (N : RelativeSubmoduleMeasure.{u} R) (A B : N.toint_102.Sub ι) : ℝ≥0∞ := N.rel A B + N.rel B A

theorem sym_triangle (N : RelativeSubmoduleMeasure.{u} R) (A B C : N.toint_102.Sub ι) : sym N A C ≤ sym N A B + sym N B C := by
  rw [sym, sym, sym, add_add_add_comm, add_comm (N.rel B A)]
  exact add_le_add (N.rel_triangle_1 A B C) (N.rel_triangle_1 C B A)

theorem product_subobject_relation (S T : ∀ i, (M i).toint_102.Sub ι) :
    Tendsto (fun i => sym (M i) (S i) (T i)) 𝒰 (𝓝 (sym (pre 𝒰 M) (int_102.product_subobject_1 S) (int_102.product_subobject_1 T))) :=
  (product_subobject_comparison 𝒰 M S T).add (product_subobject_comparison 𝒰 M T S)

theorem submodule_limit_of_tendsto {N : RelativeSubmoduleMeasure.{u} R} {T : ℕ → N.toint_102.Sub ι} {B : N.toint_102.Sub ι}
    (hB : Tendsto (fun n => sym N (T n) B) atTop (𝓝 0)) {j : ℕ} {δ : ℝ≥0∞}
    (h : ∀ n ≥ j, sym N (T j) (T n) ≤ δ) : sym N (T j) B ≤ δ := by
  refine ge_of_tendsto (x := atTop) (f := fun n => δ + sym N (T n) B) (by simpa using hB.const_add δ) ?_
  exact (eventually_ge_atTop j).mono fun n hn => (sym_triangle N _ _ _).trans (add_le_add (h n hn) le_rfl)

theorem submodule_convergence_of_error {N : RelativeSubmoduleMeasure.{u} R} (T : ℕ → N.toint_102.Sub ι) {δ : ℕ → ℝ≥0∞} (hδ : Tendsto δ atTop (𝓝 0))
    (m : ℕ∞) (hm : m = ⊤ → N.MonotoneChainCompleteness) (h : ∀ n : ℕ, n < m → ∀ j ≤ n, sym N (T j) (T n) ≤ δ j) :
    ∃ B, ∀ j : ℕ, j < m → sym N (T j) B ≤ δ j := by
  induction m using ENat.recTopCoe with
  | top =>
    have tail : ∀ j, ∀ n ≥ j, sym N (T j) (T n) ≤ δ j := fun j n hn => h n (ENat.natCast_lt_top n) j hn
    obtain ⟨B, hB⟩ := (hm rfl).exists_ultralimit_functional T fun ε hε => by
      obtain ⟨k, hk⟩ := (ENNReal.tendsto_atTop_zero.1 hδ) ε hε
      refine ⟨k, fun a ha b hb => ?_⟩
      rcases le_total a b with l | l
      · exact (le_self_add.trans (tail a b l)).trans (hk a ha)
      · exact (le_add_self.trans (tail b a l)).trans (hk b hb)
    exact ⟨B, fun j _ => submodule_limit_of_tendsto hB (tail j)⟩
  | coe m =>
    refine ⟨T (m - 1), fun j hj => ?_⟩
    have hj' : j < m := by exact_mod_cast hj
    exact h (m - 1) (by exact_mod_cast (by omega : m - 1 < m)) j (by omega)

theorem exists_chain_limit_of_eventually_complete (hc : ∃ s : ℕ → Set I, (∀ n, s n ∈ 𝒰) ∧ ∀ i, (∀ n, i ∈ s n) → (M i).MonotoneChainCompleteness)
    (S : ℕ → ∀ i, (M i).toint_102.Sub ι) {δ : ℕ → ℝ≥0∞} (hδ : Tendsto δ atTop (𝓝 0))
    (h : ∀ n, ∀ j ≤ n, sym (pre 𝒰 M) (int_102.product_subobject_1 (S j)) (int_102.product_subobject_1 (S n)) < δ j) :
    ∃ B, ∀ j, sym (pre 𝒰 M) (int_102.product_subobject_1 (S j)) B ≤ δ j := by
  obtain ⟨s, hs, hc⟩ := hc
  have mab_100 : ∀ n, ∀ᶠ i in (𝒰 : Filter I), ∀ j ≤ n, sym (M i) (S j i) (S n i) ≤ δ j := fun n =>
    (Set.finite_le_nat n).eventually_all.2 fun j hj =>
      ((product_subobject_relation 𝒰 M (S j) (S n)).eventually_lt_const (h n j hj)).mono fun _ => le_of_lt
  obtain ⟨m, hm, hp⟩ := exists_diagonal_cutoff 𝒰 (fun n i => i ∈ s n ∧ ∀ j ≤ n, sym (M i) (S j i) (S n i) ≤ δ j)
    fun n => Eventually.and (hs n) (mab_100 n)
  choose B hB using fun i => submodule_convergence_of_error (fun n => S n i) hδ (m i)
    (fun e => hc i fun n => (hp i n (e ▸ ENat.natCast_lt_top n)).1) fun n hn => (hp i n hn).2
  refine ⟨int_102.product_subobject_1 B, fun j => le_of_tendsto (product_subobject_relation 𝒰 M (S j) B) ?_⟩
  exact (hm (j + 1)).mono fun i hi => hB i j (lt_of_lt_of_le (by exact_mod_cast j.lt_succ_self) hi)

theorem submodule_approx_of_tendsto_zero {N : RelativeSubmoduleMeasure.{u} R} {δ : ℕ → ℝ≥0∞} (hδ : Tendsto δ atTop (𝓝 0)) (pos : ∀ j, 0 < δ j)
    (h : ∀ ι [Fintype ι] (A : ℕ → N.toint_102.Sub ι), (∀ n, ∀ j ≤ n, sym N (A j) (A n) < δ j) →
      ∃ B, ∀ j, sym N (A j) B ≤ δ j) : N.MonotoneChainCompleteness := by
  refine RelativeSubmoduleMeasure.monotone_chain_complete_of_tendsto_zero fun ι _ A hA => ?_
  have analytic_bound_half_ball : ∀ j, ∃ k, ∀ a ≥ k, ∀ b ≥ k, sym N (A a) (A b) < δ j := fun j => by
    obtain ⟨ε, h₀, h₁⟩ := exists_between (pos j)
    obtain ⟨k, hk⟩ := hA (ε / 2) (ENNReal.half_pos h₀.ne')
    refine ⟨k, fun a ha b hb => lt_of_le_of_lt ?_ h₁⟩
    exact (add_le_add (hk a ha b hb) (hk b hb a ha)).trans_eq (ENNReal.add_halves ε)
  choose k₀ hk₀ using analytic_bound_half_ball
  have h_le_7433 : ∀ {j n}, j ≤ n → k₀ j ≤ partialSups k₀ n := fun l => le_partialSups_of_le k₀ l
  obtain ⟨B, hB⟩ := h ι (fun n => A (partialSups k₀ n)) fun n j l => hk₀ j _ (h_le_7433 le_rfl) _ (h_le_7433 l)
  refine ⟨B, ENNReal.tendsto_atTop_zero.2 fun ε hε => ?_⟩
  obtain ⟨j, hj⟩ := ENNReal.tendsto_atTop_zero.1 hδ (ε / 2) (ENNReal.half_pos hε.ne')
  refine ⟨k₀ j, fun n hn => (sym_triangle N _ (A (partialSups k₀ j)) B).trans ?_⟩
  refine le_trans (add_le_add (hk₀ j _ hn _ (h_le_7433 le_rfl)).le (hB j)) ?_
  exact (add_le_add (hj j le_rfl) (hj j le_rfl)).trans_eq (ENNReal.add_halves ε)

theorem product_monotone_chain_complete (hc : ∃ s : ℕ → Set I, (∀ n, s n ∈ 𝒰) ∧ ∀ i, (∀ n, i ∈ s n) → (M i).MonotoneChainCompleteness) :
    (pre 𝒰 M).MonotoneChainCompleteness := by
  refine submodule_approx_of_tendsto_zero ENNReal.tendsto_inv_nat_nhds_zero (fun j => ENNReal.inv_pos.2 (ENNReal.natCast_ne_top j))
    fun ι _ A hA => ?_
  choose S hS using fun n => int_102.product_submodule_bijective.2 (A n)
  obtain rfl : A = fun n => int_102.product_subobject_1 (S n) := funext fun n => (hS n).symm
  exact exists_chain_limit_of_eventually_complete 𝒰 M hc S ENNReal.tendsto_inv_nat_nhds_zero hA

theorem exists_complete_strict_rank_quotient (hc : ∃ s : ℕ → Set I, (∀ n, s n ∈ 𝒰) ∧ ∀ i, (∀ n, i ∈ s n) → (M i).MonotoneChainCompleteness) :
    ∃ (N : CompleteStrictRank.{u} R) (φ : (int_102.wei_100 fun i => (M i).toint_102).Hom N.toint_102), (∀ ι [Fintype ι], Function.Surjective (φ.app ι)) ∧
      ∀ ι [Fintype ι] (S T : ∀ i, (M i).toint_102.Sub ι), Tendsto (fun i => (M i).rel (S i) (T i)) 𝒰
        (𝓝 (N.rel (φ.app ι (int_102.product_subobject_1 S)) (φ.app ι (int_102.product_subobject_1 T)))) := by
  obtain ⟨N, φ, hs, h⟩ := (pre 𝒰 M).exists_complete_strict_rank_quotient (product_monotone_chain_complete 𝒰 M hc)
  exact ⟨N, φ, hs, fun ι _ S T => (h ι _ _).symm ▸ product_subobject_comparison 𝒰 M S T⟩

end Ari_102.FiniteTypeLimits
