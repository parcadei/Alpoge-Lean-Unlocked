module
public import P.SublatticeTransformVal_M11735

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
open Filter Topology
namespace com_125.Field
open Ari_102

variable {O : Type} [CommRing O] {D : Type} [Fintype D]


namespace ExtendedWeight

theorem mem_cone_of_rel_tendsto_zero {T : Closed_1} {ι : Type} [Fintype ι] (X : ℕ → T.Sub ι) (Y : T.Sub ι)
    (hX : ∀ n, X n ∈ T.C ι) (h : Tendsto (fun n => T.rel (X n) Y + T.rel Y (X n)) atTop (𝓝 0)) :
    Y ∈ T.C ι := by
  have ho : T.o.pow ι ∈ T.C ι := Closed_1.origin_mem_unit_cone_1
  have hw : ∀ A A' P : T.Sub ι, T.rel (A ⊔ P) (A' ⊔ P) ≤ T.rel A A' := fun A A' P => by
    rw [rel_sup_eq_of_le_1 A (le_sup_right : P ≤ A' ⊔ P)]
    exact rel_antitone_right A le_sup_left
  have h_mem_156 : ∀ N : ℕ, Y ⊔ T.exists_uniform_valuation_bound_of_is_algebraic N (T.o.pow ι) ∈ T.L ι := by
    intro N
    refine T.closed (fun n => X n ⊔ T.exists_uniform_valuation_bound_of_is_algebraic N (T.o.pow ι)) _ (fun n => T.matrix_mem N _ (hX n)) ?_
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => bot_le)
      (fun n => add_le_add (hw _ _ _) (hw _ _ _))
  have hcomp : ∀ n : ℕ, Y ⊔ T.exists_uniform_valuation_bound_of_is_algebraic n (T.o.pow ι) =
      (Y ⊔ T.exists_uniform_valuation_bound_of_is_algebraic (n + 1 : ℕ) (T.o.pow ι)) ⊔ T.exists_uniform_valuation_bound_of_is_algebraic n (T.o.pow ι) := by
    intro n
    rw [sup_assoc, sup_eq_right.2 (Closed_1.span_power_bound_antitone_1 (by exact_mod_cast Nat.le_succ n) ho)]
  obtain ⟨Y', hY', h_arg_13316⟩ := T.limit (fun n => Y ⊔ T.exists_uniform_valuation_bound_of_is_algebraic n (T.o.pow ι)) h_mem_156 hcomp
  have h_loc_22123 : ∀ n : ℕ, Y' ⊔ T.exists_uniform_valuation_bound_of_is_algebraic n (T.o.pow ι) = Y ⊔ T.exists_uniform_valuation_bound_of_is_algebraic n (T.o.pow ι) := h_arg_13316
  have hb1 : ∀ n, T.rel Y' (X n) ≤ T.rel Y (X n) := fun n => by
    rw [T.relative_measure_eq_of_le Y' hY' (X n) (hX n)]
    refine iSup_le fun φ => ?_
    rw [sup_right_comm, h_loc_22123 φ, sup_right_comm, sup_assoc, rel_sup_right]
    exact rel_antitone_right Y le_sup_left
  have hb2 : ∀ n, T.rel (X n) Y' ≤ T.rel (X n) Y := fun n => by
    rw [T.relative_measure_eq_of_le (X n) (hX n) Y' hY']
    refine iSup_le fun φ => ?_
    rw [sup_assoc, h_loc_22123 φ, rel_sup_right]
    exact rel_antitone_right (X n) le_sup_left
  have h1 : T.rel Y' Y ≤ 0 := ge_of_tendsto' h fun n =>
    calc T.rel Y' Y ≤ T.rel Y' (X n) + T.rel (X n) Y := T.rel_triangle_1 _ _ _
      _ ≤ T.rel Y (X n) + T.rel (X n) Y := add_le_add (hb1 n) le_rfl
      _ = T.rel (X n) Y + T.rel Y (X n) := add_comm _ _
  have h2 : T.rel Y Y' ≤ 0 := ge_of_tendsto' h fun n =>
    calc T.rel Y Y' ≤ T.rel Y (X n) + T.rel (X n) Y' := T.rel_triangle_1 _ _ _
      _ ≤ T.rel Y (X n) + T.rel (X n) Y := add_le_add le_rfl (hb2 n)
      _ = T.rel (X n) Y + T.rel Y (X n) := add_comm _ _
  have e : Y = Y' := le_antisymm (T.strict (le_antisymm h2 bot_le)) (T.strict (le_antisymm h1 bot_le))
  rw [e]
  exact hY'

end ExtendedWeight

namespace SubmoduleMeasure
variable {T : Closed_1} {ω : Module.Basis D ℤ O} {f : ℕ} {h_ne_99 : SubmoduleRankComparison T ω f} {B : PairedPrincipalPartBases T ω f}

theorem mem_coordinate_sublattice_of_tendsto (hf : 0 < f) {ι : Type} [Fintype ι] (A : ℕ → h_ne_99.Q.toint_102.Sub ι) (A' : h_ne_99.Q.toint_102.Sub ι)
    (hA : ∀ n, A n ∈ coordinate_sublattice_1 h_ne_99 B ι)
    (h : Tendsto (fun n => h_ne_99.Q.rel (A n) A' + h_ne_99.Q.rel A' (A n)) atTop (𝓝 0)) : A' ∈ coordinate_sublattice_1 h_ne_99 B ι := by
  have hT : Tendsto (fun n => T.rel (h_ne_99.J ι (A n)) (h_ne_99.J ι A') + T.rel (h_ne_99.J ι A') (h_ne_99.J ι (A n)))
      atTop (𝓝 0) := by
    simp_rw [h_ne_99.rel_map_eq_smul, ← mul_add]
    simpa using ENNReal.Tendsto.const_mul h (Or.inr (ENNReal.natCast_ne_top f))
  have hC : h_ne_99.J ι A' ∈ T.C (ι × D) := ExtendedWeight.mem_cone_of_rel_tendsto_zero _ _ (fun n => (hA n).1.1) hT
  have hIn : B.GeneratedFunctionAlgebra (h_ne_99.J ι A') := by
    show Tendsto (fun φ : ℝ => T.rel (h_ne_99.J ι A') (T.exists_uniform_valuation_bound_of_is_algebraic (-φ) (B.u ι))) atTop (𝓝 0)
    rw [ENNReal.tendsto_nhds_zero]
    intro ε hε
    obtain ⟨n, hn⟩ := ((ENNReal.tendsto_nhds_zero.1 hT) (ε / 2) (ENNReal.half_pos hε.ne')).exists
    filter_upwards [(ENNReal.tendsto_nhds_zero.1 (hA n).1.2) (ε / 2) (ENNReal.half_pos hε.ne')] with φ hφ
    calc T.rel (h_ne_99.J ι A') (T.exists_uniform_valuation_bound_of_is_algebraic (-φ) (B.u ι))
        ≤ T.rel (h_ne_99.J ι A') (h_ne_99.J ι (A n)) + T.rel (h_ne_99.J ι (A n)) (T.exists_uniform_valuation_bound_of_is_algebraic (-φ) (B.u ι)) := T.rel_triangle_1 _ _ _
      _ ≤ ε / 2 + ε / 2 := add_le_add (le_add_self.trans hn) hφ
      _ = ε := ENNReal.add_halves ε
  obtain ⟨n, hn⟩ := ((ENNReal.tendsto_nhds_zero.1 hT) 1 zero_lt_one).exists
  refine ⟨⟨hC, hIn⟩, ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨(hA n).2, ?_⟩)
    (T.rel_triangle_1 _ (h_ne_99.J ι (A n)) _)⟩
  exact ne_top_of_le_ne_top ENNReal.one_ne_top (le_self_add.trans hn)

theorem exists_limit_of_compatible_lattices (hf : 0 < f) {ι : Type} [Fintype ι] (S : ℕ → h_ne_99.Q.toint_102.Sub ι) (hS : ∀ n, S n ∈ coordinate_sublattice_1 h_ne_99 B ι)
    (h : ∀ n : ℕ, S n = S (n + 1) ⊔ add_mul_mul_le_pow h_ne_99 (n : ℝ) ((h_ne_99.is_unit_of_not_dvd_1 B).pow ι)) :
    ∃ S' ∈ coordinate_sublattice_2 h_ne_99 B ι, ∀ n : ℕ, S' ⊔ add_mul_mul_le_pow h_ne_99 (n : ℝ) ((h_ne_99.is_unit_of_not_dvd_1 B).pow ι) = S n := by
  classical
  have ho : T.o.pow (ι × D) ∈ T.C (ι × D) := Closed_1.origin_mem_unit_cone_1
  have hu := B.mem_adjoin_and_derivation (κ := ι)
  have hu' := B.lift_mem_product_class (κ := ι)
  have h_loc_14639 : B.u' ι ≤ T.o.pow (ι × D) := (le_sup_right : B.u' ι ≤ B.u ι ⊔ B.u' ι).trans (B.sup ι).le
  have hXC : ∀ n, h_ne_99.J ι (S n) ∈ T.C (ι × D) := fun n => (hS n).1.1
  have h_loc_2688 : ∀ n, B.GeneratedFunctionAlgebra (h_ne_99.J ι (S n)) := fun n => (hS n).1.2
  have hX : ∀ n : ℕ, h_ne_99.J ι (S n) = h_ne_99.J ι (S (n + 1)) ⊔ T.exists_uniform_valuation_bound_of_is_algebraic n (B.u ι) := fun n => by
    rw [h n, h_ne_99.matrix_subspace_map_sup, shift_unit_pow]
  have hanti : ∀ n, h_ne_99.J ι (S n) ≤ h_ne_99.J ι (S 0) := by
    intro n
    induction n with
    | zero => exact le_rfl
    | succ k ih => exact (le_sup_left.trans (hX k).ge).trans ih
  have h_le_6967 : ∀ N : ℕ, h_ne_99.J ι (S N) ⊔ T.exists_uniform_valuation_bound_of_is_algebraic N (B.u' ι) ∈ T.L (ι × D) := by
    intro N
    have h_le_2627 : h_ne_99.J ι (S N) ⊔ T.exists_uniform_valuation_bound_of_is_algebraic N (B.u' ι) ∈ T.C (ι × D) := (T.C _).sup_mem (hXC N) (T.iterate_mem_ratio_closure _ _ hu')
    refine (Closed_1.mem_iff_relative_measure_ne_top h_le_2627).2 ?_
    rw [← B.sup ι]
    refine ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨?_, ?_⟩) (rel_sup_le _ _ _)
    · exact ne_top_of_le_ne_top (hS N).2 (rel_antitone_right _ le_sup_left)
    · refine ne_top_of_le_ne_top ?_ (rel_antitone_right _ le_sup_right)
      rw [(B.pure' ι).rel_transform_eq (Nat.cast_nonneg N)]
      exact ENNReal.ofReal_ne_top
  have hcomp : ∀ n : ℕ, h_ne_99.J ι (S n) ⊔ T.exists_uniform_valuation_bound_of_is_algebraic n (B.u' ι) =
      (h_ne_99.J ι (S (n + 1)) ⊔ T.exists_uniform_valuation_bound_of_is_algebraic (n + 1 : ℕ) (B.u' ι)) ⊔ T.exists_uniform_valuation_bound_of_is_algebraic n (T.o.pow (ι × D)) := by
    intro n
    rw [B.scaled_power_eq_sup, hX n]
    have hle : T.exists_uniform_valuation_bound_of_is_algebraic ((n + 1 : ℕ) : ℝ) (B.u' ι) ≤ T.exists_uniform_valuation_bound_of_is_algebraic n (B.u' ι) :=
      Closed_1.span_power_bound_antitone_1 (by exact_mod_cast Nat.le_succ n) hu'
    apply le_antisymm
    · exact sup_le (sup_le (le_sup_left.trans le_sup_left) (le_sup_left.trans le_sup_right))
        (le_sup_right.trans le_sup_right)
    · exact sup_le (sup_le (le_sup_left.trans le_sup_left) (hle.trans le_sup_right))
        (sup_le (le_sup_right.trans le_sup_left) le_sup_right)
  obtain ⟨U, h_ne_zero_1173, h_loc_20672⟩ := T.limit (fun N => h_ne_99.J ι (S N) ⊔ T.exists_uniform_valuation_bound_of_is_algebraic N (B.u' ι)) h_le_6967 hcomp
  have h_loc_8244 : ∀ n : ℕ, U ⊔ T.exists_uniform_valuation_bound_of_is_algebraic n (T.o.pow (ι × D)) = h_ne_99.J ι (S n) ⊔ T.exists_uniform_valuation_bound_of_is_algebraic n (B.u' ι) := h_loc_20672
  have h_loc_10578 : U ≤ h_ne_99.J ι (S 0) := by
    refine Closed_1.le_of_forall_le_sup h_ne_zero_1173 (hXC 0) fun φ => ?_
    calc U ≤ U ⊔ T.exists_uniform_valuation_bound_of_is_algebraic φ (T.o.pow (ι × D)) := le_sup_left
      _ = h_ne_99.J ι (S φ) ⊔ T.exists_uniform_valuation_bound_of_is_algebraic φ (B.u' ι) := h_loc_8244 φ
      _ ≤ h_ne_99.J ι (S 0) ⊔ T.exists_uniform_valuation_bound_of_is_algebraic φ (T.o.pow (ι × D)) :=
        sup_le_sup (hanti φ) ((Closed_1.transform_le_transform_iff _ hu' ho).2 h_loc_14639)
  have h_loc_23982 : B.GeneratedFunctionAlgebra U := PairedPrincipalPartBases.GeneratedFunctionAlgebra.mono B (h_loc_2688 0) h_loc_10578
  have h_loc_21497 : indexed_submodule_condition T ω U := fun a => by
    have h_loc_13029 : ∀ φ : ℕ, indexed_submodule_condition T ω (h_ne_99.J ι (S φ) ⊔ T.exists_uniform_valuation_bound_of_is_algebraic φ (B.u' ι)) := fun φ =>
      indexed_submodule_condition_sup T ω (h_ne_99.indexed_submodule_image_1 _) (indexed_submodule_condition_scale hu' (B.prime_component_eq ι) _)
    refine Closed_1.le_of_forall_le_sup (T.matrix_mem_1 _ _ h_ne_zero_1173) h_ne_zero_1173 fun φ => ?_
    calc scalar_subobject_transform T ω a U ≤ scalar_subobject_transform T ω a (h_ne_99.J ι (S φ) ⊔ T.exists_uniform_valuation_bound_of_is_algebraic φ (B.u' ι)) :=
          int_102.Sub.map_monomial_1 _ (le_sup_left.trans (h_loc_8244 φ).le)
      _ ≤ h_ne_99.J ι (S φ) ⊔ T.exists_uniform_valuation_bound_of_is_algebraic φ (B.u' ι) := h_loc_13029 φ a
      _ = U ⊔ T.exists_uniform_valuation_bound_of_is_algebraic φ (T.o.pow (ι × D)) := (h_loc_8244 φ).symm
  have h_ne_zero_462 : ∀ n : ℕ, U ⊔ T.exists_uniform_valuation_bound_of_is_algebraic n (B.u ι) = h_ne_99.J ι (S n) := by
    intro n
    have h_loc_16648 : B.GeneratedFunctionAlgebra (U ⊔ T.exists_uniform_valuation_bound_of_is_algebraic n (B.u ι)) :=
      PairedPrincipalPartBases.GeneratedFunctionAlgebra.ana_100 B h_loc_23982 (PairedPrincipalPartBases.GeneratedFunctionAlgebra.exists_uniform_valuation_bound_of_is_algebraic B hu (PairedPrincipalPartBases.generated_function_algebra_universal B) _)
    have he : U ⊔ T.exists_uniform_valuation_bound_of_is_algebraic n (B.u ι) ⊔ T.exists_uniform_valuation_bound_of_is_algebraic n (B.u' ι) = h_ne_99.J ι (S n) ⊔ T.exists_uniform_valuation_bound_of_is_algebraic n (B.u' ι) := by
      rw [sup_assoc, ← B.scaled_power_eq_sup, h_loc_8244]
    have h1 := PairedPrincipalPartBases.relative_value_sup_invariant B h_loc_16648 (h_loc_2688 n) (n : ℝ)
    have h2 := PairedPrincipalPartBases.relative_value_sup_invariant B (h_loc_2688 n) h_loc_16648 (n : ℝ)
    rw [he, T.ree_100 (le_refl (h_ne_99.J ι (S n) ⊔ T.exists_uniform_valuation_bound_of_is_algebraic n (B.u' ι)))] at h1 h2
    exact le_antisymm (T.strict h1.symm) (T.strict h2.symm)
  have blo_104 : h_ne_99.J ι (h_ne_99.project_submodule U) = U := h_ne_99.expand_contract_indexed_submodule h_loc_21497
  refine ⟨h_ne_99.project_submodule U, ?_, fun n => ?_⟩
  · refine ⟨?_, ?_⟩ <;> rw [blo_104]
    exacts [h_ne_zero_1173, h_loc_23982]
  · apply (h_ne_99.J ι).injective
    rw [h_ne_99.matrix_subspace_map_sup, shift_unit_pow, blo_104, h_ne_zero_462 n]

end SubmoduleMeasure

end com_125.Field
