module

public import P.ExistsCountableCompatibleExtension_M76425
public import P.HadamardSpaceProjectiveChain_M88553
import P.BasePowMono_M19577

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
universe u

structure CommensurableSublatticeFamily (R : Type) [CommRing R] extends CompleteStrictRank.{u} R where
  o : toint_102.Sub Unit
  L : ∀ (ι : Type) [Fintype ι], Sublattice (toint_102.Sub ι)
  mem_valuation_subring_of_is_integral_2 : ∀ ι [Fintype ι], o.pow ι ∈ L ι
  fin : ∀ {ι} [Fintype ι], ∀ A ∈ L ι, rel A (o.pow ι) ≠ ∞ ∧ rel (o.pow ι) A ≠ ∞
  inf_matrix_preimage : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R), ∀ A ∈ L ι, ∀ B ∈ L κ,
    A ⊓ B.exi_108 t ∈ L ι
  map_sup_mem : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R), ∀ A ∈ L ι, ∀ B ∈ L κ,
    A.map t ⊔ B ∈ L κ
  map_mem' : ∀ {ι κ} [Fintype ι] [Fintype κ] [DecidableEq κ] (t : Matrix κ ι R) (s : Matrix ι κ R),
    t * s = 1 → (∀ A ∈ L ι, A.map t ∈ L κ) ∧ ∀ A ∈ L ι, A.exi_108 s ∈ L κ
  sum_index_mem : ∀ {ι κ} [Fintype ι] [Fintype κ], ∀ A ∈ L ι, ∀ B ∈ L κ, A.sum_index_submodule B ∈ L (ι ⊕ κ)
  closed : ∀ {ι} [Fintype ι] (A : ℕ → toint_102.Sub ι) (B), (∀ n, A n ∈ L ι) →
    Tendsto (fun n => rel (A n) B + rel B (A n)) atTop (𝓝 0) → B ∈ L ι
  shift : ℝ → ∀ (ι : Type) [Fintype ι], L ι ≃o L ι
  shift_add : ∀ s t ι [Fintype ι] A, shift (s + t) ι A = shift s ι (shift t ι A)
  rel_shift_shift : ∀ s ι [Fintype ι] (A B : L ι), rel (shift s ι A).1 (shift s ι B).1 = rel A.1 B.1
  shift_bounds : ∀ s ι [Fintype ι], 0 ≤ s → o.pow ι ≤ (shift s ι ⟨_, mem_valuation_subring_of_is_integral_2 ι⟩).1 ∧
    rel (shift s ι ⟨_, mem_valuation_subring_of_is_integral_2 ι⟩).1 (o.pow ι) = ENNReal.ofReal (s * Fintype.card ι)
  shift_map : ∀ s {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (A : L ι) (B : L κ),
    (shift s κ ⟨_, map_sup_mem t A.1 A.2 B.1 B.2⟩).1 = (shift s ι A).1.map t ⊔ (shift s κ B).1
  matrix_family_compatibility : ∀ s {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (A : L ι) (B : L κ),
    (shift s ι ⟨_, inf_matrix_preimage t A.1 A.2 B.1 B.2⟩).1 = (shift s ι A).1 ⊓ (shift s κ B).1.exi_108 t
  rectangular_matrix_relation : ∀ r {ι κ} [Fintype ι] [Fintype κ] [DecidableEq κ] (t : Matrix κ ι R)
    (s : Matrix ι κ R) (h : t * s = 1) (A : L ι),
    (shift r κ ⟨_, (map_mem' t s h).1 A.1 A.2⟩).1 = (shift r ι A).1.map t ∧
      (shift r κ ⟨_, (map_mem' t s h).2 A.1 A.2⟩).1 = (shift r ι A).1.exi_108 s
  scalar_family_compatibility : ∀ r {ι κ} [Fintype ι] [Fintype κ] (A : L ι) (B : L κ),
    (shift r (ι ⊕ κ) ⟨_, sum_index_mem A.1 A.2 B.1 B.2⟩).1 = (shift r ι A).1.sum_index_submodule (shift r κ B).1

namespace CommensurableSublatticeFamily
variable {R : Type} [CommRing R] (N : CommensurableSublatticeFamily.{u} R) (ι : Type) [Fintype ι]
def compact_chart_density_gluing {ι : Type} [Fintype ι] (A : N.toint_102.Sub ι) : ℝ :=
  (N.rel A (N.o.pow ι)).toReal - (N.rel (N.o.pow ι) A).toReal

theorem map_origin_eq_zero : N.compact_chart_density_gluing (N.o.pow ι) = 0 := sub_self _
section Basic
variable {N ι} {A B : N.toint_102.Sub ι}

private theorem rel_ne_top (hA : A ∈ N.L ι) (hB : B ∈ N.L ι) : N.rel A B ≠ ∞ :=
  ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨(N.fin A hA).1, (N.fin B hB).2⟩)
    (N.rel_triangle_1 A (N.o.pow ι) B)

private theorem relative_difference_of_common_lower_bound {D : N.toint_102.Sub ι} (hA : A ∈ N.L ι) (hB : B ∈ N.L ι)
    (hD : D ∈ N.L ι) (h : D ≤ A) (h' : D ≤ B) :
    (N.rel A B).toReal - (N.rel B A).toReal = (N.rel A D).toReal - (N.rel B D).toReal := by
  have hI : A ⊓ B ∈ N.L ι := (N.L ι).infClosed hA hB
  have e1 := N.rel_add (le_inf h h') (inf_le_left : A ⊓ B ≤ A)
  have e2 := N.rel_add (le_inf h h') (inf_le_right : A ⊓ B ≤ B)
  rw [N.rel_inf_right] at e1
  rw [show N.rel B (A ⊓ B) = N.rel B A by rw [inf_comm]; exact N.rel_inf_right B A] at e2
  rw [e1, e2, ENNReal.toReal_add (rel_ne_top hA hB) (rel_ne_top hI hD),
    ENNReal.toReal_add (rel_ne_top hB hA) (rel_ne_top hI hD)]
  ring

private theorem density_sub_eq_rel_sub (hA : A ∈ N.L ι) (hB : B ∈ N.L ι) :
    N.compact_chart_density_gluing A - N.compact_chart_density_gluing B = (N.rel A B).toReal - (N.rel B A).toReal := by
  have hO := N.mem_valuation_subring_of_is_integral_2 ι
  have hD : A ⊓ B ⊓ N.o.pow ι ∈ N.L ι := (N.L ι).infClosed ((N.L ι).infClosed hA hB) hO
  unfold compact_chart_density_gluing
  linarith [relative_difference_of_common_lower_bound hA hO hD (inf_le_left.trans inf_le_left) inf_le_right,
    relative_difference_of_common_lower_bound hB hO hD (inf_le_left.trans inf_le_right) inf_le_right,
    relative_difference_of_common_lower_bound hA hB hD (inf_le_left.trans inf_le_left) (inf_le_left.trans inf_le_right)]

private theorem density_sub_eq_rel_real (hA : A ∈ N.L ι) (hB : B ∈ N.L ι) (h : B ≤ A) :
    N.compact_chart_density_gluing A - N.compact_chart_density_gluing B = (N.rel A B).toReal := by
  rw [density_sub_eq_rel_sub hA hB, N.ree_100 h, ENNReal.toReal_zero, sub_zero]

private theorem rel_eq_of_real_density_sub (hA : A ∈ N.L ι) (hB : B ∈ N.L ι) (h : B ≤ A) :
    N.rel A B = ENNReal.ofReal (N.compact_chart_density_gluing A - N.compact_chart_density_gluing B) := by
  rw [density_sub_eq_rel_real hA hB h, ENNReal.ofReal_toReal (rel_ne_top hA hB)]

private theorem shift_zero_eq_value (A : N.L ι) : N.shift 0 ι A = A :=
  (N.shift 0 ι).injective (by rw [← N.shift_add, add_zero])

private theorem density_shift_1 {s : ℝ} (hs : 0 ≤ s) (A : N.L ι) :
    N.compact_chart_density_gluing (N.shift s ι A).1 = N.compact_chart_density_gluing A.1 + s * Fintype.card ι := by
  obtain ⟨hle, hrel⟩ := N.shift_bounds s ι hs
  have h := density_sub_eq_rel_real (N.shift s ι ⟨_, N.mem_valuation_subring_of_is_integral_2 ι⟩).2 (N.mem_valuation_subring_of_is_integral_2 ι) hle
  rw [hrel, ENNReal.toReal_ofReal (by positivity)] at h
  have h1 := density_sub_eq_rel_sub (N.shift s ι A).2 (N.shift s ι ⟨_, N.mem_valuation_subring_of_is_integral_2 ι⟩).2
  rw [N.rel_shift_shift, N.rel_shift_shift, ← density_sub_eq_rel_sub A.2 (N.mem_valuation_subring_of_is_integral_2 ι)] at h1
  linarith [map_origin_eq_zero N ι]
end Basic

variable {N ι} in
theorem sup_inf_measure_identity (A B : N.L ι) :
    N.compact_chart_density_gluing (A ⊔ B).1 + N.compact_chart_density_gluing (A ⊓ B).1 = N.compact_chart_density_gluing A.1 + N.compact_chart_density_gluing B.1 := by
  have h1 := density_sub_eq_rel_real (A ⊔ B).2 A.2 (le_sup_left : A ≤ A ⊔ B)
  have h2 := density_sub_eq_rel_real B.2 (A ⊓ B).2 (inf_le_right : A ⊓ B ≤ B)
  erw [N.rel_sup_left, ← N.rel_inf_right B.1, inf_comm] at h1
  linarith [h1.trans h2.symm]

theorem chart_density_strict_mono : StrictMono fun A : N.L ι => N.compact_chart_density_gluing A.1 := by
  intro A B hAB
  have := ENNReal.toReal_pos (fun h0 => hAB.not_ge (N.strict h0)) (rel_ne_top B.2 A.2)
  dsimp only
  linarith [density_sub_eq_rel_real B.2 A.2 hAB.le]

theorem tendsto_density_of_sequence (a : ℕ → N.L ι) (h : Monotone a)
    (hb : BddAbove (Set.range fun n => N.compact_chart_density_gluing (a n).1)) :
    ∃ b : N.L ι, (∀ n, a n ≤ b) ∧ Tendsto (fun n => N.compact_chart_density_gluing (a n).1) atTop (𝓝 (N.compact_chart_density_gluing b.1)) := by
  obtain ⟨C, hC⟩ := hb
  have hsup : (⨆ n, N.rel (a n).1 (a 0).1) ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := C - N.compact_chart_density_gluing (a 0).1)) (iSup_le fun n =>
      (rel_eq_of_real_density_sub (a n).2 (a 0).2 (h n.zero_le)).trans_le
        (ENNReal.ofReal_le_ofReal (by linarith [hC ⟨n, rfl⟩])))
  obtain ⟨B, hB1, submodule_independence⟩ := N.complete.up (fun n => (a n).1) h hsup
  have h_loc_12207 : B ∈ N.L ι := N.closed _ B (fun n => (a n).2) (by simpa [hB1] using submodule_independence)
  refine ⟨⟨B, h_loc_12207⟩, fun n => N.strict (hB1 n), ?_⟩
  convert (tendsto_const_nhds (x := N.compact_chart_density_gluing B)).sub
    ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp submodule_independence) using 2
  · simp [← density_sub_eq_rel_real h_loc_12207 (a _).2 (N.strict (hB1 _))]
  · simp

theorem tendsto_density_of_limit (a : ℕ → N.L ι) (h : Antitone a)
    (hb : BddBelow (Set.range fun n => N.compact_chart_density_gluing (a n).1)) :
    ∃ b : N.L ι, (∀ n, b ≤ a n) ∧ Tendsto (fun n => N.compact_chart_density_gluing (a n).1) atTop (𝓝 (N.compact_chart_density_gluing b.1)) := by
  obtain ⟨C, hC⟩ := hb
  have hsup : (⨆ n, N.rel (a 0).1 (a n).1) ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := N.compact_chart_density_gluing (a 0).1 - C)) (iSup_le fun n =>
      (rel_eq_of_real_density_sub (a 0).2 (a n).2 (h n.zero_le)).trans_le
        (ENNReal.ofReal_le_ofReal (by linarith [hC ⟨n, rfl⟩])))
  obtain ⟨B, hB1, submodule_independence⟩ := N.complete.down (fun n => (a n).1) h hsup
  have h_loc_12207 : B ∈ N.L ι := N.closed _ B (fun n => (a n).2) (by simpa [hB1] using submodule_independence)
  refine ⟨⟨B, h_loc_12207⟩, fun n => N.strict (hB1 n), ?_⟩
  convert (tendsto_const_nhds (x := N.compact_chart_density_gluing B)).add
    ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp submodule_independence) using 2
  · simp [← density_sub_eq_rel_real (a _).2 h_loc_12207 (N.strict (hB1 _))]
  · simp

theorem density_shift (s : ℝ) (A : N.L ι) :
    N.compact_chart_density_gluing (N.shift s ι A).1 = N.compact_chart_density_gluing A.1 + s * Fintype.card ι := by
  rcases le_or_gt 0 s with hs | hs
  · exact density_shift_1 hs A
  · have h := density_shift_1 (neg_nonneg.2 hs.le) (N.shift s ι A)
    rw [← N.shift_add, neg_add_cancel, shift_zero_eq_value] at h
    linarith

instance : ShiftedValuedLattice (N.L ι) where
  val A := N.compact_chart_density_gluing A.1
  sym_101 := sup_inf_measure_identity
  strict := chart_density_strict_mono N ι
  up := tendsto_density_of_sequence N ι
  down := tendsto_density_of_limit N ι
  rank := Fintype.card ι
  shift s := N.shift s ι
  shift_add s t := N.shift_add s t ι
  eval_append_replicate := density_shift N ι
  base := ⟨_, N.mem_valuation_subring_of_is_integral_2 ι⟩
  eval_section_le_sum := map_origin_eq_zero N ι
  base_le_shift s hs := (N.shift_bounds s ι hs).1

abbrev X := ProjectiveKobayashiChain (N.L Unit)
section Laws
variable {N ι} {κ : Type} [Fintype κ]

theorem rel_ne_top_of_generic_fiberwise (A B : N.L ι) : N.rel A.1 B.1 ≠ ∞ := rel_ne_top A.2 B.2

theorem rel_eq_of_real (A B : N.L ι) : N.rel A.1 B.1 = ENNReal.ofReal (Con_101.rel A B) :=
  (N.rel_inf_right A.1 B.1).symm.trans (rel_eq_of_real_density_sub A.2 (A ⊓ B).2 inf_le_left)

theorem density_sub_eq_relative_difference (A B : N.L ι) :
    N.compact_chart_density_gluing A.1 - N.compact_chart_density_gluing B.1 = (N.rel A.1 B.1).toReal - (N.rel B.1 A.1).toReal := density_sub_eq_rel_sub A.2 B.2

private theorem submodule_measure_of_split_matrix {μ : Type} [Fintype μ] [DecidableEq ι] {j : Matrix ι μ R}
    {p : Matrix κ ι R} {r : Matrix μ ι R} {s : Matrix ι κ R} (h₃ : j * r + s * p = 1)
    (h₄ : p * j = 0) (X : N.toint_102.Sub ι) : (X.exi_108 j).map j = X ⊓ int_102.Sub.exi_108 p ⊥ := by
  rw [int_102.Sub.map_inf_preimage_eq, inf_comm]
  congr 1
  refine le_antisymm ?_ (int_102.Sub.le_iff_pointwise.2 fun x hx => ?_)
  · rw [int_102.Sub.map_le_iff_le_comap_2, int_102.Sub.matrix_pullback_comp, h₄, int_102.Sub.matrix_preimage_zero]
  · have hp : arithmeticAction_1 N.W p x = 0 := by simpa using int_102.Sub.mem_matrix_preimage_iff.1 hx
    refine int_102.Sub.variable_pow_eq_sum_iff_map.2 ⟨arithmeticAction_1 N.W r x, by simp, ?_⟩
    simpa [witt_action_add, matrix_mul_action_eq_comp_apply, hp] using   congrArg (fun t => arithmeticAction_1 N.W t x) h₃

private theorem map_pow_of_right_inverse [DecidableEq κ] {p : Matrix κ ι R} {s : Matrix ι κ R}
    (h : p * s = 1) (U : N.toint_102.Sub Unit) : (U.pow ι).map p = U.pow κ := by
  refine le_antisymm (int_102.Sub.le_iff_pointwise.2 fun y hy => ?_) ?_
  · obtain ⟨x, hx, rfl⟩ := int_102.Sub.variable_pow_eq_sum_iff_map.1 hy
    rw [int_102.Sub.aeval_mem_submodule_pow] at hx ⊢
    refine fun k => ?_
    convert Submodule.sum_mem (t := Finset.univ) _ fun i _ => Submodule.smul_mem _ (p k i) (hx i)
      using 1
    funext u
    simp [binary_map_apply_eq_sum, Finset.sum_apply]
  · calc U.pow κ = ((U.pow κ).map s).map p := by rw [int_102.Sub.ring_map_comp_compatible, h, int_102.Sub.map_one_1]
      _ ≤ (U.pow ι).map p :=
        int_102.Sub.map_monomial_1 p (int_102.Sub.map_le_iff_le_comap_2.2 (int_102.Sub.matrix_preimage_pow_of_left_inverse h U).ge)

theorem split_matrix_decomposition {μ : Type} [Fintype μ] [DecidableEq ι] [DecidableEq κ] [DecidableEq μ]
    (j : Matrix ι μ R) (p : Matrix κ ι R) (r : Matrix μ ι R) (s : Matrix ι κ R) (h₁ : r * j = 1)
    (h₂ : p * s = 1) (h₃ : j * r + s * p = 1) (h₄ : p * j = 0) {A : N.toint_102.Sub ι}
    (hA : A ∈ N.L ι) : N.compact_chart_density_gluing A = N.compact_chart_density_gluing (A.exi_108 j) + N.compact_chart_density_gluing (A.map p) := by
  have hO := N.mem_valuation_subring_of_is_integral_2 ι
  have hD : A ⊓ N.o.pow ι ∈ N.L ι := (N.L ι).infClosed hA hO
  have hj : ∀ {X}, X ∈ N.L ι → X.exi_108 j ∈ N.L μ := fun hX => (N.map_mem' r j h₁).2 _ hX
  have hp : ∀ {X}, X ∈ N.L ι → X.map p ∈ N.L κ := fun hX => (N.map_mem' p s h₂).1 _ hX
  have key : ∀ {X}, X ∈ N.L ι → A ⊓ N.o.pow ι ≤ X → (N.rel X (A ⊓ N.o.pow ι)).toReal =
      (N.compact_chart_density_gluing (X.map p) - N.compact_chart_density_gluing ((A ⊓ N.o.pow ι).map p)) +
        (N.compact_chart_density_gluing (X.exi_108 j) - N.compact_chart_density_gluing ((A ⊓ N.o.pow ι).exi_108 j)) := by
    intro X hX hle
    rw [density_sub_eq_rel_real (hp hX) (hp hD) (int_102.Sub.map_monomial_1 p hle),
      density_sub_eq_rel_real (hj hX) (hj hD) (int_102.Sub.monotone_setoid_comap j hle),
      ← ENNReal.toReal_add (rel_ne_top (hp hX) (hp hD)) (rel_ne_top (hj hX) (hj hD)),
      N.rel_eq_map_add_kernel p hle, ← submodule_measure_of_split_matrix h₃ h₄, N.rel_map_eq_rel_preimage j]
  have h_loc_11427 := key hO inf_le_right
  rw [map_pow_of_right_inverse h₂, int_102.Sub.matrix_preimage_pow_of_left_inverse h₁, map_origin_eq_zero, map_origin_eq_zero] at h_loc_11427
  linarith [map_origin_eq_zero N ι, key hA inf_le_left,
    (density_sub_eq_rel_sub hA hO).trans (relative_difference_of_common_lower_bound hA hO hD inf_le_left inf_le_right)]

private theorem matrix_reindex_mem (e : κ ≃ ι) {X : N.toint_102.Sub κ} (hX : X ∈ N.L κ) :
    X.exi_108 (complexity_select_option R e) ∈ N.L ι := by
  classical
  exact (N.map_mem' (complexity_select_option R e.symm) (complexity_select_option R e)
    (by rw [selection_matrix_mul_1, Equiv.self_comp_symm, selection_complexity_id])).2 X hX

private theorem weighted_product_mem {J J' : Type} [Fintype J] [Fintype J'] (e : J ≃ J')
    (h : ∀ A : J → N.toint_102.Sub ι, (∀ j, A j ∈ N.L ι) → int_102.Sub.wei_100 A ∈ N.L (ι × J))
    (A : J' → N.toint_102.Sub ι) (hA : ∀ j, A j ∈ N.L ι) : int_102.Sub.wei_100 A ∈ N.L (ι × J') := by
  convert matrix_reindex_mem ((Equiv.refl ι).prodCongr e) (h (A ∘ e) fun j => hA (e j)) using 1
  ext x
  simp [int_102.Sub.mem_weighted_product_iff, Function.comp_def, e.forall_congr_left]

private theorem weighted_option_product_mem {J : Type} [Fintype J]
    (h : ∀ A : J → N.toint_102.Sub ι, (∀ j, A j ∈ N.L ι) → int_102.Sub.wei_100 A ∈ N.L (ι × J))
    (A : Option J → N.toint_102.Sub ι) (hA : ∀ j, A j ∈ N.L ι) :
    int_102.Sub.wei_100 A ∈ N.L (ι × Option J) := by
  convert matrix_reindex_mem (((Equiv.refl ι).prodCongr (Equiv.optionEquivSumPUnit.{0} J)).trans
    ((Equiv.prodSumDistrib ι J PUnit).trans ((Equiv.refl _).sumCongr (Equiv.prodPUnit ι)))).symm
    (N.sum_index_mem _ (h (A ∘ some) fun j => hA _) _ (hA none)) using 1
  ext x
  rw [int_102.Sub.mem_weighted_product_iff, int_102.Sub.mem_selection_preimage_iff, int_102.Sub.mem_sum_index_submodule_iff, int_102.Sub.mem_weighted_product_iff]
  simp [Option.forall, and_comm]

theorem indexed_comap_inf_mem {J : Type} [Fintype J] {A : J → N.toint_102.Sub ι} (h : ∀ j, A j ∈ N.L ι) :
    int_102.Sub.wei_100 A ∈ N.L (ι × J) := by
  refine Fintype.induction_empty_option (P := fun J [Fintype J] => ∀ A : J → N.toint_102.Sub ι,
    (∀ j, A j ∈ N.L ι) → int_102.Sub.wei_100 A ∈ N.L (ι × J)) ?_ ?_ (fun _ => weighted_option_product_mem) J A h
  · intro α β _ e h
    let := Fintype.ofEquiv β e.symm
    exact weighted_product_mem e h
  · intro A _
    convert N.mem_valuation_subring_of_is_integral_2 (ι × PEmpty) using 1
    ext x
    simp [Subsingleton.elim x 0, zero_mem]

theorem pow_mem_witt_evaluation_submodule {A : N.toint_102.Sub Unit} (h : A ∈ N.L Unit) : A.pow ι ∈ N.L ι := by
  convert matrix_reindex_mem (Equiv.punitProd ι) (indexed_comap_inf_mem (J := ι) fun _ => h) using 1
  ext x
  rw [int_102.Sub.aeval_mem_submodule_pow, int_102.Sub.mem_selection_preimage_iff, int_102.Sub.mem_weighted_product_iff]
  rfl
end Laws
end CommensurableSublatticeFamily

end Ari_102
