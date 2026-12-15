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
  inf_matrix_preimage : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R), ∀ A ∈ L ι, ∀ B ∈ L κ, A ⊓ B.exi_108 t ∈ L ι
  map_sup_mem : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R), ∀ A ∈ L ι, ∀ B ∈ L κ, A.map t ⊔ B ∈ L κ
  map_mem' : ∀ {ι κ} [Fintype ι] [Fintype κ] [DecidableEq κ] (t : Matrix κ ι R) (s : Matrix ι κ R), t * s = 1 →
    (∀ A ∈ L ι, A.map t ∈ L κ) ∧ ∀ A ∈ L ι, A.exi_108 s ∈ L κ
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
  rectangular_matrix_relation : ∀ r {ι κ} [Fintype ι] [Fintype κ] [DecidableEq κ] (t : Matrix κ ι R) (s : Matrix ι κ R)
    (h : t * s = 1) (A : L ι), (shift r κ ⟨_, (map_mem' t s h).1 A.1 A.2⟩).1 = (shift r ι A).1.map t ∧
      (shift r κ ⟨_, (map_mem' t s h).2 A.1 A.2⟩).1 = (shift r ι A).1.exi_108 s
  scalar_family_compatibility : ∀ r {ι κ} [Fintype ι] [Fintype κ] (A : L ι) (B : L κ),
    (shift r (ι ⊕ κ) ⟨_, sum_index_mem A.1 A.2 B.1 B.2⟩).1 = (shift r ι A).1.sum_index_submodule (shift r κ B).1

namespace CommensurableSublatticeFamily
variable {R : Type} [CommRing R] (N : CommensurableSublatticeFamily.{u} R) (ι : Type) [Fintype ι]
def compact_chart_density_gluing {ι : Type} [Fintype ι] (A : N.toint_102.Sub ι) : ℝ :=
  (N.rel A (N.o.pow ι)).toReal - (N.rel (N.o.pow ι) A).toReal
section Basic
variable {N ι} {A B : N.toint_102.Sub ι}
private theorem rel_ne_top (hA : A ∈ N.L ι) (hB : B ∈ N.L ι) : N.rel A B ≠ ∞ :=
  ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨(N.fin A hA).1, (N.fin B hB).2⟩) (N.rel_triangle_1 A _ B)
private theorem relative_difference_of_common_lower_bound {D : N.toint_102.Sub ι} (hA : A ∈ N.L ι) (hB : B ∈ N.L ι) (hD : D ∈ N.L ι) (h : D ≤ A)
    (h' : D ≤ B) : (N.rel A B).toReal - (N.rel B A).toReal = (N.rel A D).toReal - (N.rel B D).toReal := by
  have hAB := (N.L ι).inf_mem hA hB
  have e := N.rel_add (le_inf h h') inf_le_left
  have e' := N.rel_add (le_inf h h') inf_le_right
  rw [N.rel_inf_right] at e
  rw [show N.rel B (A ⊓ B) = N.rel B A by rw [inf_comm, N.rel_inf_right]] at e'
  rw [e, e', ENNReal.toReal_add (rel_ne_top hA hB) (rel_ne_top hAB hD), ENNReal.toReal_add (rel_ne_top hB hA) (rel_ne_top hAB hD)]
  ring
private theorem density_sub_eq_rel_sub (hA : A ∈ N.L ι) (hB : B ∈ N.L ι) :
    N.compact_chart_density_gluing A - N.compact_chart_density_gluing B = (N.rel A B).toReal - (N.rel B A).toReal := by
  have ho := N.mem_valuation_subring_of_is_integral_2 ι
  have hD := (N.L ι).inf_mem ((N.L ι).inf_mem hA hB) ho
  have legendre_parameter : A ⊓ B ⊓ N.o.pow ι ≤ A := inf_le_left.trans inf_le_left
  have h_le_5680 : A ⊓ B ⊓ N.o.pow ι ≤ B := inf_le_left.trans inf_le_right
  rw [compact_chart_density_gluing, compact_chart_density_gluing, relative_difference_of_common_lower_bound hA ho hD legendre_parameter inf_le_right, relative_difference_of_common_lower_bound hB ho hD h_le_5680 inf_le_right, relative_difference_of_common_lower_bound hA hB hD legendre_parameter h_le_5680]
  ring
private theorem density_sub_eq_rel_real (hA : A ∈ N.L ι) (hB : B ∈ N.L ι) (h : B ≤ A) :
    N.compact_chart_density_gluing A - N.compact_chart_density_gluing B = (N.rel A B).toReal := by
  rw [density_sub_eq_rel_sub hA hB, N.ree_100 h, ENNReal.toReal_zero, sub_zero]
private theorem rel_eq_of_real_density_sub (hA : A ∈ N.L ι) (hB : B ∈ N.L ι) (h : B ≤ A) :
    N.rel A B = ENNReal.ofReal (N.compact_chart_density_gluing A - N.compact_chart_density_gluing B) := by
  rw [density_sub_eq_rel_real hA hB h, ENNReal.ofReal_toReal (rel_ne_top hA hB)]
private theorem shift_zero_eq_value (A : N.L ι) : N.shift 0 ι A = A :=
  (N.shift 0 ι).injective (by rw [← N.shift_add, add_zero])
private theorem density_shift_eq_add (s : ℝ) (A : N.L ι) :
    N.compact_chart_density_gluing (N.shift s ι A).1 = N.compact_chart_density_gluing A.1 + N.compact_chart_density_gluing (N.shift s ι ⟨_, N.mem_valuation_subring_of_is_integral_2 ι⟩).1 := by
  have h := density_sub_eq_rel_sub (N.shift s ι A).2 (N.shift s ι ⟨_, N.mem_valuation_subring_of_is_integral_2 ι⟩).2
  rw [N.rel_shift_shift, N.rel_shift_shift] at h
  rw [compact_chart_density_gluing.eq_1 N A.1, ← h, sub_add_cancel]
private theorem density_shift_1 {s : ℝ} (hs : 0 ≤ s) (A : N.L ι) :
    N.compact_chart_density_gluing (N.shift s ι A).1 = N.compact_chart_density_gluing A.1 + s * Fintype.card ι := by
  obtain ⟨h, h'⟩ := N.shift_bounds s ι hs
  rw [density_shift_eq_add, compact_chart_density_gluing.eq_1 N (N.shift s ι _).1, h', N.ree_100 h, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_zero, sub_zero]
end Basic
variable {N ι} in
theorem sup_inf_measure_identity (A B : N.L ι) : N.compact_chart_density_gluing (A ⊔ B).1 + N.compact_chart_density_gluing (A ⊓ B).1 = N.compact_chart_density_gluing A.1 + N.compact_chart_density_gluing B.1 := by
  have h := density_sub_eq_rel_real (A ⊔ B).2 B.2 le_sup_right
  have h' := density_sub_eq_rel_real A.2 (A ⊓ B).2 inf_le_left
  rw [Sublattice.coe_sup, N.toRelativeSubmoduleMeasure.rel_sup_right_1] at h
  rw [Sublattice.coe_inf, N.rel_inf_right] at h'
  rw [Sublattice.coe_sup, Sublattice.coe_inf]
  linarith
theorem chart_density_strict_mono : StrictMono fun A : N.L ι => N.compact_chart_density_gluing A.1 := fun A B h => by
  have := ENNReal.toReal_pos (fun e => h.not_ge (N.strict e)) (rel_ne_top B.2 A.2)
  rwa [← density_sub_eq_rel_real B.2 A.2 h.le, sub_pos] at this
theorem tendsto_density_of_sequence (a : ℕ → N.L ι) (h : Monotone a) (hb : BddAbove (Set.range fun n => N.compact_chart_density_gluing (a n).1)) :
    ∃ b : N.L ι, (∀ n, a n ≤ b) ∧ Tendsto (fun n => N.compact_chart_density_gluing (a n).1) atTop (𝓝 (N.compact_chart_density_gluing b.1)) := by
  obtain ⟨C, hC⟩ := hb
  obtain ⟨B, h₀, hB⟩ := N.complete.up (fun n => (a n).1) h <|
    ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := C - N.compact_chart_density_gluing (a 0).1)) <| iSup_le fun n => by
      rw [rel_eq_of_real_density_sub (a n).2 (a 0).2 (h n.zero_le)]
      exact ENNReal.ofReal_le_ofReal (sub_le_sub_right (hC ⟨n, rfl⟩) _)
  have mem : B ∈ N.L ι := N.closed _ B (fun n => (a n).2) (by simpa only [h₀, zero_add] using hB)
  refine ⟨⟨B, mem⟩, fun n => N.strict (h₀ n), ?_⟩
  have lim := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hB).const_sub (N.compact_chart_density_gluing B)
  rw [ENNReal.toReal_zero, sub_zero] at lim
  refine lim.congr fun n => ?_
  rw [Function.comp_apply, ← density_sub_eq_rel_real mem (a n).2 (N.strict (h₀ n)), sub_sub_cancel]
theorem tendsto_density_of_limit (a : ℕ → N.L ι) (h : Antitone a) (hb : BddBelow (Set.range fun n => N.compact_chart_density_gluing (a n).1)) :
    ∃ b : N.L ι, (∀ n, b ≤ a n) ∧ Tendsto (fun n => N.compact_chart_density_gluing (a n).1) atTop (𝓝 (N.compact_chart_density_gluing b.1)) := by
  obtain ⟨C, hC⟩ := hb
  obtain ⟨B, h₀, hB⟩ := N.complete.down (fun n => (a n).1) h <|
    ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := N.compact_chart_density_gluing (a 0).1 - C)) <| iSup_le fun n => by
      rw [rel_eq_of_real_density_sub (a 0).2 (a n).2 (h n.zero_le)]
      exact ENNReal.ofReal_le_ofReal (sub_le_sub_left (hC ⟨n, rfl⟩) _)
  have mem : B ∈ N.L ι := N.closed _ B (fun n => (a n).2) (by simpa only [h₀, add_zero] using hB)
  refine ⟨⟨B, mem⟩, fun n => N.strict (h₀ n), ?_⟩
  have lim := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hB).const_add (N.compact_chart_density_gluing B)
  rw [ENNReal.toReal_zero, add_zero] at lim
  refine lim.congr fun n => ?_
  rw [Function.comp_apply, ← density_sub_eq_rel_real (a n).2 mem (N.strict (h₀ n)), add_sub_cancel]
theorem density_shift (s : ℝ) (A : N.L ι) : N.compact_chart_density_gluing (N.shift s ι A).1 = N.compact_chart_density_gluing A.1 + s * Fintype.card ι := by
  rcases le_total 0 s with hs | hs
  · exact density_shift_1 hs A
  · have h := density_shift_1 (neg_nonneg.2 hs) (N.shift s ι A)
    rw [← N.shift_add, neg_add_cancel, shift_zero_eq_value] at h
    linarith
theorem map_origin_eq_zero : N.compact_chart_density_gluing (N.o.pow ι) = 0 := sub_self _
instance : ShiftedValuedLattice (N.L ι) where
  val A := N.compact_chart_density_gluing A.1
  sym_101 := sup_inf_measure_identity
  strict := N.chart_density_strict_mono ι
  up := N.tendsto_density_of_sequence ι
  down := N.tendsto_density_of_limit ι
  rank := Fintype.card ι
  shift s := N.shift s ι
  shift_add s t := N.shift_add s t ι
  eval_append_replicate := N.density_shift ι
  base := ⟨_, N.mem_valuation_subring_of_is_integral_2 ι⟩
  eval_section_le_sum := N.map_origin_eq_zero ι
  base_le_shift s hs := (N.shift_bounds s ι hs).1
abbrev X := ProjectiveKobayashiChain (N.L Unit)
section Laws
variable {N ι} {κ : Type} [Fintype κ]
theorem rel_ne_top_of_generic_fiberwise (A B : N.L ι) : N.rel A.1 B.1 ≠ ∞ := rel_ne_top A.2 B.2
theorem rel_eq_of_real (A B : N.L ι) : N.rel A.1 B.1 = ENNReal.ofReal (Con_101.rel A B) := by
  rw [← N.rel_inf_right]
  exact rel_eq_of_real_density_sub A.2 (A ⊓ B).2 inf_le_left
theorem density_sub_eq_relative_difference (A B : N.L ι) : N.compact_chart_density_gluing A.1 - N.compact_chart_density_gluing B.1 = (N.rel A.1 B.1).toReal - (N.rel B.1 A.1).toReal :=
  density_sub_eq_rel_sub A.2 B.2
private theorem submodule_measure_of_split_matrix {μ : Type} [Fintype μ] [DecidableEq ι] {j : Matrix ι μ R} {p : Matrix κ ι R}
    {r : Matrix μ ι R} {s : Matrix ι κ R} (h₃ : j * r + s * p = 1) (h₄ : p * j = 0) (X : N.toint_102.Sub ι) :
    (X.exi_108 j).map j = X ⊓ int_102.Sub.exi_108 p ⊥ := by
  refine int_102.Sub.ext fun x => ⟨?_, fun ⟨hx, hp⟩ => ?_⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨hy, int_102.Sub.mem_matrix_preimage_iff.2 (int_102.Sub.mem_bot_of_empty_variables.2 (by rw [matrix_action_comp_1, h₄, zero_matrix_action]))⟩
  · have e : arithmeticAction_1 N.W j (arithmeticAction_1 N.W r x) = x := by
      have := one_matrix_action (R := R) x
      rwa [← h₃, witt_action_add, matrix_mul_action_eq_comp_apply, matrix_mul_action_eq_comp_apply, int_102.Sub.mem_bot_of_empty_variables.1 (int_102.Sub.mem_matrix_preimage_iff.1 hp), map_zero, add_zero] at this
    exact ⟨arithmeticAction_1 N.W r x, int_102.Sub.mem_matrix_preimage_iff.2 (e.symm ▸ hx), e⟩
theorem split_matrix_decomposition {μ : Type} [Fintype μ] [DecidableEq ι] [DecidableEq κ] [DecidableEq μ] (j : Matrix ι μ R)
    (p : Matrix κ ι R) (r : Matrix μ ι R) (s : Matrix ι κ R) (h₁ : r * j = 1) (h₂ : p * s = 1)
    (h₃ : j * r + s * p = 1) (h₄ : p * j = 0) {A : N.toint_102.Sub ι} (hA : A ∈ N.L ι) :
    N.compact_chart_density_gluing A = N.compact_chart_density_gluing (A.exi_108 j) + N.compact_chart_density_gluing (A.map p) := by
  have hj := (N.map_mem' r j h₁).2
  have hp := (N.map_mem' p s h₂).1
  have h_le_3433 : ∀ X ∈ N.L ι, ∀ D ∈ N.L ι, D ≤ X → N.compact_chart_density_gluing X - N.compact_chart_density_gluing D =
      N.compact_chart_density_gluing (X.map p) - N.compact_chart_density_gluing (D.map p) + (N.compact_chart_density_gluing (X.exi_108 j) - N.compact_chart_density_gluing (D.exi_108 j)) := fun X hX D hD h => by
    rw [density_sub_eq_rel_real hX hD h, density_sub_eq_rel_real (hp X hX) (hp D hD) (int_102.Sub.map_monomial_1 p h),
      density_sub_eq_rel_real (hj X hX) (hj D hD) (int_102.Sub.monotone_setoid_comap j h),
      ← ENNReal.toReal_add (rel_ne_top (hp X hX) (hp D hD)) (rel_ne_top (hj X hX) (hj D hD)),
      ← N.toRelativeSubmoduleMeasure.rel_map_eq_rel_preimage j, submodule_measure_of_split_matrix h₃ h₄, ← N.toRelativeSubmoduleMeasure.rel_eq_map_add_kernel p h]
  have hD := (N.L ι).inf_mem hA (N.mem_valuation_subring_of_is_integral_2 ι)
  have e := h_le_3433 A hA _ hD inf_le_left
  have e' := h_le_3433 _ (N.mem_valuation_subring_of_is_integral_2 ι) _ hD inf_le_right
  rw [int_102.Sub.map_id_pow h₂, int_102.Sub.matrix_preimage_pow_of_left_inverse h₁, map_origin_eq_zero, map_origin_eq_zero, map_origin_eq_zero] at e'
  linarith
omit [Fintype ι] in
private theorem inverse_selection_mul_selection [DecidableEq ι] (e : κ ≃ ι) : complexity_select_option R e.symm * complexity_select_option R e = 1 := by
  rw [selection_matrix_mul_1, e.self_comp_symm, selection_complexity_id]
private theorem matrix_reindex_mem (e : κ ≃ ι) {X : N.toint_102.Sub κ} (hX : X ∈ N.L κ) : X.exi_108 (complexity_select_option R e) ∈ N.L ι := by
  classical
  exact (N.map_mem' _ _ (inverse_selection_mul_selection e)).2 X hX
private theorem shift_reindex (s : ℝ) (e : κ ≃ ι) (X : N.L κ) :
    (N.shift s ι ⟨_, matrix_reindex_mem e X.2⟩).1 = (N.shift s κ X).1.exi_108 (complexity_select_option R e) := by
  classical
  exact (N.rectangular_matrix_relation s _ _ (inverse_selection_mul_selection e) X).2
private def sum_prod_equiv_prod_option (ι J : Type) : (ι × J) ⊕ ι ≃ ι × Option J where
  toFun := Sum.elim (fun p => (p.1, some p.2)) fun i => (i, none)
  invFun p := p.2.elim (.inr p.1) fun j => .inl (p.1, j)
  left_inv := by rintro (_ | _) <;> rfl
  right_inv := by rintro ⟨_, _ | _⟩ <;> rfl
theorem indexed_comap_inf_mem {J : Type} [Fintype J] {A : J → N.toint_102.Sub ι} (h : ∀ j, A j ∈ N.L ι) :
    int_102.Sub.wei_100 A ∈ N.L (ι × J) := by
  revert A
  refine Fintype.induction_empty_option
    (P := fun J _ => ∀ {A : J → N.toint_102.Sub ι}, (∀ j, A j ∈ N.L ι) → int_102.Sub.wei_100 A ∈ N.L (ι × J)) ?_ ?_ ?_ J
  · intro α β _ e ih A h
    let _ : Fintype α := Fintype.ofEquiv β e.symm
    convert matrix_reindex_mem ((Equiv.refl ι).prodCongr e) (ih fun a => h (e a)) using 1
    refine int_102.Sub.ext fun x => ?_
    rw [int_102.Sub.mem_selection_preimage_iff, int_102.Sub.mem_weighted_product_iff, int_102.Sub.mem_weighted_product_iff]
    exact e.surjective.forall
  · intro A _
    rw [int_102.Sub.sub_eq_of_is_empty (int_102.Sub.wei_100 A) (N.o.pow _)]
    exact N.mem_valuation_subring_of_is_integral_2 _
  · intro α _ ih A h
    convert matrix_reindex_mem (sum_prod_equiv_prod_option ι α) (N.sum_index_mem _ (ih fun a => h (some a)) _ (h none)) using 1
    refine int_102.Sub.ext fun x => ?_
    rw [int_102.Sub.mem_selection_preimage_iff, int_102.Sub.mem_sum_index_submodule_iff, int_102.Sub.mem_weighted_product_iff, int_102.Sub.mem_weighted_product_iff, Option.forall, and_comm]
    rfl
private theorem reindex_power_equiv (e : κ ≃ ι) (U : N.toint_102.Sub Unit) : (U.pow κ).exi_108 (complexity_select_option R e) = U.pow ι := by
  classical
  exact int_102.Sub.matrix_preimage_pow_of_left_inverse (inverse_selection_mul_selection e) U
private theorem shift_pow (A : N.L Unit) : ∃ h : A.1.pow ι ∈ N.L ι,
    ∀ s, (N.shift s ι ⟨A.1.pow ι, h⟩).1 = (N.shift s Unit A).1.pow ι := by
  have equiv : ∀ {α β : Type} [Fintype α] [Fintype β] (_ : α ≃ β),
      (∃ h : A.1.pow α ∈ N.L α, ∀ s, (N.shift s α ⟨A.1.pow α, h⟩).1 = (N.shift s Unit A).1.pow α) →
      ∃ h : A.1.pow β ∈ N.L β, ∀ s, (N.shift s β ⟨A.1.pow β, h⟩).1 = (N.shift s Unit A).1.pow β := by
    rintro α β _ _ e ⟨h, hs⟩
    refine ⟨reindex_power_equiv e A.1 ▸ matrix_reindex_mem e h, fun s => ?_⟩
    have := shift_reindex s e ⟨_, h⟩
    simpa only [hs, reindex_power_equiv] using this
  refine Fintype.induction_empty_option (P := fun ι _ => ∃ h : A.1.pow ι ∈ N.L ι,
    ∀ s, (N.shift s ι ⟨A.1.pow ι, h⟩).1 = (N.shift s Unit A).1.pow ι) ?_ ?_ ?_ ι
  · intro α β _ e ih
    let _ : Fintype α := Fintype.ofEquiv β e.symm
    exact equiv e ih
  · refine ⟨?_, fun s => int_102.Sub.sub_eq_of_is_empty _ _⟩
    rw [int_102.Sub.sub_eq_of_is_empty (A.1.pow _) (N.o.pow _)]
    exact N.mem_valuation_subring_of_is_integral_2 _
  · rintro α _ ⟨h, hs⟩
    refine equiv (Equiv.optionEquivSumPUnit.{0} α).symm ?_
    have e : ∀ U : N.toint_102.Sub Unit, U.pow (α ⊕ Unit) = (U.pow α).sum_index_submodule U := fun U => by
      rw [int_102.Sub.pow_sum_index, int_102.Sub.pow_unit_1]
    refine ⟨e A.1 ▸ N.sum_index_mem _ h _ A.2, fun s => ?_⟩
    have := N.scalar_family_compatibility s ⟨_, h⟩ A
    simpa only [hs, e] using this
theorem pow_mem_witt_evaluation_submodule {A : N.toint_102.Sub Unit} (h : A ∈ N.L Unit) : A.pow ι ∈ N.L ι := (shift_pow ⟨A, h⟩).1
end Laws
end CommensurableSublatticeFamily

end Ari_102
