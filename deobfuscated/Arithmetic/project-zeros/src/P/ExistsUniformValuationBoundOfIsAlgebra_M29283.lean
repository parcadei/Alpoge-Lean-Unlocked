module
public import P.RelToRealEqSub_M97063
public import P.SquareCornerBounds_M24769

@[expose] public section

open Filter Topology Matrix
open scoped ENNReal BigOperators
noncomputable section
namespace Ari_102

namespace int_102.Sub
variable {R : Type} [CommRing R] {M : int_102.{0} R} {ι κ : Type} [Fintype ι] [Fintype κ]

open Classical in
def smul (q : R) (S : M.Sub ι) : M.Sub ι := S.map (q • 1)

theorem smul_eq_cast_mul_vec [DecidableEq ι] (q : R) (S : M.Sub ι) : S.smul q = S.map (q • (1 : Matrix ι ι R)) :=
  ext_apply_of_mem fun y => by simp [smul, Sub.map, matrix_action_smul]
theorem smul_mem_series_bound {q : R} {S : M.Sub ι} {y} : y ∈ (S.smul q).1 ↔ ∃ x ∈ S.1, q • x = y := by
  simp [smul, Sub.map, matrix_action_smul]
theorem smul_mono_of_nonnegative (q : R) (S : M.Sub ι) : S.smul q ≤ S := fun y hy => by
  obtain ⟨x, hx, rfl⟩ := smul_mem_series_bound.1 hy; exact S.1.smul_mem q hx
theorem smul_sup_1 (q : R) (S S' : M.Sub ι) : (S ⊔ S').smul q = S.smul q ⊔ S'.smul q :=
  Subtype.ext (Submodule.map_sup S.1 S'.1 _)
theorem submodule_smul_one (S : M.Sub ι) : S.smul 1 = S := ext_apply_of_mem fun y => by simp [smul_mem_series_bound]
theorem smul_mul_1 (p q : R) (S : M.Sub ι) : S.smul (p * q) = (S.smul q).smul p :=
  ext_apply_of_mem fun y => by simp [smul_mem_series_bound, mul_smul]
theorem map_smul_comm (q : R) (t : Matrix κ ι R) (S : M.Sub ι) : (S.map t).smul q = (S.smul q).map t :=
  ext_apply_of_mem fun y => by simp [smul_mem_series_bound]
theorem sum_index_submodule_smul (q : R) (S : M.Sub ι) (B : M.Sub κ) : (S.sum_index_submodule B).smul q = (S.smul q).sum_index_submodule (B.smul q) := by
  refine ext_apply_of_mem fun y => ⟨fun hy => ?_, fun ⟨h₁, h₂⟩ => ?_⟩
  · obtain ⟨x, ⟨h₁, h₂⟩, rfl⟩ := smul_mem_series_bound.1 hy
    exact ⟨smul_mem_series_bound.2 ⟨_, h₁, rfl⟩, smul_mem_series_bound.2 ⟨_, h₂, rfl⟩⟩
  · obtain ⟨a, ha, complex_linear_part_basis⟩ := smul_mem_series_bound.1 h₁
    obtain ⟨b, hb, antilinear_part_eq⟩ := smul_mem_series_bound.1 h₂
    exact smul_mem_series_bound.2 ⟨Sum.elim a b, ⟨ha, hb⟩, funext (Sum.rec (congrFun complex_linear_part_basis) (congrFun antilinear_part_eq))⟩
theorem submodule_pow_smul (q : R) (U : M.Sub Unit) : (U.pow ι).smul q = (U.smul q).pow ι := by
  refine ext_apply_of_mem fun y => ⟨fun hy => ?_, fun hy => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := smul_mem_series_bound.1 hy
    exact aeval_mem_submodule_pow.2 fun i => smul_mem_series_bound.2 ⟨_, aeval_mem_submodule_pow.1 hx i, rfl⟩
  · choose a ha e using fun i => smul_mem_series_bound.1 (aeval_mem_submodule_pow.1 hy i)
    exact smul_mem_series_bound.2 ⟨fun i => a i (), aeval_mem_submodule_pow.2 ha, funext fun i => congrFun (e i) ()⟩
theorem inf_matrix_preimage_smul [DecidableEq κ] {q : R} (t : Matrix κ ι R) {S : M.Sub ι} {B : M.Sub κ}
    (h : (S.map t ⊔ B) ⊓ exi_108 (q • (1 : Matrix κ κ R)) ⊥ = ⊥) :
    (S ⊓ B.exi_108 t).smul q = S.smul q ⊓ (B.smul q).exi_108 t := by
  refine ext_apply_of_mem fun y => ⟨fun hy => ?_, fun ⟨hy, hy'⟩ => ?_⟩
  · obtain ⟨x, ⟨hx, hx'⟩, rfl⟩ := smul_mem_series_bound.1 hy
    exact ⟨smul_mem_series_bound.2 ⟨x, hx, rfl⟩, smul_mem_series_bound.2 ⟨_, hx', (map_smul _ q x).symm⟩⟩
  obtain ⟨x, hx, rfl⟩ := smul_mem_series_bound.1 hy
  obtain ⟨b, hb, antilinear_part_eq⟩ := smul_mem_series_bound.1 hy'
  have hz : arithmeticAction_1 M.W t x - b ∈ (⊥ : M.Sub κ).1 :=
    h ▸ ⟨sub_mem (Submodule.mem_sup_left ⟨x, hx, rfl⟩) (Submodule.mem_sup_right hb), by simp [matrix_action_smul, smul_sub, antilinear_part_eq]⟩
  exact smul_mem_series_bound.2 ⟨x, ⟨hx, show arithmeticAction_1 M.W t x ∈ B.1 from sub_eq_zero.1 (mem_bot_of_empty_variables.1 hz) ▸ hb⟩, rfl⟩
theorem le_sup_smul_of_coprime {p q : R} (h : IsCoprime p q) (S : M.Sub ι) : S ≤ S.smul p ⊔ S.smul q := by
  obtain ⟨a, b, e⟩ := h
  refine fun x hx => mem_adjoin_inv_iff_mul_pow_mem.2 ⟨_, smul_mem_series_bound.2 ⟨a • x, S.1.smul_mem a hx, rfl⟩, _,
    smul_mem_series_bound.2 ⟨b • x, S.1.smul_mem b hx, rfl⟩, ?_⟩
  rw [smul_smul, smul_smul, ← add_smul, mul_comm p, mul_comm q, e, one_smul]
end int_102.Sub

namespace Closed_1
open int_102.Sub
variable {T : Closed_1} {ι κ : Type} [Fintype ι] [Fintype κ] {S S' : T.Sub ι} {q : ℤ} {t : ℝ}

theorem integer_smul_mem (q : ℤ) (hS : S ∈ T.C ι) : S.smul q ∈ T.C ι := T.matrix_mem_1 _ _ hS
theorem span_power_bound_scales (t : ℝ) (q : ℤ) (hS : S ∈ T.C ι) : T.exists_uniform_valuation_bound_of_is_algebraic t (S.smul q) = (T.exists_uniform_valuation_bound_of_is_algebraic t S).smul q := map_end_pow_apply t _ hS
private theorem rel_smul_le (q : ℤ) (X Y : T.Sub ι) : T.rel (X.smul q) (Y.smul q) ≤ T.rel X Y := by
  classical
  rw [smul_eq_cast_mul_vec, smul_eq_cast_mul_vec, T.toRelativeSubmoduleMeasure.relation_map_eq_join_kernel]; exact T.toRelativeSubmoduleMeasure.rel_antitone_right_1 _ le_sup_left

variable (T q t) in
structure MatrixNormScaling (S : T.Sub ι) : Prop where
  mem : S ∈ T.C ι
  eq : S.smul q = T.exists_uniform_valuation_bound_of_is_algebraic t S

namespace MatrixNormScaling
theorem exists_uniform_valuation_bound_of_is_algebraic (h : T.MatrixNormScaling q t S) (s : ℝ) : T.MatrixNormScaling q t (T.exists_uniform_valuation_bound_of_is_algebraic s S) :=
  ⟨T.iterate_mem_ratio_closure s S h.mem, by rw [← span_power_bound_scales s q h.mem, h.eq, ← matrix_pow_prod_add_single _ _ h.mem, ← matrix_pow_prod_add_single _ _ h.mem, add_comm]⟩
theorem ana_100 (h : T.MatrixNormScaling q t S) (h' : T.MatrixNormScaling q t S') : T.MatrixNormScaling q t (S ⊔ S') :=
  ⟨(T.C ι).supClosed h.mem h'.mem, by rw [smul_sup_1, h.eq, h'.eq, transform_sup t h.mem h'.mem]⟩
theorem map (h : T.MatrixNormScaling q t S) (g : Matrix κ ι ℤ) : T.MatrixNormScaling q t (S.map g) :=
  ⟨T.matrix_mem_1 g S h.mem, by rw [map_smul_comm, h.eq, map_end_pow_apply t g h.mem]⟩
theorem sum_index_submodule (h : T.MatrixNormScaling q t S) {B : T.Sub κ} (h' : T.MatrixNormScaling q t B) : T.MatrixNormScaling q t (S.sum_index_submodule B) :=
  ⟨T.matrix_mem_closed S h.mem B h'.mem, by rw [sum_index_submodule_smul, h.eq, h'.eq, scale_sum_index t h.mem h'.mem]⟩
theorem pow {U : T.Sub Unit} (h : T.MatrixNormScaling q t U) (ι : Type) [Fintype ι] : T.MatrixNormScaling q t (U.pow ι) :=
  ⟨Closed_1.pow_mem_witt_evaluation_submodule h.mem, by rw [int_102.Sub.submodule_pow_smul, h.eq, transform_pow t h.mem]⟩

variable (ho : T.MatrixNormScaling q t T.o)
include ho
theorem inf_scalar_kernel_eq_bot [DecidableEq ι] (h : T.MatrixNormScaling q t S) : S ⊓ exi_108 (q • (1 : Matrix ι ι ℤ)) ⊥ = ⊥ := by
  refine le_bot_iff.1 (le_of_forall_le_sup (T.subspace_correspondence_inf_matrix _ S h.mem ⊥ (T.bot_mem' ι)) (T.bot_mem' ι) fun φ => ?_)
  have hP := (ho.pow ι).exists_uniform_valuation_bound_of_is_algebraic φ
  have hA := h.ana_100 hP
  have e := T.toRelativeSubmoduleMeasure.rel_eq_map_add_kernel (q • (1 : Matrix ι ι ℤ)) (le_sup_right : T.exists_uniform_valuation_bound_of_is_algebraic φ (T.o.pow ι) ≤ S ⊔ _)
  rw [← smul_eq_cast_mul_vec, ← smul_eq_cast_mul_vec, hA.eq, hP.eq, rel_transform_eq t hA.mem hP.mem] at e
  have fin := relation_ne_top_1 (transform_mem_of_mem_1 φ h.mem) (transform_mem_of_mem φ (T.mem_valuation_subring_of_is_integral_2 ι))
  have z := (ENNReal.add_right_inj fin).1 (e.symm.trans (add_zero _).symm)
  exact (inf_le_inf_right _ le_sup_left).trans ((T.strict z).trans le_sup_right)
theorem subspace_correspondence_inf_matrix (h : T.MatrixNormScaling q t S) (g : Matrix κ ι ℤ) {B : T.Sub κ} (h' : T.MatrixNormScaling q t B) :
    T.MatrixNormScaling q t (S ⊓ B.exi_108 g) := by
  classical
  refine ⟨T.subspace_correspondence_inf_matrix g S h.mem B h'.mem, ?_⟩
  rw [inf_matrix_preimage_smul g (inf_scalar_kernel_eq_bot ho ((h.map g).ana_100 h')), h.eq, h'.eq, scale_inf_comap t g h.mem h'.mem]
theorem eval {A : Type} {U : A → T.Sub Unit} (hU : ∀ a, T.MatrixNormScaling q t (U a)) (e : MatrixExpression ℤ A ι) :
    T.MatrixNormScaling q t (e.eval U) := by
  induction e with
  | gen a => exact hU a
  | sum_index_submodule e e' ih ih' => exact ih.sum_index_submodule ih'
  | map g _ e ih => exact ih.map g
  | presentation_condition_combine g e e' ih ih' => exact subspace_correspondence_inf_matrix ho ih g ih'
theorem matrix_norm_scaling_of_mem_l {A : Type} {U : A → T.Sub Unit} (gen : T.toCommensurableSublatticeFamily.GeneralPosition_1 U) (hU : ∀ a, T.MatrixNormScaling q t (U a))
    (hS : S ∈ T.L ι) : T.MatrixNormScaling q t S := by
  have hC := T.matrix_card_le ι hS
  refine ⟨hC, le_antisymm (T.toCompleteStrictRank.le_of_relative_measure_arbitrarily_small fun ε hε => ?_)
    (T.toCompleteStrictRank.le_of_relative_measure_arbitrarily_small fun ε hε => ?_)⟩ <;> obtain ⟨e, he⟩ := gen.2 ι S hS ε hε
  · have hE := eval ho hU e
    refine (T.rel_triangle_1 _ ((e.eval U).smul q) _).trans ((add_le_add (rel_smul_le q S _) ?_).trans he.le)
    rw [hE.eq, rel_transform_eq t hE.mem hC]
  · have hE := eval ho hU e
    refine (T.rel_triangle_1 _ ((e.eval U).smul q) _).trans ((add_le_add ?_ (rel_smul_le q _ S)).trans he.le)
    rw [hE.eq, rel_transform_eq t hC hE.mem]
theorem matrix_norm_scaling_of_mem_c {A : Type} {U : A → T.Sub Unit} (gen : T.toCommensurableSublatticeFamily.GeneralPosition_1 U) (hU : ∀ a, T.MatrixNormScaling q t (U a))
    (hS : S ∈ T.C ι) : T.MatrixNormScaling q t S := by
  have hW : ∀ ψ : ℝ, T.exists_group_factorization ψ (S.smul q) = T.exists_group_factorization ψ (T.exists_uniform_valuation_bound_of_is_algebraic t S) := fun ψ => by
    have hP := (ho.pow ι).exists_uniform_valuation_bound_of_is_algebraic (ψ - t)
    have hw := (matrix_norm_scaling_of_mem_l ho gen hU (transform_mem_of_mem_1 (ψ - t) hS)).eq
    unfold exists_group_factorization at hw ⊢
    rwa [smul_sup_1, hP.eq, transform_sup t hS hP.mem, ← matrix_pow_prod_add_single _ _ origin_mem_unit_cone_1, add_sub_cancel] at hw
  exact ⟨hS, le_antisymm (le_of_forall_le_sup (integer_smul_mem q hS) (T.iterate_mem_ratio_closure t S hS) fun φ => hW φ ▸ le_factorized_value _ _)
    (le_of_forall_le_sup (T.iterate_mem_ratio_closure t S hS) (integer_smul_mem q hS) fun φ => hW φ ▸ le_factorized_value _ _)⟩
end MatrixNormScaling

theorem tendsto_relative_measure_zero (hS : S ∈ T.C ι) (φ : ℝ) :
    Tendsto (fun k : ℕ => T.rel (T.exists_uniform_valuation_bound_of_is_algebraic k S) (T.exists_uniform_valuation_bound_of_is_algebraic φ (T.o.pow ι))) atTop (𝓝 0) := by
  have tendsto_coeff_sum_smul := T.tails _ (transform_mem_of_mem_1 0 hS)
  have tl' : Tendsto (fun ψ : ℝ => T.rel (T.exists_group_factorization 0 S) (T.exists_uniform_valuation_bound_of_is_algebraic (-ψ) (T.o.pow ι))) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds tendsto_coeff_sum_smul (fun _ => zero_le) fun _ => le_self_add
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tl'.comp (tendsto_atTop_add_const_right _ (-φ) tendsto_natCast_atTop_atTop)) (fun _ => zero_le) fun k => ?_
  have e : T.exists_uniform_valuation_bound_of_is_algebraic φ (T.o.pow ι) = T.exists_uniform_valuation_bound_of_is_algebraic k (T.exists_uniform_valuation_bound_of_is_algebraic (-((k : ℝ) + -φ)) (T.o.pow ι)) := by
    rw [← matrix_pow_prod_add_single _ _ origin_mem_unit_cone_1]; congr 1; ring
  show _ ≤ T.rel (T.exists_group_factorization 0 S) (T.exists_uniform_valuation_bound_of_is_algebraic (-((k : ℝ) + -φ)) (T.o.pow ι))
  rw [e, rel_transform_eq _ hS (T.iterate_mem_ratio_closure _ _ origin_mem_unit_cone_1)]
  exact T.toRelativeSubmoduleMeasure.rel_monotone_left (le_factorized_value 0 S) _

section Prime
variable {ℓ : ℕ} (h : ∀ {ι : Type} [Fintype ι], ∀ S ∈ T.C ι, S.smul (ℓ : ℤ) = T.exists_uniform_valuation_bound_of_is_algebraic 1 S)
include h
theorem smul_prime_pow_eq_filtration (hS : S ∈ T.C ι) (k : ℕ) : S.smul ((ℓ : ℤ) ^ k) = T.exists_uniform_valuation_bound_of_is_algebraic k S := by
  induction k with
  | zero => simp [int_102.Sub.submodule_smul_one, zero_stage_eq_self hS]
  | succ k ih =>
    rw [pow_succ', int_102.Sub.smul_mul_1, ih, h _ (T.iterate_mem_ratio_closure _ _ hS), ← matrix_pow_prod_add_single _ _ hS]
    congr 1; push_cast; ring
theorem smul_eq_self_of_coprime (hq : IsCoprime q ℓ) (hS : S ∈ T.C ι) : S.smul q = S := by
  refine le_antisymm (smul_mono_of_nonnegative q S) (le_of_forall_le_sup hS (integer_smul_mem q hS) fun φ => T.strict ?_)
  refine le_antisymm (ge_of_tendsto' (tendsto_relative_measure_zero hS φ) fun k => ?_) zero_le
  calc T.rel S (T.exists_group_factorization φ (S.smul q)) ≤ T.rel (S.smul q ⊔ T.exists_uniform_valuation_bound_of_is_algebraic k S) (S.smul q ⊔ T.exists_uniform_valuation_bound_of_is_algebraic φ (T.o.pow ι)) :=
        T.toRelativeSubmoduleMeasure.rel_monotone_left (by rw [← smul_prime_pow_eq_filtration h hS k]; exact le_sup_smul_of_coprime hq.pow_right S) _
    _ ≤ T.rel (S.smul q) (S.smul q) + T.rel (T.exists_uniform_valuation_bound_of_is_algebraic k S) (T.exists_uniform_valuation_bound_of_is_algebraic φ (T.o.pow ι)) := T.toRelativeSubmoduleMeasure.rel_sup_le_add _ _ _ _
    _ = _ := by rw [T.toRelativeSubmoduleMeasure.rel_self, zero_add]
theorem matrix_measure_of_prime (hℓ : ℓ.Prime) : T.matrix_measure_condition ℓ := by
  intro ι _ _ S hS q hq
  have hp := Nat.prime_iff_prime_int.mp hℓ
  obtain ⟨r, hr, hnd⟩ := (FiniteMultiplicity.of_prime_left hp hq).exists_eq_pow_mul_and_not_dvd
  rw [← smul_eq_cast_mul_vec, padicValInt.of_ne_one_ne_zero, ← smul_prime_pow_eq_filtration h hS]
  nth_rw 1 [hr]
  rw [int_102.Sub.smul_mul_1, smul_eq_self_of_coprime h (hp.coprime_iff_not_dvd.2 hnd).symm hS]
end Prime
end Closed_1

end Ari_102
