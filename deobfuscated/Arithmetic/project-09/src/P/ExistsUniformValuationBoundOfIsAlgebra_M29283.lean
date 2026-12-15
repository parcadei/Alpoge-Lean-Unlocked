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

theorem smul_eq_cast_mul_vec [DecidableEq ι] (q : R) (S : M.Sub ι) : S.smul q = S.map (q • (1 : Matrix ι ι R)) := by
  unfold smul
  congr!
theorem smul_mem_series_bound {q : R} {S : M.Sub ι} {y} : y ∈ (S.smul q).1 ↔ ∃ x ∈ S.1, q • x = y := by
  simp only [smul, variable_pow_eq_sum_iff_map, matrix_action_smul, one_matrix_action]
theorem smul_mono_of_nonnegative (q : R) (S : M.Sub ι) : S.smul q ≤ S := fun _ hy =>
  let ⟨_, hx, e⟩ := smul_mem_series_bound.1 hy
  e ▸ S.1.smul_mem q hx
theorem smul_sup_1 (q : R) (S S' : M.Sub ι) : (S ⊔ S').smul q = S.smul q ⊔ S'.smul q := subspace_correspondence_map_sup _ S S'
theorem submodule_smul_one (S : M.Sub ι) : S.smul 1 = S := by classical rw [smul_eq_cast_mul_vec, one_smul, map_one_1]
theorem smul_mul_1 (p q : R) (S : M.Sub ι) : S.smul (p * q) = (S.smul q).smul p := by
  classical simp only [smul_eq_cast_mul_vec, ring_map_comp_compatible, Matrix.smul_mul, Matrix.one_mul, smul_smul]
theorem map_smul_comm (q : R) (t : Matrix κ ι R) (S : M.Sub ι) : (S.map t).smul q = (S.smul q).map t := by
  classical simp only [smul_eq_cast_mul_vec, ring_map_comp_compatible, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
theorem sum_index_submodule_smul (q : R) (S : M.Sub ι) (B : M.Sub κ) : (S.sum_index_submodule B).smul q = (S.smul q).sum_index_submodule (B.smul q) := by
  classical
  rw [smul_eq_cast_mul_vec, smul_eq_cast_mul_vec, smul_eq_cast_mul_vec, ← map_sum_index_block_diagonal, ← fromBlocks_one, fromBlocks_smul, smul_zero, smul_zero]
theorem submodule_pow_smul (q : R) (U : M.Sub Unit) : (U.pow ι).smul q = (U.smul q).pow ι := by
  refine ext_apply_of_mem fun y => ?_
  simp only [smul_mem_series_bound, aeval_mem_submodule_pow]
  refine ⟨fun ⟨x, hx, e⟩ i => ⟨_, hx i, e ▸ rfl⟩, fun h => ?_⟩
  choose x hx e using h
  exact ⟨fun i => x i (), hx, funext fun i => congrFun (e i) ()⟩
theorem inf_matrix_preimage_smul [DecidableEq κ] {q : R} (t : Matrix κ ι R) {S : M.Sub ι} {B : M.Sub κ}
    (h : (S.map t ⊔ B) ⊓ exi_108 (q • (1 : Matrix κ κ R)) ⊥ = ⊥) :
    (S ⊓ B.exi_108 t).smul q = S.smul q ⊓ (B.smul q).exi_108 t := by
  refine ext_apply_of_mem fun y => ?_
  simp only [smul_mem_series_bound, mem_inf_iff_1, mem_matrix_preimage_iff]
  constructor
  · rintro ⟨x, ⟨hx, hx'⟩, rfl⟩
    exact ⟨⟨x, hx, rfl⟩, _, hx', (map_smul _ _ _).symm⟩
  · rintro ⟨⟨x, hx, rfl⟩, b, hb, e⟩
    have : arithmeticAction_1 M.W t x - b ∈ (⊥ : M.Sub κ).1 := h ▸ mem_inf_iff_1.2
      ⟨Submodule.sub_mem_sup ⟨x, hx, rfl⟩ hb, mem_matrix_preimage_iff.2 (mem_bot_of_empty_variables.2 (by
        rw [matrix_action_smul, one_matrix_action, smul_sub, e, map_smul, sub_self]))⟩
    exact ⟨x, ⟨hx, sub_eq_zero.1 (mem_bot_of_empty_variables.1 this) ▸ hb⟩, rfl⟩
theorem le_sup_smul_of_coprime {p q : R} (h : IsCoprime p q) (S : M.Sub ι) : S ≤ S.smul p ⊔ S.smul q := by
  obtain ⟨a, b, e⟩ := h
  refine fun x hx => mem_adjoin_inv_iff_mul_pow_mem.2
    ⟨_, smul_mem_series_bound.2 ⟨_, S.1.smul_mem a hx, rfl⟩, _, smul_mem_series_bound.2 ⟨_, S.1.smul_mem b hx, rfl⟩, ?_⟩
  rw [smul_smul, smul_smul, ← add_smul, mul_comm p, mul_comm q, e, one_smul]
end int_102.Sub

namespace Closed_1
open int_102.Sub
variable {T : Closed_1} {ι κ : Type} [Fintype ι] [Fintype κ] {S S' : T.Sub ι} {q : ℤ} {t : ℝ}

theorem integer_smul_mem (q : ℤ) (hS : S ∈ T.C ι) : S.smul q ∈ T.C ι := T.matrix_mem_1 _ S hS
theorem span_power_bound_scales (t : ℝ) (q : ℤ) (hS : S ∈ T.C ι) : T.exists_uniform_valuation_bound_of_is_algebraic t (S.smul q) = (T.exists_uniform_valuation_bound_of_is_algebraic t S).smul q := map_end_pow_apply t _ hS

variable (T q t) in
structure MatrixNormScaling (S : T.Sub ι) : Prop where
  mem : S ∈ T.C ι
  eq : S.smul q = T.exists_uniform_valuation_bound_of_is_algebraic t S

namespace MatrixNormScaling
theorem exists_uniform_valuation_bound_of_is_algebraic (h : T.MatrixNormScaling q t S) (s : ℝ) : T.MatrixNormScaling q t (T.exists_uniform_valuation_bound_of_is_algebraic s S) :=
  ⟨T.iterate_mem_ratio_closure s S h.mem, by rw [← span_power_bound_scales s q h.mem, h.eq, ← matrix_pow_prod_add_single _ _ h.mem, ← matrix_pow_prod_add_single _ _ h.mem, add_comm]⟩
theorem ana_100 (h : T.MatrixNormScaling q t S) (h' : T.MatrixNormScaling q t S') : T.MatrixNormScaling q t (S ⊔ S') :=
  ⟨(T.C ι).sup_mem h.mem h'.mem, by rw [smul_sup_1, h.eq, h'.eq, transform_sup t h.mem h'.mem]⟩
theorem map (h : T.MatrixNormScaling q t S) (g : Matrix κ ι ℤ) : T.MatrixNormScaling q t (S.map g) :=
  ⟨T.matrix_mem_1 g S h.mem, by rw [map_smul_comm, h.eq, map_end_pow_apply t g h.mem]⟩
theorem sum_index_submodule (h : T.MatrixNormScaling q t S) {B : T.Sub κ} (h' : T.MatrixNormScaling q t B) : T.MatrixNormScaling q t (S.sum_index_submodule B) :=
  ⟨T.matrix_mem_closed S h.mem B h'.mem, by rw [sum_index_submodule_smul, h.eq, h'.eq, scale_sum_index t h.mem h'.mem]⟩
theorem pow {U : T.Sub Unit} (h : T.MatrixNormScaling q t U) (ι : Type) [Fintype ι] : T.MatrixNormScaling q t (U.pow ι) :=
  ⟨pow_mem_witt_evaluation_submodule h.mem, by rw [int_102.Sub.submodule_pow_smul, h.eq, transform_pow t h.mem]⟩

variable (ho : T.MatrixNormScaling q t T.o)
include ho
theorem inf_scalar_kernel_eq_bot [DecidableEq ι] (h : T.MatrixNormScaling q t S) : S ⊓ exi_108 (q • (1 : Matrix ι ι ℤ)) ⊥ = ⊥ := by
  refine le_bot_iff.1 (le_of_forall_le_sup (T.subspace_correspondence_inf_matrix _ S h.mem ⊥ (T.bot_mem' ι)) (T.bot_mem' ι) fun φ => ?_)
  have hB := (ho.pow ι).exists_uniform_valuation_bound_of_is_algebraic φ
  have hS := h.ana_100 hB
  have e := T.rel_eq_map_add_kernel (q • (1 : Matrix ι ι ℤ)) (le_sup_right : T.exists_uniform_valuation_bound_of_is_algebraic φ (T.o.pow ι) ≤ S ⊔ _)
  rw [← smul_eq_cast_mul_vec, ← smul_eq_cast_mul_vec, hB.eq, hS.eq, rel_transform_eq t hS.mem hB.mem] at e
  have fin := relation_ne_top_1 (transform_mem_of_mem_1 φ h.mem) (transform_mem_of_mem φ (T.mem_valuation_subring_of_is_integral_2 ι))
  have e₀ := (ENNReal.add_right_inj fin).1 ((add_zero _).trans e)
  exact (inf_le_inf_right _ le_sup_left).trans ((T.strict e₀.symm).trans le_sup_right)
theorem subspace_correspondence_inf_matrix (h : T.MatrixNormScaling q t S) (g : Matrix κ ι ℤ) {B : T.Sub κ} (h' : T.MatrixNormScaling q t B) :
    T.MatrixNormScaling q t (S ⊓ B.exi_108 g) := by
  classical
  exact ⟨T.subspace_correspondence_inf_matrix g S h.mem B h'.mem, by
    rw [inf_matrix_preimage_smul g (ho.inf_scalar_kernel_eq_bot ((h.map g).ana_100 h')), h.eq, h'.eq, scale_inf_comap t g h.mem h'.mem]⟩
theorem eval {A : Type} {U : A → T.Sub Unit} (hU : ∀ a, T.MatrixNormScaling q t (U a)) (e : MatrixExpression ℤ A ι) :
    T.MatrixNormScaling q t (e.eval U) := by
  induction e with
  | gen a => exact hU a
  | sum_index_submodule _ _ ih ih' => exact ih.sum_index_submodule ih'
  | map g _ _ ih => exact ih.map g
  | presentation_condition_combine g _ _ ih ih' => exact ho.subspace_correspondence_inf_matrix ih g ih'
theorem matrix_norm_scaling_of_mem_l {A : Type} {U : A → T.Sub Unit} (gen : T.toCommensurableSublatticeFamily.GeneralPosition_1 U) (hU : ∀ a, T.MatrixNormScaling q t (U a))
    (hS : S ∈ T.L ι) : T.MatrixNormScaling q t S := by
  have hC := T.matrix_card_le ι hS
  refine ⟨hC, le_antisymm ?_ ?_⟩
  all_goals
    refine T.le_of_relative_measure_arbitrarily_small fun ε hε => ?_
    obtain ⟨e, he⟩ := gen.2 ι S hS ε hε
    have hE := ho.eval hU e
    refine (T.rel_triangle_1 _ ((e.eval U).smul q) _).trans (le_trans (add_le_add ?_ ?_) he.le)
  · exact T.rel_map_le _ _ _
  · rw [hE.eq, rel_transform_eq t hE.mem hC]
  · rw [hE.eq, rel_transform_eq t hC hE.mem]
  · exact T.rel_map_le _ _ _
theorem matrix_norm_scaling_of_mem_c {A : Type} {U : A → T.Sub Unit} (gen : T.toCommensurableSublatticeFamily.GeneralPosition_1 U) (hU : ∀ a, T.MatrixNormScaling q t (U a))
    (hS : S ∈ T.C ι) : T.MatrixNormScaling q t S := by
  have hw : ∀ φ, (T.exists_group_factorization φ S).smul q = T.exists_uniform_valuation_bound_of_is_algebraic t (T.exists_group_factorization φ S) := fun φ => (ho.matrix_norm_scaling_of_mem_l gen hU (transform_mem_of_mem_1 φ hS)).eq
  have hq := integer_smul_mem q hS
  have ht := T.iterate_mem_ratio_closure t S hS
  refine ⟨hS, le_antisymm (le_of_forall_le_sup hq ht fun φ => ?_) (le_of_forall_le_sup ht hq fun φ => ?_)⟩
  · rw [exists_group_factorization, T.shift_sup_initial t φ S hS, ← exists_group_factorization, ← hw]
    exact map_monomial_1 _ (le_factorized_value _ S)
  · refine ((transform_le_transform_iff t hS (group_factorization_mem φ hS)).2 (le_factorized_value φ S)).trans ?_
    rw [← hw, exists_group_factorization, smul_sup_1]
    exact sup_le_sup_left (smul_mono_of_nonnegative _ _) _
end MatrixNormScaling

theorem tendsto_relative_measure_zero (hS : S ∈ T.C ι) (φ : ℝ) :
    Tendsto (fun k : ℕ => T.rel (T.exists_uniform_valuation_bound_of_is_algebraic k S) (T.exists_uniform_valuation_bound_of_is_algebraic φ (T.o.pow ι))) atTop (𝓝 0) := by
  have h := (T.tails _ (transform_mem_of_mem_1 0 hS)).comp
    (tendsto_atTop_add_const_right _ (-φ) (tendsto_natCast_atTop_atTop (R := ℝ)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le) fun k => ?_
  refine le_trans ?_ le_self_add
  rw [show φ = k + -(k + -φ) by ring, matrix_pow_prod_add_single _ _ origin_mem_unit_cone_1, rel_transform_eq _ hS (T.iterate_mem_ratio_closure _ _ origin_mem_unit_cone_1)]
  simpa using T.rel_monotone_left (le_factorized_value 0 S) _

section Prime
variable {ℓ : ℕ} (h : ∀ {ι : Type} [Fintype ι], ∀ S ∈ T.C ι, S.smul (ℓ : ℤ) = T.exists_uniform_valuation_bound_of_is_algebraic 1 S)
include h
theorem smul_prime_pow_eq_filtration (hS : S ∈ T.C ι) (k : ℕ) : S.smul ((ℓ : ℤ) ^ k) = T.exists_uniform_valuation_bound_of_is_algebraic k S := by
  induction k with
  | zero => rw [pow_zero, int_102.Sub.submodule_smul_one, Nat.cast_zero, zero_stage_eq_self hS]
  | succ k ih => rw [pow_succ', int_102.Sub.smul_mul_1, ih, h _ (T.iterate_mem_ratio_closure _ S hS), ← matrix_pow_prod_add_single _ _ hS, Nat.cast_succ, add_comm]
theorem smul_eq_self_of_coprime (hq : IsCoprime q ℓ) (hS : S ∈ T.C ι) : S.smul q = S := by
  refine le_antisymm (smul_mono_of_nonnegative q S) (le_of_forall_le_sup hS (integer_smul_mem q hS) fun φ => T.strict (le_zero_iff.1 ?_))
  refine ge_of_tendsto' (tendsto_relative_measure_zero hS φ) fun k => ?_
  have e := le_sup_smul_of_coprime (hq.pow_right (n := k)) S
  rw [smul_prime_pow_eq_filtration h hS] at e
  refine (T.rel_monotone_left e _).trans ((T.rel_sup_le_add _ _ _ _).trans ?_)
  rw [T.rel_self, zero_add]
theorem matrix_measure_of_prime (hℓ : ℓ.Prime) : T.matrix_measure_condition ℓ := fun {ι} _ _ S hS q hq => by
  have := Fact.mk hℓ
  obtain ⟨q', e⟩ := padicValInt_dvd (p := ℓ) q
  have hq' : IsCoprime q' ℓ := ((Nat.prime_iff_prime_int.1 hℓ).coprime_iff_not_dvd.2 fun ⟨c, hc⟩ => by
    have : (ℓ : ℤ) ^ (padicValInt ℓ q + 1) ∣ q := ⟨c, by rw [pow_succ, mul_assoc, ← hc, ← e]⟩
    simpa [hq] using (padicValInt_dvd_iff _ q).1 this).symm
  rw [← smul_eq_cast_mul_vec, ← smul_prime_pow_eq_filtration h hS]
  nth_rw 1 [e]
  rw [int_102.Sub.smul_mul_1, smul_eq_self_of_coprime h hq' hS]
end Prime
end Closed_1

end Ari_102
