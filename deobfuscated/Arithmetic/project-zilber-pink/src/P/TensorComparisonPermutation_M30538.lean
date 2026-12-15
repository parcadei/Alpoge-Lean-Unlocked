module

public import P.TensorGrowthSum_M00329
public import P.AbsCoeffLeNormSum_M55625
import P.FourPointInequality_M62579

@[expose] public section

open Finset

namespace Ari_102.transcendental_curve_parameter_spec.FiniteFamilies_5

variable {V P Y : Type} [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P] [Fintype Y]
  [DecidableEq Y]

def map_of_equiv_add_smul (π : Equiv.Perm V) (Y : Type) [DecidableEq Y] (x : V → Y × Y) : ℚ :=
  if ∀ v, (x v).2 = (x (π v)).1 then 1 else 0

theorem tensor_comparison_permutation (π : Equiv.Perm V) :
    tensor_comparison (map_of_equiv_add_smul π Y) (eval_section_eq_edge_sum (fun v b => cond b (π v) v) fun _ => Y) := by
  refine tensor_comparison.fg_adjoin_and_is_transcendence_basis (fun v x => if π v = v → x.2 = x.1 then 1 else 0)
    (fun v x e => if e = v then x.2 else x.1) fun x => ?_
  simp only [map_of_equiv_add_smul, eval_section_eq_edge_sum, cond_false, cond_true, if_pos, Int.cast_ite, Int.cast_one,
    Int.cast_zero, Fintype.prod_boole, ite_zero_mul_ite_zero, mul_one]
  congr 1
  grind

omit [DecidableEq V] [Fintype Y] in
theorem label_transform_equiv (π : Equiv.Perm V) {W : Type} [DecidableEq W] {n : ℕ} (e : W ≃ (Fin n → Y))
    (x : V → W × W) :
    exists_uniform_valuation_bound_of_is_algebraic n (map_of_equiv_add_smul π Y) (fun v i => (e (x v).1 i, e (x v).2 i)) = map_of_equiv_add_smul π W x := by
  simp only [exists_uniform_valuation_bound_of_is_algebraic, map_of_equiv_add_smul, Fintype.prod_boole]
  congr 1
  exact propext ⟨fun h v => e.injective (funext fun i => h i v), fun h i v => by rw [h v]⟩

omit [DecidableEq V] in
theorem card_crossing_le_twice_min (π : Equiv.Perm V) (S : V → Prop) [DecidablePred S] :
    #{v | ¬ (S v ↔ S (π v))} ≤ 2 * min #{v | S v} #{v | ¬ S v} := by
  classical
  have key (T : V → Prop) [DecidablePred T] : #{v | ¬ (T v ↔ T (π v))} ≤ 2 * #{v | T v} := by
    have hc : #{v | T (π v)} = #{v | T v} := card_equiv π (by simp)
    refine (card_le_card fun v wed_100 => ?_).trans ((card_union_le {v | T v} {v | T (π v)}).trans ?_)
    · simp at wed_100 ⊢; tauto
    · omega
  have h1 := key S
  have h2 := key fun v => ¬ S v
  simp only [not_iff_not] at h2
  omega

theorem expansion_permutation_bound {O : GrowthScale} (h : ¬ growth_scale_condition O) [Nonempty V] (en : P → Bool → V) {β : ℕ}
    (parabolic_lie_automorphism_exp_of_nilpotent_ad : ∀ (S : V → Prop) [DecidablePred S],
      β * min #{u | S u} #{u | ¬ S u} ≤ 2 * #{p | ¬ (S (en p false) ↔ S (en p true))})
    (π : Equiv.Perm V) :
    tensor_growth_comparison O (map_of_equiv_add_smul π (Fin (2 ^ β))) (family_weight en (Fin (2 ^ 4))) := by
  refine tensor_growth_comparison.eventually_exists_subexp_index_1 edge_tensor_integral edge_tensor_ne_zero fun F hF => ?_
  have hc := comparison_of_cut_bounds h (fun v b => cond b (π v) v) en (fun _ => (β : ℝ)) (fun _ => 4)
    (fun S _ => ?_) F hF
  · have h1 := F.exists_residue_specialization (tensor_comparison_permutation (Y := Fin (2 ^ β)) π).exists_residue_specialization id
    have h2 := F.exists_residue_specialization (edge_tensor_comparison (en := en) (Y := Fin (2 ^ 4))).exists_residue_specialization id
    rw [F.eval_section_eq_edge_sum] at h1 h2
    simp only [← sum_mul, ← mul_sum, id, cond_false, cond_true, Fintype.card_fin, Nat.cast_pow,
      Nat.cast_ofNat, Real.log_pow] at h1 h2 hc
    nlinarith [Real.log_nonneg one_le_two]
  · simp only [sum_const, nsmul_eq_mul, cond_false, cond_true]
    norm_cast
    nlinarith [card_crossing_le_twice_min π S, parabolic_lie_automorphism_exp_of_nilpotent_ad S]

end Ari_102.transcendental_curve_parameter_spec.FiniteFamilies_5
