module

public import P.TensorGrowthSum_M00329
public import P.AbsCoeffLeNormSum_M55625
import P.FourPointInequality_M62579

@[expose] public section

open Finset

namespace Ari_102.transcendental_curve_parameter_spec.FiniteFamilies_5

variable {V P Y : Type} [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P] [Fintype Y] [DecidableEq Y]

def map_of_equiv_add_smul (π : Equiv.Perm V) (Y : Type) [DecidableEq Y] (x : V → Y × Y) : ℚ :=
  if ∀ v, (x v).2 = (x (π v)).1 then 1 else 0

theorem tensor_comparison_permutation (π : Equiv.Perm V) :
    tensor_comparison (map_of_equiv_add_smul π Y) (eval_section_eq_edge_sum (fun v b => cond b (π v) v) fun _ => Y) := by
  refine tensor_comparison.fg_adjoin_and_is_transcendence_basis (fun v x => if π v = v → x.2 = x.1 then 1 else 0) (fun v x e => if e = v then x.2 else x.1)
    fun x => ?_
  push_cast
  rw [Fintype.prod_boole, eval_section_eq_edge_sum, ite_zero_mul_ite_zero, mul_one, map_of_equiv_add_smul]
  refine if_congr ?_ rfl rfl
  rw [← forall_and]
  refine forall_congr' fun v => ?_
  by_cases wed_100 : π v = v
  · simp [wed_100]
  · simp [wed_100, Ne.symm wed_100]

omit [DecidableEq V] [Fintype Y] in
theorem label_transform_equiv (π : Equiv.Perm V) {W : Type} [DecidableEq W] {n : ℕ} (e : W ≃ (Fin n → Y))
    (x : V → W × W) : exists_uniform_valuation_bound_of_is_algebraic n (map_of_equiv_add_smul π Y) (fun v i => (e (x v).1 i, e (x v).2 i)) = map_of_equiv_add_smul π W x := by
  rw [exists_uniform_valuation_bound_of_is_algebraic, map_of_equiv_add_smul]
  simp only [map_of_equiv_add_smul, Fintype.prod_boole]
  congr 1
  exact propext ⟨fun h v => e.injective (funext fun i => h i v), fun h i v => by rw [h v]⟩

omit [DecidableEq V] in
theorem card_crossing_le_twice_min (π : Equiv.Perm V) (S : V → Prop) [DecidablePred S] :
    #{v | ¬ (S v ↔ S (π v))} ≤ 2 * min #{v | S v} #{v | ¬ S v} := by
  have key : ∀ (S : V → Prop) [DecidablePred S], #{v | ¬ (S v ↔ S (π v))} ≤ 2 * #{v | S v} := fun S _ => by
    have h : #{v | S (π v)} = #{v | S v} := card_equiv π fun v => by simp
    rw [two_mul]
    nth_rewrite 2 [← h]
    classical
    refine (card_le_card fun v wed_100 => ?_).trans (card_union_le _ _)
    simp only [mem_filter, mem_union, mem_univ, true_and] at wed_100 ⊢
    tauto
  have h1 := key S
  have h2 := key fun v => ¬ S v
  simp only [not_iff_not] at h2
  omega

theorem expansion_permutation_bound {O : GrowthScale} (h : ¬ growth_scale_condition O) [Nonempty V] (en : P → Bool → V) {β : ℕ}
    (parabolic_lie_automorphism_exp_of_nilpotent_ad : ∀ (S : V → Prop) [DecidablePred S],
      β * min #{u | S u} #{u | ¬ S u} ≤ 2 * #{p | ¬ (S (en p false) ↔ S (en p true))}) (π : Equiv.Perm V) :
    tensor_growth_comparison O (map_of_equiv_add_smul π (Fin (2 ^ β))) (family_weight en (Fin (2 ^ 4))) := by
  refine tensor_growth_comparison.eventually_exists_subexp_index_1 edge_tensor_integral edge_tensor_ne_zero fun F hF => ?_
  refine (F.exists_residue_specialization (tensor_comparison_permutation π).exists_residue_specialization id).trans (le_trans ?_ (F.exists_residue_specialization edge_tensor_comparison.exists_residue_specialization id))
  have key := comparison_of_cut_bounds h (fun v b => cond b (π v) v) en (fun _ => β) (fun _ => 4) (fun S _ => ?_) F hF
  · have exh_100 : ∀ m : ℕ, Real.log (Fintype.card (Fin (2 ^ m))) = m * Real.log 2 := fun m => by simp
    simp only [F.eval_section_eq_edge_sum, exh_100, ← mul_assoc, ← sum_mul, id]
    refine mul_le_mul_of_nonneg_right ?_ (Real.log_nonneg one_le_two)
    simpa only [mul_comm, Nat.cast_ofNat, ← mul_sum] using key
  · have h1 := Nat.mul_le_mul_left β (card_crossing_le_twice_min π S)
    have h2 := parabolic_lie_automorphism_exp_of_nilpotent_ad S
    simp only [sum_const, nsmul_eq_mul, cond]
    norm_cast
    nlinarith

end Ari_102.transcendental_curve_parameter_spec.FiniteFamilies_5
