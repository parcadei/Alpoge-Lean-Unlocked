module
public import P.LeSizeParameter_M94570
public import P.SequenceBound_M90933
public import P.PolynomialSizeBounds_M51912
import P.Jump_M35996

@[expose] public section

noncomputable section
namespace Corollaries_1.GeneratedCotangent_1

section FiltrationBreakpoints
variable {G : ℕ → ℕ}

private theorem le_zero_iterate {x b : ℕ} (h : x ≤ b) : x ≤ G^[0] b := h

private theorem billion_le_three_iterates (hG : w_arith.V.EffectiveForm_1.Num_100 G) {c : ℕ} (hc : c ≤ 10 ^ 9) (b : ℕ) :
    c ≤ G^[3] b :=
  hc.trans (hG.third_iterate_lower_bound b)

private theorem add_le_iterate_max_succ_3 (hG : w_arith.V.EffectiveForm_1.Num_100 G) {x y b i j : ℕ} (hx : x ≤ G^[i] b)
    (hy : y ≤ G^[j] b) : x + y ≤ G^[max i j + 1] b :=
  hG.lev_100 (hG.up hx (le_max_left _ _)) (hG.up hy (le_max_right _ _))

private theorem mul_le_iterate_max_succ_2 (hG : w_arith.V.EffectiveForm_1.Num_100 G) {x y b i j : ℕ} (hx : x ≤ G^[i] b)
    (hy : y ≤ G^[j] b) : x * y ≤ G^[max i j + 1] b :=
  hG.mat_101 (hG.up hx (le_max_left _ _)) (hG.up hy (le_max_right _ _))

private theorem pow_le_iterate_max_succ (hG : w_arith.V.EffectiveForm_1.Num_100 G) {x y b i j : ℕ} (hx : x ≤ G^[i] b)
    (hy : y ≤ G^[j] b) : x ^ y ≤ G^[max i j + 1] b :=
  hG.pow_le_span_bounded_monomials (hG.up hx (le_max_left _ _)) (hG.up hy (le_max_right _ _))

private theorem max_le_iterate_max (hG : w_arith.V.EffectiveForm_1.Num_100 G) {x y b i j : ℕ} (hx : x ≤ G^[i] b)
    (hy : y ≤ G^[j] b) : max x y ≤ G^[max i j] b :=
  max_le (hG.up hx (le_max_left _ _)) (hG.up hy (le_max_right _ _))

variable (hG : w_arith.V.EffectiveForm_1.Num_100 G) {m S : ℕ} (hm : m ≤ S)
include hG hm

private theorem add_two_le_majorant_1 : m + 2 ≤ G^[4] S :=
  hG.up (add_le_iterate_max_succ_3 hG (le_zero_iterate hm)
    (billion_le_three_iterates hG (by norm_num) S)) (by norm_num)

private theorem size_parameter_le_iterate : EffectiveForm_1.size_parameter m ≤ G^[6] S :=
  have h := add_two_le_majorant_1 hG hm
  hG.up (pow_le_iterate_max_succ hG h (pow_le_iterate_max_succ hG h h)) (by norm_num)

private theorem iterate_bound_le_iterate : EffectiveForm_1.iterate_bound G m ≤ G^[9] S :=
  hG.apply_le_iterate_succ (hG.apply_le_iterate_succ (hG.apply_le_iterate_succ (size_parameter_le_iterate hG hm)))

private theorem iterate_bound_succ_le : EffectiveForm_1.iterate_bound G m + 1 ≤ G^[10] S :=
  hG.up (add_le_iterate_max_succ_3 hG (iterate_bound_le_iterate hG hm) (billion_le_three_iterates hG (by norm_num) S))
    (by norm_num)

private theorem cubic_growth_le_iterate {c : ℕ} (hc : c ≤ 10 ^ 9) :
    c * (m + 1) ^ 3 * (EffectiveForm_1.iterate_bound G m + 1) ≤ G^[11] S :=
  hG.up (mul_le_iterate_max_succ_2 hG (mul_le_iterate_max_succ_2 hG (billion_le_three_iterates hG hc S)
    (pow_le_iterate_max_succ hG ((add_two_le_majorant_1 hG hm).trans' (by omega))
      (billion_le_three_iterates hG (by norm_num) S))) (iterate_bound_succ_le hG hm)) (by norm_num)

private theorem growth_step_le_iterate : EffectiveForm_1.growth_step G m ≤ G^[11] S :=
  cubic_growth_le_iterate hG hm (by norm_num)

private theorem auxiliary_bound_le_iterate : EffectiveForm_1.iterated_growth G m ≤ G^[13] S :=
  hG.up (add_le_iterate_max_succ_3 hG (hG.apply_le_iterate_succ (growth_step_le_iterate hG hm))
    (hG.apply_le_iterate_succ (max_le_iterate_max hG (size_parameter_le_iterate hG hm) (hG.apply_le_iterate_succ (size_parameter_le_iterate hG hm)))))
    (by norm_num)

private theorem sequence_bound_le_iterate : EffectiveForm_1.sequence_bound_2 (EffectiveForm_1.iterated_growth G) m ≤ G^[15] S := by
  have h : EffectiveForm_1.iterated_growth G m + 1 ≤ G^[14] S :=
    hG.up (add_le_iterate_max_succ_3 hG (auxiliary_bound_le_iterate hG hm) (billion_le_three_iterates hG (by norm_num) S))
      (by norm_num)
  exact hG.up (max_le_iterate_max hG (le_zero_iterate hm) (pow_le_iterate_max_succ hG h h))
    (by norm_num)

private theorem coset_bound_le_iterate {d : ℕ} (hd : d ≤ S) :
    EffectiveForm_1.iterate_growth_size_bound G (w_arith.V.EffectiveForm_1.faltings_coset_bound G) m d ≤ G^[99] S := by
  have hc : w_arith.V.EffectiveForm_1.faltings_coset_bound G (EffectiveForm_1.growth_step G m) d ≤ G^[13] S :=
    hG.up (hG.apply_le_iterate_succ (add_le_iterate_max_succ_3 hG (growth_step_le_iterate hG hm) (le_zero_iterate hd)))
      (by norm_num)
  have hq : (EffectiveForm_1.iterate_bound G m + m + 2) ^ 2 ≤ G^[12] S :=
    hG.up (pow_le_iterate_max_succ hG (add_le_iterate_max_succ_3 hG
      (add_le_iterate_max_succ_3 hG (iterate_bound_le_iterate hG hm) (le_zero_iterate hm))
      (billion_le_three_iterates hG (by norm_num) S)) (billion_le_three_iterates hG (by norm_num) S))
      (by norm_num)
  have he : (EffectiveForm_1.iterate_bound G m + m + 2) ^ 2 * (d + 1) ≤ G^[13] S :=
    hG.up (mul_le_iterate_max_succ_2 hG hq (add_le_iterate_max_succ_3 hG (le_zero_iterate hd)
      (billion_le_three_iterates hG (by norm_num) S))) (by norm_num)
  exact hG.up (mul_le_iterate_max_succ_2 hG (cubic_growth_le_iterate hG hm (by norm_num))
    (add_le_iterate_max_succ_3 hG hc he)) (by norm_num)

private theorem scaled_product_le_iterate {g d : ℕ} (hg : g ≤ S) (hd : d ≤ S) :
    (g + 2) * G m * d ≤ G^[99] S :=
  hG.up (mul_le_iterate_max_succ_2 hG (mul_le_iterate_max_succ_2 hG (add_le_iterate_max_succ_3 hG
    (le_zero_iterate hg) (billion_le_three_iterates hG (by norm_num) S))
    (hG.apply_le_iterate_succ (le_zero_iterate hm))) (le_zero_iterate hd)) (by norm_num)

end FiltrationBreakpoints

private theorem sequence_bound_add_le_iterate {G : ℕ → ℕ} (hG : w_arith.V.EffectiveForm_1.Num_100 G) (m B : ℕ) :
    EffectiveForm_1.sequence_bound_2 (EffectiveForm_1.iterated_growth G) m + B ≤ G^[99] (m + B) :=
  hG.up (add_le_iterate_max_succ_3 hG (sequence_bound_le_iterate hG (Nat.le_add_right m B))
    (le_zero_iterate (Nat.le_add_left B m))) (by norm_num)

theorem iterated_weight_bound {G G' : ℕ → ℕ} (blo_104 : w_arith.V.EffectiveForm_1.theta_locus_at 4 G G') (g d j : ℕ) (hj : j ≤ g + 1) :
    EffectiveForm_1.iterate_growth_size_bound G (w_arith.V.EffectiveForm_1.faltings_coset_bound G) ((EffectiveForm_1.sequence_bound_2 (EffectiveForm_1.iterated_growth G))^[j] (EffectiveForm_1.local_reconstruction_weight g))
        d ≤ w_arith.V.EffectiveForm_1.faltings_coset_bound G' g d ∧
      (g + 2) * G ((EffectiveForm_1.sequence_bound_2 (EffectiveForm_1.iterated_growth G))^[j] (EffectiveForm_1.local_reconstruction_weight g)) * d ≤
        w_arith.V.EffectiveForm_1.faltings_coset_bound G' g d := by
  have hG := blo_104.1
  set m := (EffectiveForm_1.sequence_bound_2 (EffectiveForm_1.iterated_growth G))^[j] (EffectiveForm_1.local_reconstruction_weight g)
  have key : G^[99] (m + (g + d)) ≤ w_arith.V.EffectiveForm_1.faltings_coset_bound G' g d := by
    refine (hG.iterate_le_jump_1 (n := j)
      (x := fun i => (EffectiveForm_1.sequence_bound_2 (EffectiveForm_1.iterated_growth G))^[i] (EffectiveForm_1.local_reconstruction_weight g) + (g + d)) ?_ ?_ ?_
      ).trans ((hG.iterate_jump_le_add 1 3 (g + d)).trans (blo_104.2 (g + d)))
    · exact (by omega : j ≤ g + d + 97).trans (hG.add_le_iterate_succ_of_le_iterate_2 97 (g + d))
    · change (g + 2) ^ 2 + (g + d) ≤ G^[99] (g + d)
      exact hG.up (add_le_iterate_max_succ_3 hG (pow_le_iterate_max_succ hG (add_le_iterate_max_succ_3 hG
        (le_zero_iterate (Nat.le_add_right g d)) (billion_le_three_iterates hG (by norm_num) _))
        (billion_le_three_iterates hG (by norm_num) _)) (le_zero_iterate le_rfl)) (by norm_num)
    · intro i _
      simp only [Function.iterate_succ_apply']
      exact sequence_bound_add_le_iterate hG _ _
  have hS : ∀ x ≤ g + d, x ≤ m + (g + d) := fun x hx => by omega
  exact ⟨(coset_bound_le_iterate hG (Nat.le_add_right _ _) (hS d (Nat.le_add_left d g))).trans key,
    (scaled_product_le_iterate hG (Nat.le_add_right _ _) (hS g (Nat.le_add_right g d))
      (hS d (Nat.le_add_left d g))).trans key⟩

end Corollaries_1.GeneratedCotangent_1
