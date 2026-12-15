module

public import P.ExistsUniformTraceBound_M27058
public import P.UniformizationRowSum_M75763

@[expose] public section

open scoped BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.DiscreteScaleBounds

open Ari_102.PrimeLocalAnalysis

variable {J : Type} [Fintype J] [DecidableEq J]

def exists_padic_lift_of_invariant {q : ℕ} (Z : J → ZMod q) : J → ℤ := fun j => ((Z j).val : ℤ)

def integer_matrix_residue_lift (q : ℕ) (g : Matrix J J ℤ) (Z : J → ZMod q) : J → ℤ :=
  fun j => ((g.mulVec (exists_padic_lift_of_invariant Z)) j - exists_padic_lift_of_invariant ((g.map (Int.cast : ℤ → ZMod q)).mulVec Z) j) / (q : ℤ)

def reduce_coordinates (q'' m : ℕ) (Z : J → ZMod (q'' * m)) : J → ZMod q'' := fun j => ((Z j).val : ZMod q'')

def upper_digits (q'' m : ℕ) (Z : J → ZMod (q'' * m)) : J → ZMod m := fun j => (((Z j).val / q'' : ℕ) : ZMod m)

theorem lift_sub_modulus_mul (q : ℕ) [NeZero q] (g : Matrix J J ℤ) (Z : J → ZMod q) :
    exists_padic_lift_of_invariant ((g.map (Int.cast : ℤ → ZMod q)).mulVec Z) = g.mulVec (exists_padic_lift_of_invariant Z) - (q : ℤ) • integer_matrix_residue_lift q g Z := by
  funext j
  have hd : (q : ℤ) ∣ (g.mulVec (exists_padic_lift_of_invariant Z)) j - exists_padic_lift_of_invariant ((g.map (Int.cast : ℤ → ZMod q)).mulVec Z) j := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp [exists_padic_lift_of_invariant, Matrix.mulVec, dotProduct, Matrix.map_apply]
  simp only [integer_matrix_residue_lift, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [Int.mul_ediv_cancel' hd]
  ring

theorem lift_eq_digits (q'' m : ℕ) [NeZero q''] [NeZero m] (Z : J → ZMod (q'' * m)) :
    exists_padic_lift_of_invariant Z = exists_padic_lift_of_invariant (reduce_coordinates q'' m Z) + (q'' : ℤ) • exists_padic_lift_of_invariant (upper_digits q'' m Z) := by
  funext j
  simp only [exists_padic_lift_of_invariant, reduce_coordinates, upper_digits, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have wed_100 := (Z j).val_lt
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul wed_100)]
  exact_mod_cast (Nat.mod_add_div _ _).symm

theorem uniformization_reduce_upper_digits (q'' m : ℕ) [NeZero q''] [NeZero m] {Z : characteristic_locus → J → ZMod (q'' * m)} (int_109 : siegel_uniformization_1 Z) :
    siegel_uniformization_1 (exi_114 (fun ω => reduce_coordinates q'' m (Z ω)) fun ω => upper_digits q'' m (Z ω)) := by
  classical
  have hinj : Function.Injective (fun z : J → ZMod (q'' * m) => (reduce_coordinates q'' m z, upper_digits q'' m z)) := by
    intro z z' h
    simp only [Prod.mk.injEq] at h
    have hl := lift_eq_digits q'' m z
    have hl' := lift_eq_digits q'' m z'
    rw [h.1, h.2, ← hl'] at hl
    funext j
    have := congrFun hl j
    simp only [exists_padic_lift_of_invariant, Nat.cast_inj] at this
    exact ZMod.val_injective _ this
  have hbij : Function.Bijective (fun z : J → ZMod (q'' * m) => (reduce_coordinates q'' m z, upper_digits q'' m z)) := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨hinj, ?_⟩
    simp [ZMod.card, mul_pow]
  exact CongruenceMeasure_1.uniformization_comp_bijective int_109 hbij

theorem upper_digits_boundary_cases (q'' m : ℕ) [NeZero q''] [NeZero m] (g : Matrix J J ℤ) (Z : J → ZMod (q'' * m)) (j : J)
    (h_le_8549 : ¬ (((g.map (Int.cast : ℤ → ZMod m)).mulVec (upper_digits q'' m Z) j).val < ∑ k, (g j k).natAbs ∨
      m ≤ ((g.map (Int.cast : ℤ → ZMod m)).mulVec (upper_digits q'' m Z) j).val + ∑ k, (g j k).natAbs)) :
    integer_matrix_residue_lift (q'' * m) g Z j = (g.mulVec (exists_padic_lift_of_invariant (upper_digits q'' m Z))) j / (m : ℤ) := by
  set x := (g.map (Int.cast : ℤ → ZMod m)).mulVec (upper_digits q'' m Z) j with h_arg_1444
  set S : ℕ := ∑ k, (g j k).natAbs with h_loc_17124
  set A : ℤ := (g.mulVec (exists_padic_lift_of_invariant (reduce_coordinates q'' m Z))) j with h_arg_14139
  set B : ℤ := (g.mulVec (exists_padic_lift_of_invariant (upper_digits q'' m Z))) j with h_arg_4920
  have hq : (0 : ℤ) < q'' := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q'')
  have hm : (0 : ℤ) < m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have hx : ((x.val : ℕ) : ℤ) = B % m := by
    rw [← ZMod.val_intCast]
    congr 2
    simp [h_arg_1444, h_arg_4920, Matrix.mulVec, dotProduct, exists_padic_lift_of_invariant, Matrix.map_apply]
  have hS : ((S : ℕ) : ℤ) = ∑ k, |g j k| := by
    simp [h_loc_17124]
  have hA : |A| ≤ (S : ℤ) * q'' := by
    calc |A| ≤ ∑ k, |g j k * ((reduce_coordinates q'' m Z k).val : ℤ)| := by
          simp only [h_arg_14139, Matrix.mulVec, dotProduct, exists_padic_lift_of_invariant]
          exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k, |g j k| * (q'' : ℤ) := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [abs_mul]
          have h0 := (reduce_coordinates q'' m Z k).val_lt
          have h1 : |((reduce_coordinates q'' m Z k).val : ℤ)| ≤ q'' := by
            rw [abs_of_nonneg (by positivity)]
            exact_mod_cast h0.le
          exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
      _ = (S : ℤ) * q'' := by rw [← Finset.sum_mul, hS]
  have h_loc_24339 : S ≤ x.val ∧ x.val + S < m := by omega
  have h1 : (S : ℤ) ≤ B % m := by rw [← hx]; exact_mod_cast h_loc_24339.1
  have h2 : B % m + S < m := by rw [← hx]; exact_mod_cast h_loc_24339.2
  have hL : g.mulVec (exists_padic_lift_of_invariant Z) j = A + (q'' : ℤ) * B := by
    rw [lift_eq_digits q'' m Z, Matrix.mulVec_add, Matrix.mulVec_smul]
    simp [h_arg_14139, h_arg_4920]
  have hc := congrFun (lift_sub_modulus_mul (q'' * m) g Z) j
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hc
  have hlo_118 : (0 : ℤ) ≤ exists_padic_lift_of_invariant ((g.map (Int.cast : ℤ → ZMod (q'' * m))).mulVec Z) j := by
    simp only [exists_padic_lift_of_invariant]
    exact Int.natCast_nonneg _
  have hR1 : exists_padic_lift_of_invariant ((g.map (Int.cast : ℤ → ZMod (q'' * m))).mulVec Z) j < ((q'' * m : ℕ) : ℤ) := by
    simp only [exists_padic_lift_of_invariant]
    exact_mod_cast ZMod.val_lt _
  have hqm : (0 : ℤ) < ((q'' * m : ℕ) : ℤ) := by push_cast; positivity
  have h_exists_185 : integer_matrix_residue_lift (q'' * m) g Z j = g.mulVec (exists_padic_lift_of_invariant Z) j / ((q'' * m : ℕ) : ℤ) := by
    set c := integer_matrix_residue_lift (q'' * m) g Z j
    have shifted_commutator_sandwich_eq_zero : c * ((q'' * m : ℕ) : ℤ) ≤ g.mulVec (exists_padic_lift_of_invariant Z) j := by linarith
    have mul_106 : g.mulVec (exists_padic_lift_of_invariant Z) j < (c + 1) * ((q'' * m : ℕ) : ℤ) := by linarith
    have e1 := (Int.le_ediv_iff_mul_le hqm).mpr shifted_commutator_sandwich_eq_zero
    have e2 := (Int.ediv_lt_iff_lt_mul hqm).mpr mul_106
    exact le_antisymm e1 (Int.lt_add_one_iff.mp e2)
  rw [h_exists_185, hL]
  push_cast
  exact CongruenceMeasure_1.div_mul_eq_div_of_interior hq hm hA h1 h2

theorem exists_siegel_coefficient (q'' m : ℕ) [NeZero q''] [NeZero m] (g : Matrix J J ℤ)
    (hg : IsUnit (g.map (Int.cast : ℤ → ZMod (q'' * m)))) (H : ℝ) (hH : ∀ j, ∑ k, ((|g j k| : ℤ) : ℝ) ≤ H)
    {Z : characteristic_locus → J → ZMod (q'' * m)} (int_109 : siegel_uniformization_1 Z) :
    ∃ c : (J → ZMod m) → J → ℤ,
      thi_100 (fun ω => integer_matrix_residue_lift (q'' * m) g (Z ω) ≠ c (upper_digits q'' m (Z ω))) ≤ 4 * Fintype.card J * H / m := by
  classical
  set exists_congruent_lift_of_small_coordinates := g.map (Int.cast : ℤ → ZMod m) with hgm
  let S : J → ℕ := fun j => ∑ k, (g j k).natAbs
  let reduction_of_canonical_height_hypotheses : J → Finset (ZMod m) := fun j =>
    Finset.univ.filter (fun x => x.val < S j ∨ m ≤ x.val + S j)
  refine ⟨fun h j => (g.mulVec (exists_padic_lift_of_invariant h)) j / (m : ℤ), ?_⟩
  have hY : siegel_uniformization_1 (fun ω => exists_congruent_lift_of_small_coordinates.mulVec (upper_digits q'' m (Z ω))) :=
    CongruenceMeasure_1.uniformization_comp_bijective (FiniteMeasureModels.uniformization_right (uniformization_reduce_upper_digits q'' m int_109))
      (CongruenceMeasure_1.bijective_mul_vec_of_unit_lift q'' m g hg)
  have key : ∀ ω, integer_matrix_residue_lift (q'' * m) g (Z ω) ≠ (fun j => (g.mulVec (exists_padic_lift_of_invariant (upper_digits q'' m (Z ω)))) j / (m : ℤ)) →
      ∃ j, exists_congruent_lift_of_small_coordinates.mulVec (upper_digits q'' m (Z ω)) j ∈ reduction_of_canonical_height_hypotheses j := by
    intro ω eva_108
    by_contra szp_100
    push Not at szp_100
    apply eva_108
    funext j
    have := szp_100 j
    simp only [reduction_of_canonical_height_hypotheses, Finset.mem_filter, Finset.mem_univ, true_and] at this
    exact upper_digits_boundary_cases q'' m g (Z ω) j this
  have hcard : ∀ j, ((reduction_of_canonical_height_hypotheses j).card : ℝ) ≤ 4 * H := by
    intro j
    have h1 : (reduction_of_canonical_height_hypotheses j).card ≤ 2 * S j := CongruenceMeasure_1.card_boundary_residues_le m (S j)
    have h2 : (S j : ℝ) ≤ H := by
      have := hH j
      simpa [S, Nat.cast_sum, Nat.cast_natAbs] using this
    have h3 : ((reduction_of_canonical_height_hypotheses j).card : ℝ) ≤ 2 * (S j : ℝ) := by exact_mod_cast h1
    have h4 : (0 : ℝ) ≤ S j := Nat.cast_nonneg _
    linarith
  have hm : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  calc thi_100 (fun ω => integer_matrix_residue_lift (q'' * m) g (Z ω) ≠ (fun h j => (g.mulVec (exists_padic_lift_of_invariant h)) j / (m : ℤ)) (upper_digits q'' m (Z ω)))
      ≤ thi_100 (fun ω => ∃ j, exists_congruent_lift_of_small_coordinates.mulVec (upper_digits q'' m (Z ω)) j ∈ reduction_of_canonical_height_hypotheses j) := CongruenceMeasure_1.frame_matrix_mul_apply_mono key
    _ ≤ ∑ j, thi_100 (fun ω => exists_congruent_lift_of_small_coordinates.mulVec (upper_digits q'' m (Z ω)) j ∈ reduction_of_canonical_height_hypotheses j) := CongruenceMeasure_1.measure_finset_union_le_sum _
    _ = ∑ j, ((reduction_of_canonical_height_hypotheses j).card : ℝ) / m := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [CongruenceMeasure_1.frame_measure_eq_card_div_card (CongruenceMeasure_1.uniformization_row_sum hY j) (reduction_of_canonical_height_hypotheses j), ZMod.card]
    _ ≤ ∑ _j : J, 4 * H / m := Finset.sum_le_sum fun j _ => div_le_div_of_nonneg_right (hcard j) hm.le
    _ = 4 * Fintype.card J * H / m := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

end ExtendedRiemannHypothesis_1.DiscreteScaleBounds
