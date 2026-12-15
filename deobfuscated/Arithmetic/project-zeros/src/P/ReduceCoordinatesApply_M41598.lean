module
public import P.SmoothHomogeneousPresentation_M15920
public import P.ComapTrivialOrDiscrete_M45721
public import P.UniformizationRowSum_M31066

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.PlaceMeasure_7
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field com_125.Field.Quantitative_1.ArithmeticMass

section bounded_lattice_pairs_of_mem
variable {q m : ℕ} [NeZero q] [NeZero m]

def lifted_residue (p : (ZMod m × Fin (q / m)) × ZMod q) : ZMod q :=
  if p.2.val < q / m * m then assemble_residue p.1 else p.2

theorem card_residue_fiber_1 (c : ZMod q) :
    Fintype.card {p // lifted_residue (q := q) (m := m) p = c} = q / m * m := by
  classical
  rw [Fintype.card_subtype, Finset.card_filter, ← Finset.univ_product_univ, Finset.sum_product_right]
  have hT : ∀ y : ZMod q, (∑ s : ZMod m × Fin (q / m), if lifted_residue (s, y) = c then 1 else 0) =
      (if y.val < q / m * m then (if c.val < q / m * m then 1 else 0) else 0) +
        (if y = c then (if c.val < q / m * m then 0 else q / m * m) else 0) := by
    intro y
    by_cases h : y.val < q / m * m
    · have hyc : y = c → c.val < q / m * m := fun e => e ▸ h
      simp only [lifted_residue, h, ite_true]
      by_cases hc : c.val < q / m * m
      · have hs : ∀ s : ZMod m × Fin (q / m),
            (assemble_residue s = c) ↔ (((c.val : ZMod m), (⟨c.val / m, (Nat.div_lt_iff_lt_mul (NeZero.pos m)).2 hc⟩ :
              Fin (q / m))) = s) :=
          fun s => eq_comm.trans (residue_digits_iff_eq_assemble hc s).symm
        simp only [hs, Finset.sum_ite_eq, Finset.mem_univ, ite_true, hc]
        split_ifs <;> simp
      · have hs : ∀ s : ZMod m × Fin (q / m), assemble_residue s ≠ c := by
          rintro s rfl; exact hc (by rw [assemble_residue_val]; exact residue_add_mul_lt_block_end s)
        have eva_108 : y ≠ c := fun e => hc (e ▸ h)
        simp [hs, hc, eva_108]
    · simp only [lifted_residue, h, ite_false]
      by_cases hyc : y = c
      · subst hyc
        simp only [h, ite_false, ite_true, zero_add]
        simp [Finset.card_univ, ZMod.card, Nat.mul_comm]
      · simp [hyc]
  rw [Finset.sum_congr rfl fun y _ => hT y, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ]
  simp only [Finset.mem_univ, ite_true]
  by_cases hc : c.val < q / m * m
  · simp only [hc, ite_true, Finset.sum_boole, Nat.cast_id, add_zero]
    have hl : (Finset.univ.filter fun y : ZMod q => y.val < q / m * m).card = q / m * m := by
      rw [← Fintype.card_subtype]; exact card_residue_class_lt_multiple
    simpa using hl
  · simp [hc]

def combine_modular_digits {D : Type} (p : (D → ZMod m × Fin (q / m)) × (D → ZMod q)) : D → ZMod q :=
  fun j => lifted_residue (p.1 j, p.2 j)

theorem padic_coefficient_condition_finite {D : Type} [Fintype D] [DecidableEq D] : padic_coefficient_condition (combine_modular_digits (q := q) (m := m) (D := D)) := by
  intro c
  let e : {p // combine_modular_digits (q := q) (m := m) p = c} ≃
      ((j : D) → {r : (ZMod m × Fin (q / m)) × ZMod q // lifted_residue r = c j}) :=
    { toFun := fun p j => ⟨(p.1.1 j, p.1.2 j), congrFun p.2 j⟩
      invFun := fun r => ⟨(fun j => (r j).1.1, fun j => (r j).1.2), funext fun j => (r j).2⟩
      left_inv := fun p => rfl
      right_inv := fun r => rfl }
  rw [Nat.card_congr e, Nat.card_pi]
  simp only [Nat.card_eq_fintype_card, card_residue_fiber_1, Fintype.card_prod, Fintype.card_pi, ZMod.card,
    Fintype.card_fin, Finset.prod_const, Finset.card_univ]
  rw [← mul_pow, ← mul_pow]
  ring

end bounded_lattice_pairs_of_mem

theorem reduce_coordinates_apply {O D : Type} [CommRing O] [Fintype D] [DecidableEq D] (b : Module.Basis D ℤ O) (a : ℕ) {q : ℕ}
    (x : mem_of_coordinate_extension D q) : basis_coordinates_mod b a (exists_uniform_adjoint_residual_bound b x) = fun j => (((x j).val : ℕ) : ZMod a) := by
  funext j
  simp only [basis_coordinates_mod, com_125.Field.exists_uniform_adjoint_residual_bound, map_sum, map_zsmul, Module.Basis.repr_self, Finsupp.coe_finsetSum,
    Finset.sum_apply, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.PlaceMeasure_7

end
