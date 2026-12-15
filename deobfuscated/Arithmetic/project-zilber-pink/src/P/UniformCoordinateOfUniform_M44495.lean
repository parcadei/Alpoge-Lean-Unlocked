module

public import P.MeasureFinsetUnionLeSum_M50867
public import P.DifferentialCoverTransform_M59972
public import P.MixedRadixLt_M24918

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped BigOperators
namespace com_125.Field.ResidueLevelMaps
open Ari_102 Ari_102.PrimeLocalAnalysis com_125.Field ResidueSet

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D]

theorem event_measure_or_le_1 (P Q : characteristic_locus → Prop) : thi_100 (fun ω => P ω ∨ Q ω) ≤ thi_100 P + thi_100 Q := by
  have h := measure_finset_union_le_sum (fun (i : Bool) ω => if i then P ω else Q ω)
  have e : (fun ω => ∃ i : Bool, (if i then P ω else Q ω)) = fun ω => P ω ∨ Q ω := by
    funext ω
    apply propext
    constructor
    · rintro ⟨i, hi⟩
      cases i
      · exact Or.inr (by simpa using hi)
      · exact Or.inl (by simpa using hi)
    · rintro (h | h)
      · exact ⟨true, by simpa using h⟩
      · exact ⟨false, by simpa using h⟩
  rw [e] at h
  simpa [Fintype.sum_bool, add_comm] using h

theorem uniform_coordinate_of_uniform {n : ℕ} [NeZero n] {E : characteristic_locus → mem_of_coordinate_extension D n} (hE : siegel_uniformization_1 E) (j : D) :
    siegel_uniformization_1 (fun ω => E ω j) :=
  siegel_uniformization_1.comp hE (prime_condition_of_surjective (Pi.evalAddMonoidHom (fun _ : D => ZMod n) j) fun z => ⟨fun _ => z, rfl⟩)

theorem zmod_add_sub_val_of_bounds (b : Module.Basis D ℤ O) {q exponents : ℕ} [NeZero q] [NeZero exponents] {z : ZMod q}
    {u : ZMod exponents} {s : ℤ} {B : ℕ} (hs : s.natAbs ≤ B) (h1 : B ≤ u.val) (h2 : u.val + B < exponents)
    (h3 : z.val + exponents < q) :
    ((z + ((u.val : ℤ) : ZMod q) - (s : ZMod q)).val : ℤ) = (z.val : ℤ) + ((u - (s : ZMod exponents)).val : ℤ) := by
  have hs1 : -(B : ℤ) ≤ s := by omega
  have det_eq_weight_two_minor : s ≤ (B : ℤ) := by omega
  have log_104 : u - (s : ZMod exponents) = (((u.val : ℤ) - s : ℤ) : ZMod exponents) := by
    push_cast
    rw [ZMod.natCast_zmod_val]
  have residue_coordinate_1 : z + ((u.val : ℤ) : ZMod q) - (s : ZMod q) = (((z.val : ℤ) + ((u.val : ℤ) - s) : ℤ) : ZMod q) := by
    push_cast
    rw [ZMod.natCast_zmod_val]
    ring
  have h_mem_2319 : ((exponents : ℕ) : ℤ) > 0 := by exact_mod_cast NeZero.pos exponents
  rw [log_104, residue_coordinate_1, ZMod.val_intCast, ZMod.val_intCast]
  rw [Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega)]

theorem uniformization_basis_translation (b : Module.Basis D ℤ O) {q exponents : ℕ} [NeZero q] [NeZero exponents]
    {Z X : characteristic_locus → mem_of_coordinate_extension D q} {U : characteristic_locus → mem_of_coordinate_extension D exponents} {t : characteristic_locus → O} (int_109 : siegel_uniformization_1 Z) (hU : siegel_uniformization_1 U)
    (hX : ∀ ω, X ω = Z ω + basis_coordinates_mod b q (exists_uniform_adjoint_residual_bound b (U ω)) - basis_coordinates_mod b q (t ω)) {B : ℕ}
    (hB : ∀ ω, basis_coordinate_size b (t ω) ≤ B) :
    thi_100 (fun ω => exists_uniform_adjoint_residual_bound b (X ω) ≠ exists_uniform_adjoint_residual_bound b (Z ω) + exists_uniform_adjoint_residual_bound b (U ω - basis_coordinates_mod b exponents (t ω))) ≤
      (Fintype.card D : ℝ) * (2 * (B : ℝ) / exponents + (exponents : ℝ) / q) := by
  classical
  set A : D → characteristic_locus → Prop := fun j ω =>
    (U ω j).val < B ∨ (exponents ≤ (U ω j).val + B ∨ q ≤ (Z ω j).val + exponents) with hA
  have hsub : ∀ ω, exists_uniform_adjoint_residual_bound b (X ω) ≠ exists_uniform_adjoint_residual_bound b (Z ω) + exists_uniform_adjoint_residual_bound b (U ω - basis_coordinates_mod b exponents (t ω)) → ∃ j, A j ω := by
    intro ω h_loc_9509
    by_contra hc
    push_neg at hc
    apply h_loc_9509
    apply b.repr.injective
    ext j
    obtain ⟨g1, g2, lift_compatibility_of_intertwining⟩ : B ≤ (U ω j).val ∧ (U ω j).val + B < exponents ∧ (Z ω j).val + exponents < q := by
      have := hc j
      simp only [hA, not_or, not_lt, not_le] at this
      exact ⟨this.1, this.2.1, this.2.2⟩
    have hs : (b.repr (t ω) j).natAbs ≤ B :=
      le_trans (Finset.le_sup (f := fun j => (b.repr (t ω) j).natAbs) (Finset.mem_univ j)) (hB ω)
    rw [map_add, Finsupp.add_apply, repr_lift_apply b, repr_lift_apply b, repr_lift_apply b, hX ω]
    have key := zmod_add_sub_val_of_bounds b (z := Z ω j) hs g1 g2 lift_compatibility_of_intertwining
    simpa [basis_coordinates_mod, repr_lift_apply b, Pi.sub_apply, Pi.add_apply] using key
  have h_loc_18213 : ∀ j, thi_100 (A j) ≤ 2 * (B : ℝ) / exponents + (exponents : ℝ) / q := by
    intro j
    have a1 := com_125.ModularMeasure_12.measure_val_lt_le (uniform_coordinate_of_uniform hU j) B
    have a2 := com_125.ModularMeasure_12.uniform_residue_tail_le (uniform_coordinate_of_uniform hU j) B
    have a3 := com_125.ModularMeasure_12.uniform_residue_tail_le (uniform_coordinate_of_uniform int_109 j) exponents
    have def_101 := event_measure_or_le_1 (fun ω => (U ω j).val < B) (fun ω => exponents ≤ (U ω j).val + B ∨ q ≤ (Z ω j).val + exponents)
    have ist_100 := event_measure_or_le_1 (fun ω => exponents ≤ (U ω j).val + B) (fun ω => q ≤ (Z ω j).val + exponents)
    have e : (2 * (B : ℝ) / exponents) = (B : ℝ) / exponents + (B : ℝ) / exponents := by ring
    rw [e]
    exact def_101.trans (by linarith)
  calc thi_100 (fun ω => exists_uniform_adjoint_residual_bound b (X ω) ≠ exists_uniform_adjoint_residual_bound b (Z ω) + exists_uniform_adjoint_residual_bound b (U ω - basis_coordinates_mod b exponents (t ω)))
      ≤ thi_100 (fun ω => ∃ j, A j ω) := Ari_102.PrimeLocalAnalysis.ResidueSums.event_functional_mono hsub
    _ ≤ ∑ j, thi_100 (A j) := measure_finset_union_le_sum A
    _ ≤ ∑ _j : D, (2 * (B : ℝ) / exponents + (exponents : ℝ) / q) := Finset.sum_le_sum fun j _ => h_loc_18213 j
    _ = (Fintype.card D : ℝ) * (2 * (B : ℝ) / exponents + (exponents : ℝ) / q) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end com_125.Field.ResidueLevelMaps
