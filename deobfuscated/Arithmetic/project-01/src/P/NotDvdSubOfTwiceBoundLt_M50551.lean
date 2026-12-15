import P.LocalDegreeErrorBound_M18539

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.EquivariantRadialContraction.NumberFieldPrimeMeasures
open Ari_102 Ari_102.number_field_zeta_condition NumberField w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.NumberFieldPrimeSets

namespace exists_injective_reduction

theorem not_dvd_sub_of_twice_bound_lt {P H : ℕ} {a b : ℤ} (hab : a ≠ b) (ha : |a| ≤ H) (hb : |b| ≤ H) (hP : 2 * H < P) :
    ¬ (P : ℤ) ∣ a - b := by
  intro h
  have hpos : 0 < |a - b| := abs_pos.2 (sub_ne_zero.2 hab)
  have hle : (P : ℤ) ≤ |a - b| := Int.le_of_dvd hpos ((dvd_abs _ _).2 h)
  have hPz : 2 * (H : ℤ) < P := by exact_mod_cast hP
  linarith [abs_sub a b]

theorem injective_mod_of_twice_bound_lt {P H k : ℕ} {N : Fin k → ℤ} (hN : Function.Injective N) (hle : ∀ v, |N v| ≤ H)
    (hP : 2 * H < P) : Function.Injective (fun v => (N v : ZMod P)) := by
  intro v w h
  by_contra hvw
  refine not_dvd_sub_of_twice_bound_lt (fun e => hvw (hN e)) (hle v) (hle w) hP ?_
  rw [← CharP.intCast_eq_zero_iff (ZMod P) P]
  push_cast
  exact sub_eq_zero.2 h

end exists_injective_reduction

open exists_injective_reduction in
theorem exists_injective_reduction_1 : exists_injective_reduction := by
  intro A k R H N z C π hP
  have eva_108 : Pairwise fun v w => ¬ ((π.1 : ℕ) : ℤ) ∣ N v - N w := fun v w hvw =>
    not_dvd_sub_of_twice_bound_lt (fun e => hvw (C.inj e)) (C.le v) (C.le w) hP
  refine ⟨⟨⟨fun v => cast_int_matrix _ (C.E.exists_factorial_unit_threshold_of_std v), fun v => ?_, fun v w hvw e => eva_108 hvw ?_,
    fun v => A.map_105 π (C.E.z v), C.E.R, fun v => A.bounded_filtration_map_residue π (C.E.int v)⟩, fun _ => rfl, fun _ => rfl, rfl⟩,
    injective_mod_of_twice_bound_lt C.inj C.le hP⟩
  · rw [← Int.cast_det, C.E.one, Int.cast_one]
    exact one_ne_zero
  · rw [← CharP.intCast_eq_zero_iff (prime_field_alg_closure π.1) (π.1 : ℕ)]
    simp only [cast_int_matrix, Matrix.map_apply, C.exists_factorial_unit_threshold_of_std, PrimeResidues_4.prime_ideal_extension_step] at e
    simp at e
    push_cast
    exact sub_eq_zero.2 e.symm

end w_arith.AllDegreesForm_1.EquivariantRadialContraction.NumberFieldPrimeMeasures
