import Mathlib.Computability.Partrec
import P.TorsionBound_M36443
import P.AtMostMono_M67740
import Mathlib.Order.CompletePartialOrder

section

namespace ExplicitBounds_1.CountingFieldsBounds_1.four_term_bounds
open CountingFields_1 _root_.NumberField Module

theorem primrec_pow : Primrec₂ fun a b : ℕ => a ^ b := Primrec₂.unpaired'.1 Nat.Primrec.pow

theorem computable_finite_family_bound {C : ℕ → ℕ} (h : Computable C) : Computable (finite_family_bound_of_bounds C) :=
  h.comp (primrec_pow.comp Primrec.succ (Primrec.const 3)).to_comp

theorem computable_torsion_bound {C : ℕ → ℕ} (h : Computable C) : Computable (torsionBound_1 C) :=
  Primrec.nat_mul.to_comp.comp
    (primrec_pow.comp Primrec.succ (Primrec.nat_add.comp Primrec.id (Primrec.const 3))).to_comp
    (h.comp (primrec_pow.comp Primrec.id (Primrec.const 2)).to_comp)

theorem exists_bounded_polynomial_parameter (d l : ℕ) {ε : ℝ} (hε : 0 < ε) : ∃ g : ℕ, d ≤ g ∧ l ≤ g ∧
    (1 / (g + 1) : ℝ) ≤ ε := by
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  refine ⟨d + l + n, by omega, by omega,
      le_trans (one_div_le_one_div_of_le (by positivity) ?_) hn.le⟩
  push_cast
  linarith [Nat.cast_nonneg (α := ℝ) d, Nat.cast_nonneg (α := ℝ) l]

theorem nat_mul_rpow_mono (C : ℕ) {x s t : ℝ} (hx : 1 ≤ x) (h : s ≤ t) : C * x ^ s ≤ C * x ^ t :=
  mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx h) (Nat.cast_nonneg C)

theorem unramified_outside_of_bound {C : ℕ → ℕ} (h : UnramifiedOutsideWith_1 C) : class_group_field_condition :=
  fun d _ hε => by
  obtain ⟨g, hd, -, hg⟩ := exists_bounded_polynomial_parameter d 0 hε
  exact ⟨C g, fun m hm => CountingFieldsBounds_1.four_term_bounds.at_most_mono (h g d hd m hm) subset_rfl
      (nat_mul_rpow_mono _ (by exact_mod_cast hm) hg)⟩

theorem class_group_of_discriminant_multiplicity {C : ℕ → ℕ} (h : DiscriminantMultiplicityWith_1 C) :
    class_group_field_condition_1 := fun d _ hε => by
  obtain ⟨g, hd, -, hg⟩ := exists_bounded_polynomial_parameter d 0 hε
  exact ⟨C g, fun D hD => CountingFieldsBounds_1.four_term_bounds.at_most_mono (h g d hd D hD) subset_rfl
      (nat_mul_rpow_mono _ (by exact_mod_cast hD) hg)⟩

theorem field_count_of_nearly_linear {C : ℕ → ℕ} (h : NearlyLinearWith_1 C) : number_field_count_bound := fun d _ hε => by
  obtain ⟨g, hd, -, hg⟩ := exists_bounded_polynomial_parameter d 0 hε
  exact ⟨C g,
      fun X hX => CountingFieldsBounds_1.four_term_bounds.at_most_mono (h g d hd X hX) subset_rfl
          (nat_mul_rpow_mono _ hX (by linarith))⟩

theorem discriminant_bound_of_malle_upper {C : ℕ → ℕ} (h : MalleUpperWith_1 C) : class_group_bound_condition := fun d a ha _ hε => by
  obtain ⟨g, hd, -, hg⟩ := exists_bounded_polynomial_parameter d 0 hε
  exact ⟨C g, fun X hX => CountingFieldsBounds_1.four_term_bounds.at_most_mono (h g d a hd ha X hX) subset_rfl
      (nat_mul_rpow_mono _ hX (by linarith))⟩

theorem torsion_bound_of_class_group_torsion {C : ℕ → ℕ} (h : ClassGroupTorsionWith_1 C) : class_field_condition :=
  fun d l hl _ hε => by
  obtain ⟨g, hd, hlg, hg⟩ := exists_bounded_polynomial_parameter d l hε
  refine ⟨C g, fun K _ _ hK => (h g l hl hlg K (hK.le.trans hd)).trans (nat_mul_rpow_mono _ ?_ hg)⟩
  exact_mod_cast Int.one_le_abs (discr_ne_zero K)

end ExplicitBounds_1.CountingFieldsBounds_1.four_term_bounds
