module

public import P.CompactChartDensityGluing_M69642
public import P.ImageTopEqPower_M50779
public import P.DifferentialEliminationBound_M15486
import P.RelSupAddRelInf_M21322

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
open MetricCone Had_100

def is_admissible_prime_weight (f : Nat.Primes → ℝ≥0∞) : Prop :=
  ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * f ℓ ≠ ∞

namespace is_admissible_prime_weight
variable {f g : Nat.Primes → ℝ≥0∞}

theorem exists_bounded_local_ideal_expansion : is_admissible_prime_weight fun _ => 0 := by
  simp [is_admissible_prime_weight]
theorem mono (hg : is_admissible_prime_weight g) (h : ∀ ℓ, f ℓ ≤ g ℓ) : is_admissible_prime_weight f :=
  ne_top_of_le_ne_top hg (ENNReal.tsum_le_tsum fun ℓ => by gcongr; exact h ℓ)
theorem add (hf : is_admissible_prime_weight f) (hg : is_admissible_prime_weight g) : is_admissible_prime_weight fun ℓ => f ℓ + g ℓ := by
  simp_all [is_admissible_prime_weight, mul_add, ENNReal.tsum_add]
theorem valuation_subring_ne_top (hf : is_admissible_prime_weight f) (ℓ : Nat.Primes) : f ℓ ≠ ∞ := fun h =>
  ENNReal.ne_top_of_tsum_ne_top hf ℓ (by
    rw [h, ENNReal.mul_top
      (ENNReal.ofReal_pos.2 (Real.log_pos (by exact_mod_cast ℓ.2.one_lt))).ne'])
theorem summable_weighted_theta (hf : is_admissible_prime_weight f) : Summable fun ℓ : Nat.Primes => Real.log ℓ * (f ℓ).toReal :=
  (ENNReal.summable_toReal hf).congr fun ℓ => by
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.log_natCast_nonneg _)]
theorem summable_weighted_prime_measure (hf : is_admissible_prime_weight f) {w : Nat.Primes → ℝ} {c : ℝ}
    (hw : ∀ ℓ, |w ℓ| ≤ c * Real.log ℓ) :
    Summable fun ℓ => w ℓ * (f ℓ).toReal :=
  (hf.summable_weighted_theta.mul_left c).of_norm_bounded fun ℓ => by
    simpa [abs_mul, mul_assoc] using mul_le_mul_of_nonneg_right (hw ℓ) ENNReal.toReal_nonneg
end is_admissible_prime_weight

namespace DenseRationalPlaceSystem
variable {A : DenseRationalPlaceSystem}

variable (A) in
abbrev threshold_vanishing_and_translation := A.M.Sub Unit × ∀ ℓ, (A.pl ℓ).T.toint_102.Sub Unit

instance : IsModularLattice A.threshold_vanishing_and_translation where
  sup_inf_le_assoc_of_le {_} b {_} h :=
    ⟨IsModularLattice.sup_inf_le_assoc_of_le b.1 h.1,
      fun ℓ => IsModularLattice.sup_inf_le_assoc_of_le (b.2 ℓ) (h.2 ℓ)⟩

def transfer_coordinates (S : A.M.Sub Unit) : A.threshold_vanishing_and_translation := (S, fun ℓ => A.disjoint_average_norm_dist_bounds ℓ S)

namespace threshold_vanishing_and_translation
def algebraic_independent_of_adjoin_eq_top (a : A.threshold_vanishing_and_translation) (ℓ : Nat.Primes) : ℝ≥0∞ := (A.pl ℓ).T.rel (A.disjoint_average_norm_dist_bounds ℓ a.1) (a.2 ℓ)

structure Num_100 (a : A.threshold_vanishing_and_translation) : Prop where
  word : A.GeneratedSublattice a.1
  le : ∀ ℓ, a.2 ℓ ≤ A.disjoint_average_norm_dist_bounds ℓ a.1
  fin : is_admissible_prime_weight a.algebraic_independent_of_adjoin_eq_top

variable {a b : A.threshold_vanishing_and_translation}

theorem residual_transfer_eq_zero (S : A.M.Sub Unit) (ℓ : Nat.Primes) : (transfer_coordinates S).algebraic_independent_of_adjoin_eq_top ℓ = 0 :=
  (A.pl ℓ).T.ree_100 le_rfl

theorem prime_power_window_of_generated {S : A.M.Sub Unit} (h : A.GeneratedSublattice S) : (transfer_coordinates S).Num_100 :=
  ⟨h, fun _ => le_rfl, is_admissible_prime_weight.exists_bounded_local_ideal_expansion.mono fun ℓ => (residual_transfer_eq_zero S ℓ).le⟩

private theorem curve_join_bound (ℓ : Nat.Primes) :
    A.disjoint_average_norm_dist_bounds ℓ a.1 ⊔ A.disjoint_average_norm_dist_bounds ℓ b.1 ≤ A.disjoint_average_norm_dist_bounds ℓ (a.1 ⊔ b.1) :=
  sup_le ((A.disjoint_average_norm_dist_bounds ℓ).mono le_sup_left) ((A.disjoint_average_norm_dist_bounds ℓ).mono le_sup_right)

theorem prime_window_sup_comparison (ha : a.Num_100) (hb : b.Num_100) (ℓ : Nat.Primes) :
    (a ⊔ b).algebraic_independent_of_adjoin_eq_top ℓ + (a ⊓ b).algebraic_independent_of_adjoin_eq_top ℓ =
      a.algebraic_independent_of_adjoin_eq_top ℓ + b.algebraic_independent_of_adjoin_eq_top ℓ + (A.pl ℓ).T.rel (A.disjoint_average_norm_dist_bounds ℓ (a.1 ⊔ b.1)) (A.disjoint_average_norm_dist_bounds ℓ a.1 ⊔ A.disjoint_average_norm_dist_bounds ℓ b.1) := by
  show (A.pl ℓ).T.rel (A.disjoint_average_norm_dist_bounds ℓ (a.1 ⊔ b.1)) (a.2 ℓ ⊔ b.2 ℓ) +
    (A.pl ℓ).T.rel (A.disjoint_average_norm_dist_bounds ℓ (a.1 ⊓ b.1)) (a.2 ℓ ⊓ b.2 ℓ) = _
  rw [(A.pl ℓ).T.rel_add (sup_le_sup (ha.le ℓ) (hb.le ℓ)) (curve_join_bound ℓ), prime_map_inf, add_assoc,
    ← (A.pl ℓ).T.rel_sup_add_rel_inf (ha.le ℓ) (hb.le ℓ)]
  exact add_comm _ _

variable (d : SubspaceDegree A)
include d

theorem admissible_prime_weight_sup (ha : a.Num_100) (hb : b.Num_100) :
    is_admissible_prime_weight fun ℓ => (A.pl ℓ).T.rel (A.disjoint_average_norm_dist_bounds ℓ (a.1 ⊔ b.1)) (A.disjoint_average_norm_dist_bounds ℓ a.1 ⊔ A.disjoint_average_norm_dist_bounds ℓ b.1) := by
  simpa [is_admissible_prime_weight, matrix_subspace_measure, local_matrix_error, cast_int_matrix, Matrix.fromCols_map, int_102.Sub.map_sum_index_from_cols, A.prime_comparison_eq] using
    d.summable (Matrix.fromCols 1 1 : Matrix Unit (Unit ⊕ Unit) ℤ) _ (generated_sublattice_combine ha.word hb.word)

theorem Num_100.ana_100 (ha : a.Num_100) (hb : b.Num_100) : (a ⊔ b).Num_100 :=
  ⟨generated_sublattice_sup ha.word hb.word, fun ℓ => (sup_le_sup (ha.le ℓ) (hb.le ℓ)).trans (curve_join_bound ℓ),
    ((ha.fin.add hb.fin).add (admissible_prime_weight_sup d ha hb)).mono fun ℓ =>
      le_self_add.trans_eq (prime_window_sup_comparison ha hb ℓ)⟩

theorem Num_100.log_quadratic_bound (ha : a.Num_100) (hb : b.Num_100) : (a ⊓ b).Num_100 :=
  ⟨generated_sublattice_inf ha.word hb.word,
    fun ℓ => (inf_le_inf (ha.le ℓ) (hb.le ℓ)).trans_eq (prime_map_inf ℓ _ _).symm,
    ((ha.fin.add hb.fin).add (admissible_prime_weight_sup d ha hb)).mono fun ℓ =>
      le_add_self.trans_eq (prime_window_sup_comparison ha hb ℓ)⟩

theorem weighted_tsum_add (ha : a.Num_100) (hb : b.Num_100) {w : Nat.Primes → ℝ} {c : ℝ}
    (hw : ∀ ℓ, |w ℓ| ≤ c * Real.log ℓ) :
    ∑' ℓ, w ℓ * ((a ⊔ b).algebraic_independent_of_adjoin_eq_top ℓ).toReal + ∑' ℓ, w ℓ * ((a ⊓ b).algebraic_independent_of_adjoin_eq_top ℓ).toReal =
      ∑' ℓ, w ℓ * (a.algebraic_independent_of_adjoin_eq_top ℓ).toReal + ∑' ℓ, w ℓ * (b.algebraic_independent_of_adjoin_eq_top ℓ).toReal +
        ∑' ℓ, w ℓ * A.prime_local_discrepancy ℓ a.1 b.1 := by
  have hs := (ha.ana_100 d hb).fin
  have hi := (ha.log_quadratic_bound d hb).fin
  have hd := admissible_prime_weight_sup d ha hb
  have hd' : Summable fun ℓ => w ℓ * A.prime_local_discrepancy ℓ a.1 b.1 := hd.summable_weighted_prime_measure hw
  refine ((hs.summable_weighted_prime_measure hw).hasSum.add (hi.summable_weighted_prime_measure hw).hasSum).unique ?_
  convert ((ha.fin.summable_weighted_prime_measure hw).hasSum.add (hb.fin.summable_weighted_prime_measure hw).hasSum).add hd'.hasSum
    using 1
  funext ℓ
  rw [← mul_add, ← ENNReal.toReal_add (hs.valuation_subring_ne_top ℓ) (hi.valuation_subring_ne_top ℓ), prime_window_sup_comparison ha hb ℓ,
    ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨ha.fin.valuation_subring_ne_top ℓ, hb.fin.valuation_subring_ne_top ℓ⟩) (hd.valuation_subring_ne_top ℓ),
    ENNReal.toReal_add (ha.fin.valuation_subring_ne_top ℓ) (hb.fin.valuation_subring_ne_top ℓ), prime_local_discrepancy]
  ring
end threshold_vanishing_and_translation

variable {r : ℕ} {Y Z : ℤ → A.M.Sub Unit}

theorem transfer_coordinates_bot : transfer_coordinates (⊥ : A.M.Sub Unit) = ⊥ :=
  Prod.ext rfl (funext fun ℓ => local_image_bot ℓ)

theorem transfer_coordinates_monotone : Monotone (transfer_coordinates : A.M.Sub Unit → A.threshold_vanishing_and_translation) := fun _ _ h =>
  ⟨h, fun ℓ => (A.disjoint_average_norm_dist_bounds ℓ).mono h⟩

theorem sublattice_family_transform (hY : arithmetic_coordinate_condition.BoundedDescendingFiltration r Y) : arithmetic_coordinate_condition.BoundedDescendingFiltration r fun j => transfer_coordinates (Y j) :=
  ⟨transfer_coordinates_monotone.comp_antitone hY.anti, fun j => transfer_coordinates_monotone (hY.top j),
    fun j hj => by rw [hY.bot j hj, transfer_coordinates_bot]⟩

def indexed_subobject_measure (r : ℕ) (Y Z : ℤ → A.M.Sub Unit) (i : ℤ) : A.threshold_vanishing_and_translation :=
  arithmetic_coordinate_condition.conv r (fun j => transfer_coordinates (Y j)) (fun j => transfer_coordinates (Z j)) i

theorem indexed_measure_fst (i : ℤ) : (indexed_subobject_measure r Y Z i).1 = arithmetic_coordinate_condition.conv r Y Z i :=
  Finset.apply_sup_eq_sup_comp Prod.fst (fun _ _ => rfl) rfl

theorem intersection_average_sup_bound (i : ℤ) (ℓ : Nat.Primes) :
    (indexed_subobject_measure r Y Z i).2 ℓ = (Finset.Icc (-(r : ℤ)) r).sup fun j => A.disjoint_average_norm_dist_bounds ℓ (Y j ⊓ Z (i - j)) := by
  rw [indexed_subobject_measure, arithmetic_coordinate_condition.conv,
    Finset.apply_sup_eq_sup_comp (fun a : A.threshold_vanishing_and_translation => a.2 ℓ) (fun _ _ => rfl) rfl]
  simp only [Function.comp_def, prime_map_inf]
  rfl

theorem indexed_measure_prime_power_window (d : SubspaceDegree A) (h : ∀ j, A.GeneratedSublattice (Y j) ∧ A.GeneratedSublattice (Z j)) (i : ℤ) :
    (indexed_subobject_measure r Y Z i).Num_100 := by
  unfold indexed_subobject_measure arithmetic_coordinate_condition.conv
  exact Finset.sup_induction (by rw [← transfer_coordinates_bot]; exact threshold_vanishing_and_translation.prime_power_window_of_generated generated_sublattice_bot_1)
    (fun _ h₁ _ h₂ => h₁.ana_100 d h₂)
    fun j _ => (threshold_vanishing_and_translation.prime_power_window_of_generated (h j).1).log_quadratic_bound d (threshold_vanishing_and_translation.prime_power_window_of_generated (h (i - j)).2)

theorem generated_sublattice_sum_estimate (d : SubspaceDegree A) (hY : arithmetic_coordinate_condition.BoundedDescendingFiltration r Y) (int_109 : arithmetic_coordinate_condition.BoundedDescendingFiltration r Z) {q : ℕ}
    (hq : 2 * r ≤ 2 ^ q) (h0 : Y (-r) = Z (-r)) (h : ∀ j, A.GeneratedSublattice (Y j) ∧ A.GeneratedSublattice (Z j))
    (χ : A.M.Sub Unit → ℝ) (h₀ : χ ⊥ = 0) {w : Nat.Primes → ℝ} {c : ℝ}
    (hw : ∀ ℓ, |w ℓ| ≤ c * Real.log ℓ)
    {e : ℝ} (hχ : ∀ S S', A.GeneratedSublattice S → A.GeneratedSublattice S' →
      χ S + χ S' + ∑' ℓ, w ℓ * A.prime_local_discrepancy ℓ S S' - e ≤ χ (S ⊔ S') + χ (S ⊓ S')) :
    ∑ i ∈ Finset.Ioc (-(r : ℤ)) r, (χ (Y i) + χ (Z i)) +
        ∑ i ∈ Finset.Ioc (-(2 * r : ℤ)) (2 * r), ∑' ℓ, w ℓ * ((indexed_subobject_measure r Y Z i).algebraic_independent_of_adjoin_eq_top ℓ).toReal -
          2 ^ q * (q + 1) * e ≤
      ∑ i ∈ Finset.Ioc (-(2 * r : ℤ)) (2 * r), χ (arithmetic_coordinate_condition.conv r Y Z i) := by
  have h_loc_15613 : ∀ S, χ (transfer_coordinates S).1 - ∑' ℓ, w ℓ * ((transfer_coordinates S).algebraic_independent_of_adjoin_eq_top ℓ).toReal = χ S := fun S => by
    simp [threshold_vanishing_and_translation.residual_transfer_eq_zero]; rfl
  have key := arithmetic_coordinate_condition.sublattice_induction_estimate (sublattice_family_transform hY) (sublattice_family_transform int_109) hq (congrArg transfer_coordinates h0)
    threshold_vanishing_and_translation.Num_100 (fun j => ⟨threshold_vanishing_and_translation.prime_power_window_of_generated (h j).1, threshold_vanishing_and_translation.prime_power_window_of_generated (h j).2⟩)
    (fun _ _ ha hb => ha.ana_100 d hb) (fun _ _ ha hb => ha.log_quadratic_bound d hb)
    (fun a => χ a.1 - ∑' ℓ, w ℓ * (a.algebraic_independent_of_adjoin_eq_top ℓ).toReal) (by rw [← transfer_coordinates_bot, h_loc_15613, h₀]) e
    fun a b ha hb => by
      simp only [Prod.fst_sup, Prod.fst_inf]
      linarith [threshold_vanishing_and_translation.weighted_tsum_add d ha hb hw, hχ a.1 b.1 ha.word hb.word]
  have hc : ∀ i, arithmetic_coordinate_condition.conv r (fun j => transfer_coordinates (Y j)) (fun j => transfer_coordinates (Z j)) i = indexed_subobject_measure r Y Z i :=
    fun _ => rfl
  simp only [h_loc_15613, Finset.sum_sub_distrib, hc, indexed_measure_fst] at key
  linarith

end DenseRationalPlaceSystem
end Ari_102
