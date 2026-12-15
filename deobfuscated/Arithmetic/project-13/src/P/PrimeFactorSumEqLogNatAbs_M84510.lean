import P.LogWeightedCauchySchwarz_M62652

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.EquivariantRadialContraction.CompleteStrictRank
open Ari_102 NumberField w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.NumberFieldPrimeSets w_arith.AllDegreesForm_1.EquivariantRadialContraction

namespace number_field_measure_hypothesis

theorem average_bounds_sup (A : MaskedCoefficientBounds) (ℓ : Nat.Primes) (U U' : A.M.Sub Unit) :
    A.B.local_matrix_error ℓ (Matrix.fromCols (1 : Matrix Unit Unit ℤ) 1) (U.sum_index_submodule U') =
      (A.exi_101 ℓ).T.rel (A.B.disjoint_average_norm_dist_bounds ℓ (U ⊔ U')) (A.B.disjoint_average_norm_dist_bounds ℓ U ⊔ A.B.disjoint_average_norm_dist_bounds ℓ U') := by
  have cast : cast_int_matrix A.F (Matrix.fromCols (1 : Matrix Unit Unit ℤ) (1 : Matrix Unit Unit ℤ)) =
      Matrix.fromCols 1 1 := by
    ext i (j | j) <;> simp
  simp only [PrimeLocalModels.local_matrix_error, cast, A.B.prime_comparison_eq, int_102.Sub.map_sum_index_from_cols, int_102.Sub.map_one_1]

theorem sum_projection_measure_finite (A : MaskedCoefficientBounds) {U U' : A.M.Sub Unit} (hU : A.GeneratedSublattice U) (hU' : A.GeneratedSublattice U') :
    A.B.matrix_subspace_measure (Matrix.fromCols (1 : Matrix Unit Unit ℤ) 1) (U.sum_index_submodule U') ≠ ∞ :=
  A.dg.summable _ _ (int_102.GeneratedSublattice.sum_index_submodule hU hU')

theorem finite_of_log_weighted_tsum_ne_top {f : Nat.Primes → ℝ≥0∞}
    (h : ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * f ℓ ≠ ∞)
    (ℓ : Nat.Primes) :
    f ℓ ≠ ∞ := by
  have hℓ : ENNReal.ofReal (Real.log ℓ) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (Real.log_pos (by exact_mod_cast ℓ.2.one_lt))).ne'
  intro htop
  exact ENNReal.ne_top_of_tsum_ne_top h ℓ (by rw [htop, ENNReal.mul_top hℓ])

theorem summable_log_weighted_to_real {f : Nat.Primes → ℝ≥0∞}
    (h : ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * f ℓ ≠ ∞) :
    Summable fun ℓ : Nat.Primes => Real.log ℓ * (f ℓ).toReal := by
  refine (ENNReal.summable_toReal h).congr fun ℓ => ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.log_natCast_nonneg _)]

end number_field_measure_hypothesis

open number_field_measure_hypothesis in
theorem number_field_measure_theorem : number_field_measure_hypothesis := by
  intro A U U' hU hU'
  have h := sum_projection_measure_finite A hU hU'
  simp only [PrimeLocalModels.matrix_subspace_measure, average_bounds_sup] at h
  exact ⟨finite_of_log_weighted_tsum_ne_top h, summable_log_weighted_to_real h⟩

end w_arith.AllDegreesForm_1.EquivariantRadialContraction.CompleteStrictRank

end

end

section

open scoped BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.EquivariantRadialContraction.CompleteStrictRank
open Ari_102 NumberField w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.NumberFieldPrimeSets w_arith.AllDegreesForm_1.EquivariantRadialContraction

theorem prime_set_of_measure_condition (h : number_field_measure_hypothesis) : number_field_prime_condition_71 := by
  intro A q U U' s hU hU' hq
  have hsum := (h A U U' hU hU').2
  have hle : ∑ ℓ ∈ insert q s, Real.log ℓ * A.B.prime_local_discrepancy ℓ U U' ≤
      ∑' ℓ : Nat.Primes, Real.log ℓ * A.B.prime_local_discrepancy ℓ U U' :=
    hsum.sum_le_tsum _ fun ℓ _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  rw [Finset.sum_insert hq] at hle
  unfold PrimeLocalModels.prime_local_pairing PrimeLocalModels.exists_padic_embedding
  linarith

end w_arith.AllDegreesForm_1.EquivariantRadialContraction.CompleteStrictRank

end

end

section

open scoped ENNReal
noncomputable section
namespace w_arith.AllDegreesForm_1.EquivariantRadialContraction.CompleteStrictRank
open Ari_102

namespace has_finite_prime_support

theorem relative_rank_decomposition {T : Closed_1} {ι : Type} [Fintype ι] {X Y : T.Sub ι} (le : Y ≤ X)
    (W : T.Sub ι) :
    T.rel X W = T.rel X (Y ⊔ W) + T.rel Y W := by
  rw [← T.rel_sup_right_1 X W, T.rel_add (le_sup_right : W ≤ Y ⊔ W) (sup_le_sup_right le W),
      T.rel_sup_right_1 Y W,
    sup_comm X W, T.rel_sup_left_of_le (le_sup_right : W ≤ Y ⊔ W) X]

end has_finite_prime_support

theorem finite_prime_support : has_finite_prime_support := by
  intro A ℓ a U U' ha
  have hY : A.B.disjoint_average_norm_dist_bounds ℓ (U ⊓ U') ≤ A.B.disjoint_average_norm_dist_bounds ℓ U := (A.B.disjoint_average_norm_dist_bounds ℓ).mono inf_le_left
  have hY' : A.B.disjoint_average_norm_dist_bounds ℓ (U ⊓ U') ≤ A.B.disjoint_average_norm_dist_bounds ℓ U' := (A.B.disjoint_average_norm_dist_bounds ℓ).mono inf_le_right
  have split := has_finite_prime_support.relative_rank_decomposition hY
      (A.B.op ℓ (Matrix.of fun _ _ : Unit => a) (A.exi_101 ℓ).T.o)
  rw [A.B.scalar_test_bound ℓ a U ha, A.B.scalar_test_bound ℓ a _ ha] at split
  have finite : (A.exi_101 ℓ).T.rel (A.B.disjoint_average_norm_dist_bounds ℓ U)
      (A.B.disjoint_average_norm_dist_bounds ℓ (U ⊓ U') ⊔ A.B.op ℓ (Matrix.of fun _ _ : Unit => a) (A.exi_101 ℓ).T.o) ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (split ▸ le_self_add)
  have nonneg : 0 ≤ (padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ A.F :=
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have real := congrArg ENNReal.toReal split
  rw [ENNReal.toReal_add finite ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (mul_nonneg nonneg (Fin_101.subspace_measure_nonneg_1 _)),
    ENNReal.toReal_ofReal (mul_nonneg nonneg (Fin_101.subspace_measure_nonneg_1 _))] at real
  calc A.B.prime_submodule_distance ℓ a U U'
      ≤ ((A.exi_101 ℓ).T.rel (A.B.disjoint_average_norm_dist_bounds ℓ U)
          (A.B.disjoint_average_norm_dist_bounds ℓ (U ⊓ U') ⊔ A.B.op ℓ (Matrix.of fun _ _ : Unit => a) (A.exi_101 ℓ).T.o)).toReal :=
        ENNReal.toReal_mono finite ((A.exi_101 ℓ).T.rel_antitone_right_1 _ (sup_le_sup_right hY' _))
    _ = (padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ A.F * Con_101.rel U U' := by
        rw [Con_101.rel, Fin_101.val_eq_ratio_multiplier, Fin_101.val_eq_ratio_multiplier, mul_sub]
        linarith

end w_arith.AllDegreesForm_1.EquivariantRadialContraction.CompleteStrictRank

end

end

section

open scoped ENNReal
noncomputable section
namespace w_arith.AllDegreesForm_1.EquivariantRadialContraction.CompleteStrictRank
open Ari_102 NumberField w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.NumberFieldPrimeSets w_arith.AllDegreesForm_1.EquivariantRadialContraction

namespace is_unramified_prime

theorem to_real_le_add_three {a b c e : ℝ≥0∞} (h : a ≤ b + c + e) (hb : b ≠ ∞) (hc : c ≠ ∞)
    (he : e ≠ ∞) :
    a.toReal ≤ b.toReal + c.toReal + e.toReal := by
  rw [← ENNReal.toReal_add hb hc]
  exact ENNReal.toReal_le_add h (ENNReal.add_ne_top.2 ⟨hb, hc⟩) he

theorem prime_operator_sup_bound {A₀ : DenseRationalPlaceSystem} {F : Type} [Field F] [NumberField F] (B : PrimeLocalModels A₀ F)
    (ℓ : Nat.Primes) {a : 𝓞 F} (ha : a ≠ 0) (U V : B.M.Sub Unit) :
    (B.pl ℓ).T.rel (B.disjoint_average_norm_dist_bounds ℓ U) (B.disjoint_average_norm_dist_bounds ℓ V ⊔ B.op ℓ (Matrix.of fun _ _ : Unit => a)
        (B.pl ℓ).T.o) ≠ ⊤ := by
  refine ne_top_of_le_ne_top ?_ (MatrixSubspaces_1.rel_antitone_right_1 _ _ le_sup_right)
  rw [B.scalar_test_bound ℓ a U ha]
  exact ENNReal.ofReal_ne_top

end is_unramified_prime

open is_unramified_prime in
theorem unramified_of_measure_condition : number_field_measure_hypothesis → is_unramified_prime := by
  intro h A ℓ a U U' V ha hU hU'
  unfold PrimeLocalModels.prime_submodule_distance PrimeLocalModels.prime_local_discrepancy
  exact to_real_le_add_three (FinitePrimeBounds_1.rel_le_add_rel_sup _ _ _ _)
    (prime_operator_sup_bound A.B ℓ ha U V) (prime_operator_sup_bound A.B ℓ ha U' V)
        ((h A U U' hU hU').1 ℓ)

end w_arith.AllDegreesForm_1.EquivariantRadialContraction.CompleteStrictRank

end

end

section

open scoped ENNReal
noncomputable section
namespace w_arith.AllDegreesForm_1.EquivariantRadialContraction.CompleteStrictRank
open Ari_102 w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.NumberFieldPrimeSets

namespace is_ramified_prime
variable {T : Closed_1}

theorem rel_inf_le_add_1 (X Y Y' : T.Sub Unit) : T.rel X (Y ⊓ Y') ≤ T.rel X Y + T.rel X Y' := by
  refine (T.rel_triangle_1 X (X ⊓ Y') _).trans ?_
  rw [T.rel_inf_right, add_comm]
  exact add_le_add (T.rel_inf_le_2 X Y Y') le_rfl

theorem rel_inf_image_le {S S' B W : T.Sub Unit} (le : S ⊔ S' ≤ B) (hB : T.rel B W ≠ ∞)
    (hinf : T.rel (S ⊓ S') W ≠ ∞) (sym_101 : T.rel B W + T.rel (S ⊓ S') W =
        T.rel S W + T.rel S' W) :
    T.rel ((S ⊔ W) ⊓ (S' ⊔ W)) ((S ⊓ S') ⊔ W) ≤ T.rel B (S ⊔ S') := by
  have key := T.rel_sup_add_rel_inf (le_sup_right : W ≤ S ⊔ W) (le_sup_right : W ≤ S' ⊔ W)
  rw [sup_idem, inf_idem, T.rel_sup_right_1, T.rel_sup_right_1, ← sup_sup_distrib_right, T.rel_sup_right_1,
    T.rel_add (le_sup_right : W ≤ (S ⊓ S') ⊔ W)
      (le_inf (sup_le_sup_right inf_le_left W) (sup_le_sup_right inf_le_right W)),
    T.rel_sup_right_1, ← sym_101, ← add_assoc, ENNReal.add_left_inj hinf] at key
  have fin : T.rel (S ⊔ S') W ≠ ∞ := ne_top_of_le_ne_top hB (T.rel_monotone_left le W)
  have exi_200 := T.rel_triangle_1 B (S ⊔ S') W
  rw [key, add_comm] at exi_200
  exact (ENNReal.add_le_add_iff_right fin).1 exi_200

end is_ramified_prime

open is_ramified_prime in
theorem ramified_of_measure_condition (hb : prime_indexed_map_preserves_inf) (h : number_field_measure_hypothesis) : is_ramified_prime := by
  intro A ℓ a U U' V ha hU hU'
  have scalar := fun S => A.B.scalar_test_bound ℓ a S ha
  have nonneg : ∀ S : A.M.Sub Unit, 0 ≤ (padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ
      A.F * Fin_101.eta_100 S :=
    fun S => mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Fin_101.subspace_measure_nonneg_1 S)
  have sym_101 : (A.B.pl ℓ).T.rel (A.B.disjoint_average_norm_dist_bounds ℓ (U ⊔ U'))
      (A.B.op ℓ (Matrix.of fun _ _ : Unit => a) (A.B.pl ℓ).T.o) +
      (A.B.pl ℓ).T.rel (A.B.disjoint_average_norm_dist_bounds ℓ U ⊓ A.B.disjoint_average_norm_dist_bounds ℓ U')
          (A.B.op ℓ (Matrix.of fun _ _ : Unit => a) (A.B.pl ℓ).T.o) =
      (A.B.pl ℓ).T.rel (A.B.disjoint_average_norm_dist_bounds ℓ U) (A.B.op ℓ (Matrix.of fun _ _ : Unit => a) (A.B.pl ℓ).T.o) +
      (A.B.pl ℓ).T.rel (A.B.disjoint_average_norm_dist_bounds ℓ U') (A.B.op ℓ (Matrix.of fun _ _ : Unit => a)
          (A.B.pl ℓ).T.o) := by
    rw [← hb A ℓ U U', scalar, scalar, scalar, scalar, ← ENNReal.ofReal_add (nonneg _) (nonneg _),
      ← ENNReal.ofReal_add (nonneg _) (nonneg _), ← mul_add, ← mul_add, Fin_101.weight_sup_add_weight_inf]
  have h_loc_17563 : ∀ S : A.M.Sub Unit, ∀ Y, (A.B.pl ℓ).T.rel (A.B.disjoint_average_norm_dist_bounds ℓ S)
      (Y ⊔ A.B.op ℓ (Matrix.of fun _ _ : Unit => a) (A.B.pl ℓ).T.o) ≠ ∞ := fun S Y =>
    ne_top_of_le_ne_top (by rw [scalar]; exact ENNReal.ofReal_ne_top)
        ((A.B.pl ℓ).T.rel_antitone_right_1 _ le_sup_right)
  have bound := (((A.B.pl ℓ).T.rel_triangle_1 (A.B.disjoint_average_norm_dist_bounds ℓ V)
      ((A.B.disjoint_average_norm_dist_bounds ℓ U ⊔ A.B.op ℓ (Matrix.of fun _ _ : Unit => a) (A.B.pl ℓ).T.o) ⊓
        (A.B.disjoint_average_norm_dist_bounds ℓ U' ⊔ A.B.op ℓ (Matrix.of fun _ _ : Unit => a) (A.B.pl ℓ).T.o)) _).trans
    (add_le_add (rel_inf_le_add_1 _ _ _) (rel_inf_image_le ((A.B.disjoint_average_norm_dist_bounds ℓ).monotone.le_map_sup U U')
      (by rw [scalar]; exact ENNReal.ofReal_ne_top)
      (by rw [← hb A ℓ U U', scalar]; exact ENNReal.ofReal_ne_top) sym_101)))
  rw [← hb A ℓ U U'] at bound
  unfold PrimeLocalModels.prime_submodule_distance PrimeLocalModels.prime_local_discrepancy
  rw [← ENNReal.toReal_add (h_loc_17563 _ _) (h_loc_17563 _ _),
      ← ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨h_loc_17563 _ _, h_loc_17563 _ _⟩)
    ((h A U U' hU hU').1 ℓ)]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2
      ⟨ENNReal.add_ne_top.2 ⟨h_loc_17563 _ _, h_loc_17563 _ _⟩, (h A U U' hU hU').1 ℓ⟩)
    bound

end w_arith.AllDegreesForm_1.EquivariantRadialContraction.CompleteStrictRank

end

end

section

open scoped ENNReal
noncomputable section
namespace w_arith.AllDegreesForm_1.EquivariantRadialContraction.CompleteStrictRank
open Ari_102 w_arith.AllDegreesForm_1

namespace has_good_reduction_1

private theorem relative_rank_decomposition {T : Closed_1} {B S' : T.Sub Unit} (le : S' ≤ B) (W : T.Sub Unit) :
    T.rel B W = T.rel B (S' ⊔ W) + T.rel S' W := by
  rw [← T.rel_sup_right_1 B, T.rel_add (le_sup_right : W ≤ S' ⊔ W) (sup_le_sup_right le _),
      T.rel_sup_right_1, sup_comm B,
    T.rel_sup_left_of_le le_sup_right]

private theorem of_real_sub_le_rel {T : Closed_1} {B S S' W : T.Sub Unit} (le : S' ≤ B) {c x y : ℝ}
    (hc : 0 ≤ c) (hy : 0 ≤ y)
    (hB : T.rel B W = ENNReal.ofReal (c * x)) (hS' : T.rel S' W = ENNReal.ofReal (c * y)) :
    ENNReal.ofReal (c * (x - y)) ≤ T.rel S (S' ⊔ W) + T.rel B (S ⊔ S') := by
  have split := relative_rank_decomposition le W
  rw [hB, hS'] at split
  rw [mul_sub, ENNReal.ofReal_sub _ (mul_nonneg hc hy), split,
      ENNReal.add_sub_cancel_right ENNReal.ofReal_ne_top]
  have zero : T.rel S' (S' ⊔ W) = 0 := T.ree_100 le_sup_left
  simpa only [zero, add_zero] using FinitePrimeBounds_1.rel_le_add_rel_sup B S S' (S' ⊔ W)

end has_good_reduction_1

open has_good_reduction_1 in
theorem good_reduction_of_measure (h : number_field_measure_hypothesis) : has_good_reduction_1 := by
  intro A ℓ a U U' ha hU hU'
  set T := (A.B.pl ℓ).T
  set W := A.B.op ℓ (Matrix.of fun _ _ : Unit => a) T.o
  set c : ℝ := (padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ A.F
  have hc : 0 ≤ c := by positivity
  have le : A.B.disjoint_average_norm_dist_bounds ℓ U' ≤ A.B.disjoint_average_norm_dist_bounds ℓ (U ⊔ U') := (A.B.disjoint_average_norm_dist_bounds ℓ).monotone le_sup_right
  have h_le_4889 : A.B.disjoint_average_norm_dist_bounds ℓ U ≤ A.B.disjoint_average_norm_dist_bounds ℓ (U ⊔ U') := (A.B.disjoint_average_norm_dist_bounds ℓ).monotone le_sup_left
  have key := of_real_sub_le_rel (S := A.B.disjoint_average_norm_dist_bounds ℓ U) le hc (Fin_101.subspace_measure_nonneg_1 U')
      (A.B.scalar_test_bound ℓ a (U ⊔ U') ha)
    (A.B.scalar_test_bound ℓ a U' ha)
  have h_ne_65 : T.rel (A.B.disjoint_average_norm_dist_bounds ℓ (U ⊔ U')) (A.B.disjoint_average_norm_dist_bounds ℓ U ⊔ A.B.disjoint_average_norm_dist_bounds ℓ U') ≠ ∞ := (h A U U' hU hU').1 ℓ
  have h_ne_22 : T.rel (A.B.disjoint_average_norm_dist_bounds ℓ U) (A.B.disjoint_average_norm_dist_bounds ℓ U' ⊔ W) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ ((T.rel_monotone_left h_le_4889 _).trans (T.rel_antitone_right_1 _ le_sup_right))
    exact (A.B.scalar_test_bound ℓ a (U ⊔ U') ha).trans_ne ENNReal.ofReal_ne_top
  rw [ENNReal.ofReal_le_iff_le_toReal (ENNReal.add_ne_top.2 ⟨h_ne_22, h_ne_65⟩),
    ENNReal.toReal_add h_ne_22 h_ne_65] at key
  rw [Con_101.rel_eq_val_sup_sub, Fin_101.val_eq_ratio_multiplier, Fin_101.val_eq_ratio_multiplier]
  exact key

end w_arith.AllDegreesForm_1.EquivariantRadialContraction.CompleteStrictRank

end

end

section

open scoped BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.EquivariantRadialContraction.CompleteStrictRank
open Ari_102 NumberField w_arith.AllDegreesForm_1

namespace measure_prime_ideal_bound

theorem prime_log_valuation_sum (n : ℕ) :
    Real.log n = ∑ ℓ ∈ number_field_zeta_condition.ResidueDerivationData.ultrametric_theta_torsion_criterion n, Real.log ℓ * (padicValNat ℓ n : ℝ) := by
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]
  have h := Finset.sum_subtype_of_mem (fun p : ℕ => Real.log p * (padicValNat p n : ℝ))
    fun p (hp : p ∈ n.primeFactors) => Nat.prime_of_mem_primeFactors hp
  refine Eq.trans (Finset.sum_congr rfl fun p hp => ?_) h.symm
  rw [Nat.factorization_def n (Nat.prime_of_mem_primeFactors hp), mul_comm]

theorem padic_val_int_eq_nat_abs (p : ℕ) (z : ℤ) : padicValInt p z = padicValNat p z.natAbs := rfl

theorem prime_factor_sum_eq_log_nat_abs {z : ℤ} (hz : z ≠ 0) : derivation_finset_prod z = Real.log z.natAbs := by
  have h1 : (1 : ℝ) ≤ |(z : ℝ)| := by exact_mod_cast Int.one_le_abs hz
  simp only [derivation_finset_prod, max_eq_right h1, Nat.cast_natAbs, Int.cast_abs]

end measure_prime_ideal_bound

open measure_prime_ideal_bound in
theorem finite_prime_weight : measure_prime_ideal_bound := by
  intro F _ _ q a ha
  have hz : Algebra.norm ℤ a ≠ 0 := Algebra.norm_ne_zero_iff.mpr ha
  have hn : (Algebra.norm ℤ a).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hz
  have exh_100 : log_residue_norm a = ∑ ℓ ∈ number_field_zeta_condition.ResidueDerivationData.ultrametric_theta_torsion_criterion (Algebra.norm ℤ a).natAbs,
      Real.log ℓ * ((padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ F) := by
    rw [log_residue_norm, prime_factor_sum_eq_log_nat_abs hz, prime_log_valuation_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [padic_val_int_eq_nat_abs, mul_div_assoc]
  refine ⟨exh_100, ?_⟩
  rw [prime_integral_weight, exh_100]
  by_cases hq : q ∈ number_field_zeta_condition.ResidueDerivationData.ultrametric_theta_torsion_criterion (Algebra.norm ℤ a).natAbs
  · rw [Finset.sum_erase_eq_sub hq, mul_comm]
  · have wed_100 : padicValInt q (Algebra.norm ℤ a) = 0 := by
      rw [padic_val_int_eq_nat_abs]
      refine padicValNat.eq_zero_of_not_dvd fun hd => hq ?_
      refine Finset.mem_subtype.mpr ?_
      exact Nat.mem_primeFactors.mpr ⟨q.2, hd, hn⟩
    rw [Finset.erase_eq_of_notMem hq, wed_100]
    simp

end w_arith.AllDegreesForm_1.EquivariantRadialContraction.CompleteStrictRank

end

end

section

open scoped BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.EquivariantRadialContraction.CompleteStrictRank
open Ari_102 NumberField w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.NumberFieldPrimeSets w_arith.AllDegreesForm_1.EquivariantRadialContraction

namespace local_prime_bounds

theorem weight_nonneg_of_depth_bound {F : Type} [Field F] [NumberField F] (ℓ : Nat.Primes) (a : 𝓞 F) :
    0 ≤ Real.log ℓ * ((padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ F) :=
  mul_nonneg (Real.log_natCast_nonneg _) (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

end local_prime_bounds

open local_prime_bounds in
theorem local_prime_estimates : local_prime_bounds := by
  intro le valuation_implication A q a U U' ha
  have hsum := (valuation_implication A.F q a ha).1
  have hrel : 0 ≤ Con_101.rel U U' := Con_101.rel_nonneg U U'
  refine ⟨?_, ?_⟩
  · unfold PrimeLocalModels.prime_pair_weight_2
    exact Finset.sum_nonneg fun ℓ _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  · rw [hsum, Finset.sum_mul]
    unfold PrimeLocalModels.prime_pair_weight_2
    calc _ ≤ ∑ ℓ ∈ (number_field_zeta_condition.ResidueDerivationData.ultrametric_theta_torsion_criterion (Algebra.norm ℤ a).natAbs).erase q,
            Real.log ℓ * ((padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ A.F) *
                Con_101.rel U U' := by
          refine Finset.sum_le_sum fun ℓ _ => ?_
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (le A ℓ a U U' ha) (Real.log_natCast_nonneg _)
      _ ≤ _ := by
          convert Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset q _)
            (fun ℓ _ _ => mul_nonneg (weight_nonneg_of_depth_bound ℓ a) hrel)

end w_arith.AllDegreesForm_1.EquivariantRadialContraction.CompleteStrictRank

end

end
