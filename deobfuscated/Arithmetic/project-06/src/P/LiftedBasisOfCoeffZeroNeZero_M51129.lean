import P.ResidueEntropyDistBound_M99098
import P.ExistsCoefficientLevelEstimate_M73608

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.ExactFibreBounds.Fra_100
open Ari_102 Ari_102.number_field_zeta_condition MetricCone w_arith.AllDegreesForm_1
open Ari_102.Pri_101 (RelatedMatrixImages SquareCornerBounds induced_element_map)

namespace residue_entropy_dist_bound

variable {p : ℕ} [Fact p.Prime]

theorem dist_smul_automorphism {L : Type*} [CompleteValuedLattice L] (e : Ari_102.Pri_101.lattice_automorphism_subgroup L) (x y : Mri_100 L) :
    dist (e • x) (e • y) = dist x y :=
  Mri_100.dist_ultraproduct_transfer_1 _ _ _ (Ari_102.Pri_101.lattice_automorphism_subgroup.bilinear_form_smul_invariant e x y)

def integer_relation_row {A B : Type} [DecidableEq A] [DecidableEq B] (b : B) (l : A) (d : ℤ) : Matrix Unit (A ⊕ B) ℤ :=
  Matrix.of fun _ x => (Pi.single (Sum.inr b) 1 : A ⊕ B → ℤ) x + d * (Pi.single (Sum.inl l) 1 : A ⊕ B → ℤ) x

theorem sum_integer_relation_row {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] {q : ℕ} (b : B) (l : A) (d : ℤ)
    (Y : A ⊕ B → ZMod q) (u : Unit) :
    ∑ x, ((integer_relation_row b l d u x : ℤ) : ZMod q) * Y x = Y (Sum.inr b) + d * Y (Sum.inl l) := by
  simp [integer_relation_row, add_mul, Finset.sum_add_distrib, Pi.single_apply]

theorem uniformization_add_int_mul {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] {q : ℕ} [NeZero q]
    {Y : A ⊕ B → characteristic_locus → ZMod q} (hY : siegel_uniformization_1 fun ω α => Y α ω) (b : B) (l : A) (d : ℤ) :
    siegel_uniformization_1 fun ω => Y (Sum.inr b) ω + d * Y (Sum.inl l) ω := by
  let f : (A ⊕ B → ZMod q) →+ ZMod q :=
    { toFun := fun g => g (Sum.inr b) + d * g (Sum.inl l), map_zero' := by simp,
      map_add' := fun _ _ => by simp only [Pi.add_apply]; ring }
  have hf : Function.Surjective f := fun x => ⟨Pi.single (Sum.inr b) x, by simp [f]⟩
  exact hY.comp (PrimeLocalAnalysis.prime_condition_of_surjective f hf)

theorem siegel_uniformization_const {q : ℕ} [NeZero q] {E : characteristic_locus → ZMod q} (hE : siegel_uniformization_1 E) : siegel_uniformization_1 fun ω (_ : Unit) => E ω := by
  let f : ZMod q →+ (Unit → ZMod q) :=
    { toFun := fun x _ => x, map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hf : Function.Surjective f := fun g => ⟨g (), funext fun _ => rfl⟩
  exact hE.comp (PrimeLocalAnalysis.prime_condition_of_surjective f hf)

theorem lifted_basis_of_coeff_zero_ne_zero {C : Type} (w : Matrix Unit C (witt_vector_ring p)) (x : C) (h : (w () x).coeff 0 ≠ 0) : IntegralDifferentialBasis w := by
  refine linearIndependent_unique_iff.2 fun e => h ?_
  exact congrFun e x

theorem residue_family_relation {W : PrimeLocalAnalysis.prime_measure_space_2 p} [NeZero p] {n : ℕ} {ζ : IndependentSum W n} {ξ : local_measure_index W n} {κ : ℝ}
    (rule : SumPullbackCompatibility ζ ξ κ) {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {Y : A ⊕ B → characteristic_locus → ZMod (p ^ n)} (hY : siegel_uniformization_1 fun ω α => Y α ω) (b : B) (l : A) (d : ℤ) (a : Unit × Fin n → ℝ≥0) :
    ξ Y ((integer_relation_row b l d).map (Int.cast : ℤ → witt_vector_ring p)) a =
      ζ (fun _ : Unit => fun ω => Y (Sum.inr b) ω + d * Y (Sum.inl l) ω) a := by
  have hU := siegel_uniformization_const (uniformization_add_int_mul hY b l d)
  have e : (fun (u : Unit) ω => ∑ x, ((integer_relation_row b l d u x : ℤ) : ZMod (p ^ n)) * Y x ω) =
      fun _ ω => Y (Sum.inr b) ω + d * Y (Sum.inl l) ω :=
    funext fun u => funext fun ω => sum_integer_relation_row b l d (fun x => Y x ω) u
  have pull := rule.pull Y (integer_relation_row b l d) (1 : Matrix Unit Unit (witt_vector_ring p)) a hY
    (by simpa only [sum_integer_relation_row] using hU)
    (lifted_basis_of_coeff_zero_ne_zero _ () (by simp))
  rw [e, Matrix.one_mul, rule.base _ a hU] at pull
  exact pull.symm

theorem entropy_sub_le {q : ℕ} {U X X' : characteristic_locus → ZMod q} (hX : PrimeLocalAnalysis.Loc X) (hX' : PrimeLocalAnalysis.Loc X') (d : ℤ) :
    PrimeLocalAnalysis.H (fun ω => (U ω + d * X ω) - (U ω + d * X' ω)) ≤ PrimeLocalAnalysis.H fun ω => X ω - X' ω := by
  have e : (fun ω => (U ω + d * X ω) - (U ω + d * X' ω)) = fun ω => (d : ZMod q) * (X ω - X' ω) :=
    funext fun ω => by ring
  rw [e]
  exact PrimeLocalAnalysis.entropy_le_of_observable ((hX.exi_114 hX').smooth_curve_pair_function fun ω ω' h => congrArg (fun x => x.1 - x.2) h)
    fun ω ω' h => congrArg (fun x => (d : ZMod q) * x) h

theorem residue_family_comparison_2 {W : PrimeLocalAnalysis.prime_measure_space_2 p} [NeZero p] {n : ℕ} {ζ : IndependentSum W n} {ξ : local_measure_index W n} {κ κ₁ : ℝ}
    {l : ℝ≥0} (rule : SumPullbackCompatibility ζ ξ κ) (hz : IndependentSumAdditivity ζ κ κ₁ l) {A B : Type} [Fintype A] [DecidableEq A] [Fintype B]
    [DecidableEq B] {Z Z' : A → characteristic_locus → ZMod (p ^ n)} {V : B → characteristic_locus → ZMod (p ^ n)}
    (hY : siegel_uniformization_1 fun ω α => Sum.elim Z V α ω) (hY' : siegel_uniformization_1 fun ω α => Sum.elim Z' V α ω) (b : B) (k : A) (d : ℤ)
    (j : Fin n) :
    dist (ξ (Sum.elim Z V) ((integer_relation_row b k d).map (Int.cast : ℤ → witt_vector_ring p)) (Pi.single ((), j) 1))
        (ξ (Sum.elim Z' V) ((integer_relation_row b k d).map (Int.cast : ℤ → witt_vector_ring p)) (Pi.single ((), j) 1)) ≤
      4 * l * √(PrimeLocalAnalysis.H fun ω => Z k ω - Z' k ω) := by
  rw [residue_family_relation rule hY, residue_family_relation rule hY']
  refine (hz.mod _ _ _ (uniformization_add_int_mul hY b k d) (uniformization_add_int_mul hY' b k d)).trans ?_
  have int_109 : PrimeLocalAnalysis.Loc fun ω => Z k ω := hY.1.smooth_curve_pair_function fun ω ω' e => congrFun e (Sum.inl k)
  have hZ' : PrimeLocalAnalysis.Loc fun ω => Z' k ω := hY'.1.smooth_curve_pair_function fun ω ω' e => congrFun e (Sum.inl k)
  have hH := entropy_sub_le (U := V b) int_109 hZ' d
  have hs : ∑ i, (Pi.single ((), j) 1 : Unit × Fin n → ℝ≥0) ((), i) = 1 := by simp [Pi.single_apply]
  simp only [Sum.elim_inr, Sum.elim_inl, hs, NNReal.coe_one, mul_one]
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hH) (by positivity)

theorem integer_relation_row_cast {A B : Type} [DecidableEq A] [DecidableEq B] (b : B) (k : A) (c : ℕ) :
    witt_coordinate_row_1 b k c (0 : PrimeLocalAnalysis.padic_matrix_set_transform p) = (integer_relation_row b k 0).map (Int.cast : ℤ → witt_vector_ring p) := by
  ext u x
  rcases x with x | x <;> simp [witt_coordinate_row_1, integer_relation_row, Pi.single_apply]

theorem matrix_eq_teichmuller_entries {A B : Type} [DecidableEq A] [DecidableEq B] (b : B) (k : A) (c : ℕ)
    (t : (PrimeLocalAnalysis.padic_matrix_set_transform p)ˣ) :
    scale_witt_column (Sum.inr b) t (witt_coordinate_row_1 b k c (t : PrimeLocalAnalysis.padic_matrix_set_transform p)) = Matrix.of fun u x =>
      WittVector.teichmuller p (t : PrimeLocalAnalysis.padic_matrix_set_transform p) * (integer_relation_row b k ((p : ℤ) ^ c)).map (Int.cast : ℤ → witt_vector_ring p) u x := by
  ext u x
  rcases x with x | x <;> simp [witt_coordinate_row_1, integer_relation_row, scale_witt_column, Pi.single_apply] <;> split_ifs <;> simp [mul_comm]

end residue_entropy_dist_bound

open residue_entropy_dist_bound finite_matrix_condition in
theorem residue_entropy_distance_bound : residue_entropy_dist_bound := by
  intro h_loc_4797 p _ _ W n ζ ξ κ _ _ _ _ rule κ₁ l hz A B _ _ _ _ Z Z' V hY hY' h_loc_20120 b k c t j
  by_cases ht : t = 0
  · subst ht
    rw [integer_relation_row_cast]
    exact residue_family_comparison_2 rule hz hY hY' b k 0 j
  set local_condition_of_not_dvd : (PrimeLocalAnalysis.padic_matrix_set_transform p)ˣ := Units.mk0 t ht
  set r := (integer_relation_row b k ((p : ℤ) ^ c)).map (Int.cast : ℤ → witt_vector_ring p)
  set a : Unit × Fin n → ℝ≥0 := Pi.single ((), j) 1
  obtain ⟨N, hN, hN'⟩ := h_loc_20120 b
  have h_loc_17243 : IntegralDifferentialBasis (witt_coordinate_row_1 b k c t) := lifted_basis_of_coeff_zero_ne_zero _ (Sum.inr b) (by simp [witt_coordinate_row_1])
  have height_bihomogeneous_le : IntegralDifferentialBasis r := lifted_basis_of_coeff_zero_ne_zero _ (Sum.inr b) (by simp [r, integer_relation_row])
  have hu : ∀ _ : Unit, IsUnit (WittVector.teichmuller p t) := fun _ => local_condition_of_not_dvd.isUnit.map (WittVector.teichmuller p)
  have scale : ∀ {Y : A ⊕ B → characteristic_locus → ZMod (p ^ n)}, (siegel_uniformization_1 fun ω α => Y α ω) →
      ξ Y (scale_witt_column (Sum.inr b) local_condition_of_not_dvd (witt_coordinate_row_1 b k c t)) a = ξ Y r a := fun hY => by
    rw [show t = (local_condition_of_not_dvd : PrimeLocalAnalysis.padic_matrix_set_transform p) from rfl, matrix_eq_teichmuller_entries]
    exact rule.unit _ _ _ _ hY height_bihomogeneous_le hu
  set T := fun D => Ari_102.Pri_101.unit_action_hom (N.tor p D (transform_padic_unit D local_condition_of_not_dvd))
  have tendsto_abs_eval_sub : ∀ {Y : A ⊕ B → characteristic_locus → ZMod (p ^ n)}, (siegel_uniformization_1 fun ω α => Y α ω) →
      level_set_compatibility ζ ξ Y (Sum.inr b) N →
        ∃ e : ℝ, ∀ᶠ D in atTop, SquareCornerBounds (T D • ξ Y (witt_coordinate_row_1 b k c t) a) (ξ Y r a) (e / (p : ℝ) ^ D) :=
    fun hY hN => by
      rw [← scale hY]
      exact hN.2 (witt_coordinate_row_1 b k c t) a local_condition_of_not_dvd h_loc_17243
  obtain ⟨c₁, h₁⟩ := tendsto_abs_eval_sub hY hN
  obtain ⟨c₂, h₂⟩ := tendsto_abs_eval_sub hY' hN'
  have h_loc_15396 : ∀ (y y' : W.M.F) (e : ℝ), 0 ≤ e → SquareCornerBounds y y' e → dist y y' ≤ e :=
    fun y y' e he h => (h_loc_4797 p W.M fun _ => y).2.2 y y' e W.mass he h
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨D, h_le_6526, h_loc_679, h_le_429, h_arg_3139⟩ := (h₁.and (h₂.and ((eventually_div_pow_le (p := p) c₁ (half_pos hε)).and
    (eventually_div_pow_le (p := p) c₂ (half_pos hε))))).exists
  have d₁ := h_loc_15396 _ _ _ (half_pos hε).le (h_le_6526.mono h_le_429)
  have d₂ := h_loc_15396 _ _ _ (half_pos hε).le (h_loc_679.mono h_arg_3139)
  have bound := residue_family_comparison_2 rule hz hY hY' b k ((p : ℤ) ^ c) j
  rw [← dist_smul_automorphism (T D)]
  rw [dist_comm] at d₂
  linarith [dist_triangle4 (T D • ξ (Sum.elim Z V) (witt_coordinate_row_1 b k c t) a) (ξ (Sum.elim Z V) r a) (ξ (Sum.elim Z' V) r a)
    (T D • ξ (Sum.elim Z' V) (witt_coordinate_row_1 b k c t) a)]

end w_arith.AllDegreesForm_1.ExactFibreBounds.Fra_100
