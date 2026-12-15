import P.ArithmeticAction_M01580
import P.FinrankAdjoinLeCardOfGaloisLabels_M65432
import P.WeightedIrreducibilityBounds_M89907

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace AlgebraicCoordinates_1.T
open AlgebraicCoordinates_1.K
open E291425 (base_field)
open MvPolynomial hiding funext
open Matrix
open Module (finrank)
variable {K L : Type} [Field K] [Field L] {N e e' k l m : ℕ} {X Y : Set (finite_coordinate_space K N)}

def Int_100 (φ : ℕ → ℕ) : Prop := ∃ c, ∀ e, 2 ≤ e → φ e ≤ e ^ c
namespace Int_100
variable {φ ψ : ℕ → ℕ}
theorem const (a : ℕ) : Int_100 fun _ => a := ⟨a, fun _ h => (Nat.lt_pow_self h).le⟩
theorem analytic_at_matrix_of : Int_100 fun e => e := ⟨1, fun _ _ => (pow_one _).ge⟩
theorem mul : Int_100 φ → Int_100 ψ → Int_100 fun e => φ e * ψ e := fun ⟨a, h⟩ ⟨b, h'⟩ =>
  ⟨a + b, fun e c => pow_add e a b ▸ Nat.mul_le_mul (h e c) (h' e c)⟩
theorem pow (n : ℕ) : Int_100 φ → Int_100 fun e => φ e ^ n := fun ⟨a, h⟩ =>
  ⟨a * n, fun e c => pow_mul e a n ▸ Nat.pow_le_pow_left (h e c) n⟩
theorem add : Int_100 φ → Int_100 ψ → Int_100 fun e => φ e + ψ e := fun ⟨a, h⟩ ⟨b, h'⟩ => ⟨a + b + 1, fun e c => by
  have := (h e c).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right a b))
  have := (h' e c).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_left b a))
  have := Nat.mul_le_mul_left (e ^ (a + b)) c
  rw [pow_succ]; beta_reduce; omega⟩
end Int_100

def prepend_two_weights (x : finite_coordinate_space K N) : Fin N → K := fun l => x l.succ / x 0
theorem recover_normalized_coordinates {x : finite_coordinate_space K N} (h : x 0 ≠ 0) : rational_matrix_bound_base (prepend_two_weights x) = (x 0)⁻¹ • x :=
  funext (Fin.cases (inv_mul_cancel₀ h).symm fun _ => div_eq_inv_mul _ _)
theorem map_ad_intertwining (s : K →+* L) (a : Fin N → K) : rational_matrix_bound_base (s ∘ a) = s ∘ rational_matrix_bound_base a := funext (Fin.cases (map_one s).symm fun _ => rfl)
theorem prepend_weights_comp (s : K →+* L) (x : finite_coordinate_space K N) : prepend_two_weights (s ∘ x) = s ∘ prepend_two_weights x := funext fun _ => (map_div₀ s _ _).symm
theorem prepend_two_weights_smul {c : K} (h : c ≠ 0) (x : finite_coordinate_space K N) : prepend_two_weights (c • x) = prepend_two_weights x := funext fun _ => mul_div_mul_left _ _ h
theorem rational_matrix_bound_base_ne_zero (a : Fin N → K) : rational_matrix_bound_base a ≠ 0 := fun z => one_ne_zero (congrFun z 0)
theorem exists_homogeneous_polynomial_lift [CharZero K] {A : MvPolynomial (Fin N) K} (h : A.totalDegree ≤ m) : ∃ G : EmbeddingParameters K N, G.IsHomogeneous m ∧
    (A ≠ 0 → G ≠ 0) ∧ ∀ x, x 0 ≠ 0 → eval x G = x 0 ^ m * eval (prepend_two_weights x) A := by
  have u : (∑ i ∈ Finset.range (A.totalDegree + 1), MvPolynomial.X 0 ^ (m - i) * rename Fin.succ (homogeneousComponent i A) :
      EmbeddingParameters K N).IsHomogeneous m := IsHomogeneous.sum _ _ _ fun i a => by
    have := (isHomogeneous_X_pow (R := K) (0 : Fin (N + 1)) (m - i)).mul
      ((homogeneousComponent_isHomogeneous i A).rename_isHomogeneous (f := Fin.succ))
    rwa [Nat.sub_add_cancel ((Nat.le_of_lt_succ (Finset.mem_range.1 a)).trans h)] at this
  generalize hG : (∑ i ∈ _, _ : EmbeddingParameters K N) = G at u
  have v : ∀ a, eval (rational_matrix_bound_base a) G = eval a A := fun a => by
    conv_rhs => rw [← sum_homogeneousComponent A]
    rw [← hG, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_pow, eval_X, eval_rename]
    exact (congrArg (· * _) (one_pow _)).trans (one_mul _)
  exact ⟨G, u, fun n z => n (MvPolynomial.funext fun a => by rw [← v, z, map_zero, map_zero]), fun x n => by
    rw [← v, ← eval_smul_of_homogeneous u, recover_normalized_coordinates n, smul_inv_smul₀ n]⟩
theorem uniform_criterion_of_homogeneous_ne_zero (s : K →+* L) {H : EmbeddingParameters L N} (h : H.IsHomogeneous m) (n : H ≠ 0) : uniform_polynomial_criterion m X fun x => eval (s ∘ x) H ≠ 0 := by
  obtain ⟨μ, hμ⟩ := ne_zero_iff.1 n
  obtain ⟨φ, Φ, a, -, b⟩ := exists_homogeneous_polynomial_transfer (σ := Fin (N + 1)) s hμ
  exact ⟨Φ H, m, ne_zero_iff.2 ⟨μ, (b H).1 μ ▸ a⟩, (b H).2.1 m h, le_rfl, fun x _ z w => z (by rw [(b H).2.2, w, map_zero])⟩
theorem uniform_polynomial_criterion_zero : uniform_polynomial_criterion 1 X fun x => x 0 ≠ 0 :=
  ⟨_, 1, X_ne_zero 0, isHomogeneous_X _ _, le_rfl, fun _ _ z => by simpa using z⟩
theorem uniform_criterion_normalized_nonvanishing [CharZero L] (s : K →+* L) {A : MvPolynomial (Fin N) L} (h : A.totalDegree ≤ m) (n : A ≠ 0) :
    uniform_polynomial_criterion m X fun x => x 0 ≠ 0 → eval (s ∘ prepend_two_weights x) A ≠ 0 :=
  let ⟨_, a, b, c⟩ := exists_homogeneous_polynomial_lift h
  (uniform_criterion_of_homogeneous_ne_zero s a (b n)).mono le_rfl subset_rfl fun x _ z w =>
    prepend_weights_comp s x ▸ right_ne_zero_of_mul (c (s ∘ x) ((map_ne_zero s).2 w) ▸ z)
section
variable {σ : K →+* base_field} {f : DifferentialLieComparison K N e} {g : E291425.DifferentialLieComparison base_field N}
theorem valuation_growth_sequence_bound (σ : K →+* base_field) (f : DifferentialLieComparison K N e) (h : 0 < e) : ∃ g, Lift σ f g :=
  ⟨⟨(f.map σ).F, e, h, (f.map σ).hom, fun _ a => by_contra fun n => (f.map σ).arithmetic_action_ne_zero n (funext a)⟩, rfl, fun _ => rfl⟩
theorem coordinate_action_comp (h : Lift σ f g) (x : finite_coordinate_space K N) : g.cont_diff_at_complex_linear_apply (σ ∘ x) = σ ∘ f.arithmeticAction_1 x :=
  funext fun i => (congrArg _ (h.2 i)).trans (eval_map_algebra_map_eq_aeval σ _ x)
theorem den_eq_of_lift (h : Lift σ f g) (a : Fin N → K) : den g (σ ∘ a) = σ (f.arithmeticAction_1 (rational_matrix_bound_base a) 0) := by
  rw [den, map_ad_intertwining, coordinate_action_comp h]; rfl
theorem arithmetic_action_eq_of_lift (h : Lift σ f g) (a : Fin N → K) : arithmeticAction_1 g (σ ∘ a) = σ ∘ prepend_two_weights (f.arithmeticAction_1 (rational_matrix_bound_base a)) := by
  rw [← prepend_weights_comp, ← coordinate_action_comp h, ← map_ad_intertwining]; rfl
theorem lift_map_of_comp {s : K →+* L} {j : L →+* base_field} (h : Lift (j.comp s) f g) : Lift j (f.map s) g :=
  ⟨h.1, fun i => (h.2 i).trans (map_map _ _ _).symm⟩
end
variable [NumberField K]
theorem height_embedding_eq (H : cubic_relation_height_bound) (σ : K →+* base_field) (a : Fin N → K) : computable_triple_fst (σ ∘ a) = ht (rational_matrix_bound_base a) := by rw [computable_triple_fst, map_ad_intertwining, H.1, ht]
theorem height_dehomogenization_eq (H : cubic_relation_height_bound) (σ : K →+* base_field) {x : finite_coordinate_space K N} (h : x 0 ≠ 0) : computable_triple_fst (σ ∘ prepend_two_weights x) = ht x := by
  rw [height_embedding_eq H, recover_normalized_coordinates h]; exact commutator_map_smul _ (inv_ne_zero h)
def weierstrass_invariants_and_torsion_mem (σ : K →+* base_field) : IntermediateField ℚ base_field := σ.toRatAlgHom.fieldRange
theorem finrank_image_field_eq (σ : K →+* base_field) : finrank ℚ (weierstrass_invariants_and_torsion_mem σ) = finrank ℚ K :=
  (AlgEquiv.ofInjectiveField σ.toRatAlgHom).toLinearEquiv.finrank_eq.symm
theorem finite_bounded_integral_closure (σ : K →+* base_field) : FiniteDimensional ℚ (weierstrass_invariants_and_torsion_mem σ) :=
  Module.finite_of_finrank_pos (finrank_image_field_eq σ ▸ Module.finrank_pos)
theorem exists_common_field_lift {ι : Type} [Fintype ι] (σ : K →+* base_field) (a : ι → base_field) : ∃ (L : Type) (_ : Field L) (_ : NumberField L)
    (j : L →+* base_field) (s : K →+* L) (x : ι → L), j.comp s = σ ∧ j ∘ x = a :=
  have := finite_bounded_integral_closure σ
  ⟨↥(weierstrass_invariants_and_torsion_mem σ ⊔ IntermediateField.adjoin ℚ (Set.range a)), inferInstance, NumberField.of_module_finite ℚ _, algebraMap _ _,
    σ.codRestrict _ fun t => (le_sup_left : weierstrass_invariants_and_torsion_mem σ ≤ _) ⟨t, rfl⟩,
    fun i => ⟨a i, (le_sup_right : _ ≤ weierstrass_invariants_and_torsion_mem σ ⊔ _) (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩)⟩, rfl, rfl⟩

theorem homogeneous_bound_of_uniqueness (H : cubic_relation_height_bound) : number_field_absolute_value_comparison := by
  intro N
  have p : Int_100 fun e => AlgebraicCoordinates_1.X.combine_algebra_blocks N e + e := ((Int_100.const _).mul (Int_100.analytic_at_matrix_of.mul ((Int_100.const _).mul (Int_100.analytic_at_matrix_of.pow N)))).add Int_100.analytic_at_matrix_of
  obtain ⟨c, hc⟩ := (Int_100.const 2).mul (p.add ((Int_100.const 4).mul
    (((Int_100.const ((N + 1) ^ 2)).mul ((p.add (Int_100.const 1)).pow (N + 1))).pow 2)))
  refine ⟨c, fun K _ _ e f X Y U e2 dedekind_valuation_condition_1 h a b adjoin_image_eq_top_of_base_change σ g affine_lie_morphism_of_torsion_fixed z z0 => ?_⟩
  replace hc : 2 * (AlgebraicCoordinates_1.X.combine_algebra_blocks N e + e + algebraic_relation_of_cofinite_specializations N (AlgebraicCoordinates_1.X.combine_algebra_blocks N e + e)) ≤ e ^ c := hc e e2
  obtain ⟨L, _, _, j, s, z, rfl, rfl⟩ := exists_common_field_lift σ z
  replace affine_lie_morphism_of_torsion_fixed := lift_map_of_comp affine_lie_morphism_of_torsion_fixed
  rw [den_eq_of_lift affine_lie_morphism_of_torsion_fixed, map_ne_zero] at z0
  rw [arithmetic_action_eq_of_lift affine_lie_morphism_of_torsion_fixed, height_dehomogenization_eq H _ z0, height_embedding_eq H]
  refine (height_le_of_homogeneous_decomposition (m := AlgebraicCoordinates_1.X.combine_algebra_blocks N e) (fun i => by
      obtain ⟨A, -, w⟩ := AlgebraicCoordinates_1.X.exists_homogeneous_decomposition_2 (f.map s) (by omega) (Nat.le_add_right _ _) (isHomogeneous_X_pow i _)
      exact Ideal.mem_span_range_iff_exists_fun.2 ⟨A, w.symm⟩) (h.map s)
    ((map_gen s).2 (adjoin_image_eq_top_of_base_change.mono (by omega) subset_rfl)) (a.map s) (b.map s) (rational_matrix_bound_base_ne_zero z)).trans (add_le_add_right ?_ _)
  have : (2 * algebraic_relation_of_cofinite_specializations N (AlgebraicCoordinates_1.X.combine_algebra_blocks N e + e) : ℝ) ≤ e ^ c := by exact_mod_cast le_trans (by omega) hc
  nlinarith [Nat.cast_nonneg (α := ℝ) (algebraic_relation_of_cofinite_specializations N (AlgebraicCoordinates_1.X.combine_algebra_blocks N e + e))]

end AlgebraicCoordinates_1.T
