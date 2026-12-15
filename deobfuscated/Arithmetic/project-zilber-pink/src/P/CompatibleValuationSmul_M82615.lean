import P.CompatibleLevelOperators_M12611
import P.IntegralBaseOfPositiveLevel_M95768
import P.AevalPreservesCongruence_M95820

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.F.PolynomialDifferentiation_1
open finite_scale_index finite_scale_index.L finite_scale_index.IsHypersurfacePresentation Matrix Module IntermediateField
open SiegelGeometry (HomogeneousEliminationData)
open fib_100.descends_to_subfield (ratio_eq_of_homogeneous_elimination_1)

theorem compatible_valuation_smul {D : IsHypersurfacePresentation} {P s : matrix_transformation_group D.n} {c : ℝ} {y} (a : real_matrix_condition D.L D.y₀ s) (h : D.CompatibleValuationFamily P c y) : D.CompatibleValuationFamily (s * P) c (arithmeticAction_1 s y) := by
  have e : (exists_congruent_lift_of_small_coordinates ℝ s)ᵀ * D.exists_exponential_summability (arithmeticAction_1 s y) * exists_congruent_lift_of_small_coordinates ℝ s = D.exists_exponential_summability y := by
    have : ad D.L ℝ (arithmeticAction_1 s y) * exists_congruent_lift_of_small_coordinates ℝ s = exists_congruent_lift_of_small_coordinates ℝ s * ad D.L ℝ y := (mul_ad_eq_ad_mul a y).symm
    rw [exists_exponential_summability, exists_exponential_summability, mul_neg, neg_mul, ← mul_assoc, mul_assoc _ _ (exists_congruent_lift_of_small_coordinates ℝ s), add_mul, smul_mul_assoc, sq, mul_assoc (ad _ _ _), this,
      ← mul_assoc (ad _ _ _), this, mul_assoc (exists_congruent_lift_of_small_coordinates ℝ s), ← mul_smul_comm, one_mul, ← mul_one_add, ← mul_assoc, transpose_mul_form_mul_eq_1 a, sq]
  refine ⟨a.2.le ⟨y, h.1, rfl⟩, h.2.imp fun χ k => ?_⟩
  rw [← e] at k
  change SiegelGeometry.DifferentialHeightData c ((exists_congruent_lift_of_small_coordinates ℝ (s * P))ᵀ * _ * exists_congruent_lift_of_small_coordinates ℝ (s * P)) χ
  rw [lift_mul_eq_lift_add, transpose_mul]
  simpa only [mul_assoc] using k
open Classical in
theorem finite_product_set_bound (lv : finite_scale_index.F.CanonicalHeights_1) {D : IsHypersurfacePresentation} {M M' : ℕ} {PP T : Finset (matrix_transformation_group D.n)} {c : ℝ} (h : finite_transformation_bound D M' PP c)
    (t : ∀ γ ∈ D.norm_kronecker_eq_mul M', ∃ s ∈ T, s * γ ∈ D.norm_kronecker_eq_mul M) : finite_transformation_bound D M (Finset.image₂ (· * ·) T PP) c := fun y m => by
  obtain ⟨γ, a, P, b, r⟩ := h y m
  obtain ⟨s, u, v⟩ := t γ a
  have := mul_mem (fib_100.generated_le_of_subset (one_dvd _) v) (inv_mem (fib_100.generated_le_of_subset (one_dvd _) a))
  rw [mul_inv_cancel_right] at this
  exact ⟨_, v, _, Finset.mem_image₂_of_mem u b, local_approximation_bound.matrix_mul_action_eq_comp_apply s γ y ▸ compatible_valuation_smul (((lv D 1).1 s).1 this).1 r⟩
theorem modular_matrix_intermediate_field_condition (lv : finite_scale_index.F.CanonicalHeights_1) (red : valuation_reduction_principle) (idx : RationalBoxApproximation.paired_indices_of_signed_level_realization) : intermediate_field_matrix_condition_19 := fun D M M0 => by
  classical
  obtain ⟨c, PP, c0, h⟩ := red D
  have := ((idx D).1 M M0).2
  have := Fintype.ofFinite (D.norm_kronecker_eq_mul 1 ⧸ (D.norm_kronecker_eq_mul M).subgroupOf (D.norm_kronecker_eq_mul 1))
  exact ⟨c, _, c0, finite_product_set_bound lv (T := Finset.univ.image fun q : D.norm_kronecker_eq_mul 1 ⧸ (D.norm_kronecker_eq_mul M).subgroupOf (D.norm_kronecker_eq_mul 1) => q.out⁻¹.1) h fun γ a =>
    let δ : D.norm_kronecker_eq_mul 1 := ⟨γ, fib_100.generated_le_of_subset (one_dvd _) a⟩
    ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ (QuotientGroup.mk δ)),
      (Subgroup.mem_subgroupOf.1 (QuotientGroup.eq.1 (QuotientGroup.out_eq' (QuotientGroup.mk (s := (D.norm_kronecker_eq_mul M).subgroupOf (D.norm_kronecker_eq_mul 1)) δ))) :)⟩⟩

theorem projective_degree_iff_ratios_mem {κ : Type} {d : ℕ} {x : κ → ℂ} : SiegelGeometry.F.complex_polynomial_ideal_degree_condition ⊥ d x ↔
    ∃ k : IntermediateField ℚ ℂ, FiniteDimensional ℚ k ∧ finrank ℚ k ≤ d ∧ ∀ i j, x i / x j ∈ k := by
  have e : ∀ (F : Subfield ℂ) a b, finrank ℚ (F.toIntermediateField (K := ℚ) a) =
      finrank (⊥ : Subfield ℂ) (F.toIntermediateField (K := (⊥ : Subfield ℂ)) b) := fun F a b => Algebra.finrank_eq_of_equiv_equiv
    (.ofBijective (Rat.castHom (⊥ : Subfield ℂ)) ⟨RingHom.injective _, fun x => by
      obtain ⟨q, hq⟩ := (bot_le (a := (Rat.castHom ℂ).fieldRange)) x.2
      exact ⟨q, Subtype.ext (by simpa using hq)⟩⟩) (.refl _) (Subsingleton.elim _ _)
  constructor
  · rintro ⟨L, f, l, h⟩
    have : _ = finrank (⊥ : Subfield ℂ) L := e L.toSubfield (fun q => SubfieldClass.ratCast_mem _ q) L.algebraMap_mem
    exact ⟨_, Module.finite_of_finrank_pos (this ▸ Module.finrank_pos), this.trans_le l, fun i j => h j i⟩
  · rintro ⟨k, f, l, h⟩
    have : finrank ℚ k = _ := e k.toSubfield k.algebraMap_mem fun x => (bot_le (a := k.toSubfield)) x.2
    exact ⟨_, Module.finite_of_finrank_pos (this ▸ Module.finrank_pos), this.symm.trans_le l, fun i j => h j i⟩

theorem cyclotomic_compositum_degree_bound (f1 : MatrixSubmoduleGeometry.constraint_indicator_product) {D : IsHypersurfacePresentation} (C : D.LevelIndexedCoordinateFamily) {M d : ℕ} (M0 : 0 < M) (lie_word_functional_list : 3 ∣ M) {p} (m : p ∈ D.X) (h : SiegelGeometry.F.complex_polynomial_ideal_degree_condition ⊥ d (C.θ M p)) :
    SiegelGeometry.F.complex_polynomial_ideal_degree_condition ⊥ (finrank ℚ ℚ⟮C.ζ M⟯ * finrank ℚ ℚ⟮C.ζ 3⟯ * d) (C.θ 3 p) := by
  obtain ⟨k, f, l, h⟩ := projective_degree_iff_ratios_mem.1 h
  obtain ⟨B, z⟩ := C.base M M0 lie_word_functional_list
  obtain ⟨B', z'⟩ := C.base 3 three_pos dvd_rfl
  have := adjoin.finiteDimensional z.isIntegral
  have := adjoin.finiteDimensional z'.isIntegral
  obtain ⟨k', f', -, l', h'⟩ := f1 (ℚ⟮C.ζ M⟯ ⊔ ℚ⟮C.ζ 3⟯ ⊔ k) _ (fun i : _ × _ => C.θ 3 p i.1 / C.θ 3 p i.2) {_} fun σ s => by
    obtain ⟨e1, e2⟩ := C.ex M σ M0 lie_word_functional_list (s _ (SetLike.le_def.1 (le_sup_of_le_left le_sup_left) (mem_adjoin_simple_self _ _)))
    obtain ⟨y, u, a, b⟩ := e1 p m
    obtain ⟨-, m', t, t0, e⟩ := e2 p y u a b
    obtain ⟨j, eventually_eq_of_equal_invariants⟩ := Function.ne_iff.1 (B.model.ne p m)
    replace eventually_eq_of_equal_invariants : C.θ M p j ≠ 0 := eventually_eq_of_equal_invariants
    obtain ⟨γ, g, e'⟩ := (B.sep p m y m').1 ⟨t * (σ (C.θ M p j) / C.θ M p j), mul_ne_zero t0 (div_ne_zero (σ.map_ne_zero_iff.2 eventually_eq_of_equal_invariants) eventually_eq_of_equal_invariants),
      e.trans (funext fun i => by
        rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_assoc, div_mul_comm, ← s _ (le_sup_right (b := k) (h i j)),
          ← map_mul, div_mul_cancel₀ _ eventually_eq_of_equal_invariants])⟩
    exact Finset.mem_singleton.2 (funext fun i => (map_div₀ σ _ _).trans ((ratio_eq_of_homogeneous_elimination_1 ((C.ex 3 σ three_pos dvd_rfl (s _ (SetLike.le_def.1
      (le_sup_of_le_left le_sup_right) (mem_adjoin_simple_self _ _)))).2 p y u a (C.wf _ _ _ _ a).2.2.1).2.2 i.1 i.2).symm.trans
        (ratio_eq_of_homogeneous_elimination_1 ((B'.sep p m y m').2 ⟨γ, fib_100.generated_le_of_subset lie_word_functional_list g, e'⟩) i.1 i.2)))
  exact projective_degree_iff_ratios_mem.2 ⟨k', f', (l'.trans_eq (mul_one _)).trans ((finrank_sup_le _ _).trans (Nat.mul_le_mul (finrank_sup_le _ _) l)),
    fun i j => h' (i, j)⟩

theorem witt_neighborhood_degree_bound (f1 : MatrixSubmoduleGeometry.constraint_indicator_product) (t0 : matrix_descent_condition_1) {D : IsHypersurfacePresentation} (C : D.LevelIndexedCoordinateFamily) {M c k e b : ℕ} (M0 : 0 < M) (lie_word_functional_list : 3 ∣ M)
    (h : ∀ d, ∀ p ∈ D.X, SiegelGeometry.F.complex_polynomial_ideal_degree_condition ⊥ d (C.θ 3 p) → ∃ N ≤ c * d ^ k, D.bounded_witt_lifts (D.witt_lift_neighborhood p) N)
    (he : finrank ℚ ℚ⟮C.ζ M⟯ * finrank ℚ ℚ⟮C.ζ 3⟯ ≤ e) (hb : c * e ^ k + k ≤ b) : arithmetic_analytic_bound_1 D M (C.θ M) b := fun d p m a => by
  obtain ⟨N, l, x⟩ := h _ p m (cyclotomic_compositum_degree_bound f1 C M0 lie_word_functional_list m a)
  obtain ⟨L, f, d0, -⟩ := a
  refine ⟨N, l.trans ?_, (((t0 D M _ _ _ M0 lie_word_functional_list (C.base M M0 lie_word_functional_list).1).2 p m).2.2 N).2
    ((((t0 D 3 _ _ _ three_pos dvd_rfl (C.base 3 three_pos dvd_rfl).1).2 p m).2.2 N).1 x)⟩
  rw [mul_pow, ← mul_assoc]
  exact Nat.mul_le_mul ((Nat.mul_le_mul_left c (Nat.pow_le_pow_left he k)).trans (le_of_add_le_left hb))
    (Nat.pow_le_pow_right (Module.finrank_pos.trans_le d0) (le_of_add_le_right hb))
theorem field_matrix_product_transfer (f1 : MatrixSubmoduleGeometry.constraint_indicator_product) (t0 : matrix_descent_condition_1) : eventual_theta_arithmetic_bound := fun S complex_of_rooted_direction_system D _ M0 lie_word_functional_list =>
  let ⟨_, _, h⟩ := complex_of_rooted_direction_system D
  ⟨_, fun _ => witt_neighborhood_degree_bound f1 t0 (S.C D) M0 lie_word_functional_list h le_rfl⟩

end PolynomialMethods.F.PolynomialDifferentiation_1
