import P.PolynomialFiltrationCondition_M76546
import P.TrdegOfIndependentCoordinatePolynomial_M80349
import P.FieldRangeLeOfRatiosGenerate_M62253
import P.ExistsBranchedFibersAndPullback_M45754
import P.AevalPreservesCongruence_M13995
import P.ExistsShortCosetWord_M04082

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.ArithmeticPolynomials_9.bounded_span_condition
open finite_scale_index finite_scale_index.RationalBoxApproximation Matrix MvPolynomial Set PolynomialMethods.B.rational_matrix_point_condition Sym_100.B Sym_100.MatrixDifferential
variable {D : IsHypersurfacePresentation} {Γ Γ' : Subgroup (matrix_transformation_group D.n)} {M k n r δ a b s : ℕ} {Θ : Fin r → DifferentialGeneratingSystem D.L D.y₀ → ℂ} {γ t : matrix_transformation_group D.n} {y y' : complex_coordinate_condition D.n ℝ}
  {V W : Set (complex_coordinate_condition D.n ℝ)} {K : Set ℂ} {ω ω' : ℝ}

theorem valuation_eval_le_one {f} (l : Γ' ≤ Γ) (z : IsForm_1 D.L D.y₀ Γ k f) : IsForm_1 D.L D.y₀ Γ' k f := ⟨z.holo, z.wt, fun γ g => z.inv γ (l g), z.bdd⟩
theorem is_form_eval_homogeneous (h : ∀ i, IsForm_1 D.L D.y₀ Γ k (Θ i)) {P : MvPolynomial (Fin r) ℂ} (p : P.IsHomogeneous n) :
    IsForm_1 D.L D.y₀ Γ (k * n) fun B => eval (Θ · B) P := by
  rw [show (fun B => eval (Θ · B) P) = ∑ d ∈ P.support, (fun _ => P.coeff d) * ∏ i, Θ i ^ d i from funext fun B => by simp [eval_eq']]
  refine Finset.sum_induction _ _ (fun _ _ => is_form_add) eq_zero_of_ne_nonzero fun d m => ?_
  have e : ∑ i, d i = n := by rw [← p (mem_support_iff.1 m)]; simp [Finsupp.weight_apply, Finsupp.sum_fintype]
  have := is_form_mul (k := 0) (f := fun _ => P.coeff d) ⟨analyticOn_const, fun _ _ _ _ _ => by simp, fun _ _ _ _ _ => rfl, ‖P.coeff d‖ ^ 2,
    fun _ _ _ => by simp⟩ (is_form_prod Finset.univ fun i => is_form_pow (h i) (d i))
  rwa [zero_add, ← Finset.mul_sum, e] at this
theorem cut_out_in_polynomial_weight (h : ∀ i, IsForm_1 D.L D.y₀ Γ k (Θ i)) (c : height_region_condition D.L D.y₀ Θ K δ V) : CutOutInWeight_1 D.L D.y₀ Γ (k * δ) V := by
  obtain ⟨𝒢, g, rfl⟩ := c
  refine ⟨{f | ∃ P ∈ 𝒢, ∃ n ≤ P.totalDegree, f = fun B => eval (Θ · B) (homogeneousComponent n P)}, ?_,
    Set.ext fun y => and_congr_right fun _ => ⟨fun w => ?_, fun w P m => ?_⟩⟩
  · rintro _ ⟨P, m, n, o, rfl⟩
    exact ⟨_, Nat.mul_le_mul_left _ (o.trans (Nat.cast_le.1 (g P m).1)), is_form_eval_homogeneous h (homogeneousComponent_isHomogeneous n P)⟩
  · rintro _ ⟨P, m, n, o, rfl⟩ B u
    exact (PadicComplexRealization.exists_branched_fibers_and_pullback P _).1 (fun s z => w P m _ ⟨y, rfl, B, u, s, z, rfl⟩) n o
  · rintro _ ⟨_, rfl, B, u, s, z, rfl⟩
    exact (PadicComplexRealization.exists_branched_fibers_and_pullback P (Θ · B)).2 (fun n o => w _ ⟨P, m, n, o, rfl⟩ B u) s z
theorem cut_out_in_weight_biunion (fr : weighted_irreducibility_automorphism_condition) {ι : Type} (S : Finset ι) {f : ι → Set (complex_coordinate_condition D.n ℝ)} (h : ∀ i ∈ S, CutOutInWeight_1 D.L D.y₀ Γ δ (f i)) :
    CutOutInWeight_1 D.L D.y₀ Γ (S.card * δ) (⋃ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨{1}, fun f m => m ▸ ⟨0, Nat.zero_le _, mul_selected_image_eq_one⟩, Set.ext fun y => ⟨by simp, fun ⟨u, w⟩ =>
      (tor fr u).elim fun B z => absurd (w 1 rfl B z.1) one_ne_zero⟩⟩
  | insert a S n i =>
    obtain ⟨T', t', e'⟩ := i fun i m => h i (Finset.mem_insert_of_mem m)
    obtain ⟨T, t, e⟩ := h a (Finset.mem_insert_self _ _)
    rw [Finset.set_biUnion_insert, e', e, Finset.card_insert_of_notMem n, add_one_mul, add_comm]
    refine ⟨image2 (· * ·) T T', forall_mem_image2.2 fun f m g m' => ?_, Set.ext fun y => ⟨?_, fun ⟨u, w⟩ => ?_⟩⟩
    · obtain ⟨k, l, z⟩ := t f m
      obtain ⟨k', l', z'⟩ := t' g m'
      exact ⟨_, add_le_add l l', is_form_mul z z'⟩
    · rintro (⟨u, w⟩ | ⟨u, w⟩) <;> refine ⟨u, forall_mem_image2.2 fun f m g m' B z => ?_⟩
      exacts [mul_eq_zero_of_left (w f m B z) _, mul_eq_zero_of_right _ (w g m' B z)]
    obtain ⟨B, z, o⟩ := tor fr u
    refine or_iff_not_imp_left.2 fun x => ⟨u, fun g m' => (t' g m').elim fun _ v => o _ _ _ v.2 (by_contra fun c => x ⟨u, fun f m =>
      (t f m).elim fun _ v => o _ _ _ v.2 ((mul_eq_zero.1 (w _ (mem_image2_of_mem m m') B z)).resolve_right c)⟩)⟩
theorem mem_of_cone_image_eq (c : height_region_condition D.L D.y₀ Θ K ω V) {σ : ℂ ≃+* ℂ} (f : ∀ z ∈ K, σ z = z) (m : y ∈ V) (u : y' ∈ D.X)
    (e : (σ ∘ ·) '' con_100 D.L D.y₀ Θ {y} = con_100 D.L D.y₀ Θ {y'}) : y' ∈ V := by
  obtain ⟨𝒢, g, rfl⟩ := c
  refine ⟨u, fun P p => e ▸ forall_mem_image.2 fun x w => ?_⟩
  have : MvPolynomial.map σ.toRingHom P = P := MvPolynomial.ext _ _ fun d => (coeff_map _ _ _).trans (f _ ((g P p).2 d))
  rw [← this, eval_map]
  exact (eval₂_comp σ.toRingHom x P).symm.trans (by rw [m.2 P p x w, map_zero])
variable (lv : finite_scale_index.F.CanonicalHeights_1)
include lv
theorem cone_singleton_action (h : ∀ i, IsForm_1 D.L D.y₀ Γ k (Θ i)) (l : Γ ≤ D.norm_kronecker_eq_mul M) (g : γ ∈ Γ) (y : complex_coordinate_condition D.n ℝ) :
    con_100 D.L D.y₀ Θ {arithmeticAction_1 γ y} = con_100 D.L D.y₀ Θ {y} := by
  have c : ∀ γ ∈ Γ, ∀ y, con_100 D.L D.y₀ Θ {y} ⊆ con_100 D.L D.y₀ Θ {arithmeticAction_1 γ y} := by
    rintro γ g y _ ⟨_, rfl, B, u, s, z, rfl⟩
    exact ⟨_, rfl, aeval_preserves_congruence γ B, exists_transformed_coordinate_family (algebraic_adjoin_of_dimension_gap lv (l g)) u, s, z, funext fun i => congrArg (s * ·) ((h i).inv γ g _ B u).symm⟩
  exact ((c _ (inv_mem g) _).trans_eq (by rw [inverse_action_action])).antisymm (c γ g y)
theorem isi_100 : ∀ γ ∈ D.norm_kronecker_eq_mul 1, ∀ β ∈ D.norm_kronecker_eq_mul M, γ * β * γ⁻¹ ∈ D.norm_kronecker_eq_mul M := fun γ g β u =>
  ((lv D M).1 _).2 ⟨algebraic_adjoin_of_dimension_gap lv (mul_mem (mul_mem g (mem_unit_bound_of_transformation lv (algebraic_adjoin_of_dimension_gap lv u))) (inv_mem g)), fun i j => by
    rw [show (γ * β * γ⁻¹).1 - 1 = γ.1 * (β.1 - 1) * γ⁻¹.1 by rw [mul_sub, sub_mul, mul_one, Units.mul_inv]; rfl, mul_apply]
    exact Finset.dvd_sum fun l _ => Dvd.dvd.mul_right (by
      rw [mul_apply]; exact Finset.dvd_sum fun l' _ => ((((lv D M).1 β).1 u).2 l' l).mul_left _) _⟩
theorem exists_bounded_coset_representative (hg : uniform_size_condition D 1 b) (reindex_sigma_of_admissible : sta_100 D.L D.y₀ Γ s) (g : γ ∈ D.norm_kronecker_eq_mul 1) :
    ∃ t ∈ D.norm_kronecker_eq_mul 1, (∀ i j, |t.1 i j| ≤ ((D.n * b + 1) ^ s : ℕ)) ∧ γ * t⁻¹ ∈ Γ := by
  obtain ⟨T, t1, t2⟩ := reindex_sigma_of_admissible.2
  obtain ⟨Q, _, o, def_101, zero_dependent_over_transport, -, matrix_criterion_of_valuation_reduction, -⟩ := B.FiniteRelationWitnesses.exists_transversal_card_le_cover (Λ := D.norm_kronecker_eq_mul 1) fun γ g => t2 γ (algebraic_adjoin_of_dimension_gap lv g)
  have : Nonempty Q := ⟨(matrix_criterion_of_valuation_reduction 1 (one_mem _)).choose⟩
  obtain ⟨l, l1, exists_square_decomposition_of_quartic, exi_119⟩ := PolynomialGrowth.exists_short_coset_word (Γ.subgroupOf (D.norm_kronecker_eq_mul 1)) (zero_dependent_over_transport.trans_ne Fintype.card_ne_zero) {g | Adj_101 b (g : matrix_transformation_group D.n)} (fun ⟨x, hx⟩ => by
    have h1 : x ∈ (Subgroup.closure {γ | γ ∈ D.norm_kronecker_eq_mul 1 ∧ Adj_101 b γ}).toSubmonoid := hg.1 hx
    rw [Subgroup.closure_toSubmonoid] at h1
    refine Exists.snd (p := fun hy : x ∈ D.norm_kronecker_eq_mul 1 => (⟨x, hy⟩ : D.norm_kronecker_eq_mul 1) ∈ Submonoid.closure {g : D.norm_kronecker_eq_mul 1 | Adj_101 b (g : matrix_transformation_group D.n)}) ?_
    clear hx
    induction h1 using Submonoid.closure_induction with
    | mem y h => exact h.elim (fun h => ⟨h.1, Submonoid.subset_closure h.2⟩) fun h =>
        ⟨inv_mem_iff.1 h.1, Submonoid.subset_closure fun i j => (h.2 i j).symm⟩
    | one => exact ⟨one_mem _, one_mem _⟩
    | mul x y _ _ a c => exact ⟨mul_mem a.fst c.fst, mul_mem a.snd c.snd⟩) (⟨γ, g⟩ : D.norm_kronecker_eq_mul 1)⁻¹
  refine ⟨(l.prod.1)⁻¹, inv_mem l.prod.2, fun i j => (PolynomialGrowth.word_prod_and_inv_entry_bound l l1 i j).2.trans ?_, exi_119⟩
  exact_mod_cast Nat.pow_le_pow_right (Nat.succ_pos _) (exists_square_decomposition_of_quartic.le.trans (zero_dependent_over_transport.trans_le (def_101.trans t1)))
theorem subgroup_growth_of_image_bound (g : t ∈ D.norm_kronecker_eq_mul 1) (z : ∀ i j, |t.1 i j| ≤ (a : ℕ)) {A : Set (complex_coordinate_condition D.n ℤ)} (a1 : ∀ x ∈ A, ∀ i, (|x i| : ℝ) ≤ ω)
    (h : D.Sub (Submodule.span ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero '' A))) (o : D.n * (a * ω) ≤ ω') :
    subgroup_growth_condition_1 D.L D.y₀ Γ ω' (mem_of_iterate_smul_relation Γ (arithmeticAction_1 t '' exists_uniform_specialization_bounds D.L D.y₀ (Submodule.span ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero '' A)))) := by
  refine ⟨(t.1 *ᵥ ·) '' A, forall_mem_image.2 fun x m i => le_trans ?_ o, ?_⟩
  · rw [mulVec, dotProduct, Int.cast_sum]
    exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (a * ω) fun j _ => by
      rw [Int.cast_mul, abs_mul]
      exact mul_le_mul (by exact_mod_cast z i j) (a1 x m j) (abs_nonneg _) a.cast_nonneg).trans_eq (by simp))
  change D.Sub (Submodule.span ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero '' _)) ∧ _ = mem_of_iterate_smul_relation Γ (exists_uniform_specialization_bounds D.L D.y₀ (Submodule.span ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero '' _)))
  rw [show prime_dvd_of_deriv_eq_zero_of_residue_eq_zero '' ((t.1 *ᵥ ·) '' A) = (exists_congruent_lift_of_small_coordinates ℚ t).mulVecLin '' (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero '' A) by
    rw [image_image, image_image]; exact congrArg (· '' A) (funext fun x => funext fun i => (Int.castRingHom ℚ).map_mulVec _ _ i),
    ← Submodule.map_span]
  generalize Submodule.span ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero '' A) = U at h
  have e : exists_positive_trace_ratio (exists_congruent_lift_of_small_coordinates ℚ t) = exists_congruent_lift_of_small_coordinates ℝ t := Matrix.ext fun _ _ => Rat.cast_intCast _
  have k : ∀ x, x ∈ derivation_residue_set (U.map (exists_congruent_lift_of_small_coordinates ℚ t).mulVecLin) ↔ ∃ y ∈ derivation_residue_set U, arithmeticAction_1 t y = x := fun x => by
    rw [L.map_mem_of_generators_mem, e]
    rfl
  refine ⟨?_, congrArg _ (Subset.antisymm (forall_mem_image.2 fun y u => ⟨matrix_action_mem_of_maps_le lv g u.1, (k _).2 ⟨y, u.2, rfl⟩⟩) fun x u => ?_)⟩
  · rintro _ ⟨x, u, rfl⟩ _ ⟨x', v, rfl⟩
    exact ⟨_, h x u x' v, by simp only [mulVecLin_apply, mulVec_mulVec, mul_ad_eq_ad_mul (algebraic_adjoin_of_dimension_gap lv g)]⟩
  · obtain ⟨y, v, rfl⟩ := (k x).1 u.2
    exact ⟨y, ⟨(congrArg (· ∈ D.X) (inverse_action_action t y)).mp (matrix_action_mem_of_maps_le lv (inv_mem g) u.1), v⟩, rfl⟩
end PolynomialMethods.ArithmeticPolynomials_9.bounded_span_condition
