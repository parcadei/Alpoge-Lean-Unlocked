module

public import P.ModularMatrixBound_M34014
public import P.IsIntegralOfPrimeLocalTests_M27881
public import P.PartialAddInterchange_M65867
public import P.DerivationEmbeddingInvariance_M21443
public import P.ExistsRootReflectionMatrix_M22305
public import P.MatrixFamilyPairingComm_M10674
public import P.FieldRangeLeOfRatiosGenerate_M50433
public import P.PolynomialExpressionBoundMapOfMonomial_M16159
public import P.DisjointAverageNormDistBounds_M28661

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.PrimeReduction_3.ExactFibreBounds
open ExtendedRiemannHypothesis_1.PrimeReduction_3 Ari_102 Ari_102.number_field_zeta_condition MetricCone Ari_102.Pri_101
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform weighted_polynomial_submodule_of_lattice_pairs fib_100 lie_preservation_equations prime_measure_space_2 CommonMeasureFamily Core)

variable {p : ℕ} [Fact p.Prime] {m : ℕ}

private def exists_surjective_residue_map_1 (v : prime_residue_space_3 p) : ℕ →₀ padic_matrix_set_transform p := v.mapRange WittVector.constantCoeff (map_zero _)

private def valuation_reduction_in_tower (p m : ℕ) [Fact p.Prime] : ZMod (p ^ (m + 1)) →+* padic_matrix_set_transform p :=
  ZMod.castHom (dvd_pow_self p m.succ_ne_zero) (padic_matrix_set_transform p)

private def fiber_linear_action (g : fib_100 p m) : (ℕ →₀ padic_matrix_set_transform p) →ₗ[padic_matrix_set_transform p] (ℕ →₀ padic_matrix_set_transform p) :=
  Finsupp.linearCombination (padic_matrix_set_transform p) fun l => (g.1 (lie_preservation_equations l)).mapRange (valuation_reduction_in_tower p m) (map_zero _)

private theorem tower_reduction_eq_cast (x : ZMod (p ^ (m + 1))) : valuation_reduction_in_tower p m x = (x.val : padic_matrix_set_transform p) := by
  rw [valuation_reduction_in_tower, ZMod.castHom_apply, ZMod.cast_eq_val]

private theorem tower_reduction_equivariant (g : fib_100 p m) (a : weighted_polynomial_submodule_of_lattice_pairs p m) :
    fiber_linear_action g (a.mapRange (valuation_reduction_in_tower p m) (map_zero _)) = (g.1 a).mapRange (valuation_reduction_in_tower p m) (map_zero _) := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [Finsupp.mapRange_add (map_add _), map_add, hx, hy, map_add, Finsupp.mapRange_add (map_add _)]
  | single l c =>
    rw [Finsupp.mapRange_single, fiber_linear_action, Finsupp.linearCombination_single]
    have : (Finsupp.single l c : weighted_polynomial_submodule_of_lattice_pairs p m) = c • lie_preservation_equations l := by simp
    rw [this, map_smul]
    ext k
    simp [map_mul]

private theorem fiber_action_inv_action (g : fib_100 p m) (x : ℕ →₀ padic_matrix_set_transform p) : fiber_linear_action g⁻¹ (fiber_linear_action g x) = x := by
  have : (fiber_linear_action g⁻¹).comp (fiber_linear_action g) = LinearMap.id := by
    refine Finsupp.lhom_ext fun l c => ?_
    have e : fiber_linear_action g (Finsupp.single l c) = c • (g.1 (lie_preservation_equations l)).mapRange (valuation_reduction_in_tower p m) (map_zero _) :=
      Finsupp.linearCombination_single _ _ _
    rw [LinearMap.comp_apply, LinearMap.id_apply, e, map_smul, tower_reduction_equivariant]
    have : (g⁻¹).1 (g.1 (lie_preservation_equations l)) = lie_preservation_equations l := by
      rw [← LinearEquiv.mul_apply, ← Subgroup.coe_mul, inv_mul_cancel]
      rfl
    rw [this]
    ext k
    simp [Finsupp.single_apply]
  exact congrArg (fun f : (ℕ →₀ padic_matrix_set_transform p) →ₗ[padic_matrix_set_transform p] (ℕ →₀ padic_matrix_set_transform p) => f x) this

private theorem residue_factor_equivariant (g : fib_100 p m) (v : prime_residue_space_3 p) : exists_surjective_residue_map_1 (fiber_action g v) = fiber_linear_action g (exists_surjective_residue_map_1 v) := by
  unfold exists_surjective_residue_map_1
  rw [fiber_linear_action, Finsupp.linearCombination_apply, Finsupp.sum_mapRange_index (by intros; simp),
    fiber_action]
  ext k
  simp only [Finsupp.mapRange_apply, Finsupp.sum_apply, map_finsuppSum]
  refine Finsupp.sum_congr fun l _ => ?_
  rw [Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul, assemble_polynomial_family, Finsupp.mapRange_apply,
    Finsupp.mapRange_apply, map_mul, map_natCast, tower_reduction_eq_cast]

private theorem admissible_iff_factor_ne_zero (v : prime_residue_space_3 p) : v.admissible_residue ↔ exists_surjective_residue_map_1 v ≠ 0 := by
  constructor
  · rintro ⟨l, hl⟩ h
    have := (hl.map (WittVector.constantCoeff : witt_vector_ring p →+* padic_matrix_set_transform p)).ne_zero
    exact this (by simpa [exists_surjective_residue_map_1] using DFunLike.congr_fun h l)
  · intro h
    obtain ⟨l, hl⟩ := Finsupp.ne_iff.1 h
    exact ⟨l, WittVector.isUnit_of_coeff_zero_ne_zero _ (by simpa [exists_surjective_residue_map_1] using hl)⟩

private theorem admissible_fiber_action (g : fib_100 p m) {v : prime_residue_space_3 p} (wed_100 : v.admissible_residue) : (fiber_action g v).admissible_residue := by
  rw [admissible_iff_factor_ne_zero] at wed_100 ⊢
  intro h
  rw [residue_factor_equivariant] at h
  exact wed_100 (by rw [← fiber_action_inv_action g (exists_surjective_residue_map_1 v), h, map_zero])

private theorem indexed_weight_ne_zero {A : Type} [Fintype A] (k : A) : split_two_indices A k ≠ 0 := Nat.succ_ne_zero _

private theorem eval_single_basis {A : Type} [Fintype A] (r : A → witt_vector_ring p) (k : A) : witt_family_invariant r (split_two_indices A k) = r k := by
  classical
  simp [witt_family_invariant, Finsupp.finsetSum_apply, Finsupp.single_apply, (split_two_indices A).injective.eq_iff]

private theorem coeff_eq_zero_of_not_index {A : Type} [Fintype A] (r : A → witt_vector_ring p) {l : ℕ} (hl : ∀ k, split_two_indices A k ≠ l) :
    witt_family_invariant r l = 0 := by
  classical
  simp [witt_family_invariant, Finsupp.finsetSum_apply, hl]

private theorem admissible_residue_of_row {A σ : Type} [Fintype A] {w : Matrix σ A (witt_vector_ring p)} (hw : IntegralDifferentialBasis w) (α : σ) :
    (witt_family_invariant (w α)).admissible_residue := by
  obtain ⟨k, hk⟩ := Function.ne_iff.1 (hw.ne_zero α)
  exact ⟨split_two_indices A k, by rw [eval_single_basis]; exact WittVector.isUnit_of_coeff_zero_ne_zero _ hk⟩

private theorem prime_pow_dvd_cast_val_sub (n : ℤ) :
    (p : witt_vector_ring p) ^ (m + 1) ∣ (((n : ZMod (p ^ (m + 1))).val : ℕ) : witt_vector_ring p) - (n : witt_vector_ring p) := by
  have e : (((n : ZMod (p ^ (m + 1))).val : ℕ) : witt_vector_ring p) = (((n : ZMod (p ^ (m + 1))).val : ℤ) : witt_vector_ring p) := by
    norm_cast
  refine ⟨-((n / ((p ^ (m + 1) : ℕ) : ℤ) : ℤ) : witt_vector_ring p), ?_⟩
  rw [e, ZMod.val_intCast, Int.emod_def]
  push_cast
  ring

omit [Fact p.Prime] in
private theorem split_sum_apply_image {A : Type} [Fintype A] (c : A → ZMod (p ^ (m + 1))) (β : A) :
    (∑ γ, c γ • (lie_preservation_equations (split_two_indices A γ) : weighted_polynomial_submodule_of_lattice_pairs p m)) (split_two_indices A β) = c β := by
  classical
  simp [Finsupp.finsetSum_apply, Finsupp.single_apply, (split_two_indices A).injective.eq_iff]

omit [Fact p.Prime] in
private theorem split_sum_zero_off_image {A : Type} [Fintype A] (c : A → ZMod (p ^ (m + 1))) {l : ℕ} (hl : ∀ β, split_two_indices A β ≠ l) :
    (∑ γ, c γ • (lie_preservation_equations (split_two_indices A γ) : weighted_polynomial_submodule_of_lattice_pairs p m)) l = 0 := by
  classical
  simp [Finsupp.finsetSum_apply, hl]

private theorem assemble_witt_invariant_eq_sum (g : fib_100 p m) {A : Type} [Fintype A] (r : A → witt_vector_ring p) :
    fiber_action g (witt_family_invariant r) = ∑ k, r k • assemble_polynomial_family (g.1 (lie_preservation_equations (split_two_indices A k))) := by
  rw [fiber_action, witt_family_invariant, ← Finsupp.sum_finsetSum_index (h := fun l x => x • assemble_polynomial_family (g.1 (lie_preservation_equations l))) (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)]
  exact Finset.sum_congr rfl fun k _ => Finsupp.sum_single_index (zero_smul _ _)

section PhasedCongruenceEquiv
variable {A A' σ : Type} [Fintype A] [Fintype A'] (g : fib_100 p m) (L : Matrix A A' ℤ)
  (hg : ∀ k, g.1 (lie_preservation_equations (split_two_indices A k)) = ∑ β, (L k β : ZMod (p ^ (m + 1))) • (lie_preservation_equations (split_two_indices A' β) : weighted_polynomial_submodule_of_lattice_pairs p m))
include hg

private theorem fiber_action_vanishes_off_split_indices (r : A → witt_vector_ring p) {l : ℕ} (hl : ∀ β, split_two_indices A' β ≠ l) : fiber_action g (witt_family_invariant r) l = 0 := by
  rw [assemble_witt_invariant_eq_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [Finsupp.smul_apply, assemble_polynomial_family, Finsupp.mapRange_apply, hg, split_sum_zero_off_image _ hl]
  simp

private theorem witt_family_matrix_preorder (w : Matrix σ A (witt_vector_ring p)) (α : σ) :
    (fiber_action g (witt_family_invariant (w α))).SubmodulePreorder (m + 1) (witt_family_invariant ((w * L.map (Int.cast : ℤ → witt_vector_ring p)) α)) := by
  intro l
  by_cases hl : ∃ β, split_two_indices A' β = l
  · obtain ⟨β, rfl⟩ := hl
    rw [eval_single_basis, Matrix.mul_apply, assemble_witt_invariant_eq_sum, Finsupp.finsetSum_apply, ← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun k _ => ?_
    rw [Finsupp.smul_apply, smul_eq_mul, assemble_polynomial_family, Finsupp.mapRange_apply, hg, split_sum_apply_image, Matrix.map_apply, ← mul_sub]
    exact Dvd.dvd.mul_left (prime_pow_dvd_cast_val_sub _) _
  · simp only [not_exists] at hl
    rw [fiber_action_vanishes_off_split_indices g L hg _ hl, coeff_eq_zero_of_not_index _ hl, sub_zero]
    exact dvd_zero _
end PhasedCongruenceEquiv

theorem residue_matrix_estimate : residue_matrix_property_3 := by
  intro spec move names p _ _ W _ D S U lam m hU hI ok R A A' σ _ _ _ _ _ Z L w a int_109 h_mem_505 hw
  obtain ⟨g, symmetric_shear_conjugation, weierstrass_polynomial, hg⟩ := names p m Z L int_109 h_mem_505
  have image : ∀ k, prime_power_lift_condition_reindex (equivariant_action_of_compatibility m Z) (exists_valuation_comparison_family (Function.Embedding.refl ℕ) (g.1 (lie_preservation_equations (split_two_indices A k)))) =
      fun ω => ∑ β, (L k β : ZMod (p ^ (m + 1))) * Z β ω := by
    intro k
    rw [hg k, exists_valuation_comparison_family, PrimeLocalAnalysis.PrimeMeasureTheory_1.transpose_mul_block_diagonal]
    funext ω
    simp only [prime_power_lift_condition_reindex, Function.comp_apply, PrimeLocalAnalysis.polynomial_expression_bound_map_of_monomials]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [← spec p m Z int_109 β]
    rfl
  unfold theta_residue_matrix
  rw [PrimeLocalAnalysis.smul_finset_sum_character_1, PrimeLocalAnalysis.smul_finset_sum_character_1]
  refine congrArg _ (funext fun α => ?_)
  rw [PrimeLocalAnalysis.smul_finset_sum_character_1, PrimeLocalAnalysis.smul_finset_sum_character_1]
  refine congrArg _ (funext fun j => ?_)
  rw [smul_comm _ (a (α, j)), smul_comm _ (a (α, j))]
  congr 1
  have height_cons_one_le_sum : witt_family_invariant (w α) 0 = 0 := coeff_eq_zero_of_not_index _ indexed_weight_ne_zero
  have hvU := admissible_residue_of_row hw α
  have hj : (j : ℕ) + 1 ≤ m + 1 := by omega
  have compat : ∀ l, witt_family_invariant (w α) l ≠ 0 →
      prime_power_lift_condition_reindex (equivariant_action_of_compatibility m fun α ω => ∑ β, (L α β : ZMod (p ^ (m + 1))) * Z β ω)
              (exists_valuation_comparison_family (Function.Embedding.refl ℕ) (lie_preservation_equations l : weighted_polynomial_submodule_of_lattice_pairs p m)) =
        prime_power_lift_condition_reindex (equivariant_action_of_compatibility m Z) (exists_valuation_comparison_family (Function.Embedding.refl ℕ) (g.1 (lie_preservation_equations l))) := by
    intro l hl
    obtain ⟨k, rfl⟩ : ∃ k, split_two_indices A k = l := by
      by_contra hn
      exact hl (coeff_eq_zero_of_not_index _ fun k hk => hn ⟨k, hk⟩)
    rw [spec p m _ h_mem_505 k, image k]
  rw [move p W D S U lam m hU hI ok R (equivariant_action_of_compatibility m Z) _ g (witt_family_invariant (w α)) _ height_cons_one_le_sum hvU hj symmetric_shear_conjugation weierstrass_polynomial compat,
    R.Λ.congr _ _ _ (fiber_action_vanishes_off_split_indices g L hg _ indexed_weight_ne_zero) (coeff_eq_zero_of_not_index _ indexed_weight_ne_zero)
      (admissible_fiber_action g hvU) hj (witt_family_matrix_preorder g L hg w α)]

end ExtendedRiemannHypothesis_1.PrimeReduction_3.ExactFibreBounds
