module

public import P.PolynomialExpressionBoundMapOfMonomial_M23163

public import P.SumCharacterMap_M52599

namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.Indep
export _root_.Ari_102.PrimeLocalAnalysis.Indep (mono symm)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.Indep
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
export _root_.Ari_102.PrimeLocalAnalysis (exists_pairing_cone_subset_polar residue_digits_bijective finset_sum_character_eq_zero uniformized_polar_family_bound prime_power_reduction_eq_cast_hom joint_iff_marginals_and_independence)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
open _root_.Ari_102 _root_.Ari_102.PrimeLocalAnalysis

open MetricCone Had_100

section uniform_derivation_property

variable {τ Γ Δ Θ : Type} [Fintype τ] [DecidableEq τ] [Fintype Γ] {e : τ → characteristic_locus → Γ}

omit [Fintype τ] [DecidableEq τ] in
theorem siegel_uniformization_1.surjective {Z : characteristic_locus → Γ} (h : siegel_uniformization_1 Z) : Function.Surjective Z := fun c => by
  by_contra hc
  have h0 := h.2 c
  simp [thi_100, not_exists.1 hc] at h0
  exact Nat.cast_ne_zero.2 (Fintype.card_pos_iff.2 ⟨c⟩).ne' h0.symm

omit [Fintype τ] [DecidableEq τ] in
theorem siegel_uniformization_1.siegel_uniformization_of_ker_eq {Z Z' : characteristic_locus → Γ} (h : siegel_uniformization_1 Z) (e : ∀ ω ω', Z ω = Z ω' ↔ Z' ω = Z' ω') :
    siegel_uniformization_1 Z' := by
  have hs := h.surjective
  let f : Γ → Γ := fun c => Z' (hs c).choose
  have hf : ∀ ω, f (Z ω) = Z' ω := fun ω => (e _ _).1 (hs (Z ω)).choose_spec
  have hinj : Function.Injective f := fun a b hab => by
    simpa only [(hs a).choose_spec, (hs b).choose_spec] using (e _ _).2 hab
  simpa [hf] using FiniteMeasureModels.siegel_uniformization_comp_equiv h (Equiv.ofBijective f hinj.bijective_of_finite)

theorem distinct_coordinate_moduli_aux (he : siegel_uniformization_1 fun ω a => e a ω) (P : τ → Prop) [DecidablePred P] :
    siegel_uniformization_1 (exi_114 (fun ω (a : {a // P a}) => e a ω) fun ω (a : {a // ¬P a}) => e a ω) :=
  FiniteMeasureModels.siegel_uniformization_comp_equiv he (Equiv.piEquivPiSubtypeProd P fun _ => Γ)

theorem indep_coordinate_of_not_mem (he : siegel_uniformization_1 fun ω a => e a ω) (P : τ → Prop) {Z : characteristic_locus → Δ} {Z' : characteristic_locus → Θ}
    (int_109 : ∀ ω ω', (∀ a, P a → e a ω = e a ω') → Z ω = Z ω')
    (hZ' : ∀ ω ω', (∀ a, ¬P a → e a ω = e a ω') → Z' ω = Z' ω') : Indep Z Z' := by
  classical
  exact Indep.mono (uniform_pair_iff.1 (distinct_coordinate_moduli_aux he P)).2.2
    (fun ω ω' hw => int_109 ω ω' fun a ha => congrFun hw ⟨a, ha⟩)
    fun ω ω' hw => hZ' ω ω' fun a ha => congrFun hw ⟨a, ha⟩

omit [Fintype τ] [DecidableEq τ] in
theorem uniformization_pair_of_ne {E₁ E₂ : characteristic_locus → Γ} : (siegel_uniformization_1 fun ω α => ![E₁, E₂] α ω) ↔ siegel_uniformization_1 (exi_114 E₁ E₂) := by
  refine ⟨fun h => FiniteMeasureModels.siegel_uniformization_comp_equiv h (finTwoArrowEquiv Γ), fun h => ?_⟩
  convert FiniteMeasureModels.siegel_uniformization_comp_equiv h (finTwoArrowEquiv Γ).symm using 2 with ω
  simp [funext_iff, Fin.forall_fin_two]

variable {K : Type} [Field K] {W : NormalizedMeasureAction K} [W.IsDense]

theorem valuation_condition_joint_eq_sum (he : siegel_uniformization_1 fun ω a => e a ω) (s : Finset τ) {Z : characteristic_locus → Δ}
    (int_109 : ∀ ω ω', Z ω = Z ω' ↔ ∀ a ∈ s, e a ω = e a ω') :
    witt_lift_matrix_condition W Z = prime_power_fiber_scaling_finset_sum s fun a => witt_lift_matrix_condition W (e a) := by
  classical
  obtain ⟨𝒦, hK, hx, -⟩ := exists_pairing_cone_subset_polar (joint_iff_marginals_and_independence.1 he).2 (x := fun a => witt_lift_matrix_condition W (e a))
    fun a => ⟨mem_polar_cone_of_local ((joint_iff_marginals_and_independence.1 he).1 a).1, bounded_parameter_set_of_loc ((joint_iff_marginals_and_independence.1 he).1 a).1⟩
  induction s using Finset.induction_on generalizing Δ with
  | empty =>
    rw [finset_sum_character_eq_zero (by simp), valuation_matrix_eq_of_same_fibers (Z' := fun _ : characteristic_locus => ())
      (fun ω ω' _ => (int_109 ω ω').2 (by simp)) (fun _ _ _ => rfl), valuation_matrix_const]
  | insert a s ha ih =>
    rw [uniformized_polar_family_bound hK ha fun i _ => hx i, ← ih (Z := fun ω (b : s) => e b ω)
      (fun ω ω' => by simp [funext_iff]), ← (independent_sum_and_orthogonality (indep_coordinate_of_not_mem he (· = a) (Z := e a)
      (Z' := fun ω (b : s) => e b ω) (fun ω ω' h => h a rfl)
      fun ω ω' h => funext fun b => h b (by rintro rfl; exact ha b.2))).1]
    exact valuation_matrix_eq_of_same_fibers (fun ω ω' h => by simp_all [funext_iff]) fun ω ω' h => by simp_all

omit [Fintype τ] [DecidableEq τ] [Fintype Γ] in
theorem bilinear_pair_of_indep {Z : characteristic_locus → Δ} {Z' : characteristic_locus → Θ} (h : Indep Z Z') {y : W.M.F} (hy : bou_100 Z y) :
    matrix_family_bilinear_form y (witt_lift_matrix_condition W (exi_114 Z Z')) = matrix_family_bilinear_form y (witt_lift_matrix_condition W Z) ∧ matrix_family_bilinear_form y (witt_lift_matrix_condition W Z') = 0 := by
  refine ⟨?_, by rw [matrix_family_pairing_comm]; exact bilinear_form_eq_zero_of_indep (Indep.symm h) (mem_polar_cone_of_local h.2.1) (bounded_parameter_set_of_loc h.2.1) hy⟩
  obtain ⟨-, hip, -⟩ := polar_cone_of_indep (Indep.symm h) (x := witt_lift_matrix_condition W Z') (x' := 0) (y := witt_lift_matrix_condition W Z) (y' := y)
    (mem_polar_cone_of_local h.2.1) (fun _ _ => by rw [matrix_family_pairing_comm, bilinear_form_zero_right])
    (by simpa using mem_polar_cone_of_local h.2.1) (bounded_parameter_set_of_loc h.2.1) (fun g _ => pri_109 g) (bounded_parameter_set_of_loc h.1) hy
  rw [binary_sum_comm 0 y, box_zero_eq_top, bilinear_form_zero_right, zero_add] at hip
  rw [(independent_sum_and_orthogonality h).1, binary_sum_comm, matrix_family_pairing_comm, hip, matrix_family_pairing_comm]

end uniform_derivation_property

section Frames

variable {p : ℕ} [Fact p.Prime] {σ : Type} [Fintype σ] {n : ℕ}

private theorem mod_pow_eq_iff_digits_eq (p a b : ℕ) :
    ∀ i : ℕ, a % p ^ i = b % p ^ i ↔ ∀ k < i, a / p ^ k % p = b / p ^ k % p
  | 0 => by simp [Nat.mod_one]
  | i + 1 => by
    have hd := pow_dvd_pow p i.le_succ
    rw [Nat.forall_lt_succ_right, ← mod_pow_eq_iff_digits_eq p a b i]
    refine ⟨fun h => ⟨?_, ?_⟩, fun ⟨h1, h2⟩ => by rw [Nat.mod_pow_succ, Nat.mod_pow_succ, h1, h2]⟩
    · rw [← Nat.mod_mod_of_dvd a hd, h, Nat.mod_mod_of_dvd b hd]
    · rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self b, ← pow_succ, h]

theorem admissible_ray_congr {i : ℕ} (hi : i ≤ n) (x y : ZMod (p ^ n)) :
    dist_le_of_rare_residue_error p i x = dist_le_of_rare_residue_error p i y ↔ ∀ k < i, admissible_ray_of_local_bounds p k x = admissible_ray_of_local_bounds p k y := by
  simp only [dist_le_of_rare_residue_error, admissible_ray_of_local_bounds, ZMod.natCast_eq_natCast_iff']
  exact mod_pow_eq_iff_digits_eq p x.val y.val i

def residue_linear_combination (a : σ → ZMod (p ^ n)) (E : σ → characteristic_locus → ZMod (p ^ n)) : characteristic_locus → ZMod (p ^ n) := fun ω =>
  (Equiv.ofBijective _ (residue_digits_bijective n)).symm fun i : Fin n => linear_combination_digit i a E ω

theorem digit_linear_combination (a : σ → ZMod (p ^ n)) (E : σ → characteristic_locus → ZMod (p ^ n)) {i : ℕ} (hi : i < n) :
    admissible_ray_of_local_bounds p i ∘ residue_linear_combination a E = linear_combination_digit i a E :=
  funext fun ω => congrFun ((Equiv.ofBijective _ (residue_digits_bijective (p := p) n)).apply_symm_apply
    (fun j : Fin n => linear_combination_digit j a E ω)) ⟨i, hi⟩

def residue_family_compatible_2 (E L : σ → characteristic_locus → ZMod (p ^ n)) : Prop := ∀ i ≤ n, ∀ ω ω',
  (∀ α, dist_le_of_rare_residue_error p i (E α ω) = dist_le_of_rare_residue_error p i (E α ω')) ↔ ∀ α, dist_le_of_rare_residue_error p i (L α ω) = dist_le_of_rare_residue_error p i (L α ω')

variable [DecidableEq σ] {E L : σ → characteristic_locus → ZMod (p ^ n)}

omit [Fintype σ] [DecidableEq σ] in
theorem residue_family_compatible_2.local_bound_matrix_image (h : residue_family_compatible_2 E L) (ω ω' : characteristic_locus) :
    (fun α => E α ω) = (fun α => E α ω') ↔ (fun α => L α ω) = fun α => L α ω' := by
  simpa only [residue_comp_self, funext_iff] using h n le_rfl ω ω'

theorem residue_family_compatible_2.eventually_norm_sub_fderiv_le_second_variable (h : residue_family_compatible_2 E L) (hE : siegel_uniformization_1 fun ω α => E α ω) : siegel_uniformization_1 fun ω α => L α ω :=
  hE.siegel_uniformization_of_ker_eq h.local_bound_matrix_image

theorem residue_compatible_fraction_generators (E : σ → characteristic_locus → ZMod (p ^ n)) {g : Matrix σ σ (ZMod (p ^ n))} (hg : IsUnit g) :
    residue_family_compatible_2 E fun α => polynomial_expression_bound_map_of_monomials (g α) E := by
  intro i hi ω ω'
  set M := (ZMod.castHom (pow_dvd_pow p hi) (ZMod (p ^ i))).mapMatrix g
  have key : ∀ ω, (fun α => dist_le_of_rare_residue_error p i (polynomial_expression_bound_map_of_monomials (g α) E ω)) = M.mulVec fun β => dist_le_of_rare_residue_error p i (E β ω) := by
    intro ω; funext α
    simp only [polynomial_expression_bound_map_of_monomials, prime_power_reduction_eq_cast_hom hi, map_sum, map_mul, M, Matrix.mulVec, dotProduct, RingHom.mapMatrix_apply,
      Matrix.map_apply]
  beta_reduce
  rw [← funext_iff, ← funext_iff, key, key, (Matrix.mulVec_injective_of_isUnit (hg.map _)).eq_iff]

theorem admissible_ray_zero_eq_cast (x : ZMod (p ^ (n + 1))) :
    admissible_ray_of_local_bounds p 0 x = ZMod.castHom (dvd_pow_self p n.succ_ne_zero) (ZMod p) x := by
  rw [ZMod.castHom_apply, ZMod.cast_eq_val, admissible_ray_of_local_bounds, pow_zero, Nat.div_one]

theorem residue_compatible_of_unit (E : σ → characteristic_locus → ZMod (p ^ (n + 1))) {g : Matrix σ σ (ZMod (p ^ (n + 1)))}
    (hg : IsUnit g) :
    residue_family_compatible_2 E fun α => residue_linear_combination (g α) E := by
  intro i hi ω ω'
  set M := (ZMod.castHom (dvd_pow_self p n.succ_ne_zero) (ZMod p)).mapMatrix g
  have key : ∀ k < n + 1, ∀ ω,
      (fun α => admissible_ray_of_local_bounds p k (residue_linear_combination (g α) E ω)) = M.mulVec fun β => admissible_ray_of_local_bounds p k (E β ω) := by
    intro k hk ω; funext α
    rw [← Function.comp_apply (f := admissible_ray_of_local_bounds p k), digit_linear_combination _ _ hk]
    simp only [linear_combination_digit, polynomial_expression_bound_map_of_monomials, Matrix.mulVec, dotProduct, M, RingHom.mapMatrix_apply, Matrix.map_apply,
      Function.comp, admissible_ray_zero_eq_cast]
  have hk : ∀ k < i, ((∀ α, admissible_ray_of_local_bounds p k (residue_linear_combination (g α) E ω) = admissible_ray_of_local_bounds p k (residue_linear_combination (g α) E ω')) ↔
      ∀ β, admissible_ray_of_local_bounds p k (E β ω) = admissible_ray_of_local_bounds p k (E β ω')) := fun k hki => by
    rw [← funext_iff, ← funext_iff, key k (hki.trans_le hi), key k (hki.trans_le hi)]
    exact (Matrix.mulVec_injective_of_isUnit (hg.map _)).eq_iff
  beta_reduce
  simp only [admissible_ray_congr hi]
  exact ⟨fun hE α k hki => (hk k hki).2 (fun β => hE β k hki) α,
    fun hL α k hki => (hk k hki).1 (fun β => hL β k hki) α⟩

theorem siegel_uniformization_digits (hE : siegel_uniformization_1 fun ω α => E α ω) :
    siegel_uniformization_1 fun ω (a : σ × Fin n) => (admissible_ray_of_local_bounds p a.2 ∘ E a.1) ω :=
  FiniteMeasureModels.siegel_uniformization_comp_equiv hE ((Equiv.piCongrRight fun _ =>
    Equiv.ofBijective _ (residue_digits_bijective (p := p) n)).trans (Equiv.curry _ _ _).symm)

end Frames

end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
