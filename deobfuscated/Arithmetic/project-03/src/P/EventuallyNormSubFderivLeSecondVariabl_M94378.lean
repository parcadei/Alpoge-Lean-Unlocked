module

public import P.PolynomialExpressionBoundMapOfMonomial_M16159
public import P.SumCharacterMap_M52599

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
open MetricCone Had_100

section uniform_derivation_property
variable {τ Γ Δ Θ : Type} [Fintype τ] [DecidableEq τ] [Fintype Γ] {e : τ → characteristic_locus → Γ}

omit [Fintype τ] [DecidableEq τ] in
theorem siegel_uniformization_1.surjective {Z : characteristic_locus → Γ} (h : siegel_uniformization_1 Z) : Function.Surjective Z := fun c => by
  by_contra hc
  have : Nonempty Γ := ⟨c⟩
  have e := h.2 c
  rw [thi_100, Set.eq_empty_of_forall_notMem (s := {ω | Z ω = c}) fun ω hω => hc ⟨ω, hω⟩, measureReal_empty] at e
  exact (one_div_pos.2 (Nat.cast_pos.2 Fintype.card_pos)).ne e

omit [Fintype τ] [DecidableEq τ] in
theorem siegel_uniformization_1.siegel_uniformization_of_ker_eq {Z Z' : characteristic_locus → Γ} (h : siegel_uniformization_1 Z) (e : ∀ ω ω', Z ω = Z ω' ↔ Z' ω = Z' ω') : siegel_uniformization_1 Z' := by
  obtain ⟨r, hr⟩ := h.surjective.hasRightInverse
  have inj : Function.Injective (Z' ∘ r) := fun a b hab => by rw [← hr a, ← hr b]; exact (e _ _).2 hab
  have : Z' = Equiv.ofBijective _ (Finite.injective_iff_bijective.1 inj) ∘ Z :=
    funext fun ω => (e _ _).1 (hr (Z ω)).symm
  rw [this]
  exact h.comp (uniform_fibers_of_equiv _)

theorem distinct_coordinate_moduli_aux (he : siegel_uniformization_1 fun ω a => e a ω) (P : τ → Prop) [DecidablePred P] :
    siegel_uniformization_1 (exi_114 (fun ω (a : {a // P a}) => e a ω) fun ω (a : {a // ¬P a}) => e a ω) :=
  he.comp (uniform_fibers_of_equiv (Equiv.piEquivPiSubtypeProd P fun _ => Γ))

theorem indep_coordinate_of_not_mem (he : siegel_uniformization_1 fun ω a => e a ω) (P : τ → Prop) {Z : characteristic_locus → Δ} {Z' : characteristic_locus → Θ}
    (int_109 : ∀ ω ω', (∀ a, P a → e a ω = e a ω') → Z ω = Z ω')
    (hZ' : ∀ ω ω', (∀ a, ¬P a → e a ω = e a ω') → Z' ω = Z' ω') : Indep Z Z' := by
  classical
  exact (uniform_pair_iff.1 (distinct_coordinate_moduli_aux he P)).2.2.mono (fun ω ω' h => int_109 ω ω' fun a ha => congrFun h ⟨a, ha⟩)
    fun ω ω' h => hZ' ω ω' fun a ha => congrFun h ⟨a, ha⟩

omit [Fintype τ] [DecidableEq τ] in
theorem uniformization_pair_of_ne {E₁ E₂ : characteristic_locus → Γ} : (siegel_uniformization_1 fun ω α => ![E₁, E₂] α ω) ↔ siegel_uniformization_1 (exi_114 E₁ E₂) := by
  refine ⟨fun h => h.comp (uniform_fibers_of_equiv (finTwoArrowEquiv Γ)), fun h => ?_⟩
  convert h.comp (uniform_fibers_of_equiv (finTwoArrowEquiv Γ).symm) using 1
  funext ω α
  fin_cases α <;> rfl

variable {K : Type} [Field K] {W : NormalizedMeasureAction K} [W.IsDense]
theorem valuation_condition_joint_eq_sum (he : siegel_uniformization_1 fun ω a => e a ω) (s : Finset τ) {Z : characteristic_locus → Δ}
    (int_109 : ∀ ω ω', Z ω = Z ω' ↔ ∀ a ∈ s, e a ω = e a ω') : witt_lift_matrix_condition W Z = prime_power_fiber_scaling_finset_sum s fun a => witt_lift_matrix_condition W (e a) := by
  obtain ⟨eventually_norm_sub_fderiv_le_second_variable, ind⟩ := joint_iff_marginals_and_independence.1 he
  obtain ⟨𝒦, flat, mem, -⟩ := exists_pairing_cone_subset_polar (W := W) ind fun a => ⟨mem_polar_cone_of_local (eventually_norm_sub_fderiv_le_second_variable a).1, bounded_parameter_set_of_loc (eventually_norm_sub_fderiv_le_second_variable a).1⟩
  have key : witt_lift_matrix_condition W (fun ω (a : s) => e a ω) = prime_power_fiber_scaling_finset_sum s fun a => witt_lift_matrix_condition W (e a) := by
    clear int_109
    induction s using Finset.induction_on with
    | empty =>
      rw [sum_character_empty, ← valuation_matrix_const (W := W) ()]
      exact valuation_matrix_eq_of_same_fibers (fun _ _ _ => Subsingleton.elim _ _) fun _ _ _ => rfl
    | insert a s ha ih =>
      rw [uniformized_polar_family_bound flat ha fun b _ => mem b, ← ih, ← (independent_sum_and_orthogonality (indep_coordinate_of_not_mem he (· = a) (fun _ _ h => h a rfl)
        fun _ _ h => funext fun b : s => h b fun hb => ha (hb ▸ b.2))).1]
      refine valuation_matrix_eq_of_same_fibers (fun ω ω' h => funext fun b => ?_) fun ω ω' h => Prod.ext
        (congrFun h ⟨a, Finset.mem_insert_self a s⟩) (funext fun b => congrFun h ⟨b, Finset.mem_insert_of_mem b.2⟩)
      rcases Finset.mem_insert.1 b.2 with hb | hb
      · rw [hb]; exact congrArg Prod.fst h
      · exact congrFun (congrArg Prod.snd h) ⟨b, hb⟩
  rw [← key]
  exact valuation_matrix_eq_of_same_fibers (fun ω ω' h => (int_109 ω ω').2 fun a ha => congrFun h ⟨a, ha⟩)
    fun ω ω' h => funext fun a => (int_109 ω ω').1 h a a.2

omit [Fintype τ] [DecidableEq τ] [Fintype Γ] in
theorem bilinear_pair_of_indep {Z : characteristic_locus → Δ} {Z' : characteristic_locus → Θ} (h : Indep Z Z') {y : W.M.F} (hy : bou_100 Z y) :
    matrix_family_bilinear_form y (witt_lift_matrix_condition W (exi_114 Z Z')) = matrix_family_bilinear_form y (witt_lift_matrix_condition W Z) ∧ matrix_family_bilinear_form y (witt_lift_matrix_condition W Z') = 0 := by
  have zero : mem_polar_cone_1 (0 : W.M.F) := fun u _ => (bilinear_form_zero_left u).le
  have prod := (polar_cone_of_indep h.symm (mem_polar_cone_of_local h.2.1) zero (by simpa using mem_polar_cone_of_local h.2.1) (bounded_parameter_set_of_loc h.2.1)
    (box_cone_and_is_closed_of_bounded_parameters Z').1.zero (bounded_parameter_set_of_loc h.1) hy).2.1
  refine ⟨?_, by rw [matrix_family_pairing_comm, bilinear_form_eq_zero_of_indep h.symm (mem_polar_cone_of_local h.2.1) (bounded_parameter_set_of_loc h.2.1) hy]⟩
  rw [(independent_sum_and_orthogonality h).1, binary_sum_comm, matrix_family_pairing_comm, matrix_family_pairing_comm y]
  simpa using prod
end uniform_derivation_property

section Frames
variable {p : ℕ} [Fact p.Prime] {σ : Type} [Fintype σ] {n : ℕ}

theorem admissible_ray_congr {i : ℕ} (hi : i ≤ n) (x y : ZMod (p ^ n)) :
    dist_le_of_rare_residue_error p i x = dist_le_of_rare_residue_error p i y ↔ ∀ k < i, admissible_ray_of_local_bounds p k x = admissible_ray_of_local_bounds p k y := by
  refine ⟨fun h k hk => by rw [← ray_truncate_of_lt hk hi, h, ray_truncate_of_lt hk hi], fun h => (residue_digits_bijective i).1 ?_⟩
  funext k
  simp only [ray_truncate_of_lt k.2 hi, h k k.2]

def residue_linear_combination (a : σ → ZMod (p ^ n)) (E : σ → characteristic_locus → ZMod (p ^ n)) : characteristic_locus → ZMod (p ^ n) := fun ω =>
  (Equiv.ofBijective _ (residue_digits_bijective n)).symm fun i : Fin n => linear_combination_digit i a E ω
theorem digit_linear_combination (a : σ → ZMod (p ^ n)) (E : σ → characteristic_locus → ZMod (p ^ n)) {i : ℕ} (hi : i < n) :
    admissible_ray_of_local_bounds p i ∘ residue_linear_combination a E = linear_combination_digit i a E := funext fun ω =>
  congrFun ((Equiv.ofBijective _ (residue_digits_bijective n)).apply_symm_apply fun i : Fin n => linear_combination_digit i a E ω) ⟨i, hi⟩

def residue_family_compatible_2 (E L : σ → characteristic_locus → ZMod (p ^ n)) : Prop := ∀ i ≤ n, ∀ ω ω',
  (∀ α, dist_le_of_rare_residue_error p i (E α ω) = dist_le_of_rare_residue_error p i (E α ω')) ↔ ∀ α, dist_le_of_rare_residue_error p i (L α ω) = dist_le_of_rare_residue_error p i (L α ω')

variable [DecidableEq σ] {E L : σ → characteristic_locus → ZMod (p ^ n)}
omit [Fintype σ] [DecidableEq σ] in
theorem residue_family_compatible_2.local_bound_matrix_image (h : residue_family_compatible_2 E L) (ω ω' : characteristic_locus) :
    (fun α => E α ω) = (fun α => E α ω') ↔ (fun α => L α ω) = fun α => L α ω' := by
  simpa only [residue_comp_self, funext_iff] using h n le_rfl ω ω'
theorem residue_family_compatible_2.eventually_norm_sub_fderiv_le_second_variable (h : residue_family_compatible_2 E L) (hE : siegel_uniformization_1 fun ω α => E α ω) : siegel_uniformization_1 fun ω α => L α ω := hE.siegel_uniformization_of_ker_eq h.local_bound_matrix_image

private theorem eq_iff_weighted_sums_eq {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) {g : Matrix σ σ R} (hg : IsUnit g)
    (x y : σ → S) : (∀ α, x α = y α) ↔ ∀ α, ∑ β, φ (g α β) * x β = ∑ β, φ (g α β) * y β :=
  ⟨fun h α => by simp only [h], fun h => congrFun
    (Matrix.mulVec_injective_of_isUnit (hg.map φ.mapMatrix) (funext h))⟩

theorem residue_compatible_fraction_generators (E : σ → characteristic_locus → ZMod (p ^ n)) {g : Matrix σ σ (ZMod (p ^ n))} (hg : IsUnit g) :
    residue_family_compatible_2 E fun α => polynomial_expression_bound_map_of_monomials (g α) E := fun i hi ω ω' => by
  simpa only [prime_power_reduction_eq_cast_hom hi, polynomial_expression_bound_map_of_monomials, map_sum, map_mul] using eq_iff_weighted_sums_eq (ZMod.castHom (pow_dvd_pow p hi) _) hg _ _

theorem admissible_ray_zero_eq_cast (x : ZMod (p ^ (n + 1))) :
    admissible_ray_of_local_bounds p 0 x = ZMod.castHom (dvd_pow_self p n.succ_ne_zero) (ZMod p) x := by
  simp [admissible_ray_of_local_bounds]

theorem residue_compatible_of_unit (E : σ → characteristic_locus → ZMod (p ^ (n + 1))) {g : Matrix σ σ (ZMod (p ^ (n + 1)))} (hg : IsUnit g) :
    residue_family_compatible_2 E fun α => residue_linear_combination (g α) E := fun i hi ω ω' => by
  simp only [admissible_ray_congr hi]
  rw [forall_comm, forall_comm (α := σ)]
  refine forall_congr' fun k => ?_
  rw [forall_comm, forall_comm (α := σ)]
  refine forall_congr' fun hk => ?_
  have dg := fun α ω => congrFun (digit_linear_combination (g α) E (hk.trans_le hi)) ω
  simp only [Function.comp_apply] at dg
  simpa only [dg, linear_combination_digit, polynomial_expression_bound_map_of_monomials, admissible_ray_zero_eq_cast, Function.comp_apply] using eq_iff_weighted_sums_eq _ hg _ _

theorem siegel_uniformization_digits (hE : siegel_uniformization_1 fun ω α => E α ω) :
    siegel_uniformization_1 fun ω (a : σ × Fin n) => (admissible_ray_of_local_bounds p a.2 ∘ E a.1) ω :=
  hE.comp (uniform_fibers_of_equiv ((Equiv.arrowCongr (Equiv.refl σ) (Equiv.ofBijective _ (residue_digits_bijective n))).trans
    (Equiv.curry σ (Fin n) (ZMod p)).symm))
end Frames

end Ari_102.PrimeLocalAnalysis
