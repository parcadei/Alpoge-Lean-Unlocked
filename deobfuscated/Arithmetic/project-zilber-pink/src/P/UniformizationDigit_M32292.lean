module

public import P.InvariantFormMemBoundedCone_M35367

public import P.RealPlaceFactorCongr_M90316

namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.FiniteMeasureModels
export _root_.Ari_102.PrimeLocalAnalysis.FiniteMeasureModels (uniformizations_equivalent)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.FiniteMeasureModels
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
export _root_.Ari_102.PrimeLocalAnalysis (sum_univ_fin_two real_place_factor_empty real_place_factor_single_support uniformization_projective_transform)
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

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense]

private theorem projective_combination_ne_zero (v : OnePoint (ZMod p)) : projective_linear_combination_1 p (e p 0) (e p 1) v ≠ 0 := by
  intro h
  induction v using OnePoint.rec <;> simpa [projective_linear_combination_1, e] using congrArg (fun f : finite_coordinate_space p => (f 0, f 1)) h

private theorem projective_combination_gram_identity (v : OnePoint (ZMod p)) : projective_linear_combination (gram_form_eq_quadratic_of_sum p (.refl ℕ) (e p 0))
    (gram_form_eq_quadratic_of_sum p (.refl ℕ) (e p 1)) v = gram_form_eq_quadratic_of_sum p (.refl ℕ) (projective_linear_combination_1 p (e p 0) (e p 1) v) := by
  induction v using OnePoint.rec <;> funext ω <;> simp [projective_linear_combination, projective_linear_combination_1, form_add_period, gram_form_smul]

omit [W.IsDense] in
private theorem exists_common_indicator_scalar (D : CommonMeasureFamily W) {a b : characteristic_locus → ZMod p} (h : siegel_uniformization_1 (exi_114 a b)) :
    ∃ g : residue_coordinate_space, ∀ γ, measurable_bounded_on_fundamental_interval p γ → ∀ v, D.indicator_transform_at_six γ (projective_linear_combination a b v) =
      g • (D.B (.refl ℕ)).F γ (projective_linear_combination_1 p (e p 0) (e p 1) v) := by
  have h0 := PrimeMeasureEstimates_1.uniformization_of_pair_transform (ι := .refl ℕ) (PrimeMeasureEstimates_1.linear_independent_pair (p := p))
  obtain ⟨g, ha, hb⟩ :=
    FiniteMeasureModels.weight_three_modular_form_comparison h0.1 h.1 (FiniteMeasureModels.uniformizations_equivalent h0 h)
  refine ⟨g, fun γ hγ v => ?_⟩
  rw [D.link _ _ _ hγ (projective_combination_ne_zero v),
    D.eqv γ hγ g _ (PrimeMeasureEstimates_1.uniformization_slice (projective_combination_ne_zero v)), ← projective_combination_gram_identity v, ← ha, ← hb]
  induction v using OnePoint.rec <;> rfl

private theorem independence_of_admissible_point_1 (D : CommonMeasureFamily W) {u : W.M.F} (hu : admissible_point u) :
    (D.B (.refl ℕ)).independence_condition u := by
  refine (D.B _).independence_of_nonneg_pairings (fun d hd => ?_) fun φ hφ => ?_
  · have hf := PrimeMeasureEstimates_1.uniformization_slice (ι := .refl ℕ) hd
    rw [D.link _ 1 d PrimeMeasureEstimates_1.measurable_bounded_one hd, matrix_family_pairing_comm, ((D.equivariant_filtration_assignment_of_approx PrimeMeasureEstimates_1.measurable_bounded_one).preserved_under_nonneg_shift _ hf).bilinear_form_eq_zero_of_polar
      (((D.eqv 1 PrimeMeasureEstimates_1.measurable_bounded_one).exists_base_coordinates_of_galois_stable_line hf).parameter_condition_of_loc hf.1) hu]
  · obtain ⟨n, hn⟩ := (PrimeMeasureEstimates_1.eventually_bounded_filtration hφ).exists
    rw [show (D.B _).H 1 φ = PrimeMeasureEstimates_1.chart_index_value W (.refl ℕ) (Finset.range n) φ from
      D.finite_support_test _ φ n (PrimeMeasureEstimates_1.bounded_range_iff_tail_zero.1 hn) hφ.1, matrix_family_pairing_comm,
      (PrimeMeasureEstimates_1.chart_index_mem_polar_cone _ φ).bilinear_form_eq_zero_of_polar ⟨_, PrimeMeasureEstimates_1.extracted_indices_supported _ φ⟩ hu]

section FixedPairDecomposition

variable (D : CommonMeasureFamily W) {e e' : characteristic_locus → ZMod p} {γ γ' : ℝ → ℝ≥0}

variable (he : siegel_uniformization_1 (exi_114 e e')) (hγ : measurable_bounded_on_fundamental_interval p γ) (C : Finset (OnePoint (ZMod p)))
  (s : OnePoint (ZMod p))

include he hγ

theorem integral_square_identity : isi_100 (real_place_factor p C (fun v => D.indicator_transform_at_six γ (projective_linear_combination e e' v)) s) ^ 2 =
    ∫ μ, (exists_integrable_majorant C).choose μ (γ μ) ∂D.m := by
  obtain ⟨g, hg⟩ := exists_common_indicator_scalar D he
  simp only [hg γ hγ, ← smul_real_place_factor]
  rw [← pairing_self_eq_norm_sq, bilinear_form_smul_invariant_1, pairing_self_eq_norm_sq, ← D.multiplicity_eq_commutator_entry (.refl ℕ)]
  exact (exists_integrable_majorant C).choose_spec.2.2 _ _ _ _ PrimeMeasureEstimates_1.linear_independent_pair γ hγ s

theorem real_place_factor_add (hγ' : measurable_bounded_on_fundamental_interval p γ') (h0 : ∀ μ, γ μ * γ' μ = 0) :
    real_place_factor p C (fun v => D.indicator_transform_at_six (γ + γ') (projective_linear_combination e e' v)) s =
      real_place_factor p C (fun v => D.indicator_transform_at_six γ (projective_linear_combination e e' v)) s ⊞₂
        real_place_factor p C (fun v => D.indicator_transform_at_six γ' (projective_linear_combination e e' v)) s := by
  obtain ⟨g, hg⟩ := exists_common_indicator_scalar D he
  simp only [hg _ hγ, hg _ hγ', hg _ (hγ.add hγ'), ← smul_real_place_factor]
  rw [(D.B _).real_place_factor_decomposition PrimeMeasureEstimates_1.linear_independent_pair hγ hγ' h0, smul_box_add]

theorem real_place_factor_mem_polar : mem_polar_cone_1 (real_place_factor p C (fun v => D.indicator_transform_at_six γ (projective_linear_combination e e' v)) s) := by
  classical
  obtain ⟨g, hg⟩ := exists_common_indicator_scalar D he
  simp only [hg γ hγ, ← smul_real_place_factor]
  refine mem_polar_cone_1.g (fun u hu => ?_) g
  rcases C.eq_empty_or_nonempty with rfl | ⟨a, hC⟩
  · rw [real_place_factor_empty, bilinear_form_zero_left]
  have h := ((D.B _).bounded_parameter_restriction PrimeMeasureEstimates_1.linear_independent_pair hγ C (fun v => if v = a then u else 0)
    (fun v _ => by split_ifs; exacts [independence_of_admissible_point_1 D hu, (D.B _).admissible_locus_structure.cone.zero]) s).2
  rw [real_place_factor_single_support hC (fun v _ wed_100 => ite_eq_right_iff.2 fun h => absurd h wed_100),
    ite_eq_left_iff.2 fun h => absurd rfl h] at h
  exact h.le

omit [W.IsDense] in
theorem bounded_projective_indicator (v : OnePoint (ZMod p)) : bou_100 (exi_114 e e') (D.indicator_transform_at_six γ (projective_linear_combination e e' v)) :=
  ((D.eqv γ hγ).exists_base_coordinates_of_galois_stable_line ((uniformization_projective_transform he v).1.comp (prime_condition_of_surjective (AddMonoidHom.fst (ZMod p) (ZMod p))
    Prod.fst_surjective))).mono fun ω ω' h => congrArg Prod.fst ((uniformization_projective_transform he v).2.1 ω ω' h)

omit [W.IsDense] in
theorem bounded_projective_combination_1 : bou_100 (exi_114 e e') (real_place_factor p C (fun v => D.indicator_transform_at_six γ (projective_linear_combination e e' v)) s) :=
  (closed_fiber_cone_of_bounded (exi_114 e e')).fib C _ s fun v _ => bounded_projective_indicator D he hγ v

theorem indicator_transform_projective_cases :
    D.indicator_transform_at_six γ (projective_linear_combination e e' s) ⊞₂ D.indicator_transform_at_six γ (projective_cases e e' s) = D.indicator_transform_at_six γ e ⊞₂ D.indicator_transform_at_six γ e' := by
  obtain ⟨g, hg⟩ := exists_common_indicator_scalar D he
  have wed_100 := hg γ hγ
  induction s using OnePoint.rec with
  | infty => exact binary_sum_comm _ _
  | coe t =>
    have h₀ : D.indicator_transform_at_six γ e = _ := (funext fun ω => by simp [projective_linear_combination] :
      projective_linear_combination e e' ((0 : ZMod p) : OnePoint (ZMod p)) = e) ▸ wed_100 ((0 : ZMod p) : OnePoint (ZMod p))
    rw [wed_100, show D.indicator_transform_at_six γ (projective_cases e e' (t : OnePoint (ZMod p))) = _ from wed_100 OnePoint.infty, h₀,
      show D.indicator_transform_at_six γ e' = _ from wed_100 OnePoint.infty, ← smul_box_add, ← smul_box_add]
    congr 1
    rcases eq_or_ne t 0 with rfl | ht
    · rfl
    have hind : LinearIndependent (ZMod p) ![PrimeLocalAnalysis.e p 0, t • PrimeLocalAnalysis.e p 1] :=
      LinearIndependent.pair_iff.2 fun a b hab => by
        simpa [ht] using LinearIndependent.pair_iff.1 (PrimeMeasureEstimates_1.linear_independent_pair (p := p)) a (b * t)
          (by rwa [mul_smul])
    simp only [projective_linear_combination_1]
    rw [← (D.B _).invariant_under_nonzero_smul hγ ht (PrimeLocalAnalysis.e p 1), (D.B _).add_independent_shear_invariant hγ hind, zero_smul, add_zero]

end FixedPairDecomposition

section Frames

variable {n : ℕ}

omit [W.IsDense] in
theorem InvariantIndicatorCone.residue_profiles_mem_compact {D : CommonMeasureFamily W} {E₁ E₂ : characteristic_locus → ZMod (p ^ n)} {𝒦 : Set W.M.F}
    (h : InvariantIndicatorCone D ![E₁, E₂] 𝒦) {γ : ℕ → ℝ → ℝ≥0} (hγ : ∀ i, measurable_bounded_on_fundamental_interval p (γ i)) :
    PrimeLocalAnalysis.residue_profile_mem D n γ E₁ ∈ 𝒦 ∧ PrimeLocalAnalysis.residue_profile_mem D n γ E₂ ∈ 𝒦 :=
  ⟨h.residue_profile_mem hγ 0, h.residue_profile_mem hγ 1⟩

def projective_line_representative (R : Type) [CommRing R] : OnePoint (ZMod p) → Matrix (Fin 2) (Fin 2) R
  | OnePoint.infty => !![0, 1; 1, 0]
  | (s : ZMod p) => !![1, s.val; 0, 1]

def projective_residue_combination (E₁ E₂ : characteristic_locus → ZMod (p ^ n)) (s : OnePoint (ZMod p)) : characteristic_locus → ZMod (p ^ n) :=
  residue_linear_combination (projective_line_representative _ s 0) ![E₁, E₂]

omit [Fact p.Prime] in
theorem projective_line_representative_is_unit (R : Type) [CommRing R] (s : OnePoint (ZMod p)) :
    IsUnit (projective_line_representative R s) := by
  rw [Matrix.isUnit_iff_isUnit_det]; cases s <;> simp [projective_line_representative]

omit [Fact p.Prime] in
theorem projective_representative_eval {R : Type} [CommRing R] (E₁ E₂ : characteristic_locus → R) (s : OnePoint (ZMod p)) :
    polynomial_expression_bound_map_of_monomials (projective_line_representative R s 0) ![E₁, E₂] = projective_linear_combination E₁ E₂ s ∧
      polynomial_expression_bound_map_of_monomials (projective_line_representative R s 1) ![E₁, E₂] = projective_cases E₁ E₂ s := by
  cases s <;> constructor <;> funext ω <;> simp [polynomial_expression_bound_map_of_monomials, projective_line_representative, projective_linear_combination, projective_cases]

variable (E₁ E₂ : characteristic_locus → ZMod (p ^ (n + 1))) (s : OnePoint (ZMod p))

theorem admissible_ray_composition {i : ℕ} (hi : i < n + 1) :
    admissible_ray_of_local_bounds p i ∘ projective_residue_combination E₁ E₂ s = projective_linear_combination (admissible_ray_of_local_bounds p i ∘ E₁) (admissible_ray_of_local_bounds p i ∘ E₂) s := by
  rw [projective_residue_combination, digit_linear_combination _ _ hi]
  funext ω
  cases s with
  | infty => simp [linear_combination_digit, polynomial_expression_bound_map_of_monomials, projective_line_representative, projective_linear_combination, admissible_ray_zero_eq_cast]
  | coe x =>
    simp [linear_combination_digit, polynomial_expression_bound_map_of_monomials, projective_line_representative, projective_linear_combination, admissible_ray_zero_eq_cast]
    left
    rw [ZMod.cast_eq_val x, ZMod.cast_eq_val, ZMod.val_natCast, Nat.mod_eq_of_lt,
      ZMod.natCast_zmod_val]
    exact (ZMod.val_lt x).trans_le (Nat.le_self_pow (by omega) p)

omit [Fact p.Prime] in
theorem projective_cases_comp_ray (i : ℕ) :
    admissible_ray_of_local_bounds p i ∘ projective_cases E₁ E₂ s = projective_cases (admissible_ray_of_local_bounds p i ∘ E₁) (admissible_ray_of_local_bounds p i ∘ E₂) s := by
  cases s <;> rfl

private theorem projective_linear_combination_eq_cases : residue_linear_combination (projective_line_representative _ s 1) ![E₁, E₂] = projective_cases E₁ E₂ s := by
  funext ω
  refine (residue_digits_bijective (p := p) (n + 1)).1 (funext fun k => ?_)
  have h := congrFun (digit_linear_combination (projective_line_representative _ s 1) ![E₁, E₂] k.2) ω
  simp only [Function.comp_apply] at h ⊢
  rw [h]
  cases s <;> simp [linear_combination_digit, polynomial_expression_bound_map_of_monomials, projective_line_representative, projective_cases, admissible_ray_zero_eq_cast]

theorem projective_pair_compatible : residue_family_compatible_2 ![E₁, E₂] ![projective_residue_combination E₁ E₂ s, projective_cases E₁ E₂ s] := by
  convert residue_compatible_of_unit ![E₁, E₂] (projective_line_representative_is_unit _ s) using 1
  funext α
  fin_cases α
  exacts [rfl, (projective_linear_combination_eq_cases E₁ E₂ s).symm]

variable {E₁ E₂} {D : CommonMeasureFamily W} (hE : siegel_uniformization_1 (exi_114 E₁ E₂))

include hE

theorem trace_bound_of_residue_combination : siegel_uniformization_1 (exi_114 (projective_residue_combination E₁ E₂ s) (projective_cases E₁ E₂ s)) :=
  uniformization_pair_of_ne.1 ((projective_pair_compatible E₁ E₂ s).eventually_norm_sub_fderiv_le_second_variable (uniformization_pair_of_ne.2 hE))

theorem uniformization_digit {i : ℕ} (hi : i < n + 1) : siegel_uniformization_1 (exi_114 (admissible_ray_of_local_bounds p i ∘ E₁) (admissible_ray_of_local_bounds p i ∘ E₂)) :=
  (siegel_uniformization_digits (uniformization_pair_of_ne.2 hE)).comp (prime_condition_of_surjective
    ((Pi.evalAddMonoidHom (fun _ : Fin 2 × Fin (n + 1) => ZMod p) (0, ⟨i, hi⟩)).prod
      (Pi.evalAddMonoidHom (fun _ : Fin 2 × Fin (n + 1) => ZMod p) (1, ⟨i, hi⟩)))
    fun binary_component => ⟨fun a => if a.1 = 0 then binary_component.1 else binary_component.2, by simp⟩)

theorem measurable_corner_bounds (hp : 3 ≤ p) {γ γ' : ℕ → ℝ → ℝ≥0} (hγ : ∀ i, measurable_bounded_on_fundamental_interval p (γ i))
    (hγ' : ∀ i, measurable_bounded_on_fundamental_interval p (γ' i)) {x y : W.M.F} (hx : bou_100 (projective_linear_combination E₁ E₂ s) x)
    (hy : bou_100 (projective_cases E₁ E₂ s) y)
    (mem_succ_of_bounded_iteration : SquareCornerBounds (invariant_form_matrix W _ (projective_linear_combination E₁ E₂ s)) x (residue_profile_mem D _ γ (projective_linear_combination E₁ E₂ s)))
    (ny : SquareCornerBounds (invariant_form_matrix W _ (projective_cases E₁ E₂ s)) y (residue_profile_mem D _ γ' (projective_cases E₁ E₂ s))) :
    SquareCornerBounds (observable_family_value W _ ![E₁, E₂]) (x ⊞₂ y)
      (residue_profile_mem D _ γ (projective_residue_combination E₁ E₂ s) ⊞₂ residue_profile_mem D _ γ' (projective_cases E₁ E₂ s)) := by
  have hl := projective_representative_eval E₁ E₂ s
  simpa only [sum_univ_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    projective_linear_combination_eq_cases, projective_residue_combination] using fundamental_interval_parameter_bound (D := D) (uniformization_pair_of_ne.2 hE)
      (projective_line_representative_is_unit _ s) (γ := ![γ, γ']) (Fin.forall_fin_two.2 ⟨hγ, hγ'⟩) (x := ![x, y])
      (Fin.forall_fin_two.2 ⟨hl.1 ▸ hx, hl.2 ▸ hy⟩) (Fin.forall_fin_two.2 ⟨hl.1 ▸ mem_succ_of_bounded_iteration, hl.2 ▸ ny⟩) hp

theorem residue_profile_additive {δ : ℕ → ℝ → ℝ≥0} (hδ : ∀ i, measurable_bounded_on_fundamental_interval p (δ i)) :
    residue_profile_mem D _ δ (projective_residue_combination E₁ E₂ s) ⊞₂ residue_profile_mem D _ δ (projective_cases E₁ E₂ s) =
      residue_profile_mem D _ δ E₁ ⊞₂ residue_profile_mem D _ δ E₂ := by
  obtain ⟨K₁, h₁⟩ := exists_common_uniform_family D (uniformization_pair_of_ne.2 hE)
  obtain ⟨K₂, h₂⟩ := exists_common_uniform_family D (uniformization_pair_of_ne.2 (trace_bound_of_residue_combination s hE))
  have hb {F K} (h : InvariantIndicatorCone D F K) (a : Fin 2) (i) (hi : i ∈ Finset.range (n + 1)) :
      D.indicator_transform_at_six (δ i) (admissible_ray_of_local_bounds p i ∘ F a) ∈ K := h.indicator_transform_at_six (hδ i) a i (Finset.mem_range.1 hi)
  refine (h₂.flat.pair_finset_sum (hb h₂ 0) (hb h₂ 1)).symm.trans
    ((finset_sum_character_congr_1 fun i hi => ?_).trans (h₁.flat.pair_finset_sum (hb h₁ 0) (hb h₁ 1)))
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [admissible_ray_composition E₁ E₂ s (Finset.mem_range.1 hi), projective_cases_comp_ray]
  exact indicator_transform_projective_cases D (uniformization_digit hE (Finset.mem_range.1 hi)) (hδ i) s

end Frames

end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
