import Mathlib
import P.ValuativeRankOneBounds_M62595
import P.DifferentialMemClosureOfUniformizer_M04783
import P.VanishingOfManyCurvePoints_M04592
import P.DetDenNeZero_M11879

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AnalyticFieldExtensions_1.Z.AnalyticExtension_1

open EllipticFunctionArithmetic (complex_polynomial_relation IsCM_1)

noncomputable section


theorem eventually_exists_fixed_witness (h2f : analytic_field_condition_9) {β : Type} [Finite β] [Nonempty β] {Q : ℕ → β → Prop}
    (h : ∀ᶠ m in hyp, ∃ d, Q m d) : ∃ d, ∀ᶠ m in hyp, Q m d := by
  classical
  obtain ⟨b, hb⟩ := h2f β (fun m => if hm : ∃ d, Q m d then hm.choose else Classical.arbitrary β)
  refine ⟨b, (h.and hb).mono fun m hm => ?_⟩
  obtain ⟨hm1, par_101⟩ := hm
  rw [dif_pos hm1] at par_101
  exact par_101 ▸ hm1.choose_spec

theorem eventually_exists_choice_1 {β : Type} [Nonempty β] {Q : ℕ → β → Prop}
    (h : ∀ᶠ m in hyp, ∃ d, Q m d) : ∃ d : ℕ → β, ∀ᶠ m in hyp, Q m (d m) := by
  classical
  refine ⟨fun m => if hm : ∃ d, Q m d then hm.choose else Classical.arbitrary β,
    h.mono fun m hm => ?_⟩
  simp only [dif_pos hm]
  exact hm.choose_spec

abbrev integer_exponent_data : Type := FractionRing analytic_on_complex_ball

open Classical in
def toM (f : analytic_parameter_space → ℂ) : integer_exponent_data := if h : f ∈ analytic_on_complex_ball then algebraMap analytic_on_complex_ball integer_exponent_data ⟨f, h⟩ else 0

theorem to_fraction_eq_algebra_map {f : analytic_parameter_space → ℂ} (h : f ∈ analytic_on_complex_ball) : toM f = algebraMap analytic_on_complex_ball integer_exponent_data ⟨f, h⟩ := by
  rw [toM, dif_pos h]

theorem to_map_eq_iff {f g : analytic_parameter_space → ℂ} (hf : f ∈ analytic_on_complex_ball) (hg : g ∈ analytic_on_complex_ball) : toM f = toM g ↔ f = g := by
  rw [to_fraction_eq_algebra_map hf, to_fraction_eq_algebra_map hg]
  constructor
  · intro h
    exact congrArg Subtype.val (IsFractionRing.injective analytic_on_complex_ball integer_exponent_data h)
  · intro h
    subst h
    rfl

theorem to_meromorphic_eq_zero_iff {f : analytic_parameter_space → ℂ} (hf : f ∈ analytic_on_complex_ball) : toM f = 0 ↔ f = 0 := by
  rw [to_fraction_eq_algebra_map hf]
  constructor
  · intro h
    exact congrArg Subtype.val (IsFractionRing.injective analytic_on_complex_ball integer_exponent_data (h.trans (map_zero _).symm))
  · intro h
    subst h
    exact map_zero (algebraMap analytic_on_complex_ball integer_exponent_data)

theorem algebra_map_mem_of_abs_le_one (c : ℂ) : (fun _ : analytic_parameter_space => c) ∈ analytic_on_complex_ball := analytic_on_complex_ball.algebraMap_mem c

theorem constant_to_algebra_map (c : ℂ) : toM (fun _ => c) = algebraMap ℂ integer_exponent_data c := by
  rw [to_fraction_eq_algebra_map (algebra_map_mem_of_abs_le_one c), IsScalarTower.algebraMap_apply ℂ analytic_on_complex_ball integer_exponent_data]
  rfl

theorem to_model_mul {f g : analytic_parameter_space → ℂ} (hf : f ∈ analytic_on_complex_ball) (hg : g ∈ analytic_on_complex_ball) : toM (f * g) = toM f * toM g := by
  rw [to_fraction_eq_algebra_map hf, to_fraction_eq_algebra_map hg, to_fraction_eq_algebra_map (analytic_on_complex_ball.mul_mem hf hg), ← map_mul]
  rfl

theorem analytic_image_add {f g : analytic_parameter_space → ℂ} (hf : f ∈ analytic_on_complex_ball) (hg : g ∈ analytic_on_complex_ball) : toM (f + g) = toM f + toM g := by
  rw [to_fraction_eq_algebra_map hf, to_fraction_eq_algebra_map hg, to_fraction_eq_algebra_map (analytic_on_complex_ball.add_mem hf hg), ← map_add]
  rfl

theorem to_m_sub {f g : analytic_parameter_space → ℂ} (hf : f ∈ analytic_on_complex_ball) (hg : g ∈ analytic_on_complex_ball) : toM (f - g) = toM f - toM g := by
  rw [to_fraction_eq_algebra_map hf, to_fraction_eq_algebra_map hg, to_fraction_eq_algebra_map (analytic_on_complex_ball.sub_mem hf hg), ← map_sub]
  rfl

theorem to_matrix_pow {f : analytic_parameter_space → ℂ} (hf : f ∈ analytic_on_complex_ball) (k : ℕ) : toM (f ^ k) = toM f ^ k := by
  rw [to_fraction_eq_algebra_map hf, to_fraction_eq_algebra_map (analytic_on_complex_ball.pow_mem hf k), ← map_pow]
  rfl

theorem polynomial_eval_analytic_image {σ : Type} (P : MvPolynomial σ ℂ) (f : σ → analytic_parameter_space → ℂ) (hf : ∀ j, f j ∈ analytic_on_complex_ball) :
    (fun s => MvPolynomial.eval (fun j => f j s) P) ∈ analytic_on_complex_ball ∧
      MvPolynomial.eval₂ (algebraMap ℂ integer_exponent_data) (fun j => toM (f j)) P =
        toM (fun s => MvPolynomial.eval (fun j => f j s) P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.eval_C, MvPolynomial.eval₂_C]
    exact ⟨algebra_map_mem_of_abs_le_one a, (constant_to_algebra_map a).symm⟩
  | add p q hp hq =>
    have e : (fun s => MvPolynomial.eval (fun j => f j s) (p + q)) =
        (fun s => MvPolynomial.eval (fun j => f j s) p) +
          (fun s => MvPolynomial.eval (fun j => f j s) q) := by
      funext s
      simp
    rw [e, MvPolynomial.eval₂_add, hp.2, hq.2, analytic_image_add hp.1 hq.1]
    exact ⟨analytic_on_complex_ball.add_mem hp.1 hq.1, rfl⟩
  | mul_X p j hp =>
    have e : (fun s => MvPolynomial.eval (fun j => f j s) (p * MvPolynomial.X j)) =
        (fun s => MvPolynomial.eval (fun j => f j s) p) * f j := by
      funext s
      simp
    rw [e, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, hp.2, to_model_mul hp.1 (hf j)]
    exact ⟨analytic_on_complex_ball.mul_mem hp.1 (hf j), rfl⟩

theorem germ_polynomial_evaluation {β : Type} [CommRing β] {σ : Type} (P : MvPolynomial σ ℂ) (f : ℂ →+* β)
    (g : ℂ →+* AnalyticFieldExtensions_1.Z.DirectionalValuationData β) (hg : ∀ a, g a = ((fun _ => f a : ℕ → β) : AnalyticFieldExtensions_1.Z.DirectionalValuationData β)) (u : ℕ → σ → β) :
    MvPolynomial.eval₂ g (fun j => ((fun m => u m j : ℕ → β) : AnalyticFieldExtensions_1.Z.DirectionalValuationData β)) P =
      ((fun m => MvPolynomial.eval₂ f (u m) P : ℕ → β) : AnalyticFieldExtensions_1.Z.DirectionalValuationData β) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.eval₂_C]
    exact hg a
  | add p q hp hq =>
    simp only [MvPolynomial.eval₂_add, hp, hq]
    rfl
  | mul_X p j hp =>
    simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, hp]
    rfl

theorem class_eq_zero_iff_eventually_zero {β : Type} [Zero β] (u : ℕ → β) :
    ((u : ℕ → β) : AnalyticFieldExtensions_1.Z.DirectionalValuationData β) = 0 ↔ ∀ᶠ m in hyp, u m = 0 := by
  rw [← Filter.Germ.coe_zero, Filter.Germ.coe_eq]
  rfl

def exists_uniform_exponent_for_scaled_adjoint {com_109 : IntermediateField ℚ ℂ} (hQb : algebraicClosure ℚ ℂ ≤ com_109) {n : ℕ} (i k : Fin n)
    (Ψ : Polynomial (Polynomial EllipticFunctionArithmetic.Alg_100)) : MvPolynomial (Fin n) com_109 :=
  Polynomial.eval₂ (Polynomial.eval₂RingHom
    (MvPolynomial.C.comp (IntermediateField.inclusion hQb).toRingHom) (MvPolynomial.X i))
    (MvPolynomial.X k) Ψ

theorem aeval_eq_iterated_eval_1 {com_109 : IntermediateField ℚ ℂ} (hQb : algebraicClosure ℚ ℂ ≤ com_109) {n : ℕ}
    (i k : Fin n) (Ψ : Polynomial (Polynomial EllipticFunctionArithmetic.Alg_100)) (v : Fin n → ℂ) :
    MvPolynomial.aeval v (exists_uniform_exponent_for_scaled_adjoint hQb i k Ψ) =
      Polynomial.evalEval (v i) (v k) (EllipticFunctionArithmetic.C.complexify_bivariate_polynomial EllipticFunctionArithmetic.Alg_100 Ψ) := by
  have key : ((MvPolynomial.aeval v).toRingHom.comp
      (Polynomial.eval₂RingHom (Polynomial.eval₂RingHom
        (MvPolynomial.C.comp (IntermediateField.inclusion hQb).toRingHom) (MvPolynomial.X i))
        (MvPolynomial.X k))) =
      (Polynomial.evalEvalRingHom (v i) (v k)).comp (EllipticFunctionArithmetic.C.complexify_bivariate_polynomial EllipticFunctionArithmetic.Alg_100) := by
    apply Polynomial.ringHom_ext
    · intro q
      have h2 : (((MvPolynomial.aeval v).toRingHom.comp
          (Polynomial.eval₂RingHom (Polynomial.eval₂RingHom
            (MvPolynomial.C.comp (IntermediateField.inclusion hQb).toRingHom) (MvPolynomial.X i))
            (MvPolynomial.X k))).comp Polynomial.C) =
          (((Polynomial.evalEvalRingHom (v i) (v k)).comp (EllipticFunctionArithmetic.C.complexify_bivariate_polynomial EllipticFunctionArithmetic.Alg_100)).comp
            Polynomial.C) := by
        apply Polynomial.ringHom_ext
        · intro c
          simp [EllipticFunctionArithmetic.C.complexify_bivariate_polynomial]
        · simp [EllipticFunctionArithmetic.C.complexify_bivariate_polynomial]
      exact RingHom.congr_fun h2 q
    · simp [EllipticFunctionArithmetic.C.complexify_bivariate_polynomial]
  have := RingHom.congr_fun key Ψ
  simpa [exists_uniform_exponent_for_scaled_adjoint, Polynomial.coe_evalEvalRingHom] using this

theorem polynomial_vanishing_transfer (matrix_geometry_identity : EllipticFunctionArithmetic.C.vanishing_of_many_curve_points_2) {com_109 : IntermediateField ℚ ℂ}
    (hQb : algebraicClosure ℚ ℂ ≤ com_109) {n : ℕ} {ι : Type} [Nonempty ι] (p : ι → Fin n → ℂ)
    (q : Fin n → ℂ)
    (h : ∀ F : MvPolynomial (Fin n) com_109, (∀ s, MvPolynomial.aeval (p s) F = 0) →
      MvPolynomial.aeval q F = 0)
    (N : ℕ) (i k : Fin n) (hN : ∀ s, complex_polynomial_relation N (p s i) (p s k)) : complex_polynomial_relation N (q i) (q k) := by
  have hN1 : 1 ≤ N := by
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · subst h0
      exact absurd (hN (Classical.arbitrary ι)) (EllipticFunctionArithmetic.not_complex_relation_zero _ _)
    · exact h0
  obtain ⟨r, Ψ, hΨ⟩ := matrix_geometry_identity N hN1
  rw [hΨ]
  intro j
  have := h (exists_uniform_exponent_for_scaled_adjoint hQb i k (Ψ j)) (fun s => by rw [aeval_eq_iterated_eval_1]; exact (hΨ _ _).1 (hN s) j)
  rwa [aeval_eq_iterated_eval_1] at this

theorem complex_factor_eq_eisenstein_quotient {z : ℂ} (h : 0 < z.im) : AnalyticFieldExtensions_1.complex_differential_factor z = EllipticFunctionArithmetic.complex_differential_factor z := by
  rw [AnalyticFieldExtensions_1.complex_differential_factor, dif_pos h, ← EllipticFunctionArithmetic.complex_restrict_upper_half_plane ⟨z, h⟩]

theorem analytic_parameter_space_uncountable_1 : ¬ (Set.univ : Set analytic_parameter_space).Countable := by
  rw [Set.countable_univ_iff]
  intro hc
  have h1 := Cardinal.mk_le_aleph0_iff.2 hc
  rw [Cardinal.mk_Ioo_real (by norm_num : (0 : ℝ) < 1)] at h1
  exact absurd h1 (not_le.2 Cardinal.aleph0_lt_continuum)

theorem mobius_relation_of_modular_relation (h_le_2024 : rank_one_analytic_subfield_condition) (blo_104 : EllipticFunctionArithmetic.J.polynomial_matrix_bound_1) {f g : analytic_parameter_space → ℂ} (hf : f ∈ analytic_on_complex_ball) (hg : g ∈ analytic_on_complex_ball)
    (hfi : ∀ s, 0 < (f s).im) (hgi : ∀ s, 0 < (g s).im) (N : ℕ)
    (hN : ∀ s, complex_polynomial_relation N (AnalyticFieldExtensions_1.complex_differential_factor (f s)) (AnalyticFieldExtensions_1.complex_differential_factor (g s))) :
    ∃ M : Matrix (Fin 2) (Fin 2) ℤ, 0 < M.det ∧
      ∀ s, (M 0 0 : ℂ) * f s + (M 0 1 : ℂ) = g s * ((M 1 0 : ℂ) * f s + (M 1 1 : ℂ)) := by
  classical
  have hex : ∀ s, ∃ M : Matrix (Fin 2) (Fin 2) ℤ, EllipticFunctionArithmetic.mobius_relation M (f s) (g s) := fun s => by
    obtain ⟨M, -, -, hM⟩ := blo_104 N (f s) (g s) (hfi s) (hgi s)
      (by rw [← complex_factor_eq_eisenstein_quotient (hfi s), ← complex_factor_eq_eisenstein_quotient (hgi s)]; exact hN s)
    exact ⟨M, hM⟩
  choose Mf hMf using hex
  have hlo_133 : ∃ M, ¬ {s | Mf s = M}.Countable := by
    by_contra hcon
    push Not at hcon
    apply analytic_parameter_space_uncountable_1
    have e : (Set.univ : Set analytic_parameter_space) = ⋃ M, {s | Mf s = M} := by
      ext s
      simp
    rw [e]
    have : Countable (Matrix (Fin 2) (Fin 2) ℤ) :=
      inferInstanceAs (Countable (Fin 2 → Fin 2 → ℤ))
    exact Set.countable_iUnion hcon
  obtain ⟨M, hM⟩ := hlo_133
  obtain ⟨s0, hs0⟩ : {s | Mf s = M}.Nonempty :=
    Set.nonempty_iff_ne_empty.2 (fun he => hM (he ▸ Set.countable_empty))
  refine ⟨M, ?_, ?_⟩
  · have h0 := (hMf s0).1
    rwa [show Mf s0 = M from hs0] at h0
  · let h : analytic_parameter_space → ℂ := fun s =>
      (M 0 0 : ℂ) * f s + (M 0 1 : ℂ) - g s * ((M 1 0 : ℂ) * f s + (M 1 1 : ℂ))
    have hmem : h ∈ analytic_on_complex_ball :=
      analytic_on_complex_ball.sub_mem (analytic_on_complex_ball.add_mem (analytic_on_complex_ball.mul_mem (algebra_map_mem_of_abs_le_one _) hf) (algebra_map_mem_of_abs_le_one _))
        (analytic_on_complex_ball.mul_mem hg (analytic_on_complex_ball.add_mem (analytic_on_complex_ball.mul_mem (algebra_map_mem_of_abs_le_one _) hf) (algebra_map_mem_of_abs_le_one _)))
    have hz : h = 0 := by
      by_contra eva_108
      refine hM (Set.Countable.mono (fun s hs => ?_) (h_le_2024 h hmem eva_108))
      have hs' : Mf s = M := hs
      have h1 := (hMf s).2
      rw [hs'] at h1
      show h s = 0
      simp only [h]
      rw [h1]
      ring
    intro s
    have h2 := congrFun hz s
    simp only [h, Pi.zero_apply] at h2
    exact sub_eq_zero.1 h2

theorem differential_factor_mem_analytic (h4 : coordinate_valuation_1) {f : analytic_parameter_space → ℂ} (hf : f ∈ analytic_on_complex_ball) (hfi : ∀ s, 0 < (f s).im) :
    (fun s => AnalyticFieldExtensions_1.complex_differential_factor (f s)) ∈ analytic_on_complex_ball := by
  obtain ⟨-, -, hQ, hR, exists_ad_nilpotent_eigenvector_of_row_pairings, -⟩ := h4 f hf hfi
  have hQ' : (fun s => ModularForm.E₄ (⟨f s, hfi s⟩ : UpperHalfPlane)) ∈ analytic_function_family := hQ
  have hR' : (fun s => ModularForm.E₆ (⟨f s, hfi s⟩ : UpperHalfPlane)) ∈ analytic_function_family := hR
  obtain ⟨GroupActions, h_loc_3372, hQe⟩ := hQ'
  obtain ⟨submodule_valuation_approximation_condition, hne_107, h_loc_23339⟩ := hR'
  have eva_108 : ∀ s : analytic_parameter_space, GroupActions s ^ 3 - submodule_valuation_approximation_condition s ^ 2 ≠ 0 := fun s => by
    have hp := exists_ad_nilpotent_eigenvector_of_row_pairings s
    simp only at hp
    have e1 : ModularForm.E₄ (⟨f s, hfi s⟩ : UpperHalfPlane) = GroupActions s := hQe s
    have e2 : ModularForm.E₆ (⟨f s, hfi s⟩ : UpperHalfPlane) = submodule_valuation_approximation_condition s := h_loc_23339 s
    rw [← e1, ← e2]
    exact sub_ne_zero.2 hp.2.2.2.1
  change _ ∈ analytic_function_family
  refine ⟨fun t => 1728 * GroupActions t ^ 3 / (GroupActions t ^ 3 - submodule_valuation_approximation_condition t ^ 2), fun t ht => ?_, fun s => ?_⟩
  · have h1 : AnalyticAt ℝ (fun t => GroupActions t ^ 3) t := (h_loc_3372 t ht).pow 3
    have h2 : AnalyticAt ℝ (fun t => submodule_valuation_approximation_condition t ^ 2) t := (hne_107 t ht).pow 2
    exact (analyticAt_const.mul h1).div (h1.sub h2) (eva_108 ⟨t, ht⟩)
  · have hp := exists_ad_nilpotent_eigenvector_of_row_pairings s
    simp only [AnalyticFieldExtensions_1.coordinate_combination] at hp
    have e1 : ModularForm.E₄ (⟨f s, hfi s⟩ : UpperHalfPlane) = GroupActions s := hQe s
    have e2 : ModularForm.E₆ (⟨f s, hfi s⟩ : UpperHalfPlane) = submodule_valuation_approximation_condition s := h_loc_23339 s
    show AnalyticFieldExtensions_1.complex_differential_factor (f s) = 1728 * GroupActions s ^ 3 / (GroupActions s ^ 3 - submodule_valuation_approximation_condition s ^ 2)
    rw [← hp.2.2.2.2, e1, e2]

theorem trdeg_le_encard_of_subset_adjoin {C F : Type} [Field C] [Field F] [Algebra C F] (A B : Set F)
    (h : ∀ a ∈ A, a ∈ IntermediateField.adjoin C B) : AnalyticFieldExtensions_1.exi_111 C A ≤ B.encard := by
  have h1 := AnalyticFieldExtensions_1.S.IntermediateFieldPolynomial.intermediate_field_integer_property_2 C F A B (fun a ha =>
    isAlgebraic_algebraMap (⟨a, h a ha⟩ : IntermediateField.adjoin C B))
  unfold AnalyticFieldExtensions_1.exi_111 at h1 ⊢
  calc (AlgebraicIndependent.matroid C F).eRk A
      ≤ (AlgebraicIndependent.matroid C F).eRk (A ∪ B) := Matroid.eRk_mono _ Set.subset_union_left
    _ = (AlgebraicIndependent.matroid C F).eRk B := h1
    _ ≤ B.encard := Matroid.eRk_le_encard _ _

theorem rank_le_card_of_minor {C F : Type} [Field C] [Field F] [Algebra C F] (A : Set F) :
    AnalyticFieldExtensions_1.exi_111 C A ≤ A.encard := Matroid.eRk_le_encard _ _


def transform_complex_function (f : analytic_parameter_space → ℂ) : analytic_parameter_space → ℂ := fun s => 2 * Real.pi * Complex.I * f s / 12

def upper_half_plane_twist (E : UpperHalfPlane → ℂ) (f : analytic_parameter_space → ℂ) : analytic_parameter_space → ℂ :=
  fun s => if h : 0 < (f s).im then E ⟨f s, h⟩ else 0

theorem upper_half_plane_twist_eq_apply (E : UpperHalfPlane → ℂ) {f : analytic_parameter_space → ℂ} (hfi : ∀ s, 0 < (f s).im) :
    upper_half_plane_twist E f = fun s => E ⟨f s, hfi s⟩ := by
  funext s
  simp only [upper_half_plane_twist, dif_pos (hfi s)]

theorem derivation_preserves_analytic (padic_field_derivation : Derivation ℂ integer_exponent_data integer_exponent_data)
    (h_loc_21159 : ∀ f : analytic_on_complex_ball, ∃ g : analytic_on_complex_ball, (g : analytic_parameter_space → ℂ) = det_eq_vandermonde_sum f ∧
      padic_field_derivation (algebraMap analytic_on_complex_ball integer_exponent_data f) = algebraMap analytic_on_complex_ball integer_exponent_data g) {f : analytic_parameter_space → ℂ} (hf : f ∈ analytic_on_complex_ball) :
    det_eq_vandermonde_sum f ∈ analytic_on_complex_ball ∧ padic_field_derivation (toM f) = toM (det_eq_vandermonde_sum f) := by
  obtain ⟨g, hg1, hg2⟩ := h_loc_21159 ⟨f, hf⟩
  have hm : det_eq_vandermonde_sum f ∈ analytic_on_complex_ball := hg1 ▸ g.2
  refine ⟨hm, ?_⟩
  rw [to_fraction_eq_algebra_map hf, hg2, to_fraction_eq_algebra_map hm]
  congr 1
  exact Subtype.ext hg1

theorem derivation_analytic_lift [IsDomain analytic_on_complex_ball] (h4 : coordinate_valuation_1) (padic_field_derivation : Derivation ℂ integer_exponent_data integer_exponent_data)
    (h_loc_21159 : ∀ f : analytic_on_complex_ball, ∃ g : analytic_on_complex_ball, (g : analytic_parameter_space → ℂ) = det_eq_vandermonde_sum f ∧
      padic_field_derivation (algebraMap analytic_on_complex_ball integer_exponent_data f) = algebraMap analytic_on_complex_ball integer_exponent_data g) {f : analytic_parameter_space → ℂ} (hf : f ∈ analytic_on_complex_ball)
    (hfi : ∀ s, 0 < (f s).im) :
    transform_complex_function f ∈ analytic_on_complex_ball ∧
    padic_field_derivation (toM (upper_half_plane_twist EisensteinSeries.E2 f)) = padic_field_derivation (toM (transform_complex_function f)) *
      (toM (upper_half_plane_twist EisensteinSeries.E2 f) ^ 2 - toM (upper_half_plane_twist (⇑ModularForm.E₄) f)) ∧
    padic_field_derivation (toM (upper_half_plane_twist (⇑ModularForm.E₄) f)) = padic_field_derivation (toM (transform_complex_function f)) *
      (4 * (toM (upper_half_plane_twist EisensteinSeries.E2 f) * toM (upper_half_plane_twist (⇑ModularForm.E₄) f) -
        toM (upper_half_plane_twist (⇑ModularForm.E₆) f))) ∧
    padic_field_derivation (toM (upper_half_plane_twist (⇑ModularForm.E₆) f)) = padic_field_derivation (toM (transform_complex_function f)) *
      (6 * (toM (upper_half_plane_twist EisensteinSeries.E2 f) * toM (upper_half_plane_twist (⇑ModularForm.E₆) f) -
        toM (upper_half_plane_twist (⇑ModularForm.E₄) f) ^ 2)) ∧
    toM (upper_half_plane_twist (⇑ModularForm.E₄) f) ^ 3 - toM (upper_half_plane_twist (⇑ModularForm.E₆) f) ^ 2 ≠ 0 ∧
    toM (fun s => AnalyticFieldExtensions_1.complex_differential_factor (f s)) = 1728 * toM (upper_half_plane_twist (⇑ModularForm.E₄) f) ^ 3 /
      (toM (upper_half_plane_twist (⇑ModularForm.E₄) f) ^ 3 - toM (upper_half_plane_twist (⇑ModularForm.E₆) f) ^ 2) := by
  obtain ⟨ht, hP, hQ, hR, exists_ad_nilpotent_eigenvector_of_row_pairings, -⟩ := h4 f hf hfi
  simp only [upper_half_plane_twist_eq_apply _ hfi]
  have ht' : transform_complex_function f ∈ analytic_on_complex_ball := ht
  set t0 : analytic_parameter_space → ℂ := transform_complex_function f with exc_101
  set P0 : analytic_parameter_space → ℂ := fun s => EisensteinSeries.E2 ⟨f s, hfi s⟩ with hP0
  set entry_condition : analytic_parameter_space → ℂ := fun s => ModularForm.E₄ (⟨f s, hfi s⟩ : UpperHalfPlane) with h_ne_zero_368
  set local_pair_relation : analytic_parameter_space → ℂ := fun s => ModularForm.E₆ (⟨f s, hfi s⟩ : UpperHalfPlane) with hlo_118
  have h_loc_14615 : ∀ s, det_eq_vandermonde_sum P0 s = det_eq_vandermonde_sum t0 s * (P0 s ^ 2 - entry_condition s) ∧
      det_eq_vandermonde_sum entry_condition s = det_eq_vandermonde_sum t0 s * (4 * (P0 s * entry_condition s - local_pair_relation s)) ∧
      det_eq_vandermonde_sum local_pair_relation s = det_eq_vandermonde_sum t0 s * (6 * (P0 s * local_pair_relation s - entry_condition s ^ 2)) ∧ entry_condition s ^ 3 ≠ local_pair_relation s ^ 2 ∧
      1728 * entry_condition s ^ 3 / (entry_condition s ^ 3 - local_pair_relation s ^ 2) = AnalyticFieldExtensions_1.complex_differential_factor (f s) := fun s => by
    have h := exists_ad_nilpotent_eigenvector_of_row_pairings s
    simp only [AnalyticFieldExtensions_1.coordinate_combination] at h
    exact h
  obtain ⟨hdt, h_loc_9617⟩ := derivation_preserves_analytic padic_field_derivation h_loc_21159 ht'
  obtain ⟨hdP, h_loc_19178⟩ := derivation_preserves_analytic padic_field_derivation h_loc_21159 hP
  obtain ⟨h_loc_1230, h_loc_16574⟩ := derivation_preserves_analytic padic_field_derivation h_loc_21159 hQ
  obtain ⟨hdR, h_le_487⟩ := derivation_preserves_analytic padic_field_derivation h_loc_21159 hR
  have component_mul_projection_apply : det_eq_vandermonde_sum P0 = det_eq_vandermonde_sum t0 * (P0 ^ 2 - entry_condition) := funext fun s => (h_loc_14615 s).1
  have complex_auxiliary_function_1 : det_eq_vandermonde_sum entry_condition = det_eq_vandermonde_sum t0 * ((fun _ => (4 : ℂ)) * (P0 * entry_condition - local_pair_relation)) :=
    funext fun s => (h_loc_14615 s).2.1
  have projection_relations_vanish : det_eq_vandermonde_sum local_pair_relation = det_eq_vandermonde_sum t0 * ((fun _ => (6 : ℂ)) * (P0 * local_pair_relation - entry_condition ^ 2)) :=
    funext fun s => (h_loc_14615 s).2.2.1
  have eva_108 : entry_condition ^ 3 - local_pair_relation ^ 2 ≠ 0 := by
    intro h
    have h1 := congrFun h ⟨1 / 2, by norm_num, by norm_num⟩
    exact (h_loc_14615 _).2.2.2.1 (sub_eq_zero.1 h1)
  have hj := differential_factor_mem_analytic h4 hf hfi
  have hQR : entry_condition ^ 3 - local_pair_relation ^ 2 ∈ analytic_on_complex_ball := analytic_on_complex_ball.sub_mem (analytic_on_complex_ball.pow_mem hQ 3) (analytic_on_complex_ball.pow_mem hR 2)
  refine ⟨ht', ?_, ?_, ?_, ?_, ?_⟩
  · rw [h_loc_19178, component_mul_projection_apply, to_model_mul hdt (analytic_on_complex_ball.sub_mem (analytic_on_complex_ball.pow_mem hP 2) hQ), to_m_sub (analytic_on_complex_ball.pow_mem hP 2) hQ,
      to_matrix_pow hP, h_loc_9617]
  · rw [h_loc_16574, complex_auxiliary_function_1, to_model_mul hdt (analytic_on_complex_ball.mul_mem (algebra_map_mem_of_abs_le_one 4) (analytic_on_complex_ball.sub_mem (analytic_on_complex_ball.mul_mem hP hQ) hR)),
      to_model_mul (algebra_map_mem_of_abs_le_one 4) (analytic_on_complex_ball.sub_mem (analytic_on_complex_ball.mul_mem hP hQ) hR), constant_to_algebra_map,
      to_m_sub (analytic_on_complex_ball.mul_mem hP hQ) hR, to_model_mul hP hQ, h_loc_9617, map_ofNat]
  · rw [h_le_487, projection_relations_vanish, to_model_mul hdt (analytic_on_complex_ball.mul_mem (algebra_map_mem_of_abs_le_one 6) (analytic_on_complex_ball.sub_mem (analytic_on_complex_ball.mul_mem hP hR)
      (analytic_on_complex_ball.pow_mem hQ 2))), to_model_mul (algebra_map_mem_of_abs_le_one 6) (analytic_on_complex_ball.sub_mem (analytic_on_complex_ball.mul_mem hP hR) (analytic_on_complex_ball.pow_mem hQ 2)),
      constant_to_algebra_map, to_m_sub (analytic_on_complex_ball.mul_mem hP hR) (analytic_on_complex_ball.pow_mem hQ 2), to_model_mul hP hR, to_matrix_pow hQ, h_loc_9617,
      map_ofNat]
  · rw [← to_matrix_pow hQ, ← to_matrix_pow hR, ← to_m_sub (analytic_on_complex_ball.pow_mem hQ 3) (analytic_on_complex_ball.pow_mem hR 2)]
    intro h
    exact eva_108 ((to_meromorphic_eq_zero_iff hQR).1 h)
  · have hne' : toM (entry_condition ^ 3 - local_pair_relation ^ 2) ≠ 0 := fun h => eva_108 ((to_meromorphic_eq_zero_iff hQR).1 h)
    rw [← to_matrix_pow hQ, ← to_matrix_pow hR, ← to_m_sub (analytic_on_complex_ball.pow_mem hQ 3) (analytic_on_complex_ball.pow_mem hR 2), eq_div_iff hne',
      ← to_model_mul hj hQR, show (1728 : integer_exponent_data) = algebraMap ℂ integer_exponent_data 1728 from (map_ofNat _ _).symm,
      ← constant_to_algebra_map, ← to_model_mul (algebra_map_mem_of_abs_le_one _) (analytic_on_complex_ball.pow_mem hQ 3),
      to_map_eq_iff (analytic_on_complex_ball.mul_mem hj hQR) (analytic_on_complex_ball.mul_mem (algebra_map_mem_of_abs_le_one _) (analytic_on_complex_ball.pow_mem hQ 3))]
    funext s
    have h1 := (h_loc_14615 s).2.2.2.2
    have h2 : entry_condition s ^ 3 - local_pair_relation s ^ 2 ≠ 0 := sub_ne_zero.2 (h_loc_14615 s).2.2.2.1
    show AnalyticFieldExtensions_1.complex_differential_factor (f s) * (entry_condition s ^ 3 - local_pair_relation s ^ 2) = 1728 * entry_condition s ^ 3
    rw [← h1, div_mul_cancel₀ _ h2]

section algebraic_coordinates_of_basis

variable {n : ℕ}

def coordinate_directional_data (ζ : ℕ → Fin n → analytic_parameter_space → ℂ) (i : Fin n) : AnalyticFieldExtensions_1.Z.DirectionalValuationData integer_exponent_data :=
  ((fun m => toM (ζ m i) : ℕ → integer_exponent_data) : AnalyticFieldExtensions_1.Z.DirectionalValuationData integer_exponent_data)
def coordinate_valuation_data (ζ : ℕ → Fin n → analytic_parameter_space → ℂ) (i : Fin n) : AnalyticFieldExtensions_1.Z.DirectionalValuationData integer_exponent_data :=
  ((fun m => toM (transform_complex_function (ζ m i)) : ℕ → integer_exponent_data) : AnalyticFieldExtensions_1.Z.DirectionalValuationData integer_exponent_data)
def stable_under_block_det (ζ : ℕ → Fin n → analytic_parameter_space → ℂ) (i : Fin n) : AnalyticFieldExtensions_1.Z.DirectionalValuationData integer_exponent_data :=
  ((fun m => toM (upper_half_plane_twist EisensteinSeries.E2 (ζ m i)) : ℕ → integer_exponent_data) : AnalyticFieldExtensions_1.Z.DirectionalValuationData integer_exponent_data)
def coordinate_valuation (ζ : ℕ → Fin n → analytic_parameter_space → ℂ) (i : Fin n) : AnalyticFieldExtensions_1.Z.DirectionalValuationData integer_exponent_data :=
  ((fun m => toM (upper_half_plane_twist (⇑ModularForm.E₄) (ζ m i)) : ℕ → integer_exponent_data) : AnalyticFieldExtensions_1.Z.DirectionalValuationData integer_exponent_data)
def directional_data_of_sequence (ζ : ℕ → Fin n → analytic_parameter_space → ℂ) (i : Fin n) : AnalyticFieldExtensions_1.Z.DirectionalValuationData integer_exponent_data :=
  ((fun m => toM (upper_half_plane_twist (⇑ModularForm.E₆) (ζ m i)) : ℕ → integer_exponent_data) : AnalyticFieldExtensions_1.Z.DirectionalValuationData integer_exponent_data)
def directional_valuation (ζ : ℕ → Fin n → analytic_parameter_space → ℂ) (i : Fin n) : AnalyticFieldExtensions_1.Z.DirectionalValuationData integer_exponent_data :=
  ((fun m => toM (fun s => AnalyticFieldExtensions_1.complex_differential_factor (ζ m i s)) : ℕ → integer_exponent_data) : AnalyticFieldExtensions_1.Z.DirectionalValuationData integer_exponent_data)

end algebraic_coordinates_of_basis

theorem dependent_pair_of_rank_le_one {C F : Type} [Field C] [Field F] [Algebra C F] (u v : F)
    (h : AnalyticFieldExtensions_1.exi_111 C {u, v} ≤ 1) : ¬ AlgebraicIndependent C ![u, v] := by
  intro hind
  have huv : u ≠ v := by
    intro e
    have hei_103 := hind.injective (show ![u, v] 0 = ![u, v] 1 by simp [e])
    exact absurd hei_103 (by decide)
  have h1 : AlgebraicIndependent C (fun i : (Set.univ : Set (Fin 2)) => ![u, v] i) :=
    hind.comp (fun i : (Set.univ : Set (Fin 2)) => i.1) Subtype.val_injective
  have h2 := (AnalyticFieldExtensions_1.S.IntermediateFieldPolynomial.comap_indep_iff_algebraic_independent (C := C) ![u, v] Set.univ).2 h1
  rw [Matroid.comap_indep_iff] at h2
  have e : ![u, v] '' Set.univ = {u, v} := by
    ext y
    simp [eq_comm]
    tauto
  rw [e] at h2
  have h3 := h2.1.eRk_eq_encard
  rw [Set.encard_pair huv] at h3
  unfold AnalyticFieldExtensions_1.exi_111 at h
  rw [h3] at h
  norm_num at h

theorem algebraic_independent_pair_mul_const {C F : Type} [Field C] [Field F] [Algebra C F] (c : C) (hc : c ≠ 0) (u v : F)
    (h : AlgebraicIndependent C ![u, v]) :
    AlgebraicIndependent C ![algebraMap C F c * u, algebraMap C F c * v] := by
  rw [algebraicIndependent_iff] at h ⊢
  intro p hp
  have key : MvPolynomial.aeval ![u, v]
      (MvPolynomial.bind₁ (fun j => MvPolynomial.C c * MvPolynomial.X j) p) = 0 := by
    rw [MvPolynomial.aeval_bind₁]
    have e : (fun i => MvPolynomial.aeval ![u, v] (MvPolynomial.C c * MvPolynomial.X i)) =
        ![algebraMap C F c * u, algebraMap C F c * v] := by
      funext j
      fin_cases j <;> simp
    rw [e]
    exact hp
  have h0 := h _ key
  have e : (fun j : Fin 2 => MvPolynomial.bind₁ (fun j => MvPolynomial.C c⁻¹ * MvPolynomial.X j)
      (MvPolynomial.C c * MvPolynomial.X j)) = MvPolynomial.X := by
    funext j
    rw [map_mul, MvPolynomial.bind₁_C_right, MvPolynomial.bind₁_X_right, ← mul_assoc,
      ← MvPolynomial.C_mul, mul_inv_cancel₀ hc, MvPolynomial.C_1, one_mul]
  have hp' : p = MvPolynomial.bind₁ (fun j => MvPolynomial.C c⁻¹ * MvPolynomial.X j)
      (MvPolynomial.bind₁ (fun j => MvPolynomial.C c * MvPolynomial.X j) p) := by
    rw [MvPolynomial.bind₁_bind₁, e, MvPolynomial.bind₁_X_left, AlgHom.id_apply]
  rw [hp', h0, map_zero]

theorem degree_of_sum_monomials_le_sup (S : Finset (Fin 2 →₀ ℕ)) (c : (Fin 2 →₀ ℕ) → ℂ) (j : Fin 2) :
    (∑ s ∈ S, MvPolynomial.monomial s (c s)).degreeOf j ≤ S.sup (fun s => s j) := by
  rw [MvPolynomial.degreeOf_le_iff]
  intro t ht
  have h1 := MvPolynomial.support_sum ht
  rw [Finset.mem_biUnion] at h1
  obtain ⟨s, hs, polynomial_criterion_of_level_bounds⟩ := h1
  have h2 := MvPolynomial.support_monomial_subset polynomial_criterion_of_level_bounds
  rw [Finset.mem_singleton] at h2
  subst h2
  exact Finset.le_sup (f := fun s : Fin 2 →₀ ℕ => s j) hs

theorem evaluation_sequence_identity [IsDomain analytic_on_complex_ball] (h_loc_809 : analytic_extension_condition_2) (w : ℕ → Fin 2 → integer_exponent_data)
    (G : MvPolynomial (Fin 2) (AnalyticFieldExtensions_1.Z.DirectionalValuationData ℂ)) (hG : G ≠ 0)
    (h0 : MvPolynomial.eval₂ (map_directional_valuation_data (algebraMap ℂ integer_exponent_data))
      (fun j => ((fun m => w m j : ℕ → integer_exponent_data) : AnalyticFieldExtensions_1.Z.DirectionalValuationData integer_exponent_data)) G = 0) :
    ∃ c : (Fin 2 →₀ ℕ) → ℕ → ℂ, ∀ᶠ m in hyp,
      (∑ s ∈ G.support, MvPolynomial.monomial s (c s m)) ≠ 0 ∧
      MvPolynomial.eval₂ (algebraMap ℂ integer_exponent_data) (w m)
        (∑ s ∈ G.support, MvPolynomial.monomial s (c s m)) = 0 := by
  have hrep : ∀ g : AnalyticFieldExtensions_1.Z.DirectionalValuationData ℂ, ∃ f : ℕ → ℂ, ((f : ℕ → ℂ) : AnalyticFieldExtensions_1.Z.DirectionalValuationData ℂ) = g := fun g =>
    Filter.Germ.inductionOn g (fun f => ⟨f, rfl⟩)
  choose c hc using fun s => hrep (G.coeff s)
  have h_le_3485 : (∑ s ∈ G.support, MvPolynomial.monomial s ((c s : ℕ → ℂ) : AnalyticFieldExtensions_1.Z.DirectionalValuationData ℂ)) = G := by
    simp only [hc]
    exact (MvPolynomial.as_sum G).symm
  obtain ⟨e1, e2⟩ := h_loc_809 ℂ integer_exponent_data (Fin 2) G.support c w
  have hG' : (∑ s ∈ G.support, MvPolynomial.monomial s ((c s : ℕ → ℂ) : AnalyticFieldExtensions_1.Z.DirectionalValuationData ℂ)) ≠ 0 := by
    rw [h_le_3485]; exact hG
  have h_loc_23187 : MvPolynomial.eval₂ (map_directional_valuation_data (algebraMap ℂ integer_exponent_data))
      (fun j => ((fun m => w m j : ℕ → integer_exponent_data) : AnalyticFieldExtensions_1.Z.DirectionalValuationData integer_exponent_data))
      (∑ s ∈ G.support, MvPolynomial.monomial s ((c s : ℕ → ℂ) : AnalyticFieldExtensions_1.Z.DirectionalValuationData ℂ)) = 0 := by
    rw [h_le_3485]; exact h0
  exact ⟨c, ((e1.1 hG').and (e2.1 h_loc_23187)).mono fun m hm => hm⟩

theorem pointwise_zero_of_image_eval_zero {fa fb : analytic_parameter_space → ℂ} (ha : fa ∈ analytic_on_complex_ball) (hb : fb ∈ analytic_on_complex_ball)
    (P : MvPolynomial (Fin 2) ℂ)
    (h : MvPolynomial.eval₂ (algebraMap ℂ integer_exponent_data) ![toM fa, toM fb] P = 0) :
    ∀ s, MvPolynomial.eval ![fa s, fb s] P = 0 := by
  have hf : ∀ j, (![fa, fb] : Fin 2 → analytic_parameter_space → ℂ) j ∈ analytic_on_complex_ball := by
    intro j
    fin_cases j
    exacts [ha, hb]
  obtain ⟨hm, he⟩ := polynomial_eval_analytic_image P ![fa, fb] hf
  have e1 : (fun j => toM ((![fa, fb] : Fin 2 → analytic_parameter_space → ℂ) j)) = ![toM fa, toM fb] := by
    funext j
    fin_cases j <;> rfl
  rw [e1, h] at he
  have h0 := (to_meromorphic_eq_zero_iff hm).1 he.symm
  intro s
  have h2 : MvPolynomial.eval (fun j => (![fa, fb] : Fin 2 → analytic_parameter_space → ℂ) j s) P = 0 := congrFun h0 s
  have e2 : (fun j => (![fa, fb] : Fin 2 → analytic_parameter_space → ℂ) j s) = ![fa s, fb s] := by
    funext j
    fin_cases j <;> rfl
  rwa [e2] at h2

theorem analytic_rank_bound [IsDomain analytic_on_complex_ball] (h_arg_10247 : AnalyticFieldExtensions_1.analytic_polynomial_condition_local) (h2b : analytic_extension_condition_48) (h_lt_1297 : germ_derivation_constants_descend) (h_loc_809 : analytic_extension_condition_2)
    (h2f : analytic_field_condition_9) (h_le_2638 : intermediate_field_condition_88) (h4 : coordinate_valuation_1) (pol_110 : adjoint_mem_and_neg_eigenvalue) {n : ℕ} (U : Finset (Fin n)) (hU : U.Nonempty)
    (ζ : ℕ → Fin n → analytic_parameter_space → ℂ)
    (hg : ∀ᶠ m in hyp, ∀ i ∈ U, ζ m i ∈ analytic_on_complex_ball ∧ (∀ s, 0 < (ζ m i s).im) ∧
      ∃ s s', ζ m i s ≠ ζ m i s') :
    letI : Algebra (AnalyticFieldExtensions_1.Z.DirectionalValuationData ℂ) (AnalyticFieldExtensions_1.Z.DirectionalValuationData integer_exponent_data) := (map_directional_valuation_data (algebraMap ℂ integer_exponent_data)).toAlgebra
    ((U.card : ℕ∞) + 1 ≤ AnalyticFieldExtensions_1.exi_111 (AnalyticFieldExtensions_1.Z.DirectionalValuationData ℂ) (coordinate_valuation_data ζ '' ↑U) + AnalyticFieldExtensions_1.exi_111 (AnalyticFieldExtensions_1.Z.DirectionalValuationData ℂ) (directional_valuation ζ '' ↑U)) ∨
      ∃ i ∈ U, ∃ k ∈ U, i ≠ k ∧ ∃ N : ℕ, ∀ᶠ m in hyp, ∀ s,
        complex_polynomial_relation N (AnalyticFieldExtensions_1.complex_differential_factor (ζ m i s)) (AnalyticFieldExtensions_1.complex_differential_factor (ζ m k s)) := by
  letI : Algebra (AnalyticFieldExtensions_1.Z.DirectionalValuationData ℂ) (AnalyticFieldExtensions_1.Z.DirectionalValuationData integer_exponent_data) := (map_directional_valuation_data (algebraMap ℂ integer_exponent_data)).toAlgebra
  have h_exists_204 : ∃ D : Derivation ℂ integer_exponent_data integer_exponent_data, (∀ f : analytic_on_complex_ball, ∃ g : analytic_on_complex_ball, (g : analytic_parameter_space → ℂ) = det_eq_vandermonde_sum f ∧
      D (algebraMap analytic_on_complex_ball integer_exponent_data f) = algebraMap analytic_on_complex_ball integer_exponent_data g) ∧
      ∀ u : integer_exponent_data, D u = 0 → ∃ c : ℂ, algebraMap ℂ integer_exponent_data c = u := by
    unfold intermediate_field_condition_88 at h_le_2638
    exact h_le_2638
  obtain ⟨padic_field_derivation, h_loc_21159, h_loc_18474⟩ := h_exists_204
  have exists_det_difference_representation : ∀ f : AnalyticFieldExtensions_1.Z.DirectionalValuationData integer_exponent_data, Filter.Germ.map padic_field_derivation f = 0 → ∃ c : AnalyticFieldExtensions_1.Z.DirectionalValuationData ℂ, algebraMap (AnalyticFieldExtensions_1.Z.DirectionalValuationData ℂ) (AnalyticFieldExtensions_1.Z.DirectionalValuationData integer_exponent_data) c = f :=
    fun f hf => h_lt_1297 ℂ integer_exponent_data padic_field_derivation h_loc_18474 f hf
  haveI : IsAlgClosed (AnalyticFieldExtensions_1.Z.DirectionalValuationData ℂ) := h2b ℂ
  haveI : CharZero (AnalyticFieldExtensions_1.Z.DirectionalValuationData ℂ) := by
    letI : Algebra ℂ (AnalyticFieldExtensions_1.Z.DirectionalValuationData ℂ) := complex_constant_hom.toAlgebra
    exact charZero_of_injective_algebraMap complex_constant_hom.injective
  have hκ : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have h_loc_9617 : ∀ i : U, Filter.Germ.map padic_field_derivation (coordinate_valuation_data ζ i.1) ≠ 0 := by
    intro i h0
    rw [coordinate_valuation_data, Filter.Germ.map_coe, class_eq_zero_iff_eventually_zero] at h0
    obtain ⟨m, hm0, exists_homogeneous_specialization⟩ := (h0.and hg).exists
    obtain ⟨hmem, has_fderiv_at_im_of_has_deriv_at, s, s', hss⟩ := exists_homogeneous_specialization i.1 i.2
    have ht := (derivation_analytic_lift h4 padic_field_derivation h_loc_21159 hmem has_fderiv_at_im_of_has_deriv_at).1
    have h_loc_24250 : padic_field_derivation (toM (transform_complex_function (ζ m i.1))) = 0 := hm0
    obtain ⟨c, hc⟩ := h_loc_18474 _ h_loc_24250
    rw [← constant_to_algebra_map, to_map_eq_iff (algebra_map_mem_of_abs_le_one c) ht] at hc
    apply hss
    have e1 := congrFun hc s
    have e2 := congrFun hc s'
    simp only [transform_complex_function] at e1 e2
    have spe_100 : 2 * (Real.pi : ℂ) * Complex.I * ζ m i.1 s / 12 =
        2 * (Real.pi : ℂ) * Complex.I * ζ m i.1 s' / 12 := e1.symm.trans e2
    rw [div_left_inj' (by norm_num : (12 : ℂ) ≠ 0)] at spe_100
    exact mul_left_cancel₀ hκ spe_100
  have hQR : ∀ i : U, coordinate_valuation ζ i.1 ^ 3 ≠ directional_data_of_sequence ζ i.1 ^ 2 := by
    intro i h0
    rw [coordinate_valuation, directional_data_of_sequence, ← Filter.Germ.coe_pow, ← Filter.Germ.coe_pow, Filter.Germ.coe_eq] at h0
    obtain ⟨m, hm0, exists_homogeneous_specialization⟩ := (h0.and hg).exists
    obtain ⟨hmem, has_fderiv_at_im_of_has_deriv_at, -⟩ := exists_homogeneous_specialization i.1 i.2
    have h1 := (derivation_analytic_lift h4 padic_field_derivation h_loc_21159 hmem has_fderiv_at_im_of_has_deriv_at).2.2.2.2.1
    exact h1 (sub_eq_zero.2 hm0)
  have h_loc_2751 : (4 : AnalyticFieldExtensions_1.Z.DirectionalValuationData integer_exponent_data) = ((fun _ => (4 : integer_exponent_data) : ℕ → integer_exponent_data) : AnalyticFieldExtensions_1.Z.DirectionalValuationData integer_exponent_data) := rfl
  have h_ne_zero_575 : (6 : AnalyticFieldExtensions_1.Z.DirectionalValuationData integer_exponent_data) = ((fun _ => (6 : integer_exponent_data) : ℕ → integer_exponent_data) : AnalyticFieldExtensions_1.Z.DirectionalValuationData integer_exponent_data) := rfl
  have h1728 : (1728 : AnalyticFieldExtensions_1.Z.DirectionalValuationData integer_exponent_data) = ((fun _ => (1728 : integer_exponent_data) : ℕ → integer_exponent_data) : AnalyticFieldExtensions_1.Z.DirectionalValuationData integer_exponent_data) := rfl
  have heqs : ∀ i : U, Filter.Germ.map padic_field_derivation (stable_under_block_det ζ i.1) =
        Filter.Germ.map padic_field_derivation (coordinate_valuation_data ζ i.1) * (stable_under_block_det ζ i.1 ^ 2 - coordinate_valuation ζ i.1) ∧
      Filter.Germ.map padic_field_derivation (coordinate_valuation ζ i.1) =
        Filter.Germ.map padic_field_derivation (coordinate_valuation_data ζ i.1) * (4 * (stable_under_block_det ζ i.1 * coordinate_valuation ζ i.1 - directional_data_of_sequence ζ i.1)) ∧
      Filter.Germ.map padic_field_derivation (directional_data_of_sequence ζ i.1) =
        Filter.Germ.map padic_field_derivation (coordinate_valuation_data ζ i.1) * (6 * (stable_under_block_det ζ i.1 * directional_data_of_sequence ζ i.1 - coordinate_valuation ζ i.1 ^ 2)) := by
    intro i
    simp only [stable_under_block_det, coordinate_valuation_data, coordinate_valuation, directional_data_of_sequence, Filter.Germ.map_coe, h_loc_2751, h_ne_zero_575, ← Filter.Germ.coe_pow,
      ← Filter.Germ.coe_sub, ← Filter.Germ.coe_mul, Filter.Germ.coe_eq]
    refine ⟨hg.mono fun m hm => ?_, hg.mono fun m hm => ?_, hg.mono fun m hm => ?_⟩
    · exact (derivation_analytic_lift h4 padic_field_derivation h_loc_21159 (hm i.1 i.2).1 (hm i.1 i.2).2.1).2.1
    · exact (derivation_analytic_lift h4 padic_field_derivation h_loc_21159 (hm i.1 i.2).1 (hm i.1 i.2).2.1).2.2.1
    · exact (derivation_analytic_lift h4 padic_field_derivation h_loc_21159 (hm i.1 i.2).1 (hm i.1 i.2).2.1).2.2.2.1
  have h_loc_9271 : ∀ i : U, AnalyticFieldExtensions_1.coordinate_combination (fun i : U => coordinate_valuation ζ i.1) (fun i : U => directional_data_of_sequence ζ i.1) i = directional_valuation ζ i.1 := by
    intro i
    simp only [AnalyticFieldExtensions_1.coordinate_combination, coordinate_valuation, directional_data_of_sequence, directional_valuation, h1728, ← Filter.Germ.coe_pow, ← Filter.Germ.coe_sub,
      ← Filter.Germ.coe_mul, ← Filter.Germ.coe_div, Filter.Germ.coe_eq]
    exact hg.mono fun m hm =>
      ((derivation_analytic_lift h4 padic_field_derivation h_loc_21159 (hm i.1 i.2).1 (hm i.1 i.2).2.1).2.2.2.2.2).symm
  haveI : Nonempty U := ⟨⟨hU.choose, hU.choose_spec⟩⟩
  letI : Module (AnalyticFieldExtensions_1.Z.DirectionalValuationData ℂ) (AnalyticFieldExtensions_1.Z.DirectionalValuationData integer_exponent_data) := Algebra.toModule
  rcases h_arg_10247 (AnalyticFieldExtensions_1.Z.DirectionalValuationData ℂ) (AnalyticFieldExtensions_1.Z.DirectionalValuationData integer_exponent_data)
      { toFun := Filter.Germ.map padic_field_derivation
        map_add' := fun x y => Filter.Germ.inductionOn₂ x y fun f g =>
          congrArg Filter.Germ.ofFun (funext fun m => padic_field_derivation.map_add (f m) (g m))
        map_smul' := fun c x => Filter.Germ.inductionOn₂ c x fun c f =>
          congrArg Filter.Germ.ofFun (funext fun m => by
            show padic_field_derivation (algebraMap ℂ integer_exponent_data (c m) * f m) = algebraMap ℂ integer_exponent_data (c m) * padic_field_derivation (f m)
            rw [← Algebra.smul_def, padic_field_derivation.map_smul, Algebra.smul_def])
        map_one_eq_zero' := congrArg Filter.Germ.ofFun (funext fun _ => padic_field_derivation.map_one_eq_zero)
        leibniz' := fun a b => Filter.Germ.inductionOn₂ a b fun f g =>
          congrArg Filter.Germ.ofFun (funext fun m => padic_field_derivation.leibniz (f m) (g m)) } exists_det_difference_representation U (fun i => coordinate_valuation_data ζ i.1) (fun i => stable_under_block_det ζ i.1)
      (fun i => coordinate_valuation ζ i.1) (fun i => directional_data_of_sequence ζ i.1) h_loc_9617 hQR heqs with h1 | ⟨i, k, hik, h_mem_771, hrX⟩
  · left
    have e1 : Set.range (fun i : U => coordinate_valuation_data ζ i.1) = coordinate_valuation_data ζ '' ↑U := by
      ext y
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨i.1, i.2, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        exact ⟨⟨i, hi⟩, rfl⟩
    have e2 : Set.range (AnalyticFieldExtensions_1.coordinate_combination (fun i : U => coordinate_valuation ζ i.1) (fun i : U => directional_data_of_sequence ζ i.1)) =
        directional_valuation ζ '' ↑U := by
      rw [show AnalyticFieldExtensions_1.coordinate_combination (fun i : U => coordinate_valuation ζ i.1) (fun i : U => directional_data_of_sequence ζ i.1) =
        fun i : U => directional_valuation ζ i.1 from funext h_loc_9271]
      ext y
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨i.1, i.2, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        exact ⟨⟨i, hi⟩, rfl⟩
    rw [e1, e2, Fintype.card_coe] at h1
    exact h1
  · right
    refine ⟨i.1, i.2, k.1, k.2, fun h => hik (Subtype.ext h), ?_⟩
    rw [h_loc_9271, h_loc_9271] at hrX
    have hY := dependent_pair_of_rank_le_one _ _ hrX
    have h_loc_6865 := dependent_pair_of_rank_le_one _ _ h_mem_771
    have hκ' : (complex_constant_hom (2 * Real.pi * Complex.I / 12) : AnalyticFieldExtensions_1.Z.DirectionalValuationData ℂ) ≠ 0 := by
      rw [map_ne_zero]
      exact div_ne_zero hκ (by norm_num)
    have h_le_5885 : ∀ j : Fin n, (∀ᶠ m in hyp, ζ m j ∈ analytic_on_complex_ball) →
        coordinate_valuation_data ζ j = algebraMap (AnalyticFieldExtensions_1.Z.DirectionalValuationData ℂ) (AnalyticFieldExtensions_1.Z.DirectionalValuationData integer_exponent_data) (complex_constant_hom (2 * Real.pi * Complex.I / 12)) * coordinate_directional_data ζ j := by
      intro j hj
      have e : algebraMap (AnalyticFieldExtensions_1.Z.DirectionalValuationData ℂ) (AnalyticFieldExtensions_1.Z.DirectionalValuationData integer_exponent_data) (complex_constant_hom (2 * Real.pi * Complex.I / 12)) =
          ((fun _ => algebraMap ℂ integer_exponent_data (2 * Real.pi * Complex.I / 12) : ℕ → integer_exponent_data) : AnalyticFieldExtensions_1.Z.DirectionalValuationData integer_exponent_data) := rfl
      rw [e, coordinate_valuation_data, coordinate_directional_data, ← Filter.Germ.coe_mul, Filter.Germ.coe_eq]
      refine hj.mono fun m hm => ?_
      show toM (transform_complex_function (ζ m j)) = algebraMap ℂ integer_exponent_data (2 * Real.pi * Complex.I / 12) * toM (ζ m j)
      rw [← constant_to_algebra_map, ← to_model_mul (algebra_map_mem_of_abs_le_one _) hm]
      congr 1
      funext s
      simp only [transform_complex_function, Pi.mul_apply]
      ring
    have hi : ∀ᶠ m in hyp, ζ m i.1 ∈ analytic_on_complex_ball := hg.mono fun m hm => (hm i.1 i.2).1
    have hk : ∀ᶠ m in hyp, ζ m k.1 ∈ analytic_on_complex_ball := hg.mono fun m hm => (hm k.1 k.2).1
    have int_109 : ¬ AlgebraicIndependent (AnalyticFieldExtensions_1.Z.DirectionalValuationData ℂ) ![coordinate_directional_data ζ i.1, coordinate_directional_data ζ k.1] := by
      intro hind
      apply h_loc_6865
      have h5 := algebraic_independent_pair_mul_const _ hκ' _ _ hind
      rwa [← h_le_5885 i.1 hi, ← h_le_5885 k.1 hk] at h5
    rw [algebraicIndependent_iff] at hY int_109
    push Not at hY int_109
    obtain ⟨G, hne_106, h_loc_18931⟩ := hY
    obtain ⟨H, h_ne_zero_173, h_ne_zero_784⟩ := int_109
    rw [MvPolynomial.aeval_def] at hne_106 h_ne_zero_173
    obtain ⟨cG, combine_polynomial_atlases⟩ := evaluation_sequence_identity h_loc_809 (fun m => ![toM (fun s => AnalyticFieldExtensions_1.complex_differential_factor (ζ m i.1 s)),
      toM (fun s => AnalyticFieldExtensions_1.complex_differential_factor (ζ m k.1 s))]) G h_loc_18931 (by
        have e : (fun j : Fin 2 => ((fun m => (![toM (fun s => AnalyticFieldExtensions_1.complex_differential_factor (ζ m i.1 s)),
            toM (fun s => AnalyticFieldExtensions_1.complex_differential_factor (ζ m k.1 s))] : Fin 2 → integer_exponent_data) j : ℕ → integer_exponent_data) : AnalyticFieldExtensions_1.Z.DirectionalValuationData integer_exponent_data)) =
            ![directional_valuation ζ i.1, directional_valuation ζ k.1] := by
          funext j
          fin_cases j <;> rfl
        rw [e]
        exact hne_106)
    obtain ⟨cH, h_mem_1800⟩ := evaluation_sequence_identity h_loc_809 (fun m => ![toM (ζ m i.1), toM (ζ m k.1)]) H h_ne_zero_784 (by
        have e : (fun j : Fin 2 => ((fun m => (![toM (ζ m i.1), toM (ζ m k.1)] : Fin 2 → integer_exponent_data) j :
            ℕ → integer_exponent_data) : AnalyticFieldExtensions_1.Z.DirectionalValuationData integer_exponent_data)) = ![coordinate_directional_data ζ i.1, coordinate_directional_data ζ k.1] := by
          funext j
          fin_cases j <;> rfl
        rw [e]
        exact h_ne_zero_173)
    have hfin : ∀ᶠ m in hyp, ∃ N : Fin (G.support.sup (fun s => s 1) + 1),
        ∀ s, complex_polynomial_relation N.1 (AnalyticFieldExtensions_1.complex_differential_factor (ζ m i.1 s)) (AnalyticFieldExtensions_1.complex_differential_factor (ζ m k.1 s)) := by
      refine (combine_polynomial_atlases.and (h_mem_1800.and hg)).mono fun m hm => ?_
      obtain ⟨⟨h_loc_8195, h_measurable_43⟩, ⟨h_ne_zero_110, h_loc_10250⟩, hm⟩ := hm
      obtain ⟨hmi, h_arg_10055, h_arg_14582⟩ := hm i.1 i.2
      obtain ⟨uniform_intermediate_valuation_condition_1, h_arg_6016, h_loc_1172⟩ := hm k.1 k.2
      obtain ⟨N, h_le_6503, hN⟩ := pol_110 (ζ m i.1) (ζ m k.1) hmi uniform_intermediate_valuation_condition_1 h_arg_10055 h_arg_6016 h_arg_14582 h_loc_1172 _ _ h_ne_zero_110 h_loc_8195
        (pointwise_zero_of_image_eval_zero hmi uniform_intermediate_valuation_condition_1 _ h_loc_10250)
        (pointwise_zero_of_image_eval_zero (differential_factor_mem_analytic h4 hmi h_arg_10055) (differential_factor_mem_analytic h4 uniform_intermediate_valuation_condition_1 h_arg_6016) _ h_measurable_43)
      exact ⟨⟨N, Nat.lt_succ_of_le (h_le_6503.trans (degree_of_sum_monomials_le_sup _ _ 1))⟩, hN⟩
    obtain ⟨N, hN⟩ := eventually_exists_fixed_witness h2f hfin
    exact ⟨N.1, hN⟩

theorem lattice_combination_ne_zero {p q : ℤ} {z : ℂ} (hz : 0 < z.im) (h : p ≠ 0 ∨ q ≠ 0) : (p : ℂ) * z + q ≠ 0 := by
  intro h0
  have has_fderiv_at_im_of_has_deriv_at : (p : ℝ) * z.im = 0 := by
    have h1 := congrArg Complex.im h0
    simpa using h1
  have hp : p = 0 := by
    rcases mul_eq_zero.1 has_fderiv_at_im_of_has_deriv_at with h1 | h1
    · exact_mod_cast h1
    · exact absurd h1 hz.ne'
  rcases h with h | h
  · exact h hp
  · subst hp
    simp at h0
    exact h h0

theorem bottom_row_ne_zero_of_det_pos {M : Matrix (Fin 2) (Fin 2) ℤ} (dif_105 : 0 < M.det) : M 1 0 ≠ 0 ∨ M 1 1 ≠ 0 := by
  by_contra h
  push Not at h
  rw [Matrix.det_fin_two, h.1, h.2] at dif_105
  simp at dif_105

theorem first_column_ne_zero_of_det_pos {M : Matrix (Fin 2) (Fin 2) ℤ} (dif_105 : 0 < M.det) : -(M 1 0) ≠ 0 ∨ M 0 0 ≠ 0 := by
  by_contra h
  push Not at h
  have h1 : M 1 0 = 0 := neg_eq_zero.1 h.1
  rw [Matrix.det_fin_two, h1, h.2] at dif_105
  simp at dif_105

theorem mobius_identity_of_cross_mul {f g : analytic_parameter_space → ℂ} (hfi : ∀ s, 0 < (f s).im) (hgi : ∀ s, 0 < (g s).im)
    (M : Matrix (Fin 2) (Fin 2) ℤ) (dif_105 : 0 < M.det)
    (hrel : ∀ s, (M 0 0 : ℂ) * f s + (M 0 1 : ℂ) = g s * ((M 1 0 : ℂ) * f s + (M 1 1 : ℂ))) :
    (∀ s s', f s = f s') ↔ (∀ s s', g s = g s') := by
  have hg : ∀ s, g s = ((M 0 0 : ℂ) * f s + M 0 1) / ((M 1 0 : ℂ) * f s + M 1 1) := fun s =>
    (eq_div_iff (lattice_combination_ne_zero (hfi s) (bottom_row_ne_zero_of_det_pos dif_105))).2 (hrel s).symm
  have hf : ∀ s, f s = ((M 1 1 : ℂ) * g s - M 0 1) / (((-(M 1 0) : ℤ) : ℂ) * g s + M 0 0) :=
    fun s => by
      rw [eq_div_iff (lattice_combination_ne_zero (hgi s) (first_column_ne_zero_of_det_pos dif_105))]
      push_cast
      linear_combination hrel s
  constructor
  · intro h s s'
    rw [hg s, hg s', h s s']
  · intro h s s'
    rw [hf s, hf s', h s s']

theorem coordinate_valuation_eq_mul_directional {n : ℕ} (ζ : ℕ → Fin n → analytic_parameter_space → ℂ) (j : Fin n) (hj : ∀ᶠ m in hyp, ζ m j ∈ analytic_on_complex_ball) :
    coordinate_valuation_data ζ j = map_directional_valuation_data (algebraMap ℂ integer_exponent_data) (complex_constant_hom (2 * Real.pi * Complex.I / 12)) * coordinate_directional_data ζ j := by
  have e : map_directional_valuation_data (algebraMap ℂ integer_exponent_data) (complex_constant_hom (2 * Real.pi * Complex.I / 12)) =
      ((fun _ => algebraMap ℂ integer_exponent_data (2 * Real.pi * Complex.I / 12) : ℕ → integer_exponent_data) : AnalyticFieldExtensions_1.Z.DirectionalValuationData integer_exponent_data) := rfl
  rw [e, coordinate_valuation_data, coordinate_directional_data, ← Filter.Germ.coe_mul, Filter.Germ.coe_eq]
  refine hj.mono fun m hm => ?_
  show toM (transform_complex_function (ζ m j)) = algebraMap ℂ integer_exponent_data (2 * Real.pi * Complex.I / 12) * toM (ζ m j)
  rw [← constant_to_algebra_map, ← to_model_mul (algebra_map_mem_of_abs_le_one _) hm]
  congr 1
  funext s
  simp only [transform_complex_function, Pi.mul_apply]
  ring

theorem directional_relation_of_constant_sub [IsDomain analytic_on_complex_ball] {n : ℕ} (ζ : ℕ → Fin n → analytic_parameter_space → ℂ) (i i0 : Fin n)
    (h : ∀ᶠ m in hyp, ζ m i ∈ analytic_on_complex_ball ∧ ζ m i0 ∈ analytic_on_complex_ball ∧ ∃ c : ℂ, ∀ s, ζ m i s - ζ m i0 s = c) :
    letI : Algebra (AnalyticFieldExtensions_1.Z.DirectionalValuationData ℂ) (AnalyticFieldExtensions_1.Z.DirectionalValuationData integer_exponent_data) := (map_directional_valuation_data (algebraMap ℂ integer_exponent_data)).toAlgebra
    ∀ K : IntermediateField (AnalyticFieldExtensions_1.Z.DirectionalValuationData ℂ) (AnalyticFieldExtensions_1.Z.DirectionalValuationData integer_exponent_data), coordinate_directional_data ζ i0 ∈ K → coordinate_directional_data ζ i ∈ K := by
  letI : Algebra (AnalyticFieldExtensions_1.Z.DirectionalValuationData ℂ) (AnalyticFieldExtensions_1.Z.DirectionalValuationData integer_exponent_data) := (map_directional_valuation_data (algebraMap ℂ integer_exponent_data)).toAlgebra
  intro K h0
  obtain ⟨cm, commute_adjoin_of_commute_pow⟩ := eventually_exists_choice_1 (Q := fun m (c : ℂ) => ζ m i ∈ analytic_on_complex_ball ∧ ζ m i0 ∈ analytic_on_complex_ball ∧
    ∀ s, ζ m i s - ζ m i0 s = c) (h.mono fun m ⟨h1, h2, c, hc⟩ => ⟨c, h1, h2, hc⟩)
  have e : coordinate_directional_data ζ i = coordinate_directional_data ζ i0 + algebraMap (AnalyticFieldExtensions_1.Z.DirectionalValuationData ℂ) (AnalyticFieldExtensions_1.Z.DirectionalValuationData integer_exponent_data) ((cm : ℕ → ℂ) : AnalyticFieldExtensions_1.Z.DirectionalValuationData ℂ) := by
    show _ = _ + ((fun m => algebraMap ℂ integer_exponent_data (cm m) : ℕ → integer_exponent_data) : AnalyticFieldExtensions_1.Z.DirectionalValuationData integer_exponent_data)
    rw [coordinate_directional_data, coordinate_directional_data, ← Filter.Germ.coe_add, Filter.Germ.coe_eq]
    refine commute_adjoin_of_commute_pow.mono fun m ⟨h1, h2, hc⟩ => ?_
    show toM (ζ m i) = toM (ζ m i0) + algebraMap ℂ integer_exponent_data (cm m)
    rw [← constant_to_algebra_map, ← analytic_image_add h2 (algebra_map_mem_of_abs_le_one _), to_map_eq_iff h1 (analytic_on_complex_ball.add_mem h2 (algebra_map_mem_of_abs_le_one _))]
    funext s
    simp only [Pi.add_apply]
    linear_combination hc s
  rw [e]
  exact K.add_mem h0 (K.algebraMap_mem _)

theorem coordinate_relation_of_eventually_mobius [IsDomain analytic_on_complex_ball] {n : ℕ} (ζ : ℕ → Fin n → analytic_parameter_space → ℂ) (i k : Fin n)
    (h : ∀ᶠ m in hyp, ζ m i ∈ analytic_on_complex_ball ∧ ζ m k ∈ analytic_on_complex_ball ∧ (∀ s, 0 < (ζ m k s).im) ∧
      ∃ g : Matrix (Fin 2) (Fin 2) ℤ, 0 < g.det ∧
        ∀ s, (g 0 0 : ℂ) * ζ m i s + (g 0 1 : ℂ) = ζ m k s * ((g 1 0 : ℂ) * ζ m i s + (g 1 1 : ℂ))) :
    letI : Algebra (AnalyticFieldExtensions_1.Z.DirectionalValuationData ℂ) (AnalyticFieldExtensions_1.Z.DirectionalValuationData integer_exponent_data) := (map_directional_valuation_data (algebraMap ℂ integer_exponent_data)).toAlgebra
    ∀ K : IntermediateField (AnalyticFieldExtensions_1.Z.DirectionalValuationData ℂ) (AnalyticFieldExtensions_1.Z.DirectionalValuationData integer_exponent_data), coordinate_directional_data ζ k ∈ K → coordinate_directional_data ζ i ∈ K := by
  letI : Algebra (AnalyticFieldExtensions_1.Z.DirectionalValuationData ℂ) (AnalyticFieldExtensions_1.Z.DirectionalValuationData integer_exponent_data) := (map_directional_valuation_data (algebraMap ℂ integer_exponent_data)).toAlgebra
  intro K hk
  obtain ⟨exists_congruent_lift_of_small_coordinates, hgm⟩ := eventually_exists_choice_1 (Q := fun m (g : Matrix (Fin 2) (Fin 2) ℤ) => ζ m i ∈ analytic_on_complex_ball ∧
    ζ m k ∈ analytic_on_complex_ball ∧ (∀ s, 0 < (ζ m k s).im) ∧ 0 < g.det ∧
      ∀ s, (g 0 0 : ℂ) * ζ m i s + (g 0 1 : ℂ) = ζ m k s * ((g 1 0 : ℂ) * ζ m i s + (g 1 1 : ℂ)))
    (h.mono fun m ⟨h1, h2, h3, g, h4, h5⟩ => ⟨g, h1, h2, h3, h4, h5⟩)
  have hcst : ∀ u : ℕ → ℂ, algebraMap (AnalyticFieldExtensions_1.Z.DirectionalValuationData ℂ) (AnalyticFieldExtensions_1.Z.DirectionalValuationData integer_exponent_data) ((u : ℕ → ℂ) : AnalyticFieldExtensions_1.Z.DirectionalValuationData ℂ) =
      ((fun m => algebraMap ℂ integer_exponent_data (u m) : ℕ → integer_exponent_data) : AnalyticFieldExtensions_1.Z.DirectionalValuationData integer_exponent_data) := fun u => rfl
  have hden : algebraMap (AnalyticFieldExtensions_1.Z.DirectionalValuationData ℂ) (AnalyticFieldExtensions_1.Z.DirectionalValuationData integer_exponent_data) ((fun m => (exists_congruent_lift_of_small_coordinates m 0 0 : ℂ) : ℕ → ℂ) : AnalyticFieldExtensions_1.Z.DirectionalValuationData ℂ) -
      algebraMap (AnalyticFieldExtensions_1.Z.DirectionalValuationData ℂ) (AnalyticFieldExtensions_1.Z.DirectionalValuationData integer_exponent_data) ((fun m => (exists_congruent_lift_of_small_coordinates m 1 0 : ℂ) : ℕ → ℂ) : AnalyticFieldExtensions_1.Z.DirectionalValuationData ℂ) * coordinate_directional_data ζ k ≠ 0 := by
    rw [hcst, hcst, coordinate_directional_data, ← Filter.Germ.coe_mul, ← Filter.Germ.coe_sub]
    intro h0
    rw [class_eq_zero_iff_eventually_zero] at h0
    obtain ⟨m, hm0, hm⟩ := (h0.and hgm).exists
    obtain ⟨-, hk', has_fderiv_at_im_of_has_deriv_at, dif_105, -⟩ := hm
    have hw : algebraMap ℂ analytic_on_complex_ball (exists_congruent_lift_of_small_coordinates m 0 0 : ℂ) - algebraMap ℂ analytic_on_complex_ball (exists_congruent_lift_of_small_coordinates m 1 0 : ℂ) *
        (⟨ζ m k, hk'⟩ : analytic_on_complex_ball) ≠ 0 := by
      intro hw0
      have h1 := congrArg (fun w : analytic_on_complex_ball => (w : analytic_parameter_space → ℂ) ⟨1 / 2, by norm_num, by norm_num⟩) hw0
      have h2 : (exists_congruent_lift_of_small_coordinates m 0 0 : ℂ) - (exists_congruent_lift_of_small_coordinates m 1 0 : ℂ) * ζ m k ⟨1 / 2, by norm_num, by norm_num⟩ = 0 := h1
      exact lattice_combination_ne_zero (has_fderiv_at_im_of_has_deriv_at _) (first_column_ne_zero_of_det_pos dif_105) (by push_cast; linear_combination h2)
    apply hw
    apply IsFractionRing.injective analytic_on_complex_ball integer_exponent_data
    rw [map_zero, map_sub, map_mul, ← IsScalarTower.algebraMap_apply,
      ← IsScalarTower.algebraMap_apply, ← to_fraction_eq_algebra_map hk']
    exact hm0
  have hnum : coordinate_directional_data ζ i * (algebraMap (AnalyticFieldExtensions_1.Z.DirectionalValuationData ℂ) (AnalyticFieldExtensions_1.Z.DirectionalValuationData integer_exponent_data) ((fun m => (exists_congruent_lift_of_small_coordinates m 0 0 : ℂ) : ℕ → ℂ) : AnalyticFieldExtensions_1.Z.DirectionalValuationData ℂ) -
      algebraMap (AnalyticFieldExtensions_1.Z.DirectionalValuationData ℂ) (AnalyticFieldExtensions_1.Z.DirectionalValuationData integer_exponent_data) ((fun m => (exists_congruent_lift_of_small_coordinates m 1 0 : ℂ) : ℕ → ℂ) : AnalyticFieldExtensions_1.Z.DirectionalValuationData ℂ) * coordinate_directional_data ζ k) =
      algebraMap (AnalyticFieldExtensions_1.Z.DirectionalValuationData ℂ) (AnalyticFieldExtensions_1.Z.DirectionalValuationData integer_exponent_data) ((fun m => (exists_congruent_lift_of_small_coordinates m 1 1 : ℂ) : ℕ → ℂ) : AnalyticFieldExtensions_1.Z.DirectionalValuationData ℂ) * coordinate_directional_data ζ k -
      algebraMap (AnalyticFieldExtensions_1.Z.DirectionalValuationData ℂ) (AnalyticFieldExtensions_1.Z.DirectionalValuationData integer_exponent_data) ((fun m => (exists_congruent_lift_of_small_coordinates m 0 1 : ℂ) : ℕ → ℂ) : AnalyticFieldExtensions_1.Z.DirectionalValuationData ℂ) := by
    rw [hcst, hcst, hcst, hcst, coordinate_directional_data, coordinate_directional_data, ← Filter.Germ.coe_mul, ← Filter.Germ.coe_sub,
      ← Filter.Germ.coe_mul, ← Filter.Germ.coe_mul, ← Filter.Germ.coe_sub, Filter.Germ.coe_eq]
    refine hgm.mono fun m hm => ?_
    obtain ⟨hi, hk', -, -, hrel⟩ := hm
    have hA : (⟨ζ m i, hi⟩ : analytic_on_complex_ball) * (algebraMap ℂ analytic_on_complex_ball (exists_congruent_lift_of_small_coordinates m 0 0 : ℂ) -
        algebraMap ℂ analytic_on_complex_ball (exists_congruent_lift_of_small_coordinates m 1 0 : ℂ) * (⟨ζ m k, hk'⟩ : analytic_on_complex_ball)) =
        algebraMap ℂ analytic_on_complex_ball (exists_congruent_lift_of_small_coordinates m 1 1 : ℂ) * (⟨ζ m k, hk'⟩ : analytic_on_complex_ball) - algebraMap ℂ analytic_on_complex_ball (exists_congruent_lift_of_small_coordinates m 0 1 : ℂ) := by
      apply Subtype.ext
      funext s
      show ζ m i s * ((exists_congruent_lift_of_small_coordinates m 0 0 : ℂ) - (exists_congruent_lift_of_small_coordinates m 1 0 : ℂ) * ζ m k s) =
        (exists_congruent_lift_of_small_coordinates m 1 1 : ℂ) * ζ m k s - (exists_congruent_lift_of_small_coordinates m 0 1 : ℂ)
      linear_combination hrel s
    have hB := congrArg (algebraMap analytic_on_complex_ball integer_exponent_data) hA
    simp only [map_mul, map_sub, ← IsScalarTower.algebraMap_apply] at hB
    show toM (ζ m i) * (algebraMap ℂ integer_exponent_data _ - algebraMap ℂ integer_exponent_data _ * toM (ζ m k)) =
      algebraMap ℂ integer_exponent_data _ * toM (ζ m k) - algebraMap ℂ integer_exponent_data _
    rw [to_fraction_eq_algebra_map hi, to_fraction_eq_algebra_map hk']
    exact hB
  rw [(eq_div_iff hden).2 hnum]
  exact K.div_mem (K.sub_mem (K.mul_mem (K.algebraMap_mem _) hk) (K.algebraMap_mem _))
    (K.sub_mem (K.algebraMap_mem _) (K.mul_mem (K.algebraMap_mem _) hk))

def CoordinateComplexityBounds {n : ℕ} (K0 : IntermediateField ℚ ℂ) (T FilteredCoefficientConditions : Finset (Fin n)) (a : Fin n → Fin n)
    (IndependentResidueFamily : Finset (MvPolynomial (Fin n) K0)) (summand_witt_lift : Fin n → ℂ)
    (J T1 I : Finset (Fin n)) (b : Fin n → Fin n) (J' : Finset (Fin n)) (x0 : Fin n → ℂ)
    (ζ : Fin n → analytic_parameter_space → ℂ) : Prop :=
  ValuativeRankOneBounds T FilteredCoefficientConditions a summand_witt_lift ∧
  Disjoint T1 J ∧ I ⊆ T1 ∧ I.Nonempty ∧ T1.card + ((J \ FilteredCoefficientConditions).image a).card ≤ I.card + T.card ∧
  (∀ i, i ∉ J → b i ∈ T1 ∧ ∃ N : ℕ, complex_polynomial_relation N (x0 i) (x0 (b i))) ∧
  (∀ G : MvPolynomial (Fin n) K0, MvPolynomial.aeval x0 G = 0 → MvPolynomial.aeval summand_witt_lift G = 0) ∧
  x0 ∈ AnalyticFieldExtensions_1.complex_polynomial_locus (complexify_polynomials IndependentResidueFamily) ∧
  (∀ (N : ℕ) (i k : Fin n), complex_polynomial_relation N (x0 i) (x0 k) → complex_polynomial_relation N (summand_witt_lift i) (summand_witt_lift k)) ∧
  (∀ i, ζ i ∈ analytic_on_complex_ball) ∧ (∀ i s, 0 < (ζ i s).im) ∧
  (∀ G : MvPolynomial (Fin n) K0,
    (∀ s, MvPolynomial.aeval (fun i => AnalyticFieldExtensions_1.complex_differential_factor (ζ i s)) G = 0) ↔ MvPolynomial.aeval x0 G = 0) ∧
  (∀ i ∈ I, ∃ s s' : analytic_parameter_space, ζ i s ≠ ζ i s') ∧
  (∀ i ∈ I, ∀ i' ∈ I, ∃ c : ℂ, ∀ s, ζ i s - ζ i' s = c) ∧
  (∀ (N : ℕ) (i k : Fin n), complex_polynomial_relation N (x0 i) (x0 k) →
    ∀ s, complex_polynomial_relation N (AnalyticFieldExtensions_1.complex_differential_factor (ζ i s)) (AnalyticFieldExtensions_1.complex_differential_factor (ζ k s))) ∧
  (∀ (N : ℕ) (i k : Fin n), (∀ s, complex_polynomial_relation N (AnalyticFieldExtensions_1.complex_differential_factor (ζ i s)) (AnalyticFieldExtensions_1.complex_differential_factor (ζ k s))) →
    complex_polynomial_relation N (x0 i) (x0 k)) ∧
  (∀ i ∈ J, ∀ s, AnalyticFieldExtensions_1.complex_differential_factor (ζ i s) = summand_witt_lift i) ∧
  (∀ i, i ∈ J' ↔ i ∈ J ∨ ∀ s s' : analytic_parameter_space, ζ i s = ζ i s')


theorem rank_one_translation_bound (polynomial_relation_iff : adjoint_translation_formula) {n : ℕ} (K0 : IntermediateField ℚ ℂ) (T FilteredCoefficientConditions : Finset (Fin n))
    (a : Fin n → Fin n) (IndependentResidueFamily : Finset (MvPolynomial (Fin n) K0)) (summand_witt_lift : Fin n → ℂ)
    (z : ℝ → Fin n → ℂ) (hS : ValuativeRankOneBounds T FilteredCoefficientConditions a summand_witt_lift) (h3 : polynomial_path_condition K0 T FilteredCoefficientConditions a (complexify_polynomials IndependentResidueFamily) z summand_witt_lift) :
    ∃ (J T1 I : Finset (Fin n)) (b : Fin n → Fin n) (J' : Finset (Fin n)) (x0 : Fin n → ℂ)
      (ζ : Fin n → analytic_parameter_space → ℂ), CoordinateComplexityBounds K0 T FilteredCoefficientConditions a IndependentResidueFamily summand_witt_lift J T1 I b J' x0 ζ := by
  classical
  haveI : Nonempty analytic_parameter_space := ⟨⟨1 / 2, by norm_num, by norm_num⟩⟩
  obtain ⟨J, T1, I, x0, -, -, h_loc_6874, hrel, -, h_le_1328, h_loc_5459, hcard, h_arg_6198, h_mem_2173, hind, halg, hF⟩ := h3
  have hsub : ∀ y, y ∈ ((algebraicClosure ℚ ℂ : IntermediateField ℚ ℂ) : Set ℂ) ∪ (K0 : Set ℂ) ∪
      summand_witt_lift '' (J : Set (Fin n)) → y ∈ adjoin_selected_coordinates K0 summand_witt_lift J :=
    fun y hy => IntermediateField.subset_adjoin ℚ _ hy
  have hQb : algebraicClosure ℚ ℂ ≤ adjoin_selected_coordinates K0 summand_witt_lift J := fun y hy => hsub y (Or.inl (Or.inl hy))
  have hK0 : K0 ≤ adjoin_selected_coordinates K0 summand_witt_lift J := fun y hy => hsub y (Or.inl (Or.inr hy))
  have hxJ : ∀ i ∈ J, summand_witt_lift i ∈ adjoin_selected_coordinates K0 summand_witt_lift J := fun i hi => hsub _ (Or.inr ⟨i, hi, rfl⟩)
  obtain ⟨ζ, h_mem_1368, h_loc_17558, h_loc_2754, h_arg_2381, h_arg_4899⟩ := polynomial_relation_iff (↥(adjoin_selected_coordinates K0 summand_witt_lift J)) n x0 I h_loc_5459 hind halg
  let h_loc_25129 : K0 →+* adjoin_selected_coordinates K0 summand_witt_lift J := (IntermediateField.inclusion hK0).toRingHom
  have is_unit_of_matrix_base_change : ∀ (v : Fin n → ℂ) (G : MvPolynomial (Fin n) K0),
      MvPolynomial.aeval v (MvPolynomial.map h_loc_25129 G) = MvPolynomial.aeval v G := by
    intro v G
    rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
    rfl
  choose b hb using hrel
  let b' : Fin n → Fin n := fun i => if h : i ∉ J then b i h else i
  refine ⟨J, T1, I, b', J ∪ Finset.univ.filter (fun i => ∀ s s' : analytic_parameter_space, ζ i s = ζ i s'), x0, ζ,
    hS, h_loc_6874, h_le_1328, h_loc_5459, hcard, ?_, ?_, h_arg_6198, ?_, h_mem_1368, h_loc_17558, ?_, h_arg_2381, h_arg_4899, ?_, ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨pri_105, N, -, hN⟩ := hb i hi
    have e : b' i = b i hi := dif_pos hi
    rw [e]
    exact ⟨pri_105, N, hN⟩
  · intro G hG
    rw [← is_unit_of_matrix_base_change summand_witt_lift G]
    exact hF _ (by rw [is_unit_of_matrix_base_change]; exact hG)
  · intro N i k hN
    exact polynomial_vanishing_transfer EllipticFunctionArithmetic.C.vanishing_of_many_curve_points hQb (ι := Unit) (fun _ => x0) summand_witt_lift
      (fun F hF0 => hF F (hF0 ())) N i k (fun _ => hN)
  · intro G
    rw [← is_unit_of_matrix_base_change x0 G]
    simp only [← is_unit_of_matrix_base_change _ G]
    exact h_loc_2754 _
  · intro N i k hN s
    exact polynomial_vanishing_transfer EllipticFunctionArithmetic.C.vanishing_of_many_curve_points hQb (ι := Unit) (fun _ => x0)
      (fun i => AnalyticFieldExtensions_1.complex_differential_factor (ζ i s)) (fun F hF0 => (h_loc_2754 F).2 (hF0 ()) s) N i k (fun _ => hN)
  · intro N i k hN
    exact polynomial_vanishing_transfer EllipticFunctionArithmetic.C.vanishing_of_many_curve_points hQb (ι := analytic_parameter_space) (fun s i => AnalyticFieldExtensions_1.complex_differential_factor (ζ i s)) x0
      (fun F hF0 => (h_loc_2754 F).1 hF0) N i k hN
  · intro i hi s
    let F : MvPolynomial (Fin n) (adjoin_selected_coordinates K0 summand_witt_lift J) :=
      MvPolynomial.X i - MvPolynomial.C (⟨summand_witt_lift i, hxJ i hi⟩ : adjoin_selected_coordinates K0 summand_witt_lift J)
    have hc : algebraMap (adjoin_selected_coordinates K0 summand_witt_lift J) ℂ ⟨summand_witt_lift i, hxJ i hi⟩ = summand_witt_lift i := rfl
    have h0 : MvPolynomial.aeval x0 F = 0 := by
      simp only [F, map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C, hc, h_mem_2173 i hi, sub_self]
    have h1 := (h_loc_2754 F).2 h0 s
    simp only [F, map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C, hc] at h1
    exact sub_eq_zero.1 h1
  · intro i
    simp

theorem aeval_eq_zero_of_mem_span {n : ℕ} {K0 : IntermediateField ℚ ℂ}
    (IndependentResidueFamily : Finset (MvPolynomial (Fin n) K0)) (y : Fin n → ℂ) (hy : y ∈ AnalyticFieldExtensions_1.complex_polynomial_locus (complexify_polynomials IndependentResidueFamily))
    (G : MvPolynomial (Fin n) K0) (hG : G ∈ Ideal.span (IndependentResidueFamily : Set (MvPolynomial (Fin n) K0))) :
    MvPolynomial.aeval y G = 0 := by
  have hle : Ideal.span (IndependentResidueFamily : Set (MvPolynomial (Fin n) K0)) ≤
      RingHom.ker (MvPolynomial.aeval y).toRingHom := by
    rw [Ideal.span_le]
    intro G' hG'
    rw [SetLike.mem_coe, RingHom.mem_ker]
    have hmem : MvPolynomial.map (algebraMap K0 ℂ) G' ∈ complexify_polynomials IndependentResidueFamily := by
      unfold complexify_polynomials
      convert Finset.mem_image_of_mem (MvPolynomial.map (algebraMap K0 ℂ)) hG'
    have h1 := hy _ hmem
    rw [MvPolynomial.eval_map] at h1
    exact h1
  exact hle hG

theorem trdeg_union_ge_add {K C F : Type} [Field K] [Field C] [Field F] [Algebra K C] [Algebra C F]
    [Algebra K F] [IsScalarTower K C F] (A B : Set F) (hB : B ⊆ Set.range (algebraMap C F)) :
    AnalyticFieldExtensions_1.exi_111 C A + AnalyticFieldExtensions_1.exi_111 K B ≤ AnalyticFieldExtensions_1.exi_111 K (A ∪ B) := by
  rw [AnalyticFieldExtensions_1.S.IntermediateFieldPolynomial.intermediate_field_bound_holds_1 K F A B, add_comm]
  gcongr
  let f : C →+* F := algebraMap C F
  let S : IntermediateField K F :=
    { f.fieldRange with
      algebraMap_mem' := fun k => (RingHom.mem_fieldRange).2
        ⟨algebraMap K C k, (IsScalarTower.algebraMap_apply K C F k).symm⟩ }
  have hle : IntermediateField.adjoin K B ≤ S := IntermediateField.adjoin_le_iff.2 (fun y hy => by
    obtain ⟨c, rfl⟩ := hB hy
    exact (RingHom.mem_fieldRange).2 ⟨c, rfl⟩)
  let e : C ≃+* f.fieldRange := f.rangeRestrictFieldEquiv
  let psi_cast_add : IntermediateField.adjoin K B →+* f.fieldRange :=
    { toFun := fun l => ⟨(l : F), hle l.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  letI : Algebra (IntermediateField.adjoin K B) C := (e.symm.toRingHom.comp psi_cast_add).toAlgebra
  haveI : IsScalarTower (IntermediateField.adjoin K B) C F :=
    IsScalarTower.of_algebraMap_eq (fun l => by
      show (l : F) = f (e.symm ⟨(l : F), hle l.2⟩)
      have h1 := congrArg Subtype.val (e.apply_symm_apply ⟨(l : F), hle l.2⟩)
      exact h1.symm)
  exact AnalyticFieldExtensions_1.S.IntermediateFieldPolynomial.analytic_field_algebra_theorem (IntermediateField.adjoin K B) C F A

theorem eval_map_analytic_image (h4 : coordinate_valuation_1) {n : ℕ} {K0 : IntermediateField ℚ ℂ} (ζ : Fin n → analytic_parameter_space → ℂ)
    (hA : ∀ i, ζ i ∈ analytic_on_complex_ball) (hIm : ∀ i s, 0 < (ζ i s).im) (G : MvPolynomial (Fin n) K0) :
    MvPolynomial.eval₂ (algebraMap ℂ integer_exponent_data) (fun i => toM (fun s => AnalyticFieldExtensions_1.complex_differential_factor (ζ i s)))
        (MvPolynomial.map (algebraMap K0 ℂ) G) = 0 ↔
      ∀ s, MvPolynomial.aeval (fun i => AnalyticFieldExtensions_1.complex_differential_factor (ζ i s)) G = 0 := by
  obtain ⟨hmem, heq⟩ : (fun s => MvPolynomial.eval (fun j => AnalyticFieldExtensions_1.complex_differential_factor (ζ j s))
      (MvPolynomial.map (algebraMap K0 ℂ) G)) ∈ analytic_on_complex_ball ∧
      MvPolynomial.eval₂ (algebraMap ℂ integer_exponent_data) (fun i => toM (fun s => AnalyticFieldExtensions_1.complex_differential_factor (ζ i s)))
        (MvPolynomial.map (algebraMap K0 ℂ) G) =
        toM (fun s => MvPolynomial.eval (fun j => AnalyticFieldExtensions_1.complex_differential_factor (ζ j s))
          (MvPolynomial.map (algebraMap K0 ℂ) G)) :=
    polynomial_eval_analytic_image _ (fun i s => AnalyticFieldExtensions_1.complex_differential_factor (ζ i s)) (fun i => differential_factor_mem_analytic h4 (hA i) (hIm i))
  rw [heq, to_meromorphic_eq_zero_iff hmem]
  constructor
  · intro h s
    have h1 := congrFun h s
    simpa [MvPolynomial.eval_map, MvPolynomial.aeval_def] using h1
  · intro h
    funext s
    simpa [MvPolynomial.eval_map, MvPolynomial.aeval_def] using h s

theorem image_rank_le_card {C F : Type} [Field C] [Field F] [Algebra C F] {n : ℕ} (f : Fin n → F)
    (S : Finset (Fin n)) : AnalyticFieldExtensions_1.exi_111 C (f '' ↑S) ≤ S.card :=
  (rank_le_card_of_minor _).trans ((Set.encard_image_le _ _).trans (Set.encard_coe_eq_coe_finsetCard S).le)

theorem intermediate_field_analyticity_of_translation (h2b : analytic_extension_condition_48) (h_lt_1297 : germ_derivation_constants_descend) (h_loc_809 : analytic_extension_condition_2) (h2f : analytic_field_condition_9) (h3a : analytic_on_ball_is_domain) (h_le_2024 : rank_one_analytic_subfield_condition)
    (h_le_2638 : intermediate_field_condition_88) (h4 : coordinate_valuation_1) (pol_110 : adjoint_mem_and_neg_eigenvalue) (polynomial_relation_iff : adjoint_translation_formula) : intermediate_field_analyticity_2 := by
  classical
  intro h_arg_10247 n h_loc_9143 K0 hK0 x r hx T FilteredCoefficientConditions a IndependentResidueFamily h_loc_8922 h_le_3485 hlo_122
  haveI : IsDomain analytic_on_complex_ball := h3a
  letI iC : Algebra (AnalyticFieldExtensions_1.Z.DirectionalValuationData ℂ) (AnalyticFieldExtensions_1.Z.DirectionalValuationData integer_exponent_data) := (map_directional_valuation_data (algebraMap ℂ integer_exponent_data)).toAlgebra
  letI iK : Algebra K0 (AnalyticFieldExtensions_1.Z.DirectionalValuationData ℂ) := (complex_constant_hom.comp (algebraMap K0 ℂ)).toAlgebra
  letI h_arg_9295 : Algebra K0 (AnalyticFieldExtensions_1.Z.DirectionalValuationData integer_exponent_data) :=
    ((map_directional_valuation_data (algebraMap ℂ integer_exponent_data)).comp (complex_constant_hom.comp (algebraMap K0 ℂ))).toAlgebra
  haveI h_loc_19458 : @IsScalarTower K0 (AnalyticFieldExtensions_1.Z.DirectionalValuationData ℂ) (AnalyticFieldExtensions_1.Z.DirectionalValuationData integer_exponent_data) Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have exi_115 : ∀ᶠ m in hyp, ∃ d : Finset (Fin n) × Finset (Fin n) × Finset (Fin n) ×
      (Fin n → Fin n) × Finset (Fin n), ∃ (x0 : Fin n → ℂ) (ζ : Fin n → analytic_parameter_space → ℂ),
        CoordinateComplexityBounds K0 T FilteredCoefficientConditions a IndependentResidueFamily (x m) d.1 d.2.1 d.2.2.1 d.2.2.2.1 d.2.2.2.2 x0 ζ := by
    refine hlo_122.mono fun m hm => ?_
    obtain ⟨hS, g, z, -, -, h3⟩ := hm
    obtain ⟨J, T1, I, b, J', x0, ζ, h⟩ := rank_one_translation_bound polynomial_relation_iff K0 T FilteredCoefficientConditions a IndependentResidueFamily (x m) z hS h3
    exact ⟨(J, T1, I, b, J'), x0, ζ, h⟩
  haveI : Nonempty (Finset (Fin n) × Finset (Fin n) × Finset (Fin n) × (Fin n → Fin n) ×
      Finset (Fin n)) := ⟨(∅, ∅, ∅, id, ∅)⟩
  obtain ⟨⟨J, T1, I, b, J'⟩, h_loc_17698⟩ := eventually_exists_fixed_witness h2f exi_115
  obtain ⟨xz, hxz⟩ := eventually_exists_choice_1 (β := (Fin n → ℂ) × (Fin n → analytic_parameter_space → ℂ))
    (Q := fun m p => CoordinateComplexityBounds K0 T FilteredCoefficientConditions a IndependentResidueFamily (x m) J T1 I b J' p.1 p.2)
    (h_loc_17698.mono fun m ⟨x0, ζ, h⟩ => ⟨(x0, ζ), h⟩)
  let x0 : ℕ → Fin n → ℂ := fun m => (xz m).1
  let ζ : ℕ → Fin n → analytic_parameter_space → ℂ := fun m => (xz m).2
  have hP : ∀ᶠ m in hyp, CoordinateComplexityBounds K0 T FilteredCoefficientConditions a IndependentResidueFamily (x m) J T1 I b J' (x0 m) (ζ m) := hxz
  obtain ⟨m0, hm0⟩ := hP.exists
  obtain ⟨-, h_loc_6874, h_le_1328, h_loc_5459, hcard, dedekind_bound_of_eliminant, -, -, -, -, -, -, h_loc_16230, -, -, -, -, h_measurable_58⟩ := hm0
  have h_mem_831 : ∀ i, i ∉ J → b i ∈ T1 := fun i hi => (dedekind_bound_of_eliminant i hi).1
  have h_loc_24985 : ∀ i ∈ J, i ∈ J' := fun i hi => (h_measurable_58 i).2 (Or.inl hi)
  have hIJ' : ∀ i ∈ I, i ∉ J' := by
    intro i hi blo_104
    rcases (h_measurable_58 i).1 blo_104 with h | h
    · exact Finset.disjoint_left.1 h_loc_6874 (h_le_1328 hi) h
    · obtain ⟨s, s', hss⟩ := h_loc_16230 i hi
      exact hss (h s s')
  have h_loc_2849 : ∀ i, i ∉ J → ∀ᶠ m in hyp, ζ m i ∈ analytic_on_complex_ball ∧ ζ m (b i) ∈ analytic_on_complex_ball ∧
      (∀ s, 0 < (ζ m i s).im) ∧ (∀ s, 0 < (ζ m (b i) s).im) ∧
      ∃ g : Matrix (Fin 2) (Fin 2) ℤ, 0 < g.det ∧ ∀ s, (g 0 0 : ℂ) * ζ m i s + (g 0 1 : ℂ) =
        ζ m (b i) s * ((g 1 0 : ℂ) * ζ m i s + (g 1 1 : ℂ)) := by
    intro i hi
    refine hP.mono fun m hm => ?_
    obtain ⟨-, -, -, -, -, h_loc_13604, -, -, -, hA, hIm, -, -, -, h_mem_847, -, -, -⟩ := hm
    obtain ⟨-, N, hN⟩ := h_loc_13604 i hi
    exact ⟨hA i, hA (b i), hIm i, hIm (b i), mobius_relation_of_modular_relation h_le_2024 EllipticFunctionArithmetic.J.residue_linear_independence_criterion (hA i) (hA (b i))
      (hIm i) (hIm (b i)) N (h_mem_847 N i (b i) hN)⟩
  have h_iff_30 : ∀ i, i ∉ J → (i ∈ J' ↔ b i ∈ J') := by
    intro i hi
    obtain ⟨m, hm, hmb⟩ := (hP.and (h_loc_2849 i hi)).exists
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hJ'⟩ := hm
    obtain ⟨-, -, h_mem_1009, h_loc_9664, g, dif_105, hrel⟩ := hmb
    have pri_105 : b i ∉ J := Finset.disjoint_left.1 h_loc_6874 (h_mem_831 i hi)
    rw [hJ', hJ']
    simp only [hi, pri_105, false_or]
    exact mobius_identity_of_cross_mul h_mem_1009 h_loc_9664 g dif_105 hrel
  obtain ⟨i0, mul_vec_mem_kernel⟩ := h_loc_5459
  let U : Finset (Fin n) := J'ᶜ
  have hU : ∀ i, i ∈ U ↔ i ∉ J' := fun i => Finset.mem_compl
  have hUne : U.Nonempty := ⟨i0, (hU i0).2 (hIJ' i0 mul_vec_mem_kernel)⟩
  have hgU : ∀ᶠ m in hyp, ∀ i ∈ U, ζ m i ∈ analytic_on_complex_ball ∧ (∀ s, 0 < (ζ m i s).im) ∧
      ∃ s s', ζ m i s ≠ ζ m i s' := by
    refine hP.mono fun m hm i hi => ?_
    obtain ⟨-, -, -, -, -, -, -, -, -, hA, hIm, -, -, -, -, -, -, hJ'⟩ := hm
    refine ⟨hA i, hIm i, ?_⟩
    by_contra hc
    push Not at hc
    exact (hU i).1 hi ((hJ' i).2 (Or.inr hc))
  rcases analytic_rank_bound h_arg_10247 h2b h_lt_1297 h_loc_809 h2f h_le_2638 h4 pol_110 U hUne ζ hgU with h1 | ⟨i, -, k, -, hik, N, hN⟩
  swap
  · exfalso
    obtain ⟨m, ⟨hm, h_loc_4948⟩, hnot⟩ := ((hP.and hN).and (hx.2 N i k (Or.inl hik))).exists
    obtain ⟨-, -, -, -, -, -, -, -, h5, -, -, -, -, -, -, hlo_120, -, -⟩ := hm
    exact hnot (h5 N i k (hlo_120 N i k h_loc_4948))

  let B : Finset (Fin n) := insert i0 (T1 \ (J' ∪ I))
  have h_mem_1369 : ∀ i ∈ T1, i ∉ J' →
      coordinate_directional_data ζ i ∈ IntermediateField.adjoin (AnalyticFieldExtensions_1.Z.DirectionalValuationData ℂ) (coordinate_directional_data ζ '' ↑B) := by
    intro i hi h_loc_12577
    by_cases h_loc_22587 : i ∈ I
    · refine directional_relation_of_constant_sub ζ i i0 (hP.mono fun m hm => ?_) _
        (IntermediateField.subset_adjoin _ _ ⟨i0, Finset.mem_insert_self _ _, rfl⟩)
      obtain ⟨-, -, -, -, -, -, -, -, -, hA, -, -, -, hdiff, -, -, -, -⟩ := hm
      exact ⟨hA i, hA i0, hdiff i h_loc_22587 i0 mul_vec_mem_kernel⟩
    · exact IntermediateField.subset_adjoin _ _
        ⟨i, Finset.mem_insert_of_mem (Finset.mem_sdiff.2 ⟨hi, by simp [h_loc_12577, h_loc_22587]⟩), rfl⟩
  have h_mem_616 : ∀ i ∈ U, coordinate_directional_data ζ i ∈ IntermediateField.adjoin (AnalyticFieldExtensions_1.Z.DirectionalValuationData ℂ) (coordinate_directional_data ζ '' ↑B) := by
    intro i hiU
    have h_loc_12577 := (hU i).1 hiU
    by_cases h_mem_2404 : i ∈ T1
    · exact h_mem_1369 i h_mem_2404 h_loc_12577
    · have h_loc_702 : i ∉ J := fun h => h_loc_12577 (h_loc_24985 i h)
      have hk := h_mem_1369 (b i) (h_mem_831 i h_loc_702) (fun h => h_loc_12577 ((h_iff_30 i h_loc_702).2 h))
      exact coordinate_relation_of_eventually_mobius ζ i (b i) ((h_loc_2849 i h_loc_702).mono fun m hm =>
        ⟨hm.1, hm.2.1, hm.2.2.2.1, hm.2.2.2.2⟩) _ hk
  have h_le_1251 : AnalyticFieldExtensions_1.exi_111 (AnalyticFieldExtensions_1.Z.DirectionalValuationData ℂ) (coordinate_valuation_data ζ '' ↑U) ≤ B.card := by
    refine (trdeg_le_encard_of_subset_adjoin (coordinate_valuation_data ζ '' ↑U) (coordinate_directional_data ζ '' ↑B) ?_).trans
      ((Set.encard_image_le (coordinate_directional_data ζ) (↑B : Set (Fin n))).trans
        (Set.encard_coe_eq_coe_finsetCard B).le)
    rintro y ⟨i, hi, rfl⟩
    rw [coordinate_valuation_eq_mul_directional ζ i (hP.mono fun m hm => hm.2.2.2.2.2.2.2.2.2.1 i)]
    exact mul_mem (IntermediateField.algebraMap_mem _ _) (h_mem_616 i hi)
  have h_loc_24386 : ∀ G : MvPolynomial (Fin n) K0, MvPolynomial.aeval (coordinate_sequences x) G = 0 ↔
      ∀ᶠ m in hyp, MvPolynomial.aeval (x m) G = 0 := by
    intro G
    rw [MvPolynomial.aeval_def, show algebraMap K0 (AnalyticFieldExtensions_1.Z.DirectionalValuationData ℂ) = complex_constant_hom.comp (algebraMap K0 ℂ) from rfl,
      ← MvPolynomial.eval₂_map, show coordinate_sequences x = fun j => ((fun m => x m j : ℕ → ℂ) : AnalyticFieldExtensions_1.Z.DirectionalValuationData ℂ) from rfl,
      germ_polynomial_evaluation _ (RingHom.id ℂ) complex_constant_hom (fun _ => rfl) x, class_eq_zero_iff_eventually_zero]
    simp only [MvPolynomial.eval₂_map, RingHom.id_comp, MvPolynomial.aeval_def]
  have h_mem_1528 : ∀ G : MvPolynomial (Fin n) K0, MvPolynomial.aeval (directional_valuation ζ) G = 0 ↔
      ∀ᶠ m in hyp, MvPolynomial.aeval (x0 m) G = 0 := by
    intro G
    rw [MvPolynomial.aeval_def, show algebraMap K0 (AnalyticFieldExtensions_1.Z.DirectionalValuationData integer_exponent_data) =
        ((map_directional_valuation_data (algebraMap ℂ integer_exponent_data)).comp complex_constant_hom).comp (algebraMap K0 ℂ) from rfl,
      ← MvPolynomial.eval₂_map, show directional_valuation ζ = fun i =>
        ((fun m => toM (fun s => AnalyticFieldExtensions_1.complex_differential_factor (ζ m i s)) : ℕ → integer_exponent_data) : AnalyticFieldExtensions_1.Z.DirectionalValuationData integer_exponent_data) from rfl,
      germ_polynomial_evaluation _ (algebraMap ℂ integer_exponent_data) ((map_directional_valuation_data (algebraMap ℂ integer_exponent_data)).comp complex_constant_hom) (fun _ => rfl),
      class_eq_zero_iff_eventually_zero]
    constructor
    · intro h
      refine (h.and hP).mono fun m hm => ?_
      obtain ⟨hm, h_loc_542⟩ := hm
      obtain ⟨-, -, -, -, -, -, -, -, -, hA, hIm, h_loc_22585, -, -, -, -, -, -⟩ := h_loc_542
      exact (h_loc_22585 G).1 ((eval_map_analytic_image h4 (ζ m) hA hIm G).1 hm)
    · intro h
      refine (h.and hP).mono fun m hm => ?_
      obtain ⟨hm, h_loc_542⟩ := hm
      obtain ⟨-, -, -, -, -, -, -, -, -, hA, hIm, h_loc_22585, -, -, -, -, -, -⟩ := h_loc_542
      exact (eval_map_analytic_image h4 (ζ m) hA hIm G).2 ((h_loc_22585 G).2 hm)
  have local_valuation_transfer_of_variable_family : ∀ G : MvPolynomial (Fin n) K0, MvPolynomial.aeval (directional_valuation ζ) G = 0 ↔
      MvPolynomial.aeval (coordinate_sequences x) G = 0 := by
    intro G
    rw [h_mem_1528, h_loc_24386]
    constructor
    · intro h
      exact (h.and hP).mono fun m hm => hm.2.2.2.2.2.2.2.1 G hm.1
    · intro h
      have hG : G ∈ Ideal.span (IndependentResidueFamily : Set (MvPolynomial (Fin n) K0)) := (h_le_3485 G).1 h
      exact hP.mono fun m hm => aeval_eq_zero_of_mem_span IndependentResidueFamily (x0 m) hm.2.2.2.2.2.2.2.1 G hG
  have h_loc_14953 := AnalyticFieldExtensions_1.S.IntermediateFieldPolynomial.intermediate_field_polynomial_condition_holds_8 K0 (AnalyticFieldExtensions_1.Z.DirectionalValuationData integer_exponent_data) (AnalyticFieldExtensions_1.Z.DirectionalValuationData ℂ) (Fin n) (directional_valuation ζ) (coordinate_sequences x) local_valuation_transfer_of_variable_family
  have hB : directional_valuation ζ '' ↑J' ⊆ Set.range (algebraMap (AnalyticFieldExtensions_1.Z.DirectionalValuationData ℂ) (AnalyticFieldExtensions_1.Z.DirectionalValuationData integer_exponent_data)) := by
    rintro y ⟨i, hi, rfl⟩
    refine ⟨((fun m => AnalyticFieldExtensions_1.complex_differential_factor (ζ m i ⟨1 / 2, by norm_num, by norm_num⟩) : ℕ → ℂ) : AnalyticFieldExtensions_1.Z.DirectionalValuationData ℂ), ?_⟩
    show ((fun m => algebraMap ℂ integer_exponent_data (AnalyticFieldExtensions_1.complex_differential_factor (ζ m i ⟨1 / 2, by norm_num, by norm_num⟩)) :
      ℕ → integer_exponent_data) : AnalyticFieldExtensions_1.Z.DirectionalValuationData integer_exponent_data) = directional_valuation ζ i
    rw [directional_valuation, Filter.Germ.coe_eq]
    refine hP.mono fun m hm => ?_
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hJx, hJ'⟩ := hm
    have hconst : (fun s => AnalyticFieldExtensions_1.complex_differential_factor (ζ m i s)) =
        fun _ => AnalyticFieldExtensions_1.complex_differential_factor (ζ m i ⟨1 / 2, by norm_num, by norm_num⟩) := by
      funext s
      rcases (hJ' i).1 hi with blo_104 | hc
      · rw [hJx i blo_104 s, hJx i blo_104]
      · rw [hc s]
    show algebraMap ℂ integer_exponent_data _ = toM _
    rw [hconst, constant_to_algebra_map]
  have hunion : directional_valuation ζ '' ↑U ∪ directional_valuation ζ '' ↑J' = directional_valuation ζ '' Set.univ := by
    rw [← Set.image_union]
    congr 1
    ext i
    by_cases h : i ∈ J' <;> simp [U]
  have h_loc_4236 := trdeg_union_ge_add (K := K0) (C := AnalyticFieldExtensions_1.Z.DirectionalValuationData ℂ) (F := AnalyticFieldExtensions_1.Z.DirectionalValuationData integer_exponent_data) (directional_valuation ζ '' ↑U) (directional_valuation ζ '' ↑J') hB
  rw [hunion] at h_loc_4236

  let e := J'.orderEmbOfFin rfl
  let x' : ℕ → Fin J'.card → ℂ := fun m i => x m (e i)
  have hlt : J'.card < n := by
    have h1 : J' ≠ Finset.univ := fun h => hIJ' i0 mul_vec_mem_kernel (h ▸ Finset.mem_univ i0)
    simpa using (Finset.card_lt_iff_ne_univ J').2 h1
  have hpre : ∀ j ∈ J', ∃ j' : Fin J'.card, e j' = j := fun j hj => by
    have h1 : j ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hj
    exact h1
  have h_loc_15655 : coordinate_sequence_condition_1 K0 x' (((J \ FilteredCoefficientConditions).image a).card + (T1 ∩ J').card) 0 := by
    unfold coordinate_sequence_condition_1
    refine ⟨hP.mono fun m hm => ⟨?_, by simp⟩, fun N i' k' h => hx.2 N (e i') (e k') ?_⟩
    · obtain ⟨hS, -, -, -, -, h_loc_13604, -, -, h5, -, -, -, -, -, -, -, -, -⟩ := hm
      let ThetaTransformationLaw : Finset (Fin n) := ((J \ FilteredCoefficientConditions).image a).image
        (fun k => if h : ∃ i ∈ J \ FilteredCoefficientConditions, a i = k then h.choose else k) ∪ (T1 ∩ J')
      show ∃ T'' : Finset (Fin J'.card), T''.card ≤ _ ∧ ∀ i, _
      refine ⟨Finset.univ.filter (fun i' => e i' ∈ ThetaTransformationLaw), ?_, fun i' => ?_⟩
      · calc (Finset.univ.filter (fun i' => e i' ∈ ThetaTransformationLaw)).card ≤ ThetaTransformationLaw.card :=
              Finset.card_le_card_of_injOn e (by intro i' hi'; exact (Finset.mem_filter.1 hi').2)
                e.injective.injOn
          _ ≤ _ := (Finset.card_union_le _ _).trans (Nat.add_le_add_right Finset.card_image_le _)
      · have h_loc_12577 : e i' ∈ J' := Finset.orderEmbOfFin_mem J' rfl i'
        by_cases h_loc_702 : e i' ∈ J
        · by_cases lie_filtration_index : e i' ∈ FilteredCoefficientConditions
          · left
            exact ⟨x m (e i'), (hS.1 (e i')).1 lie_filtration_index, fun y hy => by
              rw [Set.mem_singleton_iff] at hy
              subst hy
              rfl⟩
          · right
            have hex : ∃ i ∈ J \ FilteredCoefficientConditions, a i = a (e i') := ⟨e i', Finset.mem_sdiff.2 ⟨h_loc_702, lie_filtration_index⟩, rfl⟩
            obtain ⟨hc1, nor_101⟩ := hex.choose_spec
            obtain ⟨j'', h_ne_zero_123⟩ := hpre _ (h_loc_24985 _ (Finset.mem_sdiff.1 hc1).1)
            refine ⟨j'', Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, ?_⟩
            · rw [h_ne_zero_123]
              apply Finset.mem_union_left
              rw [Finset.mem_image]
              exact ⟨a (e i'), Finset.mem_image_of_mem _ (Finset.mem_sdiff.2 ⟨h_loc_702, lie_filtration_index⟩), dif_pos hex⟩
            · obtain ⟨-, -, exists_symplectic_action_with_shift, hN1⟩ := hS.2.2.2 (e i') lie_filtration_index
              obtain ⟨-, -, N2, hN2⟩ := hS.2.2.2 _ (Finset.mem_sdiff.1 hc1).2
              rw [nor_101] at hN2
              obtain ⟨K, hK⟩ := EllipticFunctionArithmetic.J.polynomial_root_condition_holds_1 N2 exists_symplectic_action_with_shift _ _ _ (EllipticFunctionArithmetic.J.polynomial_matrix_holds _ _ _ hN2) hN1
              refine ⟨K, fun y hy => ?_⟩
              rw [Set.mem_singleton_iff] at hy
              subst hy
              show complex_polynomial_relation K (x m (e j'')) (x m (e i'))
              rw [h_ne_zero_123]
              exact hK
        · right
          have pri_105 := (h_iff_30 (e i') h_loc_702).1 h_loc_12577
          obtain ⟨j'', h_ne_zero_123⟩ := hpre _ pri_105
          refine ⟨j'', Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · rw [h_ne_zero_123]
            exact Finset.mem_union_right _ (Finset.mem_inter.2 ⟨h_mem_831 _ h_loc_702, pri_105⟩)
          · obtain ⟨-, N, hN⟩ := h_loc_13604 (e i') h_loc_702
            refine ⟨N, fun y hy => ?_⟩
            rw [Set.mem_singleton_iff] at hy
            subst hy
            show complex_polynomial_relation N (x m (e j'')) (x m (e i'))
            rw [h_ne_zero_123]
            exact EllipticFunctionArithmetic.J.polynomial_matrix_holds _ _ _ (h5 N _ _ hN)
    · rcases h with h | h
      · exact Or.inl (e.injective.ne h)
      · exact Or.inr h
  have h_loc_23995 := h_loc_9143 J'.card hlt K0 hK0 x' _ 0 h_loc_15655
  have hrange : Set.range (coordinate_sequences x') = coordinate_sequences x '' ↑J' := by
    rw [show coordinate_sequences x' = coordinate_sequences x ∘ e from rfl, Set.range_comp, Finset.range_orderEmbOfFin]
  have hv' : directional_dimension K0 (Set.range (coordinate_sequences x')) = AnalyticFieldExtensions_1.exi_111 K0 (directional_valuation ζ '' ↑J') := by
    rw [hrange, h_loc_14953]
    rfl
  have wed_100 : directional_dimension K0 (Set.range (coordinate_sequences x)) = AnalyticFieldExtensions_1.exi_111 K0 (directional_valuation ζ '' Set.univ) := by
    rw [← Set.image_univ, h_loc_14953]
    rfl
  rw [wed_100]
  rw [hv'] at h_loc_23995
  have h_le_6454 : AnalyticFieldExtensions_1.exi_111 (AnalyticFieldExtensions_1.Z.DirectionalValuationData ℂ) (directional_valuation ζ '' ↑U) ≤ U.card := image_rank_le_card _ _
  have h_le_5311 : AnalyticFieldExtensions_1.exi_111 K0 (directional_valuation ζ '' ↑J') ≤ J'.card := image_rank_le_card _ _
  have h_le_5584 : AnalyticFieldExtensions_1.exi_111 K0 (directional_valuation ζ '' Set.univ) ≤ n := by
    rw [← Finset.coe_univ]
    exact (image_rank_le_card _ _).trans (by simp)
  have hUc : U.card = n - J'.card := by simp [U, Finset.card_compl]
  have h_le_7274 : J'.card ≤ n := by simpa using Finset.card_le_univ J'
  have hBc : B.card ≤ (T1 \ (J' ∪ I)).card + 1 := Finset.card_insert_le _ _
  have hsplit : (T1 \ (J' ∪ I)).card + (T1 ∩ (J' ∪ I)).card = T1.card :=
    Finset.card_sdiff_add_card_inter _ _
  have hdisj : Disjoint (T1 ∩ J') I :=
    Finset.disjoint_left.2 (fun i hi h_loc_22587 => hIJ' i h_loc_22587 (Finset.mem_inter.1 hi).2)
  have hsub : (T1 ∩ J') ∪ I ⊆ T1 ∩ (J' ∪ I) := by
    intro i hi
    rcases Finset.mem_union.1 hi with h | h
    · exact Finset.mem_inter.2 ⟨(Finset.mem_inter.1 h).1,
        Finset.mem_union_left _ (Finset.mem_inter.1 h).2⟩
    · exact Finset.mem_inter.2 ⟨h_le_1328 h, Finset.mem_union_right _ h⟩
  have h_loc_18816 : (T1 ∩ J').card + I.card ≤ (T1 ∩ (J' ∪ I)).card := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_card hsub
  generalize AnalyticFieldExtensions_1.exi_111 (AnalyticFieldExtensions_1.Z.DirectionalValuationData ℂ) (coordinate_valuation_data ζ '' ↑U) = etale_solution_span_pow at h1 h_le_1251
  generalize AnalyticFieldExtensions_1.exi_111 (AnalyticFieldExtensions_1.Z.DirectionalValuationData ℂ) (directional_valuation ζ '' ↑U) = yR at h1 h_loc_4236 h_le_6454
  generalize AnalyticFieldExtensions_1.exi_111 K0 (directional_valuation ζ '' ↑J') = h_arg_1674 at h_loc_4236 h_loc_23995 h_le_5311
  generalize AnalyticFieldExtensions_1.exi_111 K0 (directional_valuation ζ '' Set.univ) = coordinate_function_1 at h_loc_4236 h_le_5584 ⊢
  lift etale_solution_span_pow to ℕ using ne_top_of_le_ne_top (ENat.natCast_ne_top _) h_le_1251
  lift yR to ℕ using ne_top_of_le_ne_top (ENat.natCast_ne_top _) h_le_6454
  lift h_arg_1674 to ℕ using ne_top_of_le_ne_top (ENat.natCast_ne_top _) h_le_5311
  lift coordinate_function_1 to ℕ using ne_top_of_le_ne_top (ENat.natCast_ne_top _) h_le_5584
  norm_cast at h1 h_le_1251 h_loc_4236 h_loc_23995 ⊢
  omega

end

end AnalyticFieldExtensions_1.Z.AnalyticExtension_1
