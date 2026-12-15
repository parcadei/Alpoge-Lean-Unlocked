import P.FilteredRationalSection_M42829
import P.HomogeneousVanishingBound_M94583
import P.FgAdjoinAndIsTranscendenceBasis_M97268

set_option autoImplicit false
noncomputable section
namespace ArithmeticAlgebra.DirectSumDecomposition
open Matrix Complex finite_scale_index finite_scale_index.L ArithmeticMatrix ArithmeticMatrix.S ArithmeticMatrix.matrix_index_condition ArithmeticMatrix.exponential_coordinate_list ArithmeticMatrix.PeriodDomainRepresentation MvPolynomial
open is_admissible_matrix (is_semisimple_ad_of_commuting exists_nonzero_twisted_power_sum)
open finite_scale_index.analytic_on_complex_ball (sum_100 local_parameter)
variable {n : ℕ} {D : ApproximateRootTranslations n} {μ₀ : complex_coordinate_condition n ℂ} {χ χ' : complex_coordinate_condition n ℚ} {φ φ' : complex_coordinate_condition n ℂ → ℂ} {Γ : Subgroup (matrix_transformation_group n)}

theorem normalized_lie_matrix_bound {δ V} (h : V ⊆ prime_quotient_substitution_relations D μ₀) (k : ∀ μ ∈ prime_quotient_substitution_relations D μ₀, μ ∉ V → ∃ F ∈ bounded_degree_functions_1 D μ₀ Γ δ, F μ ≠ 0 ∧ ∀ ν ∈ V, F ν = 0) :
    CutOutInWeight_1 D μ₀ Γ δ V := ⟨{F ∈ bounded_degree_functions_1 D μ₀ Γ δ | ∀ ν ∈ V, F ν = 0}, fun _ => And.left, Set.ext fun μ =>
  ⟨fun m => ⟨h m, fun _ p => p.2 μ m⟩, fun m => by_contra fun c => let ⟨F, a, b, d⟩ := k μ m.1 c; b (m.2 F ⟨a, d⟩)⟩⟩
structure HolomorphicTransformationLaw (D : ApproximateRootTranslations n) (μ₀ : complex_coordinate_condition n ℂ) (χ : complex_coordinate_condition n ℚ) (φ : complex_coordinate_condition n ℂ → ℂ) : Prop where
  ho : ∃ f : DifferentialGeneratingSystem D μ₀ → ℂ, ∀ μ F, IntegralDifferentialBasis D μ₀ μ F → AnalyticAt ℂ f F ∧ f F = φ μ
  reindex_sigma_of_admissible : ∀ s ∈ G D ℂ 2, ∀ μ ∈ prime_quotient_substitution_relations D μ₀, φ ((1 + ad D.L ℂ (-s)) *ᵥ μ) = is_admissible_matrix.eval_product_coeff_relation (derivation_valuation_bound_mono ℂ χ ⬝ᵥ s) * φ μ
theorem HolomorphicTransformationLaw.mul (h : HolomorphicTransformationLaw D μ₀ χ φ) (h' : HolomorphicTransformationLaw D μ₀ χ' φ') : HolomorphicTransformationLaw D μ₀ (χ + χ') fun μ => φ μ * φ' μ :=
  ⟨h.ho.elim fun f p => h'.ho.elim fun f' q => ⟨f * f', fun μ F m => ⟨(p μ F m).1.mul (q μ F m).1,
    congrArg₂ (· * ·) (p μ F m).2 (q μ F m).2⟩⟩, fun s a μ m => by
      rw [h.reindex_sigma_of_admissible s a μ m, h'.reindex_sigma_of_admissible s a μ m, show derivation_valuation_bound_mono ℂ (χ + χ') = derivation_valuation_bound_mono ℂ χ + derivation_valuation_bound_mono ℂ χ' from funext fun _ => Rat.cast_add _ _, add_dotProduct,
        is_admissible_matrix.eval_product_coeff_relation, is_admissible_matrix.eval_product_coeff_relation, is_admissible_matrix.eval_product_coeff_relation, mul_add, Complex.exp_add, mul_mul_mul_comm]⟩
def tangent_size (w i : ℕ) (χ : complex_coordinate_condition n ℚ) : Prop := ∀ k, ∃ z : ℤ, z.natAbs ≤ i * (w * w.factorial) ∧ χ k = z / (w.factorial : ℕ)
theorem tan_101 (w i : ℕ) : tangent_size w i (0 : complex_coordinate_condition n ℚ) := fun _ => ⟨0, Nat.zero_le _, by simp⟩
theorem tangent_size_one_of_height_axioms {w : ℕ} (h : ∀ k, PolynomialMethods.HeightAxioms w (χ k)) : tangent_size w 1 χ := fun k => by
  obtain ⟨a, d, p, d0, q, e⟩ := PolynomialMethods.B.exists_bounded_fraction_1.1 (h k)
  obtain ⟨c, b⟩ := Nat.dvd_factorial d0 q
  have c0 : c ≠ 0 := right_ne_zero_of_mul (b ▸ w.factorial_ne_zero)
  refine ⟨a * c, by
    rw [Int.natAbs_mul, Int.natAbs_natCast, one_mul]; exact Nat.mul_le_mul p (b ▸ Nat.le_mul_of_pos_left c d0), ?_⟩
  rw [e, b, Int.cast_mul, Int.cast_natCast, Nat.cast_mul, mul_div_mul_right _ _ (Nat.cast_ne_zero.2 c0)]
section
variable {κ κ' : Type} [Fintype κ] [Fintype κ'] (D μ₀) (u : complex_coordinate_condition n ℂ → κ → ℂ) (v : complex_coordinate_condition n ℂ → κ' → ℂ) (w : ℕ)
structure IsTerm (i j : ℕ) (χ : complex_coordinate_condition n ℚ) (φ : complex_coordinate_condition n ℂ → ℂ) : Prop where
  weierstrass_polynomial : HolomorphicTransformationLaw D μ₀ χ φ
  ht : tangent_size w i χ
  law : ∀ μ μ' (s s' : ℂ), u μ = s • u μ' → v μ = s' • v μ' → φ μ = s ^ i * s' ^ j * φ μ'
  norm_sq_mul_pow_le_sum_of_squares : ∃ C : ℝ, 0 ≤ C ∧ ∀ μ, ‖φ μ‖ ≤ C * ‖u μ‖ ^ i * ‖v μ‖ ^ j
variable {D μ₀ u v w} {i j i' j' k : ℕ} {ι : Type}
theorem IsTerm.c (c : ℂ) : IsTerm D μ₀ u v w 0 0 0 fun _ => c :=
  ⟨⟨(PairedRepresentationBounds.c c).ho, (PairedRepresentationBounds.c c).reindex_sigma_of_admissible⟩, tan_101 w 0, fun _ _ _ _ _ _ => by simp, ‖c‖, norm_nonneg c, fun _ => by simp⟩
theorem IsTerm.mul (h : IsTerm D μ₀ u v w i j χ φ) (h' : IsTerm D μ₀ u v w i' j' χ' φ') :
    IsTerm D μ₀ u v w (i + i') (j + j') (χ + χ') fun μ => φ μ * φ' μ := by
  obtain ⟨C, p, b⟩ := h.norm_sq_mul_pow_le_sum_of_squares
  obtain ⟨C', p', b'⟩ := h'.norm_sq_mul_pow_le_sum_of_squares
  refine ⟨h.weierstrass_polynomial.mul h'.weierstrass_polynomial, fun k => ?_, fun μ μ' s s' x y => by rw [h.law μ μ' s s' x y, h'.law μ μ' s s' x y]; ring, C * C',
    mul_nonneg p p', fun μ => (norm_mul_le _ _).trans ((mul_le_mul (b μ) (b' μ) (norm_nonneg _) (by positivity)).trans_eq (by ring))⟩
  obtain ⟨z, x, y⟩ := h.ht k
  obtain ⟨z', x', y'⟩ := h'.ht k
  exact ⟨z + z', (Int.natAbs_add_le _ _).trans ((add_le_add x x').trans_eq (add_mul _ _ _).symm), by
    rw [Pi.add_apply, y, y', Int.cast_add, add_div]⟩
theorem IsTerm.pow (h : IsTerm D μ₀ u v w i j χ φ) (k : ℕ) : IsTerm D μ₀ u v w (k * i) (k * j) (k • χ) fun μ => φ μ ^ k := by
  induction k with
  | zero => simpa using IsTerm.c 1
  | succ k integrable_fderiv_smul => simpa only [pow_succ, succ_nsmul, Nat.succ_mul] using integrable_fderiv_smul.mul h
theorem IsTerm.pol_100 (q : tangent_size w i χ) (t : Finset ι) {φ : ι → complex_coordinate_condition n ℂ → ℂ} (h : ∀ x ∈ t, IsTerm D μ₀ u v w i j χ (φ x)) :
    IsTerm D μ₀ u v w i j χ fun μ => ∑ x ∈ t, φ x μ :=
  Finset.sum_fn t φ ▸ Finset.sum_induction φ (IsTerm D μ₀ u v w i j χ) (fun _ _ h h' => ⟨⟨h.weierstrass_polynomial.ho.elim fun f p => h'.weierstrass_polynomial.ho.elim fun f' q =>
    ⟨f + f', fun μ F m => ⟨(p μ F m).1.add (q μ F m).1, congrArg₂ (· + ·) (p μ F m).2 (q μ F m).2⟩⟩,
      fun s a μ m => by rw [Pi.add_apply, h.weierstrass_polynomial.reindex_sigma_of_admissible s a μ m, h'.weierstrass_polynomial.reindex_sigma_of_admissible s a μ m, Pi.add_apply, mul_add]⟩, q,
      fun μ μ' s s' x y => by rw [Pi.add_apply, h.law μ μ' s s' x y, h'.law μ μ' s s' x y, Pi.add_apply, mul_add],
      h.norm_sq_mul_pow_le_sum_of_squares.elim fun C b => h'.norm_sq_mul_pow_le_sum_of_squares.elim fun C' b' => ⟨C + C', add_nonneg b.1 b'.1, fun μ =>
        (norm_add_le_of_le (b.2 μ) (b'.2 μ)).trans_eq (by ring)⟩⟩)
    ⟨⟨(PairedRepresentationBounds.c 0).ho, fun _ _ _ _ => (mul_zero _).symm⟩, q, fun _ _ _ _ _ _ => (mul_zero _).symm, 0, le_rfl, fun _ => by simp⟩ h
variable {χ : ι → complex_coordinate_condition n ℚ} {φ : ι → complex_coordinate_condition n ℂ → ℂ} (h : ∀ x, IsTerm D μ₀ u v w i j (χ x) (φ x))
include h
theorem IsTerm.compare_compatible_matrix_images (β : ι → ℕ) (t : Finset ι) :
    IsTerm D μ₀ u v w ((∑ x ∈ t, β x) * i) ((∑ x ∈ t, β x) * j) (∑ x ∈ t, β x • χ x) fun μ => ∏ x ∈ t, φ x μ ^ β x := by
  induction t using Finset.cons_induction with
  | empty => simpa using IsTerm.c 1
  | cons x t _ ih => simpa only [Finset.sum_cons, Finset.prod_cons, add_mul] using ((h x).pow _).mul ih
theorem IsTerm.homogeneous_term_weight {P : MvPolynomial ι ℂ} (hP : P.IsHomogeneous k) {β} (m : β ∈ P.support) : IsTerm D μ₀ u v w (k * i) (k * j)
    (∑ x ∈ β.support, β x • χ x) fun μ => P.coeff β * ∏ x ∈ β.support, φ x μ ^ β x := by
  simpa only [zero_add, ← hP.degree_eq_sum_deg_support m] using (IsTerm.c _).mul (IsTerm.compare_compatible_matrix_images h β β.support)
theorem IsTerm.exi_113 {P : MvPolynomial ι ℂ} (hP : P.IsHomogeneous k) (h' : IsTerm D μ₀ u v w i' j' χ' φ') :
    ∃ (s : Finset (complex_coordinate_condition n ℚ)) (ψ : complex_coordinate_condition n ℚ → complex_coordinate_condition n ℂ → ℂ), (∀ c ∈ s, IsTerm D μ₀ u v w (k * i + i') (k * j + j') c (ψ c)) ∧
      ∀ μ, ∑ c ∈ s, ψ c μ = eval (φ · μ) P * φ' μ := by
  classical
  let f := fun β : ι →₀ ℕ => ∑ x ∈ β.support, β x • χ x + χ'
  refine ⟨P.support.image f, fun c μ => ∑ β ∈ P.support.filter (f · = c), (P.coeff β * ∏ x ∈ β.support, φ x μ ^ β x) * φ' μ,
    Finset.forall_mem_image.2 fun β m => .pol_100 ((IsTerm.homogeneous_term_weight h hP m).mul h').ht _ fun β' m' => ?_, fun μ => by
      rw [Finset.sum_fiberwise_of_maps_to fun β m => Finset.mem_image_of_mem f m, eval_eq, Finset.sum_mul]⟩
  exact (congrArg (IsTerm D μ₀ u v w _ _ · _) (Finset.mem_filter.1 m').2).mp ((IsTerm.homogeneous_term_weight h hP (Finset.mem_filter.1 m').1).mul h')
end
theorem is_form_bot {k f} (h : IsForm_1 D μ₀ Γ k χ f) : IsForm_1 D.box_parametrization_bot μ₀ Γ k χ f := ⟨h.1, h.2, h.3, h.4, h.5⟩
theorem analytic_at_matrix_sum {a b : Type} [Fintype a] [Fintype b] (s : MvPolynomial (a × b) ℂ) (F : a → b → ℂ) :
    AnalyticAt ℂ (fun F : a → b → ℂ => sum_mul_map_sub_sum s (of F)) F := by
  simpa only [sum_mul_map_sub_sum, coe_aeval_eq_eval, aeval_eq_eval, of_apply] using AnalyticAt.aeval_mvPolynomial (f := fun (F : a → b → ℂ) (i : a × b) => F i.1 i.2)
    (fun i => ((ContinuousLinearMap.proj i.2).comp (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => b → ℂ) i.1)).analyticAt F) s
theorem card_self_prod_le {y z : ℝ} (h : y ^ 2 ≤ z) : y ≤ 1 + z := by nlinarith [sq_nonneg (y - 1), sq_nonneg y]
variable (a : EmbeddingWeightHypotheses) (x : LieHeightHypotheses) (weighted_projectors_mul_inverse : zilber_pink_height_bound_13) (h₀ : μ₀ ∈ homogeneous_system_of_integral_extension D) {g r : ℕ} {B : PeriodDomainRepresentation g} {𝔲 : is_admissible_matrix.Sub r} (e : TaggedMatrixPreservation D μ₀ r B 𝔲)
include a weighted_projectors_mul_inverse h₀
include x in
theorem holomorphic_law_weight_zero {θ} (h : B.D.DifferentiablePointGerm θ) : HolomorphicTransformationLaw D μ₀ 0 fun μ => θ (e.σ μ).2 := by
  obtain ⟨ψ, p, q⟩ := ((x.analytic_derivative_condition_holds_2 B.D).2.1 θ h).2.1
  refine ⟨integral_of_derivation_valuation_bounds (fun k => (exists_rational_eval_polynomial e a.G.f.coefficient_norm_1 a.l.scalar_field_condition a.l.analytic_matrix_condition_20 weighted_projectors_mul_inverse h₀ x.ch x.aut).2 (LinearMap.proj k)) fun μ m =>
    ⟨p _ ⟨_, (field_range_le_of_ratios_generate e m).2.1, rfl⟩, (q _ (field_range_le_of_ratios_generate e m).2.1).symm⟩, fun s h μ m => ?_⟩
  rw [(shift e a.G.f.coefficient_norm_1 a.l.scalar_field_condition a.l.analytic_matrix_condition_20 weighted_projectors_mul_inverse h₀ m ((G D ℂ 2).neg_mem h)).1, zero_character_eq_one, one_mul]
end ArithmeticAlgebra.DirectSumDecomposition
