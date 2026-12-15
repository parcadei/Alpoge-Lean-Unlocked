import P.PadicComplexValuation_M31693
import P.DivisorBoundMono_M58716

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace PolynomialMethods.adjoint_mem_and_neg_eigenvalue.AnalyticPolynomialMaps_1
open MvPolynomial Complex Matrix
open scoped Real
variable {a m m' n q R R' : ℕ} {S : Set (V a)}

section
variable {f : V a → V m} {g g' : V a → ℂ}
theorem padic_complex_valuation_mono {F : V a → V m'} (ρ : Fin m → Fin m') (e : ∀ x i, F x (ρ i) = f x i) (hR : R ≤ R') (h : PadicComplexValuation R S f g) : PadicComplexValuation R' S F g := by
  obtain ⟨P, h1, h2⟩ := h
  exact ⟨rename ρ P, ((totalDegree_rename_le ρ P).trans h1).trans hR, fun x hx => by
    rw [h2 x hx, eval_rename, show F x ∘ ρ = f x from funext (e x)]⟩
theorem valuation_congr (h : PadicComplexValuation R S f g) (e : ∀ x ∈ S, g' x = g x) : PadicComplexValuation R S f g' :=
  h.imp fun _ h => ⟨h.1, fun x hx => (e x hx).trans (h.2 x hx)⟩
theorem algebra_map_mem_valuation_subring (c : ℂ) : PadicComplexValuation R S f fun _ => c := ⟨C c, by simp, fun _ _ => (eval_C c).symm⟩
theorem valuation_bound_mul_coordinate (i : Fin m) (c : ℂ) (h : PadicComplexValuation R S f g) : PadicComplexValuation (R + 1) S f fun x => c * f x i * g x := by
  obtain ⟨P, h1, h2⟩ := h
  refine ⟨C c * X i * P, (totalDegree_mul _ _).trans ?_, fun x hx => by simp [h2 x hx]⟩
  have := totalDegree_mul (C c : MvPolynomial (Fin m) ℂ) (X i)
  rw [totalDegree_C, totalDegree_X] at this
  omega

theorem geometrically_prime_of_partial_derivatives (h : ∀ i, AnalyticOnNhd ℂ (f · i) S ∧ ∀ j, PadicComplexValuation R S f fun x => fderiv ℂ (f · i) x (Pi.single j 1)) : GeometricallyPrimeLinearPresentation R S f := by
  have ana_103 : AnalyticOnNhd ℂ f S := fun x hx => AnalyticAt.pi fun i => (h i).1 x hx
  exact ⟨ana_103, fun i j => valuation_congr ((h i).2 j) fun x hx => by rw [fderiv_apply (ana_103 x hx).differentiableAt]; rfl⟩
end

theorem analytic_at_matrix_transform (i : Fin a) (z : V a) : AnalyticAt ℂ (fun z : V a => z i) z := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) i).analyticAt z
theorem analytic_at_exp_mul_coord (c : ℂ) (i : Fin a) (z : V a) : AnalyticAt ℂ (fun z : V a => exp (c * z i)) z :=
  (analyticAt_const.mul (analytic_at_matrix_transform i z)).cexp'
theorem fderiv_exp_coordinate (c : ℂ) (i : Fin a) (z v : V a) : fderiv ℂ (fun z : V a => exp (c * z i)) z v = c * v i * exp (c * z i) * 1 := by
  rw [((hasFDerivAt_apply i z).const_mul c).cexp.fderiv]
  simp [mul_comm]
theorem analytic_at_product_coeff (z : V a) : AnalyticAt ℂ eval_product_coeff_relation z := AnalyticAt.pi fun i => analytic_at_exp_mul_coord _ i z
theorem fderiv_exponential_single (z : V a) (j : Fin a) : fderiv ℂ eval_product_coeff_relation z (Pi.single j 1) = (2 * π * I * eval_product_coeff_relation z j) • Pi.single j 1 := funext fun i => by
  refine (DFunLike.congr_fun (fderiv_apply (analytic_at_product_coeff z).differentiableAt i) _).symm.trans ((fderiv_exp_coordinate _ i z _).trans ?_)
  rcases eq_or_ne i j with rfl | h
  · simp [eval_product_coeff_relation]
  · simp [h]
theorem inv_exp_coordinate (z : V a) (j : Fin a) : (eval_product_coeff_relation z j)⁻¹ = exp (-(2 * π * I) * z j) := by rw [neg_mul, exp_neg, eval_product_coeff_relation]
theorem norm_eval_product_coeff (w : ℂ) : ‖exp (2 * π * I * w)‖ = Real.exp (-(2 * π) * w.im) := by rw [norm_exp]; simp
theorem rational_phase_mem_field {z : V a} (h : z ∈ WeightedColumnData (3 / 4) a) : eval_product_coeff_relation z ∈ BoundedMatrixComparison 1000 a := fun j => ⟨exp_ne_zero _, by
  rw [eval_product_coeff_relation, norm_eval_product_coeff]
  have abv_100 : Real.exp 6 = Real.exp 1 ^ 6 := by rw [← Real.exp_nat_mul]; norm_num
  have : Real.exp 1 ^ 6 ≤ 3 ^ 6 := pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) 6
  refine (Real.exp_le_exp.2 (show _ ≤ (6 : ℝ) by nlinarith [h j, Real.pi_le_four, Real.pi_pos])).trans_lt ?_
  linarith⟩
theorem weighted_column_of_polarized {z : V a} (h : z ∈ PolarizedPeriodData a) : z ∈ WeightedColumnData (3 / 4) a := fun j => by linarith [(h j).2]

def assemble_coefficient_data (f : V a → V m) (z : V a) : V (m + a + (a + a)) :=
  Fin.append (Fin.append (f (eval_product_coeff_relation z)) (eval_product_coeff_relation z)) (Fin.append (fun j => (eval_product_coeff_relation z j)⁻¹) z)

section
variable {f : V a → V m}
theorem assemble_coefficients_property {P : (V a → ℂ) → Prop} (h1 : ∀ i, P fun z => f (eval_product_coeff_relation z) i) (h2 : ∀ j, P (eval_product_coeff_relation · j)) (h3 : ∀ j, P fun z => (eval_product_coeff_relation z j)⁻¹)
    (h4 : ∀ j, P (· j)) (i : Fin (m + a + (a + a))) : P (assemble_coefficient_data f · i) := by
  refine Fin.addCases (fun i => Fin.addCases (fun i => ?_) (fun i => ?_) i) (fun i => Fin.addCases (fun i => ?_) (fun i => ?_) i) i <;>
    simp only [assemble_coefficient_data, Fin.append_left, Fin.append_right]
  exacts [h1 i, h2 i, h3 i, h4 i]
theorem coefficient_data_cast_add (z : V a) (i : Fin m) : assemble_coefficient_data f z ((i.castAdd a).castAdd _) = f (eval_product_coeff_relation z) i := by simp only [assemble_coefficient_data, Fin.append_left]
theorem assemble_middle_coordinate (z : V a) (j : Fin a) : assemble_coefficient_data f z ((j.natAdd m).castAdd _) = eval_product_coeff_relation z j := by simp only [assemble_coefficient_data, Fin.append_left, Fin.append_right]
theorem assemble_coefficients_inv (z : V a) (j : Fin a) : assemble_coefficient_data f z ((j.castAdd a).natAdd _) = (eval_product_coeff_relation z j)⁻¹ := by simp only [assemble_coefficient_data, Fin.append_left, Fin.append_right]
theorem assembled_coordinate_eq_input (z : V a) (j : Fin a) : assemble_coefficient_data f z ((j.natAdd a).natAdd _) = z j := by simp only [assemble_coefficient_data, Fin.append_right]

theorem derivative_assembled_coordinate (h : GeometricallyPrimeLinearPresentation R (BoundedMatrixComparison 1000 a) f) : ∀ i, AnalyticOnNhd ℂ (assemble_coefficient_data f · i) (WeightedColumnData (3 / 4) a) ∧
    ∀ j, PadicComplexValuation (R + 1) (WeightedColumnData (3 / 4) a) (assemble_coefficient_data f) fun x => fderiv ℂ (assemble_coefficient_data f · i) x (Pi.single j 1) := by
  refine (assemble_coefficients_property (P := fun g => AnalyticOnNhd ℂ g (WeightedColumnData (3 / 4) a) ∧
    ∀ j, PadicComplexValuation (R + 1) (WeightedColumnData (3 / 4) a) (assemble_coefficient_data f) fun x => fderiv ℂ g x (Pi.single j 1)) (fun i => ⟨fun z hz => ?_, fun j => ?_⟩)
      (fun i => ⟨fun z _ => analytic_at_exp_mul_coord _ i z, fun j => ?_⟩) (fun i => ?_) fun i => ⟨fun z _ => analytic_at_matrix_transform i z, fun j => ?_⟩)
  · exact (analytic_at_matrix_transform i _).comp ((h.1 _ (rational_phase_mem_field hz)).comp (analytic_at_product_coeff z))
  · obtain ⟨P, h1, h2⟩ := h.2 i j
    refine valuation_congr (valuation_bound_mul_coordinate ((j.natAdd m).castAdd _) (2 * π * I) (padic_complex_valuation_mono (f := fun z => f (eval_product_coeff_relation z)) _ coefficient_data_cast_add le_rfl
      ⟨P, h1, fun z hz => h2 _ (rational_phase_mem_field hz)⟩)) fun z hz => ?_
    have d := (h.1 _ (rational_phase_mem_field hz)).differentiableAt
    have e := (analytic_at_product_coeff z).differentiableAt
    rw [fderiv_apply (d.fun_comp' z e), fderiv_fun_comp z d e, assemble_middle_coordinate]
    simp [fderiv_exponential_single]
  · exact valuation_congr (valuation_bound_mul_coordinate ((i.natAdd m).castAdd _) _ (algebra_map_mem_valuation_subring 1)) fun z _ => by rw [assemble_middle_coordinate]; exact fderiv_exp_coordinate _ i z _
  · simp only [inv_exp_coordinate]
    exact ⟨fun z _ => analytic_at_exp_mul_coord _ i z, fun j => valuation_congr (valuation_bound_mul_coordinate ((i.castAdd a).natAdd _) _ (algebra_map_mem_valuation_subring 1)) fun z _ => by
      rw [assemble_coefficients_inv, inv_exp_coordinate]; exact fderiv_exp_coordinate _ i z _⟩
  · exact valuation_congr (algebra_map_mem_valuation_subring ((Pi.single j 1 : V a) i)) fun z _ => by rw [(hasFDerivAt_apply i z).fderiv]; rfl

theorem fderiv_assembled_coordinate (h : GeometricallyPrimeLinearPresentation R (BoundedMatrixComparison 1000 a) f) (i : Fin m) : AnalyticOnNhd ℂ (fun z => f (eval_product_coeff_relation z) i) (WeightedColumnData (3 / 4) a) ∧
    ∀ j, PadicComplexValuation (R + 1) (WeightedColumnData (3 / 4) a) (assemble_coefficient_data f) fun x => fderiv ℂ (fun z => f (eval_product_coeff_relation z) i) x (Pi.single j 1) := by
  simpa only [coefficient_data_cast_add] using derivative_assembled_coordinate h ((i.castAdd a).castAdd _)

theorem inverse_exponential_presentation (j : Fin a) : PadicComplexValuation (R + 1) S (assemble_coefficient_data f) (· j) ∧ PadicComplexValuation (R + 1) S (assemble_coefficient_data f) (eval_product_coeff_relation · j) ∧ PadicComplexValuation (R + 1) S (assemble_coefficient_data f) fun z => (eval_product_coeff_relation z j)⁻¹ :=
  ⟨valuation_congr (valuation_bound_mul_coordinate ((j.natAdd a).natAdd _) 1 (algebra_map_mem_valuation_subring 1)) fun z _ => by rw [assembled_coordinate_eq_input, one_mul, mul_one],
    valuation_congr (valuation_bound_mul_coordinate ((j.natAdd m).castAdd _) 1 (algebra_map_mem_valuation_subring 1)) fun z _ => by rw [assemble_middle_coordinate, one_mul, mul_one],
    valuation_congr (valuation_bound_mul_coordinate ((j.castAdd a).natAdd _) 1 (algebra_map_mem_valuation_subring 1)) fun z _ => by rw [assemble_coefficients_inv, one_mul, mul_one]⟩

theorem even_theta_of_assembled_coefficients {G : V a → analytic_polynomial_indices n q} (h : DerivationEmbeddingInvariance R (fun z => Fin.append (f (eval_product_coeff_relation z)) (eval_product_coeff_relation z)) G) : DerivationEmbeddingInvariance (R + 1) (assemble_coefficient_data f) G := fun j =>
  (h j).imp fun _ h => ⟨fun i k => padic_complex_valuation_mono (Fin.castAdd _) (fun z i => by simp only [assemble_coefficient_data, Fin.append_left]) R.le_succ (h.1 i k), h.2⟩

theorem analytic_on_of_valuation_relation {g : V a → ℂ} (hS : IsOpen S) (hf : AnalyticOnNhd ℂ f S) (h : PadicComplexValuation R S f g) : AnalyticOnNhd ℂ g S := by
  obtain ⟨P, -, h2⟩ := h
  exact (AnalyticOnNhd.aeval_mvPolynomial (f := f) (fun i z hz => (analytic_at_matrix_transform i _).comp (hf z hz)) P).congr hS fun z hz => (h2 z hz).symm
end

theorem is_open_weighted_columns (η : ℝ) : IsOpen (WeightedColumnData η a) := by
  rw [WeightedColumnData, Set.setOf_forall]
  exact isOpen_iInter_of_finite fun j => isOpen_lt continuous_const (continuous_im.comp (continuous_apply j))

theorem analytic_matrix_bounds_mono_2 {G : V a → analytic_polynomial_indices n q} {G' : V a → analytic_polynomial_indices q n} {T : Fin a → InvolutionPreservingRepresentation n} (h : dist_le_of_observable_family_close R G G' T) (hR : R ≤ R') : dist_le_of_observable_family_close R' G G' T := by
  have r : (R : ℝ) ≤ R' := Nat.cast_le.2 hR
  refine ⟨⟨h.dim.1.trans hR, h.dim.2.1.trans hR, h.dim.2.2.trans hR⟩, h.ana_103,
    fun j => ⟨(h.exists_universal_support_polynomial j).1, (h.exists_universal_support_polynomial j).2.1, fun i k => ((h.exists_universal_support_polynomial j).2.2 i k).trans r⟩, h.eve_101, fun z hz hr i k => ?_⟩
  have s : 0 ≤ ∑ j, ((z j).im + 1) := Finset.sum_nonneg fun j _ => by linarith [hz j]
  have : R * Real.exp (R * ∑ j, ((z j).im + 1)) ≤ R' * Real.exp (R' * ∑ j, ((z j).im + 1)) := by gcongr
  exact ⟨(h.transfer_invariant_valuation_predicate z hz hr i k).1.trans this, (h.transfer_invariant_valuation_predicate z hz hr i k).2.trans this⟩

theorem exists_period_isogeny_data_1 {P : MvPolynomial (Fin a) ℂ} (h : ∀ z ∈ PolarizedPeriodData a, eval (eval_product_coeff_relation z) P = 0) : P = 0 := by
  refine MvPolynomial.funext_set (fun _ => (fun y : ℝ => exp (2 * π * I * (y * I))) '' Set.Ioi 0) (fun p => ?_) fun x hx => ?_
  · refine (Set.Ioi_infinite 0).image fun u _ v _ huv => ?_
    have := congrArg norm huv
    simp only [norm_eval_product_coeff, Real.exp_eq_exp] at this
    simpa using this
  · choose u hu hu' using fun p => hx p (Set.mem_univ p)
    rw [map_zero, ← h (fun j => u j * I) fun j => ⟨by simp, by simpa using lt_trans (by norm_num) (hu j)⟩]
    congr 2
    exact funext fun p => (hu' p).symm

theorem total_degree_le_of_polynomial_condition {s : ℕ} {ζ : V s} {κ : Type} {Q : MvPolynomial κ ℂ} (h : complex_polynomial_condition_2 ζ R Q) : Q.totalDegree ≤ R := by
  obtain ⟨P, h, rfl⟩ := h
  rw [aeval_def, eval₂_eq]
  refine totalDegree_finsetSum_le fun d hd => (totalDegree_mul _ _).trans ?_
  rw [show algebraMap ℤ (MvPolynomial κ ℂ) (P.coeff d) = C (P.coeff d : ℂ) by simp, totalDegree_C, zero_add]
  refine (totalDegree_finset_prod _ _).trans (le_trans (Finset.sum_le_sum fun i _ => (totalDegree_pow _ _).trans ?_)
    ((le_totalDegree hd).trans h.1))
  rcases i with i | i <;> simp

theorem det_ne_zero_and_inverse_entry_bound {c : InvolutionPreservingRepresentation n} (h : ∀ i k, ‖(c - 1 : InvolutionPreservingRepresentation n) i k‖ ≤ 1 / (2 * n)) :
    c.det ≠ 0 ∧ ∀ i k, ‖c i k‖ ≤ 2 ∧ ‖c⁻¹ i k‖ ≤ 2 := by
  have k : ∀ v, ‖v‖ ≤ 2 * ‖c *ᵥ v‖ := fun v => by
    have : ‖(c - 1) *ᵥ v‖ ≤ ‖v‖ / 2 := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => by
      have : (0 : ℝ) < n := Nat.cast_pos.2 i.pos
      refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun k _ =>
        norm_mul_le_of_le (h i k) (norm_le_pi_norm v k)).trans_eq ?_)
      simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
    rw [sub_mulVec, one_mulVec] at this
    linarith [norm_sub_norm_le v (c *ᵥ v), norm_sub_rev v (c *ᵥ v)]
  have d : c.det ≠ 0 := fun d => by
    obtain ⟨v, v0, wed_100⟩ := exists_mulVec_eq_zero_iff.2 d
    exact v0 (norm_le_zero_iff.1 (by simpa [wed_100] using k v))
  refine ⟨d, fun i l => ⟨?_, ?_⟩⟩
  · have n1 : (1 : ℝ) ≤ n := Nat.one_le_cast.2 i.pos
    have : ‖(1 : InvolutionPreservingRepresentation n) i l‖ ≤ 1 := by rw [one_apply]; split_ifs <;> simp
    have e : (1 : ℝ) / (2 * n) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
    linarith [h i l, norm_sub_norm_le (c i l) ((1 : InvolutionPreservingRepresentation n) i l), show ‖(c - 1 : InvolutionPreservingRepresentation n) i l‖ = ‖c i l - (1 : InvolutionPreservingRepresentation n) i l‖ from rfl]
  · have := k (c⁻¹ *ᵥ Pi.single l 1)
    rw [mulVec_mulVec, mul_nonsing_inv _ d.isUnit, one_mulVec, Pi.norm_single, norm_one, mul_one, mulVec_single_one] at this
    exact (norm_le_pi_norm (c⁻¹.col l) i).trans this

theorem adjoin_generator_comparison {G : analytic_polynomial_indices n q} {B : analytic_polynomial_indices q n} {κ : InvolutionPreservingRepresentation n} (hκ : κ.det ≠ 0) (h : (G * B).det ≠ 0) : (Bᵀ * (Gᵀ * κ * G) * B).det ≠ 0 ∧
    G * B * ((Bᵀ * (Gᵀ * κ * G) * B).det⁻¹ • (Bᵀ * (Gᵀ * κ * G) * B).adjugate * (Bᵀ * (Gᵀ * κ * G))) = G := by
  have e : Bᵀ * (Gᵀ * κ * G) = (G * B)ᵀ * κ * G := by simp only [transpose_mul, Matrix.mul_assoc]
  have d : ((G * B)ᵀ * κ).det ≠ 0 := by rw [det_mul, det_transpose]; exact mul_ne_zero h hκ
  rw [e, Matrix.mul_assoc _ G B]
  generalize G * B = c at *
  generalize cᵀ * κ = u at *
  refine ⟨det_mul u c ▸ mul_ne_zero d h, ?_⟩
  rw [← Ring.inverse_eq_inv', ← Matrix.inv_def, Matrix.mul_inv_rev, Matrix.mul_assoc, mul_nonsing_inv_cancel_left _ _ h.isUnit,
    nonsing_inv_mul_cancel_left _ _ d.isUnit]

theorem le_one_sub_inv_mul {x : ℕ} (h : x ^ 4 ≤ 2 ^ x) : x ^ 4 ≤ A 1 x := by
  have := ack_mono_left x (show 3 ≤ 6 by norm_num)
  simp only [ack_three, pow_add] at this
  have p := Nat.two_pow_pos x
  exact h.trans (le_trans (by omega) this)

end PolynomialMethods.adjoint_mem_and_neg_eigenvalue.AnalyticPolynomialMaps_1

namespace PolynomialMethods.adjoint_mem_and_neg_eigenvalue.AnalyticPolynomialMaps_1
open Complex Matrix Finset
open PolynomialMatrix_4 (satisfies_lie_constraints lie_word_bound_condition admissible_polynomial_index coordinate_polynomial_transform polynomial_index_type_3)
open PolynomialMatrix_4.AnalyticDegreeBounds hiding eval_product_coeff_relation exists_period_isogeny_data_1
open LinearApproximation (Mie_100 W lie_word_list_condition ProjectiveKobayashiChain)
open scoped Real ContDiff
variable {J : Type} [Fintype J] [DecidableEq J] {a m n q b B c : ℕ} {L : List (Mie_100 J)} {z : (J → ℝ) → V a}

structure AnalyticParametrization (L : List (Mie_100 J)) (z : (J → ℝ) → V a) (d : ℕ) : Prop where
  exists_injective_aeval_in_adjoin : lie_word_list_condition d L
  ana_103 : ContDiff ℝ ω z
  weierstrass_invariants_and_torsion_mem : Set.range z = PolarizedPeriodData a
  w : ∀ j, satisfies_lie_constraints L d (z · j) ∧ (satisfies_lie_constraints L d fun t => eval_product_coeff_relation (z t) j) ∧ (satisfies_lie_constraints L d fun t => (eval_product_coeff_relation (z t) j)⁻¹) ∧
    (fun t => Real.exp (-π * (z t j).im)) ∈ W L ^ d

theorem AnalyticParametrization.uniform_arithmetic_bounds (h : AnalyticParametrization L z b) (t : J → ℝ) : z t ∈ PolarizedPeriodData a := h.weierstrass_invariants_and_torsion_mem ▸ Set.mem_range_self t
theorem AnalyticParametrization.up (h : AnalyticParametrization L z b) {L' : List (Mie_100 J)} {d : ℕ} (hL : ∀ u ∈ L, u ∈ L') (hd : b ≤ d) (hn : lie_word_list_condition d L') : AnalyticParametrization L' z d :=
  ⟨hn, h.ana_103, h.weierstrass_invariants_and_torsion_mem, fun j => ⟨divisor_bound_mono (satisfies_lie_constraints_mono hL (h.w j).1) hd, divisor_bound_mono (satisfies_lie_constraints_mono hL (h.w j).2.1) hd, divisor_bound_mono (satisfies_lie_constraints_mono hL (h.w j).2.2.1) hd,
    LinearApproximation.A.up hd (LinearApproximation.A.fg_adjoin_and_is_transcendence_basis hL (h.w j).2.2.2)⟩⟩

omit [DecidableEq J] in
theorem fderiv_comp_eq_sum_coordinates (h : ContDiff ℝ ω z) {g : V a → ℂ} {t : J → ℝ} (hg : DifferentiableAt ℂ g (z t)) (ξ : J → ℝ) :
    fderiv ℝ (fun t => g (z t)) t ξ = ∑ k, fderiv ℝ (z · k) t ξ * fderiv ℂ g (z t) (Pi.single k 1) := by
  have d := h.differentiable (by simp) t
  rw [(fderiv_complex_comp_real hg d ξ).2, pi_eq_sum_univ' (fderiv ℝ z t ξ), map_sum]
  simp only [map_smul, smul_eq_mul, fderiv_apply d]
  rfl

theorem spe_100 {w : V a} (h : w ∈ PolarizedPeriodData a) (k : Fin a) : Real.exp (-π * (w k).im) ≤ 3 :=
  (Real.exp_le_exp.2 (show _ ≤ (1 : ℝ) by nlinarith [(h k).2, Real.pi_le_four, Real.pi_pos])).trans (by linarith [Real.exp_one_lt_d9])

omit [DecidableEq J] in
theorem imaginary_derivative_bound (h : ContDiff ℝ ω z) {t : J → ℝ} (hz : z t ∈ PolarizedPeriodData a) (k : Fin a) (ξ : J → ℝ) :
    ‖fderiv ℝ (z · k) t ξ‖ * Real.exp (-π * (z t k).im) ≤
      3 * (|fderiv ℝ (fun t => (z t k).re) t ξ| + |fderiv ℝ (fun t => Real.exp (-π * (z t k).im)) t ξ|) := by
  have d : DifferentiableAt ℝ (z · k) t := differentiableAt_pi.1 (h.differentiable (by simp) t) k
  have d1 : DifferentiableAt ℝ (fun t => (z t k).re) t := reCLM.differentiableAt.comp t d
  have d2 : DifferentiableAt ℝ (fun t => (z t k).im) t := imCLM.differentiableAt.comp t d
  have e1 := norm_fderiv_complex_le (ξ := ξ) d1 d2
  simp only [re_add_im] at e1
  have E := spe_100 hz k
  have inverse_matrix_relations := Real.exp_pos (-π * (z t k).im)
  rw [fderiv_scalar_comp_apply d2 (h := fun s => Real.exp (-π * s)) ((hasDerivAt_id' _).const_mul (-π)).exp ξ, abs_mul, abs_mul, abs_of_pos inverse_matrix_relations,
    mul_one, abs_neg, abs_of_pos Real.pi_pos]
  have tendsto_inv_pow_at_top_zero := mul_nonneg inverse_matrix_relations.le (abs_nonneg (fderiv ℝ (fun t => (z t k).im) t ξ))
  nlinarith [mul_le_mul_of_nonneg_right e1 inverse_matrix_relations.le, mul_nonneg (abs_nonneg (fderiv ℝ (fun t => (z t k).re) t ξ)) (sub_nonneg.2 E),
    mul_nonneg tendsto_inv_pow_at_top_zero (sub_nonneg.2 Real.two_le_pi)]

theorem lie_constraints_comp (h_loc_1412 : PolynomialMatrix_4.mv_polynomial_condition_4) {S : Set (V a)} {F : V a → V m} {g : V a → ℂ} {R : ℕ} (h : ∀ t, z t ∈ S) (hR : R ≤ b)
    (hF : ∀ i, satisfies_lie_constraints L b fun t => F (z t) i) (hg : PadicComplexValuation R S F g) : satisfies_lie_constraints L (b * b) fun t => g (z t) := by
  obtain ⟨P, h1, h2⟩ := hg
  simp only [h2 _ (h _)]
  exact (h_loc_1412 _ L b b 0 0).2.2.2.1 _ _ P hF (h1.trans hR)

theorem rational_function_derivation_identity (adj : PolynomialMatrix_4.residue_ring_matrix_condition) (h_loc_1412 : PolynomialMatrix_4.mv_polynomial_condition_4) (h : AnalyticParametrization L z b) (hK : lie_word_bound_condition L c B) (hb : 16 ≤ b) (hB : b * b ≤ B) {R s : ℕ} {ζ : V s}
    {f : V a → V m} (hR : R + 1 ≤ b) (hm : m ≤ R) (hN : GeometricallyPrimeLinearPresentation R (BoundedMatrixComparison 1000 a) f) (hA : ∀ i, characters_agree_on_domain ζ R (BoundedMatrixComparison 1000 a) (f · i)) :
    ∃ L', (∀ u ∈ L, u ∈ L') ∧ (∀ i, satisfies_lie_constraints L' b fun t => assemble_coefficient_data f (z t) i) ∧ lie_word_list_condition (3 * (b * b)) L' ∧ lie_word_bound_condition L' (c + 1) B := by
  obtain ⟨L', a1, a2, a3, le_one_sub_inv_mul⟩ := (h_loc_1412 _ L (3 * (b * b)) 0 0 0).2.2.2.2 (Fin m) fun i t => f (eval_product_coeff_relation (z t)) i
  have tb := fun t => weighted_column_of_polarized (h.uniform_arithmetic_bounds t)
  have ana_103 : ∀ i, ContDiff ℝ ω fun t => f (eval_product_coeff_relation (z t)) i := fun i => cont_diff_comp_analytic (fun t => (fderiv_assembled_coordinate hN i).1 _ (tb t)) h.ana_103
  have evr_100 : 16 * b ≤ b * b := Nat.mul_le_mul_right b hb
  have Q := fun i => show ∃ Q : ℕ → polynomial_index_type_3 J, (∀ k, satisfies_lie_constraints L B (Q k) ∧ ContDiff ℝ ω (Q k)) ∧
      (∀ t, ∑ k ∈ range (B + 1), Q k t * f (eval_product_coeff_relation (z t)) i ^ k = 0) ∧
      ∃ t, ∑ k ∈ range B, (k + 1) * Q (k + 1) t * f (eval_product_coeff_relation (z t)) i ^ k ≠ 0 by
    obtain ⟨P, p1, p0, p2⟩ := hA i
    obtain ⟨r, r1, r2, ⟨k, add_le_mul_add_div⟩, mul_pow_add_sq_le⟩ := exists_nonzero_coeff_expansion p0 ((total_degree_le_of_polynomial_condition p1).trans (show R ≤ b by omega)) (show b ≤ B by omega)
    refine coefficient_property_of_finite_expansion (P := fun g => satisfies_lie_constraints L B g ∧ ContDiff ℝ ω g) (fun c _ h => ⟨closed_under_const_mul c h.1, contDiff_const.mul h.2⟩) _ (show b ≤ B by omega)
      (q := fun k t => MvPolynomial.eval (eval_product_coeff_relation (z t)) (r k))
      (fun k => ⟨divisor_bound_mono ((h_loc_1412 _ L b b 0 0).2.2.2.1 _ _ (r k) (fun j => (h.w j).2.1) (r1 k)) hB,
        cont_diff_comp_analytic (f := fun w => MvPolynomial.eval (eval_product_coeff_relation w) (r k)) (fun t => analytic_on_of_valuation_relation isOpen_univ (fun w _ => analytic_at_product_coeff w) ⟨r k, r1 k, fun _ _ => rfl⟩ _ trivial) h.ana_103⟩)
      (fun k l t => by rw [r2 k l, map_zero]) (fun t => ?_) ⟨k, not_forall.1 fun e => add_le_mul_add_div (exists_period_isogeny_data_1 ?_)⟩
    · rw [mul_pow_add_sq_le]
      exact p2 _ (rational_phase_mem_field (tb t))
    · rw [← h.weierstrass_invariants_and_torsion_mem]
      rintro _ ⟨t, rfl⟩
      exact e t
  choose Q bracket_quadratic_form_le definable_formula_exists_arrays eva_104 using Q
  have DualLieFrames : ∀ i, satisfies_lie_constraints L' b fun t => assemble_coefficient_data f (z t) i := assemble_coefficients_property (P := fun g => satisfies_lie_constraints L' b fun t => g (z t)) (fun i => divisor_bound_mono (a3 i) (by omega))
    (fun j => satisfies_lie_constraints_mono a2 (h.w j).2.1) (fun j => satisfies_lie_constraints_mono a2 (h.w j).2.2.1) fun j => satisfies_lie_constraints_mono a2 (h.w j).1
  refine ⟨L', a2, DualLieFrames, le_one_sub_inv_mul (lie_word_list_mono h.exists_injective_aeval_in_adjoin (by omega)) fun i => ⟨fun _ => (ana_103 i).of_le le_top, fun j => ?_⟩,
    adj _ L L' c B _ _ Q (by omega) hK (fun u hu => (h.exists_injective_aeval_in_adjoin u hu).1) (by rw [Fintype.card_fin]; omega)
      (fun i _ => (ana_103 i).of_le le_top) (fun i k => (bracket_quadratic_form_le i k).1) definable_formula_exists_arrays (fun i => dense_aeval_ne_zero (ContDiff.sum fun k _ =>
        (contDiff_const.mul (bracket_quadratic_form_le i _).2).mul ((ana_103 i).pow k)) (eva_104 i)) a1⟩
  rw [show coordinate_polynomial_transform j (fun t => f (eval_product_coeff_relation (z t)) i) = _ from funext fun t => fderiv_comp_eq_sum_coordinates h.ana_103 ((fderiv_assembled_coordinate hN i).1 _ (tb t)).differentiableAt _]
  exact satisfies_lie_constraints_sum _ fun k => divisor_bound_mono (degree_bound_mul (satisfies_lie_constraints_mono a2 ((valuation_bound_coordinate_transform h_loc_1412 (h.w k).1 h.exists_injective_aeval_in_adjoin).2 j))
    (lie_constraints_comp h_loc_1412 tb hR DualLieFrames ((fderiv_assembled_coordinate hN i).2 k))) (by omega)

theorem rat_func_derivation_identity (adj : PolynomialMatrix_4.residue_ring_matrix_condition) (lin : PolynomialMatrix_4.intermediate_field_elimination_condition_1) (h_loc_1412 : PolynomialMatrix_4.mv_polynomial_condition_4) {L₀ : List (Mie_100 J)} (h : AnalyticParametrization L₀ z b) (hb : 16 ≤ b)
    (hB : 16 * (b * (b * b)) ≤ B) (ha : a ≤ b) (hn : n ≤ b) {F : V a → V m} {G : V a → analytic_polynomial_indices n q} {β : V a → analytic_polynomial_indices q n} {κ : InvolutionPreservingRepresentation n} {R : ℕ}
    (hR : R ≤ b) (IsQuasiperiodicLift : AnalyticOnNhd ℂ F (WeightedColumnData (3 / 4) a)) (EquivariantPeriodMap : ∀ i k, AnalyticOnNhd ℂ (G · i k) (WeightedColumnData (3 / 4) a)) (hS : DerivationEmbeddingInvariance R F G)
    (hκ : κ.det ≠ 0) (hΓ : ∀ i k, PadicComplexValuation R (WeightedColumnData (3 / 4) a) F fun z => ((G z)ᵀ * κ * G z : InvolutionPreservingRepresentation q) i k)
    (hβ : ∀ i k, PadicComplexValuation b (WeightedColumnData (3 / 4) a) F (β · i k)) (norm_sq_mul_pow_le_sum_of_squares : ∀ z ∈ PolarizedPeriodData a, ∀ i k, ‖(G z * β z - 1 : InvolutionPreservingRepresentation n) i k‖ ≤ 1 / (2 * n) ∧
      ∀ j, ‖fderiv ℂ (fun w => (G w * β w : InvolutionPreservingRepresentation n) i k) z (Pi.single j 1)‖ ≤ b * Real.exp (-π * (z j).im))
    (l1 : ∀ u ∈ L₀, u ∈ L) (exists_square_decomposition_of_quartic : ∀ i, satisfies_lie_constraints L b fun t => F (z t) i) (exi_119 : lie_word_list_condition (3 * (b * b)) L) (exists_affine_fourth_power_repr : lie_word_bound_condition L (c + 1) B) :
    ∃ L', (∀ u ∈ L, u ∈ L') ∧ (∀ i k, satisfies_lie_constraints L' B fun t => G (z t) i k) ∧ lie_word_list_condition B L' ∧ lie_word_bound_condition L' (c + 6) B := by
  have tb := fun t => weighted_column_of_polarized (h.uniform_arithmetic_bounds t)
  have evr_100 : 16 * b ≤ b * b := Nat.mul_le_mul_right b hb
  have blm_100 : 16 * (b * b) ≤ b * (b * b) := Nat.mul_le_mul_right _ hb
  have def_100 : Fintype.card (Fin n) * (b * b + b * b + b * b) ≤ 3 * (b * (b * b)) := by
    rw [Fintype.card_fin]; exact (Nat.mul_le_mul_right _ hn).trans_eq (by ring)
  have n1 := fun t => det_ne_zero_and_inverse_entry_bound fun i k => (norm_sq_mul_pow_le_sum_of_squares _ (h.uniform_arithmetic_bounds t) i k).1
  have bilinear_operation_bound := fun t => adjoin_generator_comparison hκ (n1 t).1
  have h_loc_18166 : ∀ i k, satisfies_lie_constraints L (b * b) fun t => β (z t) i k := fun i k => lie_constraints_comp h_loc_1412 tb le_rfl exists_square_decomposition_of_quartic (hβ i k)
  have tez_100 := lie_constraints_mul (P := fun t => (β (z t))ᵀ) (fun i k => h_loc_18166 k i) fun i k => lie_constraints_comp h_loc_1412 tb hR exists_square_decomposition_of_quartic (hΓ i k)
  have twm_100 := lie_constraints_mul tez_100 h_loc_18166
  obtain ⟨L₂, s1, s2, mul_vec_eq_zero_of_det_ne_zero, determinant_product_equations_of_pos⟩ := exists_extension_with_inverse_constraints adj h_loc_1412 (by omega) (by omega) (divisor_bound_mono (lie_constraints_det twm_100) def_100) (fun t => (bilinear_operation_bound t).1)
    (lie_word_list_mono exi_119 (by omega)) exists_affine_fourth_power_repr
  obtain ⟨X, h_loc_21284, PolynomialIndependence_7⟩ : ∃ X : (J → ℝ) → analytic_polynomial_indices n q, (∀ i k, satisfies_lie_constraints L₂ (5 * (b * (b * b))) fun t => X t i k) ∧
      ∀ t, G (z t) * β (z t) * X t = G (z t) :=
    ⟨_, fun i k => divisor_bound_mono (lie_constraints_mul (fun i k => degree_bound_mul s2 (satisfies_lie_constraints_mono s1 (divisor_bound_mono (lie_constraints_adjugate twm_100 i k) def_100))) (fun i k => satisfies_lie_constraints_mono s1 (tez_100 i k)) i k)
      (by omega), fun t => (bilinear_operation_bound t).2⟩
  have coeff_add_2 : ∀ t i k, AnalyticAt ℂ (fun w => (G w * β w : InvolutionPreservingRepresentation n) i k) (z t) := fun t i k => by
    simp only [Matrix.mul_apply]
    exact Finset.analyticAt_fun_sum _ fun l _ => (EquivariantPeriodMap i l _ (tb t)).mul (analytic_on_of_valuation_relation (is_open_weighted_columns _) IsQuasiperiodicLift (hβ l k) _ (tb t))
  have ana_103 : ∀ i k, admissible_polynomial_index fun t => (G (z t) * β (z t) : InvolutionPreservingRepresentation n) i k := fun i k _ => (cont_diff_comp_analytic (fun t => coeff_add_2 t i k) h.ana_103).of_le le_top
  choose Ω def_101 ist_100 using hS
  obtain ⟨O, hO⟩ : ∃ O : J → (J → ℝ) → InvolutionPreservingRepresentation n, O = fun j t => X t *
    ((∑ k, coordinate_polynomial_transform j (z · k) t • Ω k (z t)) * β (z t) + of fun i k => coordinate_polynomial_transform j (fun t => β (z t) i k) t) := ⟨_, rfl⟩
  have local_valuation_ring : ∀ j i k, satisfies_lie_constraints L₂ (6 * (b * (b * b))) fun t => O j t i k := fun j i k => by
    rw [hO]
    refine divisor_bound_mono (lie_constraints_mul h_loc_21284 (D' := b * b + 3 * (b * b)) (fun i k => satisfies_lie_constraints_mono s1 ?_) i k) (by omega)
    simp only [Matrix.add_apply, of_apply]
    refine lie_constraints_add (divisor_bound_mono (lie_constraints_mul (D := b + b + b * b) (fun i k => ?_) h_loc_18166 i k) (by omega)) ((valuation_bound_coordinate_transform h_loc_1412 (h_loc_18166 i k) exi_119).2 j)
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    exact satisfies_lie_constraints_sum _ fun l => degree_bound_mul (satisfies_lie_constraints_mono l1 ((valuation_bound_coordinate_transform h_loc_1412 (h.w l).1 h.exists_injective_aeval_in_adjoin).2 j)) (lie_constraints_comp h_loc_1412 tb hR exists_square_decomposition_of_quartic (def_101 l i k))
  have compatible_derivation : ∀ j t i k, coordinate_polynomial_transform j (fun t => (G (z t) * β (z t) : InvolutionPreservingRepresentation n) i k) t = (G (z t) * β (z t) * O j t : InvolutionPreservingRepresentation n) i k := fun j t i k => by
    have e : (of fun i k => fderiv ℝ (fun t => G (z t) i k) t (Pi.single j 1)) =
        G (z t) * ∑ k, coordinate_polynomial_transform j (z · k) t • Ω k (z t) := Matrix.ext fun i k => by
      refine (fderiv_comp_eq_sum_coordinates h.ana_103 (EquivariantPeriodMap i k _ (tb t)).differentiableAt _).trans ?_
      simp only [ist_100 _ _ (tb t), Matrix.mul_sum, Matrix.mul_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, coordinate_polynomial_transform]
    rw [hO, ← Matrix.mul_assoc, PolynomialIndependence_7, Matrix.mul_add, ← Matrix.mul_assoc, ← e]
    exact fderiv_matrix_mul_apply (fun i k => (fderiv_complex_comp_real (EquivariantPeriodMap i k _ (tb t)).differentiableAt (h.ana_103.differentiable (by simp) t) 0).1)
      (fun i k => ((valuation_bound_coordinate_transform h_loc_1412 (h_loc_18166 i k) exi_119).1 1).differentiable one_ne_zero t) i k
  obtain ⟨L', a1, a2, a3, le_one_sub_inv_mul⟩ := (h_loc_1412 _ L₂ B 0 0 0).2.2.2.2 _ fun (p : Fin n × Fin n) t => (G (z t) * β (z t) : InvolutionPreservingRepresentation n) p.1 p.2
  have power_growth_estimate_of_le_pow : lie_word_list_condition B L₂ := lie_word_list_mono mul_vec_eq_zero_of_det_ne_zero (by omega)
  have block_matrix_data : 3 * (b : ℝ) ≤ B := by exact_mod_cast (show 3 * b ≤ B by omega)
  have exi_122 : (1 : ℝ) ≤ b := Nat.one_le_cast.2 (by omega)
  have h2 := h.up (fun u hu => s1 u (l1 u hu)) (show b ≤ B by omega) power_growth_estimate_of_le_pow
  refine ⟨L', fun u hu => a2 u (s1 u hu), fun i k => ?_, le_one_sub_inv_mul power_growth_estimate_of_le_pow fun p => ⟨ana_103 _ _, fun j => ?_⟩,
    lin _ L₂ L' _ B (Fin n) (Fin a ⊕ Fin a) (fun t => G (z t) * β (z t)) (fun t => (G (z t) * β (z t))⁻¹) O
      (Sum.elim (fun j t => (z t j).re) fun j t => Real.exp (-π * (z t j).im)) (by omega) (by omega) determinant_product_equations_of_pos power_growth_estimate_of_le_pow
      (by rw [Fintype.card_fin]; omega) (by rw [Fintype.card_sum, Fintype.card_fin]; omega) ana_103 (fun j i k => divisor_bound_mono (local_valuation_ring j i k) (by omega)) compatible_derivation
      (fun t => ⟨mul_nonsing_inv _ (n1 t).1.isUnit, fun i k => ⟨by linarith [((n1 t).2 i k).1], by linarith [((n1 t).2 i k).2]⟩⟩)
      (fun l => ?_) (fun t ξ i k => ?_) a1⟩
  · rw [show (fun t => G (z t) i k) = _ from funext fun t => (congrFun₂ (PolynomialIndependence_7 t) i k).symm]
    exact divisor_bound_mono (lie_constraints_mul (fun i k => a3 (i, k)) (fun i k => satisfies_lie_constraints_mono a2 (h_loc_21284 i k)) i k) (by omega)
  · rw [show coordinate_polynomial_transform j (fun t => (G (z t) * β (z t) : InvolutionPreservingRepresentation n) p.1 p.2) = _ from funext fun t => compatible_derivation j t _ _]
    exact divisor_bound_mono (lie_constraints_mul (fun i k => a3 (i, k)) (fun i k => satisfies_lie_constraints_mono a2 (local_valuation_ring j i k)) _ _) (by omega)
  · rcases l with l | l
    · exact ⟨(h2.w l).1.1, fun t => (h.uniform_arithmetic_bounds t l).1.le.trans (by linarith)⟩
    · exact ⟨(h2.w l).2.2.2, fun t => (abs_of_pos (Real.exp_pos _)).trans_le ((spe_100 (h.uniform_arithmetic_bounds t) l).trans (by linarith))⟩
  · rw [fderiv_comp_eq_sum_coordinates h.ana_103 (coeff_add_2 t i k).differentiableAt, Fintype.sum_sum_type, ← sum_add_distrib, mul_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum fun l _ => (norm_mul_le_of_le le_rfl ((norm_sq_mul_pow_le_sum_of_squares _ (h.uniform_arithmetic_bounds t) i k).2 l)).trans ?_)
    rw [mul_left_comm]
    refine (mul_le_mul_of_nonneg_left (imaginary_derivative_bound h.ana_103 (h.uniform_arithmetic_bounds t) l ξ) (by positivity)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

theorem exists_quartic_duplication_matrix (adj : PolynomialMatrix_4.residue_ring_matrix_condition) (lin : PolynomialMatrix_4.intermediate_field_elimination_condition_1) (h_loc_1412 : PolynomialMatrix_4.mv_polynomial_condition_4) (exists_uniform_lattice_bound_1 : theta_stabilizer_action_norm_bound) {R s : ℕ} {ζ : V s} (h : AnalyticParametrization L z R) (hK : lie_word_bound_condition L c B)
    (hB : A 3 R ≤ B) {f : V a → V m} {G : V a → analytic_polynomial_indices n q} {G' : V a → analytic_polynomial_indices q n} {T : Fin a → InvolutionPreservingRepresentation n} {κ : InvolutionPreservingRepresentation n} (hR : ContainsSpecialLinear_1 R) (hm : m ≤ R)
    (hN : GeometricallyPrimeLinearPresentation R (BoundedMatrixComparison 1000 a) f) (hA : ∀ i, characters_agree_on_domain ζ R (BoundedMatrixComparison 1000 a) (f · i)) (hM : dist_le_of_observable_family_close R G G' T)
    (hS : DerivationEmbeddingInvariance R (fun z => Fin.append (f (eval_product_coeff_relation z)) (eval_product_coeff_relation z)) G) (hκ : κ.det ≠ 0)
    (hΓ : ∀ i k, PadicComplexValuation R (WeightedColumnData (3 / 4) a) (fun z => f (eval_product_coeff_relation z)) fun z => ((G z)ᵀ * κ * G z : InvolutionPreservingRepresentation q) i k) :
    ∃ L', (∀ u ∈ L, u ∈ L') ∧ lie_word_list_condition B L' ∧ lie_word_bound_condition L' (c + 6) B ∧ (∀ i, satisfies_lie_constraints L' B fun t => f (eval_product_coeff_relation (z t)) i) ∧
      ∀ i k, satisfies_lie_constraints L' B fun t => G (z t) i k := by
  have mul_le_small_rpow := geometrically_prime_of_partial_derivatives (derivative_assembled_coordinate hN)
  obtain ⟨β, h_le_6287, h_le_977⟩ := exists_uniform_lattice_bound_1 (R + 1) a n q _ (assemble_coefficient_data f) G G' T (hR.trans R.le_succ) (analytic_matrix_bounds_mono_2 hM R.le_succ) mul_le_small_rpow (even_theta_of_assembled_coefficients hS) inverse_exponential_presentation
  have r1 : R + 1 ≤ A 1 (R + 1) := (lt_ack_right 6 _).le
  have r2 : A 1 (A 1 (R + 1)) ≤ B := le_trans (ack_mono_right 6 (ack_mono_right 6 (lt_ack_right 6 R))) hB
  generalize A 1 (R + 1) = b at *
  have hb : 16 ≤ b := by unfold ContainsSpecialLinear_1 at hR; omega
  have add_le_mul_add_div : 16 * (b * (b * b)) ≤ B := ((Nat.mul_le_mul_right _ hb).trans_eq (by ring)).trans
    ((le_one_sub_inv_mul ((LinearApproximation.A.number_field_valuation_condition_holds_10.2.2 0 0 b 0).2.2 hb)).trans r2)
  have evr_100 : 16 * b ≤ b * b := Nat.mul_le_mul_right b hb
  have blm_100 : 16 * (b * b) ≤ b * (b * b) := Nat.mul_le_mul_right _ hb
  have h' : AnalyticParametrization L z b := h.up (fun _ => id) (by omega) (lie_word_list_mono h.exists_injective_aeval_in_adjoin (by omega))
  have mollify_support_and_fderiv := hM.dim
  obtain ⟨L₁, l1, exists_square_decomposition_of_quartic, exi_119, exists_affine_fourth_power_repr⟩ := rational_function_derivation_identity adj h_loc_1412 h' hK hb (by omega) r1 hm hN hA
  obtain ⟨L', shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, scaled_product_le_scaled_sq⟩ := rat_func_derivation_identity adj lin h_loc_1412 h' hb add_le_mul_add_div (by omega) (by omega) r1 mul_le_small_rpow.1 (fun i k => (hM.ana_103 i k).1) (even_theta_of_assembled_coefficients hS) hκ
    (fun i k => padic_complex_valuation_mono _ coefficient_data_cast_add R.le_succ (hΓ i k)) h_le_6287 h_le_977 l1 exists_square_decomposition_of_quartic exi_119 exists_affine_fourth_power_repr
  exact ⟨L', fun u hu => shifted_commutator_sandwich_eq_zero u (l1 u hu), ad_mul_vec_eq_inclusion_mul_ad_mul_projection, scaled_product_le_scaled_sq, fun i => by
    simpa only [coefficient_data_cast_add] using divisor_bound_mono (satisfies_lie_constraints_mono shifted_commutator_sandwich_eq_zero (exists_square_decomposition_of_quartic ((i.castAdd a).castAdd _))) (show b ≤ B by omega), mul_106⟩

section
variable (e : Fin a ⊕ Fin a → J)
def analytic_jet_coordinates (j : Fin a) : Mie_100 J := fun t => Real.exp (t (e (.inr j))) - 1 / 4
def eq_zero_of_pairing_vanishes (t : J → ℝ) : V a := fun j => exists_rational_intertwiner_of_weight_vanishing (t (e (.inl j))) + analytic_jet_coordinates e j t * I
def eval_two_relation_of_algebraic_coefficients : Fin 3 → ℝ := ![-(2 * π), 2 * π, -π]
def FreeGradedGenerators (J : Type) [Fintype J] : List (Mie_100 J) := (univ.toList.map fun l t => (1 + t l * t l)⁻¹) ++ []
def lie_word_functionals (J : Type) [Fintype J] : List (Mie_100 J) := (univ.toList.map fun l t => Real.arctan (t l)) ++ FreeGradedGenerators J
def lie_word_functional_list (J : Type) [Fintype J] : List (Mie_100 J) := (univ.toList.map fun l t => Real.exp (t l)) ++ lie_word_functionals J
def analytic_index_list_1 : List (Mie_100 J) := (univ.toList.map fun (p : Fin 3 × Fin a) t => Real.exp (eval_two_relation_of_algebraic_coefficients p.1 * analytic_jet_coordinates e p.2 t)) ++ lie_word_functional_list J

omit [Fintype J] [DecidableEq J] in
theorem coeff_single_one_mul_2 (l : J) : (fun t => t l) ∈ W L ^ 1 := (pow_one (W L)).ge (LinearApproximation.A.rat_linear_map_mem_lie_subalgebra l)
omit [DecidableEq J] in
theorem jet_coordinate_mem_first_power (j : Fin a) : analytic_jet_coordinates e j ∈ W (lie_word_functional_list J) ^ 1 :=
  sub_mem (tez_100 (mem_mapped_list_append (fun l (t : J → ℝ) => Real.exp (t l)) (e (.inr j)))) (LinearApproximation.A.derivation_variable_mem_supported (1 / 4))
omit [DecidableEq J] in
theorem length_analytic_index_list : (analytic_index_list_1 e).length = 3 * a + 3 * Fintype.card J := by simp [analytic_index_list_1, lie_word_functional_list, lie_word_functionals, FreeGradedGenerators]; ring

theorem exists_smooth_analytic_chain : ProjectiveKobayashiChain 13 (analytic_index_list_1 e) ∧ ∀ f ∈ analytic_index_list_1 e, ContDiff ℝ ω f := by
  have c1 := analytic_composition_derivative_condition (L := []) (α := 0) (D := 2) (u := fun l (t : J → ℝ) => 1 + t l * t l) (h := fun s => s⁻¹)
    ⟨trivial, by simp⟩ (fun l => add_mem (LinearApproximation.A.derivation_variable_mem_supported 1) (LinearApproximation.A.mul_mem_of_add_weights (coeff_single_one_mul_2 l) (coeff_single_one_mul_2 l)))
    (fun l t => inverse_derivative_and_smoothness (by nlinarith [mul_self_nonneg (t l)])) (fun _ => neg_square_mem_cons_span_square) univ.toList
  have c2 := analytic_composition_derivative_condition (L := FreeGradedGenerators J) (q := fun l t => (1 + t l * t l)⁻¹) (h := Real.arctan) c1 coeff_single_one_mul_2
    (fun l t => ⟨sq (t l) ▸ Real.hasDerivAt_arctan' _, Real.contDiff_arctan.contDiffAt⟩)
    (fun l => LinearApproximation.A.up one_le_two (tez_100 (List.mem_cons_of_mem _ (mem_mapped_list_append (fun l (t : J → ℝ) => (1 + t l * t l)⁻¹) l))))
    univ.toList
  have curve_point_vanishing_of_fiber_hypotheses := analytic_composition_derivative_condition (L := lie_word_functionals J) (h := Real.exp) c2 coeff_single_one_mul_2 (fun _ _ => ⟨Real.hasDerivAt_exp _, Real.contDiff_exp.contDiffAt⟩)
    (fun _ => LinearApproximation.A.up one_le_two (tez_100 List.mem_cons_self)) univ.toList
  exact analytic_composition_derivative_condition (L := lie_word_functional_list J) (u := fun (p : Fin 3 × Fin a) t => eval_two_relation_of_algebraic_coefficients p.1 * analytic_jet_coordinates e p.2 t) (h := Real.exp) curve_point_vanishing_of_fiber_hypotheses
    (fun p => Submodule.smul_mem _ (eval_two_relation_of_algebraic_coefficients p.1) (jet_coordinate_mem_first_power e _)) (fun _ _ => ⟨Real.hasDerivAt_exp _, Real.contDiff_exp.contDiffAt⟩)
    (fun _ => LinearApproximation.A.up one_le_two (tez_100 List.mem_cons_self)) univ.toList

omit [Fintype J] [DecidableEq J] in
theorem exp_coordinate_formula {u y : Mie_100 J} (hu : u ∈ W L ^ 1) (hw : (fun t => (1 + u t * u t)⁻¹) ∈ L) (he : (fun t => Real.exp (-(2 * π) * y t)) ∈ L) :
    satisfies_lie_constraints L 7 fun t => exp (2 * π * I * (exists_rational_intertwiner_of_weight_vanishing (u t) + y t * I)) := by
  simp only [complex_exponential_factorization]
  have s : satisfies_lie_constraints L 1 fun t => 1 + I * (u t : ℝ) := lie_constraints_add (degree_bound_const 1 1) (closed_under_const_mul _ (lie_constraints_of_mem_power hu))
  have r := degree_bound_mul (degree_bound_mul s s) (lie_constraints_of_mem_power (tez_100 hw))
  exact degree_bound_mul (degree_bound_mul r r) (lie_constraints_of_mem_power (tez_100 he))

omit [Fintype J] [DecidableEq J] in
theorem jet_real_imag_parts (t : J → ℝ) (j : Fin a) : (eq_zero_of_pairing_vanishes e t j).re = exists_rational_intertwiner_of_weight_vanishing (t (e (.inl j))) ∧ (eq_zero_of_pairing_vanishes e t j).im = analytic_jet_coordinates e j t := by simp [eq_zero_of_pairing_vanishes]

theorem analytic_parametrization_of_coordinates (he : Function.Injective e) : AnalyticParametrization (analytic_index_list_1 e) (eq_zero_of_pairing_vanishes e) 13 := by
  have number_field_polynomial_data_2 := fun p => show _ ∈ analytic_index_list_1 e from mem_mapped_list_append (fun (p : Fin 3 × Fin a) t => Real.exp (eval_two_relation_of_algebraic_coefficients p.1 * analytic_jet_coordinates e p.2 t)) p
  have m1 := fun l => show _ ∈ analytic_index_list_1 e from List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
    (mem_mapped_list_append (fun l (t : J → ℝ) => (1 + t l * t l)⁻¹) l)))
  have mixed_monomial_reconstruction : ∀ j, satisfies_lie_constraints (analytic_index_list_1 e) 1 (eq_zero_of_pairing_vanishes e · j) := fun j => lie_constraints_add (lie_constraints_of_mem_power (Submodule.smul_mem _ (2 / π) (tez_100 (List.mem_append_right _
    (List.mem_append_right _ (mem_mapped_list_append (fun l (t : J → ℝ) => Real.arctan (t l)) (e (.inl j))))))))
      (degree_bound_mul (lie_constraints_of_mem_power (LinearApproximation.A.fg_adjoin_and_is_transcendence_basis (List.subset_append_right _ (lie_word_functional_list J)) (jet_coordinate_mem_first_power e j))) (degree_bound_const 0 _))
  refine ⟨((LinearApproximation.A.number_field_valuation_condition_holds_10.1 _ _ _ 0).2.2.2.2.2.2.1 (exists_smooth_analytic_chain e).1).1, contDiff_pi.2 fun j => cont_diff_of_lie_constraints (exists_smooth_analytic_chain e).2 (mixed_monomial_reconstruction j),
    Set.ext fun w => ⟨?_, fun h => ?_⟩, fun j => ⟨divisor_bound_mono (mixed_monomial_reconstruction j) (by norm_num), divisor_bound_mono (exp_coordinate_formula (coeff_single_one_mul_2 _) (m1 _) (number_field_polynomial_data_2 (0, j))) (by norm_num),
      divisor_bound_mono ?_ (show 7 ≤ 13 by norm_num), ?_⟩⟩
  · rintro ⟨t, rfl⟩ j
    rw [(jet_real_imag_parts e t j).1, (jet_real_imag_parts e t j).2, analytic_jet_coordinates]
    exact ⟨abs_intertwiner_lt_one _, by linarith [Real.exp_pos (t (e (.inr j)))]⟩
  · obtain ⟨t, ht⟩ := he.surjective_comp_right
      (Sum.elim (fun j => Real.tan (π / 2 * (w j).re)) fun j => Real.log ((w j).im + 1 / 4))
    refine ⟨t, funext fun j => Complex.ext ((jet_real_imag_parts e t j).1.trans ?_) ((jet_real_imag_parts e t j).2.trans ?_)⟩
    · rw [show t (e (.inl j)) = _ from congrFun ht (.inl j)]
      exact normalized_arctan_scaled_tan (h j).1
    · rw [analytic_jet_coordinates, show t (e (.inr j)) = _ from congrFun ht (.inr j), Sum.elim_inr, Real.exp_log (by linarith [(h j).2]), add_sub_cancel_right]
  · have := exp_coordinate_formula (L := analytic_index_list_1 e) (u := fun t => -t (e (.inl j))) (y := fun t => -analytic_jet_coordinates e j t) (neg_mem (coeff_single_one_mul_2 _))
      (by simpa only [neg_mul_neg] using m1 _) (by simp only [neg_mul_neg]; exact number_field_polynomial_data_2 (1, j))
    convert this using 2 with t
    rw [inv_exp_coordinate, eq_zero_of_pairing_vanishes, exists_rational_intertwiner_of_weight_vanishing, exists_rational_intertwiner_of_weight_vanishing, Real.arctan_neg]
    congr 1
    generalize Real.arctan _ = s
    push_cast
    ring
  · simp only [(jet_real_imag_parts e _ j).2]
    exact LinearApproximation.A.up (by norm_num) (tez_100 (number_field_polynomial_data_2 (2, j)))
end

theorem injective_coordinate_parametrization : Function.Injective (eq_zero_of_pairing_vanishes (a := a) id) := fun t t' h => funext fun l => by
  rcases l with j | j
  · exact parameter_injective ((jet_real_imag_parts id t j).1.symm.trans (h ▸ (jet_real_imag_parts id t' j).1))
  · exact Real.exp_injective (sub_left_injective ((jet_real_imag_parts id t j).2.symm.trans (h ▸ (jet_real_imag_parts id t' j).2)))

theorem lie_word_bound_mono {c' : ℕ} (h : lie_word_bound_condition L c B) (hc : c ≤ c') : lie_word_bound_condition L c' B := fun κ _ _ n e S H P h1 h2 h3 h4 h5 =>
  (h κ n e S H P h1 h2 h3 h4 h5).trans ((LinearApproximation.A.number_field_valuation_condition_holds_10.2.2 c c' S S).2.1 hc le_rfl)

end PolynomialMethods.adjoint_mem_and_neg_eigenvalue.AnalyticPolynomialMaps_1
