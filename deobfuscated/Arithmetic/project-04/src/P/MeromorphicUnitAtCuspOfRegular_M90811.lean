import P.ExistsValuationAdaptedCoordinates_M66415

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w_arith.PolynomialLinearAlgebra_1.Core
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate)

variable {X X' : Type} {n : ℕ}

private lemma weighted_integral_mono (U : BoundaryClosedFlags X n) {g g' : X → ℝ≥0∞} (h : ∀ x ∈ U.Ω, g x ≤ g' x) :
    U.paired_integrals_eq_diagonal g ≤ U.paired_integrals_eq_diagonal g' := by
  unfold BoundaryClosedFlags.paired_integrals_eq_diagonal
  exact lintegral_mono fun ξ => ENNReal.tsum_le_tsum fun x => h x x.2.1

variable [TopologicalSpace X] [TopologicalSpace X']

private lemma separated_basis_log_norm_sq {U : BoundaryClosedFlags X n} {f : X → ℂ} (hf : U.is_differentiable_function f) (h0 : ∀ x ∈ U.Ω, f x ≠ 0) :
    U.SeparatedBasisData fun x => Real.log (‖f x‖ ^ 2) := by
  refine ⟨1, fun _ => f, fun _ => hf, fun x hx => ?_⟩
  have hsq : w_arith.PolynomialLinearAlgebra_1.sq_le_sum_norm_pow_sq (fun _ : Fin 1 => f) x = ‖f x‖ ^ 2 := by
    simp [w_arith.PolynomialLinearAlgebra_1.sq_le_sum_norm_pow_sq, exists_bounded_radical_certificate]
  rw [hsq]
  exact ⟨pow_pos (norm_pos_iff.2 (h0 x hx)) 2, rfl⟩

private lemma separated_basis_sum (l : EquivariantRadialContraction) {U : BoundaryClosedFlags X n} (hU : U.radial_contraction_condition) {ι : Type} (s : Finset ι)
    {B : ι → X → ℝ} (h : ∀ i ∈ s, U.SeparatedBasisData (B i)) : U.SeparatedBasisData (∑ i ∈ s, B i) := by
  classical
  obtain ⟨-, -, -, -, -, h0, -, log_height_add_le_of_finrank_le, -⟩ := l.germ_control_of_bounded_norm n X U hU
  induction s using Finset.induction_on with
  | empty => simpa using h0
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact log_height_add_le_of_finrank_le _ _ (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private lemma separated_basis_nat_smul (l : EquivariantRadialContraction) {U : BoundaryClosedFlags X n} (hU : U.radial_contraction_condition) {B : X → ℝ} (h : U.SeparatedBasisData B)
    (k : ℕ) : U.SeparatedBasisData ((k : ℝ) • B) := by
  have := separated_basis_sum l hU (Finset.range k) (B := fun _ => B) fun _ _ => h
  rwa [Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ] at this

private lemma regular_of_separated_basis (l : EquivariantRadialContraction) {U : BoundaryClosedFlags X n} (hU : U.radial_contraction_condition) {B : X → ℝ} (h : U.SeparatedBasisData B) :
    U.regular_real_function B :=
  ⟨B, 0, h, (l.germ_control_of_bounded_norm n X U hU).2.2.2.2.2.1, (sub_zero B).symm⟩

private lemma regular_real_function_add (l : EquivariantRadialContraction) {U : BoundaryClosedFlags X n} (hU : U.radial_contraction_condition) {φ ψ : X → ℝ} (hφ : U.regular_real_function φ)
    (hψ : U.regular_real_function ψ) : U.regular_real_function (φ + ψ) := by
  obtain ⟨-, -, -, -, -, -, -, log_height_add_le_of_finrank_le, -⟩ := l.germ_control_of_bounded_norm n X U hU
  obtain ⟨B, B', hB, hB', rfl⟩ := hφ
  obtain ⟨C, C', hC, hC', rfl⟩ := hψ
  exact ⟨B + C, B' + C', log_height_add_le_of_finrank_le _ _ hB hC, log_height_add_le_of_finrank_le _ _ hB' hC', by abel⟩

private lemma regular_real_function_sub (l : EquivariantRadialContraction) {U : BoundaryClosedFlags X n} (hU : U.radial_contraction_condition) {φ ψ : X → ℝ} (hφ : U.regular_real_function φ)
    (hψ : U.regular_real_function ψ) : U.regular_real_function (φ - ψ) := by
  obtain ⟨-, -, -, -, -, -, -, log_height_add_le_of_finrank_le, -⟩ := l.germ_control_of_bounded_norm n X U hU
  obtain ⟨B, B', hB, hB', rfl⟩ := hφ
  obtain ⟨C, C', hC, hC', rfl⟩ := hψ
  exact ⟨B + C', B' + C, log_height_add_le_of_finrank_le _ _ hB hC', log_height_add_le_of_finrank_le _ _ hB' hC, by abel⟩

private lemma meromorphic_unit_at_cusp_of_regular {U : BoundaryClosedFlags X n} {φ : X → ℝ} (h : U.regular_real_function φ) : U.IsMeromorphicUnitAtCusp φ := by
  obtain ⟨B, B', hB, hB', rfl⟩ := h
  exact Submodule.sub_mem _ (Submodule.subset_span hB) (Submodule.subset_span hB')

private lemma regular_real_function_mono {n' : ℕ} {U : BoundaryClosedFlags X n} {U' : BoundaryClosedFlags X n'} (hme_109 : ∀ B, U.SeparatedBasisData B → U'.SeparatedBasisData B) {φ : X → ℝ}
    (h : U.regular_real_function φ) : U'.regular_real_function φ := by
  obtain ⟨B, B', hB, hB', rfl⟩ := h
  exact ⟨B, B', hme_109 B hB, hme_109 B' hB', rfl⟩

private lemma separated_basis_transport {U U' : BoundaryClosedFlags X n} (h_mem_2487 : U'.Ω ⊆ U.Ω) (orbit_height : ∀ f, U.is_differentiable_function f → U'.is_differentiable_function f)
    {B : X → ℝ} (h : U.SeparatedBasisData B) : U'.SeparatedBasisData B := by
  obtain ⟨r, W, hW, hpos⟩ := h
  exact ⟨r, W, fun i => orbit_height _ (hW i), fun x hx => hpos x (h_mem_2487 hx)⟩


private lemma radial_contraction_integral_estimate (l : EquivariantRadialContraction) {e : ℕ} {U V : BoundaryClosedFlags X n} {J : X → ℂ} {π : X' → X}
    (hU : U.radial_contraction_and_connected) (hUV : U.has_unit_multiplier V J) (hπ : U.Isc_100 π e) {κ θ : X → ℝ} {θ' : X' → ℝ} {ε : ℝ}
    (h_loc_18941 : U.paired_integrals_eq_diagonal (fun x => ENNReal.ofReal (Real.exp (κ x - ε * θ x))) < ⊤)
    (h_loc_10794 : ∀ z ∈ (U.pull π).Ω, ε * θ (π z) ≤ θ' z)
    (hcont : ContinuousOn (fun z => κ (π z) - Real.log (‖J (π z)‖ ^ 2) - θ' z) (π ⁻¹' V.Ω)) :
    (V.pull π).paired_integrals_eq_diagonal (fun z => ENNReal.ofReal (Real.exp (κ (π z) - Real.log (‖J (π z)‖ ^ 2) - θ' z))) < ⊤ := by
  obtain ⟨-, -, -, hcov⟩ := l.change n X U V J hU hUV
  obtain ⟨-, -, -, h_arg_10297, -⟩ := hcov X' π e hπ
  obtain ⟨-, -, -, -, -, -, -, h_arg_5669, -, -⟩ := l.cover n X X' U π e hU.1 hπ
  have hg : ContinuousOn (fun z => ENNReal.ofReal (Real.exp (κ (π z) - Real.log (‖J (π z)‖ ^ 2) - θ' z)))
      (π ⁻¹' V.Ω) :=
    ENNReal.continuous_ofReal.comp_continuousOn (Real.continuous_exp.comp_continuousOn hcont)
  rw [h_arg_10297 _ hg]
  calc (U.pull π).paired_integrals_eq_diagonal (fun z => ‖J (π z)‖ₑ ^ 2 *
        ENNReal.ofReal (Real.exp (κ (π z) - Real.log (‖J (π z)‖ ^ 2) - θ' z)))
      ≤ (U.pull π).paired_integrals_eq_diagonal (fun z => ENNReal.ofReal (Real.exp (κ (π z) - ε * θ (π z)))) := by
        refine weighted_integral_mono _ fun z hz => ?_
        by_cases blo_104 : J (π z) = 0
        · simp [blo_104]
        · have hpos : 0 < ‖J (π z)‖ ^ 2 := pow_pos (norm_pos_iff.2 blo_104) 2
          rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul hpos.le]
          apply ENNReal.ofReal_le_ofReal
          rw [show κ (π z) - Real.log (‖J (π z)‖ ^ 2) - θ' z =
              (κ (π z) - θ' z) + -Real.log (‖J (π z)‖ ^ 2) by ring, Real.exp_add, Real.exp_neg,
            Real.exp_log hpos, mul_comm, mul_assoc, inv_mul_cancel₀ hpos.ne', mul_one]
          exact Real.exp_le_exp.2 (by linarith [h_loc_10794 z hz])
    _ = U.paired_integrals_eq_diagonal (fun x => ∑' z : π ⁻¹' {x}, ENNReal.ofReal (Real.exp (κ (π z) - ε * θ (π z)))) := h_arg_5669 _
    _ ≤ U.paired_integrals_eq_diagonal (fun x => e * ENNReal.ofReal (Real.exp (κ x - ε * θ x))) := by
        refine weighted_integral_mono _ fun x hx => ?_
        have hconst : ∀ z : π ⁻¹' {x}, ENNReal.ofReal (Real.exp (κ (π z) - ε * θ (π z))) =
            ENNReal.ofReal (Real.exp (κ x - ε * θ x)) := fun z => by
          have hz : π z = x := z.2
          rw [hz]
        rw [tsum_congr hconst, ENNReal.tsum_set_const, hπ.2 x hx]
        simp
    _ = e * U.paired_integrals_eq_diagonal (fun x => ENNReal.ofReal (Real.exp (κ x - ε * θ x))) := by
        unfold BoundaryClosedFlags.paired_integrals_eq_diagonal
        simp_rw [ENNReal.tsum_mul_left]
        exact lintegral_const_mul' _ _ (by simp)
    _ < ⊤ := ENNReal.mul_lt_top (by simp) h_loc_18941


private lemma finite_univariate_zero_set {D : MvPolynomial (Fin 1) ℂ} (hD : D ≠ 0) :
    {t : ℂ | MvPolynomial.eval (fun _ => t) D = 0}.Finite := by
  set D' : Polynomial ℂ := MvPolynomial.aeval (fun _ : Fin 1 => (Polynomial.X : Polynomial ℂ)) D with hD'
  have hcomp : (Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℂ)).comp
      (MvPolynomial.aeval (fun _ : Fin 1 => (Polynomial.X : Polynomial ℂ))) = AlgHom.id ℂ _ := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [Subsingleton.elim i 0]
  have hinv : Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℂ) D' = D := by
    rw [hD', ← AlgHom.comp_apply, hcomp, AlgHom.id_apply]
  have h_ne_zero_9 : D' ≠ 0 := by
    intro h0
    apply hD
    rw [← hinv, h0, map_zero]
  refine (Polynomial.finite_setOfPred_isRoot h_ne_zero_9).subset fun t ht => ?_
  have heval : Polynomial.eval t D' = MvPolynomial.eval (fun _ => t) D := by
    rw [hD', ← Polynomial.coe_aeval_eq_eval, ← AlgHom.comp_apply, MvPolynomial.comp_aeval,
      ← MvPolynomial.coe_aeval_eq_eval]
    simp
  show Polynomial.IsRoot D' t
  rw [Polynomial.IsRoot.def, heval]
  exact ht

private lemma exists_polynomial_vanishing_on_zero_set (l : EquivariantRadialContraction) {U : BoundaryClosedFlags X n} (hU : U.radial_contraction_and_connected) {h : X → ℂ}
    (hh : U.is_differentiable_function h) (h0 : ∃ x ∈ U.Ω, h x ≠ 0) : ∃ Q : MvPolynomial (Fin n) ℂ, Q ≠ 0 ∧
      ∀ x ∈ U.Ω, h x = 0 → MvPolynomial.eval (U.p x) Q = 0 := by
  obtain ⟨-, -, -, hnorm, -⟩ := l.germ_control_of_bounded_norm n X U hU.1
  obtain ⟨a, P, hP⟩ := hnorm h hh
  have hQ : ∀ ξ, MvPolynomial.eval ξ U.Δ ≠ 0 → MvPolynomial.eval ξ (P.coeff 0) =
      ∏ i ∈ (hU.1.2.2.2 ξ).toFinset, (0 - MvPolynomial.eval ξ U.Δ ^ a * h i) := by
    intro ξ hξ
    rw [← Polynomial.eval₂_at_zero, hP ξ hξ 0, finprod_mem_eq_finite_toFinset_prod _ (hU.1.2.2.2 ξ)]
  refine ⟨P.coeff 0, fun h_ne_zero_368 => ?_, fun x hx hx0 => ?_⟩
  · obtain ⟨-, -, -, -, -, -, local_valuation_transfer_of_variable_family, -⟩ := l.analytic_family_specialization_1 n X U hU.1
    have h_loc_13536 := (local_valuation_transfer_of_variable_family hU.2.isPreconnected h hh.1 h0).2
    obtain ⟨x₀, hx₀, -⟩ := h0
    have hopen : IsOpen {ξ : Space_1 n | MvPolynomial.eval ξ U.Δ ≠ 0} :=
      isOpen_ne_fun (MvPolynomial.continuous_eval U.Δ) continuous_const
    have hpos := hopen.measure_pos volume ⟨U.p x₀, hU.1.2.1 x₀ hx₀⟩
    obtain ⟨ξ, hξ, h_mem_920⟩ : ∃ ξ, MvPolynomial.eval ξ U.Δ ≠ 0 ∧ ξ ∉ U.p '' {x ∈ U.Ω | h x = 0} := by
      by_contra hc
      refine hpos.ne' (measure_mono_null (fun ξ hξ => ?_) h_loc_13536)
      by_contra h_mem_920
      exact hc ⟨ξ, hξ, h_mem_920⟩
    have h1 := hQ ξ hξ
    rw [h_ne_zero_368, map_zero, eq_comm, Finset.prod_eq_zero_iff] at h1
    obtain ⟨x, hx, hx0⟩ := h1
    rw [Set.Finite.mem_toFinset] at hx
    rw [zero_sub, neg_eq_zero, mul_eq_zero] at hx0
    rcases hx0 with hx0 | hx0
    · exact pow_ne_zero a hξ hx0
    · exact h_mem_920 ⟨x, ⟨hx.1, hx0⟩, hx.2⟩
  · have hξ := hU.1.2.1 x hx
    rw [hQ _ hξ]
    refine Finset.prod_eq_zero ((Set.Finite.mem_toFinset _).2 ⟨hx, rfl⟩) ?_
    rw [hx0, mul_zero, sub_zero]

private lemma exists_ne_zero_on_subdomain (l : EquivariantRadialContraction) {U V : BoundaryClosedFlags X n} {J : X → ℂ} (hU : U.radial_contraction_and_connected)
    (hUV : U.has_unit_multiplier V J) {h : X → ℂ} (hh : U.is_differentiable_function h) (h0 : ∃ x ∈ U.Ω, h x ≠ 0) : ∃ x ∈ V.Ω, h x ≠ 0 := by
  obtain ⟨-, ⟨v, wed_100⟩, ⟨g, hg, h_subset_104, -⟩, -⟩ := hUV
  obtain ⟨-, -, -, -, -, hcont, local_valuation_transfer_of_variable_family, -⟩ := l.analytic_family_specialization_1 n X U hU.1
  have nonvanishing_on_closed_ball_of_frequently := (local_valuation_transfer_of_variable_family hU.2.isPreconnected h hh.1 h0).1
  rw [h_subset_104] at wed_100 ⊢
  obtain ⟨W, h_loc_22970, h_loc_15393⟩ := continuousOn_iff'.1 (hcont g hg.1) {0}ᶜ isOpen_compl_singleton
  have h_le_18 : v ∈ W ∩ U.Ω := by
    rw [← h_loc_15393]
    exact ⟨wed_100.2, wed_100.1⟩
  obtain ⟨x, hxW, hxU, hx⟩ := mem_closure_iff.1 (nonvanishing_on_closed_ball_of_frequently wed_100.1) W h_loc_22970 h_le_18.1
  have hxg : x ∈ g ⁻¹' {0}ᶜ ∩ U.Ω := by
    rw [h_loc_15393]
    exact ⟨hxW, hxU⟩
  exact ⟨x, ⟨hxU, hxg.1⟩, hx⟩

private lemma finite_zeros_on_admissible_line (l : EquivariantRadialContraction) {Q : MvPolynomial (Fin (n + 1)) ℂ} (hQ : Q ≠ 0) :
    ∀ᶠ L in exists_finite_coordinates_of_rel_prime n, {t : ℂ | MvPolynomial.eval (L.1 + t • L.2) Q = 0}.Finite := by
  let E : BoundaryClosedFlags (Space_1 (n + 1)) (n + 1) := ⟨∅, id, Q⟩
  have hE : E.radial_contraction_condition := ⟨hQ, fun x hx => hx.elim, IsCoveringMapOn.of_isEmpty _ _,
    fun ξ => Set.finite_empty.subset inter_subset_left⟩
  filter_upwards [(l.line n).2.2.2.2.2 _ E hE] with L hL
  refine (finite_univariate_zero_set hL.1.1).subset fun t ht => ?_
  show MvPolynomial.eval (fun _ => t) (MvPolynomial.aeval
    (fun i => MvPolynomial.C (L.1 i) + MvPolynomial.C (L.2 i) * MvPolynomial.X 0) Q) = 0
  have key := MvPolynomial.aeval_bind₁ (fun _ : Fin 1 => t)
    (fun i => MvPolynomial.C (L.1 i) + MvPolynomial.C (L.2 i) * MvPolynomial.X 0) Q
  rw [← MvPolynomial.aeval_eq_bind₁] at key
  erw [key]
  show MvPolynomial.eval (fun i => (MvPolynomial.aeval (fun _ : Fin 1 => t))
    (MvPolynomial.C (L.1 i) + MvPolynomial.C (L.2 i) * MvPolynomial.X 0)) Q = 0
  have ht' : MvPolynomial.eval (L.1 + t • L.2) Q = 0 := ht
  convert ht' using 3
  funext i
  simp [mul_comm]

theorem measure_differential_bound : pullback_asymptotic_bound_of_continuous_chart := by
  intro l c E opposite_eigenvalues_mul_eq_one al adjoin_bound_of_polynomial_relation n X _ A U V J κ θ hU hκ hθ h_loc_2301 h_loc_18941 hUV η hη
  have hUs : U.radial_contraction_condition := hU.1
  have hVs : V.radial_contraction_condition := hUV.1
  have hVU : V.Ω ⊆ U.Ω := by
    obtain ⟨h, -, h_mem_2487, -⟩ := hUV.2.2.1
    rw [h_mem_2487]
    exact fun x hx => hx.1
  have h_loc_22334 : V.is_differentiable_function J := hUV.2.2.2.2.1
  have h_loc_16021 : ∀ x ∈ V.Ω, J x ≠ 0 := hUV.2.2.2.2.2.1
  obtain ⟨hV, -, h_loc_3039, hcov⟩ := l.change (n + 1) X U V J hU hUV
  have hUp : ∀ i, U.is_differentiable_function fun x => U.p x i := fun i => by
    simpa using (l.germ_control_of_bounded_norm (n + 1) X U hUs).1 (MvPolynomial.X i)
  obtain ⟨m, hm, h_loc_5414⟩ : ∃ m : ℝ, 0 < m ∧ 2 * V.flag_functional θ / m ≤ η := by
    refine ⟨2 * |V.flag_functional θ| / η + 1, add_pos_of_nonneg_of_pos (div_nonneg (by positivity) hη.le) one_pos, ?_⟩
    rw [div_le_iff₀ (add_pos_of_nonneg_of_pos (div_nonneg (by positivity) hη.le) one_pos)]
    have h1 : 2 * |V.flag_functional θ| / η * η = 2 * |V.flag_functional θ| := div_mul_cancel₀ _ hη.ne'
    nlinarith [le_abs_self (V.flag_functional θ)]
  obtain ⟨h, h_loc_3725, log_height_linear_family, exi_115⟩ := h_loc_2301
  obtain ⟨Q, h_ne_zero_368, hQ⟩ := exists_polynomial_vanishing_on_zero_set l hV (hUV.2.2.2.1 h h_loc_3725)
    (exists_ne_zero_on_subdomain l hU hUV h_loc_3725 log_height_linear_family)
  filter_upwards [exi_115 m] with j hj
  obtain ⟨-, h_loc_13400, -⟩ := opposite_eigenvalues_mul_eq_one X A j
  set π := A.proj j
  set e := (A.N j).index
  have hπ : U.Isc_100 π e := h_loc_13400 (n + 1) U
  obtain ⟨h_loc_16125, -, h_arg_5526, -, -⟩ := hcov (A.IterateUpperBound j) π e hπ
  obtain ⟨h_arg_8114, -, -, h_arg_11287, h_arg_6630, -, -, -, -, -⟩ := l.cover (n + 1) X (A.IterateUpperBound j) U π e hUs hπ
  obtain ⟨hWs, -, -, h_arg_6166, -, -, -, -, -, -⟩ := l.cover (n + 1) X (A.IterateUpperBound j) V π e hVs h_loc_16125
  have hWU : (V.pull π).Ω ⊆ (U.pull π).Ω := preimage_mono hVU
  have h_loc_2175 : ∀ φ, U.regular_real_function φ → (V.pull π).regular_real_function (φ ∘ π) := by
    intro φ hφ
    obtain ⟨B, B', hB, hB', h_arg_184⟩ := hφ
    refine ⟨B ∘ π, B' ∘ π, separated_basis_transport hWU h_arg_5526 (h_arg_6630 B hB),
      separated_basis_transport hWU h_arg_5526 (h_arg_6630 B' hB'), ?_⟩
    rw [h_arg_184]
    rfl
  have h_loc_24368 : (V.pull π).regular_real_function (κ ∘ π) := h_loc_2175 κ hκ
  have h_subset_118 : (V.pull π).regular_real_function (θ ∘ π) := h_loc_2175 θ hθ
  have h_loc_23437 : (V.pull π).SeparatedBasisData fun z => Real.log (‖(J ∘ π) z‖ ^ 2) :=
    separated_basis_log_norm_sq (h_arg_6166 J h_loc_22334) fun z hz => h_loc_16021 _ hz
  have h_loc_10505 : (V.pull π).IsMeromorphicUnitAtCusp fun z => κ (π z) - Real.log (‖J (π z)‖ ^ 2) - θ (π z) / m := by
    have h1 := meromorphic_unit_at_cusp_of_regular (regular_real_function_sub l hWs h_loc_24368 (regular_of_separated_basis l hWs h_loc_23437))
    have h2 := Submodule.smul_mem _ (1 / m) (meromorphic_unit_at_cusp_of_regular h_subset_118)
    have heq : (fun z => κ (π z) - Real.log (‖J (π z)‖ ^ 2) - θ (π z) / m) =
        (κ ∘ π - fun z => Real.log (‖(J ∘ π) z‖ ^ 2)) - (1 / m) • (θ ∘ π) := by
      funext z
      simp only [Pi.sub_apply, Pi.smul_apply, Function.comp_apply, smul_eq_mul]
      ring
    rw [heq]
    exact Submodule.sub_mem _ h1 h2
  have h_cont_69 : ContinuousOn (fun z => κ (π z) - Real.log (‖J (π z)‖ ^ 2) - θ (π z) / m) (V.pull π).Ω :=
    ((l.germ_control_of_bounded_norm (n + 1) _ (V.pull π) hWs).2.2.2.2.2.2.2.2 _ h_loc_10505).1
  have h_loc_4557 := radial_contraction_integral_estimate l hU hUV hπ (h_loc_18941 (1 / m) (one_div_pos.2 hm))
    (θ' := fun z => θ (π z) / m) (fun z _ => (one_div_mul_eq_div m (θ (π z))).le) h_cont_69
  have h_loc_5415 : V.IsMeromorphicUnitAtCusp κ := h_loc_3039 κ (meromorphic_unit_at_cusp_of_regular hκ)
  have h_loc_16114 : V.IsMeromorphicUnitAtCusp θ := h_loc_3039 θ (meromorphic_unit_at_cusp_of_regular hθ)
  filter_upwards [(l.line n).2.2.2.2.2 X V hVs, (l.line n).2.2.2.2.2 _ (V.pull π) hWs,
    ((E.submodule_condition_of_data n X V hVs).1 κ h_loc_5415).1, ((E.submodule_condition_of_data n X V hVs).1 θ h_loc_16114).1,
    c.differentiability_condition_19 n _ (V.pull π) _ hWs h_cont_69 h_loc_4557, finite_zeros_on_admissible_line l h_ne_zero_368]
    with L h_loc_21044 residue_constant_3 h_le_7366 h_loc_16294 h_loc_23854 h_loc_21774
  obtain ⟨h_arg_14394, h_arg_11309, -, -, -, h_arg_10773, -, -⟩ := h_loc_21044
  obtain ⟨hCs, -, -, h_arg_40, h_arg_12974, -, -, -⟩ := residue_constant_3
  have hC : (V.pull π).exists_branched_fibers_and_pullback L = (V.exists_branched_fibers_and_pullback L).pull π := rfl
  have h_loc_5251 : (V.exists_branched_fibers_and_pullback L).Isc_100 π e := ⟨fun x hx => h_loc_16125.1 x hx.1, fun x hx => h_loc_16125.2 x hx.1⟩
  obtain ⟨-, h_mem_1820, -, -, -, h_arg_3420, -, -, -, -⟩ := l.cover 1 X _ (V.exists_branched_fibers_and_pullback L) π e h_arg_14394 h_loc_5251
  obtain ⟨-, -, -, -, h_arg_4686⟩ := l.degree X (V.exists_branched_fibers_and_pullback L) h_arg_14394
  obtain ⟨-, h_loc_2657, h_loc_5146, -, h_arg_11403⟩ := l.degree _ ((V.pull π).exists_branched_fibers_and_pullback L) hCs
  obtain ⟨-, -, -, -, -, -, h_loc_6282, -, -⟩ := l.germ_control_of_bounded_norm 1 _ ((V.pull π).exists_branched_fibers_and_pullback L) hCs
  set C := (V.pull π).exists_branched_fibers_and_pullback L
  have h_loc_3300 : C.IsMeromorphicUnitAtCusp (κ ∘ π) := by rw [hC]; exact h_arg_3420 κ (h_arg_10773 κ h_loc_5415)
  have h_loc_17792 : C.IsMeromorphicUnitAtCusp (θ ∘ π) := by rw [hC]; exact h_arg_3420 θ (h_arg_10773 θ h_loc_16114)
  have hJC : C.SeparatedBasisData fun z => Real.log (‖(J ∘ π) z‖ ^ 2) := h_arg_12974 _ h_loc_23437
  have h_loc_468 : C.regular_real_function fun z => κ (π z) - Real.log (‖J (π z)‖ ^ 2) + (n : ℝ) * C.α z :=
    regular_real_function_add l hCs (regular_real_function_sub l hCs (regular_real_function_mono h_arg_12974 h_loc_24368)
      (regular_of_separated_basis l hCs hJC)) (regular_of_separated_basis l hCs (separated_basis_nat_smul l hCs h_loc_6282 n))
  have h_loc_6243 : C.residue_degree_eq_finrank_of_surjective (κ ∘ π) = e * V.flag_functional κ := by
    rw [hC, (h_arg_4686 κ (h_arg_10773 κ h_loc_5415)).2.2.2 _ π e h_loc_5251, h_le_7366]
  have h_loc_16167 : C.residue_degree_eq_finrank_of_surjective (θ ∘ π) = e * V.flag_functional θ := by
    rw [hC, (h_arg_4686 θ (h_arg_10773 θ h_loc_16114)).2.2.2 _ π e h_loc_5251, h_loc_16294]
  have h_lt_1289 : C.residue_degree_eq_finrank_of_surjective (fun z => Real.log (‖(J ∘ π) z‖ ^ 2)) = 0 :=
    h_loc_5146 (J ∘ π) (h_arg_40 _ (h_arg_6166 J h_loc_22334)) fun z hz => h_loc_16021 _ hz.1
  have h_loc_3527 : C.residue_degree_eq_finrank_of_surjective C.α = e * V.finrank_adjoin_le_card_of_galois_labels := by
    rw [h_loc_2657, hC, h_mem_1820, h_arg_11309]
    push_cast
    ring
  have hJt : C.IsMeromorphicUnitAtCusp fun z => Real.log (‖(J ∘ π) z‖ ^ 2) := meromorphic_unit_at_cusp_of_regular (regular_of_separated_basis l hCs hJC)
  have hαt : C.IsMeromorphicUnitAtCusp ((n : ℝ) • C.α) :=
    meromorphic_unit_at_cusp_of_regular (regular_of_separated_basis l hCs (separated_basis_nat_smul l hCs h_loc_6282 n))
  have h_loc_3413 : C.residue_degree_eq_finrank_of_surjective (fun z => κ (π z) - Real.log (‖J (π z)‖ ^ 2) + (n : ℝ) * C.α z) =
      e * V.flag_functional κ + e * n * V.finrank_adjoin_le_card_of_galois_labels := by
    have h1 := ((h_arg_11403 _ (Submodule.sub_mem _ h_loc_3300 hJt)).2.2.1 _ hJt).1
    have h2 := ((h_arg_11403 _ (Submodule.sub_mem _ h_loc_3300 hJt)).2.2.1 _ hαt).1
    have h3 := (h_arg_11403 _ (meromorphic_unit_at_cusp_of_regular (regular_of_separated_basis l hCs h_loc_6282))).2.1 n
    rw [sub_add_cancel, h_loc_6243, h_lt_1289] at h1
    have e2 : (fun z => κ (π z) - Real.log (‖J (π z)‖ ^ 2) + (n : ℝ) * C.α z) =
        κ ∘ π - (fun z => Real.log (‖(J ∘ π) z‖ ^ 2)) + (n : ℝ) • C.α := rfl
    rw [e2, h2, h3, h_loc_3527]
    linarith
  have h_exists_154 : ∀ σ a, C.matrix_orbit_condition σ → (∀ ξ, ∀ᶠ s in 𝓝[≠] (0 : ℂ), C.p (σ s) ≠ ξ) → complex_pullback_growth_condition σ (θ ∘ π) a →
      a = 0 ∨ a ≤ -m := by
    intro σ a hσ h_loc_19902 h_loc_16077
    have h_loc_9466 : (U.pull π).matrix_orbit_condition σ := by
      refine ⟨hσ.1.mono fun s hs => ⟨hs.1, hWU hs.2.1⟩, fun i => ?_⟩
      have h_loc_17882 : C.is_differentiable_function fun z => U.p (π z) i := h_arg_40 _ (h_arg_5526 _ (h_arg_11287 _ (hUp i)))
      exact ((al 1 _ C hCs).1 σ hσ).1 _ h_loc_17882
    refine hj σ a h_loc_9466 ?_ h_loc_16077
    by_contra hc
    rw [Filter.not_frequently] at hc
    have h1 : ∀ᶠ s in 𝓝[≠] (0 : ℂ),
        C.p (σ s) 0 ∈ {t : ℂ | MvPolynomial.eval (L.1 + t • L.2) Q = 0} := by
      filter_upwards [hc, hσ.1] with s hs hs'
      have hz := hs'.2
      have h0 := hQ (π (σ s)) hz.1 (not_not.1 hs)
      have hp : V.p (π (σ s)) = L.1 + C.p (σ s) 0 • L.2 := hz.2
      rw [hp] at h0
      exact h0
    have h2 : ∀ᶠ s in 𝓝[≠] (0 : ℂ),
        ∀ t ∈ {t : ℂ | MvPolynomial.eval (L.1 + t • L.2) Q = 0}, C.p (σ s) 0 ≠ t :=
      (Filter.eventually_all_finite h_loc_21774).2 fun t _ =>
        (h_loc_19902 fun _ => t).mono fun s hs ht => hs (funext fun _ => ht)
    obtain ⟨s, hs1, det_eq_weight_two_minor⟩ := (h1.and h2).exists
    exact det_eq_weight_two_minor _ hs1 rfl
  have h_loc_17351 : C.paired_integrals_eq_diagonal (fun x => ENNReal.ofReal (Real.exp
      ((fun z => κ (π z) - Real.log (‖J (π z)‖ ^ 2) + (n : ℝ) * C.α z) x - (θ ∘ π) x / m))) < ⊤ := by
    convert h_loc_23854 using 4 with z
    simp only [Function.comp_apply]
    ring_nf
  have hadj := adjoin_bound_of_polynomial_relation _ C _ (θ ∘ π) m hCs h_loc_468 h_loc_17792 hm h_exists_154 h_loc_17351
  rw [h_loc_3413, h_loc_16167] at hadj
  have he : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  have hlo_102 : (e : ℝ) * (2 * V.flag_functional θ / m) ≤ e * η := mul_le_mul_of_nonneg_left h_loc_5414 he
  have hsplit : 2 * (e * V.flag_functional θ) / m = (e : ℝ) * (2 * V.flag_functional θ / m) := by ring
  rw [hsplit] at hadj
  nlinarith

end w_arith.PolynomialLinearAlgebra_1.Core
