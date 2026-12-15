import P.DirectionalValuationData_M17190

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w_arith.PolynomialLinearAlgebra_1.valued_extension_condition_1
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

private lemma exists_regular_real_approximation (l : EquivariantRadialContraction) {d m : ℕ} (W : BoundaryClosedFlags X' n) (hW : W.radial_contraction_condition)
    (z : X' → Space_1 (d + 2)) (hz : ∀ x, Function.Injective (z x) ∧ z x 0 = 0 ∧ z x 1 = 1) (hm : 0 < m)
    (hr : boundary_flag_condition_1 W z m) : ∃ θ' : X' → ℝ, W.regular_real_function θ' ∧ ∃ K : ℝ, ∀ x ∈ W.Ω,
      exists_aeval_compatible_specialization z x / m ≤ θ' x ∧ θ' x ≤ exists_aeval_compatible_specialization z x / m + K := by
  classical
  choose! r h_arg_13757 h_loc_10152 using hr
  have h_loc_23855 : (0 : ℝ) < m := by exact_mod_cast hm
  have eva_108 : ∀ i j, i ≠ j → ∀ x ∈ W.Ω, r i j x ≠ 0 := by
    intro i j hij x hx h0
    have h := h_loc_10152 i j hij x hx
    rw [h0, zero_pow hm.ne'] at h
    exact hij ((hz x).1 (sub_eq_zero.1 h.symm))
  have hQ : ∀ i j, i ≠ j → ∀ x ∈ W.Ω,
      Real.log (‖r i j x‖ ^ 2) = Real.log (‖z x i - z x j‖ ^ 2) / m := by
    intro i j hij x hx
    have h : ‖z x i - z x j‖ ^ 2 = (‖r i j x‖ ^ 2) ^ m := by
      rw [← h_loc_10152 i j hij x hx, norm_pow]
      ring
    rw [h, Real.log_pow (‖r i j x‖ ^ 2) m]
    field_simp
  set a : Fin (d + 1) → X' → ℂ := fun k => r k.succ 0 with ha
  have h_loc_12548 : ∀ k, W.is_differentiable_function (a k) := fun k => h_arg_13757 _ _ (Fin.succ_ne_zero k)
  have h_loc_16538 : ∀ x ∈ W.Ω, exists_bounded_radical_certificate (z x) = ∑ k, (‖a k x‖ ^ 2) ^ m := by
    intro x hx
    have hA : ∀ k : Fin (d + 1), ‖z x k.succ‖ ^ 2 = (‖a k x‖ ^ 2) ^ m := by
      intro k
      have h := h_loc_10152 k.succ 0 (Fin.succ_ne_zero k) x hx
      rw [(hz x).2.1, sub_zero] at h
      rw [← h, norm_pow]
      ring
    unfold exists_bounded_radical_certificate
    rw [Fin.sum_univ_succ, (hz x).2.1, norm_zero]
    simp [hA]
  have h_lt_1189 : ∀ x ∈ W.Ω, 0 < w_arith.PolynomialLinearAlgebra_1.sq_le_sum_norm_pow_sq a x := by
    intro x hx
    have h0 : a 0 x ≠ 0 := eva_108 _ _ (Fin.succ_ne_zero 0) x hx
    unfold w_arith.PolynomialLinearAlgebra_1.sq_le_sum_norm_pow_sq exists_bounded_radical_certificate
    exact lt_of_lt_of_le (pow_pos (norm_pos_iff.2 h0) 2)
      (Finset.single_le_sum (fun k _ => sq_nonneg ‖a k x‖) (Finset.mem_univ 0))
  have hP : ∀ x ∈ W.Ω, exists_bounded_degree_map z x / m ≤ Real.log (w_arith.PolynomialLinearAlgebra_1.sq_le_sum_norm_pow_sq a x) ∧
      Real.log (w_arith.PolynomialLinearAlgebra_1.sq_le_sum_norm_pow_sq a x) ≤ exists_bounded_degree_map z x / m + Real.log (d + 1) := by
    intro x hx
    have hS := h_lt_1189 x hx
    have h_mem_2436 : w_arith.PolynomialLinearAlgebra_1.sq_le_sum_norm_pow_sq a x = ∑ k, ‖a k x‖ ^ 2 := rfl
    have h_ne_zero_861 : ∀ k, 0 ≤ ‖a k x‖ ^ 2 := fun k => sq_nonneg _
    have h_le_13 : ∀ k, ‖a k x‖ ^ 2 ≤ w_arith.PolynomialLinearAlgebra_1.sq_le_sum_norm_pow_sq a x := fun k => by
      rw [h_mem_2436]; exact Finset.single_le_sum (fun j _ => h_ne_zero_861 j) (Finset.mem_univ k)
    have h_loc_1544 : exists_bounded_degree_map z x = Real.log (∑ k, (‖a k x‖ ^ 2) ^ m) := by rw [exists_bounded_degree_map, h_loc_16538 x hx]
    obtain ⟨m', hm'⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have hT : 0 < ∑ k, (‖a k x‖ ^ 2) ^ m := by
      have h0 : a 0 x ≠ 0 := eva_108 _ _ (Fin.succ_ne_zero 0) x hx
      exact lt_of_lt_of_le (pow_pos (pow_pos (norm_pos_iff.2 h0) 2) m)
        (Finset.single_le_sum (fun k _ => pow_nonneg (h_ne_zero_861 k) m) (Finset.mem_univ 0))
    have hei_109 : ∑ k, (‖a k x‖ ^ 2) ^ m ≤ w_arith.PolynomialLinearAlgebra_1.sq_le_sum_norm_pow_sq a x ^ m := by
      rw [hm']
      calc ∑ k, (‖a k x‖ ^ 2) ^ (m' + 1) = ∑ k, (‖a k x‖ ^ 2) ^ m' * ‖a k x‖ ^ 2 := by
            simp only [pow_succ]
        _ ≤ ∑ k, w_arith.PolynomialLinearAlgebra_1.sq_le_sum_norm_pow_sq a x ^ m' * ‖a k x‖ ^ 2 := Finset.sum_le_sum fun k _ =>
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (h_ne_zero_861 k) (h_le_13 k) m') (h_ne_zero_861 k)
        _ = w_arith.PolynomialLinearAlgebra_1.sq_le_sum_norm_pow_sq a x ^ (m' + 1) := by rw [← Finset.mul_sum, ← h_mem_2436, pow_succ]
    have height_linear_forms_le : w_arith.PolynomialLinearAlgebra_1.sq_le_sum_norm_pow_sq a x ^ m / ((d : ℝ) + 1) ^ m' ≤ ∑ k, (‖a k x‖ ^ 2) ^ m := by
      have h := pow_sum_div_card_le_sum_pow (s := Finset.univ) (f := fun k => ‖a k x‖ ^ 2)
        (fun k _ => h_ne_zero_861 k) m'
      rw [Finset.card_univ, Fintype.card_fin, ← h_mem_2436] at h
      rw [hm']
      push_cast at h
      exact h
    have hd : (0 : ℝ) < d + 1 := by positivity
    have hL : 0 ≤ Real.log ((d : ℝ) + 1) := Real.log_nonneg (by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)])
    have h1 : Real.log (∑ k, (‖a k x‖ ^ 2) ^ m) ≤ m * Real.log (w_arith.PolynomialLinearAlgebra_1.sq_le_sum_norm_pow_sq a x) := by
      rw [← Real.log_pow]
      exact Real.log_le_log hT hei_109
    have h2 : m * Real.log (w_arith.PolynomialLinearAlgebra_1.sq_le_sum_norm_pow_sq a x) - m' * Real.log ((d : ℝ) + 1) ≤
        Real.log (∑ k, (‖a k x‖ ^ 2) ^ m) := by
      have h := Real.log_le_log (by positivity) height_linear_forms_le
      rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow] at h
      exact h
    have hmm : (m' : ℝ) ≤ m := by rw [hm']; push_cast; linarith
    rw [h_loc_1544]
    constructor
    · rw [div_le_iff₀ h_loc_23855]
      linarith
    · have h3 : m * Real.log (w_arith.PolynomialLinearAlgebra_1.sq_le_sum_norm_pow_sq a x) ≤
          Real.log (∑ k, (‖a k x‖ ^ 2) ^ m) + m * Real.log ((d : ℝ) + 1) := by nlinarith
      calc Real.log (w_arith.PolynomialLinearAlgebra_1.sq_le_sum_norm_pow_sq a x) = m * Real.log (w_arith.PolynomialLinearAlgebra_1.sq_le_sum_norm_pow_sq a x) / m := by
            field_simp
        _ ≤ (Real.log (∑ k, (‖a k x‖ ^ 2) ^ m) + m * Real.log ((d : ℝ) + 1)) / m := by gcongr
        _ = Real.log (∑ k, (‖a k x‖ ^ 2) ^ m) / m + Real.log ((d : ℝ) + 1) := by field_simp
  have h_loc_14125 : W.SeparatedBasisData fun x => Real.log (w_arith.PolynomialLinearAlgebra_1.sq_le_sum_norm_pow_sq a x) :=
    ⟨d + 1, a, h_loc_12548, fun x hx => ⟨h_lt_1189 x hx, rfl⟩⟩
  refine ⟨fun x => ∑ i, ∑ j ∈ Finset.univ.erase i,
      (Real.log (w_arith.PolynomialLinearAlgebra_1.sq_le_sum_norm_pow_sq a x) - Real.log (‖r i j x‖ ^ 2)), ?_,
    ∑ _i : Fin (d + 2), ∑ _j ∈ Finset.univ.erase _i, Real.log ((d : ℝ) + 1), ?_⟩
  · refine ⟨∑ i : Fin (d + 2), ∑ _j ∈ Finset.univ.erase i, fun x => Real.log (w_arith.PolynomialLinearAlgebra_1.sq_le_sum_norm_pow_sq a x),
      ∑ i : Fin (d + 2), ∑ j ∈ Finset.univ.erase i, fun x => Real.log (‖r i j x‖ ^ 2), ?_, ?_, ?_⟩
    · exact separated_basis_sum l hW _ fun i _ => separated_basis_sum l hW _ fun j _ => h_loc_14125
    · exact separated_basis_sum l hW _ fun i _ => separated_basis_sum l hW _ fun j hj =>
        separated_basis_log_norm_sq (h_arg_13757 i j (Finset.ne_of_mem_erase hj).symm) (eva_108 i j (Finset.ne_of_mem_erase hj).symm)
    · funext x
      simp [Finset.sum_apply, Finset.sum_sub_distrib]
  · intro x hx
    dsimp only
    have local_valuation_transfer_of_variable_family : (∑ i, ∑ j ∈ Finset.univ.erase i,
        (Real.log (w_arith.PolynomialLinearAlgebra_1.sq_le_sum_norm_pow_sq a x) - Real.log (‖r i j x‖ ^ 2))) = exists_aeval_compatible_specialization z x / m +
        ∑ i : Fin (d + 2), ∑ _j ∈ Finset.univ.erase i, (Real.log (w_arith.PolynomialLinearAlgebra_1.sq_le_sum_norm_pow_sq a x) - exists_bounded_degree_map z x / m) := by
      rw [exists_aeval_compatible_specialization, Finset.sum_div, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_div, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [hQ i j (Finset.ne_of_mem_erase hj).symm x hx]
      ring
    rw [local_valuation_transfer_of_variable_family]
    constructor
    · have h := Finset.sum_nonneg fun (i : Fin (d + 2)) (_ : i ∈ Finset.univ) => Finset.sum_nonneg fun j
        (_ : j ∈ Finset.univ.erase i) => sub_nonneg.2 (hP x hx).1
      linarith
    · have h := Finset.sum_le_sum fun (i : Fin (d + 2)) (_ : i ∈ Finset.univ) => Finset.sum_le_sum fun j
        (_ : j ∈ Finset.univ.erase i) => (by linarith [(hP x hx).2] :
          Real.log (w_arith.PolynomialLinearAlgebra_1.sq_le_sum_norm_pow_sq a x) - exists_bounded_degree_map z x / m ≤ Real.log ((d : ℝ) + 1))
      linarith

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

theorem measure_differential_bound : pullback_asymptotic_bound_of_continuous_chart := by
  intro l c intermediate_valuation_condition_holds_2 finite_index_condition_3 n d m e X X' _ _ U V J y κ π hU hy hκ h_loc_18941 hUV hπ hm hroots
  have hUs : U.radial_contraction_condition := hU.1
  have hVs : V.radial_contraction_condition := hUV.1
  have hVU : V.Ω ⊆ U.Ω := by
    obtain ⟨h, -, h_mem_2487, -⟩ := hUV.2.2.1
    rw [h_mem_2487]
    exact fun x hx => hx.1
  have h_loc_22334 : V.is_differentiable_function J := hUV.2.2.2.2.1
  have h_loc_16021 : ∀ x ∈ V.Ω, J x ≠ 0 := hUV.2.2.2.2.2.1
  obtain ⟨-, -, h_loc_3039, hcov⟩ := l.change (n + 1) X U V J hU hUV
  obtain ⟨h_loc_16125, -, h_arg_5526, -, -⟩ := hcov X' π e hπ
  obtain ⟨h_arg_8114, -, -, -, h_arg_6630, -, -, -, -, -⟩ := l.cover (n + 1) X X' U π e hUs hπ
  obtain ⟨hWs, -, -, h_arg_6166, -, -, -, -, -, -⟩ := l.cover (n + 1) X X' V π e hVs h_loc_16125
  obtain ⟨-, h_loc_4791, h_le_4756, -, -, -⟩ := finite_index_condition_3 (n + 1) d X U y hUs hy
  have hWU : (V.pull π).Ω ⊆ (U.pull π).Ω := preimage_mono hVU
  obtain ⟨θ', h_arg_10177, K, h_loc_10794⟩ := exists_regular_real_approximation l (U.pull π) h_arg_8114 (y ∘ π)
    (fun x => hy.2.1 (π x)) hm hroots
  have h_loc_18528 : (V.pull π).regular_real_function θ' :=
    regular_real_function_mono (fun B hB => separated_basis_transport hWU h_arg_5526 hB) h_arg_10177
  have h_loc_24368 : (V.pull π).regular_real_function (κ ∘ π) := by
    obtain ⟨B, B', hB, hB', h_arg_13959⟩ := hκ
    refine ⟨B ∘ π, B' ∘ π, separated_basis_transport hWU h_arg_5526 (h_arg_6630 B hB),
      separated_basis_transport hWU h_arg_5526 (h_arg_6630 B' hB'), ?_⟩
    rw [h_arg_13959]
    rfl
  have h_loc_23437 : (V.pull π).SeparatedBasisData fun z => Real.log (‖(J ∘ π) z‖ ^ 2) :=
    separated_basis_log_norm_sq (h_arg_6166 J h_loc_22334) fun z hz => h_loc_16021 _ hz
  have h_loc_15437 : (V.pull π).regular_real_function fun z => κ (π z) - Real.log (‖J (π z)‖ ^ 2) - θ' z :=
    regular_real_function_sub l hWs (regular_real_function_sub l hWs h_loc_24368 (regular_of_separated_basis l hWs h_loc_23437)) h_loc_18528
  have h_cont_69 : ContinuousOn (fun z => κ (π z) - Real.log (‖J (π z)‖ ^ 2) - θ' z) (V.pull π).Ω :=
    ((l.germ_control_of_bounded_norm (n + 1) X' (V.pull π) hWs).2.2.2.2.2.2.2.2 _ (meromorphic_unit_at_cusp_of_regular h_loc_15437)).1
  have h_loc_4557 := radial_contraction_integral_estimate l hU hUV hπ (h_loc_18941 (1 / m) (by positivity)) (θ' := θ')
    (fun z hz => by
      have h : exists_aeval_compatible_specialization y (π z) / m ≤ θ' z := (h_loc_10794 z hz).1
      calc 1 / (m : ℝ) * exists_aeval_compatible_specialization y (π z) = exists_aeval_compatible_specialization y (π z) / m := by ring
        _ ≤ θ' z := h) h_cont_69
  have h_loc_5415 : V.IsMeromorphicUnitAtCusp κ := h_loc_3039 κ (meromorphic_unit_at_cusp_of_regular hκ)
  have h_loc_16114 : V.IsMeromorphicUnitAtCusp (exists_aeval_compatible_specialization y) := h_loc_3039 _ (meromorphic_unit_at_cusp_of_regular h_loc_4791)
  filter_upwards [(l.line n).2.2.2.2.2 X V hVs, (l.line n).2.2.2.2.2 X' (V.pull π) hWs,
    ((intermediate_valuation_condition_holds_2 n X V hVs).1 κ h_loc_5415).1, ((intermediate_valuation_condition_holds_2 n X V hVs).1 _ h_loc_16114).1,
    c.differentiability_condition_19 n X' (V.pull π) _ hWs h_cont_69 h_loc_4557] with L h_loc_21044 residue_constant_3 h_le_7366 h_loc_16294 h_loc_23854
  obtain ⟨h_arg_14394, h_arg_11309, -, -, -, h_arg_10773, -, -⟩ := h_loc_21044
  obtain ⟨hCs, -, -, h_arg_40, h_arg_12974, -, -, -⟩ := residue_constant_3
  have hC : (V.pull π).exists_branched_fibers_and_pullback L = (V.exists_branched_fibers_and_pullback L).pull π := rfl
  have h_loc_5251 : (V.exists_branched_fibers_and_pullback L).Isc_100 π e := ⟨fun x hx => h_loc_16125.1 x hx.1, fun x hx => h_loc_16125.2 x hx.1⟩
  obtain ⟨-, h_mem_1820, -, -, -, h_arg_3420, -, -, -, -⟩ := l.cover 1 X X' (V.exists_branched_fibers_and_pullback L) π e h_arg_14394 h_loc_5251
  obtain ⟨-, -, -, -, h_arg_4686⟩ := l.degree X (V.exists_branched_fibers_and_pullback L) h_arg_14394
  obtain ⟨-, h_loc_2657, h_loc_5146, -, h_arg_11403⟩ := l.degree X' ((V.pull π).exists_branched_fibers_and_pullback L) hCs
  obtain ⟨-, -, -, -, -, -, h_loc_6282, -, -⟩ := l.germ_control_of_bounded_norm 1 X' ((V.pull π).exists_branched_fibers_and_pullback L) hCs
  set C := (V.pull π).exists_branched_fibers_and_pullback L with h_loc_13171
  have h_loc_3300 : C.IsMeromorphicUnitAtCusp (κ ∘ π) := by rw [hC]; exact h_arg_3420 κ (h_arg_10773 κ h_loc_5415)
  have h_loc_17792 : C.IsMeromorphicUnitAtCusp (exists_aeval_compatible_specialization y ∘ π) := by rw [hC]; exact h_arg_3420 _ (h_arg_10773 _ h_loc_16114)
  have h_loc_15423 : C.regular_real_function θ' := regular_real_function_mono h_arg_12974 h_loc_18528
  have hJC : C.SeparatedBasisData fun z => Real.log (‖(J ∘ π) z‖ ^ 2) := h_arg_12974 _ h_loc_23437
  have h_loc_468 : C.regular_real_function fun z => κ (π z) - Real.log (‖J (π z)‖ ^ 2) + (n : ℝ) * C.α z :=
    regular_real_function_add l hCs (regular_real_function_sub l hCs (regular_real_function_mono h_arg_12974 h_loc_24368)
      (regular_of_separated_basis l hCs hJC)) (regular_of_separated_basis l hCs (separated_basis_nat_smul l hCs h_loc_6282 n))
  have h_loc_6243 : C.residue_degree_eq_finrank_of_surjective (κ ∘ π) = e * V.flag_functional κ := by
    rw [hC, (h_arg_4686 κ (h_arg_10773 κ h_loc_5415)).2.2.2 X' π e h_loc_5251, h_le_7366]
  have h_loc_16167 : C.residue_degree_eq_finrank_of_surjective (exists_aeval_compatible_specialization y ∘ π) = e * V.flag_functional (exists_aeval_compatible_specialization y) := by
    rw [hC, (h_arg_4686 _ (h_arg_10773 _ h_loc_16114)).2.2.2 X' π e h_loc_5251, h_loc_16294]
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
  have h_loc_16413 : C.Le θ' ((1 / (m : ℝ)) • (exists_aeval_compatible_specialization y ∘ π)) := ⟨K, fun z hz => by
    have h : θ' z ≤ exists_aeval_compatible_specialization y (π z) / m + K := (h_loc_10794 z (hWU hz.1)).2
    calc θ' z ≤ exists_aeval_compatible_specialization y (π z) / m + K := h
      _ = ((1 / (m : ℝ)) • (exists_aeval_compatible_specialization y ∘ π)) z + K := by simp [div_eq_inv_mul]⟩
  have h_le_2716 : C.residue_degree_eq_finrank_of_surjective θ' ≤ e * V.flag_functional (exists_aeval_compatible_specialization y) / m := by
    have h1 := ((h_arg_11403 _ (meromorphic_unit_at_cusp_of_regular h_loc_15423)).2.2.1 _ (Submodule.smul_mem _ (1 / (m : ℝ)) h_loc_17792)).2 h_loc_16413
    rw [(h_arg_11403 _ h_loc_17792).2.1, h_loc_16167] at h1
    calc C.residue_degree_eq_finrank_of_surjective θ' ≤ 1 / (m : ℝ) * (e * V.flag_functional (exists_aeval_compatible_specialization y)) := h1
      _ = e * V.flag_functional (exists_aeval_compatible_specialization y) / m := by ring
  have h_loc_15982 : C.Le 0 θ' := by
    obtain ⟨K₀, hK₀⟩ := h_le_4756
    refine ⟨K₀ / m, fun z hz => ?_⟩
    have h1 : exists_aeval_compatible_specialization y (π z) / m ≤ θ' z := (h_loc_10794 z (hWU hz.1)).1
    have h2 : 0 ≤ (exists_aeval_compatible_specialization y (π z) + K₀) / m := div_nonneg (hK₀ _ (hVU hz.1)) (Nat.cast_nonneg m)
    rw [add_div] at h2
    show (0 : ℝ) ≤ θ' z + K₀ / m
    linarith
  have h_loc_17351 : C.paired_integrals_eq_diagonal (fun z => ENNReal.ofReal (Real.exp
      ((fun z => κ (π z) - Real.log (‖J (π z)‖ ^ 2) + (n : ℝ) * C.α z) z - 1 * θ' z))) < ⊤ := by
    convert h_loc_23854 using 4 with z
    ring_nf
  have hadj := c.adjunction X' C _ θ' 1 hCs h_loc_468 h_loc_15423 h_loc_15982 zero_le_one h_loc_17351
  rw [h_loc_3413] at hadj
  have key : (e : ℝ) * (n * V.finrank_adjoin_le_card_of_galois_labels + (V.flag_functional κ - 2 * V.flag_functional (exists_aeval_compatible_specialization y) / m)) =
      e * V.flag_functional κ + e * n * V.finrank_adjoin_le_card_of_galois_labels - 2 * (e * V.flag_functional (exists_aeval_compatible_specialization y) / m) := by ring
  rw [key]
  linarith

end w_arith.PolynomialLinearAlgebra_1.valued_extension_condition_1
