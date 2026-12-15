import P.ExistsUniformAdjointResidualBound_M47487

set_option autoImplicit false
set_option linter.unusedSimpArgs false
noncomputable section
open Complex
namespace ProjectiveVarieties_1.centralizes_rational_vector.assemble_complex_blocks
variable {F V ι : Type} [AddCommGroup F] [Module ℂ F] [TopologicalSpace F] [NormedAddCommGroup V] [NormedSpace ℂ V]
  (e : F →L[ℂ] V →L[ℂ] V) (inner_monomial_action : V)
def PermutationTripleEncoding : Prop := ∀ W : Submodule ℂ V, inner_monomial_action ∈ W → (∀ ξ, ∀ u ∈ W, e ξ u ∈ W) → W = ⊤
def operator_map_compatibility (D : V →L[ℂ] V) (φ : F → F) : Prop := D inner_monomial_action = 0 ∧ ∀ ξ, D * e ξ - e ξ * D = e (φ ξ)
def operator_functional_compatibility (K : V →L[ℂ] V) (l : F → ℂ) : Prop := K inner_monomial_action = 0 ∧ ∀ ξ, e ξ * K + K * e ξ = l ξ • 1
variable {e inner_monomial_action} {D D' K K' Γ : V →L[ℂ] V} {φ φ' : F → F} {l l' : F → ℂ}

theorem paired_splitting_comparison (c : PermutationTripleEncoding e inner_monomial_action) {Z : V →L[ℂ] V} (h0 : Z inner_monomial_action = 0) (h : ∀ ξ, ∃ Y : V →L[ℂ] V, Z * e ξ = Y * Z) : Z = 0 :=
  ContinuousLinearMap.ext fun u => (c Z.ker h0 fun ξ u m => by
    obtain ⟨Y, a⟩ := h ξ
    exact (DFunLike.congr_fun a u).trans ((congrArg Y m).trans (map_zero Y))).ge Submodule.mem_top
theorem linear_differential_operator_identity (c : PermutationTripleEncoding e inner_monomial_action) (a : operator_map_compatibility e inner_monomial_action D φ) (b : operator_map_compatibility e inner_monomial_action D' φ') {ψ : F → F} (symmetric_shear_conjugation : Γ inner_monomial_action = inner_monomial_action) (g : ∀ ξ, Γ * e ξ = e (ψ ξ) * Γ)
    (h : ∀ ξ, ψ (φ ξ) = φ' (ψ ξ)) : Γ * D = D' * Γ := sub_eq_zero.1 <| paired_splitting_comparison c (by simp [a.1, b.1, symmetric_shear_conjugation]) fun ξ => ⟨e (ψ ξ), by
  have := g (φ ξ)
  rw [h] at this
  linear_combination (norm := skip) Γ * a.2 ξ - b.2 (ψ ξ) * Γ + this + g ξ * D - D' * g ξ
  simp only [mul_add, add_mul, mul_sub, sub_mul, mul_assoc, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, neg_mul, mul_neg, zero_mul, mul_zero]
  abel⟩
theorem operator_map_compatibility.ext (c : PermutationTripleEncoding e inner_monomial_action) (a : operator_map_compatibility e inner_monomial_action D φ) (b : operator_map_compatibility e inner_monomial_action D' φ') (h : ∀ ξ, φ ξ = φ' ξ) : D = D' := by
  simpa using linear_differential_operator_identity (Γ := 1) (ψ := id) c a b rfl (fun _ => rfl) h
theorem operator_map_compatibility.congr (a : operator_map_compatibility e inner_monomial_action D φ) (h : ∀ ξ, φ ξ = φ' ξ) : operator_map_compatibility e inner_monomial_action D φ' := funext h ▸ a
theorem operator_map_compatibility.add (a : operator_map_compatibility e inner_monomial_action D φ) (b : operator_map_compatibility e inner_monomial_action D' φ') : operator_map_compatibility e inner_monomial_action (D + D') fun ξ => φ ξ + φ' ξ :=
  ⟨by simp [a.1, b.1], fun ξ => by rw [map_add, ← a.2, ← b.2]; noncomm_ring⟩
theorem operator_map_compatibility.smul (a : operator_map_compatibility e inner_monomial_action D φ) (c : ℂ) : operator_map_compatibility e inner_monomial_action (c • D) fun ξ => c • φ ξ :=
  ⟨by simp [a.1], fun ξ => by rw [map_smul, ← a.2, smul_sub, smul_mul_assoc, mul_smul_comm]⟩
theorem operator_map_compatibility.exi_106 (a : operator_map_compatibility e inner_monomial_action D φ) : operator_map_compatibility e inner_monomial_action (-D) fun ξ => -φ ξ := by simpa using a.smul (-1)
theorem operator_map_compatibility.exists_simple_lie_retract (a : operator_map_compatibility e inner_monomial_action D φ) (b : operator_map_compatibility e inner_monomial_action D' φ') : operator_map_compatibility e inner_monomial_action (D * D' - D' * D) fun ξ => φ (φ' ξ) - φ' (φ ξ) :=
  ⟨by simp [a.1, b.1], fun ξ => by rw [map_sub, ← a.2, ← b.2, ← b.2, ← a.2]; noncomm_ring⟩
theorem operator_map_compatibility.pol_100 [Fintype ι] {D : ι → V →L[ℂ] V} {φ : ι → F → F} (a : ∀ j, operator_map_compatibility e inner_monomial_action (D j) (φ j)) : operator_map_compatibility e inner_monomial_action (∑ j, D j) fun ξ => ∑ j, φ j ξ :=
  ⟨by simp [fun j => (a j).1], fun ξ => by simp only [map_sum, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, fun j => (a j).2 ξ]⟩
theorem operator_functional_compatibility.mul (eval_product_coeff_relation : ∀ ξ ζ, e ξ * e ζ + e ζ * e ξ = 0) (a : operator_functional_compatibility e inner_monomial_action K l) (ζ : F) : operator_map_compatibility e inner_monomial_action (e ζ * K) fun ξ => l ξ • ζ :=
  ⟨by simp [a.1], fun ξ => by
    rw [map_smul]
    linear_combination (norm := skip) e ζ * a.2 ξ - eval_product_coeff_relation ξ ζ * K
    simp only [mul_add, add_mul, mul_sub, sub_mul, mul_assoc, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, neg_mul, mul_neg, zero_mul, mul_zero]
    abel⟩
theorem operator_functional_compatibility.ext (c : PermutationTripleEncoding e inner_monomial_action) (a : operator_functional_compatibility e inner_monomial_action K l) (b : operator_functional_compatibility e inner_monomial_action K' l') (h : ∀ ξ, l ξ = l' ξ) : K = K' :=
  sub_eq_zero.1 <| paired_splitting_comparison c (by simp [a.1, b.1]) fun ξ => ⟨-e ξ, by
    linear_combination (norm := skip) a.2 ξ - b.2 ξ
    simp only [mul_add, add_mul, mul_sub, sub_mul, mul_assoc, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, neg_mul, mul_neg, zero_mul, mul_zero]
    rw [h]
    abel⟩
theorem operator_functional_compatibility.exists_simultaneous_valuation_witness (a : operator_functional_compatibility e inner_monomial_action K l) (b : operator_functional_compatibility e inner_monomial_action K' l') (s t : ℂ) : operator_functional_compatibility e inner_monomial_action (s • (K + t • K')) fun ξ => s * (l ξ + t * l' ξ) :=
  ⟨by simp [a.1, b.1], fun ξ => by
    linear_combination (norm := skip) s • a.2 ξ + (s * t) • b.2 ξ
    simp only [mul_add (e ξ), add_mul _ _ (e ξ), smul_mul_assoc, mul_smul_comm]
    module⟩
theorem operator_functional_compatibility.pol_100 [Fintype ι] {K : ι → V →L[ℂ] V} {l : ι → F → ℂ} (a : ∀ j, operator_functional_compatibility e inner_monomial_action (K j) (l j)) (w : ι → ℂ) :
    operator_functional_compatibility e inner_monomial_action (∑ j, w j • K j) fun ξ => ∑ j, l j ξ * w j :=
  ⟨by simp [fun j => (a j).1], fun ξ => by
    simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib, smul_mul_assoc, mul_smul_comm, ← smul_add, fun j => (a j).2 ξ,
      Finset.sum_smul, smul_smul, mul_comm]⟩
theorem operator_functional_compatibility.wt (c : PermutationTripleEncoding e inner_monomial_action) (b : operator_functional_compatibility e inner_monomial_action K l) (a : operator_map_compatibility e inner_monomial_action D φ) (s : ℂ) (h : ∀ ξ, l (φ ξ) = -s * l ξ) : D * K - K * D = s • K :=
  sub_eq_zero.1 <| paired_splitting_comparison c (by simp [a.1, b.1]) fun ξ => ⟨-e ξ, by
    have := b.2 (φ ξ)
    rw [h, ← a.2] at this
    linear_combination (norm := skip) D * b.2 ξ - b.2 ξ * D - this - s • b.2 ξ
    simp only [mul_add, add_mul, mul_sub, sub_mul, mul_assoc, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, neg_mul, mul_neg, zero_mul, mul_zero]
    module⟩
theorem valuation_of_directional_difference {X : V →L[ℂ] V} {c : ℂ} (a : D * X - X * D = c • X) (s : ℂ) : (D - s • 1) * X - X * (D - s • 1) = c • X := by
  rw [← a]
  simp only [mul_add, add_mul, mul_sub, sub_mul, mul_assoc, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, neg_mul, mul_neg, zero_mul, mul_zero]
  abel
theorem ac {x x' y y' : V →L[ℂ] V} (a : x * y + y * x = 0) (b : x * y' + y' * x = 0) (c : x' * y + y * x' = 0) (d : x' * y' + y' * x' = 0)
    (r s t u : ℂ) : r • (x + s • x') * t • (y + u • y') + t • (y + u • y') * r • (x + s • x') = 0 := by
  linear_combination (norm := skip) (r * t) • a + (r * t * u) • b + (r * t * s) • c + (r * t * s * u) • d
  simp only [mul_add, add_mul, mul_sub, sub_mul, mul_assoc, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, neg_mul, mul_neg, zero_mul, mul_zero]
  module
theorem map_coefficients_of_algebra_compatibility {x y : V →L[ℂ] V} (a : x * y + y * x = 0) {u : V} (b : y u = 0) : y (x u) = 0 := by simpa [b] using DFunLike.congr_fun a u
theorem self {x : V →L[ℂ] V} (a : x * x + x * x = 0) (u : V) : x (x u) = 0 := by
  simpa [← two_smul ℂ] using DFunLike.congr_fun a u
theorem ranked_value_space_of_polynomial_relations (h0 : D inner_monomial_action = 0) (L : List (V →L[ℂ] V)) (h : ∀ x ∈ L, D * x - x * D = x) : D (L.prod inner_monomial_action) = (L.length : ℂ) • L.prod inner_monomial_action := by
  induction L with
  | nil => simpa using h0
  | cons x L ih =>
    have a := DFunLike.congr_fun (h x List.mem_cons_self) (L.prod inner_monomial_action)
    simp only [_root_.sub_apply, mul_apply_eq_comp, ih fun y m => h y (List.mem_cons_of_mem _ m), map_smul] at a
    simp only [List.prod_cons, mul_apply_eq_comp, List.length_cons, Nat.cast_succ, add_smul, one_smul]
    exact sub_eq_iff_eq_add'.1 a
theorem transcendence_basis_specialization_step (L : List (V →L[ℂ] V)) (h : ∀ x ∈ L, x * K + K * x = 0) (h0 : K inner_monomial_action = 0 ∨ K ∈ L) : K (L.prod inner_monomial_action) = 0 := by
  induction L with
  | nil => simpa using h0
  | cons x L ih =>
    by_cases a : K = x
    · subst a
      exact self (h K List.mem_cons_self) _
    · exact map_coefficients_of_algebra_compatibility (h x List.mem_cons_self) (ih (fun y m => h y (List.mem_cons_of_mem _ m)) (h0.imp_right fun m => (List.mem_cons.1 m).resolve_left a))
theorem kernel_vector_eq_smul_monomial (c : PermutationTripleEncoding e inner_monomial_action) (a : operator_map_compatibility e inner_monomial_action D id) {v : V} (h : D v = 0) : ∃ s : ℂ, v = s • inner_monomial_action := by
  obtain ⟨H, hH⟩ : ∃ H : Module.End ℂ V, ∀ u, H u = D u := ⟨D, fun _ => rfl⟩
  have key : ∀ ξ (k : ℕ), H.eigenspace k ≤ (⨆ k : ℕ, H.eigenspace (k + 1 : ℕ)).comap (e ξ : V →ₗ[ℂ] V) := fun ξ k u m => by
    refine Submodule.mem_iSup_of_mem k ?_
    rw [Module.End.mem_eigenspace_iff, hH] at *
    have := DFunLike.congr_fun (a.2 ξ) u
    simp only [_root_.sub_apply, mul_apply_eq_comp, m, map_smul, id] at this
    rw [Nat.cast_succ, add_smul, one_smul]
    exact sub_eq_iff_eq_add'.1 this
  have top := c ((ℂ ∙ inner_monomial_action) ⊔ ⨆ k : ℕ, H.eigenspace (k + 1 : ℕ)) (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)) fun ξ u m =>
    Submodule.mem_sup_right (sup_le ((Submodule.span_singleton_le_iff_mem _ _).2 (key ξ 0 (by simp [hH, a.1]))) (iSup_le fun k => key ξ _) m)
  obtain ⟨_, m, w, m', rfl⟩ := Submodule.mem_sup.1 (top.ge (Submodule.mem_top (x := v)))
  obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.1 m
  refine ⟨s, add_eq_left.2 (Submodule.disjoint_def.1 (H.eigenspaces_iSupIndep 0) w (by simpa [hH, a.1] using h) ?_)⟩
  exact (iSup_le fun k => le_iSup₂_of_le (f := fun μ (_ : μ ≠ 0) => H.eigenspace μ) ((k + 1 : ℕ) : ℂ) (Nat.cast_ne_zero.2 k.succ_ne_zero) le_rfl : _ ≤ _) m'
theorem exists_branched_fibers_and_pullback {a a' b' : ι → V →L[ℂ] V} (v : ∀ u, (∀ j, a' j u = 0) → (∀ j, b' j u = 0) → ∃ s : ℂ, u = s • inner_monomial_action) (h1 : ∀ j, a j * a' j + a' j * a j = 1)
    (h2 : ∀ j k, j ≠ k → a' j * a k + a k * a' j = 0) (h3 : ∀ j k, a' j * a' k + a' k * a' j = 0) (h4 : ∀ j k, a' j * b' k + b' k * a' j = 0)
    (L : List ι) (n : L.Nodup) : ∀ u, (∀ j ∈ L, a j u = 0) → (∀ j ∉ L, a' j u = 0) → (∀ j, b' j u = 0) → ∃ s : ℂ, u = s • (L.map a).prod inner_monomial_action := by
  induction L with
  | nil => exact fun u _ x y => v u (fun j => x j List.not_mem_nil) y
  | cons j L ih =>
    intro u x y z
    obtain ⟨n1, power_growth_estimate_of_le_pow⟩ := List.nodup_cons.1 n
    obtain ⟨s, hs⟩ := ih power_growth_estimate_of_le_pow (a' j u) (fun k m => map_coefficients_of_algebra_compatibility (h2 j k fun q => n1 (q ▸ m)) (x k (List.mem_cons_of_mem _ m))) (fun k m => by
      by_cases q : k = j
      · exact q ▸ self (h3 k k) u
      · exact map_coefficients_of_algebra_compatibility (h3 j k) (y k fun r => (List.mem_cons.1 r).elim q m)) fun k => map_coefficients_of_algebra_compatibility (h4 j k) (z k)
    exact ⟨s, by simpa [x j List.mem_cons_self, hs] using (DFunLike.congr_fun (h1 j) u).symm⟩

def period_map_absolute_value_bound (q : V →L⋆[ℂ] V →L[ℂ] ℂ) (X Y : V →L[ℂ] V) : Prop := ∀ u v, q (X u) v = q u (Y v)
variable {q : V →L⋆[ℂ] V →L[ℂ] ℂ} {X X' Y Y' : V →L[ℂ] V}
theorem period_map_absolute_value_bound.mul (a : period_map_absolute_value_bound q X Y) (b : period_map_absolute_value_bound q X' Y') : period_map_absolute_value_bound q (X * X') (Y' * Y) := fun u v => (a _ v).trans (b u _)
theorem period_map_absolute_value_bound.fg_adjoin_and_is_transcendence_basis (a : period_map_absolute_value_bound q X Y) (b : period_map_absolute_value_bound q X' Y') : period_map_absolute_value_bound q (X - X') (Y - Y') := fun u v => by simp [a u v, b u v]
theorem period_map_absolute_value_bound.pol_100 [Fintype ι] {X Y : ι → V →L[ℂ] V} (a : ∀ j, period_map_absolute_value_bound q (X j) (Y j)) : period_map_absolute_value_bound q (∑ j, X j) (∑ j, Y j) := fun u v => by simp [fun j => a j u v]
theorem period_map_absolute_value_bound.mat_110 (a : period_map_absolute_value_bound q X X) (b : period_map_absolute_value_bound q Y Y) : period_map_absolute_value_bound q ((1 / 2 : ℂ) • (X - I • Y)) ((1 / 2 : ℂ) • (X + I • Y)) ∧
    period_map_absolute_value_bound q ((1 / 2 : ℂ) • (X + I • Y)) ((1 / 2 : ℂ) • (X - I • Y)) := by
  constructor <;> intro u v <;> simp [a u v, b u v, map_ofNat, sub_eq_add_neg]

variable {n : ℕ} (ξ : (Fin n → ℂ) →L[ℝ] ℂ) (w : Fin n → ℂ)
def InseparableResidueComparison (s : ℂ) : (Fin n → ℂ) →L[ℝ] ℂ := (1 / 2 : ℂ) • (ξ + s • ξ ∘L (I • ContinuousLinearMap.id ℝ _))
theorem residue_comparison_apply (s : ℂ) : InseparableResidueComparison ξ s w = 1 / 2 * (ξ w + s * ξ (I • w)) := rfl
theorem ima_100 : I • I • w = -w := by rw [smul_smul, I_mul_I, neg_one_smul]
theorem cont_diff_at_smul_fderiv_apply (c : ℂ) : ξ (c • w) = c.re * ξ w + c.im * ξ (I • w) := by
  have : c • w = c.re • w + c.im • I • w := funext fun j => by
    simp only [Pi.add_apply, Pi.smul_apply, real_smul, smul_eq_mul]
    linear_combination -(re_add_im c) * w j
  rw [this, map_add, map_smul, map_smul, real_smul, real_smul]
theorem components_smul_imaginary_unit : InseparableResidueComparison ξ (-I) (I • w) = I * InseparableResidueComparison ξ (-I) w ∧ InseparableResidueComparison ξ I (I • w) = -I * InseparableResidueComparison ξ I w := by
  simp only [residue_comparison_apply, ima_100, map_neg]
  constructor <;> linear_combination 1 / 2 * ξ (I • w) * I_mul_I
theorem exists_approx_of_decomposition_invariant : ∑ j, InseparableResidueComparison ξ (-I) (Pi.single j 1) * w j = InseparableResidueComparison ξ (-I) w ∧ ∑ j, InseparableResidueComparison ξ I (Pi.single j 1) * starRingEnd ℂ (w j) = InseparableResidueComparison ξ I w := by
  constructor <;> conv_rhs => rw [pi_eq_sum_univ' w, map_sum]
  all_goals refine Finset.sum_congr rfl fun j _ => ?_
  · rw [cont_diff_at_smul_fderiv_apply, (components_smul_imaginary_unit _ _).1]
    linear_combination -(re_add_im (w j)) * InseparableResidueComparison ξ (-I) (Pi.single j 1)
  · rw [cont_diff_at_smul_fderiv_apply, (components_smul_imaginary_unit _ _).2, ← re_add_im (starRingEnd ℂ (w j)), conj_re, conj_im, ofReal_neg]
    ring

theorem coordinate_derivation_eq_component (j : Fin n) : derivation_eq_on_transcendence_basis j w = w j := rfl
theorem matrix_action_eq_conjugation : exists_alg_equiv_of_fixed_values ξ w = starRingEnd ℂ (ξ w) := rfl
theorem antilinear_part_mul_i (X : E n →L[ℝ] E n) : dist_le_of_approximates_linear X (I • w) = -(I • dist_le_of_approximates_linear X w) := by
  show (1 / 2 : ℝ) • (X (I • w) + I • X (I • I • w)) = -(I • (1 / 2 : ℝ) • (X w + I • X (I • w)))
  rw [ima_100, map_neg, smul_comm I, smul_add I, ima_100, ← smul_neg, smul_neg I]
  congr 1
  abel
theorem complex_coordinate_components (j : Fin n) : InseparableResidueComparison (derivation_eq_on_transcendence_basis j) (-I) w = w j ∧ InseparableResidueComparison (derivation_eq_on_transcendence_basis j) I w = 0 ∧ InseparableResidueComparison (exists_alg_equiv_of_fixed_values (derivation_eq_on_transcendence_basis j)) (-I) w = 0 ∧ InseparableResidueComparison (exists_alg_equiv_of_fixed_values (derivation_eq_on_transcendence_basis j)) I w = starRingEnd ℂ (w j) := by
  simp only [residue_comparison_apply, matrix_action_eq_conjugation, coordinate_derivation_eq_component, Pi.smul_apply, smul_eq_mul, map_mul, conj_I]
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination -1 / 2 * w j * I_mul_I
  · linear_combination 1 / 2 * w j * I_mul_I
  · linear_combination 1 / 2 * starRingEnd ℂ (w j) * I_mul_I
  · linear_combination -1 / 2 * starRingEnd ℂ (w j) * I_mul_I
variable (G : ExteriorOperatorData n V) (X : E n →L[ℝ] E n)
theorem complex_linear_part_formula : G.exists_uniform_adjoint_residual_bound w = (1 / 2 : ℂ) • (G.i w + -I • G.i (I • w)) := by rw [ExteriorOperatorData.exists_uniform_adjoint_residual_bound, neg_smul, sub_eq_add_neg]
theorem coordinate_evaluation_condition : operator_functional_compatibility G.e G.inner_monomial_action (G.i w) fun ξ => ξ w := ⟨G.vanish_at_distinguished_index w, fun ξ => G.embed_doubled_index ξ w⟩
theorem kronecker_mul_vec_apply_1 : operator_functional_compatibility G.e G.inner_monomial_action (G.exists_uniform_adjoint_residual_bound w) fun ξ => InseparableResidueComparison ξ (-I) w := complex_linear_part_formula w G ▸ (coordinate_evaluation_condition w G).exists_simultaneous_valuation_witness (coordinate_evaluation_condition _ G) _ _
theorem translation_monomial_action : operator_functional_compatibility G.e G.inner_monomial_action (G.translation_operator w) fun ξ => InseparableResidueComparison ξ I w := (coordinate_evaluation_condition w G).exists_simultaneous_valuation_witness (coordinate_evaluation_condition _ G) _ _
theorem adjoin_bound_of_polynomial_relation : operator_map_compatibility G.e G.inner_monomial_action (∑ j, G.e (derivation_eq_on_transcendence_basis j ∘L X) * G.a' j) fun ξ => InseparableResidueComparison ξ (-I) ∘L X :=
  (operator_map_compatibility.pol_100 fun j => (kronecker_mul_vec_apply_1 _ G).mul G.eval_product_coeff_relation _).congr fun ξ => ContinuousLinearMap.ext fun y => by
    rw [_root_.sum_apply]
    exact (exists_approx_of_decomposition_invariant ξ (X y)).1
theorem pulled_back_operator_condition : operator_map_compatibility G.e G.inner_monomial_action (∑ j, G.e (exists_alg_equiv_of_fixed_values (derivation_eq_on_transcendence_basis j) ∘L X) * G.b' j) fun ξ => InseparableResidueComparison ξ I ∘L X :=
  (operator_map_compatibility.pol_100 fun j => (translation_monomial_action _ G).mul G.eval_product_coeff_relation _).congr fun ξ => ContinuousLinearMap.ext fun y => by
    rw [_root_.sum_apply]
    exact (exists_approx_of_decomposition_invariant ξ (X y)).2
theorem exists_continuous_polynomial_divided_difference : operator_map_compatibility G.e G.inner_monomial_action (G.aev_100 X) fun ξ => ξ ∘L X := by
  rw [ExteriorOperatorData.aev_100, Finset.sum_add_distrib]
  refine ((adjoin_bound_of_polynomial_relation G X).add (pulled_back_operator_condition G X)).congr fun ξ => ContinuousLinearMap.ext fun y => ?_
  show InseparableResidueComparison ξ (-I) (X y) + InseparableResidueComparison ξ I (X y) = ξ (X y)
  simp only [residue_comparison_apply]
  ring
theorem integral_exponent_matrix : operator_map_compatibility G.e G.inner_monomial_action G.N fun ξ => -I • ξ ∘L coordinate_relation_set n := by
  rw [ExteriorOperatorData.N, Finset.sum_sub_distrib, sub_eq_add_neg]
  refine ((adjoin_bound_of_polynomial_relation G (.id ℝ _)).add (pulled_back_operator_condition G (.id ℝ _)).exi_106).congr fun ξ => ContinuousLinearMap.ext fun y => ?_
  show InseparableResidueComparison ξ (-I) y + -InseparableResidueComparison ξ I y = -I * ξ (I • y)
  simp only [residue_comparison_apply]
  ring
theorem residue_comparison_coordinate_transform : InseparableResidueComparison (-I • ξ ∘L coordinate_relation_set n) (-I) w = InseparableResidueComparison ξ (-I) w ∧ InseparableResidueComparison (-I • ξ ∘L coordinate_relation_set n) I w = -InseparableResidueComparison ξ I w := by
  have : ∀ y, (-I • ξ ∘L coordinate_relation_set n) y = -I * ξ (I • y) := fun _ => rfl
  simp only [residue_comparison_apply, this, ima_100, map_neg]
  constructor
  · linear_combination -1 / 2 * ξ w * I_mul_I
  · linear_combination 1 / 2 * ξ w * I_mul_I
theorem height_eq_of_range_eq : G.h = G.aev_100 (.id ℝ _) - (n : ℂ) • 1 := by
  rw [ExteriorOperatorData.h, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, Nat.cast_smul_eq_nsmul]
  rfl
theorem commutator_eq_generator (j : Fin n) : G.N * G.a j - G.a j * G.N = G.a j := ((integral_exponent_matrix G).2 _).trans (congrArg G.e (ContinuousLinearMap.ext fun y => by
  show -I * (I * y j) = y j
  linear_combination -y j * I_mul_I))
theorem ScaleDominates (j : Fin n) : G.N * G.b j - G.b j * G.N = (-1 : ℂ) • G.b j := ((integral_exponent_matrix G).2 _).trans ((congrArg G.e (ContinuousLinearMap.ext fun y => by
  show -I * starRingEnd ℂ (I * y j) = -1 * starRingEnd ℂ (y j)
  rw [map_mul, conj_I]
  linear_combination starRingEnd ℂ (y j) * I_mul_I)).trans (map_smul _ _ _))
theorem directional_valuation_bounds (j : Fin n) : G.a j * G.a' j + G.a' j * G.a j = 1 := ((kronecker_mul_vec_apply_1 _ G).2 _).trans (by simp [(complex_coordinate_components _ j).1])
theorem map_polynomial_family_comp (j : Fin n) : G.b j * G.b' j + G.b' j * G.b j = 1 := ((translation_monomial_action _ G).2 _).trans (by simp [(complex_coordinate_components _ j).2.2.2])
theorem coordinate_lift_mul_vec : period_map_absolute_value_bound G.q (G.exists_uniform_adjoint_residual_bound w) (G.translation_operator w) ∧ period_map_absolute_value_bound G.q (G.translation_operator w) (G.exists_uniform_adjoint_residual_bound w) := period_map_absolute_value_bound.mat_110 (G.real_coordinate _) (G.real_coordinate _)
end ProjectiveVarieties_1.centralizes_rational_vector.assemble_complex_blocks

namespace ProjectiveVarieties_1.centralizes_rational_vector
open assemble_complex_blocks
theorem smooth_of_continuous_differential : smooth_map_condition → smooth_antirepresentation_and_pullback_laws → adjoint_commutator_identity := by
  intro opposite_eigenvalues_mul_eq_one _ n V _ _ _ G
  have c : PermutationTripleEncoding G.e G.inner_monomial_action := G.cyc
  have d1 := exists_continuous_polynomial_divided_difference G (.id ℝ _)
  have mem : ∀ {p : (V →L[ℂ] V) → Prop}, (∀ j, p (G.a j)) → ∀ x ∈ List.ofFn fun j => G.e (derivation_eq_on_transcendence_basis j), p x := fun h => List.forall_mem_ofFn_iff.2 h
  refine ⟨fun ξ w => ⟨((kronecker_mul_vec_apply_1 w G).2 ξ).trans (by simp only [residue_comparison_apply, neg_mul, ← sub_eq_add_neg]), (translation_monomial_action w G).2 ξ, (coordinate_lift_mul_vec w G).1,
      (kronecker_mul_vec_apply_1 w G).ext c (operator_functional_compatibility.pol_100 (fun j => kronecker_mul_vec_apply_1 _ G) w) fun ξ => (exists_approx_of_decomposition_invariant ξ w).1.symm⟩, fun X => (exists_continuous_polynomial_divided_difference G X).2, fun X => (exists_continuous_polynomial_divided_difference G X).1,
    fun A X X' h => ⟨linear_differential_operator_identity c (exists_continuous_polynomial_divided_difference G X) (exists_continuous_polynomial_divided_difference G X') (G.fixed_point_1 A) (G.gamma_intertwines A) fun ξ => congrArg (ξ ∘L ·) h, fun l => ?_⟩,
    (integral_exponent_matrix G).ext c ((exists_continuous_polynomial_divided_difference G _).smul _) fun _ => rfl, height_eq_of_range_eq G, fun j => ?_, ?_, ?_, ?_,
    fun j => ⟨transcendence_basis_specialization_step _ (mem fun k => G.eval_product_coeff_relation _ _) (.inr (List.mem_ofFn.2 ⟨j, rfl⟩)), transcendence_basis_specialization_step _ (mem fun k => ((translation_monomial_action _ G).2 _).trans (by simp [(complex_coordinate_components _ k).2.1])) (.inl (translation_monomial_action _ G).1)⟩,
    fun u h => ?_, fun X => ⟨((integral_exponent_matrix G).exists_simple_lie_retract (adjoin_bound_of_polynomial_relation G _)).ext c ((adjoin_bound_of_polynomial_relation G _).smul _) fun ξ => ContinuousLinearMap.ext fun y => ?_, ?_,
      ((exists_continuous_polynomial_divided_difference G _).smul _).ext c (((adjoin_bound_of_polynomial_relation G _).add (pulled_back_operator_condition G _).exi_106).smul _) fun ξ => ContinuousLinearMap.ext fun y => ?_⟩⟩
  · have a : ∀ y, dist_le_of_approximates_linear X (A y) = A (dist_le_of_approximates_linear X' y) := DFunLike.congr_fun
      ((((opposite_eigenvalues_mul_eq_one n).1 A l).2.2.2.1 X).2.symm.trans ((congrArg dist_le_of_approximates_linear h).trans (((opposite_eigenvalues_mul_eq_one n).1 A l).2.2.2.1 X').1))
    have b : ∀ (ξ : E n →L[ℝ] ℂ) s, (InseparableResidueComparison ξ s ∘L dist_le_of_approximates_linear X) ∘L A = InseparableResidueComparison (ξ ∘L A) s ∘L dist_le_of_approximates_linear X' := fun ξ s => ContinuousLinearMap.ext fun y => by
      simp only [ContinuousLinearMap.comp_apply, residue_comparison_apply, a, l (dist_le_of_approximates_linear X' y)]
    exact ⟨linear_differential_operator_identity c (adjoin_bound_of_polynomial_relation G _) (adjoin_bound_of_polynomial_relation G _) (G.fixed_point_1 A) (G.gamma_intertwines A) fun ξ => b ξ _,
      linear_differential_operator_identity c (pulled_back_operator_condition G _).exi_106 (pulled_back_operator_condition G _).exi_106 (G.fixed_point_1 A) (G.gamma_intertwines A) fun ξ => (ContinuousLinearMap.neg_comp _ _).trans (congrArg Neg.neg (b ξ I))⟩
  · rw [height_eq_of_range_eq]
    exact ⟨(commutator_eq_generator G j).trans (one_smul _ _).symm, ScaleDominates G j, (kronecker_mul_vec_apply_1 _ G).wt c (integral_exponent_matrix G) _ fun ξ => by simp [(residue_comparison_coordinate_transform ξ _).1, -neg_smul],
      (translation_monomial_action _ G).wt c (integral_exponent_matrix G) _ fun ξ => by simp [(residue_comparison_coordinate_transform ξ _).2, -neg_smul], valuation_of_directional_difference ((d1.2 _).trans (one_smul _ _).symm) _, valuation_of_directional_difference ((d1.2 _).trans (one_smul _ _).symm) _,
      valuation_of_directional_difference ((kronecker_mul_vec_apply_1 _ G).wt c d1 _ fun ξ => by simp) _, valuation_of_directional_difference ((translation_monomial_action _ G).wt c d1 _ fun ξ => by simp) _⟩
  · refine period_map_absolute_value_bound.pol_100 fun j => ?_
    have e : G.a j * G.a' j - G.b j * G.b' j = G.b' j * G.b j - G.a' j * G.e (exists_alg_equiv_of_fixed_values (exists_alg_equiv_of_fixed_values (derivation_eq_on_transcendence_basis j))) := by
      rw [show exists_alg_equiv_of_fixed_values (exists_alg_equiv_of_fixed_values (derivation_eq_on_transcendence_basis j)) = derivation_eq_on_transcendence_basis j from ContinuousLinearMap.ext fun y => conj_conj _, eq_sub_of_add_eq (directional_valuation_bounds G j), eq_sub_of_add_eq (map_polynomial_family_comp G j)]
      exact sub_sub_sub_cancel_left _ _ _
    have := (period_map_absolute_value_bound.mul (G.matrix_intertwines_complexification (derivation_eq_on_transcendence_basis j)) (coordinate_lift_mul_vec (Pi.single j 1) G).1).fg_adjoin_and_is_transcendence_basis (period_map_absolute_value_bound.mul (G.matrix_intertwines_complexification (exists_alg_equiv_of_fixed_values (derivation_eq_on_transcendence_basis j))) (coordinate_lift_mul_vec (Pi.single j 1) G).2)
    exact fun u v => (this u v).trans (congrArg (fun Z : V →L[ℂ] V => G.q u (Z v)) e.symm)
  · exact (ranked_value_space_of_polynomial_relations (integral_exponent_matrix G).1 _ (mem (commutator_eq_generator G))).trans (by rw [List.length_ofFn]; rfl)
  · rw [height_eq_of_range_eq]
    exact sub_eq_zero.2 ((ranked_value_space_of_polynomial_relations d1.1 _ (mem fun j => d1.2 _)).trans (by rw [List.length_ofFn]; rfl))
  · rw [ExteriorOperatorData.top, List.ofFn_eq_map]
    refine exists_branched_fibers_and_pullback (a := G.a) (a' := G.a') (b' := G.b') (fun u x y => kernel_vector_eq_smul_monomial c d1 (by simp [ExteriorOperatorData.aev_100, x, y])) (directional_valuation_bounds G)
      (fun j k m => (add_comm _ _).trans (((kronecker_mul_vec_apply_1 _ G).2 _).trans (by simp [(complex_coordinate_components _ k).1, m.symm]))) (fun j k => ?_) (fun j k => ?_) _ (List.nodup_finRange n) u
      (fun j _ => (h j).1) (fun j m => (m (List.mem_finRange j)).elim) fun j => (h j).2
    all_goals
      simp only [ExteriorOperatorData.a', complex_linear_part_formula]
      exact ac (G.ii _ _) (G.ii _ _) (G.ii _ _) (G.ii _ _) _ _ _ _
  · show -I * InseparableResidueComparison ξ (-I) (dist_le_of_approximates_linear X (I • y)) - InseparableResidueComparison (-I • ξ ∘L coordinate_relation_set n) (-I) (dist_le_of_approximates_linear X y) = -2 * InseparableResidueComparison ξ (-I) (dist_le_of_approximates_linear X y)
    rw [antilinear_part_mul_i, map_neg, (components_smul_imaginary_unit _ _).1, (residue_comparison_coordinate_transform _ _).1]
    linear_combination InseparableResidueComparison ξ (-I) (dist_le_of_approximates_linear X y) * I_mul_I
  · rw [ExteriorOperatorData.section_operator, ← Finset.sum_neg_distrib]
    refine period_map_absolute_value_bound.pol_100 fun j => ?_
    have e : G.b' j * G.e (exists_alg_equiv_of_fixed_values (derivation_eq_on_transcendence_basis j) ∘L dist_le_of_approximates_linear X) = -(G.e (exists_alg_equiv_of_fixed_values (derivation_eq_on_transcendence_basis j) ∘L dist_le_of_approximates_linear X) * G.b' j) := eq_neg_of_add_eq_zero_right (((translation_monomial_action _ G).2 _).trans (by
      have := (complex_coordinate_components (dist_le_of_approximates_linear X (Pi.single j 1)) j).2.2.1
      simp only [residue_comparison_apply, ContinuousLinearMap.comp_apply, antilinear_part_mul_i, map_neg, mul_neg, neg_mul] at this ⊢
      rw [this, zero_smul]))
    exact e ▸ period_map_absolute_value_bound.mul (G.matrix_intertwines_complexification (derivation_eq_on_transcendence_basis j ∘L dist_le_of_approximates_linear X)) (coordinate_lift_mul_vec (Pi.single j 1) G).1
  · show -I * ξ (I • X y - X (I • y)) = 2 * (InseparableResidueComparison ξ (-I) (dist_le_of_approximates_linear X y) + -InseparableResidueComparison ξ I (dist_le_of_approximates_linear X y))
    have : I • dist_le_of_approximates_linear X y = (1 / 2 : ℝ) • (I • X y - X (I • y)) := by
      show I • (1 / 2 : ℝ) • (X y + I • X (I • y)) = _
      rw [smul_comm, smul_add, ima_100, sub_eq_add_neg]
    simp only [residue_comparison_apply, this, map_smul, real_smul]
    push_cast
    ring
end ProjectiveVarieties_1.centralizes_rational_vector
