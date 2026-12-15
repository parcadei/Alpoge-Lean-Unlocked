module

public import P.ExistsBoundAfterMatrixMap_M03255
import P.WeightedProductLinearTests_M23617
import P.TendstoOfFlatValuationTransfer_M32961
import P.WeightedScaleMul_M15542

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Ari_102.FiniteConfigurations

variable {A B ι κ ι' κ' : Type} [Fintype A] [Fintype B] [Fintype ι] [Fintype κ] [Fintype ι']
  [Fintype κ'] (F : Flat)

theorem local_valuation_matrix_estimate {s R G : ℝ} (hG : 0 < G) (b : κ → Moc_101 A) (a : ι → Moc_101 A) (m : Matrix κ ι ℚ)
    (b' : κ' → Moc_101 B) (a' : ι' → Moc_101 B) (m' : Matrix κ' ι' ℚ) (hR : 0 ≤ R)
    (hb : ∀ k, (b k).inv_product_pos_and_le_inv_mul_pow ≤ R) (ha : ∀ i, (a i).inv_product_pos_and_le_inv_mul_pow ≤ R)
    (hb' : ∀ k, (b' k).inv_product_pos_and_le_inv_mul_pow ≤ R) (ha' : ∀ i, (a' i).inv_product_pos_and_le_inv_mul_pow ≤ R) [Nonempty A] [Nonempty B] :
    let P := (homogeneous_zero_of_linear_tests s (fun k : κ × κ' => (b k.1).mul (b' k.2))
      (fun i : ι × ι' => (a i.1).mul (a' i.2)) (Matrix.kroneckerMap (· * ·) m m')).ex F G
    let Q := (homogeneous_zero_of_linear_tests s b a m).ex F G * (homogeneous_zero_of_linear_tests s b' a' m').ex F G
    Q ≤ P ∧ P ≤ Q * Real.exp (7 * R *
      (Real.log (Fintype.card (ι × ι')) + Real.log (Fintype.card (κ × κ'))) / G) := by
  have n := Moc_101.norm_component_le_bound (A := A)
  have n' := Moc_101.norm_component_le_bound (A := B)
  refine ⟨FiniteMatrixConfigurations.homogeneous_test_kronecker F b a m b' a' m' hG, ?_⟩
  refine (FiniteMatrixConfigurations.homogeneous_product_bound F b a m b' a' m' hG hR (fun k l => (n _ l).trans (hb k))
    (fun i l => (n _ l).trans (ha i)) (fun k l => (n' _ l).trans (hb' k))
    (fun i l => (n' _ l).trans (ha' i))).trans ?_
  have := Real.pi_le_four
  gcongr
  · exact mul_nonneg (FiniteVariableFamily.ex_nonneg ..) (FiniteVariableFamily.ex_nonneg ..)
  · linarith

theorem trace_factor_mul (s G : ℝ) (t u : Moc_101 A) (t' u' : Moc_101 B) :
    (exi_114 s (t.mul t') (u.mul u')).ex F G = (exi_114 s t u).ex F G * (exi_114 s t' u').ex F G :=
  FiniteMatrixConfigurations.trace_factor_mul F s G t u t' u'
theorem homogeneous_ex_shift (s G c d : ℝ) (b : κ → Moc_101 A) (a : ι → Moc_101 A) (m : Matrix κ ι ℚ) :
    (homogeneous_zero_of_linear_tests s (fun k => (b k).up d) (fun i => (a i).up c) m).ex F G =
      Real.exp ((c + d) / G) * (homogeneous_zero_of_linear_tests s b a m).ex F G := by
  rw [matrix_ex_shift, add_comm]
theorem trace_bound_product_formula {P : Type} [Fintype P] [DecidableEq P] {A : P → Type} [∀ p, Fintype (A p)]
    (s G : ℝ) (t u : ∀ p, Moc_101 (A p)) :
    (exi_114 s (Moc_101.wei_100 t) (Moc_101.wei_100 u)).ex F G = ∏ p, (exi_114 s (t p) (u p)).ex F G :=
  FiniteMatrixConfigurations.trace_bound_product_formula F s G t u
theorem weighted_product_linear_tests {P : Type} [Fintype P] [DecidableEq P] (s : ℝ) {G : ℝ} (hG : 0 < G)
    (t : Moc_101 A) (a : ι → Moc_101 A) :
    (homogeneous_zero_of_linear_tests s (fun _ : Unit => t) a fun _ _ => 1).ex F G ^ Fintype.card P ≤
      (homogeneous_zero_of_linear_tests s (fun _ : Unit => Moc_101.wei_100 fun _ : P => t) (fun f : P → ι => Moc_101.wei_100 fun p => a (f p))
        fun _ _ => 1).ex F G :=
  FiniteMatrixConfigurations.weighted_product_linear_tests F hG t a
theorem trace_bound_shift_mul (s s' : ℝ) (t u : Moc_101 A) : (exi_114 (s + s') t u).labelled_configuration_relation
    ((exi_114 s (Moc_101.finite_family_of_curried_bounds A) u).mul ((exi_114 s' t (Moc_101.finite_family_of_curried_bounds A)).shift !₂[0, s])) :=
  FiniteMatrixConfigurations.trace_bound_shift_mul s s' t u

theorem trace_shift_relation (s : ℝ) (τ u : Moc_101 A) : (exi_114 s τ u).labelled_configuration_relation ((exi_114 s (Moc_101.finite_family_of_curried_bounds A) u).mul
    ((exi_114 0 τ (Moc_101.finite_family_of_curried_bounds A)).shift !₂[0, s])) := by
  simpa using trace_bound_shift_mul s 0 τ u

variable {S C R C' R' : Type} {𝒜 ℬ : S → Type} [∀ σ, Fintype (𝒜 σ)] [∀ σ, Fintype (ℬ σ)]
  {𝒰 : Filter S} [𝒰.NeBot] {s : ℝ} {u : C → ∀ σ, Moc_101 (𝒜 σ)} {t : R → ∀ σ, Moc_101 (𝒜 σ)}
  {u' : C' → ∀ σ, Moc_101 (ℬ σ)} {t' : R' → ∀ σ, Moc_101 (ℬ σ)}

theorem flat_valuation_transfer.mul (hs : 0 < s) {r : FinitelyGeneratedRelAlgClosedBase C R} {r' : FinitelyGeneratedRelAlgClosedBase C' R'} {r₂ : FinitelyGeneratedRelAlgClosedBase (C × C') (R × R')}
    (h : flat_valuation_transfer F 𝒰 s u t r) (h' : flat_valuation_transfer F 𝒰 s u' t' r')
    (h₂ : flat_valuation_transfer F 𝒰 s (fun c σ => (u c.1 σ).mul (u' c.2 σ)) (fun k σ => (t k.1 σ).mul (t' k.2 σ)) r₂)
    (hu : binary_lattice_criterion 𝒰 u) (ht : binary_lattice_criterion 𝒰 t) (hu' : binary_lattice_criterion 𝒰 u') (ht' : binary_lattice_criterion 𝒰 t')
    (hA : ∀ᶠ σ in 𝒰, Nonempty (𝒜 σ) ∧ Nonempty (ℬ σ))
    (b : κ → Tag R) (a : ι → Tag C) (m : Matrix κ ι ℚ) (b' : κ' → Tag R') (a' : ι' → Tag C')
    (m' : Matrix κ' ι' ℚ) :
    r₂.N (fun k : κ × κ' => (b k.1).mul (b' k.2)) (fun i : ι × ι' => (a i.1).mul (a' i.2))
      (Matrix.kroneckerMap (· * ·) m m') = r.N b a m * r'.N b' a' m' := by
  obtain ⟨ρ, hρ, h0, h_loc_20264, h_loc_15463⟩ := FiniteMatrixFamilies.exists_vanishing_coordinate_bound hu ht (fun i => (a i).c) (b · |>.c)
  obtain ⟨ρ', h_loc_17569, h_loc_23187, h_loc_7930, h_arg_11598⟩ :=
    FiniteMatrixFamilies.exists_vanishing_coordinate_bound hu' ht' (fun i => (a' i).c) (b' · |>.c)
  have l₂ := h₂ (fun k : κ × κ' => (b k.1).mul (b' k.2)) (fun i : ι × ι' => (a i.1).mul (a' i.2))
    (Matrix.kroneckerMap (· * ·) m m')
  simp only [Tag.mul, mul_add, neg_add, ← MatrixRepresentation.up_mul_up] at l₂
  rw [← NNReal.coe_inj, NNReal.coe_mul]
  have l := (h b a m).mul (h' b' a' m')
  refine le_antisymm (le_of_tendsto_of_tendsto l₂ (FiniteMatrixFamilies.tendsto_mul_exp_small (s := s) l
    (hρ.add h_loc_17569 |>.trans (by simp)) (Real.log (Fintype.card (ι × ι')) +
      Real.log (Fintype.card (κ × κ')))) ?_) (le_of_tendsto_of_tendsto l l₂ ?_) <;>
    filter_upwards [hA] with σ ⟨_, _⟩
  · exact FiniteMatrixConfigurations.homogeneous_product_bound F (fun k => (t (b k).c σ).up (-(s * (b k).h)))
      (fun i => (u (a i).c σ).up (s * (a i).h)) m (fun k => (t' (b' k).c σ).up (-(s * (b' k).h)))
      (fun i => (u' (a' i).c σ).up (s * (a' i).h)) m' hs (add_nonneg (h0 σ) (h_loc_23187 σ))
      (fun k l => (h_loc_15463 σ k l).trans (le_add_of_nonneg_right (h_loc_23187 σ)))
      (fun i l => (h_loc_20264 σ i l).trans (le_add_of_nonneg_right (h_loc_23187 σ)))
      (fun k l => (h_arg_11598 σ k l).trans (le_add_of_nonneg_left (h0 σ)))
      (fun i l => (h_loc_7930 σ i l).trans (le_add_of_nonneg_left (h0 σ)))
  · exact FiniteMatrixConfigurations.homogeneous_test_kronecker F (fun k => (t (b k).c σ).up (-(s * (b k).h)))
      (fun i => (u (a i).c σ).up (s * (a i).h)) m (fun k => (t' (b' k).c σ).up (-(s * (b' k).h)))
      (fun i => (u' (a' i).c σ).up (s * (a' i).h)) m' hs

private theorem flat_valuation_transfer.eventually_exists_small_nonzero_family (hs : 0 < s) {r : FinitelyGeneratedRelAlgClosedBase C R} (h : flat_valuation_transfer F 𝒰 s u t r) {τ t₀ : R}
    {ρ : S → ℝ} (hρ : Tendsto ρ 𝒰 (𝓝 0)) (h0 : ∀ σ, 0 ≤ ρ σ)
    (hY : ∀ᶠ σ in 𝒰, ∃ Y : FiniteVariableFamily, Y.T ≠ 0 ∧ Y.is_analytic_over_of_involution_preserving F ≤ 0 ∧ (∀ v, ‖Y.y v‖ ≤ ρ σ) ∧
      (t τ σ).labelled_configuration_relation (FiniteMatrixConfigurations.extend_valuation_transfer (t t₀ σ) Y)) : r.regular_parameter_condition τ t₀ := by
  intro ι κ _ _ b a m c
  have e : ∀ (x : R) σ, (fun o : Option κ => (t (o.elim ⟨x, c⟩ b).c σ).up
      (-(s * (o.elim ⟨x, c⟩ b).h))) =
      fun o => o.elim ((t x σ).up (-(s * c))) fun k => (t (b k).c σ).up (-(s * (b k).h)) := by
    intro x σ; funext o; cases o <;> rfl
  have l := h (fun o => o.elim ⟨τ, c⟩ b) a m
  have l₀ := FiniteMatrixFamilies.tendsto_mul_exp_small (s := s) (h (fun o => o.elim ⟨t₀, c⟩ b) a m) hρ
    (Real.log 2)
  simp only [e] at l l₀
  refine NNReal.coe_le_coe.1 (le_of_tendsto_of_tendsto l l₀ ?_)
  filter_upwards [hY] with σ ⟨Y, hT, wed_100, hy, hi⟩
  refine (FiniteMatrixConfigurations.homogeneous_linear_tests_congr F hi hT (h0 σ) hy hs _ _ _ m).trans
    (mul_le_mul_of_nonneg_right (FiniteVariableFamily.labelled_configuration_relation.ex_le_exp_mul F (matrix_configuration_congr (fun o => ?_) (fun _ => .exists_root_reflection_matrix _) m)
      hs) (by positivity))
  exact o.rec ((Moc_101.labelled_configuration_relation.exists_root_reflection_matrix _).up (by linarith)) fun _ => .exists_root_reflection_matrix _

omit [𝒰.NeBot] in
private theorem eventually_exists_bounded_labelled_family {τ t₀ : R} (h₀ : ∀ᶠ σ in 𝒰, (Moc_101.finite_family_of_curried_bounds _).labelled_configuration_relation (t t₀ σ))
    (hg : ∀ᶠ σ in 𝒰, (t τ σ).local_exponent_sum_sub_correction F ≤ 0) : ∀ᶠ σ in 𝒰, ∃ Y : FiniteVariableFamily, Y.T ≠ 0 ∧ Y.is_analytic_over_of_involution_preserving F ≤ 0 ∧
      (∀ v, ‖Y.y v‖ ≤ (t τ σ).inv_product_pos_and_le_inv_mul_pow) ∧ (t τ σ).labelled_configuration_relation (FiniteMatrixConfigurations.extend_valuation_transfer (t t₀ σ) Y) := by
  filter_upwards [h₀, hg] with σ h₁ h₂
  obtain ⟨Y, hT, wed_100, hy, hi⟩ :=
    FiniteMatrixConfigurations.exists_derivative_of_vanishing F (t τ σ) (Moc_101.valuation_cover_nonneg _) (Moc_101.norm_component_le_bound _)
  exact ⟨Y, hT, wed_100 ▸ h₂, hy, hi.trans (FiniteMatrixConfigurations.extend_valuation_transfer_congr h₁ Y)⟩

theorem flat_valuation_transfer.relation_of_eventually_weight_nonpos (hs : 0 < s) {r : FinitelyGeneratedRelAlgClosedBase C R} (h : flat_valuation_transfer F 𝒰 s u t r) (ht : binary_lattice_criterion 𝒰 t)
    {τ t₀ : R} (h₀ : ∀ᶠ σ in 𝒰, (Moc_101.finite_family_of_curried_bounds _).labelled_configuration_relation (t t₀ σ))
    (hg : ∀ᶠ σ in 𝒰, (t τ σ).local_exponent_sum_sub_correction F ≤ 0) : r.regular_parameter_condition τ t₀ :=
  h.eventually_exists_small_nonzero_family F hs (ht τ) (fun _ => Moc_101.valuation_cover_nonneg _) (eventually_exists_bounded_labelled_family F h₀ hg)

theorem flat_valuation_transfer.product_transfer_left (hs : 0 < s) {finite_index_system_data : C → ∀ σ, Moc_101 (𝒜 σ × ℬ σ)} {r₂ : FinitelyGeneratedRelAlgClosedBase C (R × R')}
    (h : flat_valuation_transfer F 𝒰 s finite_index_system_data (fun k σ => (t k.1 σ).mul (t' k.2 σ)) r₂) (ht : binary_lattice_criterion 𝒰 t) {τ t₀ : R}
    (h₀ : ∀ᶠ σ in 𝒰, (Moc_101.finite_family_of_curried_bounds _).labelled_configuration_relation (t t₀ σ)) (hg : ∀ᶠ σ in 𝒰, (t τ σ).local_exponent_sum_sub_correction F ≤ 0)
    (k : R') : r₂.regular_parameter_condition (τ, k) (t₀, k) :=
  h.eventually_exists_small_nonzero_family F hs (ht τ) (fun _ => Moc_101.valuation_cover_nonneg _) <| (eventually_exists_bounded_labelled_family F h₀ hg).mono
    fun _ ⟨Y, hT, wed_100, hy, hi⟩ =>
      ⟨Y, hT, wed_100, hy, (hi.mul (.exists_root_reflection_matrix _)).trans (FiniteMatrixConfigurations.extend_mul_right_related _ _ _)⟩
theorem flat_valuation_transfer.product_transfer_right (hs : 0 < s) {finite_index_system_data : C → ∀ σ, Moc_101 (𝒜 σ × ℬ σ)} {r₂ : FinitelyGeneratedRelAlgClosedBase C (R × R')}
    (h : flat_valuation_transfer F 𝒰 s finite_index_system_data (fun k σ => (t k.1 σ).mul (t' k.2 σ)) r₂) (ht : binary_lattice_criterion 𝒰 t') {τ t₀ : R'}
    (h₀ : ∀ᶠ σ in 𝒰, (Moc_101.finite_family_of_curried_bounds _).labelled_configuration_relation (t' t₀ σ)) (hg : ∀ᶠ σ in 𝒰, (t' τ σ).local_exponent_sum_sub_correction F ≤ 0)
    (k : R) : r₂.regular_parameter_condition (k, τ) (k, t₀) :=
  h.eventually_exists_small_nonzero_family F hs (ht τ) (fun _ => Moc_101.valuation_cover_nonneg _) <| (eventually_exists_bounded_labelled_family F h₀ hg).mono
    fun _ ⟨Y, hT, wed_100, hy, hi⟩ =>
      ⟨Y, hT, wed_100, hy, ((Moc_101.labelled_configuration_relation.exists_root_reflection_matrix _).mul hi).trans (FiniteMatrixConfigurations.extend_mul_left_related _ _ _)⟩

theorem FilteredMatrixGauge.regular_parameter_condition.regular_pair_of_transpose_regular {r : FinitelyGeneratedRelAlgClosedBase C R} {u u₀ : C} (h : r.flat_condition_transpose.regular_parameter_condition u u₀) :
    r.regular_function_pair_condition u u₀ := by
  intro ι κ _ _ b a m c
  simpa only [MatrixRepresentation.transpose_transpose_norm] using MatrixRepresentation.regular_pair_transpose_1 h b a m c

end Ari_102.FiniteConfigurations
