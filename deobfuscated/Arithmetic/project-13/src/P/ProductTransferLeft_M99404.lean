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

variable {A B ι κ ι' κ' : Type} [Fintype A] [Fintype B] [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ'] (F : Flat)

private theorem mul_exp_pi_le {x R c G : ℝ} (hx : 0 ≤ x) (hR : 0 ≤ R) (hc : 0 ≤ c) (hG : 0 < G) :
    x * Real.exp (Real.pi * R * c / G) ≤ x * Real.exp (7 * R * c / G) := by
  have : Real.pi ≤ 7 := Real.pi_le_four.trans (by norm_num)
  gcongr

theorem local_valuation_matrix_estimate {s R G : ℝ} (hG : 0 < G) (b : κ → Moc_101 A) (a : ι → Moc_101 A) (m : Matrix κ ι ℚ) (b' : κ' → Moc_101 B)
    (a' : ι' → Moc_101 B) (m' : Matrix κ' ι' ℚ) (hR : 0 ≤ R) (hb : ∀ k, (b k).inv_product_pos_and_le_inv_mul_pow ≤ R) (ha : ∀ i, (a i).inv_product_pos_and_le_inv_mul_pow ≤ R)
    (hb' : ∀ k, (b' k).inv_product_pos_and_le_inv_mul_pow ≤ R) (ha' : ∀ i, (a' i).inv_product_pos_and_le_inv_mul_pow ≤ R) [Nonempty A] [Nonempty B] :
    let P := (homogeneous_zero_of_linear_tests s (fun k : κ × κ' => (b k.1).mul (b' k.2)) (fun i : ι × ι' => (a i.1).mul (a' i.2))
      (Matrix.kroneckerMap (· * ·) m m')).ex F G
    let Q := (homogeneous_zero_of_linear_tests s b a m).ex F G * (homogeneous_zero_of_linear_tests s b' a' m').ex F G
    Q ≤ P ∧ P ≤ Q * Real.exp (7 * R *
      (Real.log (Fintype.card (ι × ι')) + Real.log (Fintype.card (κ × κ'))) / G) :=
  ⟨FiniteMatrixConfigurations.homogeneous_test_kronecker F b a m b' a' m' hG, (FiniteMatrixConfigurations.homogeneous_product_bound F b a m b' a' m' hG hR
    (fun k l => ((b k).norm_component_le_bound l).trans (hb k)) (fun i l => ((a i).norm_component_le_bound l).trans (ha i))
    (fun k l => ((b' k).norm_component_le_bound l).trans (hb' k)) fun i l => ((a' i).norm_component_le_bound l).trans (ha' i)).trans
    (mul_exp_pi_le (mul_nonneg (FiniteVariableFamily.ex_nonneg ..) (FiniteVariableFamily.ex_nonneg ..)) hR
      (add_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _)) hG)⟩

theorem trace_factor_mul (s G : ℝ) (t u : Moc_101 A) (t' u' : Moc_101 B) :
    (exi_114 s (t.mul t') (u.mul u')).ex F G = (exi_114 s t u).ex F G * (exi_114 s t' u').ex F G :=
  FiniteMatrixConfigurations.trace_factor_mul F s G t u t' u'
theorem homogeneous_ex_shift (s G c d : ℝ) (b : κ → Moc_101 A) (a : ι → Moc_101 A) (m : Matrix κ ι ℚ) :
    (homogeneous_zero_of_linear_tests s (fun k => (b k).up d) (fun i => (a i).up c) m).ex F G =
      Real.exp ((c + d) / G) * (homogeneous_zero_of_linear_tests s b a m).ex F G := add_comm d c ▸ matrix_ex_shift F b a m d c
theorem trace_bound_product_formula {P : Type} [Fintype P] [DecidableEq P] {A : P → Type} [∀ p, Fintype (A p)] (s G : ℝ)
    (t u : ∀ p, Moc_101 (A p)) :
    (exi_114 s (Moc_101.wei_100 t) (Moc_101.wei_100 u)).ex F G = ∏ p, (exi_114 s (t p) (u p)).ex F G := FiniteMatrixConfigurations.trace_bound_product_formula F s G t u
theorem weighted_product_linear_tests {P : Type} [Fintype P] [DecidableEq P] (s : ℝ) {G : ℝ} (hG : 0 < G) (t : Moc_101 A)
    (a : ι → Moc_101 A) : (homogeneous_zero_of_linear_tests s (fun _ : Unit => t) a fun _ _ => 1).ex F G ^ Fintype.card P ≤
      (homogeneous_zero_of_linear_tests s (fun _ : Unit => Moc_101.wei_100 fun _ : P => t) (fun f : P → ι => Moc_101.wei_100 fun p => a (f p))
        fun _ _ => 1).ex F G := FiniteMatrixConfigurations.weighted_product_linear_tests F hG t a
theorem trace_bound_shift_mul (s s' : ℝ) (t u : Moc_101 A) :
    (exi_114 (s + s') t u).labelled_configuration_relation ((exi_114 s (Moc_101.finite_family_of_curried_bounds A) u).mul ((exi_114 s' t (Moc_101.finite_family_of_curried_bounds A)).shift !₂[0, s])) :=
  FiniteMatrixConfigurations.trace_bound_shift_mul s s' t u

theorem trace_shift_relation (s : ℝ) (τ u : Moc_101 A) : (exi_114 s τ u).labelled_configuration_relation ((exi_114 s (Moc_101.finite_family_of_curried_bounds A) u).mul
    ((exi_114 0 τ (Moc_101.finite_family_of_curried_bounds A)).shift !₂[0, s])) := by
  simpa only [add_zero] using trace_bound_shift_mul s 0 τ u

variable {S C R C' R' : Type} {𝒜 ℬ : S → Type} [∀ σ, Fintype (𝒜 σ)] [∀ σ, Fintype (ℬ σ)] {𝒰 : Filter S} [𝒰.NeBot]
  {s : ℝ} {u : C → ∀ σ, Moc_101 (𝒜 σ)} {t : R → ∀ σ, Moc_101 (𝒜 σ)} {u' : C' → ∀ σ, Moc_101 (ℬ σ)} {t' : R' → ∀ σ, Moc_101 (ℬ σ)}

theorem flat_valuation_transfer.mul (hs : 0 < s) {r : FinitelyGeneratedRelAlgClosedBase C R} {r' : FinitelyGeneratedRelAlgClosedBase C' R'} {r₂ : FinitelyGeneratedRelAlgClosedBase (C × C') (R × R')} (h : flat_valuation_transfer F 𝒰 s u t r)
    (h' : flat_valuation_transfer F 𝒰 s u' t' r')
    (h₂ : flat_valuation_transfer F 𝒰 s (fun c σ => (u c.1 σ).mul (u' c.2 σ)) (fun k σ => (t k.1 σ).mul (t' k.2 σ)) r₂)
    (hu : binary_lattice_criterion 𝒰 u) (ht : binary_lattice_criterion 𝒰 t) (hu' : binary_lattice_criterion 𝒰 u') (ht' : binary_lattice_criterion 𝒰 t')
    (hA : ∀ᶠ σ in 𝒰, Nonempty (𝒜 σ) ∧ Nonempty (ℬ σ))
    (b : κ → Tag R) (a : ι → Tag C) (m : Matrix κ ι ℚ) (b' : κ' → Tag R') (a' : ι' → Tag C') (m' : Matrix κ' ι' ℚ) :
    r₂.N (fun k : κ × κ' => (b k.1).mul (b' k.2)) (fun i : ι × ι' => (a i.1).mul (a' i.2))
      (Matrix.kroneckerMap (· * ·) m m') = r.N b a m * r'.N b' a' m' := by
  obtain ⟨ρ, hρ, h0, ha, hb⟩ := FiniteMatrixFamilies.exists_vanishing_coordinate_bound hu ht (fun i => (a i).c) fun k => (b k).c
  obtain ⟨ρ', h_loc_17569, h_loc_23187, ha', hb'⟩ := FiniteMatrixFamilies.exists_vanishing_coordinate_bound hu' ht' (fun i => (a' i).c) fun k => (b' k).c
  have hP := h₂ (fun k : κ × κ' => (b k.1).mul (b' k.2)) (fun i : ι × ι' => (a i.1).mul (a' i.2))
    (Matrix.kroneckerMap (· * ·) m m')
  simp only [Tag.mul, mul_add, neg_add, ← MatrixRepresentation.up_mul_up] at hP
  have hQ := (h b a m).mul (h' b' a' m')
  refine NNReal.coe_injective (le_antisymm ?_ ?_)
  · refine le_of_tendsto_of_tendsto hP (FiniteMatrixFamilies.tendsto_mul_exp_small (s := s) hQ (by simpa using hρ.add h_loc_17569)
      (Real.log (Fintype.card (ι × ι')) + Real.log (Fintype.card (κ × κ')))) ?_
    filter_upwards [hA] with σ ⟨_, _⟩
    exact FiniteMatrixConfigurations.homogeneous_product_bound F (fun k => (t (b k).c σ).up (-(s * (b k).h)))
      (fun i => (u (a i).c σ).up (s * (a i).h)) m (fun k => (t' (b' k).c σ).up (-(s * (b' k).h)))
      (fun i => (u' (a' i).c σ).up (s * (a' i).h)) m' hs (add_nonneg (h0 σ) (h_loc_23187 σ))
      (fun k l => (hb σ k l).trans (le_add_of_nonneg_right (h_loc_23187 σ)))
      (fun i l => (ha σ i l).trans (le_add_of_nonneg_right (h_loc_23187 σ)))
      (fun k l => (hb' σ k l).trans (le_add_of_nonneg_left (h0 σ)))
      fun i l => (ha' σ i l).trans (le_add_of_nonneg_left (h0 σ))
  · refine le_of_tendsto_of_tendsto hQ hP ?_
    filter_upwards [hA] with σ ⟨_, _⟩
    exact FiniteMatrixConfigurations.homogeneous_test_kronecker F _ _ m _ _ m' hs

private theorem flat_valuation_transfer.eventually_exists_small_nonzero_family (hs : 0 < s) {r : FinitelyGeneratedRelAlgClosedBase C R} (h : flat_valuation_transfer F 𝒰 s u t r) {τ t₀ : R} {ρ : S → ℝ}
    (hρ : Tendsto ρ 𝒰 (𝓝 0)) (h0 : ∀ σ, 0 ≤ ρ σ) (hY : ∀ᶠ σ in 𝒰, ∃ Y : FiniteVariableFamily, Y.T ≠ 0 ∧ Y.is_analytic_over_of_involution_preserving F ≤ 0 ∧
      (∀ v, ‖Y.y v‖ ≤ ρ σ) ∧ (t τ σ).labelled_configuration_relation (FiniteMatrixConfigurations.extend_valuation_transfer (t t₀ σ) Y)) : r.regular_parameter_condition τ t₀ := by
  intro ι κ _ _ b a m c
  have e (k : R) (σ) : (fun o : Option κ => (t (o.elim ⟨k, c⟩ b).c σ).up (-(s * (o.elim ⟨k, c⟩ b).h))) =
      fun o => o.elim ((t k σ).up (-(s * c))) fun k => (t (b k).c σ).up (-(s * (b k).h)) :=
    funext fun o => by cases o <;> rfl
  refine NNReal.coe_le_coe.1 (le_of_tendsto_of_tendsto (h _ a m)
    (FiniteMatrixFamilies.tendsto_mul_exp_small (s := s) (h _ a m) hρ (Real.log 2)) ?_)
  filter_upwards [hY] with σ ⟨Y, hY, wed_100, hq, hi⟩
  rw [e, e]
  refine (FiniteMatrixConfigurations.homogeneous_linear_tests_congr F hi hY (h0 σ) hq hs ..).trans (mul_le_mul_of_nonneg_right
    ((matrix_configuration_congr ?_ (fun _ => Moc_101.labelled_configuration_relation.exists_root_reflection_matrix _) m).ex_le_exp_mul F hs) (Real.exp_pos _).le)
  rintro (_ | k)
  exacts [(Moc_101.labelled_configuration_relation.exists_root_reflection_matrix _).up (add_le_of_nonpos_right wed_100), Moc_101.labelled_configuration_relation.exists_root_reflection_matrix _]

omit [𝒰.NeBot] in
private theorem eventually_exists_bounded_labelled_family {τ t₀ : R} (h₀ : ∀ᶠ σ in 𝒰, (Moc_101.finite_family_of_curried_bounds _).labelled_configuration_relation (t t₀ σ))
    (hg : ∀ᶠ σ in 𝒰, (t τ σ).local_exponent_sum_sub_correction F ≤ 0) : ∀ᶠ σ in 𝒰, ∃ Y : FiniteVariableFamily, Y.T ≠ 0 ∧ Y.is_analytic_over_of_involution_preserving F ≤ 0 ∧
      (∀ v, ‖Y.y v‖ ≤ (t τ σ).inv_product_pos_and_le_inv_mul_pow) ∧ (t τ σ).labelled_configuration_relation (FiniteMatrixConfigurations.extend_valuation_transfer (t t₀ σ) Y) := by
  filter_upwards [h₀, hg] with σ h₀ hg
  obtain ⟨Y, hY, wed_100, hq, h⟩ := FiniteMatrixConfigurations.exists_derivative_of_vanishing F (t τ σ) (t τ σ).valuation_cover_nonneg (t τ σ).norm_component_le_bound
  exact ⟨Y, hY, wed_100.trans_le hg, hq, h.trans (FiniteMatrixConfigurations.extend_valuation_transfer_congr h₀ Y)⟩

theorem flat_valuation_transfer.relation_of_eventually_weight_nonpos (hs : 0 < s) {r : FinitelyGeneratedRelAlgClosedBase C R} (h : flat_valuation_transfer F 𝒰 s u t r) (ht : binary_lattice_criterion 𝒰 t) {τ t₀ : R}
    (h₀ : ∀ᶠ σ in 𝒰, (Moc_101.finite_family_of_curried_bounds _).labelled_configuration_relation (t t₀ σ)) (hg : ∀ᶠ σ in 𝒰, (t τ σ).local_exponent_sum_sub_correction F ≤ 0) : r.regular_parameter_condition τ t₀ :=
  h.eventually_exists_small_nonzero_family F hs (ht τ) (fun σ => (t τ σ).valuation_cover_nonneg) (eventually_exists_bounded_labelled_family F h₀ hg)

theorem flat_valuation_transfer.product_transfer_left (hs : 0 < s) {finite_index_system_data : C → ∀ σ, Moc_101 (𝒜 σ × ℬ σ)} {r₂ : FinitelyGeneratedRelAlgClosedBase C (R × R')}
    (h : flat_valuation_transfer F 𝒰 s finite_index_system_data (fun k σ => (t k.1 σ).mul (t' k.2 σ)) r₂) (ht : binary_lattice_criterion 𝒰 t) {τ t₀ : R}
    (h₀ : ∀ᶠ σ in 𝒰, (Moc_101.finite_family_of_curried_bounds _).labelled_configuration_relation (t t₀ σ)) (hg : ∀ᶠ σ in 𝒰, (t τ σ).local_exponent_sum_sub_correction F ≤ 0) (k : R') :
    r₂.regular_parameter_condition (τ, k) (t₀, k) :=
  h.eventually_exists_small_nonzero_family F hs (ht τ) (fun σ => (t τ σ).valuation_cover_nonneg) ((eventually_exists_bounded_labelled_family F h₀ hg).mono
    fun _ ⟨Y, hY, wed_100, hq, hi⟩ => ⟨Y, hY, wed_100, hq, (hi.mul (Moc_101.labelled_configuration_relation.exists_root_reflection_matrix _)).trans (FiniteMatrixConfigurations.extend_mul_right_related ..)⟩)
theorem flat_valuation_transfer.product_transfer_right (hs : 0 < s) {finite_index_system_data : C → ∀ σ, Moc_101 (𝒜 σ × ℬ σ)} {r₂ : FinitelyGeneratedRelAlgClosedBase C (R × R')}
    (h : flat_valuation_transfer F 𝒰 s finite_index_system_data (fun k σ => (t k.1 σ).mul (t' k.2 σ)) r₂) (ht : binary_lattice_criterion 𝒰 t') {τ t₀ : R'}
    (h₀ : ∀ᶠ σ in 𝒰, (Moc_101.finite_family_of_curried_bounds _).labelled_configuration_relation (t' t₀ σ)) (hg : ∀ᶠ σ in 𝒰, (t' τ σ).local_exponent_sum_sub_correction F ≤ 0) (k : R) :
    r₂.regular_parameter_condition (k, τ) (k, t₀) :=
  h.eventually_exists_small_nonzero_family F hs (ht τ) (fun σ => (t' τ σ).valuation_cover_nonneg) ((eventually_exists_bounded_labelled_family F h₀ hg).mono
    fun _ ⟨Y, hY, wed_100, hq, hi⟩ => ⟨Y, hY, wed_100, hq, ((Moc_101.labelled_configuration_relation.exists_root_reflection_matrix _).mul hi).trans (FiniteMatrixConfigurations.extend_mul_left_related ..)⟩)

theorem FilteredMatrixGauge.regular_parameter_condition.regular_pair_of_transpose_regular {r : FinitelyGeneratedRelAlgClosedBase C R} {u u₀ : C} (h : r.flat_condition_transpose.regular_parameter_condition u u₀) : r.regular_function_pair_condition u u₀ := by
  intro ι κ _ _ b a m c
  simpa only [MatrixRepresentation.transpose_transpose_norm] using MatrixRepresentation.regular_pair_transpose_1 h b a m c

end Ari_102.FiniteConfigurations
