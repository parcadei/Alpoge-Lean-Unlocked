module

public import P.LogarithmicProductDecomposition_M58118
import P.JointLawExtensionBound_M05544
import P.BlockAngleWeightLeMax_M07535

@[expose] public section

open Finset
noncomputable section
namespace Ari_102.FiniteConfigurations.FiniteBlockFamilies
open Flat (half_support_integral)

def derivation_finset_prod (δ : ℝ) : double_block_equiv := !₂[-δ, 0]

def block_pair (δ : ℝ) : Fin 2 → double_block_equiv := ![derivation_finset_prod δ, derivation_finset_prod δ + !₂[0, 1]]

def evaluation_at_injective_places : Fin 2 → double_block_equiv := ![0, 0 + !₂[0, 1]]

private theorem negative_part_eq_add_four_smul : evaluation_at_injective_places = ![0, !₂[0, 1]] := by rw [evaluation_at_injective_places, zero_add]

private theorem block_pair_eq_matrix (δ : ℝ) : block_pair δ = ![!₂[-δ, 0], !₂[-δ, 1]] := by
  simp only [block_pair, derivation_finset_prod]
  congr 2
  ext i
  fin_cases i <;> simp

private theorem half_support_integral_sub_eq_1 {δ : ℝ} (hδ : 0 ≤ δ) : half_support_integral (Sum.elim evaluation_at_injective_places (block_pair δ)) - half_support_integral evaluation_at_injective_places = δ := by
  have h0 : (0 : double_block_equiv) = !₂[0, 0] := by
    ext i
    fin_cases i <;> simp
  have hr : Set.range (Sum.elim evaluation_at_injective_places (block_pair δ)) = Set.range ![!₂[-δ, 0], !₂[0, 0], !₂[-δ, 1], !₂[0, 1]] := by
    rw [Set.Sum.elim_range, negative_part_eq_add_four_smul, block_pair_eq_matrix, h0]
    ext p
    simp only [Matrix.range_cons, Matrix.range_empty, Set.mem_union, Set.mem_singleton_iff, Set.mem_empty_iff_false]
    tauto
  rw [half_support_integral_eq_of_range _ _ hr, half_support_integral_trapezoid (by linarith) (by linarith) zero_le_one, negative_part_eq_add_four_smul, half_support_integral_pair,
    dist_zero_left, FiniteIntegration_1.norm_eq_sqrt_sum_sq]
  simp
  ring

private theorem half_support_integral_gain {V : Type} [Fintype V] {δ : ℝ} (hδ : 0 ≤ δ) (y : V → double_block_equiv) {u v : V} (hu : y u = 0)
    (wed_100 : y v = 0 + !₂[0, 1]) (hy : ∀ w, 0 ≤ y w 0 ∧ 0 ≤ y w 1 ∧ y w 1 ≤ 1) :
    δ ≤ half_support_integral (Sum.elim y (block_pair δ)) - half_support_integral y := by
  have : Nonempty V := ⟨u⟩
  rw [zero_add] at wed_100
  conv_lhs => rw [← half_support_integral_sub_eq_1 hδ]
  simp only [half_support_integral_eq_range]
  refine FiniteIntegration_1.witt_lift_difference_le (FiniteIntegration_1.is_bounded_range_block _) (FiniteIntegration_1.is_bounded_range_block _) (FiniteIntegration_1.is_bounded_range_block _)
    (FiniteIntegration_1.is_bounded_range_block _) fun θ => ?_
  have hmono : ultrametric_theta_torsion_criterion (Set.range y) θ ≤ ultrametric_theta_torsion_criterion (Set.range (Sum.elim y (block_pair δ))) θ :=
    FiniteIntegration_1.range_bound_le fun w => FiniteIntegration_1.le_range_theta_bound (Sum.elim y (block_pair δ)) (.inl w) θ
  have h_le_937 : ultrametric_theta_torsion_criterion (Set.range evaluation_at_injective_places) θ = max (block_angle_weight θ 0) (block_angle_weight θ !₂[0, 1]) := by rw [negative_part_eq_add_four_smul, FiniteIntegration_1.pair_angle_weight_eq_max]
  rcases le_total 0 (Real.cos θ) with hc | hc
  · have : ultrametric_theta_torsion_criterion (Set.range (Sum.elim evaluation_at_injective_places (block_pair δ))) θ ≤ ultrametric_theta_torsion_criterion (Set.range evaluation_at_injective_places) θ := by
      refine FiniteIntegration_1.range_bound_le ?_
      rintro (i | i)
      · exact FiniteIntegration_1.le_range_theta_bound evaluation_at_injective_places i θ
      · rw [h_le_937, block_pair_eq_matrix]
        have hneg := mul_nonneg hδ hc
        fin_cases i <;> exact FiniteIntegration_1.block_angle_weight_le_max (by simpa using hneg) (by simp) (by simp)
    linarith
  · have h1 : ultrametric_theta_torsion_criterion (Set.range y) θ ≤ ultrametric_theta_torsion_criterion (Set.range evaluation_at_injective_places) θ := h_le_937 ▸ FiniteIntegration_1.range_bound_le fun w =>
      FiniteIntegration_1.block_angle_weight_le_max (mul_nonpos_of_nonneg_of_nonpos (hy w).1 hc) (hy w).2.1 (hy w).2.2
    have h2 : ultrametric_theta_torsion_criterion (Set.range (Sum.elim evaluation_at_injective_places (block_pair δ))) θ ≤ ultrametric_theta_torsion_criterion (Set.range (Sum.elim y (block_pair δ))) θ := by
      refine FiniteIntegration_1.range_bound_le ?_
      rintro (i | i)
      · rw [negative_part_eq_add_four_smul]
        fin_cases i
        exacts [hu ▸ FiniteIntegration_1.le_range_theta_bound (Sum.elim y (block_pair δ)) (.inl u) θ,
          wed_100 ▸ FiniteIntegration_1.le_range_theta_bound (Sum.elim y (block_pair δ)) (.inl v) θ]
      · exact FiniteIntegration_1.le_range_theta_bound (Sum.elim y (block_pair δ)) (.inr i) θ
    linarith

private theorem half_support_integral_sub_eq {δ : ℝ} (hδ : 0 ≤ δ) (t : double_block_equiv) :
    half_support_integral (Sum.elim (fun _ : Unit => 0 + t) fun _ : Unit => derivation_finset_prod δ + t) - half_support_integral (fun _ : Unit => 0 + t) = δ := by
  have hr : Set.range (Sum.elim (fun _ : Unit => 0 + t) fun _ : Unit => derivation_finset_prod δ + t) = Set.range ![0 + t, derivation_finset_prod δ + t] := by
    rw [Set.Sum.elim_range, Set.range_const, Set.range_const, Matrix.range_cons, Matrix.range_cons,
      Matrix.range_empty, Set.union_empty]
  rw [half_support_integral_eq_of_range _ _ hr, half_support_integral_pair, half_support_integral_const, dist_add_right, dist_zero_left, FiniteIntegration_1.norm_eq_sqrt_sum_sq]
  simp [derivation_finset_prod, Real.sqrt_sq hδ]

private theorem zero_mem_block_segment {δ x : ℝ} (hδ : 0 < δ) (hx : 0 ≤ x) :
    (0 : double_block_equiv) ∈ segment ℝ (derivation_finset_prod δ) !₂[x, 0] := by
  have hpos : 0 < x + δ := by linarith
  refine ⟨x / (x + δ), δ / (x + δ), by positivity, by positivity, by field_simp, ?_⟩
  ext i
  fin_cases i
  · simp [derivation_finset_prod]; ring
  · simp [derivation_finset_prod]

variable (F : Flat) {q : ℕ} {n : Fin q → ℕ} {ι κ : Type} [Fintype ι] [Fintype κ] (m : Matrix κ ι ℚ)

def affine_relation_system_and (x : Fin q → ℝ) (r : Fin q) : double_block_equiv := !₂[x r, 0]

abbrev block_variable_family (n : Fin q → ℕ) (m : Matrix κ ι ℚ) (p₀ : double_block_equiv) (z : κ → Fin q → ℝ) (d : κ → ℝ) (x : ι → Fin q → ℝ)
    (c : ι → ℝ) : FiniteVariableFamily :=
  homogeneous_zero_of_linear_tests 1 (fun k => block_valuation_transfer n p₀ (affine_relation_system_and (z k)) (d k)) (fun i => block_valuation_transfer n p₀ (affine_relation_system_and (x i)) (c i)) m

abbrev block_variable_assignment (n : Fin q → ℕ) (m : Matrix κ ι ℚ) (p₀ : double_block_equiv) (z : κ → Fin q → ℝ) (d : κ → ℝ) (x : ι → Fin q → ℝ)
    (c : ι → ℝ) : (κ × ι) × LogarithmicProductDecomposition n → ∀ v, (block_variable_family n m p₀ z d x c).X v :=
  homogeneous_test_section 1 m (fun k => block_family_section p₀ (affine_relation_system_and (z k)) (d k)) fun i => block_family_section p₀ (affine_relation_system_and (x i)) (c i)

variable (z : κ → Fin q → ℝ) (d : κ → ℝ) (x : ι → Fin q → ℝ) (c : ι → ℝ)

theorem block_variable_weighted_joint_law (p₀ : double_block_equiv) : weighted_joint_law (block_variable_family n m p₀ z d x c) (fun σ => m σ.1.1 σ.1.2) (block_variable_assignment n m p₀ z d x c) :=
  weighted_matrix_configuration 1 m (fun _ => block_transfer_compatible _ _ _) fun _ => block_transfer_compatible _ _ _

theorem log_density_eq_sum_sub_log_card (p₀ : double_block_equiv) (σ) : (block_variable_family n m p₀ z d x c).norm_sum_le_homogeneous_card (block_variable_assignment n m p₀ z d x c σ) =
    d σ.1.1 + c σ.1.2 - 1 * Real.log (Fintype.card (LogarithmicProductDecomposition n)) := by
  rw [combined_weight_eq_sub_log, evaluation_eq_constant, evaluation_eq_constant]

private theorem family_transfer_section_congr {A : Type} {a : ι → Moc_101 A} (ψ : ∀ i, A → ∀ l, (a i).X l) {i i' : ι} {ω ω' : A}
    (hi : i = i') (hω : ω = ω') (l) : family_transfer_section a ψ (i, ω) l = family_transfer_section a ψ (i', ω') l := by rw [hi, hω]

abbrev matrix_variable_family (n : Fin q → ℕ) (m : Matrix κ ι ℚ) (δ : ℝ) (z : κ → Fin q → ℝ) (d : κ → ℝ) (x : ι → Fin q → ℝ)
    (c : ι → ℝ) : FiniteVariableFamily :=
  ext (block_variable_family n m 0 z d x c) (fun σ => m σ.1.1 σ.1.2) (block_variable_assignment n m 0 z d x c) Prod.snd (block_pair δ)

instance : MulAction.IsPretransitive (∀ r, Equiv.Perm (Fin (n r))) (LogarithmicProductDecomposition n) :=
  ⟨fun ω ω' => ⟨fun r => Equiv.swap (ω r) (ω' r), funext fun _ => Equiv.swap_apply_left _ _⟩⟩

theorem exponential_cardinality_lower_bound {δ : ℝ} (hδ : 0 ≤ δ) (hz : ∀ k r, 0 ≤ z k r) (hx : ∀ i r, 0 ≤ x i r) {G : ℝ} (hG : 0 < G) :
    (block_variable_family n m 0 z d x c).ex F G * Real.exp (δ * Real.log (Fintype.card (LogarithmicProductDecomposition n)) / G) ≤
      (matrix_variable_family n m δ z d x c).ex F G := by
  have hC := weighted_joint_law.action_descends_of_compatible F (Γ := ∀ r, Equiv.Perm (Fin (n r))) (μ := fun σ : κ × ι => m σ.1 σ.2)
    (block_variable_weighted_joint_law (n := n) m z d x c 0) ?_ ?_ (.inr none)
    ((scaled_pair_matrix_identity 1 m (scaled_pair_sum := id) fun _ => ⟨none, rfl, fun _ _ h => h⟩).mono fun _ _ h => (Prod.ext_iff.1 h).2)
    (block_pair δ) hG
  · refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (FiniteVariableFamily.ex_nonneg F G _)) hC
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (Real.log_natCast_nonneg _)) hG.le
    refine half_support_integral_gain hδ _ (u := .inr none) (v := .inl none) rfl rfl ?_
    have top : ∀ p : double_block_equiv, 0 ≤ p 0 → p 1 = 0 → let p' : double_block_equiv := p + !₂[0, 1]; 0 ≤ p' 0 ∧ 0 ≤ p' 1 ∧ p' 1 ≤ 1 :=
      fun p h0 h1 => by simp [h0, h1]
    have low : ∀ p : double_block_equiv, 0 ≤ p 0 → p 1 = 0 → 0 ≤ p 0 ∧ 0 ≤ p 1 ∧ p 1 ≤ 1 := fun p h0 h1 => by simp [h0, h1]
    rintro ((_ | ⟨k, _ | r⟩) | _ | ⟨i, _ | r⟩)
    exacts [top 0 le_rfl rfl, top 0 le_rfl rfl, top _ (hz k r) rfl, low 0 le_rfl rfl, low 0 le_rfl rfl,
      low _ (hx i r) rfl]
  · have hg : ∀ (g : ∀ r, Equiv.Perm (Fin (n r))) (p : Fin q → double_block_equiv) (c : ℝ) l (ω ω' : LogarithmicProductDecomposition n),
        block_family_section 0 p c ω l = block_family_section 0 p c ω' l → block_family_section 0 p c (g • ω) l = block_family_section 0 p c (g • ω') l := by
      rintro g p c (_ | r) ω ω' h
      exacts [congrArg (g • · : LogarithmicProductDecomposition n → LogarithmicProductDecomposition n) h, congrArg (g r) h]
    rintro ((_ | ⟨k, l⟩) | _ | ⟨i, l⟩) g σ σ' h
    · exact h
    · exact family_transfer_section_congr_1 (ψ := fun k ω => block_family_section (n := n) 0 (affine_relation_system_and (z k)) (d k) (g • ω))
        (ψ' := fun k => block_family_section (n := n) 0 (affine_relation_system_and (z k)) (d k)) (j := k) (s := (σ.1.1, σ.2)) (s' := (σ'.1.1, σ'.2))
        (hg g _ _ l) h
    · exact h
    · exact family_transfer_section_congr_1 (ψ := fun i ω => block_family_section (n := n) 0 (affine_relation_system_and (x i)) (c i) (g • ω))
        (ψ' := fun i => block_family_section (n := n) 0 (affine_relation_system_and (x i)) (c i)) (j := i) (s := (σ.1.2, σ.2)) (s' := (σ'.1.2, σ'.2))
        (hg g _ _ l) h
  · have house_zero_2 : ∀ {X : Type} (o o' : Option X), o.elim (0 : ℝ) (fun _ => 0) = o'.elim 0 fun _ => 0 := by
      rintro X (_ | _) (_ | _) <;> rfl
    rintro ((_ | ⟨k, l⟩) | _ | ⟨i, l⟩) g σ
    exacts [rfl, house_zero_2 _ _, rfl, house_zero_2 _ _]

theorem exponential_cardinality_upper_bound [Nonempty (LogarithmicProductDecomposition n)] {δ : ℝ} (hδ : 0 ≤ δ) {G : ℝ} (hG : 0 < G) :
    (matrix_variable_family n m δ z d x c).ex F G ≤
      (block_variable_family n m 0 z d x c).ex F G * Real.exp (δ * Real.log (Fintype.card (LogarithmicProductDecomposition n)) / G) := by
  have h := (block_variable_weighted_joint_law (n := n) m z d x c 0).joint_law_extension_bound F Prod.snd evaluation_at_injective_places ?_ (block_pair δ) hG
  · rwa [half_support_integral_sub_eq_1 hδ] at h
  · intro u
    fin_cases u
    · exact (scaled_pair_matrix_identity 1 m (scaled_pair_sum := id) fun _ => ⟨none, rfl, fun _ _ h => h⟩).mono fun _ _ h => (Prod.ext_iff.1 h).2
    · exact (shifted_matrix_configuration 1 m (scaled_pair_sum := id) fun _ => ⟨none, rfl, fun _ _ h => h⟩).mono fun _ _ h => (Prod.ext_iff.1 h).2

abbrev block_valuation_system (n : Fin q → ℕ) (δ : ℝ) (x : Fin q → ℝ) (c : ℝ) : Moc_101 (LogarithmicProductDecomposition n) :=
  (block_valuation_transfer n (derivation_finset_prod δ) (affine_relation_system_and x) c).weightless_point_mass_sum (fun r => Fin (n r)) (fun r ω => ω r) fun _ => 0

abbrev block_valuation_section (n : Fin q → ℕ) (δ : ℝ) (x : Fin q → ℝ) (c : ℝ) : LogarithmicProductDecomposition n → ∀ l, (block_valuation_system n δ x c).X l :=
  point_mass_coordinates (fun r => Fin (n r)) (fun r ω => ω r) (fun _ => 0) (block_family_section (derivation_finset_prod δ) (affine_relation_system_and x) c)

theorem block_transfer_compatible_1 [Nonempty (LogarithmicProductDecomposition n)] {δ : ℝ} (hδ : 0 < δ) {x : Fin q → ℝ} (hx : ∀ r, 0 ≤ x r) (c : ℝ) :
    (block_valuation_system n δ x c).valuation_transfer_compatible (block_valuation_transfer n (derivation_finset_prod δ) (affine_relation_system_and x) c) := by
  obtain ⟨h_loc_16306⟩ := ‹Nonempty (LogarithmicProductDecomposition n)›
  refine ⟨Fin q, inferInstance, _, inferInstance, _, _, Moc_101.labelled_configuration_relation.exists_root_reflection_matrix _, fun r => ⟨{none, some r},
    Option.rec (fun ω => ω r) fun r' v => Function.update h_loc_16306 r' v r, ?_, fun ω y hy => ?_⟩⟩
  · refine segment_subset_convexHull ?_ ?_ (zero_mem_block_segment hδ (hx r))
    exacts [⟨none, .inl rfl, rfl⟩, ⟨some r, .inr rfl, rfl⟩]
  · obtain rfl := (block_transfer_compatible _ _ _).eq hy
    rintro _ (rfl | rfl)
    exacts [rfl, Function.update_self r _ h_loc_16306]

theorem block_exponential_perturbation_bound [Nonempty (LogarithmicProductDecomposition n)] {δ : ℝ} (hδ : 0 < δ) (hz : ∀ k r, 0 ≤ z k r) (hx : ∀ i r, 0 ≤ x i r)
    (e : ℝ) {G : ℝ} (hG : 0 < G) : (matrix_variable_family n m δ z d x c).ex F G ≤
      Real.exp (2 * e / G) * (block_variable_family n m (derivation_finset_prod δ) z (fun k => d k - e) x fun i => c i - e).ex F G := by
  let χ := fun k => block_valuation_section n δ (z k) (d k - e)
  let ψ := fun i => block_valuation_section n δ (x i) (c i - e)
  let χ₀ := fun k => block_family_section (n := n) 0 (affine_relation_system_and (z k)) (d k)
  let h_loc_16503 := fun i => block_family_section (n := n) 0 (affine_relation_system_and (x i)) (c i)
  have hM := weighted_matrix_configuration 1 m (χ := χ) (ψ := ψ) (fun _ => (block_transfer_compatible _ _ _).weightless_point_mass_sum _ _ _)
    fun _ => (block_transfer_compatible _ _ _).weightless_point_mass_sum _ _ _
  refine ((weighted_joint_law_ext _ _).ex_le_exp_mul hM ?_ (fun σ => ?_) F hG).trans (mul_le_mul_of_nonneg_left
    (exponent_le_of_linear_tests F hG (fun k => block_transfer_compatible_1 hδ (hz k) _) (fun i => block_transfer_compatible_1 hδ (hx i) _) m)
    (Real.exp_nonneg _))
  · rintro (((_ | ⟨k, _ | r⟩) | _ | ⟨i, _ | r⟩) | u)
    · exact fun _ _ h => h (.inl none) rfl
    · intro σ σ' h
      have hk : σ.1.1 = σ'.1.1 := h (.inl none) rfl
      have hω : σ.2 = σ'.2 := funext fun r => (section_eq_some_imp (ψ := χ) (h (.inl (some ⟨σ.1.1, .inr r⟩)) rfl)).2
      exact family_transfer_section_congr χ₀ hk hω (some ⟨k, none⟩)
    · exact fun _ _ h => family_transfer_section_congr_1 (ψ := χ₀) (ψ' := χ) (l := some r) (l' := .inl (some r)) (fun _ _ h => h)
        (h (.inl (some ⟨k, .inl (some r)⟩)) rfl)
    · exact fun _ _ h => h (.inr none) rfl
    · intro σ σ' h
      have hi : σ.1.2 = σ'.1.2 := h (.inr none) rfl
      have hω : σ.2 = σ'.2 := funext fun r => (section_eq_some_imp (ψ := ψ) (h (.inr (some ⟨σ.1.2, .inr r⟩)) rfl)).2
      exact family_transfer_section_congr h_loc_16503 hi hω (some ⟨i, none⟩)
    · exact fun _ _ h => family_transfer_section_congr_1 (ψ := h_loc_16503) (ψ' := ψ) (l := some r) (l' := .inl (some r)) (fun _ _ h => h)
        (h (.inr (some ⟨i, .inl (some r)⟩)) rfl)
    · fin_cases u
      · exact fun σ _ h => (section_eq_some_imp (ψ := ψ) (h (.inr (some ⟨σ.1.2, .inl none⟩)) rfl)).2
      · exact fun σ _ h => (section_eq_some_imp (ψ := χ) (h (.inl (some ⟨σ.1.1, .inl none⟩)) rfl)).2
  · rw [scaled_pair_sum_norm_eq, log_density_eq_sum_sub_log_card, combined_weight_eq_sub_log, norm_sum_restrict_left, norm_sum_restrict_left, evaluation_eq_constant, evaluation_eq_constant]
    linarith

theorem exponential_comparison_with_cardinality {δ : ℝ} (hδ : 0 ≤ δ) (e : ℝ) {G : ℝ} (hG : 0 < G) :
    (block_variable_family n m (derivation_finset_prod δ) z (fun k => d k - e) x fun i => c i - e).ex F G ≤
      Real.exp (-(2 * e) / G) * ((matrix_variable_family n m δ z d x c).ex F G *
        Real.exp (δ * Real.log (Fintype.card (Option ι)) / G) *
          Real.exp (δ * Real.log (Fintype.card (Option κ)) / G)) := by
  let χ₀ := fun k => block_family_section (n := n) 0 (affine_relation_system_and (z k)) (d k)
  let h_loc_16503 := fun i => block_family_section (n := n) 0 (affine_relation_system_and (x i)) (c i)
  let χ := fun k => block_family_section (n := n) (derivation_finset_prod δ) (affine_relation_system_and (z k)) (d k - e)
  let ψ := fun i => block_family_section (n := n) (derivation_finset_prod δ) (affine_relation_system_and (x i)) (c i - e)
  have h₁ := weighted_joint_law_ext (μ := fun σ => m σ.1.1 σ.1.2) (φ := block_variable_assignment n m 0 z d x c) Prod.snd (block_pair δ)
  have h₂ := weighted_joint_law_ext (μ := fun σ => m σ.1.1 σ.1.2)
    (φ := extended_configuration_point _ (fun σ => m σ.1.1 σ.1.2) (block_variable_assignment n m 0 z d x c) Prod.snd (block_pair δ))
    (fun σ => some σ.1.2) fun _ : Unit => derivation_finset_prod δ + 0
  have t₂ := h₁.joint_law_extension_bound F (fun σ => some σ.1.2) (fun _ : Unit => 0 + 0)
    (fun _ _ _ h => congrArg some (h (.inl (.inr none)) (add_zero 0).symm)) (fun _ : Unit => derivation_finset_prod δ + 0) hG
  have t₃ := h₂.joint_law_extension_bound F (fun σ => some σ.1.1) (fun _ : Unit => 0 + !₂[0, 1])
    (fun _ _ _ h => congrArg some (h (.inl (.inl (.inl none))) rfl)) (fun _ : Unit => derivation_finset_prod δ + !₂[0, 1]) hG
  rw [half_support_integral_sub_eq hδ] at t₂ t₃
  refine ((block_variable_weighted_joint_law m z _ x _ _).ex_le_exp_mul (weighted_joint_law_ext _ _) ?_ (fun σ => ?_) F hG).trans
    (mul_le_mul_of_nonneg_left (t₃.trans (mul_le_mul_of_nonneg_right t₂ (Real.exp_nonneg _))) (Real.exp_nonneg _))
  · rintro ((_ | ⟨k, _ | r⟩) | _ | ⟨i, _ | r⟩) σ σ' h
    · exact h (.inl (.inl (.inl (.inl none)))) rfl
    · have hk : σ.1.1 = σ'.1.1 := Option.some.inj (h (.inr ()) rfl)
      have hω : σ.2 = σ'.2 := h (.inl (.inl (.inr 1))) rfl
      exact family_transfer_section_congr χ hk hω (some ⟨k, none⟩)
    · exact family_transfer_section_congr_1 (ψ := χ) (ψ' := χ₀) (l := some r) (l' := some r) (fun _ _ h => h)
        (h (.inl (.inl (.inl (.inl (some ⟨k, some r⟩))))) rfl)
    · exact h (.inl (.inl (.inl (.inr none)))) rfl
    · have hi : σ.1.2 = σ'.1.2 := Option.some.inj (h (.inl (.inr ())) (add_zero _))
      have hω : σ.2 = σ'.2 := h (.inl (.inl (.inr 0))) rfl
      exact family_transfer_section_congr ψ hi hω (some ⟨i, none⟩)
    · exact family_transfer_section_congr_1 (ψ := ψ) (ψ' := h_loc_16503) (l := some r) (l' := some r) (fun _ _ h => h)
        (h (.inl (.inl (.inl (.inr (some ⟨i, some r⟩))))) rfl)
  · rw [scaled_pair_sum_norm_eq, scaled_pair_sum_norm_eq, scaled_pair_sum_norm_eq, log_density_eq_sum_sub_log_card, log_density_eq_sum_sub_log_card]
    linarith

theorem nonnegative_decomposition_estimate [Nonempty (LogarithmicProductDecomposition n)] {δ : ℝ} (hδ : 0 < δ) (hz : ∀ k r, 0 ≤ z k r) (hx : ∀ i r, 0 ≤ x i r) :
    let e := δ / 2 * Real.log (Fintype.card (LogarithmicProductDecomposition n))
    let L := (block_variable_family n m (derivation_finset_prod δ) z (fun k => d k - e) x fun i => c i - e).ex F 1
    let H := (block_variable_family n m 0 z d x c).ex F 1
    H ≤ L ∧ L * Real.exp (-(δ * (Real.log (Fintype.card (Option ι)) + Real.log (Fintype.card (Option κ))))) ≤ H := by
  intro e L H
  have he : δ * Real.log (Fintype.card (LogarithmicProductDecomposition n)) / 1 = 2 * e / 1 := by simp only [e]; ring
  have h1 := (exponential_cardinality_lower_bound F (n := n) m z d x c hδ.le hz hx one_pos).trans
    (block_exponential_perturbation_bound F m z d x c hδ hz hx e one_pos)
  have h2 := exponential_comparison_with_cardinality F (n := n) m z d x c hδ.le e one_pos
  have h3 := exponential_cardinality_upper_bound F (n := n) m z d x c hδ.le one_pos
  rw [he] at h1 h3
  refine ⟨le_of_mul_le_mul_right (h1.trans_eq (mul_comm _ _)) (Real.exp_pos _), ?_⟩
  rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _)]
  refine h2.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h3
    (Real.exp_nonneg _)) (Real.exp_nonneg _)) (Real.exp_nonneg _)).trans_eq ?_)
  rw [mul_assoc, mul_assoc, mul_left_comm, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  congr 2
  ring

end Ari_102.FiniteConfigurations.FiniteBlockFamilies
