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

private theorem negative_part_eq_add_four_smul : evaluation_at_injective_places = ![0, !₂[0, 1]] := by
  simp [evaluation_at_injective_places]

private theorem block_pair_eq_matrix (δ : ℝ) : block_pair δ = ![!₂[-δ, 0], !₂[-δ, 1]] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [block_pair, derivation_finset_prod]

private theorem half_support_integral_sub_eq_1 {δ : ℝ} (hδ : 0 ≤ δ) : half_support_integral (Sum.elim evaluation_at_injective_places (block_pair δ)) - half_support_integral evaluation_at_injective_places = δ :=
    by
  have h : Set.range (Sum.elim evaluation_at_injective_places (block_pair δ)) = Set.range ![!₂[-δ, 0], !₂[0, 0], !₂[-δ, 1], !₂[0,
      1]] := by
    rw [Set.Sum.elim_range, negative_part_eq_add_four_smul, block_pair_eq_matrix]
    simp only [Matrix.range_cons, Matrix.range_empty, Set.union_empty]
    ext p; simp only [Set.mem_union, Set.mem_singleton_iff]
    have : (0 : double_block_equiv) = !₂[0, 0] := by ext i; fin_cases i <;> simp
    rw [this]; tauto
  rw [half_support_integral_eq_of_range _ _ h, half_support_integral_trapezoid (by linarith) (by linarith) zero_le_one, negative_part_eq_add_four_smul, half_support_integral_pair,
    dist_comm, dist_zero_right, FiniteIntegration_1.norm_eq_sqrt_sum_sq]
  simp; ring

private theorem half_support_integral_gain {V : Type} [Fintype V] {δ : ℝ} (hδ : 0 ≤ δ) (y : V → double_block_equiv) {u v : V} (hu
    : y u = 0)
    (wed_100 : y v = 0 + !₂[0, 1]) (hy : ∀ w, 0 ≤ y w 0 ∧ 0 ≤ y w 1 ∧ y w 1 ≤ 1) :
    δ ≤ half_support_integral (Sum.elim y (block_pair δ)) - half_support_integral y := by
  have : Nonempty V := ⟨u⟩
  have hb : ∀ {W : Type} [Fintype W] (f : W → double_block_equiv), Bornology.IsBounded (Set.range f) :=
    fun f => (Set.finite_range f).isBounded
  refine (half_support_integral_sub_eq_1 hδ).symm.trans_le ?_
  rw [half_support_integral_eq_range, half_support_integral_eq_range, half_support_integral_eq_range, half_support_integral_eq_range]
  refine FiniteIntegration_1.witt_lift_difference_le (hb _) (hb _) (hb _) (hb _) fun θ => ?_
  have hyL : ∀ w, block_angle_weight θ (y w) ≤ ultrametric_theta_torsion_criterion (Set.range (Sum.elim y (block_pair δ))) θ :=
    fun w => FiniteIntegration_1.le_range_theta_bound (Sum.elim y (block_pair δ)) (Sum.inl w) θ
  rcases le_total 0 (Real.cos θ) with hc | hc
  ·
    have h1 : ultrametric_theta_torsion_criterion (Set.range (Sum.elim evaluation_at_injective_places (block_pair δ))) θ ≤ ultrametric_theta_torsion_criterion (Set.range evaluation_at_injective_places) θ := by
      refine FiniteIntegration_1.range_bound_le fun w => ?_
      rcases w with i | i
      · exact FiniteIntegration_1.le_range_theta_bound _ i θ
      · refine le_trans ?_ (FiniteIntegration_1.le_range_theta_bound _ i θ)
        rw [negative_part_eq_add_four_smul, block_pair_eq_matrix]
        fin_cases i <;> simp [block_angle_weight] <;> nlinarith [mul_nonneg hδ hc]
    linarith [FiniteIntegration_1.range_bound_le hyL]
  ·
    have h1 : ultrametric_theta_torsion_criterion (Set.range (Sum.elim evaluation_at_injective_places (block_pair δ))) θ ≤
        ultrametric_theta_torsion_criterion (Set.range (Sum.elim y (block_pair δ))) θ := by
      refine FiniteIntegration_1.range_bound_le fun w => ?_
      rcases w with i | i
      · rw [negative_part_eq_add_four_smul]
        fin_cases i
        · simpa [hu] using hyL u
        · simpa [wed_100] using hyL v
      · exact FiniteIntegration_1.le_range_theta_bound (Sum.elim y (block_pair δ)) (Sum.inr i) θ
    have h2 : ultrametric_theta_torsion_criterion (Set.range y) θ ≤ ultrametric_theta_torsion_criterion (Set.range evaluation_at_injective_places) θ := by
      refine FiniteIntegration_1.range_bound_le fun w => ?_
      rw [negative_part_eq_add_four_smul, FiniteIntegration_1.pair_angle_weight_eq_max]
      exact FiniteIntegration_1.block_angle_weight_le_max (mul_nonpos_of_nonneg_of_nonpos (hy w).1 hc) (hy w).2.1
        (hy w).2.2
    linarith

private theorem half_support_integral_sub_eq {δ : ℝ} (hδ : 0 ≤ δ) {t t' : double_block_equiv} (h : t' = derivation_finset_prod δ + t) :
    half_support_integral (Sum.elim (fun _ : Unit => t) fun _ : Unit => t') - half_support_integral (fun _ : Unit => t) = δ := by
  have hr : Set.range (Sum.elim (fun _ : Unit => t) fun _ : Unit => t') = Set.range ![t, t'] := by
    simp [Set.Sum.elim_range, Matrix.range_cons, Set.union_comm]
  rw [half_support_integral_eq_of_range _ _ hr, half_support_integral_pair, half_support_integral_const, h, add_comm, dist_self_add_right,
    FiniteIntegration_1.norm_eq_sqrt_sum_sq]
  simp [derivation_finset_prod, Real.sqrt_sq hδ]

private theorem zero_mem_block_segment {δ x : ℝ} (hδ : 0 < δ) (hx : 0 ≤ x) :
    (0 : double_block_equiv) ∈ segment ℝ (derivation_finset_prod δ) !₂[x, 0] := by
  have hp : 0 < x + δ := by linarith
  refine ⟨x / (x + δ), δ / (x + δ), by positivity, by positivity, by field_simp, ?_⟩
  ext i; fin_cases i
  · simp [derivation_finset_prod]; field_simp; ring
  · simp [derivation_finset_prod]

variable (F : Flat) {q : ℕ} {n : Fin q → ℕ} {ι κ : Type} [Fintype ι] [Fintype κ] (m : Matrix κ ι ℚ)

def affine_relation_system_and (x : Fin q → ℝ) (r : Fin q) : double_block_equiv := !₂[x r, 0]

abbrev block_variable_family (n : Fin q → ℕ) (m : Matrix κ ι ℚ) (p₀ : double_block_equiv) (z : κ → Fin q → ℝ) (d : κ → ℝ) (x : ι →
    Fin q → ℝ)
    (c : ι → ℝ) : FiniteVariableFamily :=
  homogeneous_zero_of_linear_tests 1 (fun k => block_valuation_transfer n p₀ (affine_relation_system_and (z k)) (d k)) (fun i => block_valuation_transfer n p₀ (affine_relation_system_and (x i)) (c i)) m

abbrev block_variable_assignment (n : Fin q → ℕ) (m : Matrix κ ι ℚ) (p₀ : double_block_equiv) (z : κ → Fin q → ℝ) (d : κ → ℝ) (x : ι
    → Fin q → ℝ)
    (c : ι → ℝ) : (κ × ι) × LogarithmicProductDecomposition n → ∀ v, (block_variable_family n m p₀ z d x c).X v :=
  homogeneous_test_section 1 m (fun k => block_family_section p₀ (affine_relation_system_and (z k)) (d k)) fun i => block_family_section p₀ (affine_relation_system_and (x i)) (c i)

variable (z : κ → Fin q → ℝ) (d : κ → ℝ) (x : ι → Fin q → ℝ) (c : ι → ℝ)

theorem block_variable_weighted_joint_law (p₀ : double_block_equiv) : weighted_joint_law (block_variable_family n m p₀ z d x c) (fun σ => m σ.1.1 σ.1.2) (block_variable_assignment n m p₀
    z d x c) :=
  weighted_matrix_configuration _ _ (fun _ => block_transfer_compatible _ _ _) fun _ => block_transfer_compatible _ _ _

theorem log_density_eq_sum_sub_log_card (p₀ : double_block_equiv) (σ) : (block_variable_family n m p₀ z d x c).norm_sum_le_homogeneous_card (block_variable_assignment n m p₀ z d x c σ) =
    d σ.1.1 + c σ.1.2 - 1 * Real.log (Fintype.card (LogarithmicProductDecomposition n)) := by
  rw [combined_weight_eq_sub_log, evaluation_eq_constant, evaluation_eq_constant]

private theorem family_transfer_section_congr {A : Type} {a : ι → Moc_101 A} (ψ : ∀ i, A → ∀ l, (a i).X l) {i i' : ι} {ω
    ω' : A}
    (hi : i = i') (hω : ω = ω') (l) : family_transfer_section a ψ (i, ω) l = family_transfer_section a ψ (i', ω') l := by
  subst hi hω; rfl

private theorem matrix_index_shift (p₀ : double_block_equiv) :
    block_sum_compatible (block_variable_family n m p₀ z d x c) (block_variable_assignment n m p₀ z d x c) p₀ (fun σ => (σ.1.2, σ.2)) ∧
      block_sum_compatible (block_variable_family n m p₀ z d x c) (block_variable_assignment n m p₀ z d x c) (p₀ + !₂[0, 1]) fun σ => (σ.1.1, σ.2)
          := by
  exact ⟨scaled_pair_matrix_identity (ψ := fun i => block_family_section p₀ (affine_relation_system_and (x i)) (c i)) (b := fun k => block_valuation_transfer n p₀ (affine_relation_system_and (z k))
      (d k))
      1 m fun _ => ⟨none, rfl, fun _ _ => id⟩,
    shifted_matrix_configuration (χ := fun k => block_family_section p₀ (affine_relation_system_and (z k)) (d k)) (a := fun i => block_valuation_transfer n p₀ (affine_relation_system_and (x i)) (c i))
      1 m fun _ => ⟨none, rfl, fun _ _ => id⟩⟩

abbrev matrix_variable_family (n : Fin q → ℕ) (m : Matrix κ ι ℚ) (δ : ℝ) (z : κ → Fin q → ℝ) (d : κ → ℝ) (x : ι →
    Fin q → ℝ)
    (c : ι → ℝ) : FiniteVariableFamily :=
  ext (block_variable_family n m 0 z d x c) (fun σ => m σ.1.1 σ.1.2) (block_variable_assignment n m 0 z d x c) Prod.snd (block_pair δ)

instance : MulAction.IsPretransitive (∀ r, Equiv.Perm (Fin (n r))) (LogarithmicProductDecomposition n) :=
  ⟨fun ω ω' => ⟨fun r => Equiv.swap (ω r) (ω' r), funext fun _ => Equiv.swap_apply_left _ _⟩⟩

theorem exponential_cardinality_lower_bound {δ : ℝ} (hδ : 0 ≤ δ) (hz : ∀ k r, 0 ≤ z k r) (hx : ∀ i r, 0 ≤ x i r) {G : ℝ}
    (hG : 0 < G) :
    (block_variable_family n m 0 z d x c).ex F G * Real.exp (δ * Real.log (Fintype.card (LogarithmicProductDecomposition n)) / G) ≤
      (matrix_variable_family n m δ z d x c).ex F G := by
  have hV := half_support_integral_gain hδ (block_variable_family n m 0 z d x c).y (u := Sum.inr none) (v := Sum.inl none) rfl rfl
      ?_
  · refine le_trans (mul_le_mul_of_nonneg_left ?_ ?_) (weighted_joint_law.action_descends_of_compatible (I := κ × ι) (M := LogarithmicProductDecomposition n)
      (μ := fun p => m p.1 p.2) F (Γ := ∀ r, Equiv.Perm (Fin (n r))) (block_variable_weighted_joint_law m z d x c 0) ?_ ?_
          (Sum.inr none)
      ((matrix_index_shift (n := n) m z d x c 0).1.mono fun _ _ h => (Prod.ext_iff.1 h).2) (block_pair δ) hG)
    · gcongr
    · unfold FiniteVariableFamily.ex; split_ifs <;> positivity
    · rintro ((_ | ⟨k, _ | r⟩) | (_ | ⟨i, _ | r⟩)) g s s' h <;>
        simp only [block_variable_assignment, homogeneous_test_section, family_transfer_section, block_family_section] at h ⊢ <;> grind [Pi.smul_apply']
    · rintro ((_ | ⟨k, l⟩) | (_ | ⟨i, l⟩)) g s
      · rfl
      · by_cases hk : k = s.1.1 <;> simp [block_variable_assignment, homogeneous_test_section, family_transfer_section, hk]
        rfl
      · rfl
      · by_cases hi : i = s.1.2 <;> simp [block_variable_assignment, homogeneous_test_section, family_transfer_section, hi]
        rfl
  rintro ((_ | ⟨k, _ | r⟩) | (_ | ⟨i, _ | r⟩)) <;> simp [block_variable_family, homogeneous_zero_of_linear_tests, matrix_relation_of_modular_compatibility, Moc_101.eval_sum_elim_eq_algebra_map_mul, block_valuation_transfer, affine_relation_system_and,
      FiniteVariableFamily.up, hz, hx]

theorem exponential_cardinality_upper_bound [Nonempty (LogarithmicProductDecomposition n)] {δ : ℝ} (hδ : 0 ≤ δ) {G : ℝ} (hG : 0 < G) :
    (matrix_variable_family n m δ z d x c).ex F G ≤
      (block_variable_family n m 0 z d x c).ex F G * Real.exp (δ * Real.log (Fintype.card (LogarithmicProductDecomposition n)) / G) := by
  have h := (block_variable_weighted_joint_law (n := n) m z d x c 0).joint_law_extension_bound F Prod.snd evaluation_at_injective_places (fun u => ?_) (block_pair δ) hG
  · rwa [half_support_integral_sub_eq_1 hδ] at h
  fin_cases u
  · exact (matrix_index_shift (n := n) m z d x c 0).1.mono fun _ _ h => (Prod.ext_iff.1 h).2
  · exact (matrix_index_shift (n := n) m z d x c 0).2.mono fun _ _ h => (Prod.ext_iff.1 h).2

abbrev block_valuation_system (n : Fin q → ℕ) (δ : ℝ) (x : Fin q → ℝ) (c : ℝ) : Moc_101 (LogarithmicProductDecomposition n) :=
  (block_valuation_transfer n (derivation_finset_prod δ) (affine_relation_system_and x) c).weightless_point_mass_sum (fun r => Fin (n r)) (fun r ω => ω r) fun _ => 0

abbrev block_valuation_section (n : Fin q → ℕ) (δ : ℝ) (x : Fin q → ℝ) (c : ℝ) : LogarithmicProductDecomposition n → ∀ l, (block_valuation_system n δ x c).X l
    :=
  point_mass_coordinates (fun r => Fin (n r)) (fun r ω => ω r) (fun _ => 0) (block_family_section (derivation_finset_prod δ) (affine_relation_system_and x) c)

theorem block_transfer_compatible_1 [Nonempty (LogarithmicProductDecomposition n)] {δ : ℝ} (hδ : 0 < δ) {x : Fin q → ℝ} (hx : ∀ r, 0 ≤ x r)
    (c : ℝ) :
    (block_valuation_system n δ x c).valuation_transfer_compatible (block_valuation_transfer n (derivation_finset_prod δ) (affine_relation_system_and x) c) := by
  obtain ⟨h_loc_16306⟩ := ‹Nonempty (LogarithmicProductDecomposition n)›
  refine ⟨Fin q, inferInstance, fun r => Fin (n r), inferInstance, fun r ω => ω r, fun _ => 0,
    Relation.ReflTransGen.refl, fun r => ⟨{none, some r}, fun l => match l with
      | none => fun y => y r
      | some i => fun y => Function.update h_loc_16306 i y r, ?_, fun ω y hy l hl => ?_⟩⟩
  · refine segment_subset_convexHull ?_ ?_ (zero_mem_block_segment (x := x r) hδ (hx r))
    exacts [⟨none, Or.inl rfl, rfl⟩, ⟨some r, Or.inr rfl, rfl⟩]
  · obtain rfl := (block_transfer_compatible (derivation_finset_prod δ) (affine_relation_system_and x) c).eq hy
    obtain rfl | rfl := hl
    · rfl
    · simp [block_family_section]

theorem block_exponential_perturbation_bound [Nonempty (LogarithmicProductDecomposition n)] {δ : ℝ} (hδ : 0 < δ) (hz : ∀ k r, 0 ≤ z k r) (hx :
    ∀ i r, 0 ≤ x i r)
    (e : ℝ) {G : ℝ} (hG : 0 < G) : (matrix_variable_family n m δ z d x c).ex F G ≤
      Real.exp (2 * e / G) * (block_variable_family n m (derivation_finset_prod δ) z (fun k => d k - e) x fun i => c i - e).ex F G := by
  let h_loc_14951 := fun k => block_valuation_section n δ (z k) (d k - e)
  let h_loc_18120 := fun i => block_valuation_section n δ (x i) (c i - e)
  have hcol : block_sum_compatible _ (homogeneous_test_section 1 m h_loc_14951 h_loc_18120) 0 fun σ => (σ.1.2, σ.2) := fun s s' h =>
    Prod.ext (block_sum_coordinate (φ := homogeneous_test_section 1 m h_loc_14951 h_loc_18120) (Sum.inr none) s s' h) (funext fun r =>
      congrArg Prod.snd (scaled_pair_matrix_identity (χ := h_loc_14951) (ψ := h_loc_18120) (scaled_pair_sum := fun ω => ω r) 1 m
        (fun _ => ⟨Sum.inr r, rfl, fun _ _ => id⟩) s s' h))
  have height_bihomogeneous_le : block_sum_compatible _ (homogeneous_test_section 1 m h_loc_14951 h_loc_18120) (0 + !₂[0, 1]) fun σ => (σ.1.1, σ.2) := fun s s' h =>
    Prod.ext (block_sum_coordinate (φ := homogeneous_test_section 1 m h_loc_14951 h_loc_18120) (Sum.inl none) s s' h) (funext fun r =>
      congrArg Prod.snd (shifted_matrix_configuration (χ := h_loc_14951) (ψ := h_loc_18120) (scaled_pair_sum := fun ω => ω r) 1 m
        (fun _ => ⟨Sum.inr r, rfl, fun _ _ => id⟩) s s' h))
  have h1 := (weighted_joint_law_ext (μ := fun σ => m σ.1.1 σ.1.2) (φ := block_variable_assignment n m 0 z d x c)
    Prod.snd (block_pair δ)).ex_le_exp_mul (weighted_matrix_configuration 1 m (χ := h_loc_14951) (ψ := h_loc_18120) (fun _ => (block_transfer_compatible _ _
        _).weightless_point_mass_sum _ _ _)
      fun _ => (block_transfer_compatible _ _ _).weightless_point_mass_sum _ _ _) ?_ (c := 2 * e) ?_ F hG
  · refine h1.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
    exact exponent_le_of_linear_tests F hG (fun k => block_transfer_compatible_1 hδ (hz k) _) (fun i => block_transfer_compatible_1 hδ (hx
        i) _) m
  · rintro (((_ | ⟨k, _ | r⟩) | (_ | ⟨i, _ | r⟩)) | j)
    · exact height_bihomogeneous_le.mono fun _ _ h => (Prod.ext_iff.1 h).1
    · exact height_bihomogeneous_le.mono fun _ _ h => family_transfer_section_congr (a := fun k => block_valuation_transfer n 0 (affine_relation_system_and (z k)) (d k))
        (fun k => block_family_section 0 (affine_relation_system_and (z k)) (d k)) (Prod.ext_iff.1 h).1 (Prod.ext_iff.1 h).2 (some ⟨k,
            none⟩)
    · exact (block_sum_coordinate (φ := homogeneous_test_section 1 m h_loc_14951 h_loc_18120) (Sum.inl (some ⟨k, Sum.inl (some r)⟩))).mono
        fun _ _ => id
    · exact hcol.mono fun _ _ h => (Prod.ext_iff.1 h).1
    · exact hcol.mono fun _ _ h => family_transfer_section_congr (a := fun i => block_valuation_transfer n 0 (affine_relation_system_and (x i)) (c i))
        (fun i => block_family_section 0 (affine_relation_system_and (x i)) (c i)) (Prod.ext_iff.1 h).1 (Prod.ext_iff.1 h).2 (some ⟨i,
            none⟩)
    · exact (block_sum_coordinate (φ := homogeneous_test_section 1 m h_loc_14951 h_loc_18120) (Sum.inr (some ⟨i, Sum.inl (some r)⟩))).mono
        fun _ _ => id
    · fin_cases j
      · exact (scaled_pair_matrix_identity (χ := h_loc_14951) (ψ := h_loc_18120) (scaled_pair_sum := id) 1 m fun _ => ⟨Sum.inl none, rfl, fun _ _
          => id⟩).mono
          fun _ _ h => (Prod.ext_iff.1 h).2
      · exact (shifted_matrix_configuration (χ := h_loc_14951) (ψ := h_loc_18120) (scaled_pair_sum := id) 1 m fun _ => ⟨Sum.inl none, rfl, fun _ _
          => id⟩).mono
          fun _ _ h => (Prod.ext_iff.1 h).2
  · intro s
    simp only [h_loc_14951, h_loc_18120, scaled_pair_sum_norm_eq, combined_weight_eq_sub_log, norm_sum_restrict_left, evaluation_eq_constant]
    linarith

theorem exponential_comparison_with_cardinality {δ : ℝ} (hδ : 0 ≤ δ) (e : ℝ) {G : ℝ} (hG : 0 < G) :
    (block_variable_family n m (derivation_finset_prod δ) z (fun k => d k - e) x fun i => c i - e).ex F G ≤
      Real.exp (-(2 * e) / G) * ((matrix_variable_family n m δ z d x c).ex F G *
        Real.exp (δ * Real.log (Fintype.card (Option ι)) / G) *
          Real.exp (δ * Real.log (Fintype.card (Option κ)) / G)) := by
  let μ : (κ × ι) × LogarithmicProductDecomposition n → ℚ := fun σ => m σ.1.1 σ.1.2
  let φ₁ := extended_configuration_point (block_variable_family n m 0 z d x c) μ (block_variable_assignment n m 0 z d x c) Prod.snd (block_pair δ)
  let a₂ := ext (matrix_variable_family n m δ z d x c) μ φ₁ (fun σ => some σ.1.2) fun _ : Unit => derivation_finset_prod δ
  let φ₂ := extended_configuration_point (matrix_variable_family n m δ z d x c) μ φ₁ (fun σ => some σ.1.2) fun _ : Unit => derivation_finset_prod δ
  let φ₃ := extended_configuration_point a₂ μ φ₂ (fun σ => some σ.1.1) fun _ : Unit => derivation_finset_prod δ + !₂[0, 1]
  have k₀ := matrix_index_shift (n := n) m z d x c 0
  have e₂ := (weighted_joint_law_ext (μ := μ) (φ := block_variable_assignment n m 0 z d x c) Prod.snd
    (block_pair δ)).joint_law_extension_bound F (fun σ => some σ.1.2) (fun _ : Unit => 0)
      (fun _ => (k₀.1.ext _ _).mono fun _ _ h => congrArg some (Prod.ext_iff.1 h).1) (fun _ : Unit
          => derivation_finset_prod δ) hG
  have e₃ := (weighted_joint_law_ext (μ := μ) (φ := φ₁) (fun σ => some σ.1.2)
    fun _ : Unit => derivation_finset_prod δ).joint_law_extension_bound F (fun σ => some σ.1.1) (fun _ : Unit => 0 + !₂[0, 1])
      (fun _ => ((k₀.2.ext _ _).ext _ _).mono fun _ _ h => congrArg some (Prod.ext_iff.1 h).1)
      (fun _ : Unit => derivation_finset_prod δ + !₂[0, 1]) hG
  have h_ne_zero_861 : block_sum_compatible _ φ₃ (derivation_finset_prod δ) Prod.snd := ((extension_pair_sum_identity _ _ 0).ext _ _).ext _ _
  have hA1 : block_sum_compatible _ φ₃ (derivation_finset_prod δ + !₂[0, 1]) Prod.snd :=
    ((extension_pair_sum_identity _ _ 1).ext _ _).ext _ _
  have hB0 : block_sum_compatible _ φ₃ (derivation_finset_prod δ) fun σ => some σ.1.2 := (extension_pair_sum_identity _ _ ()).ext _ _
  have hB1 : block_sum_compatible _ φ₃ (derivation_finset_prod δ + !₂[0, 1]) fun σ => some σ.1.1 := extension_pair_sum_identity _ _ ()
  rw [half_support_integral_sub_eq hδ (add_zero _).symm] at e₂
  rw [half_support_integral_sub_eq hδ (congrArg (derivation_finset_prod δ + ·) (zero_add _).symm)] at e₃
  have e₄ := (block_variable_weighted_joint_law m z (fun k => d k - e) x (fun i => c i - e) (derivation_finset_prod δ)).ex_le_exp_mul
    (weighted_joint_law_ext (a := a₂) (μ := μ) (φ := φ₂) (fun σ => some σ.1.1) fun _ : Unit => derivation_finset_prod δ + !₂[0, 1])
        ?_ (c := -(2 * e)) ?_ F hG
  · exact e₄.trans (mul_le_mul_of_nonneg_left (e₃.trans (mul_le_mul_of_nonneg_right e₂
      (Real.exp_pos _).le))
      (Real.exp_pos _).le)
  · rintro ((_ | ⟨k, _ | r⟩) | (_ | ⟨i, _ | r⟩))
    · exact (((k₀.2.ext _ _).ext _ _).ext _ _).mono fun _ _ h => (Prod.ext_iff.1 h).1
    · exact fun s s' h => family_transfer_section_congr (a := fun k => block_valuation_transfer n (derivation_finset_prod δ) (affine_relation_system_and (z k)) (d k - e))
        (fun k => block_family_section (derivation_finset_prod δ) (affine_relation_system_and (z k)) (d k - e)) (Option.some.inj (hB1 s s' h)) (hA1 s s' h)
            (some ⟨k, none⟩)
    · exact ((((block_sum_coordinate (φ := block_variable_assignment n m 0 z d x c) (Sum.inl (some ⟨k, some r⟩))).ext _ _).ext
        _ _).ext _ _).mono
        fun _ _ => id
    · exact (((k₀.1.ext _ _).ext _ _).ext _ _).mono fun _ _ h => (Prod.ext_iff.1 h).1
    · exact fun s s' h => family_transfer_section_congr (a := fun i => block_valuation_transfer n (derivation_finset_prod δ) (affine_relation_system_and (x i)) (c i - e))
        (fun i => block_family_section (derivation_finset_prod δ) (affine_relation_system_and (x i)) (c i - e)) (Option.some.inj (hB0 s s' h)) (h_ne_zero_861 s s' h)
            (some ⟨i, none⟩)
    · exact ((((block_sum_coordinate (φ := block_variable_assignment n m 0 z d x c) (Sum.inr (some ⟨i, some r⟩))).ext _ _).ext
        _ _).ext _ _).mono
        fun _ _ => id
  · intro s
    simp only [a₂, φ₂, φ₁, μ, matrix_variable_family, scaled_pair_sum_norm_eq, log_density_eq_sum_sub_log_card]
    linarith

theorem nonnegative_decomposition_estimate [Nonempty (LogarithmicProductDecomposition n)] {δ : ℝ} (hδ : 0 < δ) (hz : ∀ k r, 0 ≤ z k r) (hx : ∀ i r,
    0 ≤ x i r) :
    let e := δ / 2 * Real.log (Fintype.card (LogarithmicProductDecomposition n))
    let L := (block_variable_family n m (derivation_finset_prod δ) z (fun k => d k - e) x fun i => c i - e).ex F 1
    let H := (block_variable_family n m 0 z d x c).ex F 1
    H ≤ L ∧ L * Real.exp (-(δ * (Real.log (Fintype.card (Option ι)) + Real.log (Fintype.card
        (Option κ))))) ≤ H := by
  intro e L H
  have hΛ : 2 * e = δ * Real.log (Fintype.card (LogarithmicProductDecomposition n)) := by simp only [e]; ring
  have h1 := exponential_cardinality_lower_bound (n := n) F m z d x c hδ.le hz hx one_pos
  have h2 := block_exponential_perturbation_bound (n := n) F m z d x c hδ hz hx e one_pos
  have h3 := exponential_cardinality_upper_bound (n := n) F m z d x c hδ.le one_pos
  have h4 := exponential_comparison_with_cardinality (n := n) F m z d x c hδ.le e one_pos
  simp only [div_one, hΛ] at h1 h2 h3 h4
  refine ⟨le_of_mul_le_mul_right (h1.trans (h2.trans_eq (mul_comm _ _))) (Real.exp_pos _), ?_⟩
  have hL : L ≤ H * (Real.exp (δ * Real.log (Fintype.card (Option ι))) *
      Real.exp (δ * Real.log (Fintype.card (Option κ)))) := by
    refine h4.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right h3
      (Real.exp_pos _).le) (Real.exp_pos _).le) (Real.exp_pos _).le).trans_eq ?_)
    rw [Real.exp_neg]
    field_simp
    rfl
  rwa [mul_add, neg_add, Real.exp_add, Real.exp_neg, Real.exp_neg, ← mul_inv, ← div_eq_mul_inv,
    div_le_iff₀ (by positivity)]

end Ari_102.FiniteConfigurations.FiniteBlockFamilies
