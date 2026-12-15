module

public import P.EtaleSolutionProductRatio_M76094
public import P.ExistsBoundedLocalIdealExpansion_M50631
import P.ExistsAdjoinCoeffsOfValuationCover_M96772

@[expose] public section

namespace Ari_102.PolynomialEliminationData
open Finset FiniteCombinatorics_1 Classical
open FiniteModularCombinatorics (modular_matrix_space)
open W (F)
open Comp (depends_on_one_coordinate integral_field_realization_norm_of_coords valuation_nat_cast_eq_one_of_ne_zero decode_encode_of_lt_two_pow binary_encoding_lt_two_pow binary_encoding_injective binary_encoding_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
variable [V : Val]
variable {ι κ I : Type} {s s' α α' T D lo hi x : ℕ}

lemma padic_presentation_condition.exists_uniform_weight_power_bound (f : padic_presentation_condition) (hV : V.AffineRelationSystem D lo hi) (v) : isi_100 D (f.ev v) ≤ 2 := by
  rcases f with f | c <;> simp only [padic_presentation_condition.ev, Sum.elim_inl, Sum.elim_inr]
  · exact (is_admissible_scalar.coe _).exists_uniform_weight_power_bound.trans one_le_two
  · split_ifs
    exacts [determinant_semi_invariant_mono ((hV c.1).2.2 _), by norm_num]
lemma padic_presentation_condition.f670928 (f : padic_presentation_condition) (hV : V.AffineRelationSystem D lo hi) (v) : LieSupportProjector lo hi (f.ev v) := by
  rcases f with f | c <;> simp only [padic_presentation_condition.ev, Sum.elim_inl, Sum.elim_inr]
  · exact (is_admissible_scalar.coe _).f670928
  · split_ifs
    exacts [mono_mem_lie_window _ (hV c.1).1 (hV c.1).2.1, is_admissible_scalar.tendsto_of_flat_valuation_transfer.f670928]

lemma joint_weight_filtration.exists_uniform_weight_power_bound {Φ : (ι → F) → DifferentialHeightData} (h : joint_weight_filtration s Φ) (hV : V.AffineRelationSystem D lo hi) (x) :
    isi_100 D (Φ x) ≤ 2 ^ (2 * s) := by
  obtain ⟨A, C, _, _, arg, rel, hA, hC, e⟩ := h
  rw [e]
  calc _ ≤ ∑ _a : A → F, ∏ _c : C, (2 : ℝ) := (differential_height_data_sum_le _ _).trans <| sum_le_sum fun a _ =>
        (size_prod_le _ _).trans <|
          prod_le_prod₀ (fun c _ => matrix_norm_nonneg _ _) fun c _ => (rel c).exists_uniform_weight_power_bound hV _
    _ = 2 ^ (card A + card C) := by simp [Fintype.card_fun, ZMod.card, pow_add]
    _ ≤ 2 ^ (2 * s) := pow_le_pow_right₀ one_le_two (by omega)
lemma joint_weight_filtration.f670928 {Φ : (ι → F) → DifferentialHeightData} (h : joint_weight_filtration s Φ) (hV : V.AffineRelationSystem D lo hi) (x) : LieSupportProjector lo hi (Φ x) := by
  obtain ⟨A, C, _, _, arg, rel, -, -, e⟩ := h
  rw [e]
  exact LieSupportProjector.pol_100 fun a _ => LieSupportProjector.witt_filtration_finset_prod fun c _ => (rel c).f670928 hV _
omit V in
lemma Val.affine_relation_system : Val.aeval_zero_of_universal_vanishing.AffineRelationSystem D lo hi :=
  fun t => t.elim

lemma joint_weight_filtration_of_coordinate_dependence [Nonempty ι] {J : Type} [Fintype J] {w : ℕ} {a : (ι → F) → J → F}
    {o : (ι → F) → Fin w → F}
    (ha : ∀ j, depends_on_one_coordinate (a · j)) (ho : ∀ i, depends_on_one_coordinate (o · i)) :
    joint_weight_filtration (1000 * (card J + w + 1)) fun x => algebraic_independent_of_adjoin_eq_top (integral_field_realization_norm_of_coords (o x) = wt (a x)) :=
  growth_le_of_power_bound (Pol_100.count_1 ha ho) (by omega)
lemma joint_weight_bound_1 [Nonempty ι] {J : Type} [Fintype J] {v w : ℕ} {a : (ι → F) → J → Fin v → F}
    {o : (ι → F) → Fin w → F} (ha : ∀ j i, depends_on_one_coordinate (a · j i)) (ho : ∀ i, depends_on_one_coordinate (o · i)) :
    joint_weight_filtration (1000 * (card J * (v + 1) + w + 1)) fun x => algebraic_independent_of_adjoin_eq_top (integral_field_realization_norm_of_coords (o x) = ∑ j, integral_field_realization_norm_of_coords (a x j)) :=
  growth_le_of_power_bound (Pol_100.weight_filtration_coordinate_sum ha ho) (by generalize card J * (v + 1) = m; omega)
lemma weight_threshold_indicator_bound {J : Type} [Fintype J] {a : (ι → F) → J → F} (ha : ∀ j, depends_on_one_coordinate (a · j)) (σ : ℕ)
    (blo_104 : card J ≤ 2 ^ T) : has_prescribed_valuation_exponents (10 ^ 5 * (card J + (T + 1) ^ 2)) fun x : modular_matrix_space T → ι → F =>
      algebraic_independent_of_adjoin_eq_top (∑ g, wt (a (x g)) ≤ σ) :=
  prescribed_exponents_mono_congr (Pol_100.ultrascale_sqrt_bound ha σ blo_104) (by generalize card J + (T + 1) ^ 2 = m; omega) fun _ => rfl
lemma weight_filtration_threshold_vector [Nonempty ι] {n w : ℕ} {a : (ι → F) → Fin w → F} {o : (ι → F) → Fin n → F}
    (ha : ∀ i, depends_on_one_coordinate (a · i)) (ho : ∀ i, depends_on_one_coordinate (o · i)) :
    joint_weight_filtration (1000 * (n + w + 1)) fun x => algebraic_independent_of_adjoin_eq_top (∀ j, o x j = algebraic_independent_of_adjoin_eq_top (j.1 < integral_field_realization_norm_of_coords (a x))) :=
  growth_le_of_power_bound (Pol_100.residual_coordinate_dependence ha ho) (by omega)

namespace differential_height_family_condition
variable {Φ Ψ : I → (modular_matrix_space T → ι → F) → DifferentialHeightData}
lemma reindex_bounded_family {Θ : (modular_matrix_space T → ι → F) → DifferentialHeightData} (h : has_prescribed_valuation_exponents s Θ) : differential_height_family_condition s 0 fun _ : I => Θ :=
  ⟨Empty, inferInstance, _, fun _ _ => Empty.elim, by simp,
    prescribed_exponents_comp_coordinatewise (f := (· ∘ Sum.inr)) h fun i => depends_on_one_coordinate.exists_complex_lattice_realization (Sum.inr i), fun _ _ => rfl⟩
lemma exists_column_choice_for_det_product {f : (ι → F) → DifferentialHeightData} (h : joint_weight_filtration s f) :
    differential_height_family_condition s 0 fun (_ : I) (x : modular_matrix_space T → ι → F) => ∏ g, f (x g) :=
  reindex_bounded_family (prescribed_exponents_mono_congr (prescribed_exponents_of_prefix_permutation (joint_weight_filtration_reindex h fun i => ((0 : modular_matrix_space T), i))) le_rfl fun x => by simp)
lemma mono (h : differential_height_family_condition s α Φ) (a : s ≤ s') (b : α ≤ α') (e : ∀ i x, Φ i x = Ψ i x) : differential_height_family_condition s' α' Ψ := by
  obtain ⟨D, _, Θ, d, hD, hΘ, r⟩ := h
  exact ⟨D, _, Θ, d, hD.trans b, prescribed_exponents_mono_congr hΘ a fun _ => rfl, fun i x => Eq.trans (r i x) (e i x)⟩
lemma pro_100 {I' : Type} (h : differential_height_family_condition s α Φ) (r : I' → I) : differential_height_family_condition s α fun i => Φ (r i) := by
  obtain ⟨D, _, Θ, d, hD, hΘ, e⟩ := h
  exact ⟨D, _, Θ, fun i => d (r i), hD, hΘ, fun i => e (r i)⟩
lemma comp (h : differential_height_family_condition s α Φ) (f : (κ → F) → ι → F) (hf : ∀ i, depends_on_one_coordinate (f · i)) :
    differential_height_family_condition s α fun i x => Φ i fun g => f (x g) := by
  obtain ⟨D, _, Θ, d, hD, hΘ, r⟩ := h
  refine ⟨D, _, _, d, hD, prescribed_exponents_comp_coordinatewise (f := fun z => Sum.elim (z ∘ Sum.inl) (f (z ∘ Sum.inr))) hΘ ?_,
    fun i x => r _ _⟩
  rintro (c | i)
  exacts [depends_on_one_coordinate.exists_complex_lattice_realization (Sum.inl c), (hf i).exists_polynomial_lift_with_support Sum.inr]
lemma exists_polynomial_lift_with_support (h : differential_height_family_condition s α Φ) (r : ι → κ) : differential_height_family_condition s α fun i x => Φ i fun g j => x g (r j) :=
  h.comp (fun z j => z (r j)) fun j => depends_on_one_coordinate.exists_complex_lattice_realization (r j)
lemma mul (h : differential_height_family_condition s α Φ) (h' : differential_height_family_condition s' α' Ψ) : differential_height_family_condition (s + s') (α + α') fun i x => Φ i x * Ψ i x := by
  obtain ⟨D, _, Θ, d, hD, hΘ, r⟩ := h
  obtain ⟨D', _, scale_eq_1, d', hD', h_ne_zero_973, r'⟩ := h'
  refine ⟨D ⊕ D', _, _, fun i g => Sum.elim (d i g) (d' i g), by rw [Fintype.card_sum]; omega,
    real_matrix_map_mul (prescribed_exponents_comp_coordinatewise (f := fun z => Sum.elim (z ∘ Sum.inl ∘ Sum.inl) (z ∘ Sum.inr)) hΘ ?_)
      (prescribed_exponents_comp_coordinatewise (f := fun z => Sum.elim (z ∘ Sum.inl ∘ Sum.inr) (z ∘ Sum.inr)) h_ne_zero_973 ?_),
    fun i x => congrArg₂ (· * ·) (r i x) (r' i x)⟩
  all_goals rintro (c | j) <;> exact depends_on_one_coordinate.exists_complex_lattice_realization _
lemma witt_filtration_finset_prod {J : Type} [Fintype J] {Φ : J → I → (modular_matrix_space T → ι → F) → DifferentialHeightData} (h : ∀ j, differential_height_family_condition s α (Φ j)) :
    differential_height_family_condition (card J * s) (card J * α) fun i x => ∏ j, Φ j i x := by
  have key (S : Finset J) : differential_height_family_condition (#S * s) (#S * α) fun i x => ∏ j ∈ S, Φ j i x := by
    induction S using Finset.induction_on with
    | empty => exact (exists_column_choice_for_det_product (joint_weight_filtration_one (s := 0))).mono (by simp) (by simp) fun _ _ => by simp
    | @insert a S ha ih =>
      exact ((h a).mul ih).mono (by simp [ha, add_mul, add_comm]) (by simp [ha, add_mul, add_comm])
        fun i x => (prod_insert (f := (Φ · i x)) ha).symm
  simpa using key univ
lemma pol_100 [Fintype κ] {Φ : I → (modular_matrix_space T → ι ⊕ κ → F) → DifferentialHeightData} (h : differential_height_family_condition s α Φ) :
    differential_height_family_condition (card κ + s) α fun i x => ∑ b : modular_matrix_space T → κ → F, Φ i fun g => Sum.elim (x g) (b g) := by
  obtain ⟨D, _, Θ, d, hD, hΘ, r⟩ := h
  refine ⟨D, _, _, d, hD, prescribed_exponents_sum (prescribed_exponents_comp_coordinatewise (f := fun z =>
    Sum.elim (z ∘ Sum.inl ∘ Sum.inl) (Sum.elim (z ∘ Sum.inl ∘ Sum.inr) (z ∘ Sum.inr))) hΘ ?_),
    fun i x => sum_congr rfl fun b _ => r i _⟩
  rintro (c | i | k) <;> exact depends_on_one_coordinate.exists_complex_lattice_realization _
lemma block_perturbation_estimate [Fintype κ] {Φ : I → (modular_matrix_space T → ι ⊕ κ → F) → DifferentialHeightData} (h : differential_height_family_condition s α Φ) (c : I → modular_matrix_space T → κ → F) :
    differential_height_family_condition s (α + card κ) fun i x => Φ i fun g => Sum.elim (x g) (c i g) := by
  obtain ⟨D, _, Θ, d, hD, hΘ, r⟩ := h
  refine ⟨D ⊕ κ, _, _, fun i g => Sum.elim (d i g) (c i g), by rw [Fintype.card_sum]; omega,
    prescribed_exponents_comp_coordinatewise (f := fun z =>
      Sum.elim (z ∘ Sum.inl ∘ Sum.inl) (Sum.elim (z ∘ Sum.inr) (z ∘ Sum.inl ∘ Sum.inr))) hΘ ?_,
    fun i x => r i _⟩
  rintro (a | i | k) <;> exact depends_on_one_coordinate.exists_complex_lattice_realization _
omit V in
lemma lift' {V V' : Val} (h : V.Le V') (H : @differential_height_family_condition V _ _ _ s α Φ) : @differential_height_family_condition V' _ _ _ s α Φ := by
  obtain ⟨D, _, Θ, d, hD, hΘ, r⟩ := H
  exact ⟨D, _, Θ, d, hD, has_prescribed_valuation_exponents.lift' h hΘ, r⟩
lemma finite_family_of_curried_bounds [Fintype κ] (adjoint_relation_of_local_coordinates : 10 ^ 8 ≤ T) {f : I → (modular_matrix_space T × κ → F) → DifferentialHeightData}
    (h : ∀ i, differential_data_joint_weight_filtration (x * 2 ^ T) (f i))
    (h1 : card κ < x) (h2 : x ≤ 2 ^ T) :
    differential_height_family_condition (x * T ^ 4) (x * T ^ 2) fun i (y : modular_matrix_space T → κ → F) => f i fun p => y p.1 p.2 := by
  have T1 : 100000000 ≤ T := by simpa using adjoint_relation_of_local_coordinates
  have := T.lt_two_pow_self
  obtain ⟨D, _, Θ, hD, hΘ, hU⟩ :=
    finite_family_condition_holds_4 κ T x (T + 2) (by rw [pow_succ, pow_succ]; omega) (by omega)
  choose d hd using fun i => hU (f i) (h i)
  refine ⟨D, _, Θ, d, hD.trans ?_, prescribed_exponents_mono_congr hΘ ?_ fun _ => rfl, hd⟩
  · calc _ ≤ 100 * (2 * x) * (3 * T) := by gcongr <;> omega
      _ ≤ x * T ^ 2 := by nlinarith [Nat.mul_le_mul_left (x * T) (show 600 ≤ T by omega)]
  · calc _ ≤ 10 ^ 6 * (2 * x) * (3 * T) ^ 3 := by gcongr <;> omega
      _ ≤ x * T ^ 4 := by nlinarith [Nat.mul_le_mul_left (x * T ^ 3) (show 54000000 ≤ T by omega)]
lemma fif_100 [Fintype κ] (adjoint_relation_of_local_coordinates : 10 ^ 8 ≤ T) {μ : Type} [Fintype μ]
    {Φ : I → (modular_matrix_space T → ι ⊕ κ → F) → DifferentialHeightData} (H : differential_height_family_condition s α Φ)
    (r : μ → ι) (G : I → (modular_matrix_space T × μ → F) → modular_matrix_space T × κ → F) (h : ∀ i, Mie_100 (x * 2 ^ T) (G i))
    (h1 : card μ + card κ < x) (h2 : x ≤ 2 ^ T) : differential_height_family_condition (x + (x * T ^ 4 + s)) (x * T ^ 2 + α)
      fun i y => Φ i fun g => Sum.elim (y g) fun k => G i (fun p => y p.1 (r p.2)) (g, k) := by
  have hp := finite_family_of_curried_bounds (κ := μ ⊕ κ) adjoint_relation_of_local_coordinates
    (fun i => joint_weight_filtration_reindex (V₀ := Val.aeval_zero_of_universal_vanishing) (h i) (Equiv.prodSumDistrib _ _ _).symm)
    (by simpa using h1) h2
  refine (((hp.exists_polynomial_lift_with_support (Sum.map r id)).mul H).pol_100).mono (Nat.add_le_add_right (by omega) _) le_rfl
    fun i y => (sum_congr rfl fun b _ => ?_).trans (sum_indicator_eq_mul
      (fun g k => G i (fun p => y p.1 (r p.2)) (g, k)) fun b => Φ i fun g => Sum.elim (y g) (b g))
  try dsimp only
  congr 1
  exact indicator_congr ⟨fun e => by ext g k; exact congrFun e (g, k), by rintro rfl; rfl⟩
end differential_height_family_condition

end
end Ari_102.PolynomialEliminationData
