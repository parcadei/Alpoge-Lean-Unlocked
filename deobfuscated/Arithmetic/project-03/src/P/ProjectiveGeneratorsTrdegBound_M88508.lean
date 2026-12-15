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
  rcases f with f | c
  · exact (is_admissible_scalar.coe _).exists_uniform_weight_power_bound.trans one_le_two
  · simp only [padic_presentation_condition.ev, Sum.elim_inr]
    split_ifs
    exacts [determinant_semi_invariant_mono ((hV _).2.2 _), by simp]
lemma padic_presentation_condition.f670928 (f : padic_presentation_condition) (hV : V.AffineRelationSystem D lo hi) (v) : LieSupportProjector lo hi (f.ev v) := by
  rcases f with f | c
  · exact (is_admissible_scalar.coe _).f670928
  · simp only [padic_presentation_condition.ev, Sum.elim_inr]
    split_ifs
    exacts [mono_mem_lie_window _ (hV _).1 (hV _).2.1, is_admissible_scalar.tendsto_of_flat_valuation_transfer.f670928]

lemma joint_weight_filtration.exists_uniform_weight_power_bound {Φ : (ι → F) → DifferentialHeightData} (h : joint_weight_filtration s Φ) (hV : V.AffineRelationSystem D lo hi) (x) : isi_100 D (Φ x) ≤ 2 ^ (2 * s) := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := h
  have term : ∀ a : A → F, isi_100 D (∏ c, (rel c).ev fun t => Sum.elim x a (arg c t)) ≤ 2 ^ s := fun a =>
    calc _ ≤ _ := size_prod_le ..
      _ ≤ ∏ _c : C, (2 : ℝ) := prod_le_prod₀ (fun _ _ => matrix_norm_nonneg ..) fun c _ => (rel c).exists_uniform_weight_power_bound hV _
      _ ≤ 2 ^ s := by rw [prod_const, card_univ]; exact pow_le_pow_right₀ one_le_two h2
  rw [h3]
  calc _ ≤ _ := differential_height_data_sum_le ..
    _ ≤ ∑ _a : A → F, (2 : ℝ) ^ s := sum_le_sum fun a _ => term a
    _ = 2 ^ card A * 2 ^ s := by simp
    _ ≤ 2 ^ s * 2 ^ s := by gcongr; exact one_le_two
    _ = _ := by rw [← pow_add, two_mul]
lemma joint_weight_filtration.f670928 {Φ : (ι → F) → DifferentialHeightData} (h : joint_weight_filtration s Φ) (hV : V.AffineRelationSystem D lo hi) (x) : LieSupportProjector lo hi (Φ x) := by
  obtain ⟨A, C, _, _, arg, rel, -, -, h3⟩ := h
  rw [h3]
  exact LieSupportProjector.pol_100 fun a _ => LieSupportProjector.witt_filtration_finset_prod fun c _ => (rel c).f670928 hV _
omit V in
lemma Val.affine_relation_system : Val.aeval_zero_of_universal_vanishing.AffineRelationSystem D lo hi := fun t => t.elim

lemma joint_weight_filtration_of_coordinate_dependence [Nonempty ι] {J : Type} [Fintype J] {w : ℕ} {a : (ι → F) → J → F} {o : (ι → F) → Fin w → F}
    (ha : ∀ j, depends_on_one_coordinate (a · j)) (ho : ∀ i, depends_on_one_coordinate (o · i)) :
    joint_weight_filtration (1000 * (card J + w + 1)) fun x => algebraic_independent_of_adjoin_eq_top (integral_field_realization_norm_of_coords (o x) = wt (a x)) :=
  growth_le_of_power_bound (Pol_100.count_1 ha ho) (by omega)
lemma joint_weight_bound_1 [Nonempty ι] {J : Type} [Fintype J] {v w : ℕ} {a : (ι → F) → J → Fin v → F}
    {o : (ι → F) → Fin w → F} (ha : ∀ j i, depends_on_one_coordinate (a · j i)) (ho : ∀ i, depends_on_one_coordinate (o · i)) :
    joint_weight_filtration (1000 * (card J * (v + 1) + w + 1)) fun x => algebraic_independent_of_adjoin_eq_top (integral_field_realization_norm_of_coords (o x) = ∑ j, integral_field_realization_norm_of_coords (a x j)) :=
  growth_le_of_power_bound (Pol_100.weight_filtration_coordinate_sum ha ho) (by omega)
lemma weight_threshold_indicator_bound {J : Type} [Fintype J] {a : (ι → F) → J → F} (ha : ∀ j, depends_on_one_coordinate (a · j)) (σ : ℕ)
    (blo_104 : card J ≤ 2 ^ T) : has_prescribed_valuation_exponents (10 ^ 5 * (card J + (T + 1) ^ 2)) fun x : modular_matrix_space T → ι → F =>
      algebraic_independent_of_adjoin_eq_top (∑ g, wt (a (x g)) ≤ σ) := exists_nonzero_twisted_power_sum.mono (Pol_100.ultrascale_sqrt_bound ha σ blo_104) (by omega)
lemma weight_filtration_threshold_vector [Nonempty ι] {n w : ℕ} {a : (ι → F) → Fin w → F} {o : (ι → F) → Fin n → F} (ha : ∀ i, depends_on_one_coordinate (a · i))
    (ho : ∀ i, depends_on_one_coordinate (o · i)) : joint_weight_filtration (1000 * (n + w + 1)) fun x => algebraic_independent_of_adjoin_eq_top (∀ j, o x j = algebraic_independent_of_adjoin_eq_top (j.1 < integral_field_realization_norm_of_coords (a x))) :=
  growth_le_of_power_bound (Pol_100.residual_coordinate_dependence ha ho) (by omega)

namespace differential_height_family_condition
variable {Φ Ψ : I → (modular_matrix_space T → ι → F) → DifferentialHeightData}
lemma reindex_bounded_family {Θ : (modular_matrix_space T → ι → F) → DifferentialHeightData} (h : has_prescribed_valuation_exponents s Θ) : differential_height_family_condition s 0 fun _ : I => Θ :=
  ⟨Empty, inferInstance, _, 0, by simp, exists_nonzero_twisted_power_sum.comp (f := fun x i => x (.inr i)) h fun _ => .exists_complex_lattice_realization _, fun _ _ => rfl⟩
lemma exists_column_choice_for_det_product {f : (ι → F) → DifferentialHeightData} (h : joint_weight_filtration s f) : differential_height_family_condition s 0 fun (_ : I) (x : modular_matrix_space T → ι → F) => ∏ g, f (x g) := reindex_bounded_family (exists_nonzero_twisted_power_sum.loc h)
lemma mono (h : differential_height_family_condition s α Φ) (a : s ≤ s') (b : α ≤ α') (e : ∀ i x, Φ i x = Ψ i x) : differential_height_family_condition s' α' Ψ :=
  let ⟨D, i, Θ, d, p, q, r⟩ := h
  ⟨D, i, Θ, d, p.trans b, exists_nonzero_twisted_power_sum.mono q a, fun i x => (r i x).trans (e i x)⟩
lemma pro_100 {I' : Type} (h : differential_height_family_condition s α Φ) (r : I' → I) : differential_height_family_condition s α fun i => Φ (r i) :=
  let ⟨D, i, Θ, d, p, q, e⟩ := h
  ⟨D, i, Θ, fun i => d (r i), p, q, fun i => e (r i)⟩
lemma comp (h : differential_height_family_condition s α Φ) (f : (κ → F) → ι → F) (hf : ∀ i, depends_on_one_coordinate (f · i)) :
    differential_height_family_condition s α fun i x => Φ i fun g => f (x g) :=
  let ⟨D, i, _, d, p, q, r⟩ := h
  ⟨D, i, _, d, p, exists_nonzero_twisted_power_sum.comp (f := fun x => Sum.elim (fun i => x (.inl i)) (f fun i => x (.inr i))) q
    (by rintro (i | i); exacts [.exists_complex_lattice_realization _, (hf i).exists_polynomial_lift_with_support _]), fun _ _ => by exact r _ _⟩
lemma exists_polynomial_lift_with_support (h : differential_height_family_condition s α Φ) (r : ι → κ) : differential_height_family_condition s α fun i x => Φ i fun g j => x g (r j) := h.comp _ fun _ => .exists_complex_lattice_realization _
lemma mul (h : differential_height_family_condition s α Φ) (h' : differential_height_family_condition s' α' Ψ) : differential_height_family_condition (s + s') (α + α') fun i x => Φ i x * Ψ i x :=
  let ⟨D, _, _, d, p, q, r⟩ := h
  let ⟨D', _, _, d', p', q', r'⟩ := h'
  ⟨D ⊕ D', inferInstance, _, fun i g => Sum.elim (d i g) (d' i g), by simp; omega, exists_nonzero_twisted_power_sum.mul
    (exists_nonzero_twisted_power_sum.comp (f := fun x => Sum.elim (fun i => x (.inl (.inl i))) fun i => x (.inr i)) q
      (by rintro (_ | _) <;> exact .exists_complex_lattice_realization _))
    (exists_nonzero_twisted_power_sum.comp (f := fun x => Sum.elim (fun i => x (.inl (.inr i))) fun i => x (.inr i)) q'
      (by rintro (_ | _) <;> exact .exists_complex_lattice_realization _)),
    fun i x => by exact congrArg₂ (· * ·) (r i x) (r' i x)⟩
lemma witt_filtration_finset_prod {J : Type} [Fintype J] {Φ : J → I → (modular_matrix_space T → ι → F) → DifferentialHeightData} (h : ∀ j, differential_height_family_condition s α (Φ j)) :
    differential_height_family_condition (card J * s) (card J * α) fun i x => ∏ j, Φ j i x := by
  have key : ∀ S : Finset J, differential_height_family_condition (#S * s) (#S * α) fun i x => ∏ j ∈ S, Φ j i x := fun S => by
    induction S using Finset.induction_on with
    | empty => exact (exists_column_choice_for_det_product (s := 0) joint_weight_filtration_one).mono (by simp) (by simp) fun _ _ => by simp
    | insert j S hj ih =>
      exact ((h j).mul ih).mono (by rw [card_insert_of_notMem hj]; linarith)
        (by rw [card_insert_of_notMem hj]; linarith) fun _ _ => by rw [prod_insert hj]
  exact key univ
lemma pol_100 [Fintype κ] {Φ : I → (modular_matrix_space T → ι ⊕ κ → F) → DifferentialHeightData} (h : differential_height_family_condition s α Φ) :
    differential_height_family_condition (card κ + s) α fun i x => ∑ b : modular_matrix_space T → κ → F, Φ i fun g => Sum.elim (x g) (b g) :=
  let ⟨D, i, _, d, p, q, r⟩ := h
  ⟨D, i, _, d, p, exists_nonzero_twisted_power_sum.sum (exists_nonzero_twisted_power_sum.comp (f := fun x => Sum.elim (fun i => x (.inl (.inl i))) (Sum.elim
    (fun i => x (.inl (.inr i))) fun i => x (.inr i))) q (by rintro (_ | _ | _) <;> exact .exists_complex_lattice_realization _)),
    fun _ _ => sum_congr rfl fun _ _ => by exact r _ _⟩
lemma block_perturbation_estimate [Fintype κ] {Φ : I → (modular_matrix_space T → ι ⊕ κ → F) → DifferentialHeightData} (h : differential_height_family_condition s α Φ) (c : I → modular_matrix_space T → κ → F) :
    differential_height_family_condition s (α + card κ) fun i x => Φ i fun g => Sum.elim (x g) (c i g) :=
  let ⟨D, _, _, d, p, q, r⟩ := h
  ⟨D ⊕ κ, inferInstance, _, fun i g => Sum.elim (d i g) (c i g), by simpa,
    exists_nonzero_twisted_power_sum.comp (f := fun x => Sum.elim (fun i => x (.inl (.inl i)))
      (Sum.elim (fun i => x (.inr i)) fun i => x (.inl (.inr i)))) q (by rintro (_ | _ | _) <;> exact .exists_complex_lattice_realization _),
    fun _ _ => by exact r _ _⟩
omit V in
lemma lift' {V V' : Val} (h : V.Le V') (H : @differential_height_family_condition V _ _ _ s α Φ) : @differential_height_family_condition V' _ _ _ s α Φ :=
  let ⟨D, i, Θ, d, p, q, r⟩ := H
  ⟨D, i, Θ, d, p, @has_prescribed_valuation_exponents.lift' V _ _ _ V V' h Θ q, r⟩
lemma finite_family_of_curried_bounds [Fintype κ] (adjoint_relation_of_local_coordinates : 10 ^ 8 ≤ T) {f : I → (modular_matrix_space T × κ → F) → DifferentialHeightData} (h : ∀ i, differential_data_joint_weight_filtration (x * 2 ^ T) (f i))
    (h1 : card κ < x) (h2 : x ≤ 2 ^ T) :
    differential_height_family_condition (x * T ^ 4) (x * T ^ 2) fun i (y : modular_matrix_space T → κ → F) => f i fun p => y p.1 p.2 := by
  obtain ⟨D, i, Θ, a, b, c⟩ := finite_family_condition_holds_4 κ T x (T + 2)
    (by have := @Nat.lt_two_pow_self T; rw [pow_add]; omega) (by omega)
  choose d hd using fun i => c (f i) (h i)
  refine ⟨D, i, Θ, d, a.trans ?_, exists_nonzero_twisted_power_sum.mono b ?_, hd⟩
  · calc _ ≤ 100 * (2 * x) * (3 * T) := by gcongr <;> omega
      _ ≤ _ := by linarith [Nat.zero_le (x * T), Nat.mul_le_mul_left (x * T) adjoint_relation_of_local_coordinates]
  · calc _ ≤ 10 ^ 6 * (2 * x) * (3 * T) ^ 3 := by gcongr <;> omega
      _ ≤ _ := by linarith [Nat.zero_le (x * T ^ 3), Nat.mul_le_mul_left (x * T ^ 3) adjoint_relation_of_local_coordinates]
lemma fif_100 [Fintype κ] (adjoint_relation_of_local_coordinates : 10 ^ 8 ≤ T) {μ : Type} [Fintype μ] {Φ : I → (modular_matrix_space T → ι ⊕ κ → F) → DifferentialHeightData} (H : differential_height_family_condition s α Φ)
    (r : μ → ι) (G : I → (modular_matrix_space T × μ → F) → modular_matrix_space T × κ → F) (h : ∀ i, Mie_100 (x * 2 ^ T) (G i))
    (h1 : card μ + card κ < x) (h2 : x ≤ 2 ^ T) : differential_height_family_condition (x + (x * T ^ 4 + s)) (x * T ^ 2 + α)
      fun i y => Φ i fun g => Sum.elim (y g) fun k => G i (fun p => y p.1 (r p.2)) (g, k) :=
  (((finite_family_of_curried_bounds adjoint_relation_of_local_coordinates (fun i => @joint_weight_filtration_reindex Val.aeval_zero_of_universal_vanishing _ _ _ _ (h i) (Equiv.prodSumDistrib _ μ κ).symm) (by simpa) h2).exists_polynomial_lift_with_support
    (Sum.map r id)).mul H).pol_100.mono (by omega) le_rfl fun i y =>
    (sum_congr rfl fun b _ => congrArg (· * _) (indicator_congr (by simp [funext_iff]))).trans
      (sum_indicator_eq_mul (fun g k => G i (fun p => y p.1 (r p.2)) (g, k)) _)
end differential_height_family_condition

end
end Ari_102.PolynomialEliminationData
