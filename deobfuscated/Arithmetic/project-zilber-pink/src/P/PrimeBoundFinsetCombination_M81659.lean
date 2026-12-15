module
public import P.ExistsAdjoinCoeffsOfValuationCover_M16048
public import P.SubspaceDivisorData_M61141

@[expose] public section

namespace Ari_102.PolynomialEliminationData.FiniteConfigurations_1
open Finset FiniteCombinatorics_1 Classical
open FiniteModularCombinatorics (modular_matrix_space)
open W (F)
open Comp (depends_on_one_coordinate integral_field_realization_norm_of_coords valuation_nat_cast_eq_one_of_ne_zero decode_encode_of_lt_two_pow binary_encoding_lt_two_pow binary_encoding_injective binary_encoding_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

variable {H G polar_bilinear_form NormalizedWeightCoordinates N : Type} [Fintype H] [Fintype G] [Fintype polar_bilinear_form] [Fintype NormalizedWeightCoordinates] [Fintype N] {κ σ R l β ld r : ℕ}
  (T : DifferentialHeightFunctional H G NormalizedWeightCoordinates ((Bool × Fin β) × N) (Fin ld × N)) (fl : G → Equiv.Perm H) (ε : polar_bilinear_form × N ≃ modular_matrix_space l) (v₀ : H) (i₀ : G)
  (e : FiniteAdditiveEncoding κ H polar_bilinear_form NormalizedWeightCoordinates ((Bool × Fin β) × N) (modular_matrix_space l)) (e' : H × Bool × Fin β ≃ Fin r)

def prime_bound_finset_combination (x : H → Bool × Fin β → BoundedLatticePairs l) (b : polar_bilinear_form) (p : H × (Bool × Fin β) × N) : F := x p.1 p.2.1 (ε (b, p.2.2))

def lattice_height_data_2 (v : H) (a : Bool × Fin β ⊕ (Bool × G) × Fin (ld + 1) → BoundedLatticePairs l) : DifferentialHeightData :=
  algebraic_independent_of_adjoin_eq_top (∀ p, a (.inr (p, 0)) = a (.inr ((false, i₀), 0))) *
    ((if v = v₀ then T.coordinate_derivative_of_simple_root e (a (.inr ((false, i₀), 0))) else 1) * T.prime_ideal_extension_step e v (a (.inr ((false, i₀), 0)))
      (fun b p => a (.inl p.1) (ε (b, p.2))) fun b p => a (.inr (p.1, p.2.1.succ)) (ε (b, p.2.2)))

def lattice_height_data_1 (κ : ℕ) (s : finite_support_data) (v : H) (a : Bool × Fin β ⊕ (Bool × G) × Fin r → BoundedLatticePairs l) : DifferentialHeightData :=
  algebraic_independent_of_adjoin_eq_top (∀ p, (fun t => a (.inr (p, t))) = fun t => a (.inr ((false, i₀), t))) *
    (algebraic_independent_of_adjoin_eq_top (∀ t, a (.inr ((false, i₀), e' (v, t))) = a (.inl t)) *
      if v = v₀ then T.operator_family_lipschitz_bound fl κ s (prime_bound_finset_combination ε fun u t => a (.inr ((false, i₀), e' (u, t)))) else 1)

def bounded_pair_family_equiv : ((polar_bilinear_form → (H × G) × Fin ld × N → F) × (H × G → BoundedLatticePairs l)) ≃ (H × G → Fin (ld + 1) → BoundedLatticePairs l) where
  toFun u q := Fin.cons (u.2 q) fun t p => u.1 (ε.symm p).1 (q, t, (ε.symm p).2)
  invFun θ := (fun b p => θ p.1 p.2.1.succ (ε (b, p.2.2)), fun q => θ q 0)
  left_inv u := by simp
  right_inv θ := by
    funext q t
    induction t using Fin.cases <;> simp

variable {fl} in
lemma operator_sum_none (h : LocalSiegelChart fl) (x : H → Bool × Fin β → BoundedLatticePairs l) :
    ∑ θ : H × G → Fin (ld + 1) → BoundedLatticePairs l, ∏ v, lattice_height_data_2 T ε v₀ i₀ e v (Sum.elim (x v) fun q => θ (exi_102 fl v q.1) q.2) =
      T.operator_family_lipschitz_bound fl κ none (prime_bound_finset_combination ε x) := by
  have : Nonempty H := ⟨v₀⟩
  rw [← (bounded_pair_family_equiv ε).sum_comp, Fintype.sum_prod_type, ← T.ring fl e]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [lattice_height_data_2, bounded_pair_family_equiv, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr, Fin.cons_zero, Fin.cons_succ,
    Equiv.symm_apply_apply]
  refine (siegel_chart_product_identity h i₀ fun v y => (if v = v₀ then T.coordinate_derivative_of_simple_root e y else 1) *
    T.prime_ideal_extension_step e v y (fun b p => x v p.1 (ε (b, p.2))) fun b p => u b (exi_102 fl v p.1, p.2)).trans ?_
  simp only [Finset.prod_mul_distrib, Fintype.prod_ite_eq']
  rfl

variable {fl} in
lemma operator_sum_optional (h : LocalSiegelChart fl) (s : finite_support_data) (x : H → Bool × Fin β → BoundedLatticePairs l) :
    ∑ θ : H × G → Fin r → BoundedLatticePairs l, ∏ v, lattice_height_data_1 T fl ε v₀ i₀ e' κ s v (Sum.elim (x v) fun q => θ (exi_102 fl v q.1) q.2) =
      T.operator_family_lipschitz_bound fl κ s (prime_bound_finset_combination ε x) := by
  have : Nonempty H := ⟨v₀⟩
  refine (siegel_chart_product_identity h i₀ fun v (Θ : Fin r → BoundedLatticePairs l) => algebraic_independent_of_adjoin_eq_top (∀ t, Θ (e' (v, t)) = x v t) *
    if v = v₀ then T.operator_family_lipschitz_bound fl κ s (prime_bound_finset_combination ε fun u t => Θ (e' (u, t))) else 1).trans ?_
  have key : ∀ Θ : Fin r → BoundedLatticePairs l, (∀ v t, Θ (e' (v, t)) = x v t) ↔ Θ = fun i => x (e'.symm i).1 (e'.symm i).2 := by
    refine fun Θ => ⟨fun hΘ => funext fun i => ?_, by rintro rfl v t; simp⟩
    obtain ⟨⟨v, t⟩, rfl⟩ := e'.surjective i
    simp [hΘ]
  simp only [Finset.prod_mul_distrib, prod_indicator_eq_indicator_forall, Fintype.prod_ite_eq', key, sum_indicator_eq_mul, Equiv.symm_apply_apply]

variable [Val] {T} (hd : joint_weight_filtration 1 T.converges_adically) (wed_100 : ∀ v, joint_weight_filtration 1 (T.lift_residue_array v))
  (hF : EncodingSizeBounds H G polar_bilinear_form NormalizedWeightCoordinates ((Bool × Fin β) × N) (Fin ld × N) κ σ R)

lemma joint_filtration_ite_one {ι : Type} {s : ℕ} {Φ : (ι → F) → DifferentialHeightData} (h : joint_weight_filtration s Φ) (p : Prop) [Decidable p] :
    joint_weight_filtration s fun x => if p then Φ x else 1 := by
  by_cases hp : p
  · exact joint_weight_filtration_congr h fun x => by simp [hp]
  · exact joint_weight_filtration_congr joint_weight_filtration_one fun x => by simp [hp]

include hd wed_100 hF
lemma lattice_height_bound (v : H) :
    auxiliary_coefficient_polynomial ((2 * card G + 1) * 2 ^ l + 400404 * exists_adjoin_coeffs_of_valuation_cover (card polar_bilinear_form) R σ) (lattice_height_data_2 T ε v₀ i₀ e v) := by
  have : Nonempty ((Bool × Fin β ⊕ (Bool × G) × Fin (ld + 1)) × modular_matrix_space l) := ⟨(.inr ((false, i₀), 0), 0)⟩
  unfold auxiliary_coefficient_polynomial
  refine joint_weight_filtration.mono (joint_weight_filtration.mul (joint_weight_filtration_forall fun p => joint_weight_eq_indicator (f := fun x q => x (.inr (p, 0), q))
      (g := fun x q => x (.inr ((false, i₀), 0), q)) (fun _ => depends_on_one_coordinate.exists_complex_lattice_realization _) fun _ => depends_on_one_coordinate.exists_complex_lattice_realization _)
    (joint_weight_filtration.mul (joint_filtration_ite_one (specialization_coordinate_bound hd hF e (Θ := fun x q => x (.inr ((false, i₀), 0), q)) fun _ => depends_on_one_coordinate.exists_complex_lattice_realization _) (v = v₀))
      (coordinate_dependence_of_encoding wed_100 hF e v (Θ := fun x q => x (.inr ((false, i₀), 0), q))
        (x := fun x b p => x (.inl p.1, ε (b, p.2))) (w := fun x b p => x (.inr (p.1, p.2.1.succ), ε (b, p.2.2)))
        (fun _ => depends_on_one_coordinate.exists_complex_lattice_realization _) (fun _ _ => depends_on_one_coordinate.exists_complex_lattice_realization _) fun _ _ => depends_on_one_coordinate.exists_complex_lattice_realization _))) (le_of_eq ?_) fun x => rfl
  simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  ring

lemma lattice_height_filtered_bound (t₀ : Fin β) (s : finite_support_data) (v : H) :
    auxiliary_coefficient_polynomial ((2 * card G * r + 2 * β) * 2 ^ l + 402 * exists_adjoin_coeffs_of_valuation_cover (card polar_bilinear_form) R σ) (lattice_height_data_1 T fl ε v₀ i₀ e' κ s v) := by
  have : Nonempty ((Bool × Fin β ⊕ (Bool × G) × Fin r) × modular_matrix_space l) := ⟨(.inl (true, t₀), 0)⟩
  unfold auxiliary_coefficient_polynomial
  refine joint_weight_filtration.mono (joint_weight_filtration.mul (joint_weight_filtration_forall fun p => joint_weight_filtration_forall fun t => joint_weight_eq_indicator (f := fun x q => x (.inr (p, t), q))
      (g := fun x q => x (.inr ((false, i₀), t), q)) (fun _ => depends_on_one_coordinate.exists_complex_lattice_realization _) fun _ => depends_on_one_coordinate.exists_complex_lattice_realization _)
    (joint_weight_filtration.mul (joint_weight_filtration_forall fun t => joint_weight_eq_indicator (f := fun x q => x (.inr ((false, i₀), e' (v, t)), q))
      (g := fun x q => x (.inl t, q)) (fun _ => depends_on_one_coordinate.exists_complex_lattice_realization _) fun _ => depends_on_one_coordinate.exists_complex_lattice_realization _)
      (joint_filtration_ite_one (operator_bound_family hd wed_100 hF fl s (X := fun x b k => x (.inr ((false, i₀), e' (k.1, k.2.1)), ε (b, k.2.2)))
        fun _ _ => depends_on_one_coordinate.exists_complex_lattice_realization _) (v = v₀)))) (le_of_eq ?_) fun x => ?_
  · simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    ring
  · simp only [lattice_height_data_1]
    congr 1
    exact indicator_congr (forall_congr' fun p => funext_iff.symm)

include ε v₀ i₀ e in
lemma exists_siegel_chart_product_family {fl} (h : LocalSiegelChart fl) (hβ : 0 < β) : ∃ A : dedekind_bound_1.finite_family_index_3 (BoundedLatticePairs l) H G β ld,
    (∀ (x : H → Bool × Fin β → BoundedLatticePairs l) s, ∑ θ : H × G → Fin (dedekind_bound_1.support_complexity_bound (card H) β ld s) → BoundedLatticePairs l,
      ∏ v, A s v (Sum.elim (x v) fun q => θ (exi_102 fl v q.1) q.2) = T.operator_family_lipschitz_bound fl κ s (prime_bound_finset_combination ε x)) ∧
    ∀ s v, auxiliary_coefficient_polynomial ((2 * card G * (2 * β * card H + 1) + 2 * β + 1) * 2 ^ l + 400404 * exists_adjoin_coeffs_of_valuation_cover (card polar_bilinear_form) R σ) (A s v) := by
  have hc : card (H × Bool × Fin β) = 2 * β * card H := by simp [Fintype.card_prod]; ring
  let e' := Fintype.equivFinOfCardEq hc
  refine ⟨fun s => match s with
    | none => lattice_height_data_2 T ε v₀ i₀ e
    | some c => lattice_height_data_1 T fl ε v₀ i₀ e' κ (some c), fun x s => ?_, fun s v => ?_⟩
  · cases s with
    | none => exact operator_sum_none T ε v₀ i₀ e h x
    | some c => exact operator_sum_optional T ε v₀ i₀ e' h (some c) x
  · cases s with
    | none =>
      refine growth_le_of_power_bound (lattice_height_bound ε v₀ i₀ e hd wed_100 hF v) (Nat.add_le_add_right (Nat.mul_le_mul_right _ ?_) _)
      nlinarith
    | some c =>
      refine growth_le_of_power_bound (lattice_height_filtered_bound fl ε v₀ i₀ e' hd wed_100 hF ⟨0, hβ⟩ (some c) v) (add_le_add (Nat.mul_le_mul_right _ ?_) (by omega))
      nlinarith

end
end Ari_102.PolynomialEliminationData.FiniteConfigurations_1
