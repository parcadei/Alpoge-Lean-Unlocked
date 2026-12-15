module
public import P.ProjectiveGeneratorsTrdegBound_M88508

@[expose] public section

namespace Ari_102.PolynomialEliminationData.dedekind_bound_1
open Finset FiniteCombinatorics_1 Classical
open FiniteModularCombinatorics (modular_matrix_space)
open W (F)
open Comp (depends_on_one_coordinate integral_field_realization_norm_of_coords valuation_nat_cast_eq_one_of_ne_zero decode_encode_of_lt_two_pow binary_encoding_lt_two_pow binary_encoding_injective binary_encoding_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

variable [Val] {ι κ : Type} {D j l s s' : ℕ}

def height_data_bound (D j s : ℕ) (f : (ι → BoundedLatticePairs l) → DifferentialHeightData) : Prop :=
  auxiliary_coefficient_polynomial s f ∧ ∀ a, LieSupportProjector j (j + 1) (f a) ∧ isi_100 D (f a) ≤ 2 ^ (2 * s)

def lattice_operation_condition (g : (ι → BoundedLatticePairs l) → BoundedLatticePairs l) : Prop := ∃ r : Option ι, ∀ x, g x = r.elim 0 x

omit [Val] in
lemma lattice_operation_condition.exists_complex_lattice_realization (i : ι) : lattice_operation_condition fun x : ι → BoundedLatticePairs l => x i :=
  ⟨some i, fun _ => rfl⟩
omit [Val] in
lemma lattice_operation_condition.opt (o : Option κ) (r : κ → ι) : lattice_operation_condition fun x : ι → BoundedLatticePairs l => o.elim 0 fun k => x (r k) :=
  ⟨o.map r, fun _ => by cases o <;> rfl⟩

private lemma local_test_prod_le {D s : ℕ} {J : Type} [Fintype J] {f : J → DifferentialHeightData} (h : ∀ c, isi_100 D (f c) ≤ 2 ^ (2 * s)) :
    isi_100 D (∏ c, f c) ≤ 2 ^ (2 * (card J * s)) :=
  (size_prod_le _ _).trans <| (prod_le_prod₀ (fun c _ => matrix_norm_nonneg _ _) fun c _ => h c).trans <| by
    rw [prod_const, card_univ, ← pow_mul]; ring_nf; rfl

private lemma integral_test_sum_le_pow {D k m : ℕ} {B : Type} [Fintype B] {f : B → DifferentialHeightData} (hc : card B ≤ 2 ^ k)
    (h : ∀ b, isi_100 D (f b) ≤ 2 ^ m) : isi_100 D (∑ b, f b) ≤ 2 ^ (k + m) :=
  (differential_height_data_sum_le _ _).trans <| (sum_le_card_nsmul _ _ _ fun b _ => h b).trans <| by
    rw [nsmul_eq_mul, card_univ, pow_add]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)

lemma joint_weight_filtration_finite_sum {J : Type} [Fintype J] {Φ : J → (ι → F) → DifferentialHeightData} (h : ∀ c, joint_weight_filtration s (Φ c)) :
    joint_weight_filtration (card J + (8 * 2 ^ card J + card J * (10 * s))) fun x => ∑ c, Φ c x := by
  have hg : ∀ c, joint_weight_filtration (10 * s) fun z : ι ⊕ J → F => if z (.inr c) = 1 then Φ c (fun i => z (.inl i)) else 1 :=
    fun c => finite_configuration_condition_holds_2 _ _ _ _ ⟨.inr c, id, fun _ => rfl⟩ (joint_weight_filtration_reindex (h c) Sum.inl)
  have hb := joint_weight_filtration_reindex (admissible_scalar_image J fun b => algebraic_independent_of_adjoin_eq_top (∃ c, b = Pi.single c 1)) (Sum.inr : J → ι ⊕ J)
  refine joint_weight_filtration_congr (joint_weight_sum (hb.mul (joint_weight_filtration_prod hg))) fun x => Fintype.sum_of_injective (fun c => Pi.single c 1)
    (fun c c' e => by_contra fun hc => by simpa [Pi.single_apply, Ne.symm hc] using congrFun e c') _ _ (fun b hb => ?_) fun c => ?_
  · rw [indicator_eq_zero_of_not fun ⟨c, e⟩ => hb ⟨c, e.symm⟩, zero_mul]
  · rw [indicator_eq_one_of_true ⟨c, rfl⟩, one_mul, prod_eq_single c (fun c' _ hc => by simp [hc]) (by simp)]
    simp

namespace height_data_bound
variable {f g : (ι → BoundedLatticePairs l) → DifferentialHeightData}

lemma mono (h : height_data_bound D j s f) (hs : s ≤ s') : height_data_bound D j s' f :=
  ⟨growth_le_of_power_bound h.1 hs, fun a => ⟨(h.2 a).1, (h.2 a).2.trans (pow_le_pow_right₀ one_le_two (by omega))⟩⟩

lemma congr (h : height_data_bound D j s f) (e : ∀ a, g a = f a) : height_data_bound D j s g :=
  ⟨joint_weight_filtration_congr h.1 fun _ => e _, fun a => e a ▸ h.2 a⟩

lemma comp [Nonempty κ] (h : height_data_bound D j s f) {t : (κ → BoundedLatticePairs l) → ι → BoundedLatticePairs l} (ht : ∀ i, lattice_operation_condition (t · i)) :
    height_data_bound D j s fun x => f (t x) := by
  refine ⟨h.1.comp (g := fun y matrix_family_bilinear_form => t (fun k p => y (k, p)) matrix_family_bilinear_form.1 matrix_family_bilinear_form.2) fun matrix_family_bilinear_form => ?_, fun a => h.2 _⟩
  obtain ⟨r, hr⟩ := ht matrix_family_bilinear_form.1
  cases r with
  | none => exact ⟨(Classical.arbitrary κ, matrix_family_bilinear_form.2), fun _ => 0, fun y => by simp [hr]⟩
  | some k => exact ⟨(k, matrix_family_bilinear_form.2), id, fun y => by simp [hr]⟩

lemma witt_filtration_finset_prod {J : Type} [Fintype J] {f : J → (ι → BoundedLatticePairs l) → DifferentialHeightData} (h : ∀ c, height_data_bound D j s (f c)) :
    height_data_bound D j (card J * s) fun x => ∏ c, f c x :=
  ⟨joint_weight_filtration_prod fun c => (h c).1, fun a => ⟨LieSupportProjector.witt_filtration_finset_prod fun c _ => ((h c).2 a).1, local_test_prod_le fun c => ((h c).2 a).2⟩⟩

lemma pol_100 {B : Type} [Fintype B] {f : (ι ⊕ B → BoundedLatticePairs l) → DifferentialHeightData} (h : height_data_bound D j s f) :
    height_data_bound D j (card B * 2 ^ l + s) fun x => ∑ b : B → BoundedLatticePairs l, f (Sum.elim x b) := by
  have hc : card (B × modular_matrix_space l) = card B * 2 ^ l := by simp
  have hr := joint_weight_filtration_reindex h.1 fun matrix_family_bilinear_form : (ι ⊕ B) × modular_matrix_space l =>
    (matrix_family_bilinear_form.1.elim (fun i => .inl (i, matrix_family_bilinear_form.2)) fun b => .inr (b, matrix_family_bilinear_form.2) : ι × modular_matrix_space l ⊕ B × modular_matrix_space l)
  refine ⟨joint_weight_filtration_congr (hc ▸ joint_weight_sum hr) fun y => Fintype.sum_equiv (Equiv.curry _ _ _).symm _ _ fun b => ?_,
    fun a => ⟨LieSupportProjector.pol_100 fun b _ => (h.2 _).1, ?_⟩⟩
  · congr 1; funext i p; cases i <;> rfl
  · refine (integral_test_sum_le_pow (k := card B * 2 ^ l) (by simp [← pow_mul, mul_comm]) fun b => (h.2 _).2).trans
      (pow_le_pow_right₀ one_le_two (by nlinarith [Nat.zero_le (card B * 2 ^ l)]))

lemma add {J : Type} [Fintype J] {f : J → (ι → BoundedLatticePairs l) → DifferentialHeightData} (h : ∀ c, height_data_bound D j s (f c)) :
    height_data_bound D j (card J + (8 * 2 ^ card J + card J * (10 * s))) fun x => ∑ c, f c x := by
  refine ⟨joint_weight_filtration_finite_sum fun c => (h c).1, fun a => ⟨LieSupportProjector.pol_100 fun c _ => ((h c).2 a).1, ?_⟩⟩
  rcases isEmpty_or_nonempty J with blo_104 | blo_104
  · simp
  · have : 10 * s ≤ card J * (10 * s) := Nat.le_mul_of_pos_left _ Fintype.card_pos
    exact (integral_test_sum_le_pow Nat.lt_two_pow_self.le fun c => ((h c).2 a).2).trans
      (pow_le_pow_right₀ one_le_two (by generalize card J * (10 * s) = X at *; omega))

lemma eq {J : Type} [Fintype J] (a b : J → ι) :
    height_data_bound D j (card J * 2 ^ l) fun x : ι → BoundedLatticePairs l => algebraic_independent_of_adjoin_eq_top (∀ c, x (a c) = x (b c)) := by
  refine ⟨joint_weight_filtration.mono (joint_weight_filtration_forall fun c => joint_weight_filtration_forall fun p : modular_matrix_space l => joint_weight_filtration_ternary (f := fun y => y (a c, p)) (g := fun y => y (b c, p)) (k := fun y => y (a c, p))
      ⟨_, id, fun _ => rfl⟩ ⟨_, id, fun _ => rfl⟩ ⟨_, id, fun _ => rfl⟩ fun u v _ => u = v) (by simp)
      fun y => indicator_congr (by simp [funext_iff]), fun x => ⟨is_admissible_scalar.f670928 (by h_arg_5272), (integral_bound_le_one _).trans (one_le_pow₀ one_le_two)⟩⟩

end height_data_bound

end
end Ari_102.PolynomialEliminationData.dedekind_bound_1
