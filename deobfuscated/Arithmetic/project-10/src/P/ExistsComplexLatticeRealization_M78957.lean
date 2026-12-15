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
lemma lattice_operation_condition.exists_complex_lattice_realization (i : ι) : lattice_operation_condition fun x : ι → BoundedLatticePairs l => x i := ⟨some i, fun _ => rfl⟩
omit [Val] in
lemma lattice_operation_condition.opt (o : Option κ) (r : κ → ι) : lattice_operation_condition fun x : ι → BoundedLatticePairs l => o.elim 0 fun k => x (r k) :=
  ⟨o.map r, fun _ => by cases o <;> rfl⟩

lemma joint_weight_filtration_finite_sum {J : Type} [Fintype J] {Φ : J → (ι → F) → DifferentialHeightData} (h : ∀ c, joint_weight_filtration s (Φ c)) :
    joint_weight_filtration (card J + (8 * 2 ^ card J + card J * (10 * s))) fun x => ∑ c, Φ c x := by
  have h_loc_19803 := joint_weight_filtration_reindex (admissible_scalar_image J fun b => algebraic_independent_of_adjoin_eq_top (∃ c, b = Pi.single c 1)) (Sum.inr : J → ι ⊕ J)
  have gate := joint_weight_filtration_prod fun c => finite_configuration_condition_holds_2 _ _ _ _ (depends_on_one_coordinate.exists_complex_lattice_realization (Sum.inr c : ι ⊕ J)) (joint_weight_filtration_reindex (h c) Sum.inl)
  refine joint_weight_filtration_congr (joint_weight_sum (h_loc_19803.mul gate)) fun x => ?_
  refine Fintype.sum_of_injective (fun c => Pi.single c (1 : F)) (fun c c' e => ?_) _ _ (fun b hb => ?_) fun c => ?_
  · by_contra eva_108
    simpa [eva_108] using congrFun e c
  · exact mul_eq_zero_of_left (indicator_eq_zero_of_not fun ⟨c, e⟩ => hb ⟨c, e.symm⟩) _
  · rw [indicator_eq_one_of_true ⟨c, rfl⟩, one_mul, Fintype.prod_eq_single c fun c' hc => by simp [hc]]
    simp

namespace height_data_bound
variable {f g : (ι → BoundedLatticePairs l) → DifferentialHeightData}

lemma mono (h : height_data_bound D j s f) (hs : s ≤ s') : height_data_bound D j s' f :=
  ⟨growth_le_of_power_bound h.1 hs, fun a => ⟨(h.2 a).1, (h.2 a).2.trans (pow_le_pow_right₀ one_le_two (by omega))⟩⟩

lemma congr (h : height_data_bound D j s f) (e : ∀ a, g a = f a) : height_data_bound D j s g := by rwa [funext e]

lemma comp [Nonempty κ] (h : height_data_bound D j s f) {t : (κ → BoundedLatticePairs l) → ι → BoundedLatticePairs l} (ht : ∀ i, lattice_operation_condition (t · i)) :
    height_data_bound D j s fun x => f (t x) := by
  refine ⟨joint_weight_filtration.comp h.1 (g := fun x q => t (fun k p => x (k, p)) q.1 q.2) fun q => ?_, fun a => h.2 _⟩
  obtain ⟨r, hr⟩ := ht q.1
  simp only [hr]
  cases r with
  | none => exact depends_on_one_coordinate.const 0
  | some k => exact depends_on_one_coordinate.exists_complex_lattice_realization (k, q.2)

lemma witt_filtration_finset_prod {J : Type} [Fintype J] {f : J → (ι → BoundedLatticePairs l) → DifferentialHeightData} (h : ∀ c, height_data_bound D j s (f c)) :
    height_data_bound D j (card J * s) fun x => ∏ c, f c x := by
  refine ⟨joint_weight_filtration_prod fun c => (h c).1, fun a => ⟨LieSupportProjector.witt_filtration_finset_prod fun c _ => ((h c).2 a).1, (size_prod_le ..).trans ?_⟩⟩
  refine (prod_le_prod₀ (fun c _ => matrix_norm_nonneg ..) fun c _ => ((h c).2 a).2).trans_eq ?_
  rw [prod_const, ← pow_mul, card_univ]
  congr 1; ring

private lemma sum_weight_le_pow {J : Type} [Fintype J] {w : J → DifferentialHeightData} {n : ℕ} (blo_104 : card J ≤ 2 ^ n)
    (h : ∀ c, isi_100 D (w c) ≤ 2 ^ (2 * s)) (hs : n + 2 * s ≤ 2 * s') : isi_100 D (∑ c, w c) ≤ 2 ^ (2 * s') := by
  refine (differential_height_data_sum_le ..).trans ((sum_le_card_nsmul _ _ _ fun c _ => h c).trans ?_)
  have hJ' : (card J : ℝ) ≤ 2 ^ n := by exact_mod_cast blo_104
  rw [card_univ, nsmul_eq_mul]
  calc _ ≤ (2 : ℝ) ^ n * 2 ^ (2 * s) := by gcongr
    _ ≤ _ := by rw [← pow_add]; exact pow_le_pow_right₀ one_le_two hs

lemma pol_100 {B : Type} [Fintype B] {f : (ι ⊕ B → BoundedLatticePairs l) → DifferentialHeightData} (h : height_data_bound D j s f) :
    height_data_bound D j (card B * 2 ^ l + s) fun x => ∑ b : B → BoundedLatticePairs l, f (Sum.elim x b) := by
  refine ⟨?_, fun a => ⟨LieSupportProjector.pol_100 fun b _ => (h.2 _).1,
    sum_weight_le_pow (n := card B * 2 ^ l) (by simp [← pow_mul, mul_comm]) (fun b => (h.2 _).2) (by omega)⟩⟩
  refine joint_weight_filtration_congr (growth_le_of_power_bound (joint_weight_sum (B := B × modular_matrix_space l) (joint_weight_filtration_reindex h.1
    fun y => y.1.elim (fun i => .inl (i, y.2)) fun b => .inr (b, y.2))) (by simp)) fun x => ?_
  refine ((Equiv.curry B (modular_matrix_space l) F).sum_comp _).symm.trans (sum_congr rfl fun u _ => congrArg _ ?_)
  ext (i | i) <;> rfl

lemma add {J : Type} [Fintype J] {f : J → (ι → BoundedLatticePairs l) → DifferentialHeightData} (h : ∀ c, height_data_bound D j s (f c)) :
    height_data_bound D j (card J + (8 * 2 ^ card J + card J * (10 * s))) fun x => ∑ c, f c x := by
  refine ⟨joint_weight_filtration_finite_sum fun c => (h c).1, fun a => ⟨LieSupportProjector.pol_100 fun c _ => ((h c).2 a).1, ?_⟩⟩
  rcases isEmpty_or_nonempty J with _ | _
  · simp
  have := Nat.mul_le_mul_right (10 * s) (Fintype.card_pos (α := J))
  exact sum_weight_le_pow Nat.lt_two_pow_self.le (fun c => ((h c).2 a).2) (by omega)

lemma eq {J : Type} [Fintype J] (a b : J → ι) :
    height_data_bound D j (card J * 2 ^ l) fun x : ι → BoundedLatticePairs l => algebraic_independent_of_adjoin_eq_top (∀ c, x (a c) = x (b c)) := by
  refine ⟨?_, fun x => ⟨(is_admissible_scalar.algebraic_independent_of_adjoin_eq_top _).f670928, (integral_bound_le_one _).trans (one_le_pow₀ one_le_two)⟩⟩
  refine joint_weight_filtration_congr (growth_le_of_power_bound (joint_weight_filtration_forall fun c => joint_weight_filtration_forall fun p : modular_matrix_space l => joint_weight_filtration_ternary (depends_on_one_coordinate.exists_complex_lattice_realization (a c, p)) (depends_on_one_coordinate.exists_complex_lattice_realization (b c, p))
    (depends_on_one_coordinate.exists_complex_lattice_realization (a c, p)) fun u v _ => u = v) (by simp)) fun x => indicator_congr ?_
  simp only [funext_iff]

end height_data_bound

end
end Ari_102.PolynomialEliminationData.dedekind_bound_1
