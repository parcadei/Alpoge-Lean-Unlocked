module

public import P.ProjectiveGeneratorsTrdegBound_M88508

@[expose] public section

namespace Ari_102.PolynomialEliminationData.prime_transform_condition
open Finset FiniteCombinatorics_1 Classical
open FiniteModularCombinatorics (modular_matrix_space)
open W (F)
open Comp (depends_on_one_coordinate integral_field_realization_norm_of_coords valuation_nat_cast_eq_one_of_ne_zero decode_encode_of_lt_two_pow binary_encoding_lt_two_pow binary_encoding_injective binary_encoding_eq_sum)
open Fintype (card)
noncomputable section
variable [Val]
variable {ι : Type} {T s s' : ℕ}

lemma sum_elim_evaluation {B : Type} [Fintype B] {p : (modular_matrix_space T → ι ⊕ B → F) → Prop} {q : (modular_matrix_space T → ι → F) → Prop}
    (h : has_prescribed_valuation_exponents s fun x => algebraic_independent_of_adjoin_eq_top (p x)) (f : (modular_matrix_space T → ι → F) → modular_matrix_space T → B → F)
    (e : ∀ x b, p (fun g => Sum.elim (x g) (b g)) ↔ b = f x ∧ q x) : has_prescribed_valuation_exponents (card B + s) fun x => algebraic_independent_of_adjoin_eq_top (q x) :=
  prescribed_exponents_mono_congr (prescribed_exponents_sum h) le_rfl fun x => (PolynomialEliminationData.h_arg_4220.sum_indicator_unique _ (e x)).symm

lemma bounded_exponents_and {p q : (modular_matrix_space T → ι → F) → Prop} (h : has_prescribed_valuation_exponents s fun x => algebraic_independent_of_adjoin_eq_top (p x)) (h' : has_prescribed_valuation_exponents s' fun x => algebraic_independent_of_adjoin_eq_top (q x)) :
    has_prescribed_valuation_exponents (s + s') fun x => algebraic_independent_of_adjoin_eq_top (p x ∧ q x) :=
  prescribed_exponents_mono_congr (real_matrix_map_mul h h') le_rfl fun _ => indicator_and_1 _ _

lemma product_weight_bound {J : Type} [Fintype J] {Θ : J → (modular_matrix_space T → ι → F) → DifferentialHeightData} (h : ∀ j, has_prescribed_valuation_exponents s (Θ j)) :
    has_prescribed_valuation_exponents (card J * s) fun x => ∏ j, Θ j x := by
  have key : ∀ S : Finset J, has_prescribed_valuation_exponents (#S * s) fun x => ∏ j ∈ S, Θ j x := fun S => by
    induction S using Finset.induction_on with
    | empty => exact prescribed_exponents_mono_congr (exists_nonzero_twisted_power_sum.loc (joint_weight_filtration_one (s := 0))) (by simp) fun _ => by simp
    | insert j S hj ih =>
      exact prescribed_exponents_mono_congr (real_matrix_map_mul (h j) ih) (by rw [card_insert_of_notMem hj]; linarith) fun _ => prod_insert hj
  exact key univ

lemma joint_indicator_bound {J : Type} [Fintype J] {p : J → (modular_matrix_space T → ι → F) → Prop} (h : ∀ j, has_prescribed_valuation_exponents s fun x => algebraic_independent_of_adjoin_eq_top (p j x)) :
    has_prescribed_valuation_exponents (card J * s) fun x => algebraic_independent_of_adjoin_eq_top (∀ j, p j x) :=
  prescribed_exponents_mono_congr (product_weight_bound h) le_rfl fun _ => residual_independence_product_formula _

lemma joint_filtration_forall {p : (ι → F) → Prop} (h : joint_weight_filtration s fun x => algebraic_independent_of_adjoin_eq_top (p x)) :
    has_prescribed_valuation_exponents s fun x : modular_matrix_space T → ι → F => algebraic_independent_of_adjoin_eq_top (∀ g, p (x g)) :=
  prescribed_exponents_mono_congr (exists_nonzero_twisted_power_sum.loc h) le_rfl fun _ => residual_independence_product_formula _

lemma translated_predicate_independence {p : (modular_matrix_space T × ι → F) → Prop} (h : joint_weight_filtration s fun x => algebraic_independent_of_adjoin_eq_top (p x)) :
    has_prescribed_valuation_exponents s fun x : modular_matrix_space T → ι → F => algebraic_independent_of_adjoin_eq_top (∀ g, p fun q => x (g + q.1) q.2) :=
  prescribed_exponents_mono_congr (prescribed_exponents_of_prefix_permutation h) le_rfl fun _ => residual_independence_product_formula _

def modular_agreement_count (f : modular_matrix_space T → ℕ) (S : Finset (Fin T)) (g : modular_matrix_space T) : ℕ :=
  ∑ U ∈ S.powerset, f (g + ∑ i ∈ U, Pi.single i 1)

omit [Val] in
lemma partial_sum_empty (f : modular_matrix_space T → ℕ) (g : modular_matrix_space T) : modular_agreement_count f ∅ g = f g := by simp [modular_agreement_count]

omit [Val] in
lemma subset_sum_insert (f : modular_matrix_space T → ℕ) {S : Finset (Fin T)} {i : Fin T} (hi : i ∉ S) (g : modular_matrix_space T) :
    modular_agreement_count f (insert i S) g = modular_agreement_count f S g + modular_agreement_count f S (g + Pi.single i 1) := by
  rw [modular_agreement_count, sum_powerset_insert hi]
  refine congrArg _ (sum_congr rfl fun U hU => ?_)
  rw [sum_insert fun h => hi (mem_powerset.1 hU h), add_assoc]

omit [Val] in
lemma partial_sum_univ (f : modular_matrix_space T → ℕ) (g : modular_matrix_space T) : modular_agreement_count f univ g = ∑ g', f g' := by
  have val : ∀ (U : Finset (Fin T)) (k : Fin T), (∑ i ∈ U, Pi.single i 1 : modular_matrix_space T) k = if k ∈ U then 1 else 0 :=
    fun U k => by simp [Finset.sum_apply, Pi.single_apply]
  have inj : Function.Injective fun U : Finset (Fin T) => g + ∑ i ∈ U, Pi.single i 1 := fun U U' h => by
    ext k
    have := congrFun (add_left_cancel h) k
    rw [val, val] at this
    by_cases h1 : k ∈ U <;> by_cases h2 : k ∈ U' <;> simp_all
  rw [modular_agreement_count, powerset_univ]
  exact ((Fintype.bijective_iff_injective_and_card _).2 ⟨inj, by simp⟩).sum_comp f

lemma residual_weight_bound_1 {w : ℕ} (S : Finset (Fin T)) : ∀ {ι : Type} [Nonempty ι] {a o : (ι → F) → Fin w → F},
    (∀ i, depends_on_one_coordinate (a · i)) → (∀ i, depends_on_one_coordinate (o · i)) → has_prescribed_valuation_exponents (#S * (7 * w + 1) + w) fun x : modular_matrix_space T → ι → F =>
      algebraic_independent_of_adjoin_eq_top (∀ g, integral_field_realization_norm_of_coords (o (x g)) = modular_agreement_count (fun g => integral_field_realization_norm_of_coords (a (x g))) S g) := by
  induction S using Finset.induction_on with
  | empty =>
    intro ι _ a o ha ho
    refine prescribed_exponents_mono_congr (joint_filtration_forall (joint_weight_eq_indicator ho ha)) (by simp) fun x => indicator_congr ?_
    simp only [partial_sum_empty, binary_encoding_injective.eq_iff]
  | insert i S hi ih =>
    intro ι _ a o ha ho
    have add := joint_weight_coordinate_test w (ι := modular_matrix_space T × (ι ⊕ Fin w)) (a := fun x k => x (0, .inr k))
      (b := fun x k => x (Pi.single i 1, .inr k)) (c := fun x => o fun j => x (0, .inl j))
      (fun _ => depends_on_one_coordinate.exists_complex_lattice_realization _) (fun _ => depends_on_one_coordinate.exists_complex_lattice_realization _) (fun k => (ho k).exists_polynomial_lift_with_support fun j => ((0 : modular_matrix_space T), Sum.inl j)) (depends_on_one_coordinate.const 0)
    refine prescribed_exponents_mono_congr (sum_elim_evaluation (bounded_exponents_and (ih (a := fun x => a fun j => x (.inl j)) (o := fun x k => x (.inr k))
      (fun k => (ha k).exists_polynomial_lift_with_support Sum.inl) fun _ => depends_on_one_coordinate.exists_complex_lattice_realization _) (translated_predicate_independence add))
      (fun x g => valuation_nat_cast_eq_one_of_ne_zero w (modular_agreement_count (fun g => integral_field_realization_norm_of_coords (a (x g))) S g)) fun x b => ?_) ?_ fun _ => rfl
    · simp only [Sum.elim_inl, Sum.elim_inr, add_zero, ZMod.val_zero, subset_sum_insert _ hi]
      refine ⟨fun h => ⟨funext fun g => tuple_eq_of_code (h.1 g), fun g => by rw [h.2, h.1, h.1]⟩, fun h => ?_⟩
      have hb : ∀ g, integral_field_realization_norm_of_coords (b g) = modular_agreement_count (fun g => integral_field_realization_norm_of_coords (a (x g))) S g := fun g => by
        have := binary_encoding_lt_two_pow (o (x g))
        rw [h.1]; exact decode_encode_of_lt_two_pow (by rw [h.2] at this; omega)
      exact ⟨hb, fun g => by rw [h.2, ← hb, ← hb]⟩
    · rw [card_insert_of_notMem hi, Fintype.card_fin]; linarith

lemma global_residual_weight_bound [Nonempty ι] {w : ℕ} {a o : (ι → F) → Fin w → F} (ha : ∀ i, depends_on_one_coordinate (a · i)) (ho : ∀ i, depends_on_one_coordinate (o · i)) :
    has_prescribed_valuation_exponents (T * (7 * w + 1) + w) fun x : modular_matrix_space T → ι → F => algebraic_independent_of_adjoin_eq_top (∀ g, integral_field_realization_norm_of_coords (o (x g)) = ∑ g', integral_field_realization_norm_of_coords (a (x g'))) :=
  prescribed_exponents_mono_congr (residual_weight_bound_1 univ ha ho) (by simp) fun x => by simp only [partial_sum_univ]

variable {C : Type} [Fintype C] {r v w : ℕ}

omit [Val] in
lemma sum_fibers_le_eq_sum_filter (vr : C → Fin r) (n : C → ℕ) (j : Fin r) :
    ∑ k : {k // k ≤ j}, ∑ c : {c // vr c = k.1}, n c = ∑ c with vr c ≤ j, n c := by
  rw [← sum_fiberwise_of_maps_to (t := univ.filter (· ≤ j)) (g := vr) (by simp),
    sum_subtype (p := (· ≤ j)) _ (by simp)]
  refine sum_congr rfl fun k _ => (sum_subtype _ (fun c => ?_) _).symm
  simp only [mem_filter, mem_univ, true_and]
  exact ⟨fun h => h.2, fun h => ⟨h ▸ k.2, h⟩⟩

lemma joint_weight_linear_bound [Nonempty ι] (vr : C → Fin r) {y : (ι → F) → C → Fin v → F} {o : (ι → F) → Fin r → Fin w → F}
    (hy : ∀ c i, depends_on_one_coordinate (y · c i)) (ho : ∀ k i, depends_on_one_coordinate (o · k i)) : joint_weight_filtration (1000 * (card C * (v + 1) + r * (w + 1))) fun x =>
      algebraic_independent_of_adjoin_eq_top (∀ k, integral_field_realization_norm_of_coords (o x k) = ∑ c : {c // vr c = k}, integral_field_realization_norm_of_coords (y x c)) := by
  refine (joint_weight_filtration.valuation_bound_finset_prod fun k => joint_weight_bound_1 (J := {c // vr c = k}) (fun c => hy c.1) (ho k)).mono (le_of_eq ?_)
    fun x => prod_indicator_eq_indicator_forall _
  have : ∑ k, card {c // vr c = k} = card C := by
    rw [← Fintype.card_sigma]; exact Fintype.card_congr (Equiv.sigmaFiberEquiv vr)
  simp only [add_assoc, ← mul_sum, sum_add_distrib, ← sum_mul, this]
  simp [mul_add]

lemma joint_weight_quadratic_bound [Nonempty ι] (vr : C → Fin r) {y : (ι → F) → C → Fin v → F} {o : (ι → F) → Fin r → Fin w → F}
    (hy : ∀ c i, depends_on_one_coordinate (y · c i)) (ho : ∀ k i, depends_on_one_coordinate (o · k i)) :
    joint_weight_filtration (1000 * (card C * (v + 1) + r * (r + 3) * (w + 1))) fun x =>
      algebraic_independent_of_adjoin_eq_top (∀ j, integral_field_realization_norm_of_coords (o x j) = ∑ c with vr c ≤ j, integral_field_realization_norm_of_coords (y x c)) := by
  have tree := fun j : Fin r => growth_le_of_power_bound (s' := 1000 * (r * (w + 1) + w + 1))
    (joint_weight_bound_1 (ι := ι ⊕ Fin r × Fin w) (J := {k // k ≤ j}) (a := fun x k i => x (.inr (k.1, i)))
      (fun _ _ => depends_on_one_coordinate.exists_complex_lattice_realization _) fun i => (ho j i).exists_polynomial_lift_with_support Sum.inl) (by
        gcongr; exact (Fintype.card_subtype_le _).trans (by simp))
  refine growth_le_of_power_bound (joint_weight_of_graph (joint_weight_filtration_and (joint_weight_linear_bound vr (ι := ι ⊕ Fin r × Fin w) (o := fun x k i => x (.inr (k, i)))
    (fun c i => (hy c i).exists_polynomial_lift_with_support Sum.inl) fun _ _ => depends_on_one_coordinate.exists_complex_lattice_realization _) (joint_weight_filtration_forall tree))
    (fun x p => valuation_nat_cast_eq_one_of_ne_zero w (∑ c : {c // vr c = p.1}, integral_field_realization_norm_of_coords (y x c)) p.2) fun x b => ?_) ?_
  · simp only [Sum.elim_inl, Sum.elim_inr, ← sum_fibers_le_eq_sum_filter]
    refine ⟨fun h => ⟨funext fun p => congrFun (tuple_eq_of_code (h.1 p.1)) p.2, fun j => by simp only [h.2, h.1]⟩,
      fun h => ?_⟩
    have hb : ∀ k, integral_field_realization_norm_of_coords (fun i => b (k, i)) = ∑ c : {c // vr c = k}, integral_field_realization_norm_of_coords (y x c) := fun k => by
      rw [h.1]
      refine decode_encode_of_lt_two_pow (k := ∑ c : {c // vr c = k}, integral_field_realization_norm_of_coords (y x c)) (lt_of_le_of_lt ?_ (binary_encoding_lt_two_pow (o x k)))
      rw [h.2]
      exact single_le_sum (f := fun k' : {k' // k' ≤ k} => ∑ c : {c // vr c = k'.1}, integral_field_realization_norm_of_coords (y x c))
        (fun _ _ => Nat.zero_le _) (mem_univ ⟨k, le_rfl⟩)
    exact ⟨hb, fun j => by simp only [h.2, hb]⟩
  · simp only [Fintype.card_prod, Fintype.card_fin]
    nlinarith [Nat.zero_le (r * w)]

lemma prescribed_exponents_of_coordinate_dependence [Nonempty ι] (vr : C → Fin r) {y : (ι → F) → C → Fin v → F} {o : (ι → F) → Fin r → Fin w → F}
    (hy : ∀ c i, depends_on_one_coordinate (y · c i)) (ho : ∀ k i, depends_on_one_coordinate (o · k i)) :
    has_prescribed_valuation_exponents (1000 * (card C * (v + 1) + r * (T + r + 4) * (w + 1))) fun x : modular_matrix_space T → ι → F =>
      algebraic_independent_of_adjoin_eq_top (∀ j g, integral_field_realization_norm_of_coords (o (x g) j) = ∑ g', ∑ c with vr c ≤ j, integral_field_realization_norm_of_coords (y (x g') c)) := by
  refine prescribed_exponents_mono_congr (sum_elim_evaluation (bounded_exponents_and
    (joint_filtration_forall (joint_weight_quadratic_bound vr (ι := ι ⊕ Fin r × Fin w) (o := fun x k i => x (.inr (k, i)))
      (fun c i => (hy c i).exists_polynomial_lift_with_support Sum.inl) fun _ _ => depends_on_one_coordinate.exists_complex_lattice_realization _))
    (joint_indicator_bound fun j : Fin r => global_residual_weight_bound (ι := ι ⊕ Fin r × Fin w) (a := fun x i => x (.inr (j, i)))
      (fun _ => depends_on_one_coordinate.exists_complex_lattice_realization _) fun i => (ho j i).exists_polynomial_lift_with_support Sum.inl))
    (fun x g p => valuation_nat_cast_eq_one_of_ne_zero w (∑ c with vr c ≤ p.1, integral_field_realization_norm_of_coords (y (x g) c)) p.2) fun x b => ?_) ?_ fun _ => rfl
  · simp only [Sum.elim_inl, Sum.elim_inr]
    refine ⟨fun h => ⟨funext₂ fun g p => congrFun (tuple_eq_of_code (h.1 g p.1)) p.2, fun j g => by simp only [h.2, h.1]⟩,
      fun h => ?_⟩
    have hb : ∀ g j, integral_field_realization_norm_of_coords (fun i => b g (j, i)) = ∑ c with vr c ≤ j, integral_field_realization_norm_of_coords (y (x g) c) := fun g j => by
      rw [h.1]
      refine decode_encode_of_lt_two_pow (k := ∑ c with vr c ≤ j, integral_field_realization_norm_of_coords (y (x g) c)) (lt_of_le_of_lt ?_ (binary_encoding_lt_two_pow (o (x g) j)))
      rw [h.2]
      exact single_le_sum (f := fun g' => ∑ c with vr c ≤ j, integral_field_realization_norm_of_coords (y (x g') c)) (fun _ _ => Nat.zero_le _)
        (mem_univ g)
    exact ⟨hb, fun j g => by simp only [h.2, hb]⟩
  · simp only [Fintype.card_prod, Fintype.card_fin]
    nlinarith [Nat.zero_le (r * w), Nat.zero_le (r * T), Nat.zero_le (r * T * w)]

end
end Ari_102.PolynomialEliminationData.prime_transform_condition
