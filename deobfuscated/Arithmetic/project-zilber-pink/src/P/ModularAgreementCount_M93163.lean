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
    (e : ∀ x b, p (fun g => Sum.elim (x g) (b g)) ↔ b = f x ∧ q x) : has_prescribed_valuation_exponents (card B + s) fun x => algebraic_independent_of_adjoin_eq_top (q x) := by
  exact prescribed_exponents_mono_congr (prescribed_exponents_sum h) le_rfl fun x => (h_arg_4220.sum_indicator_unique (f x) (e x)).symm

lemma bounded_exponents_and {p q : (modular_matrix_space T → ι → F) → Prop} (h : has_prescribed_valuation_exponents s fun x => algebraic_independent_of_adjoin_eq_top (p x)) (h' : has_prescribed_valuation_exponents s' fun x => algebraic_independent_of_adjoin_eq_top (q x)) :
    has_prescribed_valuation_exponents (s + s') fun x => algebraic_independent_of_adjoin_eq_top (p x ∧ q x) := by
  exact prescribed_exponents_mono_congr (real_matrix_map_mul h h') le_rfl fun x => indicator_and_1 _ _

lemma product_weight_bound {J : Type} [Fintype J] {Θ : J → (modular_matrix_space T → ι → F) → DifferentialHeightData} (h : ∀ j, has_prescribed_valuation_exponents s (Θ j)) :
    has_prescribed_valuation_exponents (card J * s) fun x => ∏ j, Θ j x := by
  have key : ∀ S : Finset J, has_prescribed_valuation_exponents (#S * s) fun x => ∏ j ∈ S, Θ j x := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact prescribed_exponents_mono_congr (exists_nonzero_twisted_power_sum.loc (joint_weight_filtration_one (ι := ι) (s := 0))) (by simp) fun x => by simp
    | insert j S hj ih =>
      exact prescribed_exponents_mono_congr (real_matrix_map_mul (h j) ih) (by rw [card_insert_of_notMem hj]; nlinarith)
        fun x => prod_insert hj
  simpa using key univ

lemma joint_indicator_bound {J : Type} [Fintype J] {p : J → (modular_matrix_space T → ι → F) → Prop} (h : ∀ j, has_prescribed_valuation_exponents s fun x => algebraic_independent_of_adjoin_eq_top (p j x)) :
    has_prescribed_valuation_exponents (card J * s) fun x => algebraic_independent_of_adjoin_eq_top (∀ j, p j x) := by
  exact prescribed_exponents_mono_congr (product_weight_bound h) le_rfl fun x => residual_independence_product_formula _

lemma joint_filtration_forall {p : (ι → F) → Prop} (h : joint_weight_filtration s fun x => algebraic_independent_of_adjoin_eq_top (p x)) :
    has_prescribed_valuation_exponents s fun x : modular_matrix_space T → ι → F => algebraic_independent_of_adjoin_eq_top (∀ g, p (x g)) := by
  exact prescribed_exponents_mono_congr (exists_nonzero_twisted_power_sum.loc h) le_rfl fun x => residual_independence_product_formula _

lemma translated_predicate_independence {p : (modular_matrix_space T × ι → F) → Prop} (h : joint_weight_filtration s fun x => algebraic_independent_of_adjoin_eq_top (p x)) :
    has_prescribed_valuation_exponents s fun x : modular_matrix_space T → ι → F => algebraic_independent_of_adjoin_eq_top (∀ g, p fun q => x (g + q.1) q.2) := by
  exact prescribed_exponents_mono_congr (prescribed_exponents_of_prefix_permutation h) le_rfl fun x => residual_independence_product_formula _

def modular_agreement_count (f : modular_matrix_space T → ℕ) (S : Finset (Fin T)) (g : modular_matrix_space T) : ℕ :=
  ∑ U ∈ S.powerset, f (g + ∑ i ∈ U, Pi.single i 1)

omit [Val] in
lemma partial_sum_empty (f : modular_matrix_space T → ℕ) (g : modular_matrix_space T) : modular_agreement_count f ∅ g = f g := by
  simp [modular_agreement_count]

omit [Val] in
lemma subset_sum_insert (f : modular_matrix_space T → ℕ) {S : Finset (Fin T)} {i : Fin T} (hi : i ∉ S) (g : modular_matrix_space T) :
    modular_agreement_count f (insert i S) g = modular_agreement_count f S g + modular_agreement_count f S (g + Pi.single i 1) := by
  unfold modular_agreement_count
  rw [sum_powerset_insert hi]
  congr 1
  refine sum_congr rfl fun U hU => ?_
  have : i ∉ U := fun h => hi (mem_powerset.1 hU h)
  rw [sum_insert this, add_assoc]

omit [Val] in
lemma partial_sum_univ (f : modular_matrix_space T → ℕ) (g : modular_matrix_space T) : modular_agreement_count f univ g = ∑ g', f g' := by
  unfold modular_agreement_count
  rw [powerset_univ]
  have hinj : Function.Injective fun U : Finset (Fin T) => g + ∑ i ∈ U, (Pi.single i 1 : modular_matrix_space T) := by
    intro U U' hU
    have h2 := add_left_cancel hU
    ext j
    have := congrFun h2 j
    simp only [Finset.sum_apply, Pi.single_apply, sum_ite_eq', eq_comm (a := j)] at this
    by_cases a : j ∈ U <;> by_cases b : j ∈ U' <;> simp_all
  have hbij : Function.Bijective fun U : Finset (Fin T) => g + ∑ i ∈ U, (Pi.single i 1 : modular_matrix_space T) :=
    (Fintype.bijective_iff_injective_and_card _).2 ⟨hinj, by simp⟩
  exact Fintype.sum_bijective _ hbij _ _ fun _ => rfl

lemma residual_weight_bound_1 {w : ℕ} (S : Finset (Fin T)) : ∀ {ι : Type} [Nonempty ι] {a o : (ι → F) → Fin w → F},
    (∀ i, depends_on_one_coordinate (a · i)) → (∀ i, depends_on_one_coordinate (o · i)) → has_prescribed_valuation_exponents (#S * (7 * w + 1) + w) fun x : modular_matrix_space T → ι → F =>
      algebraic_independent_of_adjoin_eq_top (∀ g, integral_field_realization_norm_of_coords (o (x g)) = modular_agreement_count (fun g => integral_field_realization_norm_of_coords (a (x g))) S g) := by
  induction S using Finset.induction_on with
  | empty =>
    intro ι _ a o ha ho
    refine prescribed_exponents_mono_congr (joint_filtration_forall (joint_weight_eq_indicator ho ha)) (by simp) fun x => indicator_congr ?_
    simp only [partial_sum_empty]
    exact forall_congr' fun g => binary_encoding_injective.eq_iff
  | insert i S hi ih =>
    intro ι _ a o ha ho
    have h1 := ih (ι := ι ⊕ Fin w) (a := fun y => a fun j => y (.inl j)) (o := fun y k => y (.inr k))
      (fun k => (ha k).exists_polynomial_lift_with_support _) (fun k => depends_on_one_coordinate.exists_complex_lattice_realization _)
    have h2 := translated_predicate_independence (T := T) (joint_weight_coordinate_test w (ι := modular_matrix_space T × (ι ⊕ Fin w))
      (a := fun y k => y (0, .inr k)) (b := fun y k => y (Pi.single i 1, .inr k))
      (c := fun y k => o (fun j => y (0, .inl j)) k) (ci := fun _ => 0)
      (fun k => depends_on_one_coordinate.exists_complex_lattice_realization _) (fun k => depends_on_one_coordinate.exists_complex_lattice_realization _) (fun k => (ho k).exists_polynomial_lift_with_support _) (depends_on_one_coordinate.const 0))
    refine prescribed_exponents_mono_congr (sum_elim_evaluation (q := fun x => ∀ g, integral_field_realization_norm_of_coords (o (x g)) = modular_agreement_count (fun g => integral_field_realization_norm_of_coords (a (x g))) (insert i S) g)
      (bounded_exponents_and h1 h2) (fun x g => valuation_nat_cast_eq_one_of_ne_zero w (modular_agreement_count (fun g => integral_field_realization_norm_of_coords (a (x g))) S g)) ?_)
      (by rw [card_insert_of_notMem hi, Fintype.card_fin]; ring_nf; omega) fun _ => rfl
    intro x b
    simp only [Sum.elim_inl, Sum.elim_inr, add_zero, ZMod.val_zero]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨funext fun g => tuple_eq_of_code (h1 g), fun g => ?_⟩
      rw [h2 g, subset_sum_insert _ hi, h1, h1]
    · rintro ⟨rfl, hq⟩
      have hlt : ∀ g, modular_agreement_count (fun g => integral_field_realization_norm_of_coords (a (x g))) S g < 2 ^ w := fun g => by
        have h3 := hq g
        rw [subset_sum_insert _ hi] at h3
        have := binary_encoding_lt_two_pow (o (x g))
        omega
      refine ⟨fun g => decode_encode_of_lt_two_pow (hlt g), fun g => ?_⟩
      rw [decode_encode_of_lt_two_pow (hlt _), decode_encode_of_lt_two_pow (hlt _), ← subset_sum_insert _ hi, hq]

lemma global_residual_weight_bound [Nonempty ι] {w : ℕ} {a o : (ι → F) → Fin w → F} (ha : ∀ i, depends_on_one_coordinate (a · i)) (ho : ∀ i, depends_on_one_coordinate (o · i)) :
    has_prescribed_valuation_exponents (T * (7 * w + 1) + w) fun x : modular_matrix_space T → ι → F => algebraic_independent_of_adjoin_eq_top (∀ g, integral_field_realization_norm_of_coords (o (x g)) = ∑ g', integral_field_realization_norm_of_coords (a (x g'))) := by
  exact prescribed_exponents_mono_congr (residual_weight_bound_1 univ ha ho) (by simp) fun x => indicator_congr (forall_congr' fun g => by rw [partial_sum_univ])

variable {C : Type} [Fintype C] {r v w : ℕ}

omit [Val] in
lemma sum_fibers_le_eq_sum_filter (vr : C → Fin r) (n : C → ℕ) (j : Fin r) :
    ∑ k : {k // k ≤ j}, ∑ c : {c // vr c = k.1}, n c = ∑ c with vr c ≤ j, n c := by
  rw [← sum_fiberwise_of_maps_to (s := {c | vr c ≤ j}) (t := {k | k ≤ j}) (g := vr) (by simp)]
  rw [sum_subtype ({k | k ≤ j} : Finset (Fin r)) (p := fun k => k ≤ j) (by simp)]
  refine sum_congr rfl fun k _ => (sum_subtype _ (fun c => ?_) n).symm
  simp only [mem_filter, mem_univ, true_and]
  exact ⟨fun h => h.2, fun h => ⟨h ▸ k.2, h⟩⟩

lemma joint_weight_linear_bound [Nonempty ι] (vr : C → Fin r) {y : (ι → F) → C → Fin v → F} {o : (ι → F) → Fin r → Fin w → F}
    (hy : ∀ c i, depends_on_one_coordinate (y · c i)) (ho : ∀ k i, depends_on_one_coordinate (o · k i)) : joint_weight_filtration (1000 * (card C * (v + 1) + r * (w + 1))) fun x =>
      algebraic_independent_of_adjoin_eq_top (∀ k, integral_field_realization_norm_of_coords (o x k) = ∑ c : {c // vr c = k}, integral_field_realization_norm_of_coords (y x c)) := by
  have hk : ∀ k : Fin r, joint_weight_filtration (1000 * (card {c // vr c = k} * (v + 1) + w + 1))
      fun x => algebraic_independent_of_adjoin_eq_top (integral_field_realization_norm_of_coords (o x k) = ∑ c : {c // vr c = k}, integral_field_realization_norm_of_coords (y x c)) := fun k =>
    joint_weight_bound_1 (J := {c // vr c = k}) (a := fun x c => y x c.1) (o := fun x => o x k) (fun c i => hy c i)
      (fun i => ho k i)
  have hC : ∑ k : Fin r, card {c // vr c = k} = card C := by
    rw [← Fintype.card_sigma, Fintype.card_congr (Equiv.sigmaFiberEquiv vr)]
  refine joint_weight_filtration.mono (joint_weight_filtration.valuation_bound_finset_prod hk) ?_ fun x => (residual_independence_product_formula _).symm
  rw [← mul_sum, sum_add_distrib, sum_add_distrib, ← sum_mul, hC]
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  ring_nf; omega

lemma joint_weight_quadratic_bound [Nonempty ι] (vr : C → Fin r) {y : (ι → F) → C → Fin v → F} {o : (ι → F) → Fin r → Fin w → F}
    (hy : ∀ c i, depends_on_one_coordinate (y · c i)) (ho : ∀ k i, depends_on_one_coordinate (o · k i)) :
    joint_weight_filtration (1000 * (card C * (v + 1) + r * (r + 3) * (w + 1))) fun x =>
      algebraic_independent_of_adjoin_eq_top (∀ j, integral_field_realization_norm_of_coords (o x j) = ∑ c with vr c ≤ j, integral_field_realization_norm_of_coords (y x c)) := by
  have hf := joint_weight_linear_bound vr (ι := ι ⊕ (Fin r × Fin w)) (v := v) (w := w)
    (y := fun (x : ι ⊕ (Fin r × Fin w) → F) c i => y (fun j => x (.inl j)) c i)
    (o := fun (x : ι ⊕ (Fin r × Fin w) → F) (k : Fin r) (i : Fin w) => x (.inr (k, i))) (fun c i => (hy c i).exists_polynomial_lift_with_support _) (fun k i => depends_on_one_coordinate.exists_complex_lattice_realization _)
  have ht : ∀ j : Fin r, joint_weight_filtration (1000 * (r * (w + 1) + w + 1)) fun x : ι ⊕ (Fin r × Fin w) → F =>
      algebraic_independent_of_adjoin_eq_top (integral_field_realization_norm_of_coords (fun i => o (fun l => x (.inl l)) j i) = ∑ k : {k // k ≤ j}, integral_field_realization_norm_of_coords fun i => x (.inr (k.1, i))) := fun j =>
    growth_le_of_power_bound (joint_weight_bound_1 (ι := ι ⊕ (Fin r × Fin w)) (J := {k // k ≤ j}) (v := w) (w := w)
      (a := fun (x : ι ⊕ (Fin r × Fin w) → F) (k : {k // k ≤ j}) (i : Fin w) => x (.inr (k.1, i)))
      (o := fun (x : ι ⊕ (Fin r × Fin w) → F) i => o (fun l => x (.inl l)) j i) (fun k i => depends_on_one_coordinate.exists_complex_lattice_realization _) (fun i => (ho j i).exists_polynomial_lift_with_support _))
      (by have := Fintype.card_subtype_le (fun k : Fin r => k ≤ j); simp only [Fintype.card_fin] at this; nlinarith)
  refine growth_le_of_power_bound (joint_weight_of_graph (q := fun x => ∀ j, integral_field_realization_norm_of_coords (o x j) = ∑ c with vr c ≤ j, integral_field_realization_norm_of_coords (y x c)) (joint_weight_filtration_and hf (joint_weight_filtration_forall ht))
    (fun x p => valuation_nat_cast_eq_one_of_ne_zero w (∑ c : {c // vr c = p.1}, integral_field_realization_norm_of_coords (y x c)) p.2) ?_) (by simp only [Fintype.card_prod, Fintype.card_fin]; ring_nf; omega)
  intro x b
  simp only [Sum.elim_inl, Sum.elim_inr]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨funext fun p => congrFun (tuple_eq_of_code (h1 p.1)) p.2, fun j => ?_⟩
    rw [h2 j, ← sum_fibers_le_eq_sum_filter vr (fun c => integral_field_realization_norm_of_coords (y x c)) j]
    exact sum_congr rfl fun k _ => h1 k.1
  · rintro ⟨rfl, hq⟩
    have hlt : ∀ k, ∑ c : {c // vr c = k}, integral_field_realization_norm_of_coords (y x c) < 2 ^ w := fun k => by
      have h3 : ∑ c : {c // vr c = k}, integral_field_realization_norm_of_coords (y x c) ≤ ∑ c with vr c ≤ k, integral_field_realization_norm_of_coords (y x c) := by
        rw [← sum_fibers_le_eq_sum_filter vr (fun c => integral_field_realization_norm_of_coords (y x c)) k]
        exact single_le_sum (f := fun k' : {k' // k' ≤ k} => ∑ c : {c // vr c = k'.1}, integral_field_realization_norm_of_coords (y x c))
          (fun _ _ => Nat.zero_le _) (mem_univ ⟨k, le_rfl⟩)
      have := binary_encoding_lt_two_pow (o x k)
      rw [hq k] at this
      omega
    refine ⟨fun k => decode_encode_of_lt_two_pow (hlt k), fun j => ?_⟩
    rw [hq j, ← sum_fibers_le_eq_sum_filter vr (fun c => integral_field_realization_norm_of_coords (y x c)) j]
    exact sum_congr rfl fun k _ => (decode_encode_of_lt_two_pow (hlt k.1)).symm

lemma prescribed_exponents_of_coordinate_dependence [Nonempty ι] (vr : C → Fin r) {y : (ι → F) → C → Fin v → F} {o : (ι → F) → Fin r → Fin w → F}
    (hy : ∀ c i, depends_on_one_coordinate (y · c i)) (ho : ∀ k i, depends_on_one_coordinate (o · k i)) :
    has_prescribed_valuation_exponents (1000 * (card C * (v + 1) + r * (T + r + 4) * (w + 1))) fun x : modular_matrix_space T → ι → F =>
      algebraic_independent_of_adjoin_eq_top (∀ j g, integral_field_realization_norm_of_coords (o (x g) j) = ∑ g', ∑ c with vr c ≤ j, integral_field_realization_norm_of_coords (y (x g') c)) := by
  have hl := joint_filtration_forall (T := T) (joint_weight_quadratic_bound vr (ι := ι ⊕ (Fin r × Fin w))
    (v := v) (w := w) (y := fun (x : ι ⊕ (Fin r × Fin w) → F) c i => y (fun j => x (.inl j)) c i)
    (o := fun (x : ι ⊕ (Fin r × Fin w) → F) (j : Fin r) (i : Fin w) => x (.inr (j, i)))
    (fun c i => (hy c i).exists_polynomial_lift_with_support _) (fun k i => depends_on_one_coordinate.exists_complex_lattice_realization _))
  have ht := joint_indicator_bound (T := T) fun j : Fin r => global_residual_weight_bound (ι := ι ⊕ (Fin r × Fin w)) (T := T) (w := w)
    (a := fun (x : ι ⊕ (Fin r × Fin w) → F) (i : Fin w) => x (.inr (j, i)))
    (o := fun (x : ι ⊕ (Fin r × Fin w) → F) (i : Fin w) => o (fun k => x (.inl k)) j i) (fun i => depends_on_one_coordinate.exists_complex_lattice_realization _)
    (fun i => (ho j i).exists_polynomial_lift_with_support _)
  refine prescribed_exponents_mono_congr (sum_elim_evaluation (q := fun x => ∀ j g, integral_field_realization_norm_of_coords (o (x g) j) = ∑ g', ∑ c with vr c ≤ j, integral_field_realization_norm_of_coords (y (x g') c))
    (bounded_exponents_and hl ht) (fun x g p => valuation_nat_cast_eq_one_of_ne_zero w (∑ c with vr c ≤ p.1, integral_field_realization_norm_of_coords (y (x g) c)) p.2) ?_)
    (by simp only [Fintype.card_prod, Fintype.card_fin]; ring_nf; omega) fun _ => rfl
  intro x b
  simp only [Sum.elim_inl, Sum.elim_inr]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨funext fun g => funext fun p => congrFun (tuple_eq_of_code (h1 g p.1)) p.2, fun j g => ?_⟩
    rw [h2 j g]
    exact sum_congr rfl fun g' _ => h1 g' j
  · rintro ⟨rfl, hq⟩
    have hlt : ∀ g j, ∑ c with vr c ≤ j, integral_field_realization_norm_of_coords (y (x g) c) < 2 ^ w := fun g j => by
      have h3 := single_le_sum (f := fun g' => ∑ c with vr c ≤ j, integral_field_realization_norm_of_coords (y (x g') c))
        (fun _ _ => Nat.zero_le _) (mem_univ g)
      have := binary_encoding_lt_two_pow (o (x g) j)
      rw [hq j g] at this
      omega
    refine ⟨fun g j => decode_encode_of_lt_two_pow (hlt g j), fun j g => ?_⟩
    rw [hq j g]
    exact sum_congr rfl fun g' _ => (decode_encode_of_lt_two_pow (hlt g' j)).symm

end
end Ari_102.PolynomialEliminationData.prime_transform_condition
